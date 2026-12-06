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

public import Papers.arxiv_2106_02589.RandomForestBiasBounds

/-!
# Theorem 3: Centered Random Forest Bias for Two Uniform Clusters (`arXiv:2106.02589`)

Formalization of Theorem 3 (`main.tex:400--413`) for two `1/2`-width uniform clusters on
`[0, 1/2]^p` and `[1, 3/2]^p` (and contiguous `[0, 1/2]^p` and `[1/2, 1]^p`):

* `twoClusterA`, `twoClusterB`, `twoContigA`, `twoContigB` with disjointness and width lemmas.
* `theorem3_cell_cauchy_schwarz`: `Bin(n - 2, p_cell)` Cauchy--Schwarz inverse count product
  bound.
* `theorem3_rf_uniform_ensemble_nonempty`, `theorem3_rf_uniform_ensemble_full`: Ensemble `(S/8)`
  bounds under `k_n / n → 0` and `k_n * Real.log k_n / n → 0`.
* `theorem3_rf_uniform_merged_nonempty`, `theorem3_rf_uniform_merged_full`: within-cluster Merged
  `(S/4)` bounds under `k_n / n → 0` and `k_n * Real.log k_n / n → 0`.
* `theorem3_rf_uniform_contiguous_merged_nonempty`, `theorem3_rf_uniform_contiguous_merged_full`:
  contiguous `[0, 1]^p` Merged `(S/4)` bounds.
* `theorem3_rf_uniform`: unified Theorem 3 including convergence to `0` under `p_n * log k_n → ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Theorem 3 (Two Uniform Clusters on `[0, 1/2]^p` and `[1, 3/2]^p`) -/

section Theorem3

/-- Left endpoints `![0, 1]` for the two-cluster uniform model of Theorem 3. -/
@[nolint defsWithUnderscore]
def twoClusterA : Fin 2 → ℝ := ![0, 1]

/-- Right endpoints `![1/2, 3/2]` for the two-cluster uniform model of Theorem 3. -/
@[nolint defsWithUnderscore]
def twoClusterB : Fin 2 → ℝ := ![1 / 2, 3 / 2]

/-- Left endpoints `![0, 1/2]` for contiguous `1/2`-width clusters spanning `[0, 1]`. -/
@[nolint defsWithUnderscore]
def twoContigA : Fin 2 → ℝ := ![0, 1 / 2]

/-- Right endpoints `![1/2, 1]` for contiguous `1/2`-width clusters spanning `[0, 1]`. -/
@[nolint defsWithUnderscore]
def twoContigB : Fin 2 → ℝ := ![1 / 2, 1]

lemma twoClusterA_def : twoClusterA = ![0, 1] := by rfl
lemma twoClusterB_def : twoClusterB = ![1 / 2, 3 / 2] := by rfl
lemma twoContigA_def : twoContigA = ![0, 1 / 2] := by rfl
lemma twoContigB_def : twoContigB = ![1 / 2, 1] := by rfl

lemma twoCluster_width (t : Fin 2) : twoClusterB t - twoClusterA t = 1 / 2 := by
  fin_cases t <;> norm_num [twoClusterA_def, twoClusterB_def]

lemma twoCluster_lt (t : Fin 2) : twoClusterA t < twoClusterB t := by
  linarith [twoCluster_width t]

private lemma twoContig_eq (t : Fin 2) :
    twoContigA t = 0 + (t : ℝ) * (1 / 2) ∧ twoContigB t = 0 + ((t : ℝ) + 1) * (1 / 2) := by
  fin_cases t <;> norm_num [twoContigA_def, twoContigB_def]

private lemma twoContig_width (t : Fin 2) : twoContigB t - twoContigA t = 1 / 2 := by
  fin_cases t <;> norm_num [twoContigA_def, twoContigB_def]

private lemma twoContig_lt (t : Fin 2) : twoContigA t < twoContigB t := by
  linarith [twoContig_width t]

lemma pairwise_disjoint_twoClusterBox {p : ℕ} (hp : 0 < p) :
    Pairwise fun s t : Fin 2 ↦
      Disjoint (unifClusterBox (p := p) twoClusterA twoClusterB s)
        (unifClusterBox twoClusterA twoClusterB t) := by
  intro s t hst
  rw [Set.disjoint_left]
  intro x hxs hxt
  rw [unifClusterBox_def, Set.mem_univ_pi] at hxs hxt
  have hs0 := hxs ⟨0, hp⟩
  have ht0 := hxt ⟨0, hp⟩
  fin_cases s <;> fin_cases t
  · exact hst rfl
  · norm_num [twoClusterA_def, twoClusterB_def] at hs0 ht0; linarith
  · norm_num [twoClusterA_def, twoClusterB_def] at hs0 ht0; linarith
  · exact hst rfl

private lemma rfNonemptySquaredBias_nonneg {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    0 ≤ rfNonemptySquaredBias K n p L a b prob S W := by
  rw [rfNonemptySquaredBias_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma rfSquaredBias_nonneg {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval) (S : Finset (Fin p))
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    0 ≤ rfSquaredBias K n p L a b prob S W := by
  rw [rfSquaredBias_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma rfNonemptySquaredBias_empty_S' {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfNonemptySquaredBias K n p L a b prob ∅ W = 0 := by
  simp [rfNonemptySquaredBias_def, linearRegFun_def]

private lemma rfSquaredBias_empty_S' {K n p L : ℕ} (a b : Fin K → ℝ)
    (prob : Fin p → unitInterval)
    (W : (Fin K × (Fin p → ℝ)) → (Fin n → Fin K × (Fin p → ℝ)) →
      (Fin L → Fin p) → Fin n → ℝ) :
    rfSquaredBias K n p L a b prob ∅ W = 0 := by
  simp [rfSquaredBias_def, rfForestPrediction_def, linearRegFun_def]

/-- Exact Theorem 3 `Bin(n - 2, p_cell)` Cauchy--Schwarz bound: when training cell indicator
counts `T₁, T₂` outside coordinates `i₁ ≠ i₂` both follow `Bin(n - 2, p_cell)` with
`p_cell ≥ c * 2^(-L)` (`c = 1/4` for Ensemble on `[0, 1/2]^p ⊔ [1, 3/2]^p`, `c = 1/2` for
within-cluster Merged), their inverse product expectation is bounded by
`(1 + 3 / ((n + 1) * p_cell)) / (n * (n - 1) * p_cell^2)`. -/
theorem theorem3_cell_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {pcell : unitInterval} (hp : 0 < (pcell : ℝ))
    {T₁ T₂ : Ω → ℕ} (hT₁ : HasLaw T₁ Bin(n - 2, pcell) P)
    (hT₂ : HasLaw T₂ Bin(n - 2, pcell) P) :
    ∫ ω, ((1 + (T₁ ω : ℝ)) * (1 + (T₂ ω : ℝ)))⁻¹ ∂P ≤
      (1 + 3 / (((n : ℝ) + 1) * (pcell : ℝ))) /
        ((n : ℝ) * ((n : ℝ) - 1) * (pcell : ℝ) ^ 2) := by
  have hcs := integral_inv_one_add_mul_cauchy_schwarz hp le_rfl le_rfl hT₁ hT₂
  have hnm2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  refine hcs.trans_eq ?_
  rw [hnm2]
  ring

/-- **Theorem 3(i), Ensemble leading + diagonal squared bias (`main.tex:400--413`)**: under
`k_n / n → 0`, `rfNonemptySquaredBias` for `rfUnifEnsembleWeight` on `[0, 1/2]^p` and `[1, 3/2]^p`
is bounded by `(S.card / 8) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)` with `ε n → 0`. -/
theorem theorem3_rf_uniform_ensemble_nonempty {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
          ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun n _ ↦ ?_⟩
    rw [rfNonemptySquaredBias_empty_S']
    simp
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    have hdisj := pairwise_disjoint_twoClusterBox hp
    let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
    let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
        (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
      fun n θ zStar z ↦
        z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
          z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
          z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2)
            (splitCount θ) zStar.2
    have hbase := rfNonempty_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
      (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 4) (by norm_num) (by norm_num) hk hp_pos
      (fun n ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
      (fun n ↦ rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) E
      (fun n θ i ↦ measurable_rfUnifEnsembleWeight twoClusterA twoClusterB θ i)
      (fun n θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
      (fun n zStar hzStar ↦ by
        have hcell := ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
          (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2) (by norm_num) twoCluster_width S
          (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB)
          (fun z hz D θ i ↦ by
            have hzbox : z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB z.1 := by
              rw [unifClusterBox_def, Set.mem_univ_pi]
              exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
            exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
          zStar hzStar
        rw [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at hcell
        exact hcell)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
    have h16 : (1 / 4 : ℝ) ^ 2 ≤ 1 / 8 := by norm_num
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
    have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
    calc
      (S.card : ℝ) * (1 / 4) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
          ≤ (S.card : ℝ) * (1 / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
            gcongr
      _ = ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by ring

/-- **Theorem 3(i), Ensemble full squared bias (`main.tex:400--413`)**: under
`k_n * Real.log k_n / n → 0`, `rfSquaredBias` for `rfUnifEnsembleWeight` on `[0, 1/2]^p` and
`[1, 3/2]^p` is bounded by `(S.card / 8) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)`. -/
theorem theorem3_rf_uniform_ensemble_full {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
          ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun _ ↦ le_rfl, fun n _ ↦ ?_⟩
    rw [rfSquaredBias_empty_S']
    simp
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    have hdisj := pairwise_disjoint_twoClusterBox hp
    let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
    let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
        (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
      fun n θ zStar z ↦
        z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
          z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB zStar.1 ∧
          z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2)
            (splitCount θ) zStar.2
    have hbase := rfSquaredBias_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
      (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 4) (by norm_num) (by norm_num) hk hp_pos
      (fun n ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
      (fun n ↦ rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) E
      (fun n θ i ↦ measurable_rfUnifEnsembleWeight twoClusterA twoClusterB θ i)
      (fun n θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
      (fun n zStar hzStar ↦ by
        have hcell := ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
          (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2) (by norm_num) twoCluster_width S
          (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB)
          (fun z hz D θ i ↦ by
            have hzbox : z.2 ∈ unifClusterBox (p := p) twoClusterA twoClusterB z.1 := by
              rw [unifClusterBox_def, Set.mem_univ_pi]
              exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
            exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
          zStar hzStar
        rw [show ((1 / 2 : ℝ) / 2) = 1 / 4 by norm_num] at hcell
        exact hcell)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
    have h16 : (1 / 4 : ℝ) ^ 2 ≤ 1 / 8 := by norm_num
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
    have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
    calc
      (S.card : ℝ) * (1 / 4) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
          ≤ (S.card : ℝ) * (1 / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
            gcongr
      _ = ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by ring

/-- **Theorem 3(ii), Merged leading + diagonal squared bias (`main.tex:400--413`)**: under
`k_n / n → 0`, `rfNonemptySquaredBias` for `rfClusterMergedWeight` on `[0, 1/2]^p` and `[1, 3/2]^p`
is bounded by `(S.card / 4) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)`. -/
theorem theorem3_rf_uniform_merged_nonempty {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
          ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2) (splitCount θ) zStar.2
  have hbase := rfNonempty_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
    (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 2) (by norm_num) (by norm_num) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
    (fun n ↦ rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) E
    (fun n θ i ↦ measurable_rfClusterMergedWeight twoClusterA twoClusterB θ i)
    (fun n θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2) (n := n) (p := p)
      (L := treeDepth (k_n n)) (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2)
      (by norm_num) twoCluster_width S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by ring)⟩

/-- **Theorem 3(ii), Merged full squared bias (`main.tex:400--413`)**: under
`k_n * Real.log k_n / n → 0`, `rfSquaredBias` for `rfClusterMergedWeight` on `[0, 1/2]^p` and
`[1, 3/2]^p` is bounded by `(S.card / 4) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)`. -/
theorem theorem3_rf_uniform_merged_full {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
          ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ twoClusterA zStar.1) (fun _ ↦ 1 / 2) (splitCount θ) zStar.2
  have hbase := rfSquaredBias_asymptotic_of_cell (K := 2) (p := p) twoCluster_lt
    (pmin := pmin) (c_p := 1 / 2) (Cw := 1 / 2) (by norm_num) (by norm_num) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; norm_num) hlim prob hprob S hp_le
    (fun n ↦ rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) E
    (fun n θ i ↦ measurable_rfClusterMergedWeight twoClusterA twoClusterB θ i)
    (fun n θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2) (n := n) (p := p)
      (L := treeDepth (k_n n)) (a := twoClusterA) (b := twoClusterB) (ω := 1 / 2)
      (by norm_num) twoCluster_width S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by ring)⟩

private lemma twoContig_cell_bounds {n p L : ℕ} (S : Finset (Fin p))
    (zStar : Fin 2 × (Fin p → ℝ))
    (hzStar : ∀ k : Fin p, zStar.2 k ∈ Set.Ioo (twoContigA zStar.1) (twoContigB zStar.1)) :
    let E : (Fin L → Fin p) → (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
      fun θ zStar z ↦ z.2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 1) (splitCount θ) zStar.2
    (∀ θ D i, rfSpanMergedWeight 2 n p L 0 1 zStar D θ i =
      rfIndicatorCellWeight (E θ zStar) D i) ∧
    (∀ θ, MeasurableSet {z | E θ zStar z}) ∧
    (∀ θ, (2 : ℝ) ^ (-(L : ℤ)) ≤
      (clusterPointMeasure 2 p twoContigA twoContigB).real {z | E θ zStar z}) ∧
    (∀ j ∈ S, ∀ θ,
      ∫ z, Set.indicator {z | E θ zStar z} (fun z ↦ |z.2 j - zStar.2 j|) z
          ∂(clusterPointMeasure 2 p twoContigA twoContigB) ≤
        (clusterPointMeasure 2 p twoContigA twoContigB).real {z | E θ zStar z} *
          (1 / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) ∧
    (∀ j ∈ S, ∀ θ z, E θ zStar z →
      |z.2 j - zStar.2 j| ≤ 2 * (1 / 2) * (2 : ℝ) ^ (-(splitCount θ j : ℤ))) := by
  have ha_eq : (fun t : Fin (2 ^ 1) ↦ (0 : ℝ) + (t : ℝ) * (1 / 2)) = twoContigA :=
    funext fun t ↦ (twoContig_eq t).1.symm
  have hb_eq : (fun t : Fin (2 ^ 1) ↦ (0 : ℝ) + ((t : ℝ) + 1) * (1 / 2)) = twoContigB :=
    funext fun t ↦ (twoContig_eq t).2.symm
  have h1 : ((2 ^ 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : (2 : ℝ) ^ (((1 : ℕ) : ℤ) - 1) * (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hzStar' : ∀ k : Fin p,
      zStar.2 k ∈ Set.Ioo ((fun t : Fin (2 ^ 1) ↦ (0 : ℝ) + (t : ℝ) * (1 / 2)) zStar.1)
        ((fun t : Fin (2 ^ 1) ↦ (0 : ℝ) + ((t : ℝ) + 1) * (1 / 2)) zStar.1) := by
    rw [ha_eq, hb_eq]; exact hzStar
  have hcb := contiguousSpan_merged_cell_bounds (r := 1) (n := n) (p := p) (L := L)
    le_rfl (0 : ℝ) (1 / 2 : ℝ) (by norm_num) S zStar hzStar'
  dsimp only at hcb
  rw [ha_eq, hb_eq, h1, h2] at hcb
  exact hcb

/-- **Theorem 3(ii), Contiguous `[0, 1]^p` Merged leading + diagonal squared bias**: on contiguous
`1/2`-width clusters `[0, 1/2]^p` and `[1/2, 1]^p`, `rfSpanMergedWeight` over `[0, 1]^p` gives
`(S.card / 4) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)` under `k_n / n → 0`. -/
theorem theorem3_rf_uniform_contiguous_merged_nonempty {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoContigA twoContigB (prob n) S
            (rfSpanMergedWeight 2 n p (treeDepth (k_n n)) 0 1) ≤
          ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦ z.2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 1) (splitCount θ) zStar.2
  have hbase := rfNonempty_asymptotic_of_cell (K := 2) (p := p) twoContig_lt
    (pmin := pmin) (c_p := 1) (Cw := 1 / 2) one_pos (by norm_num) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
    (fun n ↦ rfSpanMergedWeight 2 n p (treeDepth (k_n n)) 0 1) E
    (fun n θ i ↦ measurable_rfSpanMergedWeight 0 1 θ i)
    (fun n θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ twoContig_cell_bounds S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by ring)⟩

/-- **Theorem 3(ii), Contiguous `[0, 1]^p` Merged full squared bias**: under
`k_n * Real.log k_n / n → 0`, `rfSquaredBias` for `rfSpanMergedWeight` over `[0, 1]^p` is bounded
by `(S.card / 4) * (1 + ε n) * k_n ^ logb 2 (1 - 3 * p_n / 4)`. -/
theorem theorem3_rf_uniform_contiguous_merged_full {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias 2 n p (treeDepth (k_n n)) twoContigA twoContigB (prob n) S
            (rfSpanMergedWeight 2 n p (treeDepth (k_n n)) 0 1) ≤
          ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by
  let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin 2 × (Fin p → ℝ)) → (Fin 2 × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦ z.2 ∈ dyadicCell (fun _ ↦ 0) (fun _ ↦ 1) (splitCount θ) zStar.2
  have hbase := rfSquaredBias_asymptotic_of_cell (K := 2) (p := p) twoContig_lt
    (pmin := pmin) (c_p := 1) (Cw := 1 / 2) one_pos (by norm_num) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
    (fun n ↦ rfSpanMergedWeight 2 n p (treeDepth (k_n n)) 0 1) E
    (fun n θ i ↦ measurable_rfSpanMergedWeight 0 1 θ i)
    (fun n θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ twoContig_cell_bounds S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by ring)⟩

private lemma tendsto_bias_zero_of_rate_bound {f : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf0 : ∀ n, 0 ≤ f n) {k_n p_n ε : ℕ → ℝ} (hk : ∀ n, 1 < k_n n)
    (hp_pos : ∀ n, 0 < p_n n) (hp_le : ∀ n, p_n n ≤ 1)
    (hε_lim : Tendsto ε atTop (nhds 0))
    (hbd : ∀ n, 2 ≤ n → f n ≤ C * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4))
    (hp_log : Tendsto (fun n ↦ p_n n * Real.log (k_n n)) atTop atTop) :
    Tendsto f atTop (nhds 0) := by
  have hr := tendsto_rpow_logb_one_sub_three_quarters_zero hk hp_pos hp_le hp_log
  have hupp : Tendsto (fun n ↦ C * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ C * (1 + ε n)) atTop (nhds C) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hε_lim).const_mul C
    simpa only [mul_zero] using h1.mul hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (Eventually.of_forall hf0) ((eventually_ge_atTop (2 : ℕ)).mono hbd)

/-- **Unified Theorem 3 (`main.tex:400--413`)**: for `K = 2` clusters on `[0, 1/2]^p` and
`[1, 3/2]^p`, packages (i) Ensemble `(S/8)` and (ii) Merged `(S/4)` leading+diagonal bounds under
`k_n / n → 0`, full squared bias bounds under `k_n * Real.log k_n / n → 0`, and convergence to
`0` whenever `p_n * Real.log k_n → ∞`. -/
theorem theorem3_rf_uniform {p : ℕ} {k_n p_n : ℕ → ℝ}
    (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    (Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
              (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
              (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) ∧
      (Tendsto (fun n ↦ p_n n * Real.log (k_n n)) atTop atTop →
        Tendsto (fun n ↦
          rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB))
          atTop (nhds 0) ∧
        Tendsto (fun n ↦
          rfNonemptySquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB))
          atTop (nhds 0))) ∧
    (Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
              (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 8) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
              (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB) ≤
            ((S.card : ℝ) / 4) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) ∧
      (Tendsto (fun n ↦ p_n n * Real.log (k_n n)) atTop atTop →
        Tendsto (fun n ↦
          rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfUnifEnsembleWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB))
          atTop (nhds 0) ∧
        Tendsto (fun n ↦
          rfSquaredBias 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB (prob n) S
            (rfClusterMergedWeight 2 n p (treeDepth (k_n n)) twoClusterA twoClusterB))
          atTop (nhds 0))) := by
  have hS_lim : ∀ (f : ℕ → ℝ) (c : ℝ) (_hc : 0 ≤ c),
      (∀ n, 0 ≤ f n) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          f n ≤ ((S.card : ℝ) / c) * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)) →
      Tendsto (fun n ↦ p_n n * Real.log (k_n n)) atTop atTop →
      Tendsto f atTop (nhds 0) := by
    intro f c hc hf0 hbd hp_log
    by_cases hS : S = ∅
    · subst hS
      rcases hbd with ⟨ε, hε_lim, _, hle⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall hf0) ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
      simpa using hle n hn
    · rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨j₀, hj₀⟩
      rcases hbd with ⟨ε, hε_lim, _, hle⟩
      exact tendsto_bias_zero_of_rate_bound (by positivity) hf0 hk hp_pos
        (fun n ↦ (hp_le n j₀ hj₀).trans (prob n j₀).2.2) hε_lim hle hp_log
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hE := theorem3_rf_uniform_ensemble_nonempty hk hp_pos hlim prob hprob S hp_le
    have hM := theorem3_rf_uniform_merged_nonempty hk hp_pos hlim prob hprob S hp_le
    refine ⟨hE, hM, fun hp_log ↦ ⟨?_, ?_⟩⟩
    · exact hS_lim _ 8 (by norm_num) (fun _ ↦ rfNonemptySquaredBias_nonneg _ _ _ _ _) hE hp_log
    · exact hS_lim _ 4 (by norm_num) (fun _ ↦ rfNonemptySquaredBias_nonneg _ _ _ _ _) hM hp_log
  · have hE := theorem3_rf_uniform_ensemble_full hk hp_pos hlim prob hprob S hp_le
    have hM := theorem3_rf_uniform_merged_full hk hp_pos hlim prob hprob S hp_le
    refine ⟨hE, hM, fun hp_log ↦ ⟨?_, ?_⟩⟩
    · exact hS_lim _ 8 (by norm_num) (fun _ ↦ rfSquaredBias_nonneg _ _ _ _ _) hE hp_log
    · exact hS_lim _ 4 (by norm_num) (fun _ ↦ rfSquaredBias_nonneg _ _ _ _ _) hM hp_log

end Theorem3

end Papers.arxiv_2106_02589
