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

public import Papers.arxiv_2106_02589.RandomForestBiasAmbientCounterexample

/-!
# Centered Random Forest Bias under Covariate Shift (`arXiv:2106.02589`)

Formalization of Section 2.4, Appendices A.6--A.8, Remarks 4 & 6, Theorems 3 & 5, and
counterexamples to source-statement discrepancies from `arXiv:2106.02589`, all proved under
standard Lean axioms.

## Main declarations

* **Binomial inverse moments & Remark 4** (transitively exported from `RandomForestBiasPrelims`):
  `integral_inv_one_add_sq_binomial_le_two`, `integral_inv_one_add_sq_binomial_le_sharp`,
  `paper_binomial_inv_sq_counterexample`, `integral_two_pow_neg_two_mul_binomial_eq`,
  `integral_two_pow_neg_two_mul_binomial_le`, `remark4_dyadicBox_lebesgueMeasure`, and
  `remark4_exponent_counterexample`.
* **Theorem 3 (`main.tex:400--413`)** (transitively exported from `RandomForestBiasTheorem3` and
  `RandomForestBiasCounterexamples`): `theorem3_cell_cauchy_schwarz`,
  `theorem3_rf_uniform_ensemble_nonempty`, `theorem3_rf_uniform_ensemble_full`,
  `theorem3_rf_uniform_merged_nonempty`, `theorem3_rf_uniform_merged_full`,
  `theorem3_rf_uniform_contiguous_merged_nonempty`, `theorem3_rf_uniform_contiguous_merged_full`,
  unified `theorem3_rf_uniform`, and `theorem3_empty_cell_counterexample` at
  `k_n = n / Real.log (Real.log n)`.
* **Remark 6 (`main.tex:1157--1177`) & Theorem 5 (`main.tex:1138--1152`)**:
  `remark6_quantile_cell_width`, `theorem5_multiCluster_ensemble_nonempty`,
  `theorem5_multiCluster_ensemble_full`, `theorem5_multiCluster_merged_nonempty`,
  `theorem5_multiCluster_merged_full`, `theorem5_multiCluster_contiguous_merged_bounds`,
  `theorem5_multiCluster_bounds` (all `K = 2^r`, `r ≥ 1`, `ω > 0`), and (transitively exported from
  `RandomForestBiasAmbientCounterexample`) `theorem5_ambient_merged_counterexample` on `[0, 1/2]`
  and `[100, 100.5]`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_02589

open scoped Papers.arxiv_2106_02589

/-! ### Section 1: Remark 6 and Theorem 5 (Multi-Cluster Uniform Covariate Shift, `K = 2^r`) -/

section Remark6AndTheorem5

private lemma cdf_uniformMeasure_affine {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdf (TauCeti.Probability.uniformMeasure a b) (a + (b - a) * u) = u := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp
  · have hnot1 : ¬ a + (b - a) * u ≤ a := by nlinarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp
    · have hnot2 : ¬ b ≤ a + (b - a) * u := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
      field_simp [hba.ne']; ring

private lemma sum_cdf_uniformMeasure_contiguous {K : ℕ} (hK : 0 < K) (a₀ ω x : ℝ)
    (hω : 0 < ω) :
    (K : ℝ)⁻¹ * ∑ t : Fin K,
        cdf (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
          (a₀ + ((t : ℝ) + 1) * ω)) x =
      cdf (TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω)) x := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have ht_lt : ∀ t : Fin K, a₀ + (t : ℝ) * ω < a₀ + ((t : ℝ) + 1) * ω := fun t ↦ by linarith
  have htot_lt : a₀ < a₀ + (K : ℝ) * ω := by nlinarith
  simp_rw [TauCeti.Probability.cdf_uniformMeasure (ht_lt _),
    TauCeti.Probability.cdf_uniformMeasure htot_lt]
  by_cases hxa : x ≤ a₀
  · have hsum0 : ∑ t : Fin K, (if x ≤ a₀ + (t : ℝ) * ω then (0 : ℝ)
        else if a₀ + ((t : ℝ) + 1) * ω ≤ x then 1
        else (x - (a₀ + (t : ℝ) * ω)) / (a₀ + ((t : ℝ) + 1) * ω - (a₀ + (t : ℝ) * ω))) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        have hxt : x ≤ a₀ + (t : ℝ) * ω := hxa.trans (by nlinarith)
        simp [hxt]
    rw [hsum0, mul_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hxa h)]
  · push Not at hxa
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hxa))]
    by_cases hxb : a₀ + (K : ℝ) * ω ≤ x
    · have hsumK : ∑ t : Fin K, (if x ≤ a₀ + (t : ℝ) * ω then (0 : ℝ)
          else if a₀ + ((t : ℝ) + 1) * ω ≤ x then 1
          else (x - (a₀ + (t : ℝ) * ω)) /
            (a₀ + ((t : ℝ) + 1) * ω - (a₀ + (t : ℝ) * ω))) = (K : ℝ) := by
        have hterm : ∀ t : Fin K, (if x ≤ a₀ + (t : ℝ) * ω then (0 : ℝ)
            else if a₀ + ((t : ℝ) + 1) * ω ≤ x then 1
            else (x - (a₀ + (t : ℝ) * ω)) /
              (a₀ + ((t : ℝ) + 1) * ω - (a₀ + (t : ℝ) * ω))) = 1 := fun t ↦ by
          have ht1 : (t : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast t.isLt
          have hxt : a₀ + ((t : ℝ) + 1) * ω ≤ x := by nlinarith
          have hnot : ¬ x ≤ a₀ + (t : ℝ) * ω := by linarith
          simp [hnot, hxt]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      rw [hsumK, inv_mul_cancel₀ hK_pos.ne', ite_eq_left_iff.mpr (fun h ↦ absurd hxb h)]
    · push Not at hxb
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hxb))]
      let q : ℕ := Nat.floor ((x - a₀) / ω)
      have hq0 : 0 ≤ (x - a₀) / ω := div_nonneg (by linarith) hω.le
      have hq_lt : q < K := (Nat.floor_lt hq0).mpr (by rw [div_lt_iff₀ hω]; linarith)
      have hq_le : (q : ℝ) * ω ≤ x - a₀ := by
        rw [← le_div_iff₀ hω]; exact Nat.floor_le hq0
      have hlt_q1 : x - a₀ < ((q : ℝ) + 1) * ω := by
        rw [← div_lt_iff₀ hω]; exact Nat.lt_floor_add_one _
      have hterm : ∀ t : Fin K,
          (if x ≤ a₀ + (t : ℝ) * ω then (0 : ℝ)
           else if a₀ + ((t : ℝ) + 1) * ω ≤ x then 1
           else (x - (a₀ + (t : ℝ) * ω)) /
             (a₀ + ((t : ℝ) + 1) * ω - (a₀ + (t : ℝ) * ω))) =
          if t.1 < q then 1 else if t.1 = q then (x - (a₀ + (q : ℝ) * ω)) / ω else 0 :=
        fun t ↦ by
          rcases lt_trichotomy t.1 q with hlt | heq | hgt
          · have ht1 : (t : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
            have hle : a₀ + ((t : ℝ) + 1) * ω ≤ x := by nlinarith
            have hnot : ¬ x ≤ a₀ + (t : ℝ) * ω := by linarith
            simp [hnot, hle, hlt]
          · have heqR : ((t : ℕ) : ℝ) = (q : ℝ) := congrArg Nat.cast heq
            have hnotq : ¬ a₀ + ((q : ℝ) + 1) * ω ≤ x := by linarith
            have hden : a₀ + ((q : ℝ) + 1) * ω - (a₀ + (q : ℝ) * ω) = ω := by ring
            rw [heqR, heq]
            by_cases hxeq : x ≤ a₀ + (q : ℝ) * ω
            · have heqx : x = a₀ + (q : ℝ) * ω := by linarith
              simp [heqx]
            · simp [hxeq, hnotq, hden]
          · have hq1 : (q : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
            have hle : x ≤ a₀ + (t : ℝ) * ω := by nlinarith
            have hnot1 : ¬ t.1 < q := not_lt.mpr hgt.le
            have hnot2 : t.1 ≠ q := ne_of_gt hgt
            simp [hle, hnot1, hnot2]
      simp_rw [hterm]
      have hsum_q :
          (∑ t : Fin K, if t.1 < q then (1 : ℝ) else if t.1 = q then
              (x - (a₀ + (q : ℝ) * ω)) / ω else 0) =
            (q : ℝ) + (x - (a₀ + (q : ℝ) * ω)) / ω := by
        let qFin : Fin K := ⟨q, hq_lt⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ qFin),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hlt_eq :
            ∑ t ∈ Finset.univ.erase qFin,
                (if t.1 < q then (1 : ℝ) else if t.1 = q then
                  (x - (a₀ + (q : ℝ) * ω)) / ω else 0) =
              ∑ _t ∈ (Finset.univ.erase qFin).filter (fun t : Fin K ↦ t.1 < q), (1 : ℝ) := by
          have hcongr :
              ∑ t ∈ Finset.univ.erase qFin,
                  (if t.1 < q then (1 : ℝ) else if t.1 = q then
                    (x - (a₀ + (q : ℝ) * ω)) / ω else 0) =
                ∑ t ∈ Finset.univ.erase qFin, if t.1 < q then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hne : t.1 ≠ q := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
            simp [hne]
          rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hcard : ((Finset.univ.erase qFin).filter (fun t : Fin K ↦ t.1 < q)).card = q := by
          trans (Finset.range q).card
          · refine Finset.card_bij (fun t _ ↦ t.1)
              (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
            have hmq : m < q := Finset.mem_range.mp hm
            refine ⟨⟨m, hmq.trans hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h ↦ hmq.ne (congrArg Fin.val h), Finset.mem_univ _⟩, hmq⟩, rfl⟩
          · exact Finset.card_range q
        rw [hlt_eq, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, add_comm]
      rw [hsum_q]
      field_simp [hK_pos.ne', hω.ne']
      ring

/-- **Remark 6 (`main.tex:1157--1177`)**: for any `Unif(a, b)` of width `ω = b - a > 0`, the inverse
CDF `F⁻¹(u) = a + ω * u` gives quantile-transformed dyadic cell endpoints of exact width
`ω * 2^(-K_nj)`; and for any `K = 2^r` contiguous equal-width uniform clusters
`Unif(a₀ + t * ω, a₀ + (t + 1) * ω)`, the equal-weight mixture equals `Unif(a₀, a₀ + K * ω)` and
its quantile-transformed dyadic cells have exact width `(K * ω) * 2^(-K_nj)`. -/
theorem remark6_quantile_cell_width {a b : ℝ} (hab : a < b) :
    let ω := b - a
    (∀ u ∈ Set.Icc (0 : ℝ) 1, cdf (TauCeti.Probability.uniformMeasure a b) (a + ω * u) = u) ∧
    (∀ (K_nj : ℕ) (u : ℝ),
      let t_nj := (dyadicIndex K_nj u : ℝ) / (2 : ℝ) ^ K_nj
      let s_nj := ((dyadicIndex K_nj u : ℝ) + 1) / (2 : ℝ) ^ K_nj
      cdf (TauCeti.Probability.uniformMeasure a b) (dyadicLeftEndpoint a ω K_nj u) = t_nj ∧
      cdf (TauCeti.Probability.uniformMeasure a b) (dyadicRightEndpoint a ω K_nj u) = s_nj ∧
      dyadicRightEndpoint a ω K_nj u - dyadicLeftEndpoint a ω K_nj u =
        ω * (2 : ℝ) ^ (-(K_nj : ℤ))) ∧
    (∀ (r : ℕ) (a₀ : ℝ) (K_nj : ℕ) (u : ℝ),
      let K := 2 ^ r
      let μ_mix : Measure ℝ := ∑ t : Fin K, ((K : ℝ≥0∞)⁻¹) •
        TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω)
      (∀ x : ℝ, (K : ℝ)⁻¹ * ∑ t : Fin K,
        cdf (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
          (a₀ + ((t : ℝ) + 1) * ω)) x =
          cdf (TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω)) x) ∧
      μ_mix = TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω) ∧
      dyadicRightEndpoint a₀ ((K : ℝ) * ω) K_nj u -
          dyadicLeftEndpoint a₀ ((K : ℝ) * ω) K_nj u =
        ((K : ℝ) * ω) * (2 : ℝ) ^ (-(K_nj : ℤ))) := by
  intro ω
  have hω : 0 < ω := sub_pos.mpr hab
  refine ⟨fun u hu ↦ cdf_uniformMeasure_affine hab hu, fun K_nj u ↦ ?_, fun r a₀ K_nj u ↦ ?_⟩
  · intro t_nj s_nj
    have ht0 : 0 ≤ t_nj := by positivity
    have hs1 : s_nj ≤ 1 := by
      have hlt : dyadicIndex K_nj u < 2 ^ K_nj := dyadicIndex_lt K_nj u
      have hle : (dyadicIndex K_nj u : ℝ) + 1 ≤ (2 : ℝ) ^ K_nj := by exact_mod_cast hlt
      exact (div_le_one (by positivity)).mpr hle
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K_nj := by positivity
    have ht1 : t_nj ≤ 1 := le_trans (by
      have : (dyadicIndex K_nj u : ℝ) ≤ (dyadicIndex K_nj u : ℝ) + 1 := by linarith
      exact div_le_div_of_nonneg_right this hpow_pos.le) hs1
    have hs0 : 0 ≤ s_nj := by positivity
    refine ⟨?_, ?_, dyadicRightEndpoint_sub_left a ω K_nj u⟩
    · rw [dyadicLeftEndpoint_def]; exact cdf_uniformMeasure_affine hab ⟨ht0, ht1⟩
    · rw [dyadicRightEndpoint_def]; exact cdf_uniformMeasure_affine hab ⟨hs0, hs1⟩
  · intro K μ_mix
    have hK : 0 < K := Nat.pos_of_ne_zero (pow_ne_zero r two_ne_zero)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hcdf_sum : ∀ x : ℝ, (K : ℝ)⁻¹ * ∑ t : Fin K,
        cdf (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
          (a₀ + ((t : ℝ) + 1) * ω)) x =
        cdf (TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω)) x := fun x ↦
      sum_cdf_uniformMeasure_contiguous hK a₀ ω x hω
    have ht_lt : ∀ t : Fin K, a₀ + (t : ℝ) * ω < a₀ + ((t : ℝ) + 1) * ω := fun t ↦ by linarith
    have hprob_t : ∀ t : Fin K, IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω) (a₀ + ((t : ℝ) + 1) * ω)) :=
      fun t ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (ht_lt t)
    have hprob_mix : IsProbabilityMeasure μ_mix := by
      constructor
      have hsum_u : ∀ s : Finset (Fin K),
          (∑ t ∈ s, ((K : ℝ≥0∞)⁻¹) •
            TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
              (a₀ + ((t : ℝ) + 1) * ω)) Set.univ =
            ∑ _t ∈ s, (K : ℝ≥0∞)⁻¹ := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert t s ht ih =>
          rw [Finset.sum_insert ht, add_apply, ih, Finset.sum_insert ht,
            smul_apply, smul_eq_mul, measure_univ, mul_one]
      dsimp only [μ_mix]
      rw [hsum_u Finset.univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top K)
    have hprob_tot : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by nlinarith)
    have hmix_eq : μ_mix = TauCeti.Probability.uniformMeasure a₀ (a₀ + (K : ℝ) * ω) := by
      rw [← Measure.cdf_eq_iff]
      ext x
      rw [cdf_eq_real, Measure.real]
      have hsum_iic : ∀ s : Finset (Fin K),
          (∑ t ∈ s, ((K : ℝ≥0∞)⁻¹) •
            TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
              (a₀ + ((t : ℝ) + 1) * ω)) (Set.Iic x) =
            ∑ t ∈ s, ((K : ℝ≥0∞)⁻¹) *
              TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
                (a₀ + ((t : ℝ) + 1) * ω) (Set.Iic x) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert t s ht ih =>
          rw [Finset.sum_insert ht, add_apply, ih, Finset.sum_insert ht,
            smul_apply, smul_eq_mul]
      have hmix_iic : μ_mix (Set.Iic x) = ∑ t : Fin K, ((K : ℝ≥0∞)⁻¹) *
          TauCeti.Probability.uniformMeasure (a₀ + (t : ℝ) * ω)
            (a₀ + ((t : ℝ) + 1) * ω) (Set.Iic x) := hsum_iic Finset.univ
      rw [hmix_iic, ENNReal.toReal_sum (fun t _ ↦ ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hK.ne')) (measure_ne_top _ _)),
        ← hcdf_sum x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, cdf_eq_real, Measure.real]
    exact ⟨hcdf_sum, hmix_eq, dyadicRightEndpoint_sub_left a₀ ((K : ℝ) * ω) K_nj u⟩

/-- **Theorem 5(i), Multi-Cluster Ensemble leading+diag squared bias (`main.tex:1138--1152`)**:
for any `K = 2^r` (`r ≥ 1`), equal cluster width `ω > 0`, and `k_n / n → 0`,
`rfNonemptySquaredBias` for `rfClusterGatedEnsembleWeight` (and for `rfUnifEnsembleWeight` when
clusters are pairwise disjoint) is bounded by
`(K / 4) * ω ^ 2 * S.card * k_n ^ logb 2 (1 - 3 * p_n / 4) * (1 + ε n)`. -/
theorem theorem5_multiCluster_ensemble_nonempty {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) ∧
    (Pairwise (fun s t : Fin (2 ^ r) ↦
        Disjoint (unifClusterBox (p := p) a b s) (unifClusterBox a b t)) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin (2 ^ r), a t < b t := fun t ↦ by linarith [hwidth t]
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hK1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ r)
  let pmin : ℕ → ℝ := fun n ↦ ((2 ^ r : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin (2 ^ r) × (Fin p → ℝ)) → (Fin (2 ^ r) × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  have hgated : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by
    have hbase := rfNonempty_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
      (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω / 2)
      (by positivity) (by positivity) hk hp_pos
      (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun n ↦ rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
      (fun n θ i ↦ measurable_rfClusterGatedEnsembleWeight a b θ i)
      (fun n θ zStar D i ↦ bdd_rfClusterGatedEnsembleWeight a b θ zStar D i)
      (fun n zStar hzStar ↦ ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
        hω hwidth S (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b)
        (fun _ _ _ _ _ ↦ rfl) zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
    have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
    have hC_le : (ω / 2) ^ 2 ≤ (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 := by
      have heq : (ω / 2) ^ 2 = (1 / 4 : ℝ) * ω ^ 2 := by ring
      rw [heq]; gcongr
    calc
      (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
          ≤ (S.card : ℝ) * ((((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2) * (1 + ε n) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
      _ = (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring
  refine ⟨hgated, fun hdisj ↦ ?_⟩
  have hunif := rfNonempty_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
    (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω / 2)
    (by positivity) (by positivity) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
    (fun n ↦ rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
    (fun n θ i ↦ measurable_rfUnifEnsembleWeight a b θ i)
    (fun n θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
    (fun n zStar hzStar ↦ ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
      hω hwidth S (rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b)
      (fun z hz D θ i ↦ by
        have hzbox : z.2 ∈ unifClusterBox (p := p) a b z.1 := by
          rw [unifClusterBox_def, Set.mem_univ_pi]; exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
        exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
      zStar hzStar)
  rcases hunif with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
  have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
  have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
  have hC_le : (ω / 2) ^ 2 ≤ (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 := by
    have heq : (ω / 2) ^ 2 = (1 / 4 : ℝ) * ω ^ 2 := by ring
    rw [heq]; gcongr
  calc
    (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
        ≤ (S.card : ℝ) * ((((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2) * (1 + ε n) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
    _ = (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
          k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring

/-- **Theorem 5(i), Multi-Cluster Ensemble full squared bias (`main.tex:1138--1152`)**: under
`k_n * Real.log k_n / n → 0`, `rfSquaredBias` for `rfClusterGatedEnsembleWeight` (and for
`rfUnifEnsembleWeight` when pairwise disjoint) satisfies the `(K / 4) * ω ^ 2 * S * k_n^(...)`
bound for all `K = 2^r` (`r ≥ 1`), `ω > 0`. -/
theorem theorem5_multiCluster_ensemble_full {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) ∧
    (Pairwise (fun s t : Fin (2 ^ r) ↦
        Disjoint (unifClusterBox (p := p) a b s) (unifClusterBox a b t)) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin (2 ^ r), a t < b t := fun t ↦ by linarith [hwidth t]
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hK1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ r)
  let pmin : ℕ → ℝ := fun n ↦ ((2 ^ r : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin (2 ^ r) × (Fin p → ℝ)) → (Fin (2 ^ r) × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.1 = zStar.1 ∧ zStar.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ unifClusterBox (p := p) a b zStar.1 ∧
        z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  have hgated : ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by
    have hbase := rfSquaredBias_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
      (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω / 2)
      (by positivity) (by positivity) hk hp_pos
      (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
      (fun n ↦ rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
      (fun n θ i ↦ measurable_rfClusterGatedEnsembleWeight a b θ i)
      (fun n θ zStar D i ↦ bdd_rfClusterGatedEnsembleWeight a b θ zStar D i)
      (fun n zStar hzStar ↦ ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
        hω hwidth S (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b)
        (fun _ _ _ _ _ ↦ rfl) zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
    have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
    have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
    have hC_le : (ω / 2) ^ 2 ≤ (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 := by
      have heq : (ω / 2) ^ 2 = (1 / 4 : ℝ) * ω ^ 2 := by ring
      rw [heq]; gcongr
    calc
      (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
          ≤ (S.card : ℝ) * ((((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2) * (1 + ε n) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
      _ = (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring
  refine ⟨hgated, fun hdisj ↦ ?_⟩
  have hunif := rfSquaredBias_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
    (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω / 2)
    (by positivity) (by positivity) hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
    (fun n ↦ rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
    (fun n θ i ↦ measurable_rfUnifEnsembleWeight a b θ i)
    (fun n θ zStar D i ↦ bdd_rfUnifEnsembleWeight_of_disjoint hdisj θ zStar D i)
    (fun n zStar hzStar ↦ ensemble_cell_bounds (n := n) (L := treeDepth (k_n n))
      hω hwidth S (rfUnifEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b)
      (fun z hz D θ i ↦ by
        have hzbox : z.2 ∈ unifClusterBox (p := p) a b z.1 := by
          rw [unifClusterBox_def, Set.mem_univ_pi]; exact fun k ↦ Set.Ioo_subset_Ioc_self (hz k)
        exact rfUnifEnsembleWeight_eq_gated hdisj hzbox D θ i)
      zStar hzStar)
  rcases hunif with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
  have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
  have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
  have hC_le : (ω / 2) ^ 2 ≤ (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 := by
    have heq : (ω / 2) ^ 2 = (1 / 4 : ℝ) * ω ^ 2 := by ring
    rw [heq]; gcongr
  calc
    (S.card : ℝ) * (ω / 2) ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
        ≤ (S.card : ℝ) * ((((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2) * (1 + ε n) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
    _ = (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
          k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring

/-- **Theorem 5(ii), Multi-Cluster Merged leading+diag squared bias (`main.tex:1138--1152`)**:
under `k_n / n → 0` and Remark 6 within-cluster quantile cells (`rfClusterMergedWeight`),
`rfNonemptySquaredBias` is bounded by `4 ^ (r - 1) * ω ^ 2 * S * k_n ^ logb 2 (1 - 3 * p_n / 4) *
(1 + ε n)` for all `K = 2^r` (`r ≥ 1`), `ω > 0`. -/
theorem theorem5_multiCluster_merged_nonempty {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin (2 ^ r), a t < b t := fun t ↦ by linarith [hwidth t]
  let pmin : ℕ → ℝ := fun n ↦ ((2 ^ r : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin (2 ^ r) × (Fin p → ℝ)) → (Fin (2 ^ r) × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  have hbase := rfNonempty_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
    (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω) (by positivity) hω.le hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
    (fun n ↦ rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
    (fun n θ i ↦ measurable_rfClusterMergedWeight a b θ i)
    (fun n θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2 ^ r) (n := n) (p := p)
      (L := treeDepth (k_n n)) (a := a) (b := b) hω hwidth S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((r : ℤ) - 1) :=
    one_le_zpow₀ (by norm_num) (by omega)
  have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
  have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
  have hC_le : ω ^ 2 ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := by
    calc ω ^ 2 = 1 * ω ^ 2 := (one_mul _).symm
      _ ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ω)
  calc
    (S.card : ℝ) * ω ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
        ≤ (S.card : ℝ) * ((4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2) * (1 + ε n) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
    _ = (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
          k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring

/-- **Theorem 5(ii), Multi-Cluster Merged full squared bias (`main.tex:1138--1152`)**: under
`k_n * Real.log k_n / n → 0` and Remark 6 within-cluster quantile cells, `rfSquaredBias` for
`rfClusterMergedWeight` is bounded by `4 ^ (r - 1) * ω ^ 2 * S * k_n ^ logb 2 (1 - 3 * p_n / 4) *
(1 + ε n)`. -/
theorem theorem5_multiCluster_merged_full {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (hlim : Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0))
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, 2 ≤ n →
        rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
            (rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
          (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin (2 ^ r), a t < b t := fun t ↦ by linarith [hwidth t]
  let pmin : ℕ → ℝ := fun n ↦ ((2 ^ r : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin (2 ^ r) × (Fin p → ℝ)) → (Fin (2 ^ r) × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ a zStar.1) (fun _ ↦ ω) (splitCount θ) zStar.2
  have hbase := rfSquaredBias_asymptotic_of_cell (K := 2 ^ r) (p := p) hab
    (pmin := pmin) (c_p := ((2 ^ r : ℕ) : ℝ)⁻¹) (Cw := ω) (by positivity) hω hk hp_pos
    (fun n ↦ by dsimp only [pmin]; rfl) hlim prob hprob S hp_le
    (fun n ↦ rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) E
    (fun n θ i ↦ measurable_rfClusterMergedWeight a b θ i)
    (fun n θ zStar D i ↦ by rw [rfClusterMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
    (fun n zStar hzStar ↦ withinCluster_merged_cell_bounds (K := 2 ^ r) (n := n) (p := p)
      (L := treeDepth (k_n n)) (a := a) (b := b) hω hwidth S zStar hzStar)
  rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
  refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans ?_⟩
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((r : ℤ) - 1) := one_le_zpow₀ (by norm_num) (by omega)
  have hS_nn : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h1ε : 0 ≤ 1 + ε n := by linarith [hε_nn n]
  have hrpow : 0 ≤ k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans (hk n)) _).le
  have hC_le : ω ^ 2 ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := by
    calc ω ^ 2 = 1 * ω ^ 2 := (one_mul _).symm
      _ ≤ (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ω)
  calc
    (S.card : ℝ) * ω ^ 2 * (1 + ε n) * k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4)
        ≤ (S.card : ℝ) * ((4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2) * (1 + ε n) *
            k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) := by gcongr
    _ = (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
          k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n) := by ring

/-- **Theorem 5(ii) on contiguous clusters `[a₀, a₀ + K * ω]`**: when the `K = 2^r` clusters form
contiguous equal-width intervals `a t = a₀ + t * ω`, `b t = a₀ + (t + 1) * ω`, the ambient
Merged forest `rfSpanMergedWeight` over `[a₀, a₀ + K * ω]` achieves the exact
`4 ^ (r - 1) * ω ^ 2 * S * k_n ^ logb 2 (1 - 3 * p_n / 4) * (1 + ε n)` upper bound for
leading+diagonal squared bias under `k_n / n → 0` and for full squared bias under
`k_n * Real.log k_n / n → 0`. -/
theorem theorem5_multiCluster_contiguous_merged_bounds {r p : ℕ} (hr : 1 ≤ r) (a₀ ω : ℝ)
    (hω : 0 < ω) {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    let K := 2 ^ r
    let a : Fin K → ℝ := fun t ↦ a₀ + (t : ℝ) * ω
    let b : Fin K → ℝ := fun t ↦ a₀ + ((t : ℝ) + 1) * ω
    (Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias K n p (treeDepth (k_n n)) a b (prob n) S
              (rfSpanMergedWeight K n p (treeDepth (k_n n)) a₀ ((K : ℝ) * ω)) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) ∧
    (Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0) →
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias K n p (treeDepth (k_n n)) a b (prob n) S
              (rfSpanMergedWeight K n p (treeDepth (k_n n)) a₀ ((K : ℝ) * ω)) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) := by
  intro K a b
  have : NeZero K := ⟨pow_ne_zero r two_ne_zero⟩
  have hab : ∀ t : Fin K, a t < b t := fun t ↦ by dsimp only [a, b]; linarith
  let pmin : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(treeDepth (k_n n) : ℤ))
  let Cw : ℝ := (2 : ℝ) ^ ((r : ℤ) - 1) * ω
  have hCw_pos : 0 < Cw := by positivity
  have hCw_sq : Cw ^ 2 = (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 := by
    dsimp only [Cw]
    rw [mul_pow, ← zpow_natCast, ← zpow_mul,
      show ((r : ℤ) - 1) * ((2 : ℕ) : ℤ) = (2 : ℤ) * ((r : ℤ) - 1) by ring, zpow_mul,
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  let E : ∀ n, (Fin (treeDepth (k_n n)) → Fin p) →
      (Fin K × (Fin p → ℝ)) → (Fin K × (Fin p → ℝ)) → Prop :=
    fun n θ zStar z ↦
      z.2 ∈ dyadicCell (fun _ ↦ a₀) (fun _ ↦ (K : ℝ) * ω) (splitCount θ) zStar.2
  refine ⟨fun hlim ↦ ?_, fun hlim ↦ ?_⟩
  · have hbase := rfNonempty_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := 1) (Cw := Cw) one_pos hCw_pos.le hk hp_pos
      (fun n ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
      (fun n ↦ rfSpanMergedWeight K n p (treeDepth (k_n n)) a₀ ((K : ℝ) * ω)) E
      (fun n θ i ↦ measurable_rfSpanMergedWeight a₀ ((K : ℝ) * ω) θ i)
      (fun n θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun n zStar hzStar ↦ contiguousSpan_merged_cell_bounds (n := n) hr a₀ ω hω S zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by rw [hCw_sq]; ring)⟩
  · have hbase := rfSquaredBias_asymptotic_of_cell (K := K) (p := p) hab
      (pmin := pmin) (c_p := 1) (Cw := Cw) one_pos hCw_pos hk hp_pos
      (fun n ↦ by dsimp only [pmin]; rw [one_mul]) hlim prob hprob S hp_le
      (fun n ↦ rfSpanMergedWeight K n p (treeDepth (k_n n)) a₀ ((K : ℝ) * ω)) E
      (fun n θ i ↦ measurable_rfSpanMergedWeight a₀ ((K : ℝ) * ω) θ i)
      (fun n θ zStar D i ↦ by rw [rfSpanMergedWeight_def]; exact bdd_rfMergedWeight _ _ i)
      (fun n zStar hzStar ↦ contiguousSpan_merged_cell_bounds (n := n) hr a₀ ω hω S zStar hzStar)
    rcases hbase with ⟨ε, hε_lim, hε_nn, hbd⟩
    refine ⟨ε, hε_lim, hε_nn, fun n hn ↦ (hbd n hn).trans_eq (by rw [hCw_sq]; ring)⟩

/-- **Unified Theorem 5 (`main.tex:1138--1152`)**: for any `K = 2^r` (`r ≥ 1`) and equal
cluster width `ω > 0`, establishes both (i) Ensemble `(K / 4) * ω ^ 2 * S * k_n^(...) * (1 + ε)`
and (ii) Merged `4 ^ (r - 1) * ω ^ 2 * S * k_n^(...) * (1 + ε)` bounds for leading+diagonal squared
bias under `k_n / n → 0` and full squared bias under `k_n * Real.log k_n / n → 0`. -/
theorem theorem5_multiCluster_bounds {r : ℕ} (hr : 1 ≤ r) {p : ℕ}
    {a b : Fin (2 ^ r) → ℝ} {ω : ℝ} (hω : 0 < ω) (hwidth : ∀ t : Fin (2 ^ r), b t - a t = ω)
    {k_n p_n : ℕ → ℝ} (hk : ∀ n, 1 < k_n n) (hp_pos : ∀ n, 0 < p_n n)
    (prob : ℕ → Fin p → unitInterval) (hprob : ∀ n, ∑ j : Fin p, (prob n j : ℝ) = 1)
    (S : Finset (Fin p)) (hp_le : ∀ n, ∀ j ∈ S, p_n n ≤ (prob n j : ℝ)) :
    (Tendsto (fun n : ℕ ↦ k_n n / (n : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfNonemptySquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n))) ∧
    (Tendsto (fun n : ℕ ↦ k_n n * Real.log (k_n n) / (n : ℝ)) atTop (nhds 0) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfClusterGatedEnsembleWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (((2 ^ r : ℕ) : ℝ) / 4) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n)) ∧
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ (∀ n, 0 ≤ ε n) ∧
        ∀ n, 2 ≤ n →
          rfSquaredBias (2 ^ r) n p (treeDepth (k_n n)) a b (prob n) S
              (rfClusterMergedWeight (2 ^ r) n p (treeDepth (k_n n)) a b) ≤
            (4 : ℝ) ^ ((r : ℤ) - 1) * ω ^ 2 * (S.card : ℝ) *
              k_n n ^ Real.logb 2 (1 - 3 * p_n n / 4) * (1 + ε n))) :=
  ⟨fun hlim ↦ ⟨(theorem5_multiCluster_ensemble_nonempty hr hω hwidth hk hp_pos hlim prob hprob S
      hp_le).1,
    theorem5_multiCluster_merged_nonempty hr hω hwidth hk hp_pos hlim prob hprob S hp_le⟩,
   fun hlim ↦ ⟨(theorem5_multiCluster_ensemble_full hr hω hwidth hk hp_pos hlim prob hprob S
      hp_le).1,
    theorem5_multiCluster_merged_full hr hω hwidth hk hp_pos hlim prob hprob S hp_le⟩⟩

end Remark6AndTheorem5

end Papers.arxiv_2106_02589
