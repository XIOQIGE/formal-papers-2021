module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetRepresentation
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Order-Statistic Formula and Strong Law for Choquet Risk Measures

This module formalizes the concluding L-statistic formula and strong law of large numbers from
Section 4 (`lines 317–320`) of Freddy Delbaen's *Law of Large Numbers for Risk Measures*
(`arXiv:2109.10612`):

* **Order statistics (`TauCeti.orderStatistic`)**: For a finite sample $x : \mathrm{Fin}\,n \to
  \mathbb{R}$, $\xi_{[n:k+1]} = \mathrm{TauCeti.orderStatistic}\,k\,x =
  x(\mathrm{Tuple.sort}\,x\,k)$ is the $(k+1)$-st order statistic in nondecreasing order.
* **Empirical Choquet integral identity (`empiricalQuantile_integral_deriv_eq_orderStat_sum`)**:
  For every $n \ge 1$ and convex distortion function $f$,
  $$\int_0^1 q_n(t)\,f'(t)\,dt = \xi_{[n:1]}\,f\!\left(\frac{1}{n}\right) +
    \sum_{k=1}^{n-1} \xi_{[n:k+1]}\,\left(f\!\left(\frac{k+1}{n}\right) -
    f\!\left(\frac{k}{n}\right)\right).$$
* **Strong law for Choquet risk measures (`ae_tendsto_orderStat_choquetRisk`)**: If
  $f' \in L^\Phi(0, 1)$ and $(\xi_n)_{n \ge 0}$ is an i.i.d. sequence in $L^\Psi$, then by
  law invariance of $\mathcal{S}_f$ (`choquetScenarioSet_isLawInvariant`) and Theorem 3
  (`ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz`), almost surely the L-statistic
  converges to $\rho_{\mathcal{S}_f}(\xi_0) = \int_0^1 q(t)\,f'(t)\,dt$.

## Main declarations

* `Papers.arxiv_2109_10612.empiricalMeasure_quantile_eq_orderStat`
* `Papers.arxiv_2109_10612.empiricalQuantile_integral_deriv_eq_orderStat_sum`
* `Papers.arxiv_2109_10612.ae_tendsto_orderStat_choquetRisk`

## Source correspondence

* `main.tex`, Section 4 (`lines 317–320`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section OrderStatistics

private lemma empiricalMeasure_cdf_eq {n : ℕ} (x : ℕ → ℝ) (y : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) y =
      ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun i : Fin (n + 1) ↦ x i ≤ y)).card / ((n + 1 : ℕ) : ℝ) := by
  rw [← empiricalCdf_def, empiricalCdf_apply]
  have hsum : ∑ i ∈ Finset.range (n + 1), (Iic y).indicator (1 : ℝ → ℝ) (x i) =
      ((Finset.univ : Finset (Fin (n + 1))).filter (fun i : Fin (n + 1) ↦ x i ≤ y)).card := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Iic y).indicator (1 : ℝ → ℝ) (x i)) (n + 1)]
    have hpt : ∀ i : Fin (n + 1),
        (Iic y).indicator (1 : ℝ → ℝ) (x i) = if x i ≤ y then 1 else 0 := by
      intro i
      by_cases hi : x i ≤ y
      · simp [hi]
      · simp [hi]
    simp_rw [hpt, Finset.sum_boole]
  rw [hsum, inv_mul_eq_div]

/-- On the open cell `(k / (n + 1), (k + 1) / (n + 1))`, the empirical quantile equals
`TauCeti.orderStatistic k (fun i : Fin (n + 1) ↦ x i)`. -/
theorem empiricalMeasure_quantile_eq_orderStat {n : ℕ} (x : ℕ → ℝ) (k : Fin (n + 1)) {t : ℝ}
    (ht_lo : (k : ℝ) / ((n + 1 : ℕ) : ℝ) < t)
    (ht_hi : t < ((k : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ).quantile t =
      TauCeti.orderStatistic k (fun i : Fin (n + 1) ↦ x i) := by
  let xfin : Fin (n + 1) → ℝ := fun i ↦ x i
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort xfin
  let μ : Measure ℝ := (TauCeti.Probability.empiricalMeasure x n : Measure ℝ)
  have hmono : Monotone (fun j : Fin (n + 1) ↦ TauCeti.orderStatistic j xfin) := by
    intro i j hij
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort xfin hij
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht_lo
  have ht1 : t < 1 := by
    refine ht_hi.trans_le ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n + 1)
  have hcdf_card : ∀ y : ℝ,
      cdf μ y = ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j : Fin (n + 1) ↦ TauCeti.orderStatistic j xfin ≤ y)).card / ((n + 1 : ℕ) : ℝ) := by
    intro y
    rw [empiricalMeasure_cdf_eq x y]
    congr 2
    refine Finset.card_bij (fun (i : Fin (n + 1)) _ ↦ σ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [TauCeti.orderStatistic_def, σ, xfin] using hi
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply j⟩
      simpa [TauCeti.orderStatistic_def, σ, xfin] using hj
  apply le_antisymm
  · rw [Measure.quantile_le_iff μ ht0 ht1, hcdf_card (TauCeti.orderStatistic k xfin)]
    have hsub : Finset.Iic k ⊆
        (Finset.univ : Finset (Fin (n + 1))).filter
          (fun j ↦ TauCeti.orderStatistic j xfin ≤ TauCeti.orderStatistic k xfin) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono hj⟩
    have hcard : (k : ℕ) + 1 ≤
        ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun j ↦ TauCeti.orderStatistic j xfin ≤ TauCeti.orderStatistic k xfin)).card := by
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    have hle_div : ((k : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun j ↦ TauCeti.orderStatistic j xfin ≤ TauCeti.orderStatistic k xfin)).card /
            ((n + 1 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast hcard
    exact ht_hi.le.trans hle_div
  · refine le_of_forall_lt fun y hy ↦ ?_
    by_contra hlt
    push Not at hlt
    have hle := (Measure.quantile_le_iff μ ht0 ht1).mp hlt
    rw [hcdf_card y] at hle
    have hsub : (Finset.univ : Finset (Fin (n + 1))).filter
        (fun j ↦ TauCeti.orderStatistic j xfin ≤ y) ⊆ Finset.Iio k := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hkj
      rw [not_lt] at hkj
      have h1 : TauCeti.orderStatistic k xfin ≤ TauCeti.orderStatistic j xfin := hmono hkj
      linarith [hj.2]
    have hcard : ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j ↦ TauCeti.orderStatistic j xfin ≤ y)).card ≤ (k : ℕ) := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    have hdiv_le : ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j ↦ TauCeti.orderStatistic j xfin ≤ y)).card / ((n + 1 : ℕ) : ℝ) ≤
        (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast hcard
    linarith [ht_lo, hle, hdiv_le]

private lemma empiricalMeasure_quantile_bdd (x : ℕ → ℝ) (n : ℕ) :
    let M : ℝ :=
      ((Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
        fun i : Fin (n + 1) ↦ |x i|) + 1
    ∀ t ∈ Ioo (0 : ℝ) 1,
      |(TauCeti.Probability.empiricalMeasure x n : Measure ℝ).quantile t| ≤ M := by
  intro M t ht
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hmem : ∀ i : Fin (n + 1), |x i| ≤ M := fun i ↦
    (Finset.le_sup' (fun j : Fin (n + 1) ↦ |x j|) (Finset.mem_univ i)).trans (by linarith)
  rw [abs_le]
  constructor
  · refine le_of_forall_lt fun y hy ↦ ?_
    by_contra hlt
    push Not at hlt
    have hle := (Measure.quantile_le_iff _ ht.1 ht.2).mp hlt
    rw [empiricalMeasure_cdf_eq x y] at hle
    have hemp : (Finset.univ : Finset (Fin (n + 1))).filter
        (fun i : Fin (n + 1) ↦ x i ≤ y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      have := (abs_le.mp (hmem i)).1
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hle
    linarith [ht.1]
  · rw [Measure.quantile_le_iff _ ht.1 ht.2, empiricalMeasure_cdf_eq x M]
    have huniv : (Finset.univ : Finset (Fin (n + 1))).filter
        (fun i : Fin (n + 1) ↦ x i ≤ M) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro i _
      exact (abs_le.mp (hmem i)).2
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    change (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≥ t
    rw [div_self hN_pos.ne']
    exact ht.2.le

/-- **Delbaen Section 4 (`line 318`, L-statistic identity)**: For any sample `x : ℕ → ℝ`, `n : ℕ`
(corresponding to sample size `N = n + 1 ≥ 1`), and convex distortion `f`,
$$\int_0^1 q_N(t)\,f'(t)\,dt = \xi_{[N:1]}\,f\!\left(\frac{1}{N}\right) +
  \sum_{k=1}^{N-1} \xi_{[N:k+1]}\,\left(f\!\left(\frac{k+1}{N}\right) -
  f\!\left(\frac{k}{N}\right)\right).$$ -/
theorem empiricalQuantile_integral_deriv_eq_orderStat_sum {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    (x : ℕ → ℝ) (n : ℕ) :
    ∫ t, (TauCeti.Probability.empiricalMeasure x n : Measure ℝ).quantile t *
        distortionDeriv f t ∂unitProbMeasure =
      TauCeti.orderStatistic ⟨0, Nat.succ_pos n⟩ (fun i : Fin (n + 1) ↦ x i) *
          f (1 / ((n + 1 : ℕ) : ℝ)) +
        ∑ k : Fin n,
          TauCeti.orderStatistic ⟨k + 1, Nat.succ_lt_succ k.2⟩ (fun i : Fin (n + 1) ↦ x i) *
            (f (((k : ℕ) + 2 : ℝ) / ((n + 1 : ℕ) : ℝ)) -
              f (((k : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  let xfin : Fin (n + 1) → ℝ := fun i ↦ x i
  let q : ℝ → ℝ := (TauCeti.Probability.empiricalMeasure x n : Measure ℝ).quantile
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by positivity
  let cell : Fin (n + 1) → Set ℝ :=
    fun k ↦ Ioo ((k : ℝ) / N) (((k : ℕ) + 1 : ℝ) / N)
  have hcell_meas : ∀ k : Fin (n + 1), MeasurableSet (cell k) := fun _ ↦ measurableSet_Ioo
  have hcell_sub : ∀ k : Fin (n + 1), cell k ⊆ Ioo (0 : ℝ) 1 := by
    intro k t ht
    have h0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have h1 : ((k : ℕ) + 1 : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      dsimp only [N]
      exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n + 1)
    exact ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  have hcell_disj : Pairwise (Disjoint on cell) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_le : (i : ℕ) + 1 ≤ j := Nat.lt_iff_add_one_le.mp (Fin.lt_def.mp hlt)
      have hdiv : ((i : ℕ) + 1 : ℝ) / N ≤ (j : ℝ) / N := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        exact_mod_cast hij_le
      linarith [hti.2, htj.1]
    · have hji_le : (j : ℕ) + 1 ≤ i := Nat.lt_iff_add_one_le.mp (Fin.lt_def.mp hgt)
      have hdiv : ((j : ℕ) + 1 : ℝ) / N ≤ (i : ℝ) / N := by
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        exact_mod_cast hji_le
      linarith [htj.2, hti.1]
  let pts : Finset ℝ := Finset.image (fun m : Fin (n + 2) ↦ ((m : ℕ) : ℝ) / N) Finset.univ
  have hpts_null : volume (pts : Set ℝ) = 0 := pts.finite_toSet.measure_zero volume
  have hcover : Ioo (0 : ℝ) 1 \ (pts : Set ℝ) ⊆ ⋃ k : Fin (n + 1), cell k := by
    intro t ⟨ht_ioo, ht_npts⟩
    have h1 : 0 < t * N := mul_pos ht_ioo.1 hN_pos
    have h2 : t * N < N := (mul_lt_iff_lt_one_left hN_pos).mpr ht_ioo.2
    let k0 : ℕ := Nat.floor (t * N)
    have hk0_le : (k0 : ℝ) ≤ t * N := Nat.floor_le h1.le
    have hk0_lt_N : k0 < n + 1 := by
      have hk0_real : (k0 : ℝ) < N := hk0_le.trans_lt h2
      dsimp only [N] at hk0_real
      exact_mod_cast hk0_real
    have hlt_succ : t * N < (k0 + 1 : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (t * N)
    have hne_k0 : t ≠ (k0 : ℝ) / N := by
      intro heq
      apply ht_npts
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨⟨k0, by omega⟩, Finset.mem_univ _, ?_⟩
      simpa using heq.symm
    have hlo : (k0 : ℝ) / N < t := by
      have hle : (k0 : ℝ) / N ≤ t := (div_le_iff₀ hN_pos).mpr hk0_le
      exact lt_of_le_of_ne hle (Ne.symm hne_k0)
    have hhi : t < ((k0 : ℕ) + 1 : ℝ) / N := (lt_div_iff₀ hN_pos).mpr hlt_succ
    exact mem_iUnion.mpr ⟨⟨k0, hk0_lt_N⟩, hlo, hhi⟩
  let M : ℝ :=
    ((Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
      fun i : Fin (n + 1) ↦ |x i|) + 1
  have hq_bdd : ∀ᵐ t ∂unitProbMeasure, ‖q t‖ ≤ M := by
    rw [unitProbMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact empiricalMeasure_quantile_bdd x n t ht
  have hprod_int : Integrable (fun t ↦ q t * distortionDeriv f t) unitProbMeasure :=
    hf.integrable_distortionDeriv_unit.bdd_mul (Measure.measurable_quantile _).aestronglyMeasurable
      hq_bdd
  have hae_union : (⋃ k : Fin (n + 1), cell k : Set ℝ) =ᵐ[unitProbMeasure] univ := by
    rw [MeasureTheory.ae_eq_univ, unitProbMeasure_def,
      Measure.restrict_apply (MeasurableSet.compl (MeasurableSet.iUnion hcell_meas))]
    have hsub_pts : (⋃ k : Fin (n + 1), cell k)ᶜ ∩ Ioo (0 : ℝ) 1 ⊆ (pts : Set ℝ) := by
      intro t ⟨ht_not, ht_ioo⟩
      by_contra ht_npts
      exact ht_not (hcover ⟨ht_ioo, ht_npts⟩)
    exact measure_mono_null hsub_pts hpts_null
  have hint_split : ∫ t, q t * distortionDeriv f t ∂unitProbMeasure =
      ∑ k : Fin (n + 1), ∫ t in cell k, q t * distortionDeriv f t ∂unitProbMeasure := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae_union]
    exact integral_iUnion_fintype hcell_meas hcell_disj (fun _ ↦ hprod_int.integrableOn)
  have hcell_int : ∀ k : Fin (n + 1),
      ∫ t in cell k, q t * distortionDeriv f t ∂unitProbMeasure =
        TauCeti.orderStatistic k xfin * (f (((k : ℕ) + 1 : ℝ) / N) - f ((k : ℝ) / N)) := by
    intro k
    have hcongr : ∫ t in cell k, q t * distortionDeriv f t ∂unitProbMeasure =
        ∫ t in cell k, TauCeti.orderStatistic k xfin * distortionDeriv f t ∂unitProbMeasure := by
      refine setIntegral_congr_ae (hcell_meas k) (Eventually.of_forall fun t ht ↦ ?_)
      have hqt : q t = TauCeti.orderStatistic k xfin :=
        empiricalMeasure_quantile_eq_orderStat x k ht.1 ht.2
      rw [hqt]
    have hrest :
        ∫ t in cell k, TauCeti.orderStatistic k xfin * distortionDeriv f t ∂unitProbMeasure =
          TauCeti.orderStatistic k xfin * ∫ t in cell k, distortionDeriv f t ∂unitProbMeasure :=
      integral_const_mul _ _
    have hderiv_cell : ∫ t in cell k, distortionDeriv f t ∂unitProbMeasure =
        f (((k : ℕ) + 1 : ℝ) / N) - f ((k : ℝ) / N) := by
      have ha_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
        rw [div_le_one hN_pos]
        dsimp only [N]
        exact_mod_cast (by omega : (k : ℕ) ≤ n + 1)
      have hb_mem : ((k : ℕ) + 1 : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (by positivity) hN_pos.le, ?_⟩
        rw [div_le_one hN_pos]
        dsimp only [N]
        exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n + 1)
      have hab : (k : ℝ) / N ≤ ((k : ℕ) + 1 : ℝ) / N :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      rw [unitProbMeasure_def, Measure.restrict_restrict (hcell_meas k),
        inter_eq_left.mpr (hcell_sub k), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab]
      have hint_unit : IntegrableOn (distortionDeriv f) (Ioc (0 : ℝ) 1) :=
        intervalIntegral.integrableOn_deriv_right_of_nonneg hf.continuousOn
          (fun t ht ↦ hf.hasDerivWithinAt_distortionDeriv ht)
          (fun t _ ↦ hf.distortionDeriv_nonneg t)
      have hint_ivl : IntervalIntegrable (distortionDeriv f) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_unit
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ha_mem)))
        (hint_ivl.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha_mem) (Icc_subset_uIcc hb_mem)))
      rw [hf.integral_distortionDeriv_eq ha_mem, hf.integral_distortionDeriv_eq hb_mem] at hadd
      linarith
    rw [hcongr, hrest, hderiv_cell]
  rw [hint_split]
  simp_rw [hcell_int]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, hf.map_zero, sub_zero, zero_add, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  refine congr_arg₂ (· + ·) ?_ ?_
  · have h0_eq : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
    dsimp only [N]
    push_cast
    rw [h0_eq, one_div]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : TauCeti.orderStatistic k.succ xfin =
        TauCeti.orderStatistic ⟨k + 1, Nat.succ_lt_succ k.2⟩ (fun i : Fin (n + 1) ↦ x i) := rfl
    rw [hk_eq]
    dsimp only [N]
    push_cast
    congr 3
    ring

/-- **Delbaen Section 4 (`lines 317–320`, Choquet order-statistic strong law)**:
If `f` is a convex distortion function with `distortionDeriv f ∈ L^\Phi(0, 1)` and
$(\xi_n)_{n \ge 0}$ is an i.i.d. sequence on $(\Omega, P)$ with $\xi_0 \in L^\Psi(P)$, then by
`choquetScenarioSet_isLawInvariant` and Theorem 3
(`ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz`), for $P$-almost every
$\omega \in \Omega$, the sample L-statistic converges to
$\rho_{\mathcal{S}_f}(\xi_0) = \int_0^1 q_{\xi_0}(t)\,f'(t)\,dt$. -/
theorem ae_tendsto_orderStat_choquetRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {ξ : ℕ → Ω → ℝ} (hξ_meas : ∀ n, Measurable (ξ n))
    (hξ_map : ∀ n, P.map (ξ n) = P.map (ξ 0))
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P)
    (hξ_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) (ξ 0) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        TauCeti.orderStatistic ⟨0, Nat.succ_pos n⟩ (fun i : Fin (n + 1) ↦ ξ i ω) *
            f (1 / ((n + 1 : ℕ) : ℝ)) +
          ∑ k : Fin n,
            TauCeti.orderStatistic ⟨k + 1, Nat.succ_lt_succ k.2⟩
              (fun i : Fin (n + 1) ↦ ξ i ω) *
              (f (((k : ℕ) + 2 : ℝ) / ((n + 1 : ℕ) : ℝ)) -
                f (((k : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 ((choquetScenarioSet P hf).risk (ξ 0))) := by
  let S := choquetScenarioSet P hf
  have hS_orlicz : S.InOrlicz Φ := choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf hΦ hf'
  have hS_law : S.IsLawInvariant := choquetScenarioSet_isLawInvariant P hf
  have hS_ando : SatisfiesAndoCondition P Φ S.densities :=
    choquetScenarioSet_satisfiesAndo (P := P) hf hΦ hf'
  have hthm3 := S.ae_tendsto_lawRisk_empiricalMeasure_orlicz hΦ hS_orlicz hS_law hS_ando
    (hξ_meas 0) hξ_orlicz hξ_meas hξ_map hξ_indep
  have hlaw_risk : S.lawRisk (mapProbMeasure P (hξ_meas 0)) = S.risk (ξ 0) :=
    S.lawRisk_eq_risk hS_law (hξ_meas 0) (coe_mapProbMeasure P (hξ_meas 0))
  rw [hlaw_risk] at hthm3
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  filter_upwards [hthm3] with ω hω_tend
  refine hω_tend.congr fun n ↦ ?_
  let μn := TauCeti.Probability.empiricalMeasure (fun i ↦ ξ i ω) n
  let qn : ℝ → ℝ := (μn : Measure ℝ).quantile
  let M : ℝ :=
    ((Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
      fun i : Fin (n + 1) ↦ |ξ i ω|) + 1
  have hqn_memLp : MemLp qn ⊤ unitProbMeasure := by
    refine memLp_top_of_bound (Measure.measurable_quantile _).aestronglyMeasurable M ?_
    rw [unitProbMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [Real.norm_eq_abs]
    exact empiricalMeasure_quantile_bdd (fun i ↦ ξ i ω) n t ht
  have hqn_orlicz : MemOrlicz (toYoungFunction Ψ) qn unitProbMeasure :=
    (memSmallOrlicz_of_memLp_top hΨ hqn_memLp).memOrlicz hΨ
  rw [choquetLawRisk_eq_integral_quantile_mul_deriv hf hΦ hf' μn hqn_orlicz]
  exact empiricalQuantile_integral_deriv_eq_orderStat_sum hf (fun i ↦ ξ i ω) n

end OrderStatistics

end Papers.arxiv_2109_10612
