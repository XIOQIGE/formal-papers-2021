module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.GreedyDecomp
public import Papers.arxiv_2111_11637.ChannelBasics

/-!
# Decomposition Theorems, Optimal Intensity Allocation, and Equivalent Capacity Expressions

This module formalizes Theorems `main` and `main2`, Remark `opt_power`, and Corollaries
`corollary:ecc` and `corollary:bcmc` of Section IV (`sec:decomposability`) and Section VI-B/C
of:
Ru-Han Chen, Longguang Li, Jian Zhang, Wenyi Zhang, and Jing Zhou,
*On the Capacity of MISO Optical Intensity Channels With Per-Antenna Intensity Constraints*
(`arXiv:2111.11637v2`).

## Main declarations

* `thm_main`: 4-way TFAE characterization of `(h, α)`-decomposability (Theorem 1)
* `thm_main2`: 3-way TFAE characterization of bounded-cost decomposability (Theorem 2)
* `siso_ecCapacity_monotoneOn`: monotonicity of SISO EC-OIC capacity on `[0, 1 / 2]`
* `bcCapacity_eq_iSup_ecCapacity_min`, `bcCapacity_eq_iSup_ecCapacity_min_Icc`:
  optimal intensity allocation for BC-OIC (`Remark opt_power`)
* `corollary_ecc`, `corollary_bcmc`: SISO equivalent capacity expressions (Corollaries 2 and 3)

## Source correspondence

* Section IV (`sec:decomposability`) of `revised_version_black.tex` (`arXiv:2111.11637v2`)
* Section VI-B and VI-C (`sec:proof_main`, `sec:proof_main2`)
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

private lemma measurableSet_unitCube' (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x : Fin n → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma partialGainSum_eq_gainSubsetSum_lt {n : ℕ} (h : Fin n → ℝ) (k : ℕ) :
    partialGainSum h k = gainSubsetSum h (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k) := by
  rw [gainSubsetSum_def, Finset.sum_filter, partialGainSum_def]

private lemma sum_sdiff_lt_eq_residualMean {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    (α : Fin n → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k), h m * α m =
      (1 - partialGainSum h k) * residualMean h α k := by
  rw [residualMean_mul hh α k]
  have hf : Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k) =
      Finset.univ.filter fun m : Fin n ↦ k ≤ (m : ℕ) := by
    ext m
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt]
  rw [hf, Finset.sum_filter]

/-! ### Theorem `main`: Equal-Cost Decomposability Equivalence
(`revised_version_black.tex:723-736`) -/

/-- Theorem `main` (`revised_version_black.tex:723-736`): for a unit-support probability law `ν`
with
expectation `hᵀ α`, `(h, α)`-decomposability, stop-loss dominance at the `[n - 1]` breakpoints
`H_{[k]}`, convex-order dominance `ν ≤_cx S̄_{h, α}`, and comonotonic `(h, α)`-decomposability
are equivalent. -/
theorem thm_main {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h) (hα : IsOrderedIntensity α)
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) (hmean : ∫ s, s ∂ν = ∑ k : Fin n, h k * α k) :
    List.TFAE [
      IsDecomposable h α ν,
      ∀ k : ℕ, 1 ≤ k → k < n →
        stopLossIntegral ν (partialGainSum h k) ≤
          (1 - partialGainSum h k) * residualMean h α k,
      ConvexOrder ν (maxConvexMeasure h α),
      IsComonotoneDecomposable h α ν
    ] := by
  have hmc_unit : IsUnitSupportLaw (maxConvexMeasure h α) :=
    isUnitSupportLaw_maxConvexMeasure hh hα
  tfae_have 1 → 2 := fun hdec k _ _ ↦ by
    have hnec := (lemma_necessary hh hα.isIntensityVector hdec).2
      (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k)
    rwa [← partialGainSum_eq_gainSubsetSum_lt h k, sum_sdiff_lt_eq_residualMean hh α k] at hnec
  tfae_have 2 → 3 := fun hpts ↦ by
    rw [convexOrder_iff_integral_eq_and_stopLossIntegral_le hν hmc_unit]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [integral_id_maxConvexMeasure hh hα, hmean]
    · rw [← maxConvexSLT_eq_stopLossIntegral hh hα ht.2]
      refine convexOn_le_maxConvexSLT hh hα
        ((stopLossIntegral_convexOn hν).subset Set.Icc_subset_Iic_self (convex_Icc 0 1))
        (fun k hk ↦ ?_) t ht
      rw [maxConvexSLT_partialGainSum_eq_residualMean hh hα k]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [partialGainSum_zero, stopLossIntegral_zero hν, hmean, sub_zero, one_mul,
          residualMean_zero hh α]
      · rcases eq_or_lt_of_le hk with rfl | hkn
        · rw [partialGainSum_n hh, stopLossIntegral_one, residualMean_of_ge h α le_rfl, mul_zero]
        · exact hpts k hk0 hkn
  tfae_have 3 → 4 := fun hcx ↦ by
    obtain ⟨_, _, _, _, hcd⟩ := exists_greedyMap_chain hh hα hν hcx
    exact hcd
  tfae_have 4 → 1 := fun hcd ↦ by
    rw [isComonotoneDecomposable_iff] at hcd
    rcases hcd with ⟨marginals, hmarg, hnu⟩
    rw [isDecomposable_iff]
    let φ : ℝ → Fin n → ℝ := fun u k ↦ (marginals k).quantile u
    have hφ_meas : Measurable φ := Measurable.of_eval fun k ↦ Measure.measurable_quantile _
    let ρ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have hρ_prob : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
    refine ⟨ρ.map φ, isEqualCostLaw_iff.mpr
      ⟨(Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr hρ_prob, ?_, ?_⟩, ?_⟩
    · refine (ae_map_iff hφ_meas.aemeasurable (measurableSet_unitCube' n)).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu k
      exact (hmarg k).1.quantile_mem_Icc ⟨hu.1, hu.2.le⟩
    · intro k
      rw [integral_map hφ_meas.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      have hres : ρ = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      change ∫ u, (marginals k).quantile u ∂ρ = α k
      rw [hres, ← (prop_quantile (hmarg k).1).2, (hmarg k).2]
    · have hdot : Measurable fun w : Fin n → ℝ ↦ ∑ k, h k * w k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      rw [Measure.map_map hdot hφ_meas]
      exact hnu.symm
  tfae_finish

/-! ### Theorem `main2`: Bounded-Cost Decomposability (`revised_version_black.tex:773-783`) -/

private lemma isOrderedIntensity_min_const {n : ℕ} {α : Fin n → ℝ} (hα : IsOrderedIntensity α)
    {β : ℝ} (hβ0 : 0 ≤ β) : IsOrderedIntensity (fun k ↦ min β (α k)) := by
  rw [isOrderedIntensity_iff]
  refine ⟨isIntensityVector_iff.mpr fun k ↦ ?_, fun i j hij ↦ min_le_min le_rfl (hα.antitone hij)⟩
  exact ⟨le_min hβ0 (hα.isIntensityVector.mem_Icc k).1,
    (min_le_right _ _).trans (hα.isIntensityVector.mem_Icc k).2⟩

/-- Theorem `main2` (`revised_version_black.tex:773-783`): for a unit-support probability law
`ν` with
expectation `≤ hᵀ α`, bounded-cost decomposability into `(h, a)` with `0 ≤ a ≤ α`, stop-loss
dominance at all `[n - 1]` breakpoints `H_{[k]}`, and equal-cost `(h, a†)`-decomposability with
`a† = min (β 1) α` (`β ∈ [0, α₀]` and `hᵀ a† = E[S]`) are equivalent. -/
theorem thm_main2 {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h) (hα : IsOrderedIntensity α)
    {ν : Measure ℝ} (hν : IsUnitSupportLaw ν) (hle : ∫ s, s ∂ν ≤ ∑ k : Fin n, h k * α k) :
    List.TFAE [
      ∃ a : Fin n → ℝ, (∀ k, 0 ≤ a k ∧ a k ≤ α k) ∧ IsDecomposable h a ν,
      ∀ k : ℕ, 1 ≤ k → k < n →
        stopLossIntegral ν (partialGainSum h k) ≤
          (1 - partialGainSum h k) * residualMean h α k,
      ∃ β ∈ Set.Icc (0 : ℝ) (α ⟨0, hh.pos_dim⟩),
        let aDagger : Fin n → ℝ := fun k ↦ min β (α k)
        (∑ k : Fin n, h k * aDagger k = ∫ s, s ∂ν) ∧ IsDecomposable h aDagger ν
    ] := by
  have hn : 0 < n := hh.pos_dim
  tfae_have 1 → 2 := by
    rintro ⟨a, ha, hdec⟩ k _ _
    have ha_int : IsIntensityVector a := isIntensityVector_iff.mpr fun m ↦
      ⟨(ha m).1, (ha m).2.trans (hα.isIntensityVector.mem_Icc m).2⟩
    have hnec := (lemma_necessary hh ha_int hdec).2
      (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k)
    rw [← partialGainSum_eq_gainSubsetSum_lt h k] at hnec
    refine hnec.trans ?_
    rw [← sum_sdiff_lt_eq_residualMean hh α k]
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ha m).2 (hh.pos m).le
  tfae_have 2 → 3 := fun hpts ↦ by
    let f : ℝ → ℝ := fun β ↦ ∑ k : Fin n, h k * min β (α k)
    have hf_cont : Continuous f := by
      dsimp only [f]
      fun_prop
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [min_eq_left (hα.isIntensityVector.mem_Icc k).1, mul_zero]
    have hf_top : f (α ⟨0, hn⟩) = ∑ k : Fin n, h k * α k := by
      dsimp only [f]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [min_eq_right (hα.antitone (show (⟨0, hn⟩ : Fin n) ≤ k from Nat.zero_le _))]
    have hmean_nonneg : 0 ≤ ∫ s, s ∂ν := by
      have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
      refine integral_nonneg_of_ae ?_
      filter_upwards [hν.ae_mem_Icc] with s hs
      exact hs.1
    have hα0_nonneg : 0 ≤ α ⟨0, hn⟩ := (hα.isIntensityVector.mem_Icc ⟨0, hn⟩).1
    obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hα0_nonneg hf_cont.continuousOn
      ⟨hf0 ▸ hmean_nonneg, hf_top ▸ hle⟩
    refine ⟨β, hβ_mem, hβ_eq, ?_⟩
    let aDagger : Fin n → ℝ := fun k ↦ min β (α k)
    have ha_ord : IsOrderedIntensity aDagger := isOrderedIntensity_min_const hα hβ_mem.1
    refine ((thm_main hh ha_ord hν hβ_eq.symm).out 2 1).mp fun k hk1 hkn ↦ ?_
    rw [← sum_sdiff_lt_eq_residualMean hh aDagger k]
    have hsdiff : Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k) =
        Finset.univ.filter fun m : Fin n ↦ k ≤ (m : ℕ) := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt]
    rw [hsdiff, Finset.sum_filter]
    let kBeta : ℕ := thresholdCard α β
    have hkBeta_le : kBeta ≤ n := by
      dsimp only [kBeta]
      rw [thresholdCard_def]
      simpa using Finset.card_le_univ (Finset.univ.filter fun m : Fin n ↦ β ≤ α m)
    have hlt_kBeta_iff : ∀ m : Fin n, (m : ℕ) < kBeta ↔ β ≤ α m := fun m ↦ by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ β ≤ α j
      have hkB_eq : kBeta = S.card := by
        dsimp only [kBeta, S]
        exact thresholdCard_def α β
      have hmS_iff : m ∈ S ↔ β ≤ α m := by simp [S]
      rw [hkB_eq, ← hmS_iff]
      have hlow : ∀ j ∈ S, ∀ i : Fin n, i ≤ j → i ∈ S := fun j hj i hij ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans (hα.antitone hij)
      constructor
      · intro hm
        by_contra hmS
        have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (m : ℕ) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hmj
          exact hmS (hlow j hj m (Nat.le_of_not_lt hmj))
        have hcard := Finset.card_le_card hsub
        have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (m : ℕ)).card =
            (m : ℕ) := by
          have heq : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (m : ℕ)) =
              Finset.image (fun j : Fin (m : ℕ) ↦ ⟨j.1, j.2.trans m.isLt⟩) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.ext_iff]
            exact ⟨fun hjm ↦ ⟨⟨j.1, hjm⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
            Finset.card_fin]
        omega
      · intro hmS
        have hsub : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) ≤ (m : ℕ)) ⊆ S := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hlow m hmS j hj
        have hcard := Finset.card_le_card hsub
        have hcard_le : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (m : ℕ)).card =
            (m : ℕ) + 1 := by
          have heq : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (m : ℕ)) =
              Finset.image (fun j : Fin ((m : ℕ) + 1) ↦ ⟨j.1, by omega⟩) Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.ext_iff]
            exact ⟨fun hjm ↦ ⟨⟨j.1, Nat.lt_succ_of_le hjm⟩, rfl⟩,
              fun ⟨a, ha⟩ ↦ ha ▸ Nat.lt_succ_iff.mp a.2⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Fin.mk.inj hab)),
            Finset.card_fin]
        omega
    rcases le_or_gt kBeta k with hk_ge | hk_lt
    · have htail_eq : (∑ m : Fin n, if k ≤ (m : ℕ) then h m * aDagger m else 0) =
          ∑ m : Fin n, if k ≤ (m : ℕ) then h m * α m else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hm
        · have hm_ge : ¬ (m : ℕ) < kBeta := by omega
          have hm_lt : α m < β := lt_of_not_ge ((hlt_kBeta_iff m).not.mp hm_ge)
          simp only [aDagger, min_eq_right hm_lt.le]
        · rfl
      rw [htail_eq]
      refine (hpts k hk1 hkn).trans_eq ?_
      rw [← sum_sdiff_lt_eq_residualMean hh α k, hsdiff, Finset.sum_filter]
    · have hkBeta_pos : 0 < kBeta := lt_of_le_of_lt (Nat.zero_le k) hk_lt
      have hH_pos : 0 < partialGainSum h kBeta := partialGainSum_pos hh hkBeta_pos hkBeta_le
      have hHk_nonneg : 0 ≤ partialGainSum h k := partialGainSum_nonneg (fun i ↦ (hh.pos i).le) k
      have hHk_le : partialGainSum h k ≤ partialGainSum h kBeta :=
        monotone_partialGainSum (fun i ↦ (hh.pos i).le) hk_lt.le
      let θ : ℝ := partialGainSum h k / partialGainSum h kBeta
      have hθ0 : 0 ≤ θ := div_nonneg hHk_nonneg hH_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hH_pos).mpr hHk_le
      have hHk_comb : partialGainSum h k = (1 - θ) * 0 + θ * partialGainSum h kBeta := by
        dsimp only [θ]
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hH_pos.ne']
      have hconv := (stopLossIntegral_convexOn hν).subset Set.Icc_subset_Iic_self
        (convex_Icc (0 : ℝ) 1)
      have hconv_ineq := hconv.2 ⟨le_rfl, zero_le_one⟩ (partialGainSum_mem_Icc hh kBeta)
        (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simp only [smul_eq_mul] at hconv_ineq
      rw [← hHk_comb] at hconv_ineq
      have hpi0 : stopLossIntegral ν 0 =
          partialGainSum h kBeta * β +
            ∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0 := by
        rw [stopLossIntegral_zero hν, ← hβ_eq]
        dsimp only [f]
        have hsplit : ∀ m : Fin n, h m * min β (α m) =
            (if (m : ℕ) < kBeta then h m * β else 0) +
              (if kBeta ≤ (m : ℕ) then h m * α m else 0) := fun m ↦ by
          by_cases hm : (m : ℕ) < kBeta
          · have hm' : ¬ kBeta ≤ (m : ℕ) := by omega
            simp [hm, hm', min_eq_left ((hlt_kBeta_iff m).mp hm)]
          · have hm' : kBeta ≤ (m : ℕ) := Nat.le_of_not_lt hm
            have hm_le : α m < β := lt_of_not_ge ((hlt_kBeta_iff m).not.mp hm)
            simp [hm, hm', min_eq_right hm_le.le]
        simp_rw [hsplit, Finset.sum_add_distrib, partialGainSum_def, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
      have hpi_kB : stopLossIntegral ν (partialGainSum h kBeta) ≤
          ∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0 := by
        rcases eq_or_lt_of_le hkBeta_le with hkB_eq | hkB_lt
        · rw [hkB_eq, partialGainSum_n hh, stopLossIntegral_one]
          exact Finset.sum_nonneg fun m _ ↦ by
            split_ifs
            · exact mul_nonneg (hh.pos m).le (hα.isIntensityVector.mem_Icc m).1
            · exact le_rfl
        · have hnec := hpts kBeta hkBeta_pos hkB_lt
          rwa [residualMean_mul hh α kBeta] at hnec
      have hcomb_bound : (1 - θ) * stopLossIntegral ν 0 +
          θ * stopLossIntegral ν (partialGainSum h kBeta) ≤
          (partialGainSum h kBeta - partialGainSum h k) * β +
            ∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0 := by
        have h1 := mul_le_mul_of_nonneg_left hpi_kB hθ0
        have h2 : (1 - θ) * stopLossIntegral ν 0 +
            θ * (∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0) =
            (partialGainSum h kBeta - partialGainSum h k) * β +
              ∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0 := by
          rw [hpi0]
          have hθ_mul : (1 - θ) * partialGainSum h kBeta =
              partialGainSum h kBeta - partialGainSum h k := by
            dsimp only [θ]
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hH_pos.ne']
          linear_combination β * hθ_mul
        linarith
      have hrhs_eq : (partialGainSum h kBeta - partialGainSum h k) * β +
          (∑ m : Fin n, if kBeta ≤ (m : ℕ) then h m * α m else 0) =
          ∑ m : Fin n, if k ≤ (m : ℕ) then h m * aDagger m else 0 := by
        have hdiff_sum : (partialGainSum h kBeta - partialGainSum h k) * β =
            ∑ m : Fin n, if k ≤ (m : ℕ) ∧ (m : ℕ) < kBeta then h m * β else 0 := by
          rw [partialGainSum_def, partialGainSum_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases h1 : (m : ℕ) < kBeta <;> by_cases h2 : (m : ℕ) < k
          · have hnot : ¬ k ≤ (m : ℕ) := by omega
            simp [h1, h2, hnot]
          · have hle : k ≤ (m : ℕ) := by omega
            simp [h1, h2, hle, sub_zero]
          · omega
          · simp [h1, h2]
        rw [hdiff_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases h1 : k ≤ (m : ℕ) <;> by_cases h2 : (m : ℕ) < kBeta
        · have hn2 : ¬ kBeta ≤ (m : ℕ) := by omega
          simp [h1, h2, hn2, aDagger, min_eq_left ((hlt_kBeta_iff m).mp h2)]
        · have hm2 : kBeta ≤ (m : ℕ) := by omega
          have hm_lt : α m < β := lt_of_not_ge ((hlt_kBeta_iff m).not.mp h2)
          simp [h1, h2, hm2, aDagger, min_eq_right hm_lt.le]
        · have hn2 : ¬ kBeta ≤ (m : ℕ) := by omega
          simp [h1, h2, hn2]
        · have hn2 : ¬ kBeta ≤ (m : ℕ) := by omega
          simp [h1, h2, hn2]
      exact hconv_ineq.trans (hcomb_bound.trans_eq hrhs_eq)
  tfae_have 3 → 1 := by
    rintro ⟨β, hβ_mem, _, hdec⟩
    refine ⟨fun k ↦ min β (α k), fun k ↦ ?_, hdec⟩
    exact ⟨le_min hβ_mem.1 (hα.isIntensityVector.mem_Icc k).1, min_le_right _ _⟩
  tfae_finish

/-! ### Optimal Intensity Allocation for BC-OIC (`Remark opt_power`, lines 790-808) -/

private noncomputable def scalarOneSub' : ℝ ≃ᵐ ℝ where
  toFun y := 1 - y
  invFun y := 1 - y
  left_inv y := by ring
  right_inv y := by ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private noncomputable def fin1OneSub : (Fin 1 → ℝ) ≃ᵐ (Fin 1 → ℝ) where
  toFun x i := 1 - x i
  invFun x i := 1 - x i
  left_inv x := by ext i; ring
  right_inv x := by ext i; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)

private lemma siso_channelMutualInfo_map_one_sub (σ : ℝ) (μ : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure μ] :
    channelMutualInfo (μ.map fin1OneSub) (misoAwgnKernel (fun _ : Fin 1 ↦ 1) σ) =
      channelMutualInfo μ (misoAwgnKernel (fun _ : Fin 1 ↦ 1) σ) := by
  refine channelMutualInfo_map_equiv fin1OneSub scalarOneSub' μ
    (misoAwgnKernel (fun _ : Fin 1 ↦ 1) σ) (misoAwgnKernel (fun _ : Fin 1 ↦ 1) σ) fun x ↦ ?_
  rw [misoAwgnKernel_apply, misoAwgnKernel_apply,
    show (scalarOneSub' : ℝ → ℝ) = fun y ↦ 1 - y from rfl, gaussianReal_map_const_sub]
  congr 1
  simp [fin1OneSub]

private lemma integrable_coord_unitCube {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ x k) μ :=
  Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 <| by
    filter_upwards [hsupp] with x hx
    rw [Real.norm_of_nonneg (hx k).1]
    exact (hx k).2

/-- Monotonicity of the SISO capacity `C_E(1, β, σ)` for `β ∈ [0, 1 / 2]`
(`Remark opt_power`, `revised_version_black.tex:806`). -/
theorem siso_ecCapacity_monotoneOn {σ : ℝ} (hσ : 0 < σ) :
    MonotoneOn (fun β : ℝ ↦ ecCapacity (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ β) σ)
      (Set.Icc (0 : ℝ) (1 / 2)) := by
  let h1 : Fin 1 → ℝ := fun _ ↦ 1
  have hh1 : IsGainVector h1 := isGainVector_iff.mpr ⟨fun _ ↦ one_pos, by simp [h1]⟩
  intro β₁ hβ₁ β₂ hβ₂ h12
  rcases eq_or_lt_of_le hβ₁.2 with rfl | hβ₁_lt
  · have heq : β₂ = 1 / 2 := le_antisymm hβ₂.2 h12
    rw [heq]
  · have hden_pos : 0 < 1 - 2 * β₁ := by linarith
    let t : ℝ := (β₂ - β₁) / (1 - 2 * β₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h12) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hβ₂.2])
    let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht1⟩
    let b : ℝ≥0 := ⟨t, ht0⟩
    have hab : a + b = 1 := by
      rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_one]
      change (1 - t) + t = 1
      ring
    have hα₁ : IsIntensityVector (fun _ : Fin 1 ↦ β₁) :=
      isIntensityVector_iff.mpr fun _ ↦ ⟨hβ₁.1, hβ₁.2.trans (by norm_num)⟩
    dsimp only
    rw [ecCapacity_def, ecCapacity_def]
    refine csSup_le ⟨_, ⟨prodBernoulliLaw _, isEqualCostLaw_prodBernoulliLaw hα₁, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let μr : Measure (Fin 1 → ℝ) := μ.map fin1OneSub
    have : IsProbabilityMeasure μr :=
      (Measure.isProbabilityMeasure_map_iff fin1OneSub.measurable.aemeasurable).mpr inferInstance
    let μm : Measure (Fin 1 → ℝ) := (a : ℝ≥0∞) • μ + (b : ℝ≥0∞) • μr
    have : IsProbabilityMeasure μm := by
      refine ⟨?_⟩
      simp only [μm, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.coe_add, hab, ENNReal.coe_one]
    have hsupp_r : ∀ᵐ x ∂μr, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff fin1OneSub.measurable.aemeasurable (measurableSet_unitCube' 1)).mpr ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx k
      exact ⟨sub_nonneg.mpr (hx k).2, sub_le_self 1 (hx k).1⟩
    have hsupp_m : ∀ᵐ x ∂μm, ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      simp only [μm, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
        ae_iff.mp hμ.ae_mem_Icc, ae_iff.mp hsupp_r, or_true, and_self]
    have hmean_m : ∀ k : Fin 1, ∫ x, x k ∂μm = β₂ := fun k ↦ by
      have hint1 := integrable_coord_unitCube hμ.ae_mem_Icc k
      have hint2 := integrable_coord_unitCube hsupp_r k
      have hr_int : ∫ x, x k ∂μr = 1 - β₁ := by
        rw [integral_map fin1OneSub.measurable.aemeasurable
          (measurable_pi_apply k).aestronglyMeasurable]
        have heq : (fun x : Fin 1 → ℝ ↦ fin1OneSub x k) = fun x ↦ 1 - x k := rfl
        rw [heq, integral_sub (integrable_const 1) hint1, integral_const, probReal_univ,
          smul_eq_mul, mul_one, hμ.integral_eq k]
      rw [show μm = (a : ℝ≥0∞) • μ + (b : ℝ≥0∞) • μr from rfl,
        integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
          (hint2.smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.coe_toReal, ENNReal.coe_toReal, hμ.integral_eq k, hr_int]
      change (1 - t) * β₁ + t * (1 - β₁) = β₂
      have ht_mul : t * (1 - 2 * β₁) = β₂ - β₁ := div_mul_cancel₀ _ hden_pos.ne'
      linarith
    have hconc := le_channelMutualInfo_smul_add_smul μ μr (misoAwgnKernel h1 σ) hab
    have hrefl := siso_channelMutualInfo_map_one_sub σ μ
    rw [hrefl] at hconc
    have hle_mi : channelMutualInfo μ (misoAwgnKernel h1 σ) ≤
        channelMutualInfo μm (misoAwgnKernel h1 σ) := by
      calc channelMutualInfo μ (misoAwgnKernel h1 σ)
          = ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * channelMutualInfo μ (misoAwgnKernel h1 σ) := by
              rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
        _ = (a : ℝ≥0∞) * channelMutualInfo μ (misoAwgnKernel h1 σ) +
              (b : ℝ≥0∞) * channelMutualInfo μ (misoAwgnKernel h1 σ) := by ring
        _ ≤ channelMutualInfo μm (misoAwgnKernel h1 σ) := hconc
    have hfin_m : channelMutualInfo μm (misoAwgnKernel h1 σ) ≠ ⊤ :=
      ((channelMutualInfo_misoAwgnKernel_le hh1 hsupp_m hσ).trans_lt ENNReal.ofReal_lt_top).ne
    exact (ENNReal.toReal_mono hfin_m hle_mi).trans
      (le_csSup (bddAbove_ecCapacity hh1 _ hσ)
        ⟨μm, isEqualCostLaw_iff.mpr ⟨inferInstance, hsupp_m, hmean_m⟩, rfl⟩)

private lemma ecCapacity_const_eq_siso {n : ℕ} {h : Fin n → ℝ} (hh : IsGainVector h)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) {σ : ℝ} (hσ : 0 < σ) :
    ecCapacity h (fun _ : Fin n ↦ β) σ =
      ecCapacity (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ β) σ := by
  let h1 : Fin 1 → ℝ := fun _ ↦ 1
  have hh1 : IsGainVector h1 := isGainVector_iff.mpr ⟨fun _ ↦ one_pos, by simp [h1]⟩
  have hαn : IsIntensityVector (fun _ : Fin n ↦ β) := isIntensityVector_iff.mpr fun _ ↦ hβ
  have hα1 : IsIntensityVector (fun _ : Fin 1 ↦ β) := isIntensityVector_iff.mpr fun _ ↦ hβ
  rw [ecCapacity_def, ecCapacity_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le_csSup (bddAbove_ecCapacity hh1 _ hσ)
      ⟨_, ⟨prodBernoulliLaw _, isEqualCostLaw_prodBernoulliLaw hαn, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let f : (Fin n → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ ∑ k : Fin n, h k * x k
    have hf : Measurable f := measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    let ν := μ.map f
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    have hν_supp : ∀ᵐ y ∂ν, ∀ i : Fin 1, y i ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hf.aemeasurable (measurableSet_unitCube' 1)).mpr ?_
      filter_upwards [hμ.ae_mem_Icc] with x hx _
      refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh.pos k).le (hx k).1, ?_⟩
      calc ∑ k : Fin n, h k * x k ≤ ∑ k : Fin n, h k * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx k).2 (hh.pos k).le
        _ = 1 := by simp [hh.sum_eq_one]
    have hν_mean : ∀ i : Fin 1, ∫ y, y i ∂ν = β := fun i ↦ by
      rw [integral_map hf.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
      change ∫ x, ∑ k : Fin n, h k * x k ∂μ = β
      rw [integral_finsetSum _ fun k _ ↦
        (integrable_coord_unitCube hμ.ae_mem_Icc k).const_mul (h k)]
      simp_rw [integral_const_mul, hμ.integral_eq, ← Finset.sum_mul, hh.sum_eq_one, one_mul]
    have hmi : channelMutualInfo ν (misoAwgnKernel h1 σ) =
        channelMutualInfo μ (misoAwgnKernel h σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      congr 1
      dsimp only [ν]
      have hm1 : Measurable fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, h1 i * x i :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
      rw [Measure.map_map hm1 hf]
      congr 1
      ext x
      simp [f, h1]
    exact ⟨ν, isEqualCostLaw_iff.mpr ⟨hν_prob, hν_supp, hν_mean⟩,
      congrArg ENNReal.toReal hmi⟩
  · refine csSup_le_csSup (bddAbove_ecCapacity hh _ hσ)
      ⟨_, ⟨prodBernoulliLaw _, isEqualCostLaw_prodBernoulliLaw hα1, rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    let g : (Fin 1 → ℝ) → (Fin n → ℝ) := fun y _ ↦ y 0
    have hg : Measurable g := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
    let μ := ν.map g
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have hμ_supp : ∀ᵐ x ∂μ, ∀ k : Fin n, x k ∈ Set.Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hg.aemeasurable (measurableSet_unitCube' n)).mpr ?_
      filter_upwards [hν.ae_mem_Icc] with y hy _
      exact hy 0
    have hμ_mean : ∀ k : Fin n, ∫ x, x k ∂μ = β := fun k ↦ by
      rw [integral_map hg.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
      exact hν.integral_eq 0
    have hmi : channelMutualInfo μ (misoAwgnKernel h σ) =
        channelMutualInfo ν (misoAwgnKernel h1 σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq]
      congr 1
      dsimp only [μ]
      have hmn : Measurable fun x : Fin n → ℝ ↦ ∑ k : Fin n, h k * x k :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      rw [Measure.map_map hmn hg]
      congr 1
      ext y
      simp only [Function.comp_apply, g, ← Finset.sum_mul, hh.sum_eq_one, one_mul, h1]
      simp
    exact ⟨μ, isEqualCostLaw_iff.mpr ⟨hμ_prob, hμ_supp, hμ_mean⟩,
      congrArg ENNReal.toReal hmi⟩

private lemma bddAbove_ecCapacity_min_Icc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    BddAbove ((fun β : ℝ ↦ ecCapacity h (fun k ↦ min β (α k)) σ) ''
      Set.Icc (0 : ℝ) (α ⟨0, hh.pos_dim⟩)) := by
  refine ⟨1 / (2 * σ ^ 2), ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  have ha_int : IsIntensityVector (fun k ↦ min β (α k)) :=
    (isOrderedIntensity_min_const hα hβ.1).isIntensityVector
  dsimp only
  rw [ecCapacity_def]
  refine csSup_le ⟨_, ⟨prodBernoulliLaw _, isEqualCostLaw_prodBernoulliLaw ha_int, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (channelMutualInfo_misoAwgnKernel_le hh hμ.ae_mem_Icc hσ)

/-- Optimal intensity allocation for the BC-OIC (`Remark opt_power`, `eq:803`,
`revised_version_black.tex:801-804`): `C_B(h, α, σ) = sup_{β ∈ [0, α₀]} C_E(h, min(β 1, α), σ)`. -/
theorem bcCapacity_eq_iSup_ecCapacity_min {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ =
      sSup ((fun β : ℝ ↦ ecCapacity h (fun k ↦ min β (α k)) σ) ''
        Set.Icc (0 : ℝ) (α ⟨0, hh.pos_dim⟩)) := by
  have hn := hh.pos_dim
  have hne : Set.Icc (0 : ℝ) (α ⟨0, hn⟩) |>.Nonempty :=
    ⟨0, le_rfl, (hα.isIntensityVector.mem_Icc ⟨0, hn⟩).1⟩
  have hbdd := bddAbove_ecCapacity_min_Icc hh hα hσ
  refine le_antisymm ?_ ?_
  · rw [bcCapacity_def]
    refine csSup_le
      ⟨_, ⟨prodBernoulliLaw α,
        isBoundedCostLaw_of_isEqualCostLaw (isEqualCostLaw_prodBernoulliLaw hα.isIntensityVector),
        rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let ν := μ.map fun x : Fin n → ℝ ↦ ∑ k, h k * x k
    have hdot_meas : Measurable fun x : Fin n → ℝ ↦ ∑ k, h k * x k :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    have hν_unit : IsUnitSupportLaw ν := isUnitSupportLaw_map_gainDot hh hμ.ae_mem_Icc
    have hν_le : ∫ s, s ∂ν ≤ ∑ k : Fin n, h k * α k := by
      change ∫ s, s ∂(μ.map fun x : Fin n → ℝ ↦ ∑ k, h k * x k) ≤ _
      rw [integral_map (f := fun s : ℝ ↦ s) hdot_meas.aemeasurable aestronglyMeasurable_id]
      rw [integral_finsetSum _ fun k _ ↦
        (integrable_coord_unitCube hμ.ae_mem_Icc k).const_mul (h k)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hμ.integral_le k) (hh.pos k).le
    have hex1 : ∃ a : Fin n → ℝ, (∀ k, 0 ≤ a k ∧ a k ≤ α k) ∧ IsDecomposable h a ν := by
      refine ⟨fun k ↦ ∫ x, x k ∂μ, fun k ↦ ⟨?_, hμ.integral_le k⟩,
        isDecomposable_iff.mpr ⟨μ, isEqualCostLaw_iff.mpr
          ⟨inferInstance, hμ.ae_mem_Icc, fun _ ↦ rfl⟩, rfl⟩⟩
      exact integral_nonneg_of_ae (hμ.ae_mem_Icc.mono fun x hx ↦ (hx k).1)
    obtain ⟨β, hβ_mem, _, hdec⟩ := ((thm_main2 hh hα hν_unit hν_le).out 1 3).mp hex1
    rw [isDecomposable_iff] at hdec
    obtain ⟨μ', hμ', hμ'_map⟩ := hdec
    have : IsProbabilityMeasure μ' := hμ'.isProbabilityMeasure
    have hmi_eq : channelMutualInfo μ (misoAwgnKernel h σ) =
        channelMutualInfo μ' (misoAwgnKernel h σ) := by
      rw [channelMutualInfo_misoAwgnKernel_eq, channelMutualInfo_misoAwgnKernel_eq, hμ'_map]
    dsimp only
    rw [hmi_eq]
    refine le_trans ?_ (le_csSup hbdd ⟨β, hβ_mem, rfl⟩)
    dsimp only
    rw [ecCapacity_def]
    exact le_csSup (bddAbove_ecCapacity hh _ hσ) ⟨μ', hμ', rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨β, hβ, rfl⟩
    have ha_int : IsIntensityVector (fun k ↦ min β (α k)) :=
      (isOrderedIntensity_min_const hα hβ.1).isIntensityVector
    dsimp only
    rw [ecCapacity_def, bcCapacity_def]
    refine csSup_le_csSup (bddAbove_bcCapacity hh α hσ)
      ⟨_, ⟨prodBernoulliLaw _, isEqualCostLaw_prodBernoulliLaw ha_int, rfl⟩⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, isBoundedCostLaw_iff.mpr ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, fun k ↦
      (hμ.integral_eq k).le.trans (min_le_right _ _)⟩, rfl⟩

/-- Narrowed optimal intensity allocation (`Remark opt_power`, `revised_version_black.tex:806-807`):
when `α_{n - 1} ≤ 1 / 2`, the supremum over `[0, α₀]` reduces to `[α_{n - 1}, α₀]`. -/
theorem bcCapacity_eq_iSup_ecCapacity_min_Icc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h)
    (hα : IsOrderedIntensity α) (hhalf : α ⟨n - 1, Nat.sub_lt hh.pos_dim Nat.one_pos⟩ ≤ 1 / 2)
    {σ : ℝ} (hσ : 0 < σ) :
    bcCapacity h α σ =
      sSup ((fun β : ℝ ↦ ecCapacity h (fun k ↦ min β (α k)) σ) ''
        Set.Icc (α ⟨n - 1, Nat.sub_lt hh.pos_dim Nat.one_pos⟩) (α ⟨0, hh.pos_dim⟩)) := by
  have hn := hh.pos_dim
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hmono_siso := siso_ecCapacity_monotoneOn hσ
  have hle_last : ∀ β ∈ Set.Icc (0 : ℝ) (α last),
      ecCapacity h (fun k ↦ min β (α k)) σ ≤
        ecCapacity h (fun k ↦ min (α last) (α k)) σ := fun β hβ ↦ by
    have hle_k : ∀ k : Fin n, k ≤ last := fun k ↦ by
      change (k : ℕ) ≤ n - 1
      omega
    have heq1 : (fun k : Fin n ↦ min β (α k)) = fun _ ↦ β := by
      ext k
      exact min_eq_left (hβ.2.trans (hα.antitone (hle_k k)))
    have heq2 : (fun k : Fin n ↦ min (α last) (α k)) = fun _ ↦ α last := by
      ext k
      exact min_eq_left (hα.antitone (hle_k k))
    rw [heq1, heq2,
      ecCapacity_const_eq_siso hh ⟨hβ.1, hβ.2.trans (hα.isIntensityVector.mem_Icc last).2⟩ hσ,
      ecCapacity_const_eq_siso hh (hα.isIntensityVector.mem_Icc last) hσ]
    exact hmono_siso ⟨hβ.1, hβ.2.trans hhalf⟩
      ⟨(hα.isIntensityVector.mem_Icc last).1, hhalf⟩ hβ.2
  rw [bcCapacity_eq_iSup_ecCapacity_min hh hα hσ]
  have h0_le : (⟨0, hn⟩ : Fin n) ≤ last := by
    change (0 : ℕ) ≤ n - 1
    omega
  have hne_sub : (Set.Icc (α last) (α ⟨0, hn⟩)).Nonempty :=
    ⟨α last, le_rfl, hα.antitone h0_le⟩
  have hbdd_full := bddAbove_ecCapacity_min_Icc hh hα hσ
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨α ⟨0, hn⟩, ⟨(hα.isIntensityVector.mem_Icc _).1, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    rcases le_or_gt β (α last) with hbl | hbl
    · exact (hle_last β ⟨hβ.1, hbl⟩).trans
        (le_csSup (hbdd_full.mono (Set.image_mono
          (Set.Icc_subset_Icc_left (hα.isIntensityVector.mem_Icc last).1)))
          ⟨α last, ⟨le_rfl, hα.antitone h0_le⟩, rfl⟩)
    · exact le_csSup (hbdd_full.mono (Set.image_mono
        (Set.Icc_subset_Icc_left (hα.isIntensityVector.mem_Icc last).1)))
        ⟨β, ⟨hbl.le, hβ.2⟩, rfl⟩
  · exact csSup_le_csSup hbdd_full (hne_sub.image _)
      (Set.image_mono (Set.Icc_subset_Icc_left (hα.isIntensityVector.mem_Icc last).1))

/-! ### Corollaries `corollary:ecc` and `corollary:bcmc` (`revised_version_black.tex:823-869`) -/

/-- Equivalent SISO capacity expression for the EC-OIC (`corollary:ecc`,
`revised_version_black.tex:823-838`): `C_E(h, α, σ)` equals the supremum of `I(S; S + Z)` over all
unit-support laws `ν` with `E[S] = hᵀ α` and `π_S(H_{[k]}) ≤ (1 - H_{[k]}) ᾱ_k` for
`1 ≤ k < n`. -/
theorem corollary_ecc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h) (hα : IsOrderedIntensity α)
    (σ : ℝ) :
    ecCapacity h α σ =
      sSup ((fun ν : Measure ℝ ↦ (channelMutualInfo ν (sisoAwgnKernel σ)).toReal) ''
        {ν | IsUnitSupportLaw ν ∧ (∫ s, s ∂ν = ∑ k : Fin n, h k * α k) ∧
          ∀ k : ℕ, 1 ≤ k → k < n →
            stopLossIntegral ν (partialGainSum h k) ≤
              (1 - partialGainSum h k) * residualMean h α k}) := by
  have hdot_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, h k * x k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have heq_img : (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsEqualCostLaw α μ} =
      (fun ν : Measure ℝ ↦ (channelMutualInfo ν (sisoAwgnKernel σ)).toReal) ''
        {ν | IsUnitSupportLaw ν ∧ (∫ s, s ∂ν = ∑ k : Fin n, h k * α k) ∧
          ∀ k : ℕ, 1 ≤ k → k < n →
            stopLossIntegral ν (partialGainSum h k) ≤
              (1 - partialGainSum h k) * residualMean h α k} := by
    ext r
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      let ν := μ.map (fun x : Fin n → ℝ ↦ ∑ k, h k * x k)
      have hν_mean : ∫ s, s ∂ν = ∑ k : Fin n, h k * α k := by
        dsimp only [ν]
        rw [integral_map (f := fun s : ℝ ↦ s) hdot_meas.aemeasurable aestronglyMeasurable_id,
          integral_finsetSum _ fun k _ ↦
            (integrable_coord_unitCube hμ.ae_mem_Icc k).const_mul (h k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, hμ.integral_eq k]
      refine ⟨ν, ⟨isUnitSupportLaw_map_gainDot hh hμ.ae_mem_Icc, hν_mean, ?_⟩, ?_⟩
      · exact ((thm_main hh hα (isUnitSupportLaw_map_gainDot hh hμ.ae_mem_Icc)
          hν_mean).out 1 2).mp (isDecomposable_iff.mpr ⟨μ, hμ, rfl⟩)
      · exact congrArg ENNReal.toReal (channelMutualInfo_misoAwgnKernel_eq h σ μ).symm
    · rintro ⟨ν, ⟨hν, hmean, hslt⟩, rfl⟩
      have hdec := ((thm_main hh hα hν hmean).out 2 1).mp hslt
      rw [isDecomposable_iff] at hdec
      obtain ⟨μ, hμ, hmap⟩ := hdec
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      refine ⟨μ, hμ, ?_⟩
      have hmi := channelMutualInfo_misoAwgnKernel_eq h σ μ
      rw [hmap] at hmi
      exact congrArg ENNReal.toReal hmi
  rw [ecCapacity_def, heq_img]

/-- Equivalent SISO capacity expression for the BC-OIC (`corollary:bcmc`,
`revised_version_black.tex:853-869`): `C_B(h, α, σ)` equals the supremum of `I(S; S + Z)` over all
unit-support laws `ν` satisfying `π_S(H_{[k]}) ≤ (1 - H_{[k]}) ᾱ_k` for all `k < n`
(notice the `k = 0` condition is `E[S] ≤ hᵀ α`). -/
theorem corollary_bcmc {n : ℕ} {h α : Fin n → ℝ} (hh : IsGainVector h) (hα : IsOrderedIntensity α)
    (σ : ℝ) :
    bcCapacity h α σ =
      sSup ((fun ν : Measure ℝ ↦ (channelMutualInfo ν (sisoAwgnKernel σ)).toReal) ''
        {ν | IsUnitSupportLaw ν ∧ ∀ k : ℕ, k < n →
          stopLossIntegral ν (partialGainSum h k) ≤
            (1 - partialGainSum h k) * residualMean h α k}) := by
  have hdot_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ k, h k * x k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have heq_img : (fun μ ↦ (channelMutualInfo μ (misoAwgnKernel h σ)).toReal) ''
      {μ | IsBoundedCostLaw α μ} =
      (fun ν : Measure ℝ ↦ (channelMutualInfo ν (sisoAwgnKernel σ)).toReal) ''
        {ν | IsUnitSupportLaw ν ∧ ∀ k : ℕ, k < n →
          stopLossIntegral ν (partialGainSum h k) ≤
            (1 - partialGainSum h k) * residualMean h α k} := by
    ext r
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      let ν := μ.map (fun x : Fin n → ℝ ↦ ∑ k, h k * x k)
      have hν_unit : IsUnitSupportLaw ν := isUnitSupportLaw_map_gainDot hh hμ.ae_mem_Icc
      have hmean_le : ∫ s, s ∂ν ≤ ∑ k : Fin n, h k * α k := by
        dsimp only [ν]
        rw [integral_map (f := fun s : ℝ ↦ s) hdot_meas.aemeasurable aestronglyMeasurable_id,
          integral_finsetSum _ fun k _ ↦
            (integrable_coord_unitCube hμ.ae_mem_Icc k).const_mul (h k)]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hμ.integral_le k) (hh.pos k).le
      have hex1 : ∃ a : Fin n → ℝ, (∀ k, 0 ≤ a k ∧ a k ≤ α k) ∧ IsDecomposable h a ν := by
        refine ⟨fun k ↦ ∫ x, x k ∂μ, fun k ↦ ⟨?_, hμ.integral_le k⟩,
          isDecomposable_iff.mpr ⟨μ, isEqualCostLaw_iff.mpr
            ⟨inferInstance, hμ.ae_mem_Icc, fun _ ↦ rfl⟩, rfl⟩⟩
        exact integral_nonneg_of_ae (hμ.ae_mem_Icc.mono fun x hx ↦ (hx k).1)
      have hslt := ((thm_main2 hh hα hν_unit hmean_le).out 1 2).mp hex1
      refine ⟨ν, ⟨hν_unit, fun k hk ↦ ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rwa [partialGainSum_zero, stopLossIntegral_zero hν_unit, sub_zero, one_mul,
            residualMean_zero hh α]
        · exact hslt k hk0 hk
      · exact congrArg ENNReal.toReal (channelMutualInfo_misoAwgnKernel_eq h σ μ).symm
    · rintro ⟨ν, ⟨hν, hslt⟩, rfl⟩
      have hmean_le : ∫ s, s ∂ν ≤ ∑ k : Fin n, h k * α k := by
        have h0 := hslt 0 hh.pos_dim
        rwa [partialGainSum_zero, stopLossIntegral_zero hν, sub_zero, one_mul,
          residualMean_zero hh α] at h0
      obtain ⟨a, ha, hdec⟩ := ((thm_main2 hh hα hν hmean_le).out 2 1).mp
        (fun k _ hk ↦ hslt k hk)
      rw [isDecomposable_iff] at hdec
      obtain ⟨μ, hμ, hmap⟩ := hdec
      have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      refine ⟨μ, isBoundedCostLaw_iff.mpr
        ⟨inferInstance, hμ.ae_mem_Icc, fun k ↦ (hμ.integral_eq k).symm ▸ (ha k).2⟩, ?_⟩
      have hmi := channelMutualInfo_misoAwgnKernel_eq h σ μ
      rw [hmap] at hmi
      exact congrArg ENNReal.toReal hmi
  rw [bcCapacity_def, heq_img]

end Papers.arxiv_2111_11637

end
