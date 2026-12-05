module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.ContinuitySets
public import Papers.arxiv_2105_01412.GaussianPathBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2105_01412.GaussianCrossingGrid
import TauCeti.Probability.Moments.Covariance

/-!
# Gaussian Path Crossing and Boundary Nullity Criteria (Proposition `gauss-lemm`)

Formalizes all three parts of Proposition `gauss-lemm` from Hörmann, Kuenzer, and Rice
(Sections 4 and 6 / Appendix A) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with their corollaries for level-set boundaries from Proposition
`l:level1`:

* `measure_volume_eq_alpha_eq_zero` (Part (i)): `P(λ(Y = α) > 0) = 0`.
* `measure_volume_gt_alpha_eq_z_eq_zero` (Part (ii)): `P(λ(Y > α) = z) = 0` for `z ∈ (0, 1)`.
* `measure_supVal_eq_alpha_eq_zero` (Part (iii)): `P(sup_{t ∈ [0,1]} Y(t) = α) = 0`.
* `measure_frontier_levelSet_of_gaussian`, `measure_frontier_levelSet_zero_of_gaussian`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal NNReal

public section

section PartOne

/-- **Proposition `gauss-lemm`, Part (i):** If `Y` is a continuous Gaussian process with
`C_Y(t, t) > 0` for all `t ∈ [0, 1]`, then `P(λ(Y = α) > 0) = 0`. -/
theorem measure_volume_eq_alpha_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(unitInterval, ℝ)} (hY_meas : Measurable Y)
    (hGP : IsGaussianProcess (fun t ω ↦ Y ω t) P)
    (hvar : ∀ t : unitInterval, 0 < covKernel Y P t t) (α : ℝ) :
    P {ω | 0 < (volume : Measure unitInterval) {t : unitInterval | Y ω t = α}} = 0 := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  let shift : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ γ - ContinuousMap.const unitInterval α
  let W : Measure C(unitInterval, ℝ) := P.map (shift ∘ Y)
  have hshift_meas : Measurable (shift ∘ Y) :=
    (continuous_id.sub continuous_const).measurable.comp hY_meas
  have : IsProbabilityMeasure W :=
    (Measure.isProbabilityMeasure_map_iff hshift_meas.aemeasurable).mpr inferInstance
  have hnull : ∀ t : unitInterval, 0 < (t : ℝ) → W {γ : C(unitInterval, ℝ) | γ t = 0} = 0 := by
    intro t _
    have hpre :
        {γ : C(unitInterval, ℝ) | γ t = 0} = (fun γ : C(unitInterval, ℝ) ↦ γ t) ⁻¹' {0} :=
      rfl
    rw [hpre, ← Measure.map_apply (ContinuousMap.measurable_eval t) (measurableSet_singleton 0),
      Measure.map_map (ContinuousMap.measurable_eval t) hshift_meas]
    have hcomp : (fun γ : C(unitInterval, ℝ) ↦ γ t) ∘ (shift ∘ Y) = fun ω ↦ Y ω t - α := by
      ext ω; simp [shift]
    rw [hcomp]
    have hg := hGP.hasGaussianLaw_eval t
    have hgauss_sub : HasGaussianLaw (fun ω ↦ Y ω t - α) P := by
      have := hg.isGaussian_map
      have hm : Measurable (fun x : ℝ ↦ x - α) := measurable_id.sub measurable_const
      refine ⟨hm.comp_aemeasurable hg.aemeasurable, ?_⟩
      change IsGaussian (P.map ((fun x : ℝ ↦ x - α) ∘ (fun ω ↦ Y ω t)))
      rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hg.aemeasurable]
      infer_instance
    have hvar_sub : 0 < Var[fun ω ↦ Y ω t - α; P] := by
      rw [variance_sub_const hg.aemeasurable.aestronglyMeasurable]
      simpa [covKernel_def, covariance_self hg.aemeasurable] using hvar t
    rw [Measure.map_apply_of_aemeasurable hgauss_sub.aemeasurable (measurableSet_singleton 0)]
    exact measure_eq_zero_of_hasGaussianLaw_posVar hgauss_sub hvar_sub 0
  have hae_P : ∀ᵐ ω ∂P,
      (volume : Measure unitInterval) {t : unitInterval | Y ω t = α} = 0 := by
    refine (ae_of_ae_map hshift_meas.aemeasurable
      (MeasureTheory.ae_volume_zero_set_eq_zero_of_eval_null hnull)).mono fun ω hω ↦ ?_
    simpa [shift, sub_eq_zero] using hω
  rw [show {ω | 0 < (volume : Measure unitInterval) {t : unitInterval | Y ω t = α}} =
      {ω | ¬ (volume : Measure unitInterval) {t : unitInterval | Y ω t = α} = 0} by
    ext ω; simp [pos_iff_ne_zero]]
  exact ae_iff.mp hae_P

end PartOne

section PartTwo

private lemma fin_prod_le_prod : ∀ {k : ℕ} (f g : Fin k → ℝ),
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → ∏ i : Fin k, f i ≤ ∏ i : Fin k, g i
  | 0, _, _, _, _ => by simp
  | _ + 1, f, g, hf0, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (fin_prod_le_prod _ _ (fun i ↦ hf0 i.succ) fun i ↦ hfg i.succ)
      (Finset.prod_nonneg fun i _ ↦ hf0 i.succ) (le_trans (hf0 0) (hfg 0))

/-- **Proposition `gauss-lemm`, Part (ii):** For `z ∈ (0, 1)`, if `Y` is a `C^1` Gaussian
process with `C_Y(t, t) > 0` and correlation-determinant lower bound
`det R_{t₁,…,t_l} ≥ c₁ min_{i≠j} |t_i - t_j|^{c₂}`, then `P(λ(Y > α) = z) = 0`. -/
theorem measure_volume_gt_alpha_eq_z_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' : Ω → C(unitInterval, ℝ)} (hY'_meas : Measurable Y')
    (hderiv : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hGP : IsGaussianProcess (fun t ω ↦ Y ω t) P)
    (hvar : ∀ t : unitInterval, 0 < covKernel Y P t t)
    (hcorr : ∀ l : ℕ, 2 ≤ l → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ t : Fin l → unitInterval, StrictMono t →
        c₁ * (minGap t) ^ c₂ ≤ (corrMatrix Y P t).det)
    (α z : ℝ) (hz₀ : 0 < z) (hz₁ : z < 1) :
    P {ω | (volume : Measure unitInterval).real {t : unitInterval | α < Y ω t} = z} = 0 := by
  classical
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hvar_cont : Continuous (fun t : unitInterval ↦ covKernel Y P t t) := by
    have heq : (fun t : unitInterval ↦ covKernel Y P t t) = fun t ↦ Var[fun ω ↦ Y ω t; P] :=
      funext fun t ↦ by rw [covKernel_def, covariance_self (hGP.hasGaussianLaw_eval t).aemeasurable]
    rw [heq]
    exact continuous_variance_of_hasGaussianLaw (fun ω ↦ (Y ω).continuous)
      (fun t ↦ hGP.hasGaussianLaw_eval t)
  obtain ⟨σ₀, hσ₀, hσ₀_le⟩ := exists_pos_le_continuous_unitInterval hvar_cont hvar
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  rw [le_iff_forall_pos_le_add]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hclose₀⟩ := bulinskaya_close_zeros hY'_meas hderiv hGP hvar α (half_pos hε)
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let E_close : Set Ω := {ω | ∃ u v : unitInterval,
    u ≠ v ∧ Y ω u = α ∧ Y ω v = α ∧ |(u : ℝ) - (v : ℝ)| < δ}
  have hclose : P.real E_close < ε / 2 :=
    (measureReal_mono fun ω hω ↦ by
      rcases hω with ⟨u, v, huv, hyu, hyv, hd⟩
      exact ⟨u, v, huv, hyu, hyv, hd.trans_le (min_le_left _ _)⟩).trans_lt hclose₀
  obtain ⟨M_nat, hM_nat⟩ := eventually_atTop.mp
    ((tendsto_measureReal_norm_gt_zero (P := P) hY'_meas).eventually (Iio_mem_nhds (half_pos hε)))
  let M : ℝ := (M_nat : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_lt : P.real {ω | M < ‖Y' ω‖} < ε / 2 := by
    have hsub : {ω | M < ‖Y' ω‖} ⊆ {ω | (M_nat : ℝ) < ‖Y' ω‖} := fun ω hω ↦
      lt_trans (by linarith : (M_nat : ℝ) < M) hω
    exact (measureReal_mono hsub).trans_lt (hM_nat M_nat le_rfl)
  have h0_null : P {ω | Y ω 0 = α} = 0 := by
    have hvar0 : 0 < Var[fun ω ↦ Y ω 0; P] := by
      simpa [covKernel_def, covariance_self (hGP.hasGaussianLaw_eval 0).aemeasurable] using hvar 0
    exact measure_eq_zero_of_hasGaussianLaw_posVar (hGP.hasGaussianLaw_eval 0) hvar0 α
  have h1_null : P {ω | Y ω 1 = α} = 0 := by
    have hvar1 : 0 < Var[fun ω ↦ Y ω 1; P] := by
      simpa [covKernel_def, covariance_self (hGP.hasGaussianLaw_eval 1).aemeasurable] using hvar 1
    exact measure_eq_zero_of_hasGaussianLaw_posVar (hGP.hasGaussianLaw_eval 1) hvar1 α
  have hinf_null : P {ω | Set.Infinite {t : unitInterval | Y ω t = α}} = 0 :=
    measure_infinite_zeros_eq_zero hY'_meas hderiv hGP hvar α
  let K₀ : ℕ := Nat.floor (1 / δ) + 1
  let E_good : Set Ω :=
    {ω | (volume : Measure unitInterval).real {t : unitInterval | α < Y ω t} = z ∧
      Y ω 0 ≠ α ∧ Y ω 1 ≠ α ∧ Set.Finite {t : unitInterval | Y ω t = α} ∧
      (∀ u v : unitInterval, u ≠ v → Y ω u = α → Y ω v = α → δ ≤ |(u : ℝ) - (v : ℝ)|) ∧
      ‖Y' ω‖ ≤ M}
  let E_case (k : ℕ) (S : Finset (Fin (k + 1))) : Set Ω :=
    {ω | ∃ t : Fin k → unitInterval, StrictMono t ∧
      (∀ i : Fin k, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) ∧
      (∀ i j : Fin k, i ≠ j → δ ≤ |(t i : ℝ) - (t j : ℝ)|) ∧
      (∀ i : Fin k, Y ω (t i) = α) ∧
      constTerm k S + ∑ m : Fin k, coeffTerm k S m * (t m : ℝ) = z ∧
      ‖Y' ω‖ ≤ M}
  have hcase_zero : ∀ k ∈ Finset.Icc 1 K₀, ∀ S : Finset (Fin (k + 1)),
      S.Nonempty → S ≠ Finset.univ → P (E_case k S) = 0 := by
    intro k hk S hSne hSprop
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨m₀, hm₀_ne, hm₀_abs⟩ := exists_coeffTerm_ne_zero S hSne hSprop
    have hcorr_k : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t : Fin k → unitInterval,
        StrictMono t → (∀ m₁ m₂ : Fin k, m₁ < m₂ → δ / 2 ≤ (t m₂ : ℝ) - (t m₁ : ℝ)) →
        c₁ * (δ / 2) ^ c₂ ≤ (corrMatrix Y P t).det := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · refine ⟨1, one_pos, 1, one_pos, fun t _ _ ↦ ?_⟩
        rw [Matrix.det_fin_one, corrMatrix_apply, corrKernel_def]
        have h := hvar (t 0)
        rw [Real.sqrt_mul_self h.le, div_self h.ne']
        simp only [Real.rpow_one, one_mul]
        linarith
      · obtain ⟨c₁, hc₁, c₂, hc₂, hdet_k⟩ := hcorr k hk2
        refine ⟨c₁, hc₁, c₂, hc₂, fun t ht_strict ht_gap ↦ ?_⟩
        have hmin : δ / 2 ≤ minGap t := le_minGap_of_forall hk2 t fun i j hij ↦ by
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht_strict hlt)))]
            exact ht_gap i j hlt
          · rw [abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht_strict hlt)))]
            exact ht_gap j i hlt
        have hrpow : (δ / 2) ^ c₂ ≤ (minGap t) ^ c₂ :=
          Real.rpow_le_rpow (by positivity) hmin hc₂.le
        exact (mul_le_mul_of_nonneg_left hrpow hc₁.le).trans (hdet_k t ht_strict)
    obtain ⟨c₁, hc₁, c₂, hc₂, hcorr_sep⟩ := hcorr_k
    let d₀ : ℝ := σ₀ ^ k * (c₁ * (δ / 2) ^ c₂)
    have hd₀ : 0 < d₀ := by positivity
    let Ck : ℝ :=
      (2 * k + 1) * (2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) * (2 * M) ^ k
    have hCk_nonneg : 0 ≤ Ck := by positivity
    have hbound : ∀ n : ℕ, 4 ≤ (n : ℝ) * δ → P.real (E_case k S) ≤ Ck / (n : ℝ) := by
      intro n hnδ
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, Nat.cast_zero, zero_mul] at hnδ; linarith
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      let G : Finset (Fin k → Fin n) := Finset.univ.filter fun j ↦
        |(n : ℝ) * constTerm k S + ∑ m : Fin k, coeffTerm k S m * (j m : ℝ) - (n : ℝ) * z| ≤
          (k : ℝ)
      let G_sep : Finset (Fin k → Fin n) := G.filter fun j ↦
        ∀ m₁ m₂ : Fin k, m₁ < m₂ → δ / 2 ≤ ((j m₂ : ℝ) - (j m₁ : ℝ)) / (n : ℝ)
      have hG_card : G_sep.card ≤ (2 * k + 1) * n ^ (k - 1) :=
        (Finset.card_le_card (Finset.filter_subset _ G)).trans
          (gridSet_card_le (constTerm k S) z (coeffTerm k S) m₀ hm₀_abs)
      let A (j : Fin k → Fin n) : Set Ω :=
        {ω | ∀ m : Fin k, |Y ω (gridPt n (j m).1 (Nat.le_of_lt (j m).2)) - α| ≤ M / (n : ℝ)}
      have hE_sub : E_case k S ⊆ ⋃ j ∈ G_sep, A j := by
        intro ω ⟨t, ht_strict, ht_01, ht_sep, hYt, hsum_z, hY'M⟩
        let j : Fin k → Fin n := fun m ↦
          ⟨Nat.floor ((n : ℝ) * (t m).1), gridFloor_lt_of_lt_one hn_pos (ht_01 m).2⟩
        have hr : ∀ m : Fin k, (j m : ℝ) / n ≤ (t m : ℝ) ∧
            (t m : ℝ) - (j m : ℝ) / n ≤ 1 / n := fun m ↦ gridPt_dist_le hn_pos (t m)
        have hj_G : j ∈ G := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hid : (n : ℝ) * constTerm k S + ∑ m : Fin k, coeffTerm k S m * (j m : ℝ) -
              (n : ℝ) * z =
              (n : ℝ) * ∑ m : Fin k, coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ)) := by
            calc (n : ℝ) * constTerm k S + ∑ m : Fin k, coeffTerm k S m * (j m : ℝ) - (n : ℝ) * z
                = (n : ℝ) * constTerm k S + ∑ m : Fin k, coeffTerm k S m * (j m : ℝ) -
                    (n : ℝ) * (constTerm k S + ∑ m : Fin k, coeffTerm k S m * (t m : ℝ)) := by
                  rw [hsum_z]
              _ = ∑ m : Fin k, coeffTerm k S m * (j m : ℝ) -
                    (n : ℝ) * ∑ m : Fin k, coeffTerm k S m * (t m : ℝ) := by ring
              _ = (n : ℝ) * ∑ m : Fin k, coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun m _ ↦ ?_
                  field_simp [hn_real.ne']
          rw [hid, abs_mul, abs_of_pos hn_real]
          have hsum_abs : |∑ m : Fin k, coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ))| ≤
              (k : ℝ) / (n : ℝ) := by
            calc |∑ m : Fin k, coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ))|
                ≤ ∑ m : Fin k, |coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m : Fin k, (1 / (n : ℝ)) := by
                  refine Finset.sum_le_sum fun m _ ↦ ?_
                  rw [abs_mul, abs_sub_comm]
                  have hc_le : |coeffTerm k S m| ≤ 1 := abs_coeffTerm_le_one S m
                  have hd_le : |(t m : ℝ) - (j m : ℝ) / n| ≤ 1 / (n : ℝ) := by
                    rw [abs_of_nonneg (sub_nonneg.mpr (hr m).1)]; exact (hr m).2
                  calc |coeffTerm k S m| * |(t m : ℝ) - (j m : ℝ) / n|
                      ≤ 1 * (1 / (n : ℝ)) := mul_le_mul hc_le hd_le (abs_nonneg _) zero_le_one
                    _ = 1 / (n : ℝ) := one_mul _
              _ = (k : ℝ) / (n : ℝ) := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
          calc (n : ℝ) * |∑ m : Fin k, coeffTerm k S m * ((j m : ℝ) / n - (t m : ℝ))|
              ≤ (n : ℝ) * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_abs hn_real.le
            _ = (k : ℝ) := by field_simp [hn_real.ne']
        have hj_mem : j ∈ G_sep := by
          rw [Finset.mem_filter]
          refine ⟨hj_G, fun m₁ m₂ hm₁₂ ↦ ?_⟩
          have hsep := ht_sep m₁ m₂ hm₁₂.ne
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (ht_strict hm₁₂)))]
            at hsep
          have h1n : 1 / (n : ℝ) ≤ δ / 2 := by
            rw [div_le_div_iff₀ hn_real two_pos]; linarith
          calc δ / 2 ≤ δ - 1 / (n : ℝ) := by linarith
            _ ≤ ((t m₂ : ℝ) - (t m₁ : ℝ)) - ((t m₂ : ℝ) - (j m₂ : ℝ) / n) := by
                linarith [(hr m₂).2]
            _ ≤ (j m₂ : ℝ) / n - (j m₁ : ℝ) / n := by linarith [(hr m₁).1]
            _ = ((j m₂ : ℝ) - (j m₁ : ℝ)) / (n : ℝ) := by ring
        refine Set.mem_biUnion hj_mem fun m ↦ ?_
        let gm := gridPt n (j m).1 (Nat.le_of_lt (j m).2)
        have hgm_le : gm ≤ t m := (hr m).1
        have hmvt := abs_sub_le_of_hasPathDeriv_bound (hderiv ω) hgm_le fun s _ _ ↦
          ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm (Y' ω) s)).trans hY'M
        rw [← hYt m, abs_sub_comm]
        have habs : |(gm : ℝ) - (t m : ℝ)| ≤ 1 / (n : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgm_le))]
          exact (hr m).2
        calc |Y ω (t m) - Y ω gm| ≤ M * |(gm : ℝ) - (t m : ℝ)| := by
              simpa [abs_sub_comm] using hmvt
          _ ≤ M * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left habs hM_pos.le
          _ = M / (n : ℝ) := by ring
      have hterm_le : ∀ j ∈ G_sep,
          P.real (A j) ≤ (2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) *
            (2 * M / (n : ℝ)) ^ k := by
        intro j hjG
        have hj_sep := (Finset.mem_filter.mp hjG).2
        let g : Fin k → unitInterval := fun m ↦ gridPt n (j m).1 (Nat.le_of_lt (j m).2)
        have hg_gap : ∀ m₁ m₂ : Fin k, m₁ < m₂ → δ / 2 ≤ (g m₂ : ℝ) - (g m₁ : ℝ) :=
          fun m₁ m₂ hm₁₂ ↦ by
            simpa [g, gridPt_coe, sub_div] using hj_sep m₁ m₂ hm₁₂
        have hg_strict : StrictMono g := fun m₁ m₂ hm₁₂ ↦ by
          change (g m₁ : ℝ) < (g m₂ : ℝ)
          linarith [hg_gap m₁ m₂ hm₁₂]
        let X : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ WithLp.toLp 2 (fun m ↦ Y ω (g m))
        have hX := hasGaussianLaw_fin_of_isGaussianProcess hGP g
        have hdet : d₀ ≤ (TauCeti.covMatrix (P.map X)).det := by
          rw [covMatrix_map_toLp hX, covMatrix_eval_fin_det g hvar]
          have hprod_le : σ₀ ^ k ≤ ∏ i : Fin k, covKernel Y P (g i) (g i) := by
            calc σ₀ ^ k = ∏ _i : Fin k, σ₀ := by simp
              _ ≤ ∏ i : Fin k, covKernel Y P (g i) (g i) :=
                  fin_prod_le_prod _ _ (fun _ ↦ hσ₀.le) fun i ↦ hσ₀_le (g i)
          exact mul_le_mul hprod_le (hcorr_sep g hg_strict hg_gap)
            (mul_nonneg hc₁.le (Real.rpow_nonneg (by positivity) _))
            (Finset.prod_nonneg fun i _ ↦ (hvar (g i)).le)
        have hbox := measureReal_box_le_of_hasGaussianLaw hX hd₀ hdet (fun _ ↦ α)
          (fun _ ↦ M / (n : ℝ)) (fun _ ↦ by positivity)
        simpa [X, A, g, mul_div_assoc] using hbox
      have hP_le : P (E_case k S) ≤ ∑ j ∈ G_sep, P (A j) :=
        (measure_mono hE_sub).trans (measure_biUnion_finset_le G_sep A)
      have hPreal_le : P.real (E_case k S) ≤ ∑ j ∈ G_sep, P.real (A j) := by
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) hP_le)
          |>.trans_eq (ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _)
      have hsum_le : ∑ j ∈ G_sep, P.real (A j) ≤
          (G_sep.card : ℝ) * ((2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) *
            (2 * M / (n : ℝ)) ^ k) := by
        calc ∑ j ∈ G_sep, P.real (A j)
            ≤ ∑ _j ∈ G_sep, ((2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) *
                (2 * M / (n : ℝ)) ^ k) := Finset.sum_le_sum hterm_le
          _ = (G_sep.card : ℝ) * ((2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) *
                (2 * M / (n : ℝ)) ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hcard_real : (G_sep.card : ℝ) ≤ (2 * (k : ℝ) + 1) * (n : ℝ) ^ (k - 1) := by
        exact_mod_cast hG_card
      have hpow_eq : (n : ℝ) ^ (k - 1) * (2 * M / (n : ℝ)) ^ k = (2 * M) ^ k / (n : ℝ) := by
        rw [div_pow]
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        conv_lhs => rhs; rhs; rw [hk_eq, pow_succ]
        have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn_real.ne'
        field_simp [hn_real.ne', hpow_ne]
      calc P.real (E_case k S) ≤ _ := hPreal_le.trans hsum_le
        _ ≤ ((2 * (k : ℝ) + 1) * (n : ℝ) ^ (k - 1)) * ((2 * Real.pi) ^ (-(k : ℝ) / 2) *
              d₀ ^ (-(1 : ℝ) / 2) * (2 * M / (n : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
        _ = (2 * (k : ℝ) + 1) * (2 * Real.pi) ^ (-(k : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) *
              ((n : ℝ) ^ (k - 1) * (2 * M / (n : ℝ)) ^ k) := by ring
        _ = Ck / (n : ℝ) := by rw [hpow_eq]; dsimp only [Ck]; ring
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    rw [le_iff_forall_pos_le_add]
    intro η hη
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (4 / δ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Ck / η)
    let n : ℕ := max n₁ n₂ + 1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn4 : 4 ≤ (n : ℝ) * δ := by
      have h1 : 4 / δ < (n : ℝ) :=
        hn₁.trans_le (by exact_mod_cast Nat.le_succ_of_le (le_max_left _ _))
      exact (div_lt_iff₀ hδ).mp h1 |>.le
    have hn_eta : Ck / (n : ℝ) ≤ η := by
      have h2 : Ck / η < (n : ℝ) :=
        hn₂.trans_le (by exact_mod_cast Nat.le_succ_of_le (le_max_right _ _))
      exact (div_le_iff₀ hn_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp h2 |>.le)
    exact (hbound n hn4).trans hn_eta |>.trans (by linarith)
  let S_set (k : ℕ) : Finset (Finset (Fin (k + 1))) :=
    Finset.univ.filter fun S ↦ S.Nonempty ∧ S ≠ Finset.univ
  have hEgood_sub : E_good ⊆ ⋃ k ∈ Finset.Icc 1 K₀, ⋃ S ∈ S_set k, E_case k S := by
    intro ω ⟨hmeas, hy0, hy1, hZ_fin, hsep, hY'M⟩
    have hZ_ne : ({t : unitInterval | Y ω t = α}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hne_val : ∀ t : unitInterval, Y ω t ≠ α := fun t ht ↦ by
        have : t ∈ (∅ : Set unitInterval) := hempty ▸ ht
        exact this
      have hex_gt : ∃ t₁ : unitInterval, α < Y ω t₁ := by
        by_contra h
        push Not at h
        have hem : {t : unitInterval | α < Y ω t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun t ht ↦ (not_le.mpr ht) (h t)
        rw [hem, measureReal_empty] at hmeas
        linarith
      have hex_lt : ∃ t₀ : unitInterval, Y ω t₀ < α := by
        by_contra h
        push Not at h
        have huniv : {t : unitInterval | α < Y ω t} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun t ↦ lt_of_le_of_ne (h t) (hne_val t).symm
        rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one] at hmeas
        linarith
      obtain ⟨t₁, ht₁⟩ := hex_gt
      obtain ⟨t₀, ht₀⟩ := hex_lt
      have hcont : Continuous (Set.IccExtend zero_le_one (Y ω)) :=
        (Y ω).continuous.comp continuous_projIcc
      obtain ⟨w, hw1, hw2, hwy⟩ : ∃ w : ℝ, min t₀.1 t₁.1 ≤ w ∧ w ≤ max t₀.1 t₁.1 ∧
          Set.IccExtend zero_le_one (Y ω) w = α := by
        rcases le_total t₀.1 t₁.1 with hle | hle
        · have hivt : α ∈ Set.IccExtend zero_le_one (Y ω) '' Set.Icc t₀.1 t₁.1 :=
            intermediate_value_Icc hle hcont.continuousOn
              ⟨by rw [Set.IccExtend_of_mem zero_le_one _ t₀.2]; exact ht₀.le,
                by rw [Set.IccExtend_of_mem zero_le_one _ t₁.2]; exact ht₁.le⟩
          obtain ⟨w, ⟨hw1, hw2⟩, hwy⟩ := hivt
          exact ⟨w, min_le_of_left_le hw1, le_max_of_le_right hw2, hwy⟩
        · have hivt : α ∈ Set.IccExtend zero_le_one (Y ω) '' Set.Icc t₁.1 t₀.1 :=
            intermediate_value_Icc' hle hcont.continuousOn
              ⟨by rw [Set.IccExtend_of_mem zero_le_one _ t₀.2]; exact ht₀.le,
                by rw [Set.IccExtend_of_mem zero_le_one _ t₁.2]; exact ht₁.le⟩
          obtain ⟨w, ⟨hw1, hw2⟩, hwy⟩ := hivt
          exact ⟨w, min_le_of_right_le hw1, le_max_of_le_left hw2, hwy⟩
      have hw01 : w ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(le_min t₀.2.1 t₁.2.1).trans hw1, hw2.trans (max_le t₀.2.2 t₁.2.2)⟩
      exact hne_val ⟨w, hw01⟩ (by rwa [← Set.IccExtend_of_mem zero_le_one (Y ω) hw01])
    let Z : Finset unitInterval := hZ_fin.toFinset
    let k : ℕ := Z.card
    have hk1 : 1 ≤ k := Finset.card_pos.mpr (by simpa [Z] using hZ_ne)
    let t : Fin k ↪o unitInterval := Z.orderEmbOfFin rfl
    have ht_zeros : ∀ u : unitInterval, Y ω u = α ↔ u ∈ Set.range t := fun u ↦ by
      rw [Finset.range_orderEmbOfFin]
      simp [Z]
    have ht_step :
        ∀ m : ℕ, (hm : m < k) → (m : ℝ) * δ ≤ (t ⟨m, hm⟩ : ℝ) - (t ⟨0, hk1⟩ : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt_m : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ :=
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
        have hne_t : t ⟨m, by omega⟩ ≠ t ⟨m + 1, hm⟩ := t.strictMono.injective.ne hlt_m.ne
        have hstep := hsep _ _ hne_t ((ht_zeros _).mpr ⟨_, rfl⟩) ((ht_zeros _).mpr ⟨_, rfl⟩)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (t.strictMono hlt_m)))]
          at hstep
        have ih' := ih (by omega)
        push_cast
        linarith
    have hk_le : k ≤ K₀ := by
      have hk1_lt : k - 1 < k := Nat.sub_lt hk1 zero_lt_one
      have hspan := ht_step (k - 1) hk1_lt
      have hle1 : (t ⟨k - 1, hk1_lt⟩ : ℝ) - (t ⟨0, hk1⟩ : ℝ) ≤ 1 := by
        linarith [(t ⟨k - 1, hk1_lt⟩).2.2, (t ⟨0, hk1⟩).2.1]
      have hprod : ((k - 1 : ℕ) : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (hspan.trans hle1)
      have hfloor : k - 1 ≤ Nat.floor (1 / δ) := Nat.le_floor hprod
      omega
    obtain ⟨S, hSne, hSprop, hsum_z⟩ :=
      zeros_sign_partition hz₀ hz₁ hy0 hy1 t t.strictMono ht_zeros hmeas
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hSprop⟩) ?_)
    refine ⟨t, t.strictMono, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, hsum_z, hY'M⟩
    · refine ⟨lt_of_le_of_ne (t i).2.1 fun h ↦ hy0 ?_, lt_of_le_of_ne (t i).2.2 fun h ↦ hy1 ?_⟩
      · have ht0 : t i = 0 := Subtype.ext h.symm
        exact ht0 ▸ (ht_zeros (t i)).mpr ⟨i, rfl⟩
      · have ht1 : t i = 1 := Subtype.ext h
        exact ht1 ▸ (ht_zeros (t i)).mpr ⟨i, rfl⟩
    · exact hsep _ _ (t.strictMono.injective.ne hij) ((ht_zeros _).mpr ⟨i, rfl⟩)
        ((ht_zeros _).mpr ⟨j, rfl⟩)
    · exact (ht_zeros (t i)).mpr ⟨i, rfl⟩
  have hEgood_null : P E_good = 0 := by
    refine measure_mono_null hEgood_sub ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun S hS ↦ ?_
    exact hcase_zero k hk S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2
  have hEgood_real : P.real E_good = 0 := by rw [Measure.real_def, hEgood_null, ENNReal.toReal_zero]
  have hmain_sub :
      {ω | (volume : Measure unitInterval).real {t : unitInterval | α < Y ω t} = z} ⊆
        E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α} ∪
          {ω | Set.Infinite {t : unitInterval | Y ω t = α}} ∪ E_close ∪ {ω | M < ‖Y' ω‖} := by
    intro ω hmeas
    by_cases h0 : Y ω 0 = α; · left; left; left; left; right; exact h0
    by_cases h1 : Y ω 1 = α; · left; left; left; right; exact h1
    by_cases hinf : Set.Infinite {t : unitInterval | Y ω t = α}; · left; left; right; exact hinf
    by_cases hcl : ω ∈ E_close; · left; right; exact hcl
    by_cases hM : M < ‖Y' ω‖; · right; exact hM
    left; left; left; left; left
    refine ⟨hmeas, h0, h1, Set.not_infinite.mp hinf, fun u v huv hyu hyv ↦ ?_, not_lt.mp hM⟩
    by_contra hlt
    exact hcl ⟨u, v, huv, hyu, hyv, not_le.mp hlt⟩
  have htot :
      P.real {ω | (volume : Measure unitInterval).real {t : unitInterval | α < Y ω t} = z} ≤
        P.real E_good + P.real {ω | Y ω 0 = α} + P.real {ω | Y ω 1 = α} +
          P.real {ω | Set.Infinite {t : unitInterval | Y ω t = α}} +
          P.real E_close + P.real {ω | M < ‖Y' ω‖} := by
    have hm := measureReal_mono (μ := P) hmain_sub
    have hu1 := measureReal_union_le (μ := P)
      (E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α} ∪
        {ω | Set.Infinite {t : unitInterval | Y ω t = α}} ∪ E_close) {ω | M < ‖Y' ω‖}
    have hu2 := measureReal_union_le (μ := P)
      (E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α} ∪
        {ω | Set.Infinite {t : unitInterval | Y ω t = α}}) E_close
    have hu3 := measureReal_union_le (μ := P)
      (E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α})
      {ω | Set.Infinite {t : unitInterval | Y ω t = α}}
    have hu4 := measureReal_union_le (μ := P) (E_good ∪ {ω | Y ω 0 = α}) {ω | Y ω 1 = α}
    have hu5 := measureReal_union_le (μ := P) E_good {ω | Y ω 0 = α}
    linarith
  have h0r : P.real {ω | Y ω 0 = α} = 0 := by rw [Measure.real_def, h0_null, ENNReal.toReal_zero]
  have h1r : P.real {ω | Y ω 1 = α} = 0 := by rw [Measure.real_def, h1_null, ENNReal.toReal_zero]
  have hinfr : P.real {ω | Set.Infinite {t : unitInterval | Y ω t = α}} = 0 := by
    rw [Measure.real_def, hinf_null, ENNReal.toReal_zero]
  linarith

end PartTwo

section PartThree

/-- **Proposition `gauss-lemm`, Part (iii):** If `Y` is a `C^2` Gaussian process such that
`(Y(t₁), …, Y(t_l), Y'(t₁), …, Y'(t_l), Y''(t₁), …, Y''(t_l))` is non-degenerate for every
`0 ≤ t₁ < ⋯ < t_l ≤ 1`, then `P(sup_{t ∈ [0, 1]} Y(t) = α) = 0`. -/
theorem measure_supVal_eq_alpha_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' Y'' : Ω → C(unitInterval, ℝ)} (hY''_meas : Measurable Y'')
    (hderiv1 : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hderiv2 : ∀ ω, HasPathDeriv (Y' ω) (Y'' ω))
    (hGP : IsGaussianProcess (jetProcess Y Y' Y'') P)
    (hnondeg : ∀ l : ℕ, 1 ≤ l → ∀ t : Fin l → unitInterval, StrictMono t →
      (jetCovMatrix Y Y' Y'' P t).PosDef)
    (α : ℝ) :
    P {ω | (Y ω).supVal = α} = 0 := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  let pairVal (s : unitInterval) (i : Fin 2) (ω : Ω) : ℝ := if i = 0 then Y ω s else Y' ω s
  let pairCov (s : unitInterval) : Matrix (Fin 2) (Fin 2) ℝ := covMatrixFin (pairVal s) P
  have hpair_pd : ∀ s : unitInterval, (pairCov s).PosDef := by
    intro s
    have hM := hnondeg 1 le_rfl (fun _ ↦ s) (fun i j hij ↦ absurd hij (by omega))
    have hHerm : (pairCov s).IsHermitian := by
      ext i j
      simp [pairCov, covMatrixFin_apply, covariance_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    let w : Fin 3 × Fin 1 → ℝ := fun a ↦ if a.1 = 0 then v 0 else if a.1 = 1 then v 1 else 0
    have hw_ne : w ≠ 0 := fun hw ↦ hv (by
      ext i
      fin_cases i
      · simpa [w] using congrFun hw (0, 0)
      · simpa [w] using congrFun hw (1, 0))
    have hpos := hM.dotProduct_mulVec_pos hw_ne
    have heq :
        star v ⬝ᵥ Matrix.mulVec (pairCov s) v =
          star w ⬝ᵥ Matrix.mulVec (jetCovMatrix Y Y' Y'' P (fun _ ↦ s)) w := by
      have hjp0 : jetProcess Y Y' Y'' (0, s) = fun ω ↦ Y ω s := rfl
      have hjp1 : jetProcess Y Y' Y'' (1, s) = fun ω ↦ Y' ω s := rfl
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.sum_univ_one, w, pairCov, pairVal, covMatrixFin_apply,
        jetCovMatrix_apply]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, mul_zero, hjp0, hjp1]
    rwa [heq]
  have hY_g : ∀ s : unitInterval, HasGaussianLaw (fun ω ↦ Y ω s) P :=
    fun s ↦ hGP.hasGaussianLaw_eval (0, s)
  have hY'_g : ∀ s : unitInterval, HasGaussianLaw (fun ω ↦ Y' ω s) P :=
    fun s ↦ hGP.hasGaussianLaw_eval (1, s)
  have hYY'_g : ∀ s : unitInterval, HasGaussianLaw (fun ω ↦ Y ω s + Y' ω s) P := by
    intro s
    have h2 := hasGaussianLaw_fin_of_isGaussianProcess hGP ![((0 : Fin 3), s), ((1 : Fin 3), s)]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
    simpa [L, Function.comp_def] using h2.map L
  have hdet_cont : Continuous (fun s : unitInterval ↦ (pairCov s).det) := by
    have h00 : Continuous (fun s : unitInterval ↦ pairCov s 0 0) := by
      simpa [pairCov, pairVal, covMatrixFin_apply, covariance_self (hY_g _).aemeasurable] using
        continuous_variance_of_hasGaussianLaw (fun ω ↦ (Y ω).continuous) hY_g
    have h11 : Continuous (fun s : unitInterval ↦ pairCov s 1 1) := by
      simpa [pairCov, pairVal, covMatrixFin_apply, covariance_self (hY'_g _).aemeasurable] using
        continuous_variance_of_hasGaussianLaw (fun ω ↦ (Y' ω).continuous) hY'_g
    have h01 : Continuous (fun s : unitInterval ↦ pairCov s 0 1) := by
      simpa [pairCov, pairVal, covMatrixFin_apply] using
        continuous_cov_of_hasGaussianLaw (fun ω ↦ (Y ω).continuous)
          (fun ω ↦ (Y' ω).continuous) hY_g hY'_g hYY'_g
    have h10 : Continuous (fun s : unitInterval ↦ pairCov s 1 0) := by
      simpa [pairCov, pairVal, covMatrixFin_apply, covariance_comm] using h01
    have hdet_eq : (fun s : unitInterval ↦ (pairCov s).det) =
        fun s ↦ pairCov s 0 0 * pairCov s 1 1 - pairCov s 0 1 * pairCov s 1 0 :=
      funext fun s ↦ Matrix.det_fin_two (pairCov s)
    rw [hdet_eq]
    exact (h00.mul h11).sub (h01.mul h10)
  obtain ⟨d₀, hd₀, hd₀_le⟩ :=
    exists_pos_le_continuous_unitInterval hdet_cont fun s ↦ (hpair_pd s).det_pos
  have hvar_pos : ∀ s : unitInterval, 0 < Var[fun ω ↦ Y ω s; P] := fun s ↦ by
    have hpos := (hpair_pd s).dotProduct_mulVec_pos (x := ![1, 0]) (by simp)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, pairCov, pairVal, covMatrixFin_apply,
      covariance_self (hY_g s).aemeasurable] using hpos
  have h0_null : P {ω | Y ω 0 = α} = 0 :=
    measure_eq_zero_of_hasGaussianLaw_posVar (hY_g 0) (hvar_pos 0) α
  have h1_null : P {ω | Y ω 1 = α} = 0 :=
    measure_eq_zero_of_hasGaussianLaw_posVar (hY_g 1) (hvar_pos 1) α
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  rw [le_iff_forall_pos_le_add]
  intro ε hε
  obtain ⟨M_nat, hM_nat⟩ := eventually_atTop.mp
    ((tendsto_measureReal_norm_gt_zero (P := P) hY''_meas).eventually (Iio_mem_nhds hε))
  let M : ℝ := (M_nat : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_lt : P.real {ω | M < ‖Y'' ω‖} < ε := by
    have hsub : {ω | M < ‖Y'' ω‖} ⊆ {ω | (M_nat : ℝ) < ‖Y'' ω‖} := fun ω hω ↦
      lt_trans (by linarith : (M_nat : ℝ) < M) hω
    exact (measureReal_mono hsub).trans_lt (hM_nat M_nat le_rfl)
  let E_good : Set Ω := {ω | (Y ω).supVal = α ∧ Y ω 0 ≠ α ∧ Y ω 1 ≠ α ∧ ‖Y'' ω‖ ≤ M}
  let C₂ : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2) * d₀ ^ (-(1 : ℝ) / 2) * (4 * M ^ 2)
  have hE_bound : ∀ n : ℕ, 1 ≤ n → P.real E_good ≤ ((n : ℝ) + 1) * C₂ / (n : ℝ) ^ 3 := by
    intro n hn
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let A (j : Fin (n + 1)) : Set Ω :=
      {ω | |Y ω (gridPt n j.1 (Nat.le_of_lt_succ j.2)) - α| ≤ M / (n : ℝ) ^ 2 ∧
        |Y' ω (gridPt n j.1 (Nat.le_of_lt_succ j.2))| ≤ M / (n : ℝ)}
    have hsub : E_good ⊆ ⋃ j : Fin (n + 1), A j := by
      intro ω ⟨hsup, hy0, hy1, hY''M⟩
      obtain ⟨t₀, ht₀⟩ := (Y ω).exists_apply_eq_supVal
      have ht0 : 0 < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 fun h ↦
        hy0 ((Subtype.ext h : 0 = t₀) ▸ ht₀.trans hsup)
      have ht1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 fun h ↦
        hy1 ((Subtype.ext h : t₀ = 1) ▸ ht₀.trans hsup)
      have hY'0 : Y' ω t₀ = 0 := hasDeriv_eq_zero_of_supVal_interior (hderiv1 ω) ht0 ht1 ht₀
      have hfl : Nat.floor ((n : ℝ) * t₀.1) ≤ n :=
        Nat.floor_le_of_le (by simpa using mul_le_of_le_one_right (Nat.cast_nonneg n) t₀.2.2)
      let j : Fin (n + 1) := ⟨Nat.floor ((n : ℝ) * t₀.1), Nat.lt_succ_of_le hfl⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      let gj := gridPt n j.1 (Nat.le_of_lt_succ j.2)
      have hgj := gridPt_dist_le hn t₀
      have hgj_le : gj ≤ t₀ := hgj.1
      have hdist_gj : |(gj : ℝ) - (t₀ : ℝ)| ≤ 1 / (n : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgj_le))]
        simpa [gj, gridPt_coe] using hgj.2
      have hY'_bound : ∀ s : unitInterval, gj ≤ s → s ≤ t₀ → |Y' ω s| ≤ M / (n : ℝ) := by
        intro s hgs hst
        have hmvt2 := abs_sub_le_of_hasPathDeriv_bound (hderiv2 ω) hst fun u _ _ ↦
          ((Real.norm_eq_abs _).symm.trans_le (ContinuousMap.norm_coe_le_norm (Y'' ω) u)).trans
            hY''M
        rw [hY'0, sub_zero] at hmvt2
        have hst_dist : |(s : ℝ) - (t₀ : ℝ)| ≤ 1 / (n : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
          have h1 : (gj : ℝ) ≤ (s : ℝ) := hgs
          have h2 : (t₀ : ℝ) - (gj : ℝ) ≤ 1 / (n : ℝ) := by simpa [gj, gridPt_coe] using hgj.2
          linarith
        calc |Y' ω s| ≤ M * |(s : ℝ) - (t₀ : ℝ)| := hmvt2
          _ ≤ M * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hst_dist hM_pos.le
          _ = M / (n : ℝ) := by ring
      have hmvt1 := abs_sub_le_of_hasPathDeriv_bound (hderiv1 ω) hgj_le hY'_bound
      have hY_gj : |Y ω gj - α| ≤ M / (n : ℝ) ^ 2 := by
        rw [← hsup, ← ht₀]
        calc |Y ω gj - Y ω t₀| ≤ (M / (n : ℝ)) * |(gj : ℝ) - (t₀ : ℝ)| := hmvt1
          _ ≤ (M / (n : ℝ)) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdist_gj (by positivity)
          _ = M / (n : ℝ) ^ 2 := by ring
      exact ⟨hY_gj, hY'_bound gj le_rfl hgj_le⟩
    have hterm_le : ∀ j : Fin (n + 1),
        P.real (A j) ≤ C₂ / (n : ℝ) ^ 3 := by
      intro j
      let gj := gridPt n j.1 (Nat.le_of_lt_succ j.2)
      let X : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 (pairVal gj · ω)
      have hX : HasGaussianLaw X P := by
        have heq : (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
            jetProcess Y Y' Y'' (![((0 : Fin 3), gj), ((1 : Fin 3), gj)] i) ω)) = X := by
          ext ω i
          fin_cases i <;> simp [pairVal, X]
        rw [← heq]
        exact hasGaussianLaw_fin_of_isGaussianProcess hGP ![((0 : Fin 3), gj), ((1 : Fin 3), gj)]
      have hdet : d₀ ≤ (TauCeti.covMatrix (P.map X)).det := by
        rw [covMatrix_map_toLp hX]
        exact hd₀_le gj
      have hbox := measureReal_box_le_of_hasGaussianLaw hX hd₀ hdet ![α, 0]
        ![M / (n : ℝ) ^ 2, M / (n : ℝ)] (fun i ↦ by fin_cases i <;> dsimp <;> positivity)
      have hA_sub : A j ⊆
          {ω | ∀ i : Fin 2, |X ω i - ![α, 0] i| ≤ ![M / (n : ℝ) ^ 2, M / (n : ℝ)] i} := by
        intro ω ⟨h1, h2⟩ i
        fin_cases i
        · simpa [X, pairVal] using h1
        · simpa [X, pairVal] using h2
      have hprod :
          (∏ i : Fin 2, 2 * ![M / (n : ℝ) ^ 2, M / (n : ℝ)] i) = 4 * M ^ 2 / (n : ℝ) ^ 3 := by
        rw [Fin.prod_univ_two]; simp; ring
      refine (measureReal_mono hA_sub).trans (hbox.trans ?_)
      rw [hprod]
      dsimp only [C₂]; ring_nf; rfl
    have hP_le : P E_good ≤ ∑ j : Fin (n + 1), P (A j) :=
      (measure_mono hsub).trans ((measure_iUnion_le A).trans_eq (tsum_fintype _))
    have hPreal_le : P.real E_good ≤ ∑ j : Fin (n + 1), P.real (A j) := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) hP_le)
        |>.trans_eq (ENNReal.toReal_sum fun j _ ↦ measure_ne_top P _)
    calc P.real E_good ≤ ∑ j : Fin (n + 1), P.real (A j) := hPreal_le
      _ ≤ ∑ _j : Fin (n + 1), (C₂ / (n : ℝ) ^ 3) := Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = ((n : ℝ) + 1) * C₂ / (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
  have hE_null : P.real E_good = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    rw [le_iff_forall_pos_le_add]
    intro η hη
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C₂ / η)
    let n : ℕ := n₀ + 1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.succ_pos _)
    have hC₂_nonneg : 0 ≤ C₂ := by positivity
    have h1 : ((n : ℝ) + 1) * C₂ / (n : ℝ) ^ 3 ≤ 2 * C₂ / (n : ℝ) ^ 2 := by
      calc ((n : ℝ) + 1) * C₂ / (n : ℝ) ^ 3
          ≤ (2 * (n : ℝ)) * C₂ / (n : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC₂_nonneg)
              (by positivity)
        _ = 2 * C₂ / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have h2 : 2 * C₂ / (n : ℝ) ^ 2 ≤ 2 * C₂ / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by nlinarith)
    have h3 : 2 * C₂ / (n : ℝ) ≤ η := by
      have hgt : 2 * C₂ / η < (n : ℝ) := hn₀.trans_le (by exact_mod_cast Nat.le_succ _)
      have hmul : 2 * C₂ < (n : ℝ) * η := (div_lt_iff₀ hη).mp hgt
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    exact (hE_bound n (Nat.succ_pos _)).trans (h1.trans (h2.trans h3)) |>.trans (by linarith)
  have hmain_sub : {ω | (Y ω).supVal = α} ⊆
      E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α} ∪ {ω | M < ‖Y'' ω‖} := by
    intro ω hsup
    by_cases h0 : Y ω 0 = α; · left; left; right; exact h0
    by_cases h1 : Y ω 1 = α; · left; right; exact h1
    by_cases hM : M < ‖Y'' ω‖; · right; exact hM
    left; left; left; exact ⟨hsup, h0, h1, not_lt.mp hM⟩
  have htot : P.real {ω | (Y ω).supVal = α} ≤
      P.real E_good + P.real {ω | Y ω 0 = α} +
        P.real {ω | Y ω 1 = α} + P.real {ω | M < ‖Y'' ω‖} := by
    have hm := measureReal_mono (μ := P) hmain_sub
    have hu1 := measureReal_union_le (μ := P)
      (E_good ∪ {ω | Y ω 0 = α} ∪ {ω | Y ω 1 = α}) {ω | M < ‖Y'' ω‖}
    have hu2 := measureReal_union_le (μ := P) (E_good ∪ {ω | Y ω 0 = α}) {ω | Y ω 1 = α}
    have hu3 := measureReal_union_le (μ := P) E_good {ω | Y ω 0 = α}
    linarith
  have h0r : P.real {ω | Y ω 0 = α} = 0 := by rw [Measure.real_def, h0_null, ENNReal.toReal_zero]
  have h1r : P.real {ω | Y ω 1 = α} = 0 := by rw [Measure.real_def, h1_null, ENNReal.toReal_zero]
  linarith

end PartThree

section FrontierCorollaries

/-- Combined boundary criterion (`l:level1` (a) + `gauss-lemm` (i)–(ii)) for `z ∈ (0, 1)`. -/
theorem measure_frontier_levelSet_of_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' : Ω → C(unitInterval, ℝ)} (hY_meas : Measurable Y) (hY'_meas : Measurable Y')
    (hderiv : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hGP : IsGaussianProcess (fun t ω ↦ Y ω t) P)
    (hvar : ∀ t : unitInterval, 0 < covKernel Y P t t)
    (hcorr : ∀ l : ℕ, 2 ≤ l → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ t : Fin l → unitInterval, StrictMono t →
        c₁ * (minGap t) ^ c₂ ≤ (corrMatrix Y P t).det)
    {α z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1) :
    P {ω | Y ω ∈ frontier (levelSet α z)} = 0 :=
  measure_frontier_levelSet_eq_zero
    (measure_volume_eq_alpha_eq_zero hY_meas hGP hvar α)
    (measure_volume_gt_alpha_eq_z_eq_zero hY'_meas hderiv hGP hvar hcorr α z hz₀ hz₁)

/-- Combined boundary criterion (`l:level1` (b) + `gauss-lemm` (iii)) for `z = 0`. -/
theorem measure_frontier_levelSet_zero_of_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Y' Y'' : Ω → C(unitInterval, ℝ)} (hY''_meas : Measurable Y'')
    (hderiv1 : ∀ ω, HasPathDeriv (Y ω) (Y' ω))
    (hderiv2 : ∀ ω, HasPathDeriv (Y' ω) (Y'' ω))
    (hGP : IsGaussianProcess (jetProcess Y Y' Y'') P)
    (hnondeg : ∀ l : ℕ, 1 ≤ l → ∀ t : Fin l → unitInterval, StrictMono t →
      (jetCovMatrix Y Y' Y'' P t).PosDef)
    (α : ℝ) :
    P {ω | Y ω ∈ frontier (levelSet α 0)} = 0 :=
  measure_frontier_levelSet_zero_eq_zero
    (measure_supVal_eq_alpha_eq_zero hY''_meas hderiv1 hderiv2 hGP hnondeg α)

end FrontierCorollaries

end

end Papers.arxiv_2105_01412
