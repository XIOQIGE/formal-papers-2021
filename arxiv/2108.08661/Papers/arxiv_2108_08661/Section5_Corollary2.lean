module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section4_Theorem1ii
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Limit Theorems for the Sum and Maximum of the First Parking Places (Corollary 2)

This module formalizes Section 1 Corollary 2 (`` (i)–(ii)) and the first part
of Section 5 of Etienne Bellin, *Asymptotic behaviour of the first positions of uniform parking
functions* (`arXiv:2108.08661v1`, `main.tex`):

* `Papers.arxiv_2108_08661.standardizedPrefixSum`,
  `Papers.arxiv_2108_08661.tendstoInDistribution_standardizedPrefixSum`: Corollary 2(i)
  (`` (i)), establishing central limit convergence
  `√(12 / k_n) ((π_n(1) + ⋯ + π_n(k_n)) / n - k_n / 2) → 𝒩(0, 1)` when `k_n = o(√n)` and
  `k_n → ∞`.
* `Papers.arxiv_2108_08661.normalizedMaxTail`,
  `Papers.arxiv_2108_08661.tendstoInDistribution_normalizedMaxTail`: Corollary 2(ii)
  (`` (ii)), establishing exponential limit convergence
  `k_n (1 - max {π_n(1), …, π_n(k_n)} / n) → ℰ(1)` when `k_n = o(n)` and `k_n → ∞`.

## Main declarations

* `Papers.arxiv_2108_08661.standardizedPrefixSum`
* `Papers.arxiv_2108_08661.tendstoInDistribution_standardizedPrefixSum`
* `Papers.arxiv_2108_08661.normalizedMaxTail`
* `Papers.arxiv_2108_08661.tendstoInDistribution_normalizedMaxTail`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 1: Corollary `` (i)–(ii).
  * Section 5: Proof of Corollary `` (i)–(ii).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_08661

open MeasureTheory ProbabilityTheory Filter Asymptotics BoundedContinuousFunction
open scoped ENNReal NNReal Topology

/-! ### 1. Gaussian Limit for the Sum of the First `k_n` Parking Places -/

/-- Standardized sum `√(12 / k) (∑_{r < k} π_n(r) / n - k / 2)` (`1`-indexed coordinates
`(π r).1 + 1`) of the first `k` positions of `π : Fin n → Fin n`. -/
noncomputable def standardizedPrefixSum {k n : ℕ} (hk : k ≤ n) (π : Fin n → Fin n) : ℝ :=
  Real.sqrt (12 / (k : ℝ)) *
    ((∑ r : Fin k, (((π (r.castLE hk)).1 + 1 : ℕ) : ℝ)) / (n : ℝ) - (k : ℝ) / 2)

private noncomputable def standardizedUnifSum (k n : ℕ) (u : Fin k → Fin n) : ℝ :=
  Real.sqrt (12 / (k : ℝ)) *
    ((∑ r : Fin k, (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) - (k : ℝ) / 2)

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

private noncomputable def unitPiMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unitIntervalMeasure)

private instance instIsProbabilityMeasureUnitPi : IsProbabilityMeasure unitPiMeasure := by
  unfold unitPiMeasure
  infer_instance

private lemma measurePreserving_eval_unitPi (j : ℕ) :
    MeasurePreserving (Function.eval j) unitPiMeasure unitIntervalMeasure :=
  ⟨measurable_pi_apply j, Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitIntervalMeasure) j⟩

private lemma integral_unitInterval_id : ∫ x : ℝ, x ∂unitIntervalMeasure = 1 / 2 := by
  rw [unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma integral_unitInterval_sub_half_sq :
    ∫ x : ℝ, (x - 1 / 2) ^ 2 ∂unitIntervalMeasure = 1 / 12 := by
  have hrew : (fun x : ℝ ↦ (x - 1 / 2) ^ 2) = fun x : ℝ ↦ x ^ 2 - x + 1 / 4 := by
    ext x; ring
  rw [hrew, unitIntervalMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
        (Continuous.intervalIntegrable (by fun_prop) _ _))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

private lemma integrable_unitInterval_sub_half_cube :
    Integrable (fun x : ℝ ↦ |x - 1 / 2| ^ (2 + (1 : ℝ))) unitIntervalMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  dsimp only [unitIntervalMeasure]
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  have habs : |x - 1 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one (abs_nonneg _) habs (by norm_num)

private lemma integral_unitInterval_sub_half_cube_le :
    ∫ x : ℝ, |x - 1 / 2| ^ (2 + (1 : ℝ)) ∂unitIntervalMeasure ≤ 1 := by
  calc ∫ x : ℝ, |x - 1 / 2| ^ (2 + (1 : ℝ)) ∂unitIntervalMeasure
      ≤ ∫ _x : ℝ, (1 : ℝ) ∂unitIntervalMeasure := by
          refine integral_mono_ae integrable_unitInterval_sub_half_cube (integrable_const _) ?_
          dsimp only [Filter.EventuallyLE, unitIntervalMeasure]
          rw [ae_restrict_iff' measurableSet_Icc]
          refine Filter.Eventually.of_forall fun x hx ↦ ?_
          have habs : |x - 1 / 2| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          exact Real.rpow_le_one (abs_nonneg _) habs (by norm_num)
    _ = 1 := by simp

private noncomputable def discFin {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : Fin n :=
  ⟨min (Nat.floor ((n : ℝ) * x)) (n - 1), by omega⟩

private lemma measurable_discFin {n : ℕ} (hn : 1 ≤ n) : Measurable (discFin hn) :=
  (Measurable.of_discrete (f := fun k : ℕ ↦ (⟨min k (n - 1), by omega⟩ : Fin n))).comp
    ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
      (continuous_const.mul continuous_id).measurable)

private lemma unitIntervalMeasure_map_discFin {n : ℕ} (hn : 1 ≤ n) :
    unitIntervalMeasure.map (discFin hn) = uniformOn (Set.univ : Set (Fin n)) := by
  refine Measure.ext_of_measureReal_singleton fun m ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpre : (discFin hn) ⁻¹' ({m} : Set (Fin n)) ∩ Set.Icc (0 : ℝ) 1 =
      if m.1 + 1 < n then
        Set.Ico ((m.1 : ℝ) / (n : ℝ)) (((m.1 + 1 : ℕ) : ℝ) / (n : ℝ))
      else
        Set.Icc ((m.1 : ℝ) / (n : ℝ)) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, discFin,
      Set.mem_Icc]
    split_ifs with hlt
    · simp only [Set.mem_Ico]
      constructor
      · rintro ⟨hmin, hx0, hx1⟩
        have hfl : Nat.floor ((n : ℝ) * x) = m.1 := by omega
        have h1 : (m.1 : ℝ) ≤ (n : ℝ) * x := hfl ▸ Nat.floor_le (mul_nonneg hn_pos.le hx0)
        have h2 : (n : ℝ) * x < ((m.1 + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((n : ℝ) * x)
          rw [hfl] at this; exact_mod_cast this
        exact ⟨(div_le_iff₀ hn_pos).mpr (by linarith),
          (lt_div_iff₀ hn_pos).mpr (by push_cast at h2 ⊢; linarith)⟩
      · rintro ⟨hlo, hhi⟩
        have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hlo
        have hx1 : x ≤ 1 := hhi.le.trans
          ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : m.1 + 1 ≤ n)))
        have hfl_ge : m.1 ≤ Nat.floor ((n : ℝ) * x) :=
          Nat.le_floor (by rw [div_le_iff₀ hn_pos] at hlo; linarith)
        have hfl_lt : Nat.floor ((n : ℝ) * x) < m.1 + 1 :=
          (Nat.floor_lt (mul_nonneg hn_pos.le hx0)).mpr
            (by rw [lt_div_iff₀ hn_pos] at hhi; push_cast at hhi ⊢; linarith)
        exact ⟨by omega, hx0, hx1⟩
    · have hm_eq : m.1 = n - 1 := by omega
      refine ⟨fun ⟨hmin, hx0, hx1⟩ ↦ ?_, fun ⟨hlo, hx1⟩ ↦ ?_⟩
      · have hfl_ge : n - 1 ≤ Nat.floor ((n : ℝ) * x) := by omega
        have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * x :=
          (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le (mul_nonneg hn_pos.le hx0))
        refine ⟨?_, hx1⟩
        rw [hm_eq, div_le_iff₀ hn_pos]; linarith
      · rw [hm_eq, div_le_iff₀ hn_pos] at hlo
        have hx0 : 0 ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) (n - 1)]
        have hfl_ge : n - 1 ≤ Nat.floor ((n : ℝ) * x) := Nat.le_floor (by linarith)
        exact ⟨by omega, hx0, hx1⟩
  rw [measureReal_def, Measure.map_apply (measurable_discFin hn) (measurableSet_singleton m),
    unitIntervalMeasure,
    Measure.restrict_apply ((measurableSet_singleton m).preimage (measurable_discFin hn)),
    hpre, ← Finset.coe_singleton, Finset.uniformOn_univ_real_finset]
  simp only [Finset.card_singleton, Nat.cast_one, Fintype.card_fin, one_div]
  split_ifs with hlt
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (by
      have : (m.1 : ℝ) / (n : ℝ) ≤ ((m.1 + 1 : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m.1) hn_pos.le
      linarith)]
    push_cast; field_simp [hn_pos.ne']; ring
  · have hm_eq : m.1 = n - 1 := by omega
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by
      rw [hm_eq, sub_nonneg, div_le_one hn_pos]; exact_mod_cast Nat.sub_le n 1)]
    have hcast : (m.1 : ℝ) = (n : ℝ) - 1 := by rw [hm_eq, Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]; field_simp [hn_pos.ne']; ring

private lemma unitPiMeasure_map_projDisc {k n : ℕ} (hn : 1 ≤ n) :
    unitPiMeasure.map (fun ω : ℕ → ℝ ↦ fun r : Fin k ↦ discFin hn (ω r.1)) =
      uniformOn (Set.univ : Set (Fin k → Fin n)) := by
  refine Measure.ext_of_measureReal_singleton fun u ↦ ?_
  have hmeas_proj : Measurable (fun ω : ℕ → ℝ ↦ fun r : Fin k ↦ discFin hn (ω r.1)) :=
    Measurable.of_eval fun r : Fin k ↦
      (Measurable.comp (measurable_discFin hn) (measurable_pi_apply r.1) :
        Measurable fun ω : ℕ → ℝ ↦ discFin hn (ω r.1))
  have hpre : (fun ω : ℕ → ℝ ↦ fun r : Fin k ↦ discFin hn (ω r.1)) ⁻¹' ({u} : Set (Fin k → Fin n)) =
      ⋂ j ∈ Finset.range k,
        (fun ω : ℕ → ℝ ↦ ω j) ⁻¹'
          (if hj : j < k then (discFin hn) ⁻¹' {u ⟨j, hj⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_iInter,
      Finset.mem_range]
    exact ⟨fun h j hj ↦ by simp [hj, h ⟨j, hj⟩], fun h r ↦ by simpa [r.2] using h r.1 r.2⟩
  have hindep : iIndepFun (fun j : ℕ ↦ fun ω : ℕ → ℝ ↦ ω j) unitPiMeasure :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) fun _ ↦ measurable_id
  have hmeas_s : ∀ j ∈ Finset.range k,
      MeasurableSet (if hj : j < k then (discFin hn) ⁻¹' {u ⟨j, hj⟩} else Set.univ) := by
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    simp only [hj', ↓reduceDIte]
    exact (measurableSet_singleton _).preimage (measurable_discFin hn)
  rw [measureReal_def, Measure.map_apply hmeas_proj (measurableSet_singleton u), hpre,
    hindep.measure_inter_preimage_eq_mul (Finset.range k) hmeas_s, ENNReal.toReal_prod]
  have hterm : ∀ j ∈ Finset.range k,
      (unitPiMeasure ((fun ω : ℕ → ℝ ↦ ω j) ⁻¹'
        (if hj : j < k then (discFin hn) ⁻¹' {u ⟨j, hj⟩} else Set.univ))).toReal =
      (n : ℝ)⁻¹ := by
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    simp only [hj', ↓reduceDIte]
    rw [← Measure.map_apply (measurable_pi_apply j)
        ((measurableSet_singleton _).preimage (measurable_discFin hn)),
      (measurePreserving_eval_unitPi j).map_eq,
      ← Measure.map_apply (measurable_discFin hn) (measurableSet_singleton _),
      unitIntervalMeasure_map_discFin hn, ← measureReal_def, ← Finset.coe_singleton,
      Finset.uniformOn_univ_real_finset]
    simp [Fintype.card_fin, one_div]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, inv_pow,
    ← Finset.coe_singleton, Finset.uniformOn_univ_real_finset]
  simp [Fintype.card_fin, one_div]

/-- **Central limit theorem for standardized parking prefix sums**: if `k_n ≤ n` for all `n`,
`k_n = o(√n)`, and `k_n → ∞`, then `√(12 / k_n) ((π_n(1) + ⋯ + π_n(k_n)) / n - k_n / 2)` converges
in distribution to `gaussianReal 0 1` (`𝒩(0, 1)`). -/
theorem tendstoInDistribution_standardizedPrefixSum {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ Real.sqrt (n : ℝ)))
    (hk_top : Tendsto k atTop atTop) :
    TendstoInDistribution (fun n (π : Fin n → Fin n) ↦ standardizedPrefixSum (hk n) π)
      atTop id (fun n ↦ parkingLaw n) (gaussianReal 0 1) := by
  let k' : ℕ → ℕ := fun n ↦ max 1 (k n)
  have hk'_ge1 : ∀ n, 1 ≤ k' n := fun n ↦ le_max_left 1 (k n)
  have hk'_top : Tendsto k' atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right 1 (k n)) hk_top
  let Y : (n : ℕ) → ℕ → (ℕ → ℝ) → ℝ := fun _ j ω ↦ ω j
  have hindep_Y : ∀ n, iIndepFun ((Finset.range (k' n)).restrict (Y n)) unitPiMeasure := fun n ↦
    iIndepFun.precomp (g := Subtype.val) Subtype.val_injective
      (iIndepFun_infinitePi (X := fun _ : ℕ ↦ id) fun _ ↦ measurable_id)
  have hident_Y : ∀ n, ∀ j < k' n, IdentDistrib (Y n j) (Y n 0) unitPiMeasure unitPiMeasure :=
    fun _ j _ ↦
      ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
        (measurePreserving_eval_unitPi j).map_eq.trans
          (measurePreserving_eval_unitPi 0).map_eq.symm⟩
  have hmp0 := measurePreserving_eval_unitPi 0
  have hμ_Y : ∀ n, ∫ ω, Y n 0 ω ∂unitPiMeasure = 1 / 2 := fun _ ↦ by
    change ∫ ω, id (Function.eval 0 ω) ∂unitPiMeasure = 1 / 2
    rw [← integral_map hmp0.measurable.aemeasurable aemeasurable_id.aestronglyMeasurable,
      hmp0.map_eq]
    exact integral_unitInterval_id
  have hv_Y : ∀ n, ∫ ω, (Y n 0 ω - 1 / 2) ^ 2 ∂unitPiMeasure = 1 / 12 := fun _ ↦ by
    change ∫ ω, (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (Function.eval 0 ω) ∂unitPiMeasure = 1 / 12
    rw [← integral_map hmp0.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ (x - 1 / 2) ^ 2).aestronglyMeasurable, hmp0.map_eq]
    exact integral_unitInterval_sub_half_sq
  have hint_Y : ∀ n, Integrable (fun ω ↦ |Y n 0 ω - 1 / 2| ^ (2 + (1 : ℝ))) unitPiMeasure := by
    intro _
    have hcont : Continuous (fun ω : ℕ → ℝ ↦ |ω 0 - 1 / 2| ^ (2 + (1 : ℝ))) :=
      (continuous_abs.comp ((continuous_apply 0).sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by norm_num)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    have hnull : unitPiMeasure ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc.compl,
        hmp0.map_eq, unitIntervalMeasure,
        Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    have hmem : ω 0 ∈ Set.Icc (0 : ℝ) 1 := not_not.mp hω
    have habs : |Y 0 0 ω - 1 / 2| ≤ 1 := by
      dsimp [Y]; rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one (abs_nonneg _) habs (by norm_num)
  have hint_Y_le : ∀ n, ∫ ω, |Y n 0 ω - 1 / 2| ^ (2 + (1 : ℝ)) ∂unitPiMeasure ≤ 1 := fun _ ↦ by
    change ∫ ω, (fun x : ℝ ↦ |x - 1 / 2| ^ (2 + (1 : ℝ))) (Function.eval 0 ω) ∂unitPiMeasure ≤ 1
    rw [← integral_map hmp0.measurable.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ |x - 1 / 2| ^ (2 + (1 : ℝ))).aestronglyMeasurable,
      hmp0.map_eq]
    exact integral_unitInterval_sub_half_cube_le
  have hlyap : Tendsto (fun n ↦ (k' n : ℝ) ^ (-(1 : ℝ) / 2) *
      (1 / 12 : ℝ) ^ (-(2 + (1 : ℝ)) / 2) *
      ∫ ω, |Y n 0 ω - 1 / 2| ^ (2 + (1 : ℝ)) ∂unitPiMeasure) atTop (nhds 0) := by
    have hk'_R : Tendsto (fun n ↦ (k' n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk'_top
    have hrpow0 : Tendsto (fun n ↦ (k' n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ (k' n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk'_R
      simpa only [neg_div] using h1
    have hconst0 : Tendsto (fun n ↦ ((k' n : ℝ) ^ (-(1 : ℝ) / 2) *
        (1 / 12 : ℝ) ^ (-(2 + (1 : ℝ)) / 2)) * 1) atTop (nhds 0) := by
      simpa using (hrpow0.mul_const ((1 / 12 : ℝ) ^ (-(2 + (1 : ℝ)) / 2))).mul_const (1 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst0
      (Eventually.of_forall fun n ↦ by
        have h1 : 0 ≤ (k' n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h2 : 0 ≤ (1 / 12 : ℝ) ^ (-(2 + (1 : ℝ)) / 2) := Real.rpow_nonneg (by norm_num) _
        have h3 : 0 ≤ ∫ ω, |Y n 0 ω - 1 / 2| ^ (2 + (1 : ℝ)) ∂unitPiMeasure :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        exact mul_nonneg (mul_nonneg h1 h2) h3)
      (Eventually.of_forall fun n ↦ by
        have h1 : 0 ≤ (k' n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h2 : 0 ≤ (1 / 12 : ℝ) ^ (-(2 + (1 : ℝ)) / 2) := Real.rpow_nonneg (by norm_num) _
        exact mul_le_mul_of_nonneg_left (hint_Y_le n) (mul_nonneg h1 h2))
  have hclt_k' := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    hk'_ge1 zero_lt_one hindep_Y hident_Y hμ_Y hv_Y (by norm_num) hint_Y hlyap
    ⟨aemeasurable_id, Measure.map_id⟩
  let contSum : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    Real.sqrt (12 / (k n : ℝ)) *
      (∑ j ∈ Finset.range (k n), (ω j - 1 / 2))
  have hclt_cont : TendstoInDistribution contSum atTop id
      (fun _ ↦ unitPiMeasure) (gaussianReal 0 1) := by
    refine
      { forall_aemeasurable := fun n ↦
          (by dsimp [contSum]; fun_prop : Measurable (contSum n)).aemeasurable
        aemeasurable_limit := aemeasurable_id
        tendsto := ?_ }
    refine hclt_k'.tendsto.congr' ?_
    filter_upwards [hk_top.eventually_ge_atTop 1] with n hk1
    have hk'_eq : k' n = k n := Nat.max_eq_right hk1
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
    have hcoeff : (Real.sqrt ((k' n : ℝ) * (1 / 12)))⁻¹ = Real.sqrt (12 / (k n : ℝ)) := by
      rw [hk'_eq]
      symm
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Real.sqrt_mul (by positivity),
        show (12 / (k n : ℝ)) * ((k n : ℝ) * (1 / 12)) = 1 by field_simp [hk_pos.ne'],
        Real.sqrt_one]
    congr 2; ext ω; dsimp [contSum, Y]; rw [← hk'_eq, hcoeff, hk'_eq]
  let discSum : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    if hn1 : 1 ≤ n then
      standardizedUnifSum (k n) n (fun r : Fin (k n) ↦ discFin hn1 (ω r.1))
    else 0
  have hclt_disc_pi : TendstoInDistribution discSum atTop id
      (fun _ ↦ unitPiMeasure) (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_cont
      (fun n ↦ by
        dsimp [discSum]
        split_ifs with hn1
        · have hmeas_pi : Measurable (fun ω : ℕ → ℝ ↦ fun r : Fin (k n) ↦ discFin hn1 (ω r.1)) :=
            Measurable.of_eval fun r : Fin (k n) ↦
              (Measurable.comp (measurable_discFin hn1) (measurable_pi_apply r.1) :
                Measurable fun ω : ℕ → ℝ ↦ discFin hn1 (ω r.1))
          exact (Measurable.comp (Measurable.of_discrete (f := standardizedUnifSum (k n) n))
            hmeas_pi).aemeasurable
        · exact aemeasurable_const)
      (fun ε hε ↦ ?_)
    have hprob0 : ∀ᶠ n in atTop,
        unitPiMeasure.real {ω | ε ≤ dist (discSum n ω) (contSum n ω)} = 0 := by
      filter_upwards [eventually_gt_atTop (Nat.ceil ((4 / ε) ^ 2)),
        hk_top.eventually_ge_atTop 1] with n hn_gt hk1
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
      have hsub_null : unitPiMeasure {ω | ε ≤ dist (discSum n ω) (contSum n ω)} = 0 := by
        refine measure_mono_null (t := ⋃ j ∈ Finset.range (k n),
          (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' (Set.Ico (0 : ℝ) 1)ᶜ) ?_ ?_
        · intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
            Set.mem_compl_iff] at hω ⊢
          by_contra hall
          push Not at hall
          have hsum_eq : ∑ j ∈ Finset.range (k n), (ω j - 1 / 2) =
              (∑ r : Fin (k n), ω r.1) - (k n : ℝ) / 2 := by
            rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ω j - 1 / 2), Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          have hdiff_bound :
              dist (discSum n ω) (contSum n ω) ≤
                Real.sqrt (12 / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) := by
            dsimp [discSum, contSum, standardizedUnifSum]
            simp only [hn1, ↓reduceDIte]
            rw [hsum_eq, Real.dist_eq, ← mul_sub, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            have hsub_sums :
                ((∑ r : Fin (k n), (((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ)) / (n : ℝ) -
                  (k n : ℝ) / 2) - ((∑ r : Fin (k n), ω r.1) - (k n : ℝ) / 2) =
                ∑ r : Fin (k n), ((((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ) / (n : ℝ) - ω r.1) := by
              rw [Finset.sum_sub_distrib, Finset.sum_div]; ring
            rw [hsub_sums]
            calc |∑ r : Fin (k n),
                    ((((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ) / (n : ℝ) - ω r.1)|
                ≤ ∑ r : Fin (k n),
                    |(((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ) / (n : ℝ) - ω r.1| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin (k n), (n : ℝ)⁻¹ := by
                  refine Finset.sum_le_sum fun r _ ↦ ?_
                  have hmem := hall r.1 r.2
                  have hfl_lt : Nat.floor ((n : ℝ) * ω r.1) < n :=
                    (Nat.floor_lt (mul_nonneg hn_pos.le hmem.1)).mpr
                      (by nlinarith [hmem.2])
                  have hdisc_val : (discFin hn1 (ω r.1)).1 = Nat.floor ((n : ℝ) * ω r.1) := by
                    dsimp [discFin]; omega
                  have hlo : ω r.1 ≤ (((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
                    rw [le_div_iff₀ hn_pos, hdisc_val, mul_comm, Nat.cast_add, Nat.cast_one]
                    exact (Nat.lt_floor_add_one ((n : ℝ) * ω r.1)).le
                  have hhi : (((discFin hn1 (ω r.1)).1 + 1 : ℕ) : ℝ) / (n : ℝ) - ω r.1 ≤
                      (n : ℝ)⁻¹ := by
                    rw [sub_le_iff_le_add, div_le_iff₀ hn_pos, hdisc_val, add_mul,
                      inv_mul_cancel₀ hn_pos.ne', Nat.cast_add, Nat.cast_one]
                    have hfl := Nat.floor_le (mul_nonneg hn_pos.le hmem.1)
                    linarith
                  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
                  exact hhi
              _ = (k n : ℝ) / (n : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    div_eq_mul_inv]
          have hrate_lt : Real.sqrt (12 / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ)) < ε := by
            have hsr_k : Real.sqrt (12 / (k n : ℝ)) * (k n : ℝ) =
                Real.sqrt 12 * Real.sqrt (k n : ℝ) := by
              rw [Real.sqrt_div (by norm_num), div_mul_eq_mul_div,
                div_eq_iff (Real.sqrt_pos.mpr hk_pos).ne', mul_assoc,
                Real.mul_self_sqrt hk_pos.le]
            have hsr_le : Real.sqrt (k n : ℝ) ≤ Real.sqrt (n : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hk n)
            have h12 : Real.sqrt 12 ≤ 4 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
              exact Real.sqrt_le_sqrt (by norm_num)
            have h4_lt : 4 < ε * Real.sqrt (n : ℝ) := by
              have hceil_lt : ((4 / ε) ^ 2 : ℝ) < (n : ℝ) :=
                (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_gt)
              have hsq_lt : (4 / ε) ^ 2 < Real.sqrt (n : ℝ) ^ 2 := by
                rwa [Real.sq_sqrt hn_pos.le]
              have hdiv_lt : 4 / ε < Real.sqrt (n : ℝ) := by
                nlinarith [show 0 < 4 / ε by positivity]
              rwa [div_lt_iff₀ hε, mul_comm] at hdiv_lt
            calc Real.sqrt (12 / (k n : ℝ)) * ((k n : ℝ) / (n : ℝ))
                = (Real.sqrt (12 / (k n : ℝ)) * (k n : ℝ)) / (n : ℝ) := by ring
              _ = (Real.sqrt 12 * Real.sqrt (k n : ℝ)) / (n : ℝ) := by rw [hsr_k]
              _ ≤ (4 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul h12 hsr_le (Real.sqrt_nonneg _) (by norm_num)) hn_pos.le
              _ < (ε * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (n : ℝ) := by
                  refine div_lt_div_of_pos_right ?_ hn_pos
                  exact mul_lt_mul_of_pos_right h4_lt hsqrt_pos
              _ = ε := by
                  rw [mul_assoc, Real.mul_self_sqrt hn_pos.le, mul_div_cancel_right₀ _ hn_pos.ne']
          linarith
        · refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦ ?_
          rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Ico.compl,
            (measurePreserving_eval_unitPi j).map_eq]
          have hcompl : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {1} := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ico, Set.mem_Icc,
              Set.mem_singleton_iff]
            constructor
            · rintro ⟨hnot, hx0, hx1⟩
              by_cases hxlt : x < 1
              · exact absurd ⟨hx0, hxlt⟩ hnot
              · linarith
            · rintro rfl; norm_num
          rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Ico.compl, hcompl,
            Real.volume_singleton]
      rw [measureReal_def, hsub_null, ENNReal.toReal_zero]
    exact tendsto_const_nhds.congr' (hprob0.mono fun _ h ↦ h.symm)
  have hprob_unif : ∀ n, IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (k n) → Fin n))) := by
    intro n
    have : Nonempty (Fin (k n) → Fin n) := nonempty_fin_fun (hk n)
    exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hclt_unif : TendstoInDistribution
      (fun n (u : Fin (k n) → Fin n) ↦ standardizedUnifSum (k n) n u)
      atTop id (fun n ↦ uniformOn (Set.univ : Set (Fin (k n) → Fin n))) (gaussianReal 0 1) := by
    refine
      { forall_aemeasurable := fun _ ↦ Measurable.of_discrete.aemeasurable
        aemeasurable_limit := aemeasurable_id
        tendsto := ?_ }
    refine hclt_disc_pi.tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hmap_eq : unitPiMeasure.map (discSum n) =
        (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).map (standardizedUnifSum (k n) n) := by
      have hcomp : discSum n = (standardizedUnifSum (k n) n) ∘
          (fun ω : ℕ → ℝ ↦ fun r : Fin (k n) ↦ discFin hn1 (ω r.1)) := by
        ext ω; simp [discSum, hn1]
      have hmeas_pi : Measurable (fun ω : ℕ → ℝ ↦ fun r : Fin (k n) ↦ discFin hn1 (ω r.1)) :=
        Measurable.of_eval fun r : Fin (k n) ↦
          (Measurable.comp (measurable_discFin hn1) (measurable_pi_apply r.1) :
            Measurable fun ω : ℕ → ℝ ↦ discFin hn1 (ω r.1))
      rw [hcomp, ← Measure.map_map Measurable.of_discrete hmeas_pi,
        unitPiMeasure_map_projDisc hn1]
    congr 1
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id]
  have hunif_int := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id).mp hclt_unif
  intro f
  have hdtv_tendsto : Tendsto (fun n ↦ dTV (hk n)) atTop (nhds 0) := by
    have hbigO := isBigO_dTV_of_isLittleO_sqrt hk hk_o
    have hrhs0 : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_o.bound (half_pos hε))
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      have hb := hN n (le_of_max_le_left hn)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqrt_pos.le] at hb
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hsqrt_pos]
      have hprod_pos : 0 < ε * Real.sqrt (n : ℝ) := mul_pos hε hsqrt_pos
      linarith
    exact hbigO.trans_tendsto hrhs0
  have hdiff_tendsto :
      Tendsto (fun n ↦ ∫ π, f (standardizedPrefixSum (hk n) π) ∂(parkingLaw n) -
        ∫ u, f (standardizedUnifSum (k n) n u)
          ∂(uniformOn (Set.univ : Set (Fin (k n) → Fin n)))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hf0 : ‖f‖ = 0
    · refine ⟨1, fun n _ ↦ ?_⟩
      have hf_eq : f = 0 := norm_eq_zero.mp hf0
      simp [hf_eq, hε]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hdtv_tendsto.eventually (gt_mem_nhds (div_pos hε hf_pos)))
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hbound_n : ‖f‖ * dTV (hk n) < ε := by
        rw [mul_comm, ← lt_div_iff₀ hf_pos]
        exact hN n (le_of_max_le_left hn)
      rw [Real.dist_eq, sub_zero]
      let proj : (Fin n → Fin n) → Fin (k n) → Fin n := fun π r ↦ π (r.castLE (hk n))
      have hcomp_park : ∀ π : Fin n → Fin n,
          f (standardizedPrefixSum (hk n) π) =
            (fun u : Fin (k n) → Fin n ↦ f (standardizedUnifSum (k n) n u)) (proj π) := by
        intro π; simp [standardizedPrefixSum, standardizedUnifSum, proj]
      have hmap_park :
          ∫ π, f (standardizedPrefixSum (hk n) π) ∂(parkingLaw n) =
          ∑ u : Fin (k n) → Fin n,
            (parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} *
              f (standardizedUnifSum (k n) n u) := by
        simp_rw [hcomp_park]
        rw [← integral_map
            (f := fun u : Fin (k n) → Fin n ↦ f (standardizedUnifSum (k n) n u)) (φ := proj)
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
          integral_fintype (μ := (parkingLaw n).map proj) Integrable.of_finite]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [smul_eq_mul, measureReal_def,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton u)]
        refine congrArg
          (fun s : Set (Fin n → Fin n) ↦
            ((parkingLaw n) s).toReal * f (standardizedUnifSum (k n) n u)) ?_
        ext π; simp [proj, funext_iff]
      have hmap_unif :
          ∫ u, f (standardizedUnifSum (k n) n u)
            ∂(uniformOn (Set.univ : Set (Fin (k n) → Fin n))) =
          ∑ u : Fin (k n) → Fin n, ((n : ℝ) ^ (k n))⁻¹ * f (standardizedUnifSum (k n) n u) := by
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [smul_eq_mul, ← Finset.coe_singleton, Finset.uniformOn_univ_real_finset]
        simp [Fintype.card_fin, one_div]
      rw [hmap_park, hmap_unif, ← Finset.sum_sub_distrib]
      rw [dTV_def (hk n)] at hbound_n
      have habs_le :
          |∑ u : Fin (k n) → Fin n,
              ((parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} *
                f (standardizedUnifSum (k n) n u) -
               ((n : ℝ) ^ (k n))⁻¹ * f (standardizedUnifSum (k n) n u))| ≤
            ‖f‖ * ∑ u : Fin (k n) → Fin n,
              |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} -
                ((n : ℝ) ^ (k n))⁻¹| := by
        calc |∑ u : Fin (k n) → Fin n,
                ((parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} *
                  f (standardizedUnifSum (k n) n u) -
                 ((n : ℝ) ^ (k n))⁻¹ * f (standardizedUnifSum (k n) n u))|
            ≤ ∑ u : Fin (k n) → Fin n,
                |((parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} -
                  ((n : ℝ) ^ (k n))⁻¹) * f (standardizedUnifSum (k n) n u)| := by
                simp_rw [← sub_mul]
                exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u : Fin (k n) → Fin n,
                |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} -
                  ((n : ℝ) ^ (k n))⁻¹| * ‖f‖ := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (norm_coe_le_norm f _) (abs_nonneg _)
          _ = ‖f‖ * ∑ u : Fin (k n) → Fin n,
                |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) = u r} -
                  ((n : ℝ) ^ (k n))⁻¹| := by
                rw [← Finset.sum_mul, mul_comm]
      exact habs_le.trans_lt hbound_n
  simpa using hdiff_tendsto.add (hunif_int f)

/-! ### 2. Exponential Limit for the Maximum of the First `k_n` Parking Places -/

/-- Normalized maximum statistic `k * (1 - max_{r < k} π_n(r) / n)` (`1`-indexed coordinates
`(π r).1 + 1`) on `Fin n → Fin n` (taking value `0` when `k = 0`). -/
noncomputable def normalizedMaxTail {k n : ℕ} (hk : k ≤ n) (π : Fin n → Fin n) : ℝ :=
  if h0 : k = 0 then 0
  else (k : ℝ) * (1 - ((Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩)
    fun r : Fin k ↦ (π (r.castLE hk)).1 + 1 : ℕ) : ℝ) / (n : ℝ))

private instance instIsProbabilityMeasureExpMeasureOne :
    IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private instance instNullSingletonClassExpMeasureOne :
    NullSingletonClass ((expMeasure 1).map id) where
  measure_singleton x := by
    rw [Measure.map_id, expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- **Exponential limit theorem for the normalized prefix maximum**: if `k_n ≤ n` for all `n`,
`k_n = o(n)`, and `k_n → ∞`, then `k_n (1 - max {π_n(1), …, π_n(k_n)} / n)` converges in
distribution to `expMeasure 1` (`ℰ(1)`). -/
theorem tendstoInDistribution_normalizedMaxTail {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (hk_o : IsLittleO atTop (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ)))
    (hk_top : Tendsto k atTop atTop) :
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution (fun n (π : Fin n → Fin n) ↦ normalizedMaxTail (hk n) π)
      atTop id (fun n ↦ parkingLaw n) (expMeasure 1) := by
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id]
  have hdK0 : Tendsto (fun n ↦ dK (hk n)) atTop (nhds 0) := tendsto_dK_of_isLittleO hk hk_o
  have hkn0 : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_o.bound (half_pos hε))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hb := hN n (le_of_max_le_left hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hn_pos.le] at hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn_pos]
    have hprod_pos : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
    linarith
  have hk_inv0 : Tendsto (fun n ↦ 16 / (k n : ℝ)) atTop (nhds 0) := by
    have hk_R : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    simpa using tendsto_const_nhds.div_atTop hk_R
  have hkn2_0 : Tendsto (fun n ↦ 2 * ((k n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
    simpa using hkn0.const_mul 2
  have hexp_sqrt0 : Tendsto (fun n ↦ 2 * Real.exp (-Real.sqrt (k n : ℝ))) atTop (nhds 0) := by
    have hk_R : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    have hsr : Tendsto (fun n ↦ Real.sqrt (k n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hk_R
    have hexp : Tendsto (fun n ↦ Real.exp (-Real.sqrt (k n : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsr)
    simpa using hexp.const_mul 2
  let err : ℕ → ℝ := fun n ↦
    dK (hk n) + (16 / (k n : ℝ) + 2 * ((k n : ℝ) / (n : ℝ)) + 2 * Real.exp (-Real.sqrt (k n : ℝ)))
  have herr0 : Tendsto err atTop (nhds 0) := by
    simpa [err] using hdK0.add ((hk_inv0.add hkn2_0).add hexp_sqrt0)
  have hk_ev_2 : ∀ᶠ n in atTop, 2 * k n ≤ n := by
    have hb := hk_o.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hb] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
    exact_mod_cast (by linarith : 2 * (k n : ℝ) ≤ (n : ℝ))
  have hbernoulli : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
    intro u hu0 hu1 m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1u : 0 ≤ 1 - u := by linarith
      have hsq : 0 ≤ (m : ℝ) * u ^ 2 := by positivity
      calc 1 - (m + 1) * u
          ≤ (1 - (m : ℝ) * u) * (1 - u) := by nlinarith
        _ ≤ (1 - u) ^ m * (1 - u) := mul_le_mul_of_nonneg_right ih h1u
  have hexp_quad : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
    intro u hu0 hu1
    have h1 : (u + 2 * u ^ 2) + 1 ≤ Real.exp (u + 2 * u ^ 2) :=
      Real.add_one_le_exp (u + 2 * u ^ 2)
    have hprod : 1 ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) := by
      have hpoly : 1 ≤ (1 - u) * ((u + 2 * u ^ 2) + 1) := by
        have : 0 ≤ u ^ 2 * (1 - 2 * u) := by nlinarith
        linarith [show (1 - u) * ((u + 2 * u ^ 2) + 1) = 1 + u ^ 2 * (1 - 2 * u) by ring]
      exact hpoly.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    have hneg : -u - 2 * u ^ 2 = -(u + 2 * u ^ 2) := by ring
    rw [hneg, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr0
    (Eventually.of_forall fun n ↦ Real.sSup_nonneg fun y hy ↦ by
      rcases hy with ⟨x, rfl⟩; exact abs_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop 16, hk_top.eventually_ge_atTop 16,
    hk_ev_2] with n hn16 hk16 hk2n
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk1
  have hk0 : k n ≠ 0 := by omega
  have hprob_park : IsProbabilityMeasure (parkingLaw n) :=
    isProbabilityMeasure_parkingLaw n
  have hcompl_real : ∀ s : Set (Fin n → Fin n),
      (parkingLaw n).real sᶜ = 1 - (parkingLaw n).real s := by
    intro s
    have h1 := measure_add_measure_compl (μ := parkingLaw n) (MeasurableSet.of_discrete (s := s))
    rw [measure_univ] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    simp only [measureReal_def]; linarith
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hcdf_exp : (expMeasure 1).real (Set.Iic x) =
      if 0 ≤ x then 1 - Real.exp (-x) else 0 := by
    have hc := cdf_expMeasure_eq zero_lt_one x
    rw [cdf_eq_real] at hc
    simpa [one_mul] using hc
  dsimp only
  change |(parkingLaw n).real {ω | normalizedMaxTail (hk n) ω ≤ x} -
    (expMeasure 1).real (Set.Iic x)| ≤ err n
  rw [hcdf_exp]
  have hsqrt_le_k : Real.sqrt (k n : ℝ) ≤ (k n : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
    calc Real.sqrt (k n : ℝ) ≤ Real.sqrt ((k n : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (k n : ℝ) := Real.sqrt_sq hk_pos.le
  rcases le_or_gt x 0 with hx_le0 | hx_pos
  · rcases lt_or_eq_of_le hx_le0 with hx_lt0 | rfl
    · simp only [show ¬(0 ≤ x) by linarith, ↓reduceIte]
      have hemp_ev : {π : Fin n → Fin n | normalizedMaxTail (hk n) π ≤ x} = ∅ := by
        ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          normalizedMaxTail, hk0, ↓reduceDIte]
        refine hx_lt0.trans_le (mul_nonneg hk_pos.le ?_)
        rw [sub_nonneg, div_le_one hn_pos]
        have hsup_le : (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
            fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1) ≤ n :=
          Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩) _ fun r _ ↦
            (π (r.castLE (hk n))).2
        exact_mod_cast hsup_le
      rw [hemp_ev, measureReal_empty, sub_zero, abs_zero]
      dsimp [err]; have := dK_nonneg (hk n); positivity
    · simp only [le_rfl, ↓reduceIte]
      let u₀ : Fin (k n) → Fin n := fun _ ↦ ⟨n - 2, by omega⟩
      have hev_compl : {π : Fin n → Fin n | normalizedMaxTail (hk n) π ≤ 0} =
          {π : Fin n → Fin n | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u₀ r}ᶜ := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, normalizedMaxTail,
          hk0, ↓reduceDIte, u₀, Fin.le_iff_val_le_val]
        constructor
        · intro hle
          have h1 : 1 ≤ ((Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
            nlinarith
          rw [le_div_iff₀ hn_pos, one_mul] at h1
          have hsup_ge : n ≤ Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 := by exact_mod_cast h1
          by_contra hall
          push Not at hall
          have hsup_lt : (Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1) ≤ n - 1 :=
            Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩) _ fun r _ ↦ by
              have := hall r; omega
          omega
        · rintro ⟨r, hr⟩
          have hr_eq : (π (r.castLE (hk n))).1 + 1 = n := by
            have := (π (r.castLE (hk n))).2; omega
          have hle_sup : n ≤ Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1 := by
            calc n = (π (r.castLE (hk n))).1 + 1 := hr_eq.symm
              _ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
                    fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1 :=
                  Finset.le_sup' (fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1)
                    (Finset.mem_univ r)
          have h1 : 1 ≤ ((Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast hle_sup
          nlinarith
      have hdk_u₀ :
          |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u₀ r} -
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k n)| ≤ dK (hk n) := by
        have hprod_u₀ : (∏ r : Fin (k n), (((u₀ r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ (k n) =
            (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k n) := by
          have huval : ∀ r : Fin (k n), (((u₀ r).1 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
            intro _; congr 1; dsimp [u₀]; omega
          simp_rw [huval, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
        rw [← hprod_u₀, dK_def]
        exact Finset.le_sup' (fun u : Fin (k n) → Fin n ↦
          |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u r} -
            (∏ r : Fin (k n), (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ (k n)|)
          (Finset.mem_univ u₀)
      have hbern : 1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k n) ≤ (k n : ℝ) / (n : ℝ) := by
        have hrew : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 - 1 / (n : ℝ) := by
          rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
        rw [hrew]
        have hb := hbernoulli (by positivity : 0 ≤ 1 / (n : ℝ))
          (div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le) (k n)
        linarith [show (k n : ℝ) * (1 / (n : ℝ)) = (k n : ℝ) / (n : ℝ) by ring]
      rw [hev_compl, neg_zero, Real.exp_zero, sub_self, sub_zero,
        abs_of_nonneg measureReal_nonneg, hcompl_real]
      have hsub_le : 1 - (parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u₀ r} ≤
          dK (hk n) + (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (k n)) := by
        linarith [(abs_sub_le_iff.mp hdk_u₀).2]
      dsimp [err]
      linarith [show 0 ≤ 16 / (k n : ℝ) + (k n : ℝ) / (n : ℝ) +
        2 * Real.exp (-Real.sqrt (k n : ℝ)) by positivity]
  · simp only [hx_pos.le, ↓reduceIte]
    rcases le_or_gt (k n : ℝ) x with hkx | hxk
    · have huniv_ev : {π : Fin n → Fin n | normalizedMaxTail (hk n) π ≤ x} = Set.univ := by
        ext π; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, normalizedMaxTail,
          hk0, ↓reduceDIte]
        have hle1 : 1 - ((Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
            fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ ((Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
            fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℝ) / (n : ℝ) by positivity]
        nlinarith
      rw [huniv_ev, probReal_univ]
      have habs : |1 - (1 - Real.exp (-x))| = Real.exp (-x) := by
        rw [sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
      rw [habs]
      have hexp_le : Real.exp (-x) ≤ Real.exp (-Real.sqrt (k n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      dsimp [err]
      linarith [dK_nonneg (hk n), show 0 ≤ 16 / (k n : ℝ) + 2 * ((k n : ℝ) / (n : ℝ)) +
        Real.exp (-Real.sqrt (k n : ℝ)) by positivity]
    · let t := (n : ℝ) * (1 - x / (k n : ℝ))
      let m := Nat.ceil t
      have ht_pos : 0 < t := mul_pos hn_pos (sub_pos.mpr ((div_lt_one hk_pos).mpr hxk))
      have ht_lt_n : t < (n : ℝ) := by
        have : 1 - x / (k n : ℝ) < 1 := by linarith [div_pos hx_pos hk_pos]
        nlinarith
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.ceil_pos.mpr ht_pos)
      have hmn : m ≤ n := Nat.ceil_le.mpr ht_lt_n.le
      have hev_iff : ∀ π : Fin n → Fin n,
          normalizedMaxTail (hk n) π ≤ x ↔
            m ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 := by
        intro π
        simp only [normalizedMaxTail, hk0, ↓reduceDIte]
        dsimp [m]
        rw [Nat.ceil_le]
        dsimp [t]
        have hkt_id : (k n : ℝ) * ((n : ℝ) * (1 - x / (k n : ℝ))) =
            (k n : ℝ) * (n : ℝ) - (n : ℝ) * x := by
          field_simp [hk_pos.ne']
        constructor
        · intro hle
          rw [mul_sub, mul_one] at hle
          have hdiv : (k n : ℝ) - x ≤ (k n : ℝ) * (((Finset.univ.sup'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
              fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            linarith
          rw [← mul_div_assoc, le_div_iff₀ hn_pos] at hdiv
          refine le_of_mul_le_mul_left ?_ hk_pos
          rw [hkt_id]; nlinarith
        · intro hle
          have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
          rw [hkt_id] at hmul
          have hdiv_n : ((k n : ℝ) * (n : ℝ) - (n : ℝ) * x) / (n : ℝ) ≤
              ((k n : ℝ) * ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
                fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1 : ℕ) : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hmul hn_pos.le
          have hlhs : ((k n : ℝ) * (n : ℝ) - (n : ℝ) * x) / (n : ℝ) = (k n : ℝ) - x := by
            field_simp [hn_pos.ne']
          rw [mul_sub, mul_one, ← mul_div_assoc]; linarith
      rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
      · have huniv_ev : {π : Fin n → Fin n | normalizedMaxTail (hk n) π ≤ x} = Set.univ := by
          ext π; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hev_iff, ← hm_eq1]
          exact le_trans (by omega : 1 ≤ (π ((⟨0, hk1⟩ : Fin (k n)).castLE (hk n))).1 + 1)
            (Finset.le_sup' (fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1)
              (Finset.mem_univ ⟨0, hk1⟩))
        rw [huniv_ev, probReal_univ]
        have habs : |1 - (1 - Real.exp (-x))| = Real.exp (-x) := by
          rw [sub_sub_cancel, abs_of_pos (Real.exp_pos _)]
        rw [habs]
        have ht_le1 : t ≤ 1 := by simpa using Nat.ceil_le.mp (by omega : m ≤ 1)
        have hx_ge : (k n : ℝ) - (k n : ℝ) / (n : ℝ) ≤ x := by
          have hmul : (k n : ℝ) * t ≤ (k n : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left ht_le1 hk_pos.le
          have hkt : (k n : ℝ) * t = (k n : ℝ) * (n : ℝ) - (n : ℝ) * x := by
            dsimp [t]; field_simp [hk_pos.ne']
          rw [hkt] at hmul
          have hdiv_n : ((k n : ℝ) * (n : ℝ) - (n : ℝ) * x) / (n : ℝ) ≤ (k n : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right hmul hn_pos.le
          have hlhs : ((k n : ℝ) * (n : ℝ) - (n : ℝ) * x) / (n : ℝ) = (k n : ℝ) - x := by
            field_simp [hn_pos.ne']
          linarith
        have hsr_le : Real.sqrt (k n : ℝ) ≤ (k n : ℝ) - (k n : ℝ) / (n : ℝ) := by
          have hkn_half : (k n : ℝ) / (n : ℝ) ≤ (k n : ℝ) / 2 :=
            div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
          have hsr_4 : 4 * Real.sqrt (k n : ℝ) ≤ (k n : ℝ) := by
            calc 4 * Real.sqrt (k n : ℝ) = Real.sqrt 16 * Real.sqrt (k n : ℝ) := by
                  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (k n : ℝ) * Real.sqrt (k n : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (Real.sqrt_le_sqrt (by exact_mod_cast hk16)) (Real.sqrt_nonneg _)
              _ = (k n : ℝ) := Real.mul_self_sqrt hk_pos.le
          linarith
        have hexp_le : Real.exp (-x) ≤ Real.exp (-Real.sqrt (k n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        dsimp [err]
        linarith [dK_nonneg (hk n), show 0 ≤ 16 / (k n : ℝ) + 2 * ((k n : ℝ) / (n : ℝ)) +
          Real.exp (-Real.sqrt (k n : ℝ)) by positivity]
      · let u_m : Fin (k n) → Fin n := fun _ ↦ ⟨m - 2, by omega⟩
        have hev_compl : {π : Fin n → Fin n | normalizedMaxTail (hk n) π ≤ x} =
            {π : Fin n → Fin n | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r}ᶜ := by
          ext π
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, hev_iff,
            u_m, Fin.le_iff_val_le_val]
          constructor
          · intro hsup
            by_contra hall
            push Not at hall
            have hsup_lt : (Finset.univ.sup'
                (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩)
                fun r : Fin (k n) ↦ (π (r.castLE (hk n))).1 + 1) ≤ m - 1 :=
              Finset.sup'_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩) _ fun r _ ↦ by
                have := hall r; omega
            omega
          · rintro ⟨r, hr⟩
            have hrm : m ≤ (π (r.castLE (hk n))).1 + 1 := by omega
            exact hrm.trans (Finset.le_sup'
              (fun r' : Fin (k n) ↦ (π (r'.castLE (hk n))).1 + 1) (Finset.mem_univ r))
        let p : ℝ := ((m - 1 : ℕ) : ℝ) / (n : ℝ)
        have hdk_um :
            |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r} -
              p ^ (k n)| ≤ dK (hk n) := by
          have hprod_um : (∏ r : Fin (k n), (((u_m r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ (k n) =
              p ^ (k n) := by
            have huval : ∀ r : Fin (k n), (((u_m r).1 + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
              intro _; congr 1; dsimp [u_m]; omega
            dsimp [p]
            simp_rw [huval, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
          rw [← hprod_um, dK_def]
          exact Finset.le_sup' (fun u : Fin (k n) → Fin n ↦
            |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u r} -
              (∏ r : Fin (k n), (((u r).1 + 1 : ℕ) : ℝ)) / (n : ℝ) ^ (k n)|)
            (Finset.mem_univ u_m)
        have hp_nonneg : 0 ≤ p := by positivity
        have hp_le : p ≤ 1 - x / (k n : ℝ) := by
          dsimp [p]
          rw [div_le_iff₀ hn_pos, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
            sub_le_iff_le_add]
          exact (Nat.ceil_lt_add_one ht_pos.le).le.trans_eq (by dsimp [t]; ring)
        have hp_ge : 1 - x / (k n : ℝ) - 1 / (n : ℝ) ≤ p := by
          dsimp [p]
          rw [le_div_iff₀ hn_pos, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hceil_ge : t ≤ (m : ℝ) := Nat.le_ceil t
          dsimp [t] at hceil_ge
          nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
        have hp_pow_le : p ^ (k n) ≤ Real.exp (-x) := by
          have hp_exp : p ≤ Real.exp (-x / (k n : ℝ)) := by
            calc p ≤ (-x / (k n : ℝ)) + 1 := by
                  linarith [show -x / (k n : ℝ) = -(x / (k n : ℝ)) by ring]
              _ ≤ Real.exp (-x / (k n : ℝ)) := Real.add_one_le_exp _
          calc p ^ (k n) ≤ (Real.exp (-x / (k n : ℝ))) ^ (k n) :=
                pow_le_pow_left₀ hp_nonneg hp_exp (k n)
            _ = Real.exp ((k n : ℝ) * (-x / (k n : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-x) := by congr 1; field_simp [hk_pos.ne']
        have hdiff_exp : |p ^ (k n) - Real.exp (-x)| ≤
            16 / (k n : ℝ) + 2 * ((k n : ℝ) / (n : ℝ)) + 2 * Real.exp (-Real.sqrt (k n : ℝ)) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp_pow_le)]
          rcases le_or_gt (Real.sqrt (k n : ℝ)) x with hsr_x | hx_sr
          · have hexp_le : Real.exp (-x) ≤ Real.exp (-Real.sqrt (k n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hpos1 : 0 ≤ 16 / (k n : ℝ) := by positivity
            have hpos2 : 0 ≤ 2 * ((k n : ℝ) / (n : ℝ)) := by positivity
            linarith [pow_nonneg hp_nonneg (k n), Real.exp_pos (-Real.sqrt (k n : ℝ))]
          · let u := x / (k n : ℝ) + 1 / (n : ℝ)
            have hu0 : 0 ≤ u := by positivity
            have hu_half : u ≤ 1 / 2 := by
              have hsr_4 : (4 : ℝ) ≤ Real.sqrt (k n : ℝ) := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
                exact Real.sqrt_le_sqrt (by exact_mod_cast hk16)
              have hxk_4 : x / (k n : ℝ) ≤ 1 / 4 := by
                rw [div_le_iff₀ hk_pos]
                have hsq : Real.sqrt (k n : ℝ) ^ 2 = (k n : ℝ) := Real.sq_sqrt hk_pos.le
                nlinarith
              have hn_16 : 1 / (n : ℝ) ≤ 1 / 16 :=
                div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn16)
              dsimp [u]; linarith
            have hp_pow_ge : Real.exp (-(k n : ℝ) * (u + 2 * u ^ 2)) ≤ p ^ (k n) := by
              calc Real.exp (-(k n : ℝ) * (u + 2 * u ^ 2))
                  = Real.exp ((k n : ℝ) * (-u - 2 * u ^ 2)) := by congr 1; ring
                _ = (Real.exp (-u - 2 * u ^ 2)) ^ (k n) := Real.exp_nat_mul _ _
                _ ≤ (1 - u) ^ (k n) :=
                    pow_le_pow_left₀ (Real.exp_nonneg _) (hexp_quad hu0 hu_half) (k n)
                _ ≤ p ^ (k n) :=
                    pow_le_pow_left₀ (by linarith) (by dsimp [u]; linarith) (k n)
            have hexp_split : Real.exp (-(k n : ℝ) * (u + 2 * u ^ 2)) =
                Real.exp (-x) * Real.exp (-((k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2)) := by
              rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp [hk_pos.ne', hn_pos.ne']; ring
            have h1_sub_exp : 1 - Real.exp (-((k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2)) ≤
                (k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2 := by
              linarith [Real.add_one_le_exp (-((k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2))]
            have hu2_le : u ^ 2 ≤ 2 * (x / (k n : ℝ)) ^ 2 + 2 * (1 / (n : ℝ)) ^ 2 := by
              dsimp [u]; nlinarith [sq_nonneg (x / (k n : ℝ) - 1 / (n : ℝ))]
            have hexp_x2 : Real.exp (-x) * x ^ 2 ≤ 4 := by
              have hhalf : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
              have hsq : x ^ 2 / 4 ≤ Real.exp x := by
                calc x ^ 2 / 4 = (x / 2) ^ 2 := by ring
                  _ ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
                  _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
              rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]
              linarith
            have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hk_n2 : 4 * (k n : ℝ) * (1 / (n : ℝ)) ^ 2 ≤ (k n : ℝ) / (n : ℝ) := by
              have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
              rw [div_pow, one_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn_pos]
              have h4n : 4 * (k n : ℝ) * 1 * (n : ℝ) ≤ (k n : ℝ) * (n : ℝ) ^ 2 := by
                nlinarith [mul_nonneg hk_pos.le hn_pos.le]
              linarith
            calc Real.exp (-x) - p ^ (k n)
                ≤ Real.exp (-x) - Real.exp (-(k n : ℝ) * (u + 2 * u ^ 2)) := by linarith
              _ = Real.exp (-x) *
                    (1 - Real.exp (-((k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2))) := by
                  rw [hexp_split]; ring
              _ ≤ Real.exp (-x) * ((k n : ℝ) / (n : ℝ) + 2 * (k n : ℝ) * u ^ 2) :=
                  mul_le_mul_of_nonneg_left h1_sub_exp (Real.exp_nonneg _)
              _ ≤ Real.exp (-x) * ((k n : ℝ) / (n : ℝ) +
                    2 * (k n : ℝ) * (2 * (x / (k n : ℝ)) ^ 2 + 2 * (1 / (n : ℝ)) ^ 2)) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add le_rfl
                      (mul_le_mul_of_nonneg_left hu2_le (by positivity : 0 ≤ 2 * (k n : ℝ))))
                    (Real.exp_nonneg _)
              _ = Real.exp (-x) * ((k n : ℝ) / (n : ℝ) + 4 * (k n : ℝ) * (1 / (n : ℝ)) ^ 2) +
                    4 * (Real.exp (-x) * x ^ 2) / (k n : ℝ) := by
                  field_simp [hk_pos.ne']; ring
              _ ≤ 1 * (2 * ((k n : ℝ) / (n : ℝ))) + 4 * 4 / (k n : ℝ) := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul hexp_le1 (by linarith) (by positivity) zero_le_one
                  · exact div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hexp_x2 (by norm_num)) hk_pos.le
              _ ≤ 16 / (k n : ℝ) + 2 * ((k n : ℝ) / (n : ℝ)) +
                    2 * Real.exp (-Real.sqrt (k n : ℝ)) := by
                  linarith [Real.exp_pos (-Real.sqrt (k n : ℝ))]
        rw [hev_compl, hcompl_real]
        have htri :
            |(1 - (parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r}) -
              (1 - Real.exp (-x))| ≤
            |(parkingLaw n).real {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r} - p ^ (k n)| +
              |p ^ (k n) - Real.exp (-x)| := by
          calc |(1 - (parkingLaw n).real
                  {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r}) - (1 - Real.exp (-x))|
              = |(p ^ (k n) - (parkingLaw n).real
                  {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r}) +
                  (Real.exp (-x) - p ^ (k n))| := by congr 1; ring
            _ ≤ |p ^ (k n) - (parkingLaw n).real
                  {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r}| +
                  |Real.exp (-x) - p ^ (k n)| := abs_add_le _ _
            _ = |(parkingLaw n).real
                  {π | ∀ r : Fin (k n), π (r.castLE (hk n)) ≤ u_m r} - p ^ (k n)| +
                  |p ^ (k n) - Real.exp (-x)| := by
                rw [abs_sub_comm (p ^ (k n)), abs_sub_comm (Real.exp (-x))]
        dsimp [err]
        linarith

end Papers.arxiv_2108_08661
