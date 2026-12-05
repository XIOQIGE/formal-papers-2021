module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.NonstationaryQCD
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Lai's Lower Bound and Non-Stationary Minimax Asymptotic Optimality (Theorem 2.3)

Formalizes Lai's finite-KL information lower bound, repaired Theorem 2.3
(`\label{asymp_opt_non_stat}`), and a joint non-vacuity witness for the repaired non-stationary
minimax QCD hypotheses from Section II (`sec:qcd-distuc`) of Yuchen Liang and Venugopal V.
Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- `lai_wadd_lower_bound`: Lai's asymptotic WADD lower bound `(1 - ε) * |ln α| / D(tP₁ ‖ tP₀)`
  for any feasible stopping rule in `𝒞_α^{{tP₀}}`.
- `asymp_opt_non_stat`: repaired Theorem 2.3 establishing simultaneous minimax and maximin
  asymptotic optimality of the CuSum rule `cusumRule tP₀ tP₁ |ln α|` under WS-boundedness and
  uniform post-change variance.
- `exists_nonstationaryQCD_witness`: joint non-vacuity witness with non-singleton post-change
  uncertainty set `𝒫₁`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Lai's lower bound and asymptotic minimax optimality (Theorem 2.3) -/

section LaiLowerBound

private lemma obsFiltration_le_comap_restrict (k : ℕ) :
    obsFiltration k ≤ MeasurableSpace.comap
      ((Finset.range k).restrict (π := fun _ : ℕ ↦ ℝ)) inferInstance := by
  rw [obsFiltration_def, prefixFiltration_def]; refine iSup₂_le fun i hi ↦ ?_
  change MeasurableSpace.comap
    ((fun x : (Finset.range k → ℝ) ↦ x ⟨i, Finset.mem_range.mpr hi⟩) ∘
      ((Finset.range k).restrict (π := fun _ : ℕ ↦ ℝ))) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

private lemma infinitePi_null_of_obsFiltration {μ ν : ℕ → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h_ac : ∀ i, μ i ≪ ν i) {k : ℕ} {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[obsFiltration k] S) (h0 : Measure.infinitePi ν S = 0) :
    Measure.infinitePi μ S = 0 := by
  obtain ⟨T, hT, rfl⟩ := obsFiltration_le_comap_restrict k S hS
  rw [← Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1) hT,
    Measure.infinitePi_map_restrict] at h0 ⊢
  exact (Measure.AbsolutelyContinuous.pi fun i : Finset.range k ↦ h_ac i.1) h0

private def spliceSeq (s : ℕ) (p : (ℕ → ℝ) × (ℕ → ℝ)) (t : ℕ) : ℝ :=
  if t < s then p.1 t else p.2 (t - s)

private lemma measurable_spliceSeq (s : ℕ) : Measurable (spliceSeq s) :=
  Measurable.of_eval fun t ↦ by
    by_cases h : t < s <;> simp only [spliceSeq, h, ↓reduceIte]
    · exact (measurable_pi_apply t).comp measurable_fst
    · exact (measurable_pi_apply (t - s)).comp measurable_snd

private lemma measurable_spliceSeq_snd (s n : ℕ) (u : ℕ → ℝ) :
    Measurable[obsFiltration n, obsFiltration (s + n)] (fun v ↦ spliceSeq s (u, v)) := by
  rw [measurable_iff_comap_le]; conv_lhs => rw [obsFiltration_def, prefixFiltration_def]
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun k hk ↦ ?_
  by_cases hks : k < s
  · rw [show (fun ω : ℕ → ℝ ↦ ω k) ∘ (fun v ↦ spliceSeq s (u, v)) = fun _ ↦ u k from
      funext fun _ ↦ by simp [spliceSeq, hks]]; exact measurable_const.comap_le
  · rw [show (fun ω : ℕ → ℝ ↦ ω k) ∘ (fun v ↦ spliceSeq s (u, v)) = fun v ↦ v (k - s) from
      funext fun _ ↦ by simp [spliceSeq, hks]]
    exact (measurable_obsFiltration_of_lt (by omega : k - s < n)).comap_le

private lemma map_prod_spliceSeq (s : ℕ) {tP₀ tP : Measure ℝ}
    [IsProbabilityMeasure tP₀] [IsProbabilityMeasure tP] :
    ((preChangeMeasure fun _ ↦ tP₀).prod (preChangeMeasure fun _ ↦ tP)).map (spliceSeq s) =
      Measure.infinitePi (fun t ↦ if t < s then tP₀ else tP) := by
  have : ∀ t : ℕ, IsProbabilityMeasure (if t < s then tP₀ else tP) := fun _ ↦ by
    split_ifs <;> infer_instance
  refine Measure.eq_infinitePi _ fun I T hT ↦ ?_
  let I₁ := I.filter (· < s); let I₂ := (I.filter (fun t ↦ ¬ t < s)).image (· - s)
  have hpre : spliceSeq s ⁻¹' (Set.pi I T) =
      (Set.pi (I₁ : Set ℕ) T) ×ˢ (Set.pi (I₂ : Set ℕ) fun r ↦ T (r + s)) := by
    ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun t ht ↦ ?_, fun r hr ↦ ?_⟩
      · simp only [I₁, Finset.mem_filter] at ht
        simpa [spliceSeq, ht.2] using h t ht.1
      · simp only [I₂, Finset.mem_image, Finset.mem_filter] at hr
        rcases hr with ⟨t, ⟨htI, hts⟩, htr⟩
        rw [← htr, show t - s + s = t by omega]
        simpa [spliceSeq, hts] using h t htI
    · rintro ⟨h1, h2⟩ t ht
      by_cases hts : t < s
      · simpa [spliceSeq, hts] using h1 t (Finset.mem_filter.mpr ⟨ht, hts⟩)
      · have hmem : t - s ∈ I₂ := Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩, rfl⟩
        simpa [spliceSeq, hts, show t - s + s = t by omega] using h2 (t - s) hmem
  rw [Measure.map_apply (measurable_spliceSeq s) (MeasurableSet.pi I.countable_toSet
      fun i _ ↦ hT i), hpre, Measure.prod_prod, preChangeMeasure_def, preChangeMeasure_def,
    Measure.infinitePi_pi _ (fun i _ ↦ hT i), Measure.infinitePi_pi _ (fun r _ ↦ hT (r + s)),
    show ∏ r ∈ I₂, tP (T (r + s)) = ∏ t ∈ I.filter (fun t ↦ ¬ t < s), tP (T t) by
      rw [Finset.prod_image fun x hx y hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy; omega]
      exact Finset.prod_congr rfl fun t ht ↦ by
        rw [show t - s + s = t by have := (Finset.mem_filter.mp ht).2; omega],
    Finset.prod_congr rfl (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2] :
      ∀ t ∈ I₁, tP₀ (T t) = (if t < s then tP₀ else tP) (T t)),
    Finset.prod_congr rfl (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2] :
      ∀ t ∈ I.filter (fun t ↦ ¬ t < s), tP (T t) = (if t < s then tP₀ else tP) (T t)),
    Finset.prod_filter_mul_prod_filter_not]

private lemma fenchel_klFun_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb0 : b = 0 → a = 0)
    (hr : 0 < r) :
    a * Real.log r - b * (r - 1) ≤ if b = 0 then 0 else b * klFun (a / b) := by
  by_cases hb_eq : b = 0
  · simp [hb_eq, hb0 hb_eq]
  · simp only [hb_eq, ↓reduceIte]; have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_eq)
    rw [show b * klFun (a / b) = a * Real.log (a / b) + b - a by rw [klFun_apply]; field_simp]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_div, Real.log_zero, zero_mul, sub_zero]; nlinarith [mul_pos hb_pos hr]
    · have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (mul_pos hb_pos hr) ha_pos)) ha
      rw [Real.log_div (mul_pos hb_pos hr).ne' ha_pos.ne', Real.log_mul hb_eq hr.ne',
        mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hmul
      rw [Real.log_div ha_pos.ne' hb_eq]; linarith

private lemma neg_one_le_mul_log {x : ℝ} (hx0 : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · norm_num
  · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)) hx_pos.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hx_pos.ne'] at this; linarith

private lemma toENNReal_natCast (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) := by
  change ENat.toENNReal (n : ℕ∞) = _; simp

private lemma toENNReal_top' : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := by
  change ENat.toENNReal (⊤ : ℕ∞) = ⊤; exact ENat.toENNReal_top

private lemma enat_toENNReal_of_eq_top {x : WithTop ℕ} (hx : x = ⊤) :
    ENat.toENNReal x = ⊤ :=
  (congrArg (fun z : WithTop ℕ ↦ ENat.toENNReal z) hx).trans toENNReal_top'

private lemma enat_toENNReal_of_eq_coe {x : WithTop ℕ} {d : ℕ} (hx : x = (d : WithTop ℕ)) :
    ENat.toENNReal x = (d : ℝ≥0∞) :=
  (congrArg (fun z : WithTop ℕ ↦ ENat.toENNReal z) hx).trans (toENNReal_natCast d)

private lemma avg_binaryKLDiv_le_avg_mul {Ω : Type*} [MeasurableSpace Ω]
    {Q₀ : Measure Ω} [IsFiniteMeasure Q₀] {A : Set Ω} (hA : MeasurableSet A)
    (hQA : 0 < Q₀.real A) {p q E : Ω → ℝ} {I : ℝ}
    (hp_int : Integrable p Q₀) (hq_int : Integrable q Q₀) (hE_int : Integrable E Q₀)
    (hp01 : ∀ u, 0 ≤ p u ∧ p u ≤ 1) (hq01 : ∀ u, 0 ≤ q u ∧ q u ≤ 1)
    (hpt : ∀ u ∈ A, (q u = 0 → p u = 0) ∧ (q u = 1 → p u = 1) ∧ binaryKLDiv (p u) (q u) ≤ E u * I)
    (hpBar_pos : 0 < (∫ u in A, p u ∂Q₀) / Q₀.real A)
    (hpBar_le : (∫ u in A, p u ∂Q₀) / Q₀.real A ≤ 1)
    (hqBar_pos : 0 < (∫ u in A, q u ∂Q₀) / Q₀.real A)
    (hqBar_lt : (∫ u in A, q u ∂Q₀) / Q₀.real A < 1) :
    binaryKLDiv ((∫ u in A, p u ∂Q₀) / Q₀.real A) ((∫ u in A, q u ∂Q₀) / Q₀.real A) ≤
      ((∫ u in A, E u ∂Q₀) / Q₀.real A) * I := by
  set pBar := (∫ u in A, p u ∂Q₀) / Q₀.real A; set qBar := (∫ u in A, q u ∂Q₀) / Q₀.real A
  set EBar := (∫ u in A, E u ∂Q₀) / Q₀.real A
  have hp_eq : ∫ u in A, p u ∂Q₀ = pBar * Q₀.real A := (div_mul_cancel₀ _ hQA.ne').symm
  have hq_eq : ∫ u in A, q u ∂Q₀ = qBar * Q₀.real A := (div_mul_cancel₀ _ hQA.ne').symm
  have hE_eq : ∫ u in A, E u ∂Q₀ = EBar * Q₀.real A := (div_mul_cancel₀ _ hQA.ne').symm
  by_cases hp1 : pBar = 1
  · have hae_p1 : ∀ᵐ u ∂Q₀.restrict A, p u = 1 :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun u ↦ sub_nonneg.mpr (hp01 u).2)
        ((integrable_const (1 : ℝ)).sub hp_int).integrableOn).mp (by
          rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hp_int.integrableOn,
            setIntegral_const, smul_eq_mul, mul_one, hp_eq, hp1, one_mul, sub_self])).mono
        fun u hu ↦ by simp only [Pi.zero_apply] at hu; linarith
    have h_int := setIntegral_mono_ae_restrict ((integrable_const (1 - Real.log qBar)).sub
      (hq_int.div_const qBar)).integrableOn (hE_int.mul_const I).integrableOn (by
      filter_upwards [ae_restrict_mem hA, hae_p1] with u hu hpu
      have hqu_pos : 0 < q u :=
        lt_of_le_of_ne (hq01 u).1 fun h0 ↦ by linarith [(hpt u hu).1 h0.symm]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqu_pos hqBar_pos)
      rw [Real.log_div hqu_pos.ne' hqBar_pos.ne'] at hlog
      have h_kl := (hpt u hu).2.2; rw [hpu, binaryKLDiv_one_left] at h_kl
      change (1 - Real.log qBar) - q u / qBar ≤ E u * I; linarith)
    dsimp only [Pi.sub_apply] at h_int
    rw [integral_sub (integrable_const (1 - Real.log qBar)).integrableOn
        (hq_int.div_const qBar).integrableOn,
      setIntegral_const, smul_eq_mul, integral_div, integral_mul_const, hq_eq, hE_eq,
      mul_div_cancel_left₀ _ hqBar_pos.ne'] at h_int
    rw [hp1, binaryKLDiv_one_left]; exact le_of_mul_le_mul_right (by linarith) hQA
  · let r₁ := pBar / qBar; let r₂ := (1 - pBar) / (1 - qBar)
    have hr₁ : 0 < r₁ := div_pos hpBar_pos hqBar_pos
    have hr₂ : 0 < r₂ :=
      div_pos (sub_pos.mpr (lt_of_le_of_ne hpBar_le hp1)) (sub_pos.mpr hqBar_lt)
    let C := Real.log r₂ - (r₂ - 1); let c₁ := Real.log r₁ - Real.log r₂; let c₂ := r₁ - r₂
    have h_int := setIntegral_mono_ae_restrict (((integrable_const C).add
      (hp_int.const_mul c₁)).sub (hq_int.const_mul c₂)).integrableOn
      (hE_int.mul_const I).integrableOn (by
      filter_upwards [ae_restrict_mem hA] with u hu; rcases hpt u hu with ⟨hq0, hq1, hkl⟩
      have hf1 := fenchel_klFun_le (hp01 u).1 (hq01 u).1 hq0 hr₁
      have hf2 := fenchel_klFun_le (sub_nonneg.mpr (hp01 u).2) (sub_nonneg.mpr (hq01 u).2)
        (fun h ↦ by linarith [hq1 (by linarith)]) hr₂
      have hsum_kl : (if q u = 0 then 0 else q u * klFun (p u / q u)) +
          (if 1 - q u = 0 then 0 else (1 - q u) * klFun ((1 - p u) / (1 - q u))) =
          binaryKLDiv (p u) (q u) := by
        by_cases h0 : q u = 0
        · simp [h0, hq0 h0, klFun_apply]
        · by_cases h1 : q u = 1
          · simp [h1, hq1 h1, klFun_apply]
          · simp only [h0, sub_ne_zero.mpr (Ne.symm h1), ↓reduceIte]
            exact (binaryKLDiv_eq_add_mul_klFun (p u) ⟨lt_of_le_of_ne (hq01 u).1 (Ne.symm h0),
              lt_of_le_of_ne (hq01 u).2 h1⟩).symm
      have hcomb : C + c₁ * p u - c₂ * q u = (p u * Real.log r₁ - q u * (r₁ - 1)) +
          ((1 - p u) * Real.log r₂ - (1 - q u) * (r₂ - 1)) := by dsimp [C, c₁, c₂]; ring
      change (C + c₁ * p u) - c₂ * q u ≤ E u * I; linarith)
    have hsub := integral_sub (μ := Q₀.restrict A)
      ((integrable_const C).add (hp_int.const_mul c₁)).integrableOn
      (hq_int.const_mul c₂).integrableOn
    have hadd := integral_add (μ := Q₀.restrict A)
      (integrable_const C).integrableOn (hp_int.const_mul c₁).integrableOn
    dsimp only [Pi.sub_apply, Pi.add_apply] at h_int hsub hadd
    rw [hsub, hadd, setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_const_mul, integral_mul_const, hp_eq, hq_eq, hE_eq] at h_int
    have hbin_id : (C + c₁ * pBar - c₂ * qBar) * Q₀.real A =
        binaryKLDiv pBar qBar * Q₀.real A := by
      rw [binaryKLDiv_def]; dsimp [C, c₁, c₂, r₁, r₂]
      field_simp [hqBar_pos.ne', (sub_pos.mpr hqBar_lt).ne']; ring
    exact le_of_mul_le_mul_right (by rw [← hbin_id]; linarith) hQA

private lemma bin_kl_lower_bound {pBar qBar t u ε δ : ℝ}
    (hp_pos : 0 < pBar) (hp_le : pBar ≤ 1) (hp_gt : 1 - δ ≤ pBar)
    (hq_pos : 0 < qBar) (hq_lt : qBar < 1) (hu_nn : 0 ≤ t - u)
    (hneglog : t - u ≤ -Real.log qBar) (hloss : (1 - ε) * t ≤ (1 - δ) * (t - u) - 2) :
    (1 - ε) * t ≤ binaryKLDiv pBar qBar := by
  have h2 : -1 ≤ (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar)) := by
    by_cases hp1 : pBar = 1
    · simp [hp1]
    · have h1p : 0 < 1 - pBar := sub_pos.mpr (lt_of_le_of_ne hp_le hp1)
      have h1q : 0 < 1 - qBar := sub_pos.mpr hq_lt
      rw [Real.log_div h1p.ne' h1q.ne', mul_sub]
      linarith [neg_one_le_mul_log h1p.le,
        mul_nonpos_of_nonneg_of_nonpos h1p.le (Real.log_nonpos h1q.le (by linarith))]
  rw [binaryKLDiv_def, show pBar * Real.log (pBar / qBar) = pBar * Real.log pBar +
    pBar * (-Real.log qBar) by rw [Real.log_div hp_pos.ne' hq_pos.ne']; ring]
  linarith [neg_one_le_mul_log hp_pos.le, mul_le_mul hp_gt hneglog hu_nn hp_pos.le]

private lemma lai_pigeonhole_block {tP₀ : Measure ℝ} [IsProbabilityMeasure tP₀]
    {τ : (ℕ → ℝ) → WithTop ℕ} (hτ_stop : IsStoppingTime obsFiltration τ)
    {K : ℕ} (hK_pos : 1 ≤ K) {α : ℝ} (hα_pos : 0 < α) (h2Kα_lt : 2 * (K : ℝ) * α < 1 / 2)
    (harl_ge : ENNReal.ofReal α⁻¹ ≤ arl (preChangeMeasure fun _ ↦ tP₀) τ) :
    ∃ j : ℕ, (preChangeMeasure fun _ ↦ tP₀) {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω} ≠ 0 ∧
      (preChangeMeasure fun _ ↦ tP₀).real ({ω | ((j * K : ℕ) : WithTop ℕ) < τ ω} ∩
        {ω | τ ω ≤ (((j + 1) * K : ℕ) : WithTop ℕ)}) < 2 * (K : ℝ) * α *
          (preChangeMeasure fun _ ↦ tP₀).real {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω} := by
  let P_inf := preChangeMeasure fun _ ↦ tP₀
  let A_j : ℕ → Set (ℕ → ℝ) := fun j ↦ {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω}
  let D_j : ℕ → Set (ℕ → ℝ) := fun j ↦ {ω | τ ω ≤ (((j + 1) * K : ℕ) : WithTop ℕ)}
  by_contra h_all; push Not at h_all; have h1_2Kα : 0 ≤ 1 - 2 * (K : ℝ) * α := (by linarith)
  have hA_step : ∀ j, P_inf.real (A_j (j + 1)) ≤ (1 - 2 * (K : ℝ) * α) * P_inf.real (A_j j) :=
    fun j ↦ by
      have hEq_diff : A_j (j + 1) = A_j j \ D_j j := by
        ext ω; simp only [A_j, D_j, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
        exact ⟨fun h ↦ ⟨lt_of_le_of_lt (Nat.cast_le.mpr (by nlinarith)) h, h⟩, fun h ↦ h.2⟩
      by_cases h0 : P_inf (A_j j) = 0
      · simp [measureReal_def, h0, measure_mono_null (hEq_diff ▸ Set.sdiff_subset) h0]
      · have hsum := measureReal_inter_add_sdiff (μ := P_inf) (s := A_j j)
          (obsFiltration.le ((j + 1) * K) _ (hτ_stop ((j + 1) * K)))
        change P_inf.real (A_j j ∩ D_j j) + P_inf.real (A_j j \ D_j j) =
          P_inf.real (A_j j) at hsum
        rw [← hEq_diff] at hsum; linarith [h_all j h0]
  have hA_enn : ∀ j : ℕ, P_inf (A_j j) ≤ (ENNReal.ofReal (1 - 2 * (K : ℝ) * α)) ^ j := fun j ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_inf _), ← ENNReal.ofReal_pow h1_2Kα]
    refine ENNReal.ofReal_le_ofReal ?_; induction j with
    | zero => rw [pow_zero, ← measureReal_def]; exact measureReal_le_one
    | succ j ih => rw [pow_succ']; exact (hA_step j).trans (mul_le_mul_of_nonneg_left ih h1_2Kα)
  have harl_le : arl P_inf τ ≤ ENNReal.ofReal (1 / (2 * α)) := by
    rw [arl_def]
    let f : (ℕ → ℝ) → ℝ≥0∞ := fun ω ↦ ENat.toENNReal (τ ω)
    have hf_meas : Measurable f :=
      (measurable_of_countable (fun x : WithTop ℕ ↦ ENat.toENNReal x)).comp hτ_stop.measurable'
    have hτ_nat : ∀ ω, f ω = ⊤ ∨ ∃ d : ℕ, f ω = d := fun ω ↦ by
      cases h : τ ω with
      | top => exact Or.inl (enat_toENNReal_of_eq_top h)
      | coe d => exact Or.inr ⟨d, enat_toENNReal_of_eq_coe h⟩
    have hlayer := ennreal_lintegral_le_mul_tsum_layer P_inf hf_meas hK_pos hτ_nat
    have heq_set : ∀ j : ℕ, {ω | ((j * K : ℕ) : ℝ≥0∞) < f ω} = A_j j := fun j ↦ by
      ext ω
      cases h : τ ω with
      | top =>
        dsimp only [Set.mem_ofPred_eq, f, A_j]
        rw [enat_toENNReal_of_eq_top h, h]
        exact iff_of_true (ENNReal.natCast_lt_top _) (WithTop.coe_lt_top _)
      | coe d =>
        dsimp only [Set.mem_ofPred_eq, f, A_j]
        rw [enat_toENNReal_of_eq_coe h, h, Nat.cast_lt]
        exact Nat.cast_lt.symm
    have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hlayer' : ∫⁻ ω, f ω ∂P_inf ≤ (K : ℝ≥0∞) * ∑' j : ℕ, P_inf (A_j j) := by
      simpa only [heq_set] using hlayer
    refine (hlayer'.trans (mul_le_mul_of_nonneg_left
      (tsum_le_tsum hA_enn) _root_.zero_le)).trans_eq ?_
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1_2Kα,
      show (1 : ℝ) - (1 - 2 * (K : ℝ) * α) = 2 * (K : ℝ) * α by ring,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast K,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
    exact congrArg ENNReal.ofReal (by field_simp [hK_real_pos.ne', hα_pos.ne'])
  have hcontra := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (harl_ge.trans harl_le)
  rw [one_div, inv_le_inv₀ hα_pos (by positivity)] at hcontra; linarith

private lemma lai_block_kl_ineq {tP₀ tP₁ : Measure ℝ} [IsProbabilityMeasure tP₀]
    [IsProbabilityMeasure tP₁] (hkl_pos : 0 < (klDiv tP₁ tP₀).toReal)
    (hkl_ne_top : klDiv tP₁ tP₀ ≠ ⊤) {τ : (ℕ → ℝ) → WithTop ℕ}
    (hτ_stop : IsStoppingTime obsFiltration τ) {j K : ℕ} (hK_pos : 1 ≤ K) {W δ α : ℝ}
    (hW_nn : 0 ≤ W) (hδ_pos : 0 < δ) (hδ_half : δ < 1 / 2) (hW_lt_δK : W < δ * K)
    (h2Kα_lt : 2 * (K : ℝ) * α < 1 / 2)
    (hAj_pos : (preChangeMeasure fun _ ↦ tP₀) {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω} ≠ 0)
    (hAj_lt : (preChangeMeasure fun _ ↦ tP₀).real ({ω | ((j * K : ℕ) : WithTop ℕ) < τ ω} ∩
        {ω | τ ω ≤ (((j + 1) * K : ℕ) : WithTop ℕ)}) <
        2 * (K : ℝ) * α * (preChangeMeasure fun _ ↦ tP₀).real
          {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω})
    (hwadd_le : wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ ≤ ENNReal.ofReal W) :
    ∃ pBar qBar : ℝ, 0 < pBar ∧ pBar ≤ 1 ∧ 1 - δ < pBar ∧ 0 < qBar ∧ qBar < 2 * (K : ℝ) * α ∧
      binaryKLDiv pBar qBar ≤ W * (klDiv tP₁ tP₀).toReal := by
  let s : ℕ := j * K; let A : Set (ℕ → ℝ) := {ω | ((j * K : ℕ) : WithTop ℕ) < τ ω}
  let D : Set (ℕ → ℝ) := {ω | τ ω ≤ (((j + 1) * K : ℕ) : WithTop ℕ)}
  have hA_meas : MeasurableSet[obsFiltration s] A :=
    (show A = {ω | τ ω ≤ ((j * K : ℕ) : WithTop ℕ)}ᶜ by ext; simp [A]) ▸ (hτ_stop s).compl
  have hD_meas : MeasurableSet[obsFiltration (s + K)] D :=
    (show s + K = (j + 1) * K by dsimp [s]; ring) ▸ hτ_stop ((j + 1) * K)
  have hA_amb := obsFiltration.le s A hA_meas; have hD_amb := obsFiltration.le (s + K) D hD_meas
  let P₀_c : ℕ → Measure ℝ := fun _ ↦ tP₀; let P₁_c : ℕ → Measure ℝ := fun _ ↦ tP₁
  let P_inf : Measure (ℕ → ℝ) := preChangeMeasure P₀_c; let Q₁ := preChangeMeasure P₁_c
  let P_s : Measure (ℕ → ℝ) := changePointMeasure P₀_c P₁_c (s + 1)
  have hPinf_eq : P_inf = (P_inf.prod P_inf).map (spliceSeq s) := by
    rw [map_prod_spliceSeq s]; simp [P_inf, P₀_c, preChangeMeasure_def]
  have hPs_eq : P_s = (P_inf.prod Q₁).map (spliceSeq s) := by
    dsimp [P_s, P_inf]; rw [map_prod_spliceSeq s, changePointMeasure_def]
    congr 1; ext t; by_cases ht : t < s <;> simp [ht, P₀_c, P₁_c]
  have hA_splice : ∀ u v : ℕ → ℝ, spliceSeq s (u, v) ∈ A ↔ u ∈ A := by
    obtain ⟨T, _, hT_eq⟩ := obsFiltration_le_comap_restrict s A hA_meas; intro u v
    simp [← hT_eq, show (Finset.range s).restrict (spliceSeq s (u, v)) = (Finset.range s).restrict u
      by ext ⟨i, hi⟩; simp [spliceSeq, Finset.mem_range.mp hi]]
  have hPs_A : P_s A = P_inf A := by
    rw [hPs_eq, Measure.map_apply (measurable_spliceSeq s) hA_amb, show spliceSeq s ⁻¹' A =
      A ×ˢ Set.univ by ext ⟨u, v⟩; simp [hA_splice u v], Measure.prod_prod, measure_univ, mul_one]
  have hQ₀A_pos : 0 < P_inf.real A := ENNReal.toReal_pos hAj_pos (measure_ne_top P_inf A)
  let D_u : (ℕ → ℝ) → Set (ℕ → ℝ) := fun u ↦ {v | spliceSeq s (u, v) ∈ D}
  let step : WithTop ℕ → WithTop ℕ := fun x ↦ match x with
    | ⊤ => ((K + 1 : ℕ) : WithTop ℕ) | (m : ℕ) => ((min (m - s) (K + 1) : ℕ) : WithTop ℕ)
  let τ_u : (ℕ → ℝ) → (ℕ → ℝ) → WithTop ℕ := fun u v ↦ step (τ (spliceSeq s (u, v)))
  let p := fun u ↦ Q₁.real (D_u u); let q := fun u ↦ P_inf.real (D_u u)
  let E : (ℕ → ℝ) → ℝ := fun u ↦ (∫⁻ v, ENat.toENNReal (τ_u u v) ∂Q₁).toReal
  have hint_Q : ∀ Q : Measure (ℕ → ℝ), [IsProbabilityMeasure Q] →
      Integrable (fun u ↦ Q.real (D_u u)) P_inf := fun Q _ ↦ Integrable.of_bound
    (measurable_measure_prodMk_left (hD_amb.preimage
      (measurable_spliceSeq s))).ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall
      fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hτu_lint : ∀ u, ∫⁻ v, ENat.toENNReal (τ_u u v) ∂Q₁ ≤ ((K + 1 : ℕ) : ℝ≥0∞) := fun u ↦ by
    refine (lintegral_mono (f := fun v ↦ ENat.toENNReal (τ_u u v))
      (g := fun _ ↦ ((K + 1 : ℕ) : ℝ≥0∞)) fun v ↦ ?_).trans_eq (by simp)
    cases h : τ (spliceSeq s (u, v)) with
    | top => dsimp [τ_u, step]; rw [h, toENNReal_natCast]
    | coe m => simp only [τ_u, step, h, toENNReal_natCast]; exact_mod_cast min_le_right _ _
  have hE_int : Integrable E P_inf := Integrable.of_bound
    (((measurable_of_countable (ENat.toENNReal ∘ step)).comp (hτ_stop.measurable'.comp
      (measurable_spliceSeq s))).lintegral_prod_right'.ennreal_toReal.aestronglyMeasurable)
    (K + 1) (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono (ENNReal.natCast_lt_top (K + 1)).ne (hτu_lint u)).trans_eq
        (by push_cast; rfl))
  have h_avg : ∀ {Q : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q],
      ∫ u in A, Q.real (D_u u) ∂P_inf = ((P_inf.prod Q).map (spliceSeq s)).real (A ∩ D) :=
    fun {Q} _ ↦ by
      have h_map : ((P_inf.prod Q).map (spliceSeq s)) (A ∩ D) = ∫⁻ u in A, Q (D_u u) ∂P_inf := by
        rw [Measure.map_apply (measurable_spliceSeq s) (hA_amb.inter hD_amb),
          Measure.prod_apply ((hA_amb.inter hD_amb).preimage (measurable_spliceSeq s)),
          ← lintegral_indicator hA_amb]
        congr 1; ext u; by_cases hu : u ∈ A
        · rw [show Prod.mk u ⁻¹' (spliceSeq s ⁻¹' (A ∩ D)) = D_u u by
            ext v; simp [D_u, hA_splice u v, hu]]; simp [hu]
        · rw [show Prod.mk u ⁻¹' (spliceSeq s ⁻¹' (A ∩ D)) = ∅ by
            ext v; simp [hA_splice u v, hu]]; simp [hu]
      rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ measureReal_nonneg)
          measureReal_nonneg, ofReal_integral_eq_lintegral_ofReal (hint_Q Q).integrableOn
          (Eventually.of_forall fun _ ↦ measureReal_nonneg), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), h_map]
      exact setLIntegral_congr_fun hA_amb fun u _ ↦
        by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
  have hp_avg : ∫ u in A, p u ∂P_inf = P_s.real (A ∩ D) := hPs_eq ▸ h_avg
  have hq_avg : ∫ u in A, q u ∂P_inf = P_inf.real (A ∩ D) := by
    simpa [← hPinf_eq] using h_avg (Q := P_inf)
  have h_pointwise : ∀ u ∈ A, (q u = 0 → p u = 0) ∧ (q u = 1 → p u = 1) ∧
      binaryKLDiv (p u) (q u) ≤ E u * (klDiv tP₁ tP₀).toReal := fun u hu ↦ by
    have hτu_le : ∀ {n : ℕ}, n ≤ K → {v | τ_u u v ≤ (n : WithTop ℕ)} =
        (fun v ↦ spliceSeq s (u, v)) ⁻¹' {ω | τ ω ≤ ((s + n : ℕ) : WithTop ℕ)} := fun {n} hnK ↦ by
      ext v; have hgt : (s : WithTop ℕ) < τ (spliceSeq s (u, v)) := (hA_splice u v).mpr hu
      cases h : τ (spliceSeq s (u, v)) with
      | top =>
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ_u, step, h, Nat.cast_le, top_le_iff,
          WithTop.natCast_ne_top]; exact iff_of_false (by omega) id
      | coe m =>
        rw [h] at hgt; simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ_u, step, h]
        change ((min (m - s) (K + 1) : ℕ) : ℕ∞) ≤ (n : ℕ∞) ↔ (m : ℕ∞) ≤ ((s + n : ℕ) : ℕ∞)
        rw [Nat.cast_le, Nat.cast_le]; have := Nat.cast_lt.mp hgt; omega
    have hτ_u_stop : IsStoppingTime obsFiltration (τ_u u) := fun n ↦ by
      by_cases hn : K + 1 ≤ n
      · change MeasurableSet[obsFiltration n] {v | τ_u u v ≤ (n : WithTop ℕ)}
        rw [show {v | τ_u u v ≤ (n : WithTop ℕ)} = Set.univ by
          ext v
          cases h : τ (spliceSeq s (u, v)) with
          | top =>
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ_u, step, h]
            exact Nat.cast_le.mpr hn
          | coe m =>
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, τ_u, step, h]
            exact Nat.cast_le.mpr ((min_le_right _ _).trans hn)]
        exact @MeasurableSet.univ _ (obsFiltration n)
      · change MeasurableSet[obsFiltration n] {v | τ_u u v ≤ (n : WithTop ℕ)}
        rw [hτu_le (by omega)]
        exact (measurable_spliceSeq_snd s n u) (hτ_stop (s + n))
    have hDu_eq : D_u u = {v | τ_u u v ≤ (K : WithTop ℕ)} := by
      rw [hτu_le le_rfl]; ext v; simp [D_u, D, show (j + 1) * K = s + K by dsimp [s]; ring]
    have hDu_K : MeasurableSet[obsFiltration K] (D_u u) := hDu_eq ▸ hτ_u_stop K
    have hnull : ∀ {S : Set (ℕ → ℝ)}, MeasurableSet[obsFiltration K] S → P_inf S = 0 →
        Q₁ S = 0 := fun hS h0 ↦ by
      rw [show Q₁ = Measure.infinitePi P₁_c from preChangeMeasure_def P₁_c]
      exact infinitePi_null_of_obsFiltration
        (fun _ ↦ (klDiv_ne_top_iff.mp hkl_ne_top).1) hS
        (by rwa [show P_inf = Measure.infinitePi P₀_c from preChangeMeasure_def _] at h0)
    have hq0_p0 : q u = 0 → p u = 0 := fun hq0 ↦ by
      simp [p, measureReal_def, hnull hDu_K (((ENNReal.toReal_eq_zero_iff _).mp hq0).resolve_right
        (measure_ne_top P_inf _))]
    have hq1_p1 : q u = 1 → p u = 1 := fun hq1 ↦ by
      have hm := obsFiltration.le K _ hDu_K
      have hP0_c : P_inf (D_u u)ᶜ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp (by
        have h0 := measureReal_union (μ := P_inf) disjoint_compl_right hm.compl
        dsimp [q] at hq1
        rw [Set.union_compl_self, probReal_univ, hq1] at h0
        rw [← measureReal_def]
        linarith [measureReal_nonneg (μ := P_inf) (s := (D_u u)ᶜ)])).resolve_right
        (measure_ne_top P_inf _)
      have h1 := measureReal_union (μ := Q₁) disjoint_compl_right hm.compl
      rw [Set.union_compl_self, probReal_univ, show Q₁.real (D_u u)ᶜ = 0 by
          simp [measureReal_def, hnull hDu_K.compl hP0_c]] at h1; dsimp [p]; linarith
    refine ⟨hq0_p0, hq1_p1, ?_⟩
    by_cases hq_ioo : q u ∈ Set.Ioo 0 1
    · have hτu' : IsStoppingTime (prefixFiltration (fun k (v : ℕ → ℝ) ↦ v k) measurable_pi_apply)
          (τ_u u) := obsFiltration_def ▸ hτ_u_stop
      exact binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv hkl_ne_top measurable_pi_apply
        (iIndepFun_preChangeMeasure P₁_c) (map_eval_preChangeMeasure P₁_c)
        (iIndepFun_preChangeMeasure P₀_c) (map_eval_preChangeMeasure P₀_c)
        hτu' ((hτu_lint u).trans_lt (ENNReal.natCast_lt_top (K + 1))).ne
        (hDu_eq ▸ hτu'.measurableSet_le' K) hq_ioo
    · rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ q u) with h0 | h0
      · rw [show q u = 0 from h0.symm, hq0_p0 h0.symm, binaryKLDiv_self]; positivity
      · have h1 := (measureReal_le_one : q u ≤ 1).eq_or_lt.resolve_right fun h ↦ hq_ioo ⟨h0, h⟩
        rw [show q u = 1 from h1, hq1_p1 h1, binaryKLDiv_self]; positivity
  let pBar : ℝ := (∫ u in A, p u ∂P_inf) / P_inf.real A
  let qBar : ℝ := (∫ u in A, q u ∂P_inf) / P_inf.real A
  let EBar : ℝ := (∫ u in A, E u ∂P_inf) / P_inf.real A
  have hdelay_int : ∫⁻ ω in A, postChangeDelay (s + 1) τ ω ∂P_s ≤ ENNReal.ofReal W * P_s A :=
    (ENNReal.div_le_iff (hPs_A ▸ hAj_pos) (measure_ne_top P_s A)).mp
      ((div_setLIntegral_le_condDelayEssSup hA_meas (hPs_A ▸ hAj_pos)).trans
        ((condDelayEssSup_le_wadd P₀_c P₁_c (by omega : 1 ≤ s + 1) τ).trans hwadd_le))
  have hEBar_le_W : EBar ≤ W := by
    have h_prod_le : ENNReal.ofReal (∫ u in A, E u ∂P_inf) ≤ ENNReal.ofReal W * P_inf A := by
      rw [ofReal_integral_eq_lintegral_ofReal hE_int.integrableOn (Eventually.of_forall fun _ ↦
          ENNReal.toReal_nonneg), setLIntegral_congr_fun hA_amb fun u _ ↦
          ENNReal.ofReal_toReal ((hτu_lint u).trans_lt (ENNReal.natCast_lt_top (K + 1))).ne,
        ← hPs_A]
      have h_mono : ∫⁻ u in A, ∫⁻ v, ENat.toENNReal (τ_u u v) ∂Q₁ ∂P_inf ≤
          ∫⁻ u in A, ∫⁻ v, postChangeDelay (s + 1) τ (spliceSeq s (u, v)) ∂Q₁ ∂P_inf :=
        setLIntegral_mono_ae ((measurable_postChangeDelay (ν := s + 1) hτ_stop.measurable').comp
          (measurable_spliceSeq s)).lintegral_prod_right'.aemeasurable (ae_of_all _ fun u hu ↦
          lintegral_mono fun v ↦ by
            have hgt : (s : WithTop ℕ) < τ (spliceSeq s (u, v)) := (hA_splice u v).mpr hu
            cases h : τ (spliceSeq s (u, v)) with
            | top => rw [postChangeDelay_top h]; exact le_top
            | coe m =>
              rw [h] at hgt; rw [postChangeDelay_coe h]
              simp only [τ_u, step, h, toENNReal_natCast]
              exact_mod_cast (min_le_left (m - s) (K + 1)).trans_eq
                (by have := Nat.cast_lt.mp hgt; omega))
      have h_eq : ∫⁻ u in A, ∫⁻ v, postChangeDelay (s + 1) τ (spliceSeq s (u, v)) ∂Q₁ ∂P_inf =
          ∫⁻ ω in A, postChangeDelay (s + 1) τ ω ∂P_s := by
        have hm_d := measurable_postChangeDelay (ν := s + 1) hτ_stop.measurable'
        have hm_comp : Measurable fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦
            A.indicator (postChangeDelay (s + 1) τ) (spliceSeq s z) :=
          (hm_d.indicator hA_amb).comp (measurable_spliceSeq s)
        have h_rhs : ∫⁻ ω in A, postChangeDelay (s + 1) τ ω ∂P_s =
            ∫⁻ u, ∫⁻ v, A.indicator (postChangeDelay (s + 1) τ) (spliceSeq s (u, v)) ∂Q₁
              ∂P_inf := by
          rw [← lintegral_indicator hA_amb, hPs_eq,
            lintegral_map (hm_d.indicator hA_amb) (measurable_spliceSeq s)]
          exact lintegral_prod (fun z ↦ A.indicator (postChangeDelay (s + 1) τ) (spliceSeq s z))
            hm_comp.aemeasurable
        rw [h_rhs, ← lintegral_indicator hA_amb]
        congr 1; ext u; by_cases hu : u ∈ A <;> simp [hu, hA_splice u _]
      exact h_mono.trans (h_eq ▸ hdelay_int)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P_inf A), ← ENNReal.ofReal_mul hW_nn] at h_prod_le
    exact (div_le_iff₀ hQ₀A_pos).mpr
      ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hW_nn measureReal_nonneg)).mp h_prod_le)
  have hpBar_eq : pBar = P_s.real (A ∩ D) / P_s.real A := by
    simp only [pBar, hp_avg, measureReal_def, hPs_A]
  have hqBar_eq : qBar = P_inf.real (A ∩ D) / P_inf.real A := by
    simp only [qBar, hq_avg, measureReal_def]
  have hpBar_gt : 1 - δ < pBar := by
    have h_diff_le : (K : ℝ≥0∞) * P_s (A \ D) ≤ ENNReal.ofReal W * P_s A :=
      (setLIntegral_const (A \ D) (K : ℝ≥0∞)).symm.trans_le ((setLIntegral_mono
        (measurable_postChangeDelay hτ_stop.measurable') fun ω hω ↦ by
          have hlt : (((j + 1) * K : ℕ) : WithTop ℕ) < τ ω := not_le.mp hω.2
          rw [show (j + 1) * K = s + K by dsimp [s]; ring] at hlt
          cases h : τ ω with | top => rw [postChangeDelay_top h]; exact le_top | coe m =>
            rw [h] at hlt; rw [postChangeDelay_coe h]
            exact_mod_cast (by have := Nat.cast_lt.mp hlt; omega : K ≤ m + 1 - (s + 1))
        ).trans ((lintegral_mono_set Set.sdiff_subset).trans hdelay_int))
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P_s A)) h_diff_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hW_nn,
      ← measureReal_def] at hr
    have hsum := measureReal_inter_add_sdiff (μ := P_s) (s := A) hD_amb
    have hPsA_pos : 0 < P_s.real A := by simpa [measureReal_def, hPs_A] using hQ₀A_pos
    have h1_p : (K : ℝ) * (1 - pBar) ≤ W := by
      rw [hpBar_eq, show 1 - P_s.real (A ∩ D) / P_s.real A = P_s.real (A \ D) / P_s.real A by
        field_simp [hPsA_pos.ne']; linarith, mul_div_assoc', div_le_iff₀ hPsA_pos]; exact hr
    nlinarith [hW_lt_δK]
  have hpBar_le : pBar ≤ 1 := by
    rw [hpBar_eq, div_le_one (by simpa [measureReal_def, hPs_A] using hQ₀A_pos)]
    exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
  have hpBar_pos : 0 < pBar := (by linarith)
  have hqBar_pos : 0 < qBar := by
    by_contra hq0
    have hq_int0 : ∫ u in A, q u ∂P_inf = 0 := (div_eq_zero_iff.mp (le_antisymm (not_lt.mp hq0)
      (div_nonneg (integral_nonneg fun _ ↦ measureReal_nonneg) hQ₀A_pos.le))).resolve_right
      hQ₀A_pos.ne'
    have hae_q0 : ∀ᵐ u ∂P_inf.restrict A, q u = 0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ measureReal_nonneg) (hint_Q P_inf).integrableOn).mp hq_int0
    have hp0 : pBar = 0 := by
      simp [pBar, integral_eq_zero_of_ae (by
        filter_upwards [hae_q0, ae_restrict_mem hA_amb] with u hqu hu
        exact (h_pointwise u hu).1 hqu)]
    linarith
  have hqBar_lt : qBar < 2 * (K : ℝ) * α := by rw [hqBar_eq, div_lt_iff₀ hQ₀A_pos]; exact hAj_lt
  exact ⟨pBar, qBar, hpBar_pos, hpBar_le, hpBar_gt, hqBar_pos, hqBar_lt,
    (avg_binaryKLDiv_le_avg_mul hA_amb hQ₀A_pos (hint_Q Q₁) (hint_Q P_inf) hE_int
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) h_pointwise hpBar_pos hpBar_le
      hqBar_pos ((hqBar_lt.trans h2Kα_lt).trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right hEBar_le_W hkl_pos.le)⟩

/-- **Lai's asymptotic WADD lower bound (`lai_wadd_lower_bound`)**: for stationary `(tP₀, tP₁)`
with `0 < (klDiv tP₁ tP₀).toReal` and `klDiv tP₁ tP₀ ≠ ⊤`, every feasible stopping time
`τ ∈ feasibleStoppingTimes {tP₀} α` has `WADD(tP₀, tP₁, τ) ≥ (1 - ε) * |ln α| / klDiv(tP₁ ‖ tP₀)`
for all sufficiently small `α > 0`. -/
theorem lai_wadd_lower_bound {tP₀ tP₁ : Measure ℝ} [IsProbabilityMeasure tP₀]
    [IsProbabilityMeasure tP₁] (hkl_pos : 0 < (klDiv tP₁ tP₀).toReal)
    (hkl_ne_top : klDiv tP₁ tP₀ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) α₀, ∀ τ ∈ feasibleStoppingTimes {tP₀} α,
      ENNReal.ofReal ((1 - ε) * |Real.log α| / (klDiv tP₁ tP₀).toReal) ≤
        wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ := by
  let I : ℝ := (klDiv tP₁ tP₀).toReal; let δ : ℝ := ε / 2; let a : ℝ := 2 / (δ * I)
  have hδ_pos : 0 < δ := (by positivity); have hδ_half : δ < 1 / 2 := (by dsimp [δ]; linarith)
  have h1δ_pos : 0 < 1 - δ := (by linarith)
  let T₀ : ℝ := max 9 (max (16 * a + 1) (max (64 * (a + 4) / ε ^ 2) (8 / ε)))
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨Real.exp (-T₀), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun α hα τ hm ↦ ?_⟩
  let t : ℝ := |Real.log α|
  have ht_eq : t = -Real.log α :=
    abs_of_neg (Real.log_neg hα.1 (hα.2.trans (Real.exp_lt_one_iff.mpr (by linarith))))
  have ht_gt : T₀ < t := by rw [ht_eq]; linarith [(Real.log_lt_iff_lt_exp hα.1).mpr hα.2]
  have hT9 : 9 < t := (le_max_left _ _).trans_lt ht_gt
  have h_small : (a * t + 4) * α < 1 / 2 := by
    have hexp_ge : t ^ 2 / 4 ≤ Real.exp t := (show t ^ 2 / 4 = (t / 2) ^ 2 by ring).trans_le
      (((by nlinarith : (t / 2) ^ 2 ≤ (t / 2 + 1) ^ 2).trans (pow_le_pow_left₀ (by linarith)
        (Real.add_one_le_exp _) 2)).trans_eq (by rw [sq, ← Real.exp_add]; ring_nf))
    have ha_pos : 0 < a := by positivity
    have h16a : 16 * a + 1 < t := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht_gt
    have ht_sq : 8 * (a * t + 4) < t ^ 2 := by
      have h_mul : (16 * a + 1) * t < t * t := mul_lt_mul_of_pos_right h16a (by positivity)
      nlinarith [hT9]
    rw [show α = (Real.exp t)⁻¹ by
        rw [← Real.exp_neg, show -t = Real.log α by linarith [ht_eq], Real.exp_log hα.1],
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos t)]; linarith
  have h_loss : (1 - ε) * t ≤ (1 - δ) * (t - Real.log (a * t + 4)) - 2 := by
    have hpos : 0 < a * t + 4 := (by positivity)
    have hlog_sq : Real.log (a * t + 4) ≤ 2 * Real.sqrt (a * t + 4) := by
      have hrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
      (conv_lhs => rw [← Real.sq_sqrt hpos.le, Real.log_pow]); push_cast; linarith
    have hrt_le : 2 * Real.sqrt (a * t + 4) ≤ (ε / 4) * t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (ε / 4) * t),
        show (2 : ℝ) * Real.sqrt (a * t + 4) = Real.sqrt (4 * (a * t + 4)) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq zero_le_two]]
      refine Real.sqrt_le_sqrt ?_
      have hTe : 64 * (a + 4) / ε ^ 2 < t :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt ht_gt
      have h1 : 64 * (a + 4) ≤ ε ^ 2 * t := by nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hTe]
      nlinarith
    have h2_le : 2 ≤ (ε / 4) * t := by
      have := (div_lt_iff₀ hε).mp (((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))).trans_lt ht_gt); linarith
    have h1δ_log : (1 - δ) * Real.log (a * t + 4) ≤ Real.log (a * t + 4) :=
      mul_le_of_le_one_left (Real.log_nonneg (by nlinarith [show 0 < a by positivity, hT9]))
        (by linarith)
    rw [show (1 - δ) * (t - Real.log (a * t + 4)) - 2 =
      (1 - ε / 2) * t - (1 - δ) * Real.log (a * t + 4) - 2 by dsimp [δ]; ring]; linarith
  by_contra hnot_le; push Not at hnot_le
  have hW_ne_top : wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ ≠ ⊤ := hnot_le.ne_top
  let W : ℝ := (wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ).toReal
  have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
  have hW_lt : W < (1 - ε) * t / I := by
    rw [← ENNReal.ofReal_toReal hW_ne_top] at hnot_le
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hnot_le
  let K : ℕ := Nat.ceil (W / δ) + 1; have hK_pos : 1 ≤ K := (by omega)
  have hW_lt_δK : W < δ * K := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ_pos).mp (by have := Nat.le_ceil (W / δ); push_cast [K]; linarith)
  have h2K_le : 2 * (K : ℝ) ≤ a * t + 4 := by
    have h1 : (K : ℝ) < W / δ + 2 := by
      have := Nat.ceil_lt_add_one (div_nonneg hW_nn hδ_pos.le); push_cast [K]; linarith
    have h2 : 2 * (W / δ) < a * t := by
      have hW_lt' : W < t / I :=
        hW_lt.trans ((div_lt_div_iff_of_pos_right hkl_pos).mpr (by nlinarith))
      have h_eq : a * t = 2 * (t / I) / δ := by
        dsimp [a]; field_simp [hδ_pos.ne', hkl_pos.ne']
      rw [h_eq, show 2 * (W / δ) = 2 * W / δ by ring]
      exact (div_lt_div_iff_of_pos_right hδ_pos).mpr (by linarith)
    linarith
  have h2Kα_lt : 2 * (K : ℝ) * α < 1 / 2 :=
    (mul_le_mul_of_nonneg_right h2K_le hα.1.le).trans_lt h_small
  have hm' := mem_feasibleStoppingTimes_iff.mp hm
  obtain ⟨j, hAj_pos, hAj_lt⟩ := lai_pigeonhole_block hm'.1 hK_pos hα.1 h2Kα_lt
    ((far_le_ofReal_iff hα.1).mp (hm'.2 _ fun _ ↦ rfl))
  obtain ⟨pBar, qBar, hpBar_pos, hpBar_le, hpBar_gt, hqBar_pos, hqBar_lt, hbin_le⟩ :=
    lai_block_kl_ineq hkl_pos hkl_ne_top hm'.1 hK_pos hW_nn hδ_pos hδ_half hW_lt_δK h2Kα_lt
      hAj_pos hAj_lt (le_of_eq (ENNReal.ofReal_toReal hW_ne_top).symm)
  have h_neglog_q : t - Real.log (a * t + 4) ≤ -Real.log qBar := by
    have h1 := Real.log_le_log hqBar_pos hqBar_lt.le
    rw [Real.log_mul (by positivity) hα.1.ne', show Real.log α = -t by linarith [ht_eq]] at h1
    linarith only [h1, Real.log_le_log (by positivity : 0 < 2 * (K : ℝ)) h2K_le]
  exact not_le_of_gt ((lt_div_iff₀ hkl_pos).mp hW_lt) ((bin_kl_lower_bound hpBar_pos hpBar_le
    hpBar_gt.le hqBar_pos ((hqBar_lt.trans h2Kα_lt).trans (by norm_num))
    (by nlinarith only [h_loss, hT9, hε1, h1δ_pos]) h_neglog_q h_loss).trans hbin_le)

/-- **Repaired Theorem 2.3 (`asymp_opt_non_stat`)**: under WS-boundedness `(𝒫₀, 𝒫₁)` by
`(tP₀, tP₁)` with `tP₀ ≪ tP₁`, `∀ P₀ ∈ 𝒫₀, P₀ ≪ tP₀`, `0 < klDiv(tP₁ ‖ tP₀) < ∞`, and a uniform
post-change variance bound, CuSum with threshold `b_α = |ln α|` belongs to `𝒞_α^{𝒫₀}` and is
simultaneously minimax and maximin asymptotically optimal as `α → 0+`. -/
theorem asymp_opt_non_stat {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {tP₀ tP₁ : Measure ℝ}
    (hws : IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁) [IsProbabilityMeasure tP₀] [IsProbabilityMeasure tP₁]
    (hP₀_prob : ∀ P ∈ 𝒫₀, IsProbabilityMeasure P) (hP₁_prob : ∀ P ∈ 𝒫₁, IsProbabilityMeasure P)
    (ht_ac : tP₀ ≪ tP₁) (hP₀_ac : ∀ P₀ ∈ 𝒫₀, P₀ ≪ tP₀)
    (hkl_pos : 0 < (klDiv tP₁ tP₀).toReal) (hkl_ne_top : klDiv tP₁ tP₀ ≠ ⊤)
    (hvar : ∃ V : ℝ, ∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ tP₀) 2 P₁ ∧ variance (llr tP₁ tP₀) P₁ ≤ V) :
    let I := (klDiv tP₁ tP₀).toReal
    let worstWadd (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ := ⨆ (P₀ : ℕ → Measure ℝ)
      (_ : ∀ t, P₀ t ∈ 𝒫₀) (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁), wadd P₀ P₁ τ
    let minimaxWadd (α : ℝ) : ℝ≥0∞ := ⨅ τ ∈ feasibleStoppingTimes 𝒫₀ α, worstWadd τ
    let maximinWadd (α : ℝ) : ℝ≥0∞ := ⨆ (P₀ : ℕ → Measure ℝ) (_ : ∀ t, P₀ t ∈ 𝒫₀)
      (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁), ⨅ τ ∈ feasibleStoppingTimes 𝒫₀ α, wadd P₀ P₁ τ
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, cusumRule tP₀ tP₁ |Real.log α| ∈ feasibleStoppingTimes 𝒫₀ α) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule tP₀ tP₁ |Real.log α|)).toReal / (|Real.log α| / I))
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (maximinWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule tP₀ tP₁ |Real.log α|)).toReal /
        (minimaxWadd α).toReal) (𝓝[>] 0) (𝓝 1) := by
  intro I worstWadd minimaxWadd maximinWadd
  have hfeas : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      cusumRule tP₀ tP₁ |Real.log α| ∈ feasibleStoppingTimes 𝒫₀ α := fun α hα ↦
    mem_feasibleStoppingTimes_iff.mpr ⟨isStoppingTime_cusumRule tP₀ tP₁ |Real.log α|,
      fun P₀ hP₀ ↦ by
        have _ : ∀ t, IsProbabilityMeasure (P₀ t) := fun t ↦ hP₀_prob _ (hP₀ t)
        have hfa := (molloy_fa_ext hws ht_ac hP₀_ac P₀ hP₀
          (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne)).2
        rwa [show Real.exp (-|Real.log α|) = α by
          rw [abs_of_neg (Real.log_neg hα.1 hα.2), neg_neg, Real.exp_log hα.1]] at hfa⟩
  have hsqueeze : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      1 - ε ≤ (maximinWadd α).toReal / (|Real.log α| / I) ∧
      (maximinWadd α).toReal / (|Real.log α| / I) ≤ (minimaxWadd α).toReal / (|Real.log α| / I) ∧
      (minimaxWadd α).toReal / (|Real.log α| / I) ≤
        (worstWadd (cusumRule tP₀ tP₁ |Real.log α|)).toReal / (|Real.log α| / I) ∧
      (worstWadd (cusumRule tP₀ tP₁ |Real.log α|)).toReal / (|Real.log α| / I) ≤ 1 + ε := by
    intro ε hε; obtain ⟨b₀, _, hdelay⟩ := molloy_delay_ext hws hkl_pos hkl_ne_top hvar hε.1
    obtain ⟨α₀, hα₀, hlower⟩ := lai_wadd_lower_bound hkl_pos hkl_ne_top hε.1 hε.2
    filter_upwards [Ioo_mem_nhdsGT (lt_min hα₀.1 (Real.exp_pos (-b₀)))] with α hα
    have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_le ((min_le_right _ _).trans
      (Real.exp_le_one_iff.mpr (by linarith)))⟩
    have hb_ge : b₀ ≤ |Real.log α| := by
      rw [abs_of_neg (Real.log_neg hα_ioo.1 hα_ioo.2)]
      linarith [(Real.log_lt_iff_lt_exp hα.1).mpr (hα.2.trans_le (min_le_right _ _))]
    have hscale_pos : 0 < |Real.log α| / I :=
      div_pos (abs_pos.mpr (Real.log_neg hα_ioo.1 hα_ioo.2).ne) hkl_pos
    have hworst_le : worstWadd (cusumRule tP₀ tP₁ |Real.log α|) ≤
        ENNReal.ofReal ((1 + ε) * |Real.log α| / I) :=
      iSup₂_le fun P₀ hP₀ ↦ iSup₂_le fun P₁ hP₁ ↦ by
        have _ : ∀ t, IsProbabilityMeasure (P₀ t) := fun t ↦ hP₀_prob _ (hP₀ t)
        have _ : ∀ t, IsProbabilityMeasure (P₁ t) := fun t ↦ hP₁_prob _ (hP₁ t)
        exact hdelay |Real.log α| hb_ge P₀ P₁ hP₀ hP₁
    have hτ_ref_ge : ENNReal.ofReal ((1 - ε) * |Real.log α| / I) ≤
        ⨅ τ ∈ feasibleStoppingTimes 𝒫₀ α, wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ :=
      le_iInf₂ fun τ hτ ↦ hlower α ⟨hα.1, hα.2.trans_le (min_le_left _ _)⟩ τ
        (mem_feasibleStoppingTimes_iff.mpr ⟨(mem_feasibleStoppingTimes_iff.mp hτ).1,
          fun P₀ hP₀ ↦ (mem_feasibleStoppingTimes_iff.mp hτ).2 P₀
            fun t ↦ (hP₀ t).symm ▸ (isWSBounded_iff.mp hws).1⟩)
    have h_ref_le_max : (⨅ τ ∈ feasibleStoppingTimes 𝒫₀ α,
        wadd (fun _ ↦ tP₀) (fun _ ↦ tP₁) τ) ≤ maximinWadd α :=
      le_iSup₂_of_le (fun _ ↦ tP₀) (fun _ ↦ (isWSBounded_iff.mp hws).1)
        (le_iSup₂_of_le (fun _ ↦ tP₁) (fun _ ↦ (isWSBounded_iff.mp hws).2.1) le_rfl)
    have h_max_le_min : maximinWadd α ≤ minimaxWadd α := iSup₂_le fun P₀ hP₀ ↦ iSup₂_le fun P₁ hP₁ ↦
      iInf₂_mono fun _ _ ↦ le_iSup₂_of_le P₀ hP₀ (le_iSup₂_of_le P₁ hP₁ le_rfl)
    have h_min_le_w := biInf_le worstWadd (hfeas α hα_ioo)
    have htop : worstWadd (cusumRule tP₀ tP₁ |Real.log α|) ≠ ⊤ :=
      (hworst_le.trans_lt ENNReal.ofReal_lt_top).ne
    have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top htop (h_max_le_min.trans h_min_le_w))
      (hτ_ref_ge.trans h_ref_le_max)
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hworst_le
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (sub_nonneg.mpr hε.2.le) (abs_nonneg _))
      hkl_pos.le)] at h1
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by linarith [hε.1]) (abs_nonneg _))
      hkl_pos.le)] at h4
    refine ⟨(le_div_iff₀ hscale_pos).mpr (by simpa [mul_div_assoc] using h1),
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (ne_top_of_le_ne_top htop h_min_le_w)
        h_max_le_min) hscale_pos.le,
      div_le_div_of_nonneg_right (ENNReal.toReal_mono htop h_min_le_w) hscale_pos.le,
      (div_le_iff₀ hscale_pos).mpr (by simpa [mul_div_assoc] using h4)⟩
  have htend : ∀ (f : ℝ → ℝ),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 - ε ≤ f α ∧ f α ≤ 1 + ε) →
      Tendsto f (𝓝[>] 0) (𝓝 1) := fun f hf ↦ by
    rw [Metric.tendsto_nhds]; intro δ hδ; let ε := min (δ / 2) (1 / 2)
    filter_upwards [hf ε ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩] with α hα
    rw [Real.dist_eq, abs_lt]; have hε_le : ε ≤ δ / 2 := min_le_left _ _; constructor <;> linarith
  have h_worst := htend _ fun ε hε ↦ (hsqueeze ε hε).mono fun _ h ↦
    ⟨h.1.trans (h.2.1.trans h.2.2.1), h.2.2.2⟩
  have h_minimax := htend _ fun ε hε ↦ (hsqueeze ε hε).mono fun _ h ↦
    ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩
  have h_maximin := htend _ fun ε hε ↦ (hsqueeze ε hε).mono fun _ h ↦
    ⟨h.1, h.2.1.trans (h.2.2.1.trans h.2.2.2)⟩
  refine ⟨hfeas, h_worst, h_minimax, h_maximin, ?_⟩
  simpa only [div_one] using (h_worst.div h_minimax one_ne_zero).congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    exact div_div_div_cancel_right₀
      (div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hkl_pos).ne' _ _)

end LaiLowerBound

/-! ### Joint non-vacuity witness for the repaired non-stationary theory -/

section Witness

/-- Joint non-vacuity witness instantiating `IsWSBounded`, absolute continuity, positive finite
KL, uniform post-change variance, and non-singleton post-change class `𝒫₁`
(`gaussianReal 2 1 ≠ tP₁`) on `tP₀ = gaussianReal 0 1`, `tP₁ = gaussianReal 1 1`. -/
theorem exists_nonstationaryQCD_witness :
    ∃ (𝒫₀ 𝒫₁ : Set (Measure ℝ)) (tP₀ tP₁ : Measure ℝ) (V : ℝ),
      IsProbabilityMeasure tP₀ ∧ IsProbabilityMeasure tP₁ ∧
      (∀ P ∈ 𝒫₀, IsProbabilityMeasure P) ∧ (∀ P ∈ 𝒫₁, IsProbabilityMeasure P) ∧
      (∃ P₁' ∈ 𝒫₁, P₁' ≠ tP₁) ∧ IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁ ∧ tP₀ ≪ tP₁ ∧ (∀ P ∈ 𝒫₀, P ≪ tP₀) ∧
      0 < (klDiv tP₁ tP₀).toReal ∧ klDiv tP₁ tP₀ ≠ ⊤ ∧
      (∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ tP₀) 2 P₁ ∧ variance (llr tP₁ tP₀) P₁ ≤ V) := by
  let tP₀ : Measure ℝ := gaussianReal 0 1; let tP₁ : Measure ℝ := gaussianReal 1 1
  refine ⟨{tP₀}, {P | ∃ μ ≥ (1 : ℝ), P = gaussianReal μ 1}, tP₀, tP₁, 1, inferInstance,
    inferInstance, fun _ hP ↦ (Set.mem_singleton_iff.mp hP) ▸ inferInstance,
    fun _ ⟨_, _, h⟩ ↦ h ▸ inferInstance, ⟨gaussianReal 2 1, ⟨2, by norm_num, rfl⟩, fun heq ↦ by
      have hmean := congrArg (fun M : Measure ℝ ↦ ∫ x, x ∂M) heq
      simp [tP₁, integral_id_gaussianReal] at hmean⟩, ?_,
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 1 one_ne_zero),
    fun _ hP ↦ (Set.mem_singleton_iff.mp hP).symm ▸ Measure.AbsolutelyContinuous.rfl,
    by simp [tP₀, tP₁, klDiv_gaussianReal_one], by simp [tP₀, tP₁, klDiv_gaussianReal_one], ?_⟩
  · rw [isWSBounded_iff]
    refine ⟨Set.mem_singleton tP₀, ⟨1, le_rfl, rfl⟩, fun _ hP ↦ ?_, fun _ hP ↦ ?_⟩
    · rcases hP with ⟨μ, hμ, rfl⟩
      rw [klDiv_gaussianReal_one, klDiv_gaussianReal_one, klDiv_gaussianReal_one]
      refine ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    · rw [Set.mem_singleton_iff.mp hP]
      exact ⟨le_rfl, (Measure.lintegral_rnDeriv ((gaussianReal_absolutelyContinuous 1 one_ne_zero
        ).trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero))).trans measure_univ⟩
  · rintro _ ⟨μ, _, rfl⟩
    have hae : llr tP₁ tP₀ =ᵐ[gaussianReal μ 1] fun x ↦ x - 1 / 2 := by
      filter_upwards [(gaussianReal_absolutelyContinuous μ one_ne_zero).ae_le
        (llr_gaussianReal_one_ae_volume 1 0)] with x hx; rw [hx]; ring
    refine ⟨MemLp.ae_eq hae.symm ((memLp_id_gaussianReal 2).sub (memLp_const _)), ?_⟩
    rw [variance_congr hae, variance_sub_const measurable_id'.aestronglyMeasurable]
    have hv := variance_id_gaussianReal (μ := μ) (v := 1)
    simp only [NNReal.coe_one] at hv; exact hv ▸ le_rfl

end Witness

end Papers.arxiv_2108_11348
