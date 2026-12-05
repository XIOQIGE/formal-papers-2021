module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03497.CubeApprox
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate-Box Averages and Extremals (Claims 1 and 2)

This module defines the coordinate-box average `rectAvg` and the slab-dominating function
`slabDomFun`, bridges them to Lebesgue set averages `⨍⁻` on axis-parallel rectangles, and proves
Claim 1 (`claim_1_uncentered`) and Claim 2 (`claim_2`) from Qin–Wu–Xue (`arXiv:2104.03497`, v1,
`QWX-210408-2.tex`:298–322, 385–403) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Average of `g : (Fin n → ℝ) → ℝ` over the closed coordinate box `∏ k, [a k, b k]`. -/
noncomputable def rectAvg {n : ℕ} (g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : ℝ :=
  (∏ k, (b k - a k))⁻¹ * ∫ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)), g y

theorem rectAvg_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    rectAvg g a b = (∏ k, (b k - a k))⁻¹ *
      ∫ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)), g y := by rfl

private lemma f1_nonneg {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε : ℝ}
    (hrε : 1 < rε) (hε : 0 < ε) (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) (y : Fin n → ℝ) :
    0 ≤ f₁ y := by
  by_cases hy : y ∈ cubeBox n rε
  · exact le_trans (by positivity) (hf₁_bd y hy).1
  · rw [hf₁_out y hy]

private lemma setIntegral_eq_of_support_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {S₁ S₂ K : Set α} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hg : ∀ y ∉ K, g y = 0) (hinter : S₁ ∩ K = S₂ ∩ K) :
    ∫ y in S₁, g y ∂μ = ∫ y in S₂, g y ∂μ := by
  rw [← integral_indicator hS₁, ← integral_indicator hS₂]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ K
  · have hiff : y ∈ S₁ ↔ y ∈ S₂ := by simpa [hy] using Set.ext_iff.mp hinter y
    by_cases h1 : y ∈ S₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
  · by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂ <;> simp [h1, h2, hg y hy]

/-- Truncating the upper box limits `b` down to `x` preserves the integral of a function
supported on `[-rε, rε]^n` whenever `rε ≤ x k ≤ b k`. -/
theorem setIntegral_pi_Icc_truncate_upper {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε : ℝ}
    (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0) {a b x : Fin n → ℝ}
    (hrx : ∀ k, rε ≤ x k) (hxb : ∀ k, x k ≤ b k) :
    ∫ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)), f₁ y =
      ∫ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (x k)), f₁ y := by
  refine setIntegral_eq_of_support_subset (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hf₁_out ?_
  ext y; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, mem_cubeBox]
  exact ⟨fun ⟨h1, hy⟩ ↦ ⟨fun k ↦ ⟨(h1 k).1, (hy k).2.trans (hrx k)⟩, hy⟩,
    fun ⟨h2, hy⟩ ↦ ⟨fun k ↦ ⟨(h2 k).1, (h2 k).2.trans (hxb k)⟩, hy⟩⟩

private lemma setIntegral_Icc_eq_of_supp {g : ℝ → ℝ} {rε a₁ a₂ b₁ b₂ : ℝ}
    (hg : ∀ t ∉ Set.Icc (-rε) rε, g t = 0)
    (ha : (a₁ ≤ -rε ∧ a₂ ≤ -rε) ∨ a₁ = a₂) (hb₁ : rε ≤ b₁) (hb₂ : rε ≤ b₂) :
    ∫ t in Set.Icc a₁ b₁, g t = ∫ t in Set.Icc a₂ b₂, g t := by
  refine setIntegral_eq_of_support_subset measurableSet_Icc measurableSet_Icc hg ?_
  ext t; simp only [Set.mem_inter_iff, Set.mem_Icc]
  rcases ha with ⟨h1, h2⟩ | rfl <;>
    exact ⟨fun ⟨_, ht2⟩ ↦ ⟨⟨by linarith [ht2.1], ht2.2.trans hb₂⟩, ht2⟩,
      fun ⟨_, ht2⟩ ↦ ⟨⟨by linarith [ht2.1], ht2.2.trans hb₁⟩, ht2⟩⟩

/-- Extended average of a nonnegative integrable function over a closed box `∏ [a k, b k]`
equals `ENNReal.ofReal (rectAvg g a b)`. -/
theorem setLAverage_pi_Icc_eq_ofReal_rectAvg {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g volume) {a b : Fin n → ℝ} (hab : ∀ k, a k < b k) :
    ⨍⁻ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)), ‖g y‖ₑ ∂volume =
      ENNReal.ofReal (rectAvg g a b) := by
  let C := Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
  have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hvol : volume C = ENNReal.ofReal (∏ k, (b k - a k)) := by
    rw [volume_pi_pi]; simp only [Real.volume_Icc]
    exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (sub_pos.mpr (hab k)).le).symm
  have hpos : 0 < ∏ k, (b k - a k) := Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab k)
  have hint : ∫⁻ y in C, ‖g y‖ₑ ∂volume = ENNReal.ofReal (∫ y in C, g y) := by
    rw [setLIntegral_congr_fun hC_meas fun y _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn y)]]
    exact (ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (.of_forall hg_nn)).symm
  rw [setLAverage_eq, hint, hvol, ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), rectAvg_def]

/-- Any axis-parallel rectangle `R` has closed endpoints `a < b` such that the average of `‖g‖ₑ`
over `R` equals `ENNReal.ofReal (rectAvg g a b)`. -/
theorem setLAverage_rect_eq_rectAvg {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g volume) {R : Set (Fin n → ℝ)}
    (hR : IsAxisParallelRect n R) :
    ∃ a b : Fin n → ℝ, (∀ k, a k < b k) ∧ (∀ x ∈ R, ∀ k, a k ≤ x k ∧ x k ≤ b k) ∧
      ⨍⁻ y in R, ‖g y‖ₑ ∂volume = ENNReal.ofReal (rectAvg g a b) := by
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  have hae : Set.univ.pi I =ᵐ[volume] Set.univ.pi fun k ↦ Set.Icc (a k) (b k) :=
    ae_eq_of_subset_of_measure_ge (Set.pi_mono fun k _ ↦ (hab k).2.2)
      (Measure.pi_Ioo_ae_eq_pi_Icc.measure_eq.symm.trans_le
        (measure_mono (Set.pi_mono fun k _ ↦ (hab k).2.1)))
      hR.measurableSet.nullMeasurableSet
      (isAxisParallelRect_pi_Icc fun k ↦ (hab k).1).volume_ne_top
  refine ⟨a, b, fun k ↦ (hab k).1, fun x hx k ↦ (hab k).2.2 (hx k trivial), ?_⟩
  rw [setLAverage_congr hae]
  exact setLAverage_pi_Icc_eq_ofReal_rectAvg hg_nn hg_int fun k ↦ (hab k).1

/-- For `f₁` supported on `[-rε, rε]^n` and `x` with `rε ≤ x k`, the integral over
`∏ [-rε, x k]` equals the global integral of `f₁`. -/
theorem integral_f1_eq_box {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε : ℝ}
    (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0) {x : Fin n → ℝ} (hx : ∀ k, rε ≤ x k) :
    ∫ y in Set.univ.pi (fun k ↦ Set.Icc (-rε) (x k)), f₁ y = ∫ y, f₁ y := by
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ cubeBox n rε
  · rw [mem_cubeBox] at hy
    rw [Set.indicator_of_mem fun k _ ↦ ⟨(hy k).1, (hy k).2.trans (hx k)⟩]
  · by_cases hy' : y ∈ Set.univ.pi (fun k ↦ Set.Icc (-rε) (x k))
    · rw [Set.indicator_of_mem hy']
    · rw [Set.indicator_of_notMem hy', hf₁_out y hy]

/-- Positivity of `∫ y, f₁ y` for the positive continuous cube approximation `f₁`. -/
theorem integral_f1_pos {n : ℕ} {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε : ℝ} (hrε : 1 < rε)
    (hε : 0 < ε) (hf₁_int : Integrable f₁ volume) (hf₁_out : ∀ y ∉ cubeBox n rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox n rε, ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε) : 0 < ∫ y, f₁ y := by
  have hvol := volume_cubeBox n (by linarith : 0 ≤ rε)
  have hlow := setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
    hf₁_int.integrableOn (measurableSet_cubeBox n rε) fun y hy ↦ (hf₁_bd y hy).1
  rw [setIntegral_const, Measure.real_def, hvol, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hlow
  exact (hε.trans_le hlow).trans_le (setIntegral_le_integral hf₁_int
    (.of_forall (f1_nonneg hrε hε hf₁_out hf₁_bd)))

private lemma claim_1_uncentered_coord {m : ℕ} {f₁ : (Fin (m + 1) → ℝ) → ℝ}
    {rε ε Aε Rε : ℝ} (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε)
    (hRε : Rε = (2 * rε) ^ (m + 2) * Aε / ε + rε) (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ cubeBox (m + 1) rε, f₁ y = 0)
    (hf₁_bd : ∀ y ∈ cubeBox (m + 1) rε, ε / (2 * rε) ^ (m + 1) ≤ f₁ y ∧ f₁ y ≤ Aε)
    {x c : Fin (m + 1) → ℝ} (hx : ∀ i, Rε < x i) (hc : ∀ i, c i < rε) (k : Fin (m + 1)) :
    rectAvg f₁ c x ≤ rectAvg f₁ (Function.update c k (-rε)) x := by
  have hf₁_nn := f1_nonneg hrε hε hf₁_out hf₁_bd
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hcx : ∀ i, c i < x i := fun i ↦ (hc i).trans (hrR.trans (hx i))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k).symm
  let B' : Set (Fin m → ℝ) :=
    Set.univ.pi fun j ↦ Set.Icc (c (k.succAbove j)) (x (k.succAbove j))
  have hB'_meas : MeasurableSet B' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB'_lt : volume B' < ∞ :=
    (isAxisParallelRect_pi_Icc fun j ↦ hcx (k.succAbove j)).volume_lt_top
  let gSlice : ℝ → ℝ := fun t ↦ ∫ z in B', f₁ (k.insertNth t z)
  have hf₁_comp : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ f₁ (k.insertNth p.1 p.2))
      (volume.prod volume) := he.integrable_comp_of_integrable hf₁_int
  have hint_upd : ∀ l : ℝ,
      ∫ y in Set.univ.pi (fun i ↦ Set.Icc (Function.update c k l i) (x i)), f₁ y =
        ∫ t in Set.Icc l (x k), gSlice t := fun l ↦ by
    let S := Set.univ.pi fun i ↦ Set.Icc (Function.update c k l i) (x i)
    have hpre : e.symm ⁻¹' S = Set.Icc l (x k) ×ˢ B' := by
      ext ⟨t, z⟩; simp only [Set.mem_preimage, Set.mem_prod, S, B', Set.mem_univ_pi]
      rw [show e.symm (t, z) = k.insertNth t z from rfl]
      refine ⟨fun h ↦ ⟨by simpa using h k, fun j ↦ by
        simpa [Fin.insertNth_apply_succAbove, Fin.succAbove_ne] using h (k.succAbove j)⟩,
        fun ⟨ht, hz⟩ i ↦ ?_⟩
      rcases eq_or_ne i k with rfl | hik
      · simpa using ht
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simpa [hik] using hz j
    have hind : (fun p ↦ S.indicator f₁ (e.symm p)) =
        (Set.Icc l (x k) ×ˢ B').indicator (fun q ↦ f₁ (e.symm q)) := by
      ext p; by_cases hp : e.symm p ∈ S
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hpre ▸ (show p ∈ e.symm ⁻¹' S from hp))]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (hpre ▸ (show p ∉ e.symm ⁻¹' S from hp))]
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ← he.integral_comp' (S.indicator f₁), hind,
      integral_indicator (measurableSet_Icc.prod hB'_meas),
      setIntegral_prod (fun q : ℝ × (Fin m → ℝ) ↦ f₁ (e.symm q))
        (he.integrable_comp_of_integrable hf₁_int).integrableOn]; rfl
  have hg_int : Integrable gSlice volume :=
    (hf₁_comp.indicator (MeasurableSet.univ.prod hB'_meas)).integral_prod_left.congr
      (.of_forall fun t ↦ by
        have heq : (fun z ↦ (Set.univ ×ˢ B').indicator
            (fun q : ℝ × (Fin m → ℝ) ↦ f₁ (k.insertNth q.1 q.2)) (t, z)) =
            B'.indicator (fun z ↦ f₁ (k.insertNth t z)) := by
          ext z; by_cases hz : z ∈ B' <;> simp [hz]
        dsimp only; rw [heq, integral_indicator hB'_meas])
  have hg_out : ∀ t ∉ Set.Icc (-rε) rε, gSlice t = 0 := fun t ht ↦ by
    have : ∀ z, f₁ (k.insertNth t z) = 0 := fun z ↦ hf₁_out _ fun hm ↦ by
      rw [mem_cubeBox] at hm; exact ht (by simpa using hm k)
    simp [gSlice, this]
  let B'₀ := Set.univ.pi fun j : Fin m ↦ Set.Icc (max (-rε) (c (k.succAbove j))) rε
  have hB'₀_meas : MeasurableSet B'₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let P_other : ℝ := ∏ j : Fin m, (rε - max (-rε) (c (k.succAbove j)))
  have hP_pos : 0 < P_other := Finset.prod_pos fun j _ ↦
    sub_pos.mpr (max_lt (by linarith) (hc (k.succAbove j)))
  have hB'₀_vol : volume B'₀ = ENNReal.ofReal P_other := by
    rw [show B'₀ = _ from rfl, volume_pi_pi]; simp only [Real.volume_Icc]
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      sub_nonneg.mpr (max_le (by linarith) (hc (k.succAbove j)).le)).symm
  have hB'₀_sub : B'₀ ⊆ B' := Set.pi_mono fun j _ z hz ↦
    ⟨(le_max_right _ _).trans hz.1, hz.2.trans (hrR.trans (hx (k.succAbove j))).le⟩
  have hB'₀_int (C : ℝ) : ∫ z in B', B'₀.indicator (fun _ ↦ C) z = C * P_other := by
    rw [setIntegral_indicator hB'₀_meas, Set.inter_eq_right.mpr hB'₀_sub, setIntegral_const,
      Measure.real_def, hB'₀_vol, ENNReal.toReal_ofReal hP_pos.le, smul_eq_mul, mul_comm]
  have hg_up_ae : ∀ᵐ t ∂volume, gSlice t ≤ Aε * P_other := by
    filter_upwards [hf₁_comp.prod_right_ae] with t ht
    refine (setIntegral_mono_on ht.integrableOn ((integrableOn_const hB'_lt.ne).indicator
      hB'₀_meas) hB'_meas fun z hz ↦ ?_).trans_eq (hB'₀_int Aε)
    by_cases hz0 : z ∈ B'₀
    · rw [Set.indicator_of_mem hz0]
      by_cases hmem : k.insertNth t z ∈ cubeBox (m + 1) rε
      · exact (hf₁_bd _ hmem).2
      · rw [hf₁_out _ hmem]; exact hAε.le
    · rw [Set.indicator_of_notMem hz0, hf₁_out _ fun hm ↦ hz0 fun j _ ↦ by
        rw [mem_cubeBox] at hm
        exact ⟨max_le (by simpa using (hm (k.succAbove j)).1) (hz j trivial).1,
          by simpa using (hm (k.succAbove j)).2⟩]
  have hg_low_ae : ∀ᵐ t ∂volume,
      t ∈ Set.Icc (-rε) rε → (ε / (2 * rε) ^ (m + 1)) * P_other ≤ gSlice t := by
    filter_upwards [hf₁_comp.prod_right_ae] with t ht ht_mem
    rw [← hB'₀_int (ε / (2 * rε) ^ (m + 1))]
    refine setIntegral_mono_on ((integrableOn_const hB'_lt.ne).indicator hB'₀_meas)
      ht.integrableOn hB'_meas fun z _ ↦ ?_
    by_cases hz0 : z ∈ B'₀
    · rw [Set.indicator_of_mem hz0]; refine (hf₁_bd _ (mem_cubeBox.mpr fun i ↦ ?_)).1
      rcases eq_or_ne i k with rfl | hik
      · simpa using ht_mem
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simpa using ⟨(le_max_left _ _).trans (hz0 j trivial).1, (hz0 j trivial).2⟩
    · rw [Set.indicator_of_notMem hz0]; exact hf₁_nn _
  have hQ_pos : 0 < ∏ i ∈ Finset.univ.erase k, (x i - c i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hcx i)
  have hprod_c : ∏ i, (x i - c i) = (x k - c k) * ∏ i ∈ Finset.univ.erase k, (x i - c i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ x i - c i) (Finset.mem_univ k)).symm
  have hprod_u : ∏ i, (x i - Function.update c k (-rε) i) =
      (x k + rε) * ∏ i ∈ Finset.univ.erase k, (x i - c i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self, sub_neg_eq_add]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hck_xk : 0 < x k - c k := sub_pos.mpr (hcx k)
  have hxr_pos : 0 < x k + rε := by linarith [hrR.trans (hx k)]
  have hnum_le : (x k + rε) * ∫ t in Set.Icc (c k) (x k), gSlice t ≤
      (x k - c k) * ∫ t in Set.Icc (-rε) (x k), gSlice t := by
    rcases le_or_gt (c k) (-rε) with hle | hgt
    · rw [setIntegral_Icc_eq_of_supp hg_out (Or.inl ⟨hle, le_rfl⟩)
        (hrR.trans (hx k)).le (hrR.trans (hx k)).le]
      exact mul_le_mul_of_nonneg_right (by linarith) (setIntegral_nonneg measurableSet_Icc
        fun t _ ↦ setIntegral_nonneg hB'_meas fun z _ ↦ hf₁_nn _)
    · have hsplit : ∫ t in Set.Icc (-rε) (x k), gSlice t =
          (∫ t in Set.Icc (-rε) (c k), gSlice t) + (∫ t in Set.Icc (c k) (x k), gSlice t) := by
        rw [← Set.Icc_union_Icc_eq_Icc hgt.le (hcx k).le]
        exact setIntegral_union₀ (by rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton hgt.le
          (hcx k).le, Real.volume_singleton]) measurableSet_Icc.nullMeasurableSet
          hg_int.integrableOn hg_int.integrableOn
      let I₁ := ∫ t in Set.Icc (-rε) (c k), gSlice t
      let I₂ := ∫ t in Set.Icc (c k) (x k), gSlice t
      have hfin1 : volume (Set.Icc (c k) rε) ≠ ∞ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hfin2 : volume (Set.Icc (-rε) (c k)) ≠ ∞ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hI₂_le : I₂ ≤ (2 * rε) * Aε * P_other := by
        calc I₂ = ∫ t in Set.Icc (c k) rε, gSlice t :=
              setIntegral_Icc_eq_of_supp hg_out (Or.inr rfl) (hrR.trans (hx k)).le le_rfl
          _ ≤ ∫ _ in Set.Icc (c k) rε, (Aε * P_other) :=
              setIntegral_mono_ae hg_int.integrableOn (integrableOn_const hfin1) hg_up_ae
          _ = (rε - c k) * (Aε * P_other) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (hc k).le), smul_eq_mul]
          _ ≤ (2 * rε) * Aε * P_other := by
              rw [mul_assoc (2 * rε) Aε P_other]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hI₁_ge : (rε + c k) * (ε / (2 * rε) ^ (m + 1)) * P_other ≤ I₁ := by
        calc (rε + c k) * (ε / (2 * rε) ^ (m + 1)) * P_other
            = ∫ _ in Set.Icc (-rε) (c k), ((ε / (2 * rε) ^ (m + 1)) * P_other) := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
          _ ≤ I₁ := setIntegral_mono_ae_restrict (integrableOn_const hfin2) hg_int.integrableOn
              ((ae_restrict_iff' measurableSet_Icc).mpr
                (hg_low_ae.mono fun t ht htc ↦ ht ⟨htc.1, htc.2.trans (hc k).le⟩))
      have hcoef : 2 * rε * Aε ≤ (x k - c k) * (ε / (2 * rε) ^ (m + 1)) := by
        have hpow_ne : (2 * rε) ^ (m + 1) ≠ 0 := by positivity
        calc 2 * rε * Aε = ((2 * rε) ^ (m + 2) * Aε / ε) * (ε / (2 * rε) ^ (m + 1)) := by
              rw [pow_succ]; field_simp [hε.ne', hpow_ne]
          _ ≤ (x k - c k) * (ε / (2 * rε) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith [hx k, hc k, hRε]) (by positivity)
      have hmid : (rε + c k) * ((2 * rε) * Aε * P_other) ≤
          (x k - c k) * ((rε + c k) * (ε / (2 * rε) ^ (m + 1)) * P_other) :=
        calc (rε + c k) * ((2 * rε) * Aε * P_other)
            = ((rε + c k) * P_other) * (2 * rε * Aε) := by ring
          _ ≤ ((rε + c k) * P_other) * ((x k - c k) * (ε / (2 * rε) ^ (m + 1))) :=
              mul_le_mul_of_nonneg_left hcoef (mul_nonneg (by linarith) hP_pos.le)
          _ = (x k - c k) * ((rε + c k) * (ε / (2 * rε) ^ (m + 1)) * P_other) := by ring
      have h1 : (rε + c k) * I₂ ≤ (x k - c k) * I₁ :=
        (mul_le_mul_of_nonneg_left hI₂_le (by linarith)).trans
          (hmid.trans (mul_le_mul_of_nonneg_left hI₁_ge hck_xk.le))
      change (x k + rε) * I₂ ≤ (x k - c k) * ∫ t in Set.Icc (-rε) (x k), gSlice t
      rw [hsplit]; change (x k + rε) * I₂ ≤ (x k - c k) * (I₁ + I₂); linarith
  rw [rectAvg_def, rectAvg_def, show ∫ y in Set.univ.pi (fun i ↦ Set.Icc (c i) (x i)), f₁ y =
      ∫ t in Set.Icc (c k) (x k), gSlice t by simpa [Function.update_eq_self] using hint_upd (c k),
    hint_upd (-rε), hprod_c, hprod_u]
  simp_rw [inv_mul_eq_div]
  rw [div_le_div_iff₀ (mul_pos hck_xk hQ_pos) (mul_pos hxr_pos hQ_pos)]
  calc (∫ t in Set.Icc (c k) (x k), gSlice t) *
        ((x k + rε) * ∏ i ∈ Finset.univ.erase k, (x i - c i))
      = (∏ i ∈ Finset.univ.erase k, (x i - c i)) *
          ((x k + rε) * ∫ t in Set.Icc (c k) (x k), gSlice t) := by ring
    _ ≤ (∏ i ∈ Finset.univ.erase k, (x i - c i)) *
          ((x k - c k) * ∫ t in Set.Icc (-rε) (x k), gSlice t) :=
        mul_le_mul_of_nonneg_left hnum_le hQ_pos.le
    _ = (∫ t in Set.Icc (-rε) (x k), gSlice t) *
          ((x k - c k) * ∏ i ∈ Finset.univ.erase k, (x i - c i)) := by ring

/-- **Claim 1**: On `(R_ε, ∞)^n`, the uncentered box average of `f₁` over any coordinate box
`∏ [a_k, b_k]` containing `x` is maximized at `a = (-r_ε, …, -r_ε)` and `b = x`. -/
theorem claim_1_uncentered {n : ℕ} (hn : 1 ≤ n) {f₁ : (Fin n → ℝ) → ℝ} {rε ε Aε Rε : ℝ}
    (hrε : 1 < rε) (hε : 0 < ε) (hAε : 0 < Aε) (hRε : Rε = (2 * rε) ^ (n + 1) * Aε / ε + rε)
    (hf₁_int : Integrable f₁ volume)
    (hf₁_out : ∀ y ∉ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε), f₁ y = 0)
    (hf₁_bd : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-rε) rε),
      ε / (2 * rε) ^ n ≤ f₁ y ∧ f₁ y ≤ Aε)
    {x a b : Fin n → ℝ} (hx : ∀ k, Rε < x k) (hab : ∀ k, a k ≤ x k ∧ x k ≤ b k ∧ a k < b k) :
    rectAvg f₁ a b ≤ rectAvg f₁ (fun _ ↦ -rε) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hf₁_out' : ∀ y ∉ cubeBox (m + 1) rε, f₁ y = 0 := fun y hy ↦
    hf₁_out y (by simpa only [cubeBox_def] using hy)
  have hf₁_bd' : ∀ y ∈ cubeBox (m + 1) rε, ε / (2 * rε) ^ (m + 1) ≤ f₁ y ∧ f₁ y ≤ Aε :=
    fun y hy ↦ hf₁_bd y (by simpa only [cubeBox_def] using hy)
  have hf₁_nn := f1_nonneg hrε hε hf₁_out' hf₁_bd'
  have hrR : rε < Rε := by rw [hRε]; exact lt_add_of_pos_left rε (by positivity)
  have hrx : ∀ k, -rε < x k := fun k ↦ by linarith [hx k, hrR]
  by_cases ha_ge : ∃ k₀, rε ≤ a k₀
  · obtain ⟨k₀, hk₀⟩ := ha_ge
    have hint0 : ∫ y in Set.univ.pi (fun k ↦ Set.Icc (a k) (b k)), f₁ y = 0 := by
      have hae : (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) =ᵐ[volume]
          Set.univ.pi fun k ↦ Set.Icc (a k) (b k) := Measure.pi_Ioo_ae_eq_pi_Icc
      rw [setIntegral_congr_set hae.symm]
      refine setIntegral_eq_zero_of_ae_eq_zero (.of_forall fun y hy ↦ hf₁_out y fun hyb ↦ ?_)
      linarith [hk₀.trans_lt (hy k₀ trivial).1, (hyb k₀ trivial).2]
    rw [rectAvg_def, hint0, mul_zero, rectAvg_def]
    exact mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hrx k).le))
      (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ hf₁_nn y)
  · push Not at ha_ge
    have hshrink : rectAvg f₁ a b ≤ rectAvg f₁ a x := by
      rw [rectAvg_def, rectAvg_def, setIntegral_pi_Icc_truncate_upper hf₁_out'
        (fun k ↦ (hrR.trans (hx k)).le) fun k ↦ (hab k).2.1]
      have hax : ∀ k, 0 < x k - a k := fun k ↦ sub_pos.mpr ((ha_ge k).trans (hrR.trans (hx k)))
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (Finset.prod_pos fun k _ ↦ hax k)
        (Finset.prod_le_prod₀ (fun k _ ↦ (hax k).le) fun k _ ↦ by linarith [(hab k).2.1]))
        (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ hf₁_nn y)
    let p : ℕ → Fin (m + 1) → ℝ := fun j i ↦ if i.val < j then -rε else a i
    have hstep : ∀ j ≤ m + 1, rectAvg f₁ a x ≤ rectAvg f₁ (p j) x := by
      intro j hj; induction j with
      | zero => simp [p]
      | succ j ih =>
        let k : Fin (m + 1) := ⟨j, hj⟩
        have hupd : p (j + 1) = Function.update (p j) k (-rε) := by
          ext i; dsimp only [p]; by_cases hik : i = k
          · subst hik; simp [k]
          · have : i.val ≠ j := fun h ↦ hik (Fin.ext h)
            simp [Function.update_of_ne hik, show i.val < j + 1 ↔ i.val < j by omega]
        rw [hupd]
        exact (ih (Nat.le_of_succ_le hj)).trans
          (claim_1_uncentered_coord hrε hε hAε hRε hf₁_int hf₁_out' hf₁_bd' hx
            (fun i ↦ by dsimp only [p]; split_ifs <;> [linarith; exact ha_ge i]) k)
    exact hshrink.trans ((show p (m + 1) = fun _ ↦ -rε by ext i; simp [p, i.isLt]) ▸
      hstep (m + 1) le_rfl)

/-- Auxiliary slab-dominating function `A_ε · 1_{∏_k [-B_k, B_k]}` where `B_k = R_ε` for `k ∈ S`
and `B_k = r_ε` for `k ∉ S` (`QWX-210408-2.tex:385`). -/
noncomputable def slabDomFun {n : ℕ} (rε Rε Aε : ℝ) (S : Finset (Fin n)) (y : Fin n → ℝ) : ℝ :=
  (Set.univ.pi fun k ↦
    Set.Icc (-(if k ∈ S then Rε else rε)) (if k ∈ S then Rε else rε)).indicator (fun _ ↦ Aε) y

theorem slabDomFun_def {n : ℕ} (rε Rε Aε : ℝ) (S : Finset (Fin n)) (y : Fin n → ℝ) :
    slabDomFun rε Rε Aε S y = (Set.univ.pi fun k ↦
      Set.Icc (-(if k ∈ S then Rε else rε)) (if k ∈ S then Rε else rε)).indicator
      (fun _ ↦ Aε) y := by rfl

/-- **Claim 2** (`QWX-210408-2.tex:395`): For `x` with `R_ε < x_k` outside `S`, the average of
`slabDomFun rε Rε Aε S` over any coordinate box `[a, b]` containing `x` is bounded by
`A_ε (2 r_ε)^{n - |S|} / ∏_{k ∉ S} (x_k + r_ε)`. -/
theorem claim_2 {n : ℕ} {rε Rε Aε : ℝ} (hrε : 0 < rε) (hrR : rε < Rε) (hAε : 0 ≤ Aε)
    (S : Finset (Fin n)) {x a b : Fin n → ℝ} (hx : ∀ k ∉ S, Rε < x k)
    (hab : ∀ k, a k ≤ x k ∧ x k ≤ b k ∧ a k < b k) :
    rectAvg (slabDomFun rε Rε Aε S) a b ≤
      Aε * (2 * rε) ^ (n - S.card) / ∏ k ∈ Finset.univ \ S, (x k + rε) := by
  let B : Fin n → ℝ := fun k ↦ if k ∈ S then Rε else rε
  let I_box := Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
  let B_box := Set.univ.pi fun k ↦ Set.Icc (-B k) (B k)
  have hinter : I_box ∩ B_box =
      Set.univ.pi fun k ↦ Set.Icc (max (a k) (-B k)) (min (b k) (B k)) := by
    ext y; simp only [I_box, B_box, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨max_le (h1 k).1 (h2 k).1, le_min (h1 k).2 (h2 k).2⟩,
      fun h ↦ ⟨fun k ↦ ⟨(le_max_left _ _).trans (h k).1, (h k).2.trans (min_le_left _ _)⟩,
        fun k ↦ ⟨(le_max_right _ _).trans (h k).1, (h k).2.trans (min_le_right _ _)⟩⟩⟩
  have hvol : (volume (I_box ∩ B_box)).toReal =
      ∏ k, max (min (b k) (B k) - max (a k) (-B k)) 0 := by
    rw [hinter, volume_pi_pi]; simp only [Real.volume_Icc, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rcases le_or_gt 0 (min (b k) (B k) - max (a k) (-B k)) with hd | hd
    · rw [ENNReal.toReal_ofReal hd, max_eq_left hd]
    · rw [ENNReal.ofReal_of_nonpos hd.le, ENNReal.toReal_zero, max_eq_right hd.le]
  have hint_eq : ∫ y in I_box, slabDomFun rε Rε Aε S y =
      Aε * ∏ k, max (min (b k) (B k) - max (a k) (-B k)) 0 := by
    rw [show slabDomFun rε Rε Aε S = B_box.indicator (fun _ ↦ Aε) from
      funext (slabDomFun_def rε Rε Aε S)]
    rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      setIntegral_const, Measure.real_def, hvol, smul_eq_mul, mul_comm]
  let g : Fin n → ℝ := fun k ↦ if k ∈ S then 1 else 2 * rε / (x k + rε)
  have hcoord : ∀ k, 0 ≤ max (min (b k) (B k) - max (a k) (-B k)) 0 / (b k - a k) ∧
      max (min (b k) (B k) - max (a k) (-B k)) 0 / (b k - a k) ≤ g k := fun k ↦ by
    have hba : 0 < b k - a k := sub_pos.mpr (hab k).2.2
    refine ⟨div_nonneg (le_max_right _ _) hba.le, ?_⟩
    by_cases hk : k ∈ S
    · simp only [g, B, hk, ↓reduceIte, div_le_one hba]
      exact max_le (by linarith [min_le_left (b k) Rε, le_max_left (a k) (-Rε)]) hba.le
    · simp only [g, B, hk, ↓reduceIte]
      have hxr : 0 < x k + rε := by linarith [hx k hk, hrR, hrε]
      rw [min_eq_right (by linarith [hx k hk, hrR, (hab k).2.1]), div_le_div_iff₀ hba hxr]
      rcases le_or_gt (rε - max (a k) (-rε)) 0 with hm | hm
      · rw [max_eq_right hm, zero_mul]; exact mul_nonneg (by positivity) hba.le
      · rw [max_eq_left hm.le]
        have hxb : x k - a k ≤ b k - a k := by linarith [(hab k).2.1]
        have hxr_lt : rε < x k := hrR.trans (hx k hk)
        rcases le_or_gt (a k) (-rε) with ha | ha
        · rw [max_eq_right ha, sub_neg_eq_add, show rε + rε = 2 * rε by ring]; nlinarith
        · rw [max_eq_left ha.le]; nlinarith
  have hprod_g : ∏ k, g k = (2 * rε) ^ (n - S.card) / ∏ k ∈ Finset.univ \ S, (x k + rε) := by
    have hcard : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    dsimp only [g]
    rw [Finset.prod_ite, show Finset.univ.filter (fun k : Fin n ↦ k ∈ S) = S by ext; simp,
      show Finset.univ.filter (fun k : Fin n ↦ k ∉ S) = Finset.univ \ S by ext; simp,
      Finset.prod_const_one, one_mul, Finset.prod_div_distrib, Finset.prod_const, hcard]
  rw [rectAvg_def, show (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)) = I_box from rfl,
    hint_eq, inv_mul_eq_div, mul_div_assoc, ← Finset.prod_div_distrib]
  calc Aε * ∏ k, (max (min (b k) (B k) - max (a k) (-B k)) 0 / (b k - a k))
      ≤ Aε * ∏ k, g k := mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun k _ ↦ (hcoord k).1) fun k _ ↦ (hcoord k).2) hAε
    _ = Aε * (2 * rε) ^ (n - S.card) / ∏ k ∈ Finset.univ \ S, (x k + rε) := by rw [hprod_g]; ring

end Papers.arxiv_2104_03497
