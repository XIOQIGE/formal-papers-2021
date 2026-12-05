module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2111_05336.JacobiThetaDistribution

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# Moments and Shape Statistics of the Jacobi Theta Distribution

Formalization of Section 3 (`Corollary`, line 201, and `` all-order moment
finiteness, line 215) of Caleb Deen Bastian, Grzegorz A. Rempala, and Herschel Rabitz,
*"The Jacobi theta distribution"*, `arXiv:2111.05336`, proved in Lean 4 under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.integrable_pow_jacobiThetaMeasure`,
  `ProbabilityTheory.integral_pow_jacobiThetaMeasure_le`,
  `ProbabilityTheory.integral_id_jacobiThetaMeasure`,
  `ProbabilityTheory.integral_id_jacobiThetaMeasure_eq_riemannZeta`,
  `ProbabilityTheory.variance_id_jacobiThetaMeasure`,
  `ProbabilityTheory.variance_id_jacobiThetaMeasure_eq_riemannZeta`,
  `ProbabilityTheory.integral_sq_jacobiThetaMeasure`,
  `ProbabilityTheory.snr_jacobiThetaMeasure`,
  `ProbabilityTheory.integral_sub_mean_cube_jacobiThetaMeasure`,
  `ProbabilityTheory.skewness_jacobiThetaMeasure`,
  `ProbabilityTheory.integral_pow_four_jacobiThetaMeasure`,
  `ProbabilityTheory.integral_sub_mean_pow_four_jacobiThetaMeasure`,
  `ProbabilityTheory.kurtosis_jacobiThetaMeasure`,
  `ProbabilityTheory.excessKurtosis_jacobiThetaMeasure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

open Papers.arxiv_2111_05336.MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### Moments, cumulant identities, and shape statistics (Corollary, line 201) -/

section MomentsAndStatistics

private lemma hasLaw_expMeasure_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} (hm : 0 < m) (hY : HasLaw Y (expMeasure m⁻¹) P) :
    (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧
      (∀ n : ℕ, Integrable (fun ω ↦ Y ω ^ n) P ∧
        ∫ ω, Y ω ^ n ∂P = (n.factorial : ℝ) * m ^ n) := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have h0 : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hY).mono fun _ h ↦ h.le
  refine ⟨h0, fun n ↦ ?_⟩
  have hint_exp : Integrable (fun z : ℝ ↦ z ^ n) (expMeasure m⁻¹) :=
    TauCeti.Probability.integrable_pow_expMeasure hr n
  rw [← hY.map_eq] at hint_exp
  have hint_P : Integrable (fun ω ↦ Y ω ^ n) P :=
    (integrable_map_measure (continuous_pow n).aestronglyMeasurable hY.aemeasurable).mp hint_exp
  have heq : ∫ ω, Y ω ^ n ∂P = ∫ z : ℝ, z ^ n ∂expMeasure m⁻¹ := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (continuous_pow n).aestronglyMeasurable]
  rw [heq, TauCeti.Probability.integral_pow_expMeasure hr n, inv_pow, div_inv_eq_mul]
  exact ⟨hint_P, rfl⟩

private lemma integral_norm_expLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} (hm : 0 < m) (hY : HasLaw Y (expMeasure m⁻¹) P) :
    ∫ ω, ‖Y ω‖ ∂P = m := by
  have hae : (fun ω ↦ ‖Y ω‖) =ᵐ[P] fun ω ↦ Y ω ^ 1 := by
    filter_upwards [(hasLaw_expMeasure_moments hm hY).1] with ω hω
    rw [Real.norm_of_nonneg hω, pow_one]
  rw [integral_congr_ae hae]
  simpa using ((hasLaw_expMeasure_moments hm hY).2 1).2



private lemma iIndepFun_finset_prod_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hind : iIndepFun g P) (s : Finset ℕ) (hg_int : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∏ i ∈ s, g i ω) P ∧
      ∫ ω, ∏ i ∈ s, g i ω ∂P = ∏ i ∈ s, ∫ ω, g i ω ∂P := by
  refine ⟨?_, ?_⟩
  · refine ⟨(Finset.measurable_prod s fun i _ ↦ hg_meas i).aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖∏ i ∈ s, g i ω‖ₑ) = fun ω ↦ ∏ i ∈ s, ‖g i ω‖ₑ := by
      funext ω
      simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    have hind_enorm : iIndepFun (fun i ω ↦ ‖g i ω‖ₑ) P :=
      hind.comp (fun _ x ↦ ‖x‖ₑ) fun _ ↦ measurable_eNorm
    rw [HasFiniteIntegral, heq, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s
      (fun i ω ↦ ‖g i ω‖ₑ) hind_enorm (fun i ↦ (hg_meas i).eNorm)]
    exact ENNReal.prod_lt_top fun i hi ↦ (hg_int i hi).2
  · let g_s : s → Ω → ℝ := fun i ↦ g i.1
    have hind_s : iIndepFun g_s P := hind.precomp Subtype.val_injective
    have heq : (fun ω ↦ ∏ i ∈ s, g i ω) = fun ω ↦ ∏ i : s, g_s i ω := by
      funext ω; exact (Finset.prod_coe_sort s fun i ↦ g i ω).symm
    rw [heq, hind_s.integral_fun_prod_eq_prod_integral fun i ↦ (hg_meas i.1).aestronglyMeasurable]
    exact Finset.prod_coe_sort s fun i ↦ ∫ ω, g i ω ∂P

private lemma integrable_tsum_of_summable_integral_norm {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable ι] {F : ι → Ω → ℝ}
    (hF_int : ∀ i : ι, Integrable (F i) P) (hF_sum : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂P) :
    Integrable (fun ω ↦ ∑' i : ι, F i ω) P := by
  have hlint_lt : ∫⁻ ω, ∑' i : ι, ‖F i ω‖ₑ ∂P < ∞ := by
    rw [lintegral_tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm]
    have heq (i : ι) : ∫⁻ ω, ‖F i ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F i ω‖ ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hF_int i).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
      simp only [ofReal_norm]
    simp_rw [heq]
    exact hF_sum.tsum_ofReal_lt_top
  have hae_enorm : ∀ᵐ ω ∂P, ∑' i : ι, ‖F i ω‖ₑ < ∞ := ae_lt_top'
    (AEMeasurable.tsum fun i ↦ (hF_int i).aestronglyMeasurable.eNorm) hlint_lt.ne
  have hae_sum : ∀ᵐ ω ∂P, Summable fun i : ι ↦ F i ω := by
    filter_upwards [hae_enorm] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne).of_norm
  refine ⟨AEMeasurable.aestronglyMeasurable
    (AEMeasurable.tsum fun i ↦ (hF_int i).aemeasurable), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
  filter_upwards [hae_sum] with ω hω
  have habs : |∑' i : ι, F i ω| ≤ ∑' i : ι, |F i ω| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hω.norm
  have htsum_eq : ENNReal.ofReal (∑' i : ι, |F i ω|) = ∑' i : ι, ‖F i ω‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hω.abs]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [Real.eNorm_eq_ofReal_abs, ← htsum_eq]
  exact ENNReal.ofReal_le_ofReal habs

private lemma pow_tsum_eq_tsum_pi {α : Type*} (a : α → ℝ)
    (ha : Summable fun i : α ↦ |a i|) (n : ℕ) :
    (∑' i : α, a i) ^ n = ∑' p : Fin n → α, ∏ k : Fin n, a (p k) ∧
      Summable fun p : Fin n → α ↦ |∏ k : Fin n, a (p k)| := by
  induction n with
  | zero =>
    refine ⟨?_, Summable.of_finite⟩
    simp
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_abs⟩
    let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2
        invFun := fun p ↦ (Fin.init p, p (Fin.last m))
        left_inv := fun q ↦ by
          ext k
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun p ↦ Fin.snoc_init_self p }
    have h1_norm : Summable fun p : Fin m → α ↦ ‖∏ k : Fin m, a (p k)‖ := by
      simpa only [Real.norm_eq_abs] using ih_abs
    have h2_norm : Summable fun i : α ↦ ‖a i‖ := by
      simpa only [Real.norm_eq_abs] using ha
    have hprod_norm : Summable fun q : (Fin m → α) × α ↦
        ‖(∏ k : Fin m, a (q.1 k)) * a q.2‖ := by
      have hmul_norm : Summable fun q : (Fin m → α) × α ↦
          ‖∏ k : Fin m, a (q.1 k)‖ * ‖a q.2‖ :=
        (summable_mul_of_summable_norm h1_norm h2_norm).norm.congr fun q ↦ by
          simp [norm_mul]
      refine hmul_norm.congr fun q ↦ ?_
      rw [norm_mul]
    have hprod_abs : Summable fun q : (Fin m → α) × α ↦
        |(∏ k : Fin m, a (q.1 k)) * a q.2| := by
      simpa only [Real.norm_eq_abs] using hprod_norm
    have hprod_sum : Summable fun q : (Fin m → α) × α ↦ (∏ k : Fin m, a (q.1 k)) * a q.2 :=
      Summable.of_norm hprod_norm
    have hprod_pi_abs : Summable fun p : Fin (m + 1) → α ↦ |∏ k : Fin (m + 1), a (p k)| := by
      rw [← e.summable_iff]
      refine hprod_abs.congr fun q ↦ ?_
      simp [e, Fin.prod_univ_castSucc]
    refine ⟨?_, hprod_pi_abs⟩
    have hm_sum : Summable fun p : Fin m → α ↦ ∏ k : Fin m, a (p k) := Summable.of_norm h1_norm
    have ha_sum : Summable a := Summable.of_norm h2_norm
    rw [pow_succ, ih_eq, hm_sum.tsum_mul_tsum ha_sum hprod_sum, ← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp [e, Fin.prod_univ_castSucc]

private lemma integral_prod_fin_iidExp {m : ℝ} (hm : 0 < m) {n : ℕ} (p : Fin n → ℕ) :
    Integrable (fun ω : iidExpSpace ↦ ∏ k : Fin n, iidExpCoord (p k) ω) (iidExpMeasure m⁻¹) ∧
      ∫ ω : iidExpSpace, ∏ k : Fin n, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹) =
        (∏ i ∈ Finset.univ.image p,
          ((Finset.univ.filter fun k : Fin n ↦ p k = i).card).factorial : ℝ) * m ^ n := by
  classical
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ : IsProbabilityMeasure (iidExpMeasure m⁻¹) := isProbabilityMeasure_iidExpMeasure_of_pos hr
  let P := iidExpMeasure m⁻¹
  let W := iidExpCoord
  have hind : iIndepFun W P := iIndepFun_iidExpCoord hr
  have hlaw : ∀ k, HasLaw (W k) (expMeasure m⁻¹) P := hasLaw_iidExpCoord hr
  let s : Finset ℕ := Finset.univ.image p
  let mult : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin n ↦ p k = i).card
  have hfib (ω : iidExpSpace) :
      ∏ k : Fin n, W (p k) ω = ∏ i ∈ s, W i ω ^ mult i := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := s) (g := p)
      (fun k _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ k)) (fun k ↦ W (p k) ω)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]), Finset.prod_const]
  have hind_pow : iIndepFun (fun i ω ↦ W i ω ^ mult i) P :=
    hind.comp (fun i x ↦ x ^ mult i) fun i ↦ measurable_id.pow_const (mult i)
  have hint_fac : ∀ i ∈ s, Integrable (fun ω ↦ W i ω ^ mult i) P := fun i _ ↦
    ((hasLaw_expMeasure_moments hm (hlaw i)).2 (mult i)).1
  have hprod_s := iIndepFun_finset_prod_integral
    (fun i ↦ (measurable_iidExpCoord i).pow_const (mult i)) hind_pow s hint_fac
  refine ⟨hprod_s.1.congr (ae_of_all _ fun ω ↦ (hfib ω).symm), ?_⟩
  rw [show (fun ω : iidExpSpace ↦ ∏ k : Fin n, iidExpCoord (p k) ω) =
    fun ω ↦ ∏ i ∈ s, W i ω ^ mult i from funext hfib, hprod_s.2,
    Finset.prod_congr rfl fun i _ ↦ ((hasLaw_expMeasure_moments hm (hlaw i)).2 (mult i)).2]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hcard : ∑ i ∈ s, mult i = n := by
    dsimp [s, mult]
    rw [← Finset.card_eq_sum_card_image, Finset.card_fin]
  rw [hcard]

private lemma integral_prod_fin_iidExp_bound {m : ℝ} (hm : 0 < m) {n : ℕ} (p : Fin n → ℕ) :
    0 ≤ ∫ ω : iidExpSpace, ∏ k : Fin n, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹) ∧
      ∫ ω : iidExpSpace, ∏ k : Fin n, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹) ≤
        (n.factorial : ℝ) * m ^ n := by
  classical
  let s : Finset ℕ := Finset.univ.image p
  let mult : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin n ↦ p k = i).card
  rw [(integral_prod_fin_iidExp hm p).2]
  have hcard : ∑ i ∈ s, mult i = n := by
    dsimp [s, mult]
    rw [← Finset.card_eq_sum_card_image, Finset.card_fin]
  have h_dvd : (∏ i ∈ s, (mult i).factorial) ≤ n.factorial := by
    rw [← hcard]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum s mult)
  refine ⟨by positivity, ?_⟩
  have h_dvd_R : (∏ i ∈ s, (mult i).factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast h_dvd
  exact mul_le_mul_of_nonneg_right h_dvd_R (pow_nonneg hm.le n)

private lemma canonical_exp_all_moments {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Integrable (fun ω : iidExpSpace ↦
      (∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2) ^ n) (iidExpMeasure m⁻¹) ∧
      ∫ ω : iidExpSpace, (∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2) ^ n
        ∂(iidExpMeasure m⁻¹) =
        ∑' p : Fin n → ℕ,
          (∫ ω : iidExpSpace, ∏ k : Fin n, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹)) *
            ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2) := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ : IsProbabilityMeasure (iidExpMeasure m⁻¹) := isProbabilityMeasure_iidExpMeasure_of_pos hr
  let P := iidExpMeasure m⁻¹
  let W : ℕ → iidExpSpace → ℝ := iidExpCoord
  let d : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let f : ℝ → ℝ := fun x ↦ 1 / x ^ 2
  have hind : iIndepFun W P := iIndepFun_iidExpCoord hr
  have hlaw : ∀ k, HasLaw (W k) (expMeasure m⁻¹) P := hasLaw_iidExpCoord hr
  have hW0 : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k ↦ (hasLaw_expMeasure_moments hm (hlaw k)).1
  have hW_norm : ∀ k, ∫ ω, ‖W k ω‖ ∂P = m := fun k ↦ integral_norm_expLaw hm (hlaw k)
  have hc_sum : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 :=
    Real.hasSum_one_div_nat_add_one_sq.summable
  have hs1 : Summable fun k : ℕ ↦ (∫ ω, ‖W k ω‖ ∂P) * |f (d k)| := by
    simp_rw [hW_norm]
    refine (hc_sum.mul_left m).congr fun k ↦ ?_
    dsimp [f, d]
    rw [abs_of_pos (by positivity)]
  have hint_tsum := iIndepFun.integrable_tsum_fixedAtomRandomMeasure d measurable_iidExpCoord hind
    (fun k ↦ by simpa using ((hasLaw_expMeasure_moments hm (hlaw k)).2 1).1) f hs1
  have hs_ω : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ |W k ω * f (d k)| := by
    filter_upwards [ae_all_iff.mpr hW0, hint_tsum.1] with ω hω0 hωs
    refine hωs.congr fun k ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hω0 k) (by dsimp [f, d]; positivity))]
  have hs_term (p : Fin n → ℕ) :
      Integrable (fun ω ↦ ∏ k : Fin n, W (p k) ω * f (d (p k))) P := by
    have heq : (fun ω ↦ ∏ k : Fin n, W (p k) ω * f (d (p k))) =
        fun ω ↦ (∏ k : Fin n, W (p k) ω) * ∏ k : Fin n, f (d (p k)) := by
      funext ω; exact Finset.prod_mul_distrib
    rw [heq]
    exact (integral_prod_fin_iidExp hm p).1.mul_const _
  have hpi_c : Summable fun p : Fin n → ℕ ↦ ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2) := by
    have hpow := pow_tsum_eq_tsum_pi (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2)
      (hc_sum.congr fun k ↦ (abs_of_pos (by positivity)).symm) n
    exact hpow.2.congr fun p ↦ abs_of_pos (Finset.prod_pos fun k _ ↦ by positivity)
  have hs_sum : Summable fun p : Fin n → ℕ ↦
      ∫ ω, ‖∏ k : Fin n, W (p k) ω * f (d (p k))‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hpi_c.mul_left ((n.factorial : ℝ) * m ^ n))
    have hae_norm :
        (fun ω ↦ ‖∏ k : Fin n, W (p k) ω * f (d (p k))‖) =ᵐ[P]
          fun ω ↦ (∏ k : Fin n, W (p k) ω) * ∏ k : Fin n, f (d (p k)) := by
      filter_upwards [ae_all_iff.mpr hW0] with ω hω0
      rw [Finset.prod_mul_distrib, Real.norm_of_nonneg]
      exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ hω0 (p k))
        (Finset.prod_nonneg fun k _ ↦ by dsimp [f, d]; positivity)
    rw [integral_congr_ae hae_norm, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_prod_fin_iidExp_bound hm p).2
      (Finset.prod_nonneg fun k _ ↦ by dsimp [f, d]; positivity)
  have hpow_ae :
      (fun ω ↦ (∑' k : ℕ, W k ω * f (d k)) ^ n) =ᵐ[P]
        fun ω ↦ ∑' p : Fin n → ℕ, ∏ k : Fin n, W (p k) ω * f (d (p k)) := by
    filter_upwards [hs_ω] with ω hω
    exact (pow_tsum_eq_tsum_pi (fun k ↦ W k ω * f (d k)) hω n).1
  have hint_tsum_pow :
      Integrable (fun ω ↦ ∑' p : Fin n → ℕ, ∏ k : Fin n, W (p k) ω * f (d (p k))) P :=
    integrable_tsum_of_summable_integral_norm hs_term hs_sum
  have hrew_pow : (fun ω ↦ (∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2) ^ n) =
      fun ω ↦ (∑' k : ℕ, W k ω * f (d k)) ^ n := by
    funext ω; congr 1; refine tsum_congr fun k ↦ ?_; dsimp [f, d]; ring
  change Integrable (fun ω ↦ (∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2) ^ n) P ∧
    ∫ ω, (∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2) ^ n ∂P =
      ∑' p : Fin n → ℕ, (∫ ω, ∏ k : Fin n, W (p k) ω ∂P) * ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2)
  rw [hrew_pow]
  refine ⟨hint_tsum_pow.congr hpow_ae.symm, ?_⟩
  dsimp only [W]
  rw [integral_pow_tsum_fixedAtomRandomMeasure P d measurable_iidExpCoord f n hs_term hs_sum hs_ω]
  refine tsum_congr fun p ↦ ?_
  rw [integral_mul_const]

private lemma prod_factorial_fin_three (q : Fin 3 → Fin 3) :
    (∏ c ∈ (Finset.univ.image q), ((Finset.univ.filter fun k : Fin 3 ↦ q k = c).card).factorial) =
      1 + (if q 0 = q 1 then 1 else 0) + (if q 0 = q 2 then 1 else 0) +
        (if q 1 = q 2 then 1 else 0) +
        2 * (if q 0 = q 1 ∧ q 1 = q 2 then 1 else 0) := by
  have hq_eq : q = ![q 0, q 1, q 2] := by
    ext k; fin_cases k <;> rfl
  rw [hq_eq]
  generalize q 0 = a, q 1 = b, q 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma integral_prod_fin_three_iidExp {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℕ) :
    ∫ ω : iidExpSpace, ∏ k : Fin 3, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹) =
      m ^ 3 * (1 + (if p 0 = p 1 then 1 else 0) + (if p 0 = p 2 then 1 else 0) +
        (if p 1 = p 2 then 1 else 0) +
        2 * (if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0)) := by
  classical
  let s : Finset ℕ := Finset.univ.image p
  let mult : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin 3 ↦ p k = i).card
  rw [(integral_prod_fin_iidExp hm p).2, mul_comm _ (m ^ 3)]
  congr 1
  have hfac_eq :
      (∏ i ∈ s, (mult i).factorial) =
        1 + (if p 0 = p 1 then 1 else 0) + (if p 0 = p 2 then 1 else 0) +
          (if p 1 = p 2 then 1 else 0) +
          2 * (if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0) := by
    let q : Fin 3 → Fin 3 := fun k ↦
      if p k = p 0 then 0 else if p k = p 1 then 1 else 2
    have hpk : ∀ k : Fin 3, p (q k) = p k := fun k ↦ by
      fin_cases k <;> dsimp [q] <;> split_ifs <;> simp_all
    have hq_iff : ∀ a b : Fin 3, q a = q b ↔ p a = p b := fun a b ↦
      ⟨fun h ↦ by rw [← hpk a, ← hpk b, h],
        fun h ↦ by fin_cases a <;> fin_cases b <;> dsimp [q] <;> simp_all⟩
    have hcard_eq : ∀ a : Fin 3,
        mult (p a) = (Finset.univ.filter fun k : Fin 3 ↦ q k = q a).card := fun a ↦ by
      dsimp [mult]; congr 1; ext k; simp [hq_iff]
    let t : Finset (Fin 3) := Finset.univ.image q
    have hprod_q :
        (∏ i ∈ s, (mult i).factorial) =
          ∏ c ∈ t, ((Finset.univ.filter fun k : Fin 3 ↦ q k = c).card).factorial := by
      have hinj : ∀ a ∈ t, ∀ b ∈ t, p a = p b → a = b := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨k₂, _, rfl⟩
        rw [hpk k₁, hpk k₂] at hab
        exact (hq_iff k₁ k₂).mpr hab
      have himg : t.image p = s := by
        ext x
        simp only [t, s, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨q k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨q k, ⟨k, rfl⟩, hpk k⟩
      rw [← himg, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
      rw [hcard_eq (q a), (hq_iff (q a) a).mpr (hpk a)]
    rw [hprod_q]
    simp_rw [← hq_iff]
    exact prod_factorial_fin_three q
  exact_mod_cast hfac_eq

private lemma prod_factorial_fin_four (q : Fin 4 → Fin 4) :
    (∏ c ∈ (Finset.univ.image q), ((Finset.univ.filter fun k : Fin 4 ↦ q k = c).card).factorial) =
      1 +
        (if q 0 = q 1 then 1 else 0) + (if q 0 = q 2 then 1 else 0) +
        (if q 0 = q 3 then 1 else 0) + (if q 1 = q 2 then 1 else 0) +
        (if q 1 = q 3 then 1 else 0) + (if q 2 = q 3 then 1 else 0) +
        (if q 0 = q 1 ∧ q 2 = q 3 then 1 else 0) +
        (if q 0 = q 2 ∧ q 1 = q 3 then 1 else 0) +
        (if q 0 = q 3 ∧ q 1 = q 2 then 1 else 0) +
        2 * ((if q 0 = q 1 ∧ q 1 = q 2 then 1 else 0) +
          (if q 0 = q 1 ∧ q 1 = q 3 then 1 else 0) +
          (if q 0 = q 2 ∧ q 2 = q 3 then 1 else 0) +
          (if q 1 = q 2 ∧ q 2 = q 3 then 1 else 0)) +
        6 * (if q 0 = q 1 ∧ q 1 = q 2 ∧ q 2 = q 3 then 1 else 0) := by
  have hq_eq : q = ![q 0, q 1, q 2, q 3] := by
    ext k; fin_cases k <;> rfl
  rw [hq_eq]
  generalize q 0 = a, q 1 = b, q 2 = c, q 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma integral_prod_fin_four_iidExp {m : ℝ} (hm : 0 < m) (p : Fin 4 → ℕ) :
    ∫ ω : iidExpSpace, ∏ k : Fin 4, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹) =
      m ^ 4 * (1 +
        (if p 0 = p 1 then 1 else 0) + (if p 0 = p 2 then 1 else 0) +
        (if p 0 = p 3 then 1 else 0) + (if p 1 = p 2 then 1 else 0) +
        (if p 1 = p 3 then 1 else 0) + (if p 2 = p 3 then 1 else 0) +
        (if p 0 = p 1 ∧ p 2 = p 3 then 1 else 0) +
        (if p 0 = p 2 ∧ p 1 = p 3 then 1 else 0) +
        (if p 0 = p 3 ∧ p 1 = p 2 then 1 else 0) +
        2 * ((if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0) +
          (if p 0 = p 1 ∧ p 1 = p 3 then 1 else 0) +
          (if p 0 = p 2 ∧ p 2 = p 3 then 1 else 0) +
          (if p 1 = p 2 ∧ p 2 = p 3 then 1 else 0)) +
        6 * (if p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3 then 1 else 0)) := by
  classical
  let s : Finset ℕ := Finset.univ.image p
  let mult : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin 4 ↦ p k = i).card
  rw [(integral_prod_fin_iidExp hm p).2, mul_comm _ (m ^ 4)]
  congr 1
  have hfac_eq :
      (∏ i ∈ s, (mult i).factorial) =
        1 +
          (if p 0 = p 1 then 1 else 0) + (if p 0 = p 2 then 1 else 0) +
          (if p 0 = p 3 then 1 else 0) + (if p 1 = p 2 then 1 else 0) +
          (if p 1 = p 3 then 1 else 0) + (if p 2 = p 3 then 1 else 0) +
          (if p 0 = p 1 ∧ p 2 = p 3 then 1 else 0) +
          (if p 0 = p 2 ∧ p 1 = p 3 then 1 else 0) +
          (if p 0 = p 3 ∧ p 1 = p 2 then 1 else 0) +
          2 * ((if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0) +
            (if p 0 = p 1 ∧ p 1 = p 3 then 1 else 0) +
            (if p 0 = p 2 ∧ p 2 = p 3 then 1 else 0) +
            (if p 1 = p 2 ∧ p 2 = p 3 then 1 else 0)) +
          6 * (if p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3 then 1 else 0) := by
    let q : Fin 4 → Fin 4 := fun k ↦
      if p k = p 0 then 0
      else if p k = p 1 then 1
      else if p k = p 2 then 2
      else 3
    have hpk : ∀ k : Fin 4, p (q k) = p k := fun k ↦ by
      fin_cases k <;> dsimp [q] <;> split_ifs <;> simp_all
    have hq_iff : ∀ a b : Fin 4, q a = q b ↔ p a = p b := fun a b ↦
      ⟨fun h ↦ by rw [← hpk a, ← hpk b, h],
        fun h ↦ by fin_cases a <;> fin_cases b <;> dsimp [q] <;> simp_all⟩
    have hcard_eq : ∀ a : Fin 4,
        mult (p a) = (Finset.univ.filter fun k : Fin 4 ↦ q k = q a).card := fun a ↦ by
      dsimp [mult]; congr 1; ext k; simp [hq_iff]
    let t : Finset (Fin 4) := Finset.univ.image q
    have hprod_q :
        (∏ i ∈ s, (mult i).factorial) =
          ∏ c ∈ t, ((Finset.univ.filter fun k : Fin 4 ↦ q k = c).card).factorial := by
      have hinj : ∀ a ∈ t, ∀ b ∈ t, p a = p b → a = b := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨k₂, _, rfl⟩
        rw [hpk k₁, hpk k₂] at hab
        exact (hq_iff k₁ k₂).mpr hab
      have himg : t.image p = s := by
        ext x
        simp only [t, s, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨q k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨q k, ⟨k, rfl⟩, hpk k⟩
      rw [← himg, Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun c hc ↦ ?_
      rcases Finset.mem_image.mp hc with ⟨a, _, rfl⟩
      rw [hcard_eq (q a), (hq_iff (q a) a).mpr (hpk a)]
    rw [hprod_q]
    simp_rw [← hq_iff]
    exact prod_factorial_fin_four q
  exact_mod_cast hfac_eq

/-- All-order moment integrability (``, line 215): for `0 < m` and every
`n : ℕ`, `x ↦ x ^ n` is integrable against `jacobiThetaMeasure m`. -/
theorem integrable_pow_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (jacobiThetaMeasure m) := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq]
  exact (integrable_map_measure (continuous_pow n).aestronglyMeasurable hlaw.aemeasurable).mpr
    (canonical_exp_all_moments hm n).1

/-- Factorial upper bound on all moments (``, line 215): for `0 < m` and `n : ℕ`,
`∫ x, x ^ n ∂jacobiThetaMeasure m ≤ n! * (m * (π ^ 2 / 6)) ^ n`. -/
theorem integral_pow_jacobiThetaMeasure_le {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∫ x : ℝ, x ^ n ∂jacobiThetaMeasure m ≤ (n.factorial : ℝ) * (m * (π ^ 2 / 6)) ^ n := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (continuous_pow n).aestronglyMeasurable,
    (canonical_exp_all_moments hm n).2]
  have hc_sum : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 :=
    Real.hasSum_one_div_nat_add_one_sq.summable
  have hpi := pow_tsum_eq_tsum_pi (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2)
    (hc_sum.congr fun k ↦ (abs_of_pos (by positivity)).symm) n
  have hpi_sum : Summable fun p : Fin n → ℕ ↦ ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2) :=
    hpi.2.congr fun p ↦ abs_of_pos (Finset.prod_pos fun k _ ↦ by positivity)
  have hbound :
      (∑' p : Fin n → ℕ,
        (∫ ω : iidExpSpace, ∏ k : Fin n, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹)) *
          ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2)) ≤
        ∑' p : Fin n → ℕ, ((n.factorial : ℝ) * m ^ n) *
          ∏ k : Fin n, (1 / ((p k : ℝ) + 1) ^ 2) := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_) ?_ (hpi_sum.mul_left ((n.factorial : ℝ) * m ^ n))
    · exact mul_le_mul_of_nonneg_right (integral_prod_fin_iidExp_bound hm p).2
        (Finset.prod_nonneg fun k _ ↦ by positivity)
    · refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
        (hpi_sum.mul_left ((n.factorial : ℝ) * m ^ n))
      · exact mul_nonneg (integral_prod_fin_iidExp_bound hm p).1
          (Finset.prod_nonneg fun k _ ↦ by positivity)
      · exact mul_le_mul_of_nonneg_right (integral_prod_fin_iidExp_bound hm p).2
          (Finset.prod_nonneg fun k _ ↦ by positivity)
  refine hbound.trans_eq ?_
  rw [tsum_mul_left, ← hpi.1, Real.tsum_one_div_nat_add_one_sq, mul_pow, mul_assoc]

/-- **Mean (Corollary, line 201)**: `∫ x, x ∂jacobiThetaMeasure m = m * π ^ 2 / 6` for `0 < m`. -/
theorem integral_id_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ∂jacobiThetaMeasure m = m * (π ^ 2 / 6) := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq]
  have hmap :
      (∫ x : ℝ, x ∂Measure.map (fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2)
        (iidExpMeasure m⁻¹)) =
        ∫ ω : iidExpSpace, ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2 ∂(iidExpMeasure m⁻¹) := by
    simpa using integral_map hlaw.aemeasurable measurable_id.aestronglyMeasurable
  rw [hmap]
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ : IsProbabilityMeasure (iidExpMeasure m⁻¹) := isProbabilityMeasure_iidExpMeasure_of_pos hr
  have hm1 (k : ℕ) : ∫ ω : iidExpSpace, iidExpCoord k ω ∂(iidExpMeasure m⁻¹) = m := by
    simpa using ((hasLaw_expMeasure_moments hm (hasLaw_iidExpCoord hr k)).2 1).2
  have hnorm (k : ℕ) : ∫ ω : iidExpSpace, ‖iidExpCoord k ω‖ ∂(iidExpMeasure m⁻¹) = m :=
    integral_norm_expLaw hm (hasLaw_iidExpCoord hr k)
  have hs : Summable fun k : ℕ ↦
      (∫ ω : iidExpSpace, ‖iidExpCoord k ω‖ ∂(iidExpMeasure m⁻¹)) *
        |1 / ((k : ℝ) + 1) ^ 2| := by
    simp_rw [hnorm]
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    rw [abs_of_pos (by positivity)]
  have hrew : (fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2) =
      fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω * (1 / ((k : ℝ) + 1) ^ 2) := by
    funext ω; refine tsum_congr fun k ↦ by ring
  rw [hrew, iIndepFun.integral_tsum_fixedAtomRandomMeasure
    (fun k : ℕ ↦ (k : ℝ) + 1) measurable_iidExpCoord (iIndepFun_iidExpCoord hr)
    (fun k ↦ ((hasLaw_expMeasure_moments hm (hasLaw_iidExpCoord hr k)).2 1).1.congr
      (ae_of_all _ fun ω ↦ pow_one (iidExpCoord k ω)))
    (fun x : ℝ ↦ 1 / x ^ 2) hs]
  simp_rw [hm1]
  rw [tsum_mul_left, Real.tsum_one_div_nat_add_one_sq]

/-- Mean in terms of the Riemann zeta function (Corollary, line 201): `E[Nf] = m * ζ(2)`. -/
theorem integral_id_jacobiThetaMeasure_eq_riemannZeta {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ∂jacobiThetaMeasure m = m * (riemannZeta 2).re := by
  have hz := Real.riemannZeta_two_mul_eq_ofReal_tsum (r := 1) (by decide)
  rw [show (2 * (1 : ℕ) : ℂ) = 2 by norm_num, show 2 * 1 = 2 by rfl,
    Real.tsum_one_div_nat_add_one_sq] at hz
  rw [integral_id_jacobiThetaMeasure hm, hz, Complex.ofReal_re]

/-- **Variance (Corollary, line 201)**: `Var[id; jacobiThetaMeasure m] = m ^ 2 * (π ^ 4 / 90)`
for `0 < m`. -/
theorem variance_id_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    Var[id; jacobiThetaMeasure m] = m ^ 2 * (π ^ 4 / 90) := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq, variance_id_map hlaw.aemeasurable]
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let _ : IsProbabilityMeasure (iidExpMeasure m⁻¹) :=
    isProbabilityMeasure_iidExpMeasure_of_pos hr
  have hmem2 (k : ℕ) : MemLp (iidExpCoord k) 2 (iidExpMeasure m⁻¹) :=
    (memLp_two_iff_integrable_sq (measurable_iidExpCoord k).aestronglyMeasurable).mpr
      ((hasLaw_expMeasure_moments hm (hasLaw_iidExpCoord hr k)).2 2).1
  have hvar (k : ℕ) : Var[iidExpCoord k; iidExpMeasure m⁻¹] = m ^ 2 := by
    rw [variance_eq_sub (hmem2 k)]
    simp only [Pi.pow_apply]
    have hm1 : ∫ ω : iidExpSpace, iidExpCoord k ω ∂(iidExpMeasure m⁻¹) = m := by
      simpa using ((hasLaw_expMeasure_moments hm (hasLaw_iidExpCoord hr k)).2 1).2
    rw [((hasLaw_expMeasure_moments hm (hasLaw_iidExpCoord hr k)).2 2).2, hm1]
    norm_num [Nat.factorial]
    ring
  have hnorm (k : ℕ) : ∫ ω : iidExpSpace, ‖iidExpCoord k ω‖ ∂(iidExpMeasure m⁻¹) = m :=
    integral_norm_expLaw hm (hasLaw_iidExpCoord hr k)
  have hs1 : Summable fun k : ℕ ↦
      (∫ ω : iidExpSpace, ‖iidExpCoord k ω‖ ∂(iidExpMeasure m⁻¹)) *
        |1 / ((k : ℝ) + 1) ^ 2| := by
    simp_rw [hnorm]
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    rw [abs_of_pos (by positivity)]
  have hs2 : Summable fun k : ℕ ↦
      Var[iidExpCoord k; iidExpMeasure m⁻¹] * (1 / ((k : ℝ) + 1) ^ 2) ^ 2 := by
    simp_rw [hvar]
    refine (Real.hasSum_one_div_nat_add_one_pow_four.summable.mul_left (m ^ 2)).congr fun k ↦ ?_
    rw [div_pow, one_pow, ← pow_mul]
  have hrew : (fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2) =
      fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω * (1 / ((k : ℝ) + 1) ^ 2) := by
    funext ω; refine tsum_congr fun k ↦ by ring
  rw [hrew, iIndepFun.variance_tsum_fixedAtomRandomMeasure
    (fun k : ℕ ↦ (k : ℝ) + 1) measurable_iidExpCoord (iIndepFun_iidExpCoord hr)
    hmem2 (fun x : ℝ ↦ 1 / x ^ 2) hs1 hs2]
  simp_rw [hvar, show ∀ k : ℕ, (1 / ((k : ℝ) + 1) ^ 2) ^ 2 = 1 / ((k : ℝ) + 1) ^ 4 from
    fun k ↦ by rw [div_pow, one_pow, ← pow_mul]]
  rw [tsum_mul_left, Real.tsum_one_div_nat_add_one_pow_four]

/-- Variance in terms of the Riemann zeta function (Corollary, line 201): `Var(Nf) = m^2 * ζ(4)`. -/
theorem variance_id_jacobiThetaMeasure_eq_riemannZeta {m : ℝ} (hm : 0 < m) :
    Var[id; jacobiThetaMeasure m] = m ^ 2 * (riemannZeta 4).re := by
  have hz := Real.riemannZeta_two_mul_eq_ofReal_tsum (r := 2) (by decide)
  rw [show (2 * (2 : ℕ) : ℂ) = 4 by norm_num, show 2 * 2 = 4 by rfl,
    Real.tsum_one_div_nat_add_one_pow_four] at hz
  rw [variance_id_jacobiThetaMeasure hm, hz, Complex.ofReal_re]

/-- **Second moment (Corollary, line 201)**:
`∫ x, x ^ 2 ∂jacobiThetaMeasure m = 7 * m ^ 2 * π ^ 4 / 180` for `0 < m`. -/
theorem integral_sq_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ^ 2 ∂jacobiThetaMeasure m = 7 * m ^ 2 * π ^ 4 / 180 := by
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  have hmem : MemLp (id : ℝ → ℝ) 2 (jacobiThetaMeasure m) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_jacobiThetaMeasure hm 2)
  have hv := variance_eq_sub hmem
  simp only [Pi.pow_apply, id_eq] at hv
  rw [variance_id_jacobiThetaMeasure hm, integral_id_jacobiThetaMeasure hm] at hv
  linarith

/-- **Signal-to-noise ratio (Corollary, line 201)**:
`(∫ x, x ∂jacobiThetaMeasure m) / √(Var[id; jacobiThetaMeasure m]) = √(5 / 2)` for `0 < m`. -/
theorem snr_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    (∫ x : ℝ, x ∂jacobiThetaMeasure m) / √(Var[id; jacobiThetaMeasure m]) = √(5 / 2) := by
  rw [integral_id_jacobiThetaMeasure hm, variance_id_jacobiThetaMeasure hm]
  have hsqrt : √(m ^ 2 * (π ^ 4 / 90)) = m * π ^ 2 / √90 := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, Real.sqrt_div (by positivity),
      show π ^ 4 = (π ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg π), mul_div_assoc]
  rw [hsqrt]
  have h90 : √90 = 3 * √10 := by
    rw [show (90 : ℝ) = 3 ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg 3),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h52 : √(5 / 2 : ℝ) = √10 / 2 := by
    rw [Real.sqrt_div (by norm_num),
      show √5 / √2 = (√5 * √2) / (√2 * √2) by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'],
      ← Real.sqrt_mul (by norm_num), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h90, h52]
  field_simp [hm.ne', Real.pi_pos.ne']
  ring

private lemma exists_perm_two {n : ℕ} [NeZero n] (a b : Fin n) (hab : a ≠ b)
    (h1 : (1 : Fin n) ≠ 0) : ∃ σ : Fin n ≃ Fin n, σ 0 = a ∧ σ 1 = b := by
  let σ₁ : Fin n ≃ Fin n := Equiv.swap 0 a
  let b' : Fin n := σ₁.symm b
  have hb'0 : b' ≠ 0 := fun h0 ↦ hab (by simpa [σ₁] using ((σ₁.symm_apply_eq).mp h0).symm)
  refine ⟨(Equiv.swap 1 b').trans σ₁, ?_, ?_⟩
  · dsimp; rw [Equiv.swap_apply_of_ne_of_ne h1.symm hb'0.symm]; simp [σ₁]
  · dsimp; rw [Equiv.swap_apply_left]; simp [b']

private lemma tsum_pi_perm {n : ℕ} (σ : Fin n ≃ Fin n) (f : (Fin n → ℕ) → ℝ) :
    (∑' p : Fin n → ℕ, f p) = ∑' q : Fin n → ℕ, f (fun i ↦ q (σ.symm i)) :=
  (Equiv.tsum_eq (Equiv.piCongrLeft' (fun _ : Fin n ↦ ℕ) σ) f).symm

private lemma tsum_ite_subtype {α β : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (e : β ≃ {q : α // P q}) :
    (∑' q : α, (if P q then (1 : ℝ) else 0) * f q) = ∑' u : β, f (e u).1 := by
  rw [← tsum_subtype_eq_of_support_subset (s := {q : α | P q})
    (fun q hq ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, ite_eq_right_iff, one_ne_zero,
        imp_false, not_or, not_not] at hq
      exact hq.1)]
  refine (e.tsum_eq fun q : {q : α // P q} ↦ (if P q.1 then (1 : ℝ) else 0) * f q.1).symm.trans ?_
  refine tsum_congr fun u ↦ ?_
  simp [(e u).2]

private lemma summable_ite_prod {n : ℕ} {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    (ht0 : Summable fun p : Fin n → ℕ ↦ ∏ k, c (p k))
    (P : (Fin n → ℕ) → Prop) [DecidablePred P] :
    Summable fun p : Fin n → ℕ ↦ (if P p then (1 : ℝ) else 0) * ∏ k, c (p k) :=
  Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun k _ ↦ (hc_pos _).le))
    (fun p ↦ mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (hc_pos _).le)
      (by split_ifs <;> norm_num)) ht0

private lemma tsum_ite_add {n : ℕ} {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    (ht0 : Summable fun p : Fin n → ℕ ↦ ∏ k, c (p k))
    {f : (Fin n → ℕ) → ℝ} (hf : Summable f)
    (P : (Fin n → ℕ) → Prop) [DecidablePred P] :
    Summable (fun p : Fin n → ℕ ↦ f p + (if P p then (1 : ℝ) else 0) * ∏ k, c (p k)) ∧
      (∑' p : Fin n → ℕ, (f p + (if P p then (1 : ℝ) else 0) * ∏ k, c (p k))) =
        (∑' p, f p) + ∑' p, (if P p then (1 : ℝ) else 0) * ∏ k, c (p k) :=
  let hg := summable_ite_prod hc_pos ht0 P
  ⟨hf.add hg, hf.tsum_add hg⟩

private lemma tsum_c_pow {p : ℕ} {val : ℝ}
    (h : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * p)) val) :
    (∑' k : ℕ, (1 / ((k : ℝ) + 1) ^ 2) ^ p) = val := by
  rw [← h.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [div_pow, one_pow, ← pow_mul]

private lemma tsum_pair_fin_three {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc : Summable c)
    (hc2 : Summable fun k ↦ c k ^ 2) (a b : Fin 3) (hab : a ≠ b) :
    (∑' p : Fin 3 → ℕ, (if p a = p b then 1 else 0) * ∏ k : Fin 3, c (p k)) =
      (∑' k : ℕ, c k) * (∑' k : ℕ, c k ^ 2) := by
  classical
  rcases exists_perm_two a b hab (by decide) with ⟨σ, hσ0, hσ1⟩
  rw [tsum_pi_perm σ]
  have hperm (q : Fin 3 → ℕ) :
      (if q (σ.symm a) = q (σ.symm b) then (1 : ℝ) else 0) * ∏ k : Fin 3, c (q (σ.symm k)) =
        (if q 0 = q 1 then 1 else 0) * ∏ i : Fin 3, c (q i) := by
    rw [σ.symm_apply_eq.mpr hσ0.symm, σ.symm_apply_eq.mpr hσ1.symm,
      Equiv.prod_comp σ.symm (fun i ↦ c (q i))]
  simp_rw [hperm]
  let e : ℕ × ℕ ≃ {q : Fin 3 → ℕ // q 0 = q 1} :=
    { toFun := fun u ↦ ⟨![u.1, u.1, u.2], rfl⟩
      invFun := fun q ↦ (q.1 0, q.1 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by ext k; fin_cases k <;> [rfl; exact q.2; rfl] }
  rw [tsum_ite_subtype (fun q : Fin 3 → ℕ ↦ q 0 = q 1) _ e]
  have hq : (fun u : ℕ × ℕ ↦ ∏ i : Fin 3, c ((e u).1 i)) = fun u ↦ c u.1 ^ 2 * c u.2 := by
    funext u; rw [Fin.prod_univ_three]
    change c u.1 * c u.1 * c u.2 = c u.1 ^ 2 * c u.2
    ring
  rw [hq, ← hc2.tsum_mul_tsum hc
    (hc2.mul_of_nonneg hc (fun _ ↦ sq_nonneg _) (fun k ↦ (hc_pos k).le)), mul_comm]

private theorem integral_cube_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ^ 3 ∂jacobiThetaMeasure m =
      m ^ 3 * ((π ^ 2 / 6) ^ 3 + 3 * (π ^ 2 / 6) * (π ^ 4 / 90) + 2 * (π ^ 6 / 945)) := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (continuous_pow 3).aestronglyMeasurable,
    (canonical_exp_all_moments hm 3).2]
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hc_sum : Summable c := Real.hasSum_one_div_nat_add_one_sq.summable
  have hc2_sum : Summable fun k : ℕ ↦ c k ^ 2 :=
    Real.hasSum_one_div_nat_add_one_pow_four.summable.congr fun k ↦ by
      dsimp [c]; rw [div_pow, one_pow, ← pow_mul]
  have hpi := pow_tsum_eq_tsum_pi c (hc_sum.congr fun k ↦ (abs_of_pos (hc_pos k)).symm) 3
  have ht0_sum : Summable fun p : Fin 3 → ℕ ↦ ∏ k : Fin 3, c (p k) :=
    hpi.2.congr fun p ↦ abs_of_pos (Finset.prod_pos fun k _ ↦ hc_pos (p k))
  have s1 := tsum_ite_add hc_pos ht0_sum ht0_sum (fun p : Fin 3 → ℕ ↦ p 0 = p 1)
  have s2 := tsum_ite_add hc_pos ht0_sum s1.1 (fun p : Fin 3 → ℕ ↦ p 0 = p 2)
  have s3 := tsum_ite_add hc_pos ht0_sum s2.1 (fun p : Fin 3 → ℕ ↦ p 1 = p 2)
  have h4 := (summable_ite_prod hc_pos ht0_sum
    (fun p : Fin 3 → ℕ ↦ p 0 = p 1 ∧ p 1 = p 2)).mul_left 2
  have hterm :
      (fun p : Fin 3 → ℕ ↦
        (∫ ω : iidExpSpace, ∏ k : Fin 3, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹)) *
          ∏ k : Fin 3, (1 / ((p k : ℝ) + 1) ^ 2)) =
        fun p : Fin 3 → ℕ ↦
          m ^ 3 * (((((∏ k : Fin 3, c (p k)) +
            (if p 0 = p 1 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 2 then 1 else 0) * ∏ k, c (p k)) +
            (if p 1 = p 2 then 1 else 0) * ∏ k, c (p k)) +
            2 * ((if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0) * ∏ k, c (p k))) := by
    funext p
    rw [integral_prod_fin_three_iidExp hm p]
    dsimp [c]
    ring
  have hs_t012 :
      (∑' p : Fin 3 → ℕ, (if p 0 = p 1 ∧ p 1 = p 2 then (1 : ℝ) else 0) * ∏ k, c (p k)) =
        π ^ 6 / 945 := by
    let e : ℕ ≃ {p : Fin 3 → ℕ // p 0 = p 1 ∧ p 1 = p 2} :=
      { toFun := fun i ↦ ⟨![i, i, i], ⟨rfl, rfl⟩⟩
        invFun := fun p ↦ p.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          ext k; fin_cases k <;> [rfl; exact p.2.1; exact p.2.1.trans p.2.2] }
    rw [tsum_ite_subtype (fun p : Fin 3 → ℕ ↦ p 0 = p 1 ∧ p 1 = p 2) _ e]
    have hq : (fun i : ℕ ↦ ∏ k : Fin 3, c ((e i).1 k)) = fun i : ℕ ↦ c i ^ 3 := by
      funext i; rw [Fin.prod_univ_three]
      change c i * c i * c i = c i ^ 3
      ring
    rw [hq]; exact tsum_c_pow Real.hasSum_one_div_nat_add_one_pow_six
  have hp01 := tsum_pair_fin_three hc_pos hc_sum hc2_sum 0 1 (by decide)
  have hp02 := tsum_pair_fin_three hc_pos hc_sum hc2_sum 0 2 (by decide)
  have hp12 := tsum_pair_fin_three hc_pos hc_sum hc2_sum 1 2 (by decide)
  have ht0 := hpi.1.symm
  have hc1_val : (∑' k : ℕ, c k) = π ^ 2 / 6 := Real.tsum_one_div_nat_add_one_sq
  have hc2_val : (∑' k : ℕ, c k ^ 2) = π ^ 4 / 90 :=
    tsum_c_pow Real.hasSum_one_div_nat_add_one_pow_four
  rw [hterm, tsum_mul_left, s3.1.tsum_add h4, s3.2, s2.2, s1.2, tsum_mul_left,
    ht0, hp01, hp02, hp12, hs_t012, hc1_val, hc2_val]
  ring

/-- **Third central moment (Corollary, line 201)**:
`∫ x, (x - m * π ^ 2 / 6) ^ 3 ∂jacobiThetaMeasure m = 2 * m ^ 3 * π ^ 6 / 945` for `0 < m`. -/
theorem integral_sub_mean_cube_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, (x - m * π ^ 2 / 6) ^ 3 ∂jacobiThetaMeasure m = 2 * m ^ 3 * π ^ 6 / 945 := by
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  set μ := m * π ^ 2 / 6
  have h1 : Integrable (fun x : ℝ ↦ 3 * μ ^ 2 * x) (jacobiThetaMeasure m) :=
    ((integrable_pow_jacobiThetaMeasure hm 1).congr (ae_of_all _ fun x ↦ pow_one x)).const_mul _
  have h2 := (integrable_pow_jacobiThetaMeasure hm 2).const_mul (3 * μ)
  have h3 := integrable_pow_jacobiThetaMeasure hm 3
  have h32 : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * μ * x ^ 2) (jacobiThetaMeasure m) := h3.sub h2
  have h321 : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * μ * x ^ 2 + 3 * μ ^ 2 * x)
      (jacobiThetaMeasure m) := h32.add h1
  have hexp :
      (fun x : ℝ ↦ (x - μ) ^ 3) =
        fun x : ℝ ↦ (x ^ 3 - 3 * μ * x ^ 2 + 3 * μ ^ 2 * x) - μ ^ 3 := by
    funext x; ring
  rw [hexp, integral_sub h321 (integrable_const _),
    integral_add h32 h1, integral_sub h3 h2,
    integral_const_mul, integral_const_mul, integral_const,
    integral_cube_jacobiThetaMeasure hm, integral_sq_jacobiThetaMeasure hm,
    integral_id_jacobiThetaMeasure hm]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp [μ]
  ring

/-- **Skewness (Corollary, line 201)**:
`(∫ x, (x - μ) ^ 3 ∂η) / (Var[id; η]) ^ (3 / 2 : ℝ) = 4 * √10 / 7` for `0 < m`. -/
theorem skewness_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    (∫ x : ℝ, (x - m * π ^ 2 / 6) ^ 3 ∂jacobiThetaMeasure m) /
      (Var[id; jacobiThetaMeasure m]) ^ (3 / 2 : ℝ) = 4 * √10 / 7 := by
  rw [integral_sub_mean_cube_jacobiThetaMeasure hm, variance_id_jacobiThetaMeasure hm]
  have hv_pos : 0 < m ^ 2 * (π ^ 4 / 90) := by positivity
  have hpow : (m ^ 2 * (π ^ 4 / 90)) ^ (3 / 2 : ℝ) = m ^ 3 * π ^ 6 / (90 * √90) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsqrt : √(m ^ 2 * (π ^ 4 / 90)) = m * π ^ 2 / √90 := by
      rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, Real.sqrt_div (by positivity),
        show π ^ 4 = (π ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg π), mul_div_assoc]
    rw [hsqrt]
    ring
  have h90 : √90 = 3 * √10 := by
    rw [show (90 : ℝ) = 3 ^ 2 * 10 by norm_num, Real.sqrt_mul (sq_nonneg 3),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hpow, h90]
  field_simp [hm.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

private lemma tsum_pair_fin_four {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc : Summable c)
    (hc2 : Summable fun k ↦ c k ^ 2) (a b : Fin 4) (hab : a ≠ b) :
    (∑' p : Fin 4 → ℕ, (if p a = p b then 1 else 0) * ∏ k : Fin 4, c (p k)) =
      (∑' k : ℕ, c k) ^ 2 * (∑' k : ℕ, c k ^ 2) := by
  classical
  rcases exists_perm_two a b hab (by decide) with ⟨σ, hσ0, hσ1⟩
  rw [tsum_pi_perm σ]
  have hperm (q : Fin 4 → ℕ) :
      (if q (σ.symm a) = q (σ.symm b) then (1 : ℝ) else 0) * ∏ k : Fin 4, c (q (σ.symm k)) =
        (if q 0 = q 1 then 1 else 0) * ∏ i : Fin 4, c (q i) := by
    rw [σ.symm_apply_eq.mpr hσ0.symm, σ.symm_apply_eq.mpr hσ1.symm,
      Equiv.prod_comp σ.symm (fun i ↦ c (q i))]
  simp_rw [hperm]
  let e : (ℕ × ℕ) × ℕ ≃ {q : Fin 4 → ℕ // q 0 = q 1} :=
    { toFun := fun u ↦ ⟨![u.1.1, u.1.1, u.1.2, u.2], rfl⟩
      invFun := fun q ↦ ((q.1 0, q.1 2), q.1 3)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by ext k; fin_cases k <;> [rfl; exact q.2; rfl; rfl] }
  rw [tsum_ite_subtype (fun q : Fin 4 → ℕ ↦ q 0 = q 1) _ e]
  have hq :
      (fun u : (ℕ × ℕ) × ℕ ↦ ∏ i : Fin 4, c ((e u).1 i)) =
        fun u ↦ (c u.1.1 ^ 2 * c u.1.2) * c u.2 := by
    funext u; rw [Fin.prod_univ_four]
    change c u.1.1 * c u.1.1 * c u.1.2 * c u.2 = (c u.1.1 ^ 2 * c u.1.2) * c u.2
    ring
  have hs12 : Summable fun v : ℕ × ℕ ↦ c v.1 ^ 2 * c v.2 :=
    hc2.mul_of_nonneg hc (fun _ ↦ sq_nonneg _) (fun k ↦ (hc_pos k).le)
  have hs123 : Summable fun u : (ℕ × ℕ) × ℕ ↦ (c u.1.1 ^ 2 * c u.1.2) * c u.2 :=
    hs12.mul_of_nonneg hc (fun v ↦ mul_nonneg (sq_nonneg _) (hc_pos v.2).le)
      (fun k ↦ (hc_pos k).le)
  rw [hq, ← hs12.tsum_mul_tsum hc hs123, ← hc2.tsum_mul_tsum hc hs12]
  ring

private lemma tsum_double_pair_fin_four {c : ℕ → ℝ}
    (hc2 : Summable fun k ↦ c k ^ 2) {a b d e : Fin 4}
    (hinj : Function.Injective ![a, b, d, e]) :
    (∑' p : Fin 4 → ℕ, (if p a = p b ∧ p d = p e then 1 else 0) * ∏ k : Fin 4, c (p k)) =
      (∑' k : ℕ, c k ^ 2) ^ 2 := by
  classical
  let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![a, b, d, e] (Finite.injective_iff_bijective.mp hinj)
  rw [tsum_pi_perm σ]
  have hperm (q : Fin 4 → ℕ) :
      (if q (σ.symm a) = q (σ.symm b) ∧ q (σ.symm d) = q (σ.symm e) then (1 : ℝ) else 0) *
          ∏ k : Fin 4, c (q (σ.symm k)) =
        (if q 0 = q 1 ∧ q 2 = q 3 then 1 else 0) * ∏ i : Fin 4, c (q i) := by
    rw [σ.symm_apply_eq.mpr (show a = σ 0 from rfl),
      σ.symm_apply_eq.mpr (show b = σ 1 from rfl),
      σ.symm_apply_eq.mpr (show d = σ 2 from rfl),
      σ.symm_apply_eq.mpr (show e = σ 3 from rfl),
      Equiv.prod_comp σ.symm (fun i ↦ c (q i))]
  simp_rw [hperm]
  let e_sub : ℕ × ℕ ≃ {q : Fin 4 → ℕ // q 0 = q 1 ∧ q 2 = q 3} :=
    { toFun := fun u ↦ ⟨![u.1, u.1, u.2, u.2], ⟨rfl, rfl⟩⟩
      invFun := fun q ↦ (q.1 0, q.1 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by ext k; fin_cases k <;> [rfl; exact q.2.1; rfl; exact q.2.2] }
  rw [tsum_ite_subtype (fun q : Fin 4 → ℕ ↦ q 0 = q 1 ∧ q 2 = q 3) _ e_sub]
  have hq : (fun u : ℕ × ℕ ↦ ∏ i : Fin 4, c ((e_sub u).1 i)) = fun u ↦ c u.1 ^ 2 * c u.2 ^ 2 := by
    funext u; rw [Fin.prod_univ_four]
    change c u.1 * c u.1 * c u.2 * c u.2 = c u.1 ^ 2 * c u.2 ^ 2
    ring
  rw [hq, ← hc2.tsum_mul_tsum hc2
    (hc2.mul_of_nonneg hc2 (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)), sq]

private lemma tsum_triple_fin_four {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc : Summable c)
    (hc3 : Summable fun k ↦ c k ^ 3) {a b d e : Fin 4}
    (hinj : Function.Injective ![a, b, d, e]) :
    (∑' p : Fin 4 → ℕ, (if p a = p b ∧ p b = p d then 1 else 0) * ∏ k : Fin 4, c (p k)) =
      (∑' k : ℕ, c k) * (∑' k : ℕ, c k ^ 3) := by
  classical
  let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![a, b, d, e] (Finite.injective_iff_bijective.mp hinj)
  rw [tsum_pi_perm σ]
  have hperm (q : Fin 4 → ℕ) :
      (if q (σ.symm a) = q (σ.symm b) ∧ q (σ.symm b) = q (σ.symm d) then (1 : ℝ) else 0) *
          ∏ k : Fin 4, c (q (σ.symm k)) =
        (if q 0 = q 1 ∧ q 1 = q 2 then 1 else 0) * ∏ i : Fin 4, c (q i) := by
    rw [σ.symm_apply_eq.mpr (show a = σ 0 from rfl),
      σ.symm_apply_eq.mpr (show b = σ 1 from rfl),
      σ.symm_apply_eq.mpr (show d = σ 2 from rfl),
      Equiv.prod_comp σ.symm (fun i ↦ c (q i))]
  simp_rw [hperm]
  let e_sub : ℕ × ℕ ≃ {q : Fin 4 → ℕ // q 0 = q 1 ∧ q 1 = q 2} :=
    { toFun := fun u ↦ ⟨![u.1, u.1, u.1, u.2], ⟨rfl, rfl⟩⟩
      invFun := fun q ↦ (q.1 0, q.1 3)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        ext k; fin_cases k <;> [rfl; exact q.2.1; exact q.2.1.trans q.2.2; rfl] }
  rw [tsum_ite_subtype (fun q : Fin 4 → ℕ ↦ q 0 = q 1 ∧ q 1 = q 2) _ e_sub]
  have hq : (fun u : ℕ × ℕ ↦ ∏ i : Fin 4, c ((e_sub u).1 i)) = fun u ↦ c u.1 ^ 3 * c u.2 := by
    funext u; rw [Fin.prod_univ_four]
    change c u.1 * c u.1 * c u.1 * c u.2 = c u.1 ^ 3 * c u.2
    ring
  rw [hq, ← hc3.tsum_mul_tsum hc
    (hc3.mul_of_nonneg hc (fun k ↦ pow_nonneg (hc_pos k).le 3) (fun k ↦ (hc_pos k).le)), mul_comm]

private lemma tsum_quad_fin_four (c : ℕ → ℝ) :
    (∑' p : Fin 4 → ℕ,
      (if p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3 then (1 : ℝ) else 0) * ∏ k : Fin 4, c (p k)) =
      ∑' k : ℕ, c k ^ 4 := by
  classical
  let e_sub : ℕ ≃ {q : Fin 4 → ℕ // q 0 = q 1 ∧ q 1 = q 2 ∧ q 2 = q 3} :=
    { toFun := fun i ↦ ⟨![i, i, i, i], ⟨rfl, rfl, rfl⟩⟩
      invFun := fun q ↦ q.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        ext k; fin_cases k <;>
          [rfl; exact q.2.1; exact q.2.1.trans q.2.2.1; exact q.2.1.trans (q.2.2.1.trans q.2.2.2)] }
  rw [tsum_ite_subtype (fun q : Fin 4 → ℕ ↦ q 0 = q 1 ∧ q 1 = q 2 ∧ q 2 = q 3) _ e_sub]
  refine tsum_congr fun i ↦ ?_
  rw [Fin.prod_univ_four]
  change c i * c i * c i * c i = c i ^ 4
  ring

/-- **Fourth raw moment**: `∫ x, x ^ 4 ∂jacobiThetaMeasure m = 127 * m ^ 4 * π ^ 8 / 25200`
for `0 < m`. -/
theorem integral_pow_four_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, x ^ 4 ∂jacobiThetaMeasure m = 127 * m ^ 4 * π ^ 8 / 25200 := by
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (continuous_pow 4).aestronglyMeasurable,
    (canonical_exp_all_moments hm 4).2]
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hc_sum : Summable c := Real.hasSum_one_div_nat_add_one_sq.summable
  have hc2_sum : Summable fun k : ℕ ↦ c k ^ 2 :=
    Real.hasSum_one_div_nat_add_one_pow_four.summable.congr fun k ↦ by
      dsimp [c]; rw [div_pow, one_pow, ← pow_mul]
  have hc3_sum : Summable fun k : ℕ ↦ c k ^ 3 :=
    Real.hasSum_one_div_nat_add_one_pow_six.summable.congr fun k ↦ by
      dsimp [c]; rw [div_pow, one_pow, ← pow_mul]
  have hpi := pow_tsum_eq_tsum_pi c (hc_sum.congr fun k ↦ (abs_of_pos (hc_pos k)).symm) 4
  have ht0_sum : Summable fun p : Fin 4 → ℕ ↦ ∏ k : Fin 4, c (p k) :=
    hpi.2.congr fun p ↦ abs_of_pos (Finset.prod_pos fun k _ ↦ hc_pos (p k))
  have p1 := tsum_ite_add hc_pos ht0_sum ht0_sum (fun p : Fin 4 → ℕ ↦ p 0 = p 1)
  have p2 := tsum_ite_add hc_pos ht0_sum p1.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 2)
  have p3 := tsum_ite_add hc_pos ht0_sum p2.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 3)
  have p4 := tsum_ite_add hc_pos ht0_sum p3.1 (fun p : Fin 4 → ℕ ↦ p 1 = p 2)
  have p5 := tsum_ite_add hc_pos ht0_sum p4.1 (fun p : Fin 4 → ℕ ↦ p 1 = p 3)
  have p6 := tsum_ite_add hc_pos ht0_sum p5.1 (fun p : Fin 4 → ℕ ↦ p 2 = p 3)
  have d1 := tsum_ite_add hc_pos ht0_sum p6.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 1 ∧ p 2 = p 3)
  have d2 := tsum_ite_add hc_pos ht0_sum d1.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 2 ∧ p 1 = p 3)
  have d3 := tsum_ite_add hc_pos ht0_sum d2.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 3 ∧ p 1 = p 2)
  have tr0 : Summable fun _ : Fin 4 → ℕ ↦ (0 : ℝ) := summable_zero
  have tr1 := tsum_ite_add hc_pos ht0_sum tr0 (fun p : Fin 4 → ℕ ↦ p 0 = p 1 ∧ p 1 = p 2)
  have tr2 := tsum_ite_add hc_pos ht0_sum tr1.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 1 ∧ p 1 = p 3)
  have tr3 := tsum_ite_add hc_pos ht0_sum tr2.1 (fun p : Fin 4 → ℕ ↦ p 0 = p 2 ∧ p 2 = p 3)
  have tr4 := tsum_ite_add hc_pos ht0_sum tr3.1 (fun p : Fin 4 → ℕ ↦ p 1 = p 2 ∧ p 2 = p 3)
  have hq := (summable_ite_prod hc_pos ht0_sum
    (fun p : Fin 4 → ℕ ↦ p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3)).mul_left 6
  have hterm :
      (fun p : Fin 4 → ℕ ↦
        (∫ ω : iidExpSpace, ∏ k : Fin 4, iidExpCoord (p k) ω ∂(iidExpMeasure m⁻¹)) *
          ∏ k : Fin 4, (1 / ((p k : ℝ) + 1) ^ 2)) =
        fun p : Fin 4 → ℕ ↦
          m ^ 4 * ((((((((((∏ k : Fin 4, c (p k)) +
            (if p 0 = p 1 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 2 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            (if p 1 = p 2 then 1 else 0) * ∏ k, c (p k)) +
            (if p 1 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            (if p 2 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 1 ∧ p 2 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 2 ∧ p 1 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            (if p 0 = p 3 ∧ p 1 = p 2 then 1 else 0) * ∏ k, c (p k) +
            2 * ((((0 + (if p 0 = p 1 ∧ p 1 = p 2 then 1 else 0) * ∏ k, c (p k)) +
              (if p 0 = p 1 ∧ p 1 = p 3 then 1 else 0) * ∏ k, c (p k)) +
              (if p 0 = p 2 ∧ p 2 = p 3 then 1 else 0) * ∏ k, c (p k)) +
              (if p 1 = p 2 ∧ p 2 = p 3 then 1 else 0) * ∏ k, c (p k)) +
            6 * ((if p 0 = p 1 ∧ p 1 = p 2 ∧ p 2 = p 3 then 1 else 0) * ∏ k, c (p k))) := by
    funext p
    rw [integral_prod_fin_four_iidExp hm p]
    dsimp [c]
    ring
  have hp01 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 0 1 (by decide)
  have hp02 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 0 2 (by decide)
  have hp03 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 0 3 (by decide)
  have hp12 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 1 2 (by decide)
  have hp13 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 1 3 (by decide)
  have hp23 := tsum_pair_fin_four hc_pos hc_sum hc2_sum 2 3 (by decide)
  have hd0123 := tsum_double_pair_fin_four hc2_sum
    (by decide : Function.Injective ![(0 : Fin 4), 1, 2, 3])
  have hd0213 := tsum_double_pair_fin_four hc2_sum
    (by decide : Function.Injective ![(0 : Fin 4), 2, 1, 3])
  have hd0312 := tsum_double_pair_fin_four hc2_sum
    (by decide : Function.Injective ![(0 : Fin 4), 3, 1, 2])
  have htr012 := tsum_triple_fin_four hc_pos hc_sum hc3_sum
    (by decide : Function.Injective ![(0 : Fin 4), 1, 2, 3])
  have htr013 := tsum_triple_fin_four hc_pos hc_sum hc3_sum
    (by decide : Function.Injective ![(0 : Fin 4), 1, 3, 2])
  have htr023 := tsum_triple_fin_four hc_pos hc_sum hc3_sum
    (by decide : Function.Injective ![(0 : Fin 4), 2, 3, 1])
  have htr123 := tsum_triple_fin_four hc_pos hc_sum hc3_sum
    (by decide : Function.Injective ![(1 : Fin 4), 2, 3, 0])
  have hquad := tsum_quad_fin_four c
  have ht0 := hpi.1.symm
  have hc1_val : (∑' k : ℕ, c k) = π ^ 2 / 6 := Real.tsum_one_div_nat_add_one_sq
  have hc2_val : (∑' k : ℕ, c k ^ 2) = π ^ 4 / 90 :=
    tsum_c_pow Real.hasSum_one_div_nat_add_one_pow_four
  have hc3_val : (∑' k : ℕ, c k ^ 3) = π ^ 6 / 945 :=
    tsum_c_pow Real.hasSum_one_div_nat_add_one_pow_six
  have hc4_val : (∑' k : ℕ, c k ^ 4) = π ^ 8 / 9450 :=
    tsum_c_pow Real.hasSum_one_div_nat_add_one_pow_eight
  rw [hterm, tsum_mul_left, (d3.1.add (tr4.1.mul_left 2)).tsum_add hq,
    d3.1.tsum_add (tr4.1.mul_left 2), d3.2, d2.2, d1.2, p6.2, p5.2, p4.2, p3.2, p2.2, p1.2,
    tsum_mul_left, tr4.2, tr3.2, tr2.2, tr1.2, tsum_zero, tsum_mul_left,
    ht0, hp01, hp02, hp03, hp12, hp13, hp23, hd0123, hd0213, hd0312,
    htr012, htr013, htr023, htr123, hquad, hc1_val, hc2_val, hc3_val, hc4_val]
  ring

/-- **Fourth central moment (Corollary, line 201)**:
`∫ x, (x - m * π ^ 2 / 6) ^ 4 ∂jacobiThetaMeasure m = 19 * m ^ 4 * π ^ 8 / 18900` for `0 < m`. -/
theorem integral_sub_mean_pow_four_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    ∫ x : ℝ, (x - m * π ^ 2 / 6) ^ 4 ∂jacobiThetaMeasure m = 19 * m ^ 4 * π ^ 8 / 18900 := by
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) :=
    isProbabilityMeasure_jacobiThetaMeasure hm
  set μ := m * π ^ 2 / 6
  have h1 : Integrable (fun x : ℝ ↦ 4 * μ ^ 3 * x) (jacobiThetaMeasure m) :=
    ((integrable_pow_jacobiThetaMeasure hm 1).congr (ae_of_all _ fun x ↦ pow_one x)).const_mul _
  have h2 := (integrable_pow_jacobiThetaMeasure hm 2).const_mul (6 * μ ^ 2)
  have h3 := (integrable_pow_jacobiThetaMeasure hm 3).const_mul (4 * μ)
  have h4 := integrable_pow_jacobiThetaMeasure hm 4
  have h43 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * μ * x ^ 3) (jacobiThetaMeasure m) := h4.sub h3
  have h432 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * μ * x ^ 3 + 6 * μ ^ 2 * x ^ 2)
      (jacobiThetaMeasure m) := h43.add h2
  have h4321 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * μ * x ^ 3 + 6 * μ ^ 2 * x ^ 2 - 4 * μ ^ 3 * x)
      (jacobiThetaMeasure m) := h432.sub h1
  have hexp :
      (fun x : ℝ ↦ (x - μ) ^ 4) =
        fun x : ℝ ↦ (x ^ 4 - 4 * μ * x ^ 3 + 6 * μ ^ 2 * x ^ 2 - 4 * μ ^ 3 * x) + μ ^ 4 := by
    funext x; ring
  rw [hexp, integral_add h4321 (integrable_const _),
    integral_sub h432 h1, integral_add h43 h2, integral_sub h4 h3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    integral_pow_four_jacobiThetaMeasure hm, integral_cube_jacobiThetaMeasure hm,
    integral_sq_jacobiThetaMeasure hm, integral_id_jacobiThetaMeasure hm]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp [μ]
  ring

/-- **Kurtosis (Corollary, line 201)**:
`(∫ x, (x - μ) ^ 4 ∂jacobiThetaMeasure m) / (Var[id; jacobiThetaMeasure m]) ^ 2 = 57 / 7`
for `0 < m` and `μ = m * π ^ 2 / 6`. -/
theorem kurtosis_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    (∫ x : ℝ, (x - m * π ^ 2 / 6) ^ 4 ∂jacobiThetaMeasure m) /
      (Var[id; jacobiThetaMeasure m]) ^ 2 = 57 / 7 := by
  rw [integral_sub_mean_pow_four_jacobiThetaMeasure hm, variance_id_jacobiThetaMeasure hm]
  field_simp [hm.ne', Real.pi_pos.ne']
  ring

/-- **Excess kurtosis (Corollary, line 201)**:
`(∫ x, (x - μ) ^ 4 ∂jacobiThetaMeasure m) / (Var[id; jacobiThetaMeasure m]) ^ 2 - 3 = 36 / 7`
for `0 < m` and `μ = m * π ^ 2 / 6`. -/
theorem excessKurtosis_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) :
    (∫ x : ℝ, (x - m * π ^ 2 / 6) ^ 4 ∂jacobiThetaMeasure m) /
      (Var[id; jacobiThetaMeasure m]) ^ 2 - 3 = 36 / 7 := by
  rw [kurtosis_jacobiThetaMeasure hm]
  norm_num

end MomentsAndStatistics

end ProbabilityTheory

end Papers.arxiv_2111_05336

end
