module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2111_06386.AwgnPairwiseBound
public import Papers.arxiv_2111_06386.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Differential
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Shannon AWGN Channel Coding Theorem: Weak Converse

Proves `awgn_shannon_converse`, the Fano + data-processing + Gaussian-KL-projection +
Jensen-concavity weak converse for stochastic block codes over an additive white Gaussian noise
(AWGN) channel, together with the blocklength-`n` AWGN mutual information upper bound using
`InformationTheory.awgnKernel`.

## Source correspondence

In `main.tex`:
- Section `sec:opparam`, Remark after `def:cap` (lines 552–557): `awgn_shannon_converse`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2111_06386

/-- Composition of `InformationTheory.awgnKernel (Fin n) ρDec.toNNReal` with input law `μ_X`
equals convolution with `iidGaussian n ρDec`. -/
theorem awgnKernel_comp_eq_conv (n : ℕ) (ρDec : ℝ) (μ_X : Measure (Fin n → ℝ)) :
    (InformationTheory.awgnKernel (Fin n) ρDec.toNNReal) ∘ₘ μ_X = μ_X ∗ iidGaussian n ρDec := by
  ext s hs
  rw [Measure.bind_apply hs (InformationTheory.awgnKernel (Fin n) ρDec.toNNReal).aemeasurable,
    Measure.conv, Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun x ↦ ?_
  have h1 (i : Fin n) : gaussianReal (x i) ρDec.toNNReal =
      (gaussianReal 0 ρDec.toNNReal).map (x i + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  change (Measure.pi fun i : Fin n ↦ gaussianReal (x i) ρDec.toNNReal) s = _
  simp_rw [h1]
  rw [← Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable, ← iidGaussian_def]
  change (Measure.map (x + ·) (iidGaussian n ρDec)) s = _
  rw [Measure.map_apply (measurable_const_add x) hs]
  rfl

/-- Multi-letter AWGN mutual information upper bound via product Gaussian KL projection and Jensen
concavity. -/
theorem channelMutualInfo_awgnKernel_le {n : ℕ} (hn : 1 ≤ n) {ρDec : ℝ} (hρDec : 0 < ρDec)
    (μ_X : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ_X]
    (hsq : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) μ_X) :
    channelMutualInfo μ_X (InformationTheory.awgnKernel (Fin n) ρDec.toNNReal) ≠ ∞ ∧
      (channelMutualInfo μ_X (InformationTheory.awgnKernel (Fin n) ρDec.toNNReal)).toReal ≤
        (n : ℝ) *
          awgnChannelCapacity ((1 / (n : ℝ)) * ∑ i : Fin n, ∫ x, (x i) ^ 2 ∂μ_X) ρDec := by
  let κ := InformationTheory.awgnKernel (Fin n) ρDec.toNNReal
  let E : Fin n → ℝ := fun i ↦ ∫ x, (x i) ^ 2 ∂μ_X
  have hE_nn (i : Fin n) : 0 ≤ E i := integral_nonneg fun _ ↦ sq_nonneg _
  have hEρ_pos (i : Fin n) : 0 < ρDec + E i := by linarith [hE_nn i]
  have hv1 : ρDec.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hρDec).ne'
  let v2 : Fin n → ℝ≥0 := fun i ↦ (ρDec + E i).toNNReal
  have hv2 (i : Fin n) : v2 i ≠ 0 := (Real.toNNReal_pos.mpr (hEρ_pos i)).ne'
  let ν : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ gaussianReal 0 (v2 i)
  have hdual := channelMutualInfo_le_lintegral_klDiv μ_X κ ν
  let f : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦
    2⁻¹ * (Real.log ((ρDec + E i) / ρDec) + (ρDec + (x i) ^ 2) / (ρDec + E i) - 1)
  have hkl_eq : ∀ x : Fin n → ℝ, klDiv (κ x) ν = ENNReal.ofReal (∑ i : Fin n, f x i) := by
    intro x
    dsimp only [κ, ν]
    change klDiv (Measure.pi fun i ↦ gaussianReal (x i) ρDec.toNNReal)
      (Measure.pi fun i ↦ gaussianReal ((0 : Fin n → ℝ) i) (v2 i)) = _
    rw [klDiv_pi_gaussianReal x 0 (fun _ ↦ hv1) hv2, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f, v2, Real.coe_toNNReal _ hρDec.le, Real.coe_toNNReal _ (hEρ_pos i).le]
  have hf_nn : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, f x i := fun x ↦ by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos (hEρ_pos i) hρDec)
    rw [inv_div] at hlog
    have hsum : 1 - ρDec / (ρDec + E i) + (ρDec + (x i) ^ 2) / (ρDec + E i) - 1 =
        (x i) ^ 2 / (ρDec + E i) := by
      field_simp [(hEρ_pos i).ne']; ring
    have hnonneg : 0 ≤ (x i) ^ 2 / (ρDec + E i) := div_nonneg (sq_nonneg _) (hEρ_pos i).le
    dsimp [f]; linarith
  have hf_int_i : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ f x i) μ_X := fun i ↦ by
    dsimp [f]
    exact (((integrable_const _).add
      (((integrable_const ρDec).add (hsq i)).div_const (ρDec + E i))).sub
      (integrable_const 1)).const_mul 2⁻¹
  have hf_int : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, f x i) μ_X :=
    integrable_finsetSum Finset.univ fun i _ ↦ hf_int_i i
  have hf_integral_i : ∀ i : Fin n, ∫ x : Fin n → ℝ, f x i ∂μ_X = awgnChannelCapacity (E i) ρDec :=
    fun i ↦ by
      dsimp [f]
      rw [integral_const_mul,
        integral_sub
          (f := fun x : Fin n → ℝ ↦
            Real.log ((ρDec + E i) / ρDec) + (ρDec + (x i) ^ 2) / (ρDec + E i))
          (g := fun _ : Fin n → ℝ ↦ (1 : ℝ))
          ((integrable_const _).add (((integrable_const ρDec).add (hsq i)).div_const _))
          (integrable_const 1),
        integral_add (f := fun _ : Fin n → ℝ ↦ Real.log ((ρDec + E i) / ρDec))
          (g := fun x : Fin n → ℝ ↦ (ρDec + (x i) ^ 2) / (ρDec + E i))
          (integrable_const _) (((integrable_const ρDec).add (hsq i)).div_const _),
        integral_div,
        integral_add (f := fun _ : Fin n → ℝ ↦ ρDec) (g := fun x : Fin n → ℝ ↦ (x i) ^ 2)
          (integrable_const ρDec) (hsq i),
        integral_const, integral_const, integral_const,
        probReal_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul, one_mul, one_mul, one_mul]
      have hquot : (ρDec + E i) / (ρDec + E i) = 1 := div_self (hEρ_pos i).ne'
      have hdiv_eq : (ρDec + E i) / ρDec = 1 + E i / ρDec := by field_simp [hρDec.ne']
      change 2⁻¹ * (Real.log ((ρDec + E i) / ρDec) + (ρDec + E i) / (ρDec + E i) - 1) = _
      rw [hquot, hdiv_eq, awgnChannelCapacity_def]; ring
  have hf_integral :
      ∫ x : Fin n → ℝ, (∑ i : Fin n, f x i) ∂μ_X = ∑ i : Fin n, awgnChannelCapacity (E i) ρDec := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hf_int_i i]
    exact Finset.sum_congr rfl fun i _ ↦ hf_integral_i i
  simp_rw [hkl_eq] at hdual
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_integral] at hdual
  have hsum_nn : 0 ≤ ∑ i : Fin n, awgnChannelCapacity (E i) ρDec :=
    Finset.sum_nonneg fun i _ ↦ awgnChannelCapacity_nonneg (hE_nn i) hρDec
  refine ⟨ne_of_lt (lt_of_le_of_lt hdual ENNReal.ofReal_lt_top), ?_⟩
  have htr_le : (channelMutualInfo μ_X κ).toReal ≤ ∑ i : Fin n, awgnChannelCapacity (E i) ρDec :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdual).trans_eq (ENNReal.toReal_ofReal hsum_nn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hjensen := (concaveOn_awgnChannelCapacity hρDec).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (p := E) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne'])
    (fun i _ ↦ hE_nn i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  calc (channelMutualInfo μ_X κ).toReal
      ≤ ∑ i : Fin n, awgnChannelCapacity (E i) ρDec := htr_le
    _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, awgnChannelCapacity (E i) ρDec) := by
        field_simp [hn_pos.ne']
    _ ≤ (n : ℝ) * awgnChannelCapacity ((1 / (n : ℝ)) * ∑ i : Fin n, E i) ρDec := by
        rw [one_div]; exact mul_le_mul_of_nonneg_left hjensen hn_pos.le

/-- Non-asymptotic Fano + AWGN capacity bound for any square-integrable stochastic block code. -/
theorem nonasymp_fano_awgn_bound {n : ℕ} (hn : 1 ≤ n) {ρDec : ℝ} (hρDec : 0 < ρDec)
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M] [Nonempty M]
    (H : StochasticCode M n)
    (hint : ∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) (H.encoder m)) :
    (1 - codeErrorProb H ρDec) * codeRate H ≤
      awgnChannelCapacity (codePower H) ρDec + Real.log 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_nn : 0 ≤ codePower H := by
    obtain ⟨m₀⟩ := ‹Nonempty M›
    have hcw : 0 ≤ codewordPower H m₀ := by
      rw [codewordPower_def]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hn_pos.le
    exact hcw.trans (codewordPower_le_codePower H m₀)
  rcases Nat.lt_or_ge (Fintype.card M) 2 with hcard1 | hcard2
  · have hcard_eq1 : Fintype.card M = 1 := by have := Fintype.card_pos (α := M); omega
    rw [codeRate_def, hcard_eq1, Nat.cast_one, Real.log_one, zero_div, mul_zero]
    linarith [awgnChannelCapacity_nonneg hpow_nn hρDec,
      div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hn_pos.le]
  · let u : PMF M := PMF.uniformFintype M
    let μ_M : Measure M := u.toMeasure
    let κ_enc : Kernel M (Fin n → ℝ) := Kernel.mk H.encoder Measurable.of_discrete
    have _ : IsMarkovKernel κ_enc := ⟨fun m ↦ H.isProbabilityMeasure_encoder m⟩
    let μ_X : Measure (Fin n → ℝ) := κ_enc ∘ₘ μ_M
    let κ_ch : Kernel (Fin n → ℝ) (Fin n → ℝ) := InformationTheory.awgnKernel (Fin n) ρDec.toNNReal
    let κ_lift : Kernel (M × (Fin n → ℝ)) (Fin n → ℝ) :=
      κ_ch.comap Prod.snd (@measurable_snd M (Fin n → ℝ) _ _)
    let ρ_UX_Y : Measure ((M × (Fin n → ℝ)) × (Fin n → ℝ)) := (μ_M ⊗ₘ κ_enc) ⊗ₘ κ_lift
    let ρ_UY : Measure (M × (Fin n → ℝ)) := ρ_UX_Y.map (Prod.map Prod.fst id)
    have hρ_UY_eq : ρ_UY = μ_M ⊗ₘ (κ_ch ∘ₖ κ_enc) := by
      ext s hs
      dsimp [ρ_UY, ρ_UX_Y]
      have hf_meas : Measurable (fun a : M × (Fin n → ℝ) ↦
          κ_lift a (Prod.mk a ⁻¹' (Prod.map Prod.fst id ⁻¹' s))) :=
        Kernel.measurable_kernel_prodMk_left (hs.preimage (measurable_fst.prodMap measurable_id))
      rw [Measure.map_apply (measurable_fst.prodMap measurable_id) hs,
        Measure.compProd_apply (hs.preimage (measurable_fst.prodMap measurable_id)),
        Measure.compProd_apply hs, Measure.lintegral_compProd hf_meas]
      refine lintegral_congr fun m ↦ ?_
      rw [Kernel.comp_apply' κ_ch κ_enc m (measurable_prodMk_left hs)]
      rfl
    have hρ_UY_fst : ρ_UY.fst = μ_M := by rw [hρ_UY_eq, Measure.fst_compProd]
    have hrow : ∀ m : M, (κ_ch ∘ₖ κ_enc) m = (H.encoder m) ∗ iidGaussian n ρDec := fun m ↦ by
      ext s hs
      rw [Kernel.comp_apply' _ _ _ hs, ← Measure.bind_apply hs κ_ch.aemeasurable]
      exact congrFun (congrArg DFunLike.coe (awgnKernel_comp_eq_conv n ρDec (H.encoder m))) s
    have herr_eq : ρ_UY.real {p : M × (Fin n → ℝ) | H.decoder p.2 ≠ Sum.inl p.1} =
        codeErrorProb H ρDec := by
      have hmeas_err : MeasurableSet {p : M × (Fin n → ℝ) | H.decoder p.2 ≠ Sum.inl p.1} := by
        have heq : {p : M × (Fin n → ℝ) | H.decoder p.2 ≠ Sum.inl p.1} =
            ⋃ m : M, ({m} : Set M) ×ˢ (H.decoder ⁻¹' (Sum.inl '' ({m} : Set M)))ᶜ := by
          ext ⟨m, y⟩; simp [eq_comm]
        rw [heq]
        exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod
          (H.measurable_decoder (MeasurableSet.inl_image (measurableSet_singleton m))).compl
      rw [Measure.real, hρ_UY_eq, Measure.compProd_apply hmeas_err,
        lintegral_fintype, ENNReal.toReal_sum fun m _ ↦
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [codeErrorProb_def, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ENNReal.toReal_mul, hrow m]
      have hμ_m : (μ_M {m}).toReal = (Fintype.card M : ℝ)⁻¹ := by
        dsimp [μ_M, u]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
          PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hμ_m, mul_comm]; rfl
    obtain ⟨m₀⟩ := ‹Nonempty M›
    let gHat : (Fin n → ℝ) → M := fun y ↦
      match H.decoder y with
      | Sum.inl m => m
      | Sum.inr () => m₀
    have hgHat_meas : Measurable gHat := by
      intro S _
      rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.toFinite S).countable fun m _ ↦ ?_
      have hpre : gHat ⁻¹' {m} =
          if m = m₀ then H.decoder ⁻¹' ((Sum.inl '' ({m} : Set M)) ∪ (Sum.inr '' Set.univ))
          else H.decoder ⁻¹' (Sum.inl '' ({m} : Set M)) := by
        ext y; simp only [mem_preimage, mem_singleton_iff]; dsimp [gHat]
        cases hdy : H.decoder y with
        | inl m' => split_ifs with hm0 <;> simp [hdy, eq_comm]
        | inr u' => cases u'; split_ifs with hm0 <;> simp [hdy, hm0, Ne.symm, eq_comm]
      rw [hpre]; split_ifs
      · exact H.measurable_decoder
          ((MeasurableSet.inl_image (measurableSet_singleton m)).union
            (MeasurableSet.inr_image MeasurableSet.univ))
      · exact H.measurable_decoder (MeasurableSet.inl_image (measurableSet_singleton m))
    let ρ_UM : Measure (M × M) := ρ_UY.map (Prod.map id gHat)
    have hunif : ∀ m : M, (ρ_UM.map Prod.fst) {m} = (Fintype.card M : ℝ≥0∞)⁻¹ := fun m ↦ by
      have hfst : ρ_UM.map Prod.fst = ρ_UY.fst := by
        dsimp [ρ_UM]; rw [Measure.map_map measurable_fst (measurable_id.prodMap hgHat_meas)]; rfl
      rw [hfst, hρ_UY_fst]; dsimp [μ_M, u]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m), PMF.uniformFintype_apply]
    have hmi_eq := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := ρ_UM) measurable_fst.aemeasurable measurable_snd.aemeasurable
    have hmi_rv : mutualInfoRV Prod.fst Prod.snd ρ_UM = mutualInfo ρ_UM := by
      rw [mutualInfoRV_def]; congr 1; exact Measure.map_id
    have hH_fst : shannonEntropyRVReal Prod.fst ρ_UM = Real.log (Fintype.card M : ℝ) := by
      rw [shannonEntropyRVReal_def,
        (shannonEntropyReal_eq_log_card_iff (ρ_UM.map Prod.fst)).2 hunif]
    have hfano_cond := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error
      (P := ρ_UM) hcard2 measurable_fst.aemeasurable measurable_snd.aemeasurable measurable_id
    have herr_um_eq : ρ_UM.real {q : M × M | q.2 ≠ q.1} =
        ρ_UY.real {p : M × (Fin n → ℝ) | gHat p.2 ≠ p.1} := by
      dsimp [ρ_UM]
      rw [map_measureReal_apply (measurable_id.prodMap hgHat_meas)
        (Set.toFinite {q : M × M | q.2 ≠ q.1}).measurableSet]; rfl
    have herr_sub : {p : M × (Fin n → ℝ) | gHat p.2 ≠ p.1} ⊆
        {p : M × (Fin n → ℝ) | H.decoder p.2 ≠ Sum.inl p.1} := by
      intro ⟨m, y⟩ hp heq; apply hp; dsimp [gHat]; rw [heq]
    have hpe_hat_le : ρ_UM.real {q : M × M | q.2 ≠ q.1} ≤ codeErrorProb H ρDec := by
      rw [herr_um_eq]; exact (measureReal_mono herr_sub (measure_ne_top ρ_UY _)).trans_eq herr_eq
    have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hcard2
    have hmul_pe : ρ_UM.real {q : M × M | q.2 ≠ q.1} * Real.log ((Fintype.card M : ℝ) - 1) ≤
        codeErrorProb H ρDec * Real.log (Fintype.card M : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
        measureReal_nonneg).trans
        (mul_le_mul_of_nonneg_right hpe_hat_le (Real.log_nonneg (by linarith)))
    have hfano : Real.log (Fintype.card M : ℝ) - (mutualInfo ρ_UM).toReal ≤
        Real.log 2 + codeErrorProb H ρDec * Real.log (Fintype.card M : ℝ) := by
      rw [← hmi_rv, hmi_eq, hH_fst]; dsimp only [id_eq] at hfano_cond; linarith
    have hdpi : mutualInfo ρ_UM ≤ channelMutualInfo μ_X κ_ch := by
      have h0 : mutualInfo ρ_UM ≤ mutualInfo ρ_UY :=
        mutualInfo_map_prodMap_le ρ_UY measurable_id hgHat_meas
      have h1 : mutualInfo ρ_UY ≤ mutualInfo ρ_UX_Y :=
        mutualInfo_map_prodMap_le ρ_UX_Y measurable_fst measurable_id
      have h2 : mutualInfo ρ_UX_Y = channelMutualInfo μ_X κ_ch := by
        dsimp [ρ_UX_Y]; rw [← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv,
          channelMutualInfo_eq_lintegral_klDiv]
        have hsnd_eq : (μ_M ⊗ₘ κ_enc).map Prod.snd = μ_X := by
          rw [← Measure.snd, Measure.snd_compProd]
        have hcomp_eq : κ_lift ∘ₘ (μ_M ⊗ₘ κ_enc) = κ_ch ∘ₘ μ_X := by
          change (fun a : M × (Fin n → ℝ) ↦ κ_ch a.2) ∘ₘ (μ_M ⊗ₘ κ_enc) = κ_ch ∘ₘ μ_X
          rw [← Measure.bind_map (@measurable_snd M (Fin n → ℝ) _ _).aemeasurable
            κ_ch.aemeasurable, hsnd_eq]
        have hmeas_kl : Measurable fun x : Fin n → ℝ ↦ klDiv (κ_ch x) (κ_ch ∘ₘ μ_X) := by
          simpa only [Kernel.const_apply] using
            ProbabilityTheory.Kernel.measurable_klDiv κ_ch (Kernel.const _ (κ_ch ∘ₘ μ_X))
        rw [hcomp_eq]; simp only [κ_lift, Kernel.comap_apply]
        rw [← lintegral_map hmeas_kl (@measurable_snd M (Fin n → ℝ) _ _), hsnd_eq]
      exact (h0.trans h1).trans_eq h2
    have hμX_eq : μ_X = ∑ m : M, μ_M {m} • H.encoder m := by
      ext s hs; dsimp [μ_X]
      rw [Measure.bind_apply hs κ_enc.aemeasurable, lintegral_fintype]
      have hsum_meas : ∀ t : Finset M,
          (∑ m ∈ t, μ_M {m} • H.encoder m) s = ∑ m ∈ t, μ_M {m} * H.encoder m s := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]
      rw [hsum_meas]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_comm]; rfl
    have hint_sum : ∀ (s : Finset M) (i : Fin n),
        Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) (∑ m ∈ s, μ_M {m} • H.encoder m) ∧
          (∫ x, (x i) ^ 2 ∂(∑ m ∈ s, μ_M {m} • H.encoder m)) =
            ∑ m ∈ s, (μ_M {m}).toReal * ∫ x, (x i) ^ 2 ∂(H.encoder m) := by
      intro s i; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_int : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) (μ_M {a} • H.encoder a) :=
          (hint a i).smul_measure (measure_ne_top _ _)
        refine ⟨ha_int.add_measure ih.1, ?_⟩
        rw [integral_add_measure ha_int ih.1, ih.2, integral_smul_measure, smul_eq_mul]
    have hsq_μX : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) μ_X := fun i ↦ by
      rw [hμX_eq]; exact (hint_sum Finset.univ i).1
    obtain ⟨hmi_ne_top, hmi_cap⟩ := channelMutualInfo_awgnKernel_le hn hρDec μ_X hsq_μX
    have hmi_UM_le :
        (mutualInfo ρ_UM).toReal ≤ (channelMutualInfo μ_X κ_ch).toReal :=
      ENNReal.toReal_mono hmi_ne_top hdpi
    have havg_pow_le : (1 / (n : ℝ)) * ∑ i : Fin n, ∫ x, (x i) ^ 2 ∂μ_X ≤ codePower H := by
      have hint_coord : ∀ i : Fin n,
          (∫ x, (x i) ^ 2 ∂μ_X) =
            (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∫ x, (x i) ^ 2 ∂(H.encoder m) := by
        intro i; rw [hμX_eq, (hint_sum Finset.univ i).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [μ_M, u]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
          PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hint_coord]
      rw [← Finset.mul_sum, Finset.sum_comm, one_div, mul_left_comm, Finset.mul_sum]
      calc (Fintype.card M : ℝ)⁻¹ * ∑ m : M, (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ x, (x i) ^ 2 ∂(H.encoder m)
          = (Fintype.card M : ℝ)⁻¹ * ∑ m : M, codewordPower H m := by
            refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_); rw [codewordPower_def]; ring
        _ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ _m : M, codePower H :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ codewordPower_le_codePower H m)
              (by positivity)
        _ = codePower H := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr Fintype.card_pos).ne']
    have hcap_le : awgnChannelCapacity ((1 / (n : ℝ)) * ∑ i : Fin n, ∫ x, (x i) ^ 2 ∂μ_X) ρDec ≤
        awgnChannelCapacity (codePower H) ρDec :=
      awgnChannelCapacity_mono (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) havg_pow_le hρDec
    have hmain : (1 - codeErrorProb H ρDec) * Real.log (Fintype.card M : ℝ) ≤
        (n : ℝ) * awgnChannelCapacity (codePower H) ρDec + Real.log 2 := by
      have hcap_mul :
          (n : ℝ) * awgnChannelCapacity ((1 / (n : ℝ)) * ∑ i : Fin n, ∫ x, (x i) ^ 2 ∂μ_X) ρDec ≤
            (n : ℝ) * awgnChannelCapacity (codePower H) ρDec :=
        mul_le_mul_of_nonneg_left hcap_le hn_pos.le
      linarith
    rw [codeRate_def, ← mul_div_assoc, div_le_iff₀ hn_pos]
    have hrhs : (awgnChannelCapacity (codePower H) ρDec + Real.log 2 / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * awgnChannelCapacity (codePower H) ρDec + Real.log 2 := by
      field_simp [hn_pos.ne']
    linarith

/-- **Shannon's AWGN Channel Coding Theorem (Weak Converse)**: for any power constraint `ρ ≥ 0`,
decoder noise variance `ρDec > 0`, and sequence of eventually square-integrable stochastic block
codes `H n : StochasticCode (M n) n` with bounded asymptotic power `limsup codePower ≤ ρ` and
vanishing decoding error `limsup codeErrorProb = 0`, the asymptotic rate satisfies
`liminf codeRate ≤ awgnChannelCapacity ρ ρDec`. -/
theorem awgn_shannon_converse {ρ ρDec : ℝ} (hρ : 0 ≤ ρ) (hρDec : 0 < ρDec)
    {M : ℕ → Type*} [∀ n, MeasurableSpace (M n)] [∀ n, MeasurableSingletonClass (M n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
    (H : ∀ n, StochasticCode (M n) n)
    (hint : ∀ᶠ n in Filter.atTop,
      ∀ m i, Integrable (fun y : Fin n → ℝ ↦ (y i) ^ 2) ((H n).encoder m))
    (hpow : Filter.limsup (fun n ↦ codePower (H n)) Filter.atTop ≤ ρ)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ codePower (H n)))
    (herr : Filter.limsup (fun n ↦ codeErrorProb (H n) ρDec) Filter.atTop = 0) :
    Filter.liminf (fun n ↦ codeRate (H n)) Filter.atTop ≤ awgnChannelCapacity ρ ρDec := by
  classical
  have herr_nn : ∀ n, 0 ≤ codeErrorProb (H n) ρDec := fun n ↦ by
    rw [codeErrorProb_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)
  have hpow_nn : ∀ n, 0 ≤ codePower (H n) := fun n ↦ by
    obtain ⟨m₀⟩ := ‹∀ n, Nonempty (M n)› n
    have hcw : 0 ≤ codewordPower (H n) m₀ := by
      rw [codewordPower_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Nat.cast_nonneg n)
    exact hcw.trans (codewordPower_le_codePower (H n) m₀)
  have herr_le1 : ∀ n, codeErrorProb (H n) ρDec ≤ 1 := fun n ↦ by
    rw [codeErrorProb_def]
    refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
    calc (∑ m : M n, (((H n).encoder m) ∗ iidGaussian n ρDec).real
            {y : Fin n → ℝ | (H n).decoder y ≠ Sum.inl m})
        ≤ ∑ _m : M n, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ measureReal_le_one
      _ = (Fintype.card (M n) : ℝ) := by simp
  have herr_bdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ codeErrorProb (H n) ρDec) :=
    isBoundedUnder_of ⟨1, herr_le1⟩
  have herr_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ codeErrorProb (H n) ρDec) :=
    isBoundedUnder_of ⟨0, herr_nn⟩
  have herr_tendsto : Tendsto (fun n ↦ codeErrorProb (H n) ρDec) atTop (nhds 0) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le herr_bdd_le.isCoboundedUnder_ge (Eventually.of_forall herr_nn))
      herr.le herr_bdd_le herr_bdd_ge
  have hrate_nn : ∀ n, 0 ≤ codeRate (H n) := fun n ↦ by
    rw [codeRate_def]
    have h1 : (1 : ℝ) ≤ (Fintype.card (M n) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
  have hrate_bdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ codeRate (H n)) :=
    isBoundedUnder_of ⟨0, hrate_nn⟩
  have hbound : ∀ ε > 0, ∀ δ > 0,
      Filter.liminf (fun n ↦ codeRate (H n)) Filter.atTop ≤
        awgnChannelCapacity (ρ + ε) ρDec + ε + δ := by
    intro ε hε δ hδ
    have hev_pow : ∀ᶠ n : ℕ in atTop, codePower (H n) ≤ ρ + ε :=
      (eventually_lt_of_limsup_lt
        (lt_of_le_of_lt hpow (lt_add_of_pos_right ρ hε)) hbdd).mono fun _ h ↦ h.le
    have hev_err : ∀ᶠ n : ℕ in atTop, codeErrorProb (H n) ρDec < 1 / 2 :=
      herr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hev_log : ∀ᶠ n : ℕ in atTop, Real.log 2 / (n : ℝ) ≤ ε :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds hε)).mono fun _ h ↦ h.le
    have htend_rhs : Tendsto
        (fun n ↦ (awgnChannelCapacity (ρ + ε) ρDec + ε) / (1 - codeErrorProb (H n) ρDec))
        atTop (nhds (awgnChannelCapacity (ρ + ε) ρDec + ε)) := by
      have hsub : Tendsto (fun n ↦ 1 - codeErrorProb (H n) ρDec) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub herr_tendsto
      have hdiv := tendsto_const_nhds (x := awgnChannelCapacity (ρ + ε) ρDec + ε) |>.div
        hsub one_ne_zero
      rwa [div_one] at hdiv
    have hev_rhs : ∀ᶠ n : ℕ in atTop,
        (awgnChannelCapacity (ρ + ε) ρDec + ε) / (1 - codeErrorProb (H n) ρDec) ≤
          awgnChannelCapacity (ρ + ε) ρDec + ε + δ :=
      (htend_rhs.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).mono fun _ h ↦ h.le
    have hev_rate : ∀ᶠ n : ℕ in atTop,
        codeRate (H n) ≤ awgnChannelCapacity (ρ + ε) ρDec + ε + δ := by
      filter_upwards [eventually_ge_atTop 1, hint, hev_pow, hev_err, hev_log, hev_rhs] with
        n hn1 hhint_n hpn hen hln hrn
      have hfano := nonasymp_fano_awgn_bound hn1 hρDec (H n) hhint_n
      have hcap_n : awgnChannelCapacity (codePower (H n)) ρDec ≤
          awgnChannelCapacity (ρ + ε) ρDec :=
        awgnChannelCapacity_mono (hpow_nn n) hpn hρDec
      have h1e_pos : 0 < 1 - codeErrorProb (H n) ρDec := by linarith
      have hdiv : codeRate (H n) ≤
          (awgnChannelCapacity (ρ + ε) ρDec + ε) / (1 - codeErrorProb (H n) ρDec) := by
        rw [le_div_iff₀ h1e_pos, mul_comm]; linarith
      exact hdiv.trans hrn
    exact liminf_le_of_frequently_le hev_rate.frequently hrate_bdd_ge
  have hbound' : ∀ ε > 0,
      Filter.liminf (fun n ↦ codeRate (H n)) Filter.atTop ≤ awgnChannelCapacity (ρ + ε) ρDec + ε :=
    fun ε hε ↦ le_of_forall_pos_le_add fun δ hδ ↦ hbound ε hε δ hδ
  have htend_lim : Tendsto (fun ε : ℝ ↦ awgnChannelCapacity (ρ + ε) ρDec + ε) (𝓝[>] 0)
      (nhds (awgnChannelCapacity ρ ρDec)) := by
    have hcont := continuousAt_awgnChannelCapacity hρ hρDec
    have hshift : Tendsto (fun ε : ℝ ↦ ρ + ε) (𝓝[>] 0) (nhds ρ) := by
      have hadd : Tendsto (fun ε : ℝ ↦ ρ + ε) (nhds 0) (nhds (ρ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hadd; exact hadd.mono_left nhdsWithin_le_nhds
    simpa using (hcont.tendsto.comp hshift).add (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto htend_lim
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound' ε (Set.mem_Ioi.mp hε))

end Papers.arxiv_2111_06386

end
