module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.ProductChannel

import PaperLib.InformationTheory.ChannelCoding.BasicExt
import Mathlib.Probability.Moments.Variance

/-!
# Operational Shannon Coding Achievability for the Low-Level QPSK Channel

This module proves Feinstein's / maximum-likelihood random coding achievability theorem for the
low-level equivalent QPSK AWGN channel `Papers.arxiv_2105_11272.qpskLowChannel`, building on the
$n$-fold memoryless product channel and block log-likelihood concentration bounds from
`Papers.arxiv_2105_11272.ProductChannel`: for every rate
$0 \le R < \mathcal{I}^L(A^2 / \sigma^2)$, there exist deterministic block codes of rate at least
$R$ whose average block error probability tends to $0$ as $O(1 / n)$.

## Main declarations

- `Papers.arxiv_2105_11272.exists_blockCode_qpskLowChannel_avgErr_lt`: finite-blocklength
  achievability of average error probability below any $\varepsilon > 0$ at rate $R <
  \mathcal{I}^L$.
- `Papers.arxiv_2105_11272.exists_code_qpskLowChannel_of_lt_mutualInfo`: asymptotic operational
  Shannon coding achievability over `qpskLowChannel` for all $0 \le R < \mathcal{I}^L(A^2 /
  \sigma^2)$.

## Source correspondence

Formalizes the operational Shannon coding foundation invoked in Section II-A (`convex-09.tex`,
lines 142 and 189–201, Eq. `` and Theorem 1 ``) of `arXiv:2105.11272v1`:
rates strictly below the low-level QPSK mutual information $\mathcal{I}^L(\gamma_1)$ are
operationally achievable at arbitrarily small average block error probability.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### Operational Shannon Coding Achievability for `qpskLowChannel` -/

section OperationalAchievability

private lemma exists_det_codebook_le_randomCodebook_avgErrorProb
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (W : Kernel α β) [IsMarkovKernel W]
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) {M₀ : ℕ} (hM : 0 < M₀) :
    ∃ cb : Fin M₀ → α,
      (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀, (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m} ≤
        (randomCodebook P w hw hM).avgErrorProb W := by
  let μ_cb : Measure (Fin M₀ → α) := Measure.pi fun _ : Fin M₀ ↦ P
  let err : (Fin M₀ → α) → ℝ :=
    fun cb ↦ (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀, (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m}
  have herr_meas : Measurable err := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    have hm_set : MeasurableSet {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} :=
      (measurableSet_eq_fun (measurable_mlDecoder hw hM) measurable_const).compl
    have hk_meas : Measurable (fun cb : Fin M₀ → α ↦
        (W.comap (fun cb' : Fin M₀ → α ↦ cb' m) (measurable_pi_apply m) cb)
          (Prod.mk cb ⁻¹' {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m})) :=
      Kernel.measurable_kernel_prodMk_left hm_set
    have heq : (fun cb : Fin M₀ → α ↦ (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m}) =
        fun cb : Fin M₀ → α ↦
          ((W.comap (fun cb' : Fin M₀ → α ↦ cb' m) (measurable_pi_apply m) cb)
            (Prod.mk cb ⁻¹' {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m})).toReal := by
      ext cb
      rw [measureReal_def, Kernel.comap_apply]
      rfl
    rw [heq]
    exact hk_meas.ennreal_toReal
  have herr_int : Integrable err μ_cb := by
    refine Integrable.of_mem_Icc 0 1 herr_meas.aemeasurable (ae_of_all _ fun cb ↦ ⟨?_, ?_⟩)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    · have hsum_le : ∑ m : Fin M₀, (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m} ≤ M₀ := by
        calc ∑ m : Fin M₀, (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m}
            ≤ ∑ _m : Fin M₀, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ measureReal_le_one
          _ = M₀ := by simp
      calc (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀, (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m}
          ≤ (M₀ : ℝ)⁻¹ * M₀ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
  have herr_eq : ∫ cb, err cb ∂μ_cb = (randomCodebook P w hw hM).avgErrorProb W := by
    rw [avgErrorProb_randomCodebook P W w hw hM]
    simp_rw [err]
    rw [integral_const_mul, integral_finsetSum Finset.univ]
    · congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      let Wm : Kernel (Fin M₀ → α) β :=
        W.comap (fun cb : Fin M₀ → α ↦ cb m) (measurable_pi_apply m)
      have hmeas_q : MeasurableSet {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} :=
        (measurableSet_eq_fun (measurable_mlDecoder hw hM) measurable_const).compl
      have hreal : (μ_cb ⊗ₘ Wm).real {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} =
          ∫ cb : Fin M₀ → α, (Wm cb).real
            (Prod.mk cb ⁻¹' {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m}) ∂μ_cb := by
        rw [measureReal_def, Measure.compProd_apply hmeas_q]
        symm
        simpa [measureReal_def] using
          integral_toReal (Kernel.measurable_kernel_prodMk_left hmeas_q).aemeasurable
            (ae_of_all _ fun cb ↦ measure_lt_top (Wm cb) _)
      rw [hreal]
      refine integral_congr_ae (ae_of_all _ fun cb ↦ ?_)
      simp only [Wm, Kernel.comap_apply, measureReal_def]
      rfl
    · intro m _
      refine Integrable.of_mem_Icc 0 1 ?_
        (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      have hm_set : MeasurableSet {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m} :=
        (measurableSet_eq_fun (measurable_mlDecoder hw hM) measurable_const).compl
      have heq : (fun cb : Fin M₀ → α ↦ (W (cb m)).real {y : β | mlDecoder w hM cb y ≠ m}) =
          fun cb : Fin M₀ → α ↦
            ((W.comap (fun cb' : Fin M₀ → α ↦ cb' m) (measurable_pi_apply m) cb)
              (Prod.mk cb ⁻¹' {q : (Fin M₀ → α) × β | mlDecoder w hM q.1 q.2 ≠ m})).toReal := by
        ext cb
        rw [measureReal_def, Kernel.comap_apply]
        rfl
      rw [heq]
      exact (Kernel.measurable_kernel_prodMk_left hm_set).ennreal_toReal.aemeasurable
  obtain ⟨cb, hcb⟩ := exists_le_integral herr_int
  exact ⟨cb, hcb.trans_eq herr_eq⟩

private lemma codebook_card_rate_sub_le (R : ℝ) {n : ℕ} (hn : 1 ≤ n) (hR0 : 0 ≤ R) :
    let K : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    1 ≤ K ∧ R ≤ Real.logb 2 K / (n : ℝ) ∧ ((K - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
  intro K
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
  have hK_ge_one : 1 ≤ K := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hpow_ge_one)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrate : R ≤ Real.logb 2 K / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos, mul_comm, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    exact Nat.le_ceil _
  have hK_sub_le : ((K - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    have h1 : (K : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hpow_ge_one)
    rw [Nat.cast_sub hK_ge_one, Nat.cast_one]
    linarith
  exact ⟨hK_ge_one, hrate, hK_sub_le⟩

private lemma exp_rate_gap_le (R I_nat δ : ℝ) (n : ℕ)
    (hI : I_nat = R * Real.log 2 + 2 * δ)
    (hK_sub : ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) - 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * R)) :
    ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) - 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) * (I_nat - δ))) ≤
      Real.exp (-(n : ℝ) * δ) := by
  have h2pow : (2 : ℝ) ^ ((n : ℝ) * R) = Real.exp ((n : ℝ) * R * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    ring_nf
  calc ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) - 1 : ℕ) : ℝ) *
        Real.exp (-((n : ℝ) * (I_nat - δ)))
      ≤ (2 : ℝ) ^ ((n : ℝ) * R) * Real.exp (-((n : ℝ) * (I_nat - δ))) :=
        mul_le_mul_of_nonneg_right hK_sub (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * R * Real.log 2) * Real.exp (-((n : ℝ) * (I_nat - δ))) := by
        rw [h2pow]
    _ = Real.exp ((n : ℝ) * R * Real.log 2 + -((n : ℝ) * (I_nat - δ))) := by
        rw [← Real.exp_add]
    _ = Real.exp (-(n : ℝ) * δ) := by
        congr 1
        rw [hI]
        ring

private lemma exists_det_codebook_feinstein_log_le_of_withDensity
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (W : Kernel α β) [IsMarkovKernel W]
    (μ : Measure β) [SigmaFinite μ]
    (w : α → β → ℝ) (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ x y, 0 < w x y)
    (hW : ∀ x, W x = μ.withDensity (fun y ↦ ENNReal.ofReal (w x y)))
    (q_y : β → ℝ) (hq_meas : Measurable q_y) (hq_pos : ∀ y, 0 < q_y y)
    (hq_comp : W ∘ₘ P = μ.withDensity (fun y ↦ ENNReal.ofReal (q_y y)))
    {M₀ : ℕ} (hM : 0 < M₀) (γ : ℝ) :
    ∃ (cb : Fin M₀ → α) (g : β → Fin M₀),
      Measurable g ∧
      (M₀ : ℝ)⁻¹ * ∑ m : Fin M₀, (W (cb m)).real {y : β | g y ≠ m} ≤
        (P ⊗ₘ W).real {p | Real.log (w p.1 p.2 / q_y p.2) ≤ γ} +
          ((M₀ - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
  obtain ⟨cb, hcb⟩ := exists_det_codebook_le_randomCodebook_avgErrorProb P W w hw hM
  have hfein := avgErrorProb_randomCodebook_ml_log_le_of_withDensity
    hw hw_pos hW hq_meas hq_pos hq_comp hM γ
  have hg : Measurable (mlDecoder w hM cb) :=
    (measurable_mlDecoder hw hM).comp (measurable_const.prodMk measurable_id)
  exact ⟨cb, mlDecoder w hM cb, hg, hcb.trans hfein⟩

private lemma exists_det_codebook_qpskLowChannel_bound
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (n K : ℕ) (hK : 0 < K) (γ : ℝ) :
    ∃ (c : Fin K → (Fin n → Bool)) (g : (Fin n → ℂ) → Fin K),
      Measurable g ∧
      (K : ℝ)⁻¹ * ∑ m : Fin K,
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c m i)).real {y | g y ≠ m} ≤
        ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) ⊗ₘ
            qpskLowBlockChannel A σ hσ n).real
            {p | Real.log (qpskLowProdPDFReal A σ n p.1 p.2 /
              qpskLowProdMixPDFReal A σ n p.2) ≤ γ} +
          ((K - 1 : ℕ) : ℝ) * Real.exp (-γ) := by
  have hP : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) :=
    ⟨by rw [Measure.pi_univ]; simp [ENNReal.mul_inv_cancel]⟩
  have hW : IsMarkovKernel (qpskLowBlockChannel A σ hσ n) :=
    isMarkovKernel_qpskLowBlockChannel A hσ n
  have hμ : SigmaFinite (Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ)) := inferInstance
  have hW_eq : ∀ x : Fin n → Bool, qpskLowBlockChannel A σ hσ n x =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ)).withDensity
        (fun y : Fin n → ℂ ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y)) := fun x ↦ by
    rw [qpskLowBlockChannel_def,
      Kernel.withDensity_apply _ (measurable_qpskLowProdPDFReal A σ n).ennreal_ofReal,
      Kernel.const_apply]
  obtain ⟨cb, g, hg, hbound⟩ := @exists_det_codebook_feinstein_log_le_of_withDensity
    (Fin n → Bool) (Fin n → ℂ) _ _
    (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) hP
    (qpskLowBlockChannel A σ hσ n) hW
    (Measure.pi fun _ : Fin n ↦ (volume : Measure ℂ)) hμ
    (qpskLowProdPDFReal A σ n) (measurable_qpskLowProdPDFReal A σ n)
    (qpskLowProdPDFReal_pos A hσ.ne' n)
    hW_eq
    (qpskLowProdMixPDFReal A σ n) (measurable_qpskLowProdMixPDFReal A σ n)
    (qpskLowProdMixPDFReal_pos A hσ.ne' n)
    (qpskLowBlockChannel_comp_uniform A hσ n)
    K hK γ
  refine ⟨cb, g, hg, ?_⟩
  have herr_pi :
      (K : ℝ)⁻¹ * ∑ m : Fin K,
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (cb m i)).real {y | g y ≠ m} =
        (K : ℝ)⁻¹ * ∑ m : Fin K,
          (qpskLowBlockChannel A σ hσ n (cb m)).real {y | g y ≠ m} := by
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [qpskLowBlockChannel_apply A hσ n (cb m)]
  rw [herr_pi]
  exact hbound

private lemma exists_blockCode_qpskLowChannel_bound
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) {R I_nat δ : ℝ} (hR0 : 0 ≤ R) (hδ : 0 < δ)
    (hI_def : I_nat = qpskLowChannelMutualInfo A σ * Real.log 2)
    (hI_gap : I_nat = R * Real.log 2 + 2 * δ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (K : ℕ) (c : Fin K → (Fin n → Bool)) (g : (Fin n → ℂ) → Fin K),
      Measurable g ∧ 1 ≤ K ∧ R ≤ Real.logb 2 K / (n : ℝ) ∧
      (K : ℝ)⁻¹ * ∑ m : Fin K,
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c m i)).real {y | g y ≠ m} ≤
        variance (singleLetterLLR A σ)
          ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ) /
          ((n : ℝ) * δ ^ 2) +
        Real.exp (-(n : ℝ) * δ) := by
  obtain ⟨hK_ge_one, hrate, hK_sub_le⟩ := codebook_card_rate_sub_le R hn hR0
  obtain ⟨c, g, hg, herr⟩ := exists_det_codebook_qpskLowChannel_bound A hσ n
    (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) hK_ge_one ((n : ℝ) * (I_nat - δ))
  have htail := blockLLR_tail_bound A hσ hδ hn
  rw [← hI_def] at htail
  have hexp_bound := exp_rate_gap_le R I_nat δ n hI_gap hK_sub_le
  exact ⟨Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)), c, g, hg, hK_ge_one, hrate,
    herr.trans (add_le_add htail hexp_bound)⟩

private lemma tendsto_chebyshev_plus_exp (V : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ V / ((n : ℝ) * δ ^ 2) + Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
  have htend_var : Tendsto (fun n : ℕ ↦ V / ((n : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ))
  have htend_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * δ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hδ
    have h2 : (fun n : ℕ ↦ -(n : ℝ) * δ) = Neg.neg ∘ fun n : ℕ ↦ (n : ℝ) * δ := by
      ext n; simp
    exact Real.tendsto_exp_atBot.comp (h2 ▸ tendsto_neg_atTop_atBot.comp h1)
  simpa using htend_var.add htend_exp

/-- Finite-blocklength operational coding achievability for `qpskLowChannel`: for any
$A > 0$, $\sigma > 0$, rate $0 \le R < \mathcal{I}^L(A^2 / \sigma^2)$, and target average error
probability $\varepsilon > 0$, there exists a deterministic block code of length $n \ge 1$ and rate
at least $R$ whose average block decoding error probability over `qpskLowChannel` is strictly less
than $\varepsilon$. -/
theorem exists_blockCode_qpskLowChannel_avgErr_lt
    {A σ R ε : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hR0 : 0 ≤ R)
    (hR : R < qpskLowMutualInfo (A ^ 2 / σ ^ 2)) (hε : 0 < ε) :
    ∃ (n K : ℕ) (c : Fin K → (Fin n → Bool)) (g : (Fin n → ℂ) → Fin K),
      1 ≤ n ∧ Measurable g ∧ 1 ≤ K ∧ R ≤ Real.logb 2 K / (n : ℝ) ∧
      (K : ℝ)⁻¹ * ∑ m : Fin K,
        (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c m i)).real {y | g y ≠ m} < ε := by
  have hmi_eq : qpskLowChannelMutualInfo A σ = qpskLowMutualInfo (A ^ 2 / σ ^ 2) :=
    qpskLowChannelMutualInfo_eq hA hσ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap_bits : 0 < qpskLowChannelMutualInfo A σ - R := sub_pos.mpr (hmi_eq ▸ hR)
  set δ : ℝ := (qpskLowChannelMutualInfo A σ - R) * Real.log 2 / 2
  have hδ_pos : 0 < δ := by positivity
  set I_nat : ℝ := qpskLowChannelMutualInfo A σ * Real.log 2
  have hI_gap : I_nat = R * Real.log 2 + 2 * δ := by
    dsimp [I_nat, δ]
    ring
  set V : ℝ := variance (singleLetterLLR A σ)
    ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 ((tendsto_chebyshev_plus_exp V hδ_pos).eventually (gt_mem_nhds hε))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  obtain ⟨K, c, g, hg, hK1, hrate, herr⟩ :=
    exists_blockCode_qpskLowChannel_bound A hσ hR0 hδ_pos rfl hI_gap n hn1
  exact ⟨n, K, c, g, hn1, hg, hK1, hrate, lt_of_le_of_lt herr (hN n hnN)⟩

/-- Asymptotic operational Shannon coding achievability for `qpskLowChannel`: for any
$A > 0$, $\sigma > 0$, and $0 \le R < \mathcal{I}^L(A^2 / \sigma^2)$, there exists a sequence of
deterministic block codes `(K n, c n, g n)` with measurable decoders `g n`, code rate at least $R$
for all $n \ge 1$, and average block decoding error probability converging to `0` as $n \to \infty$.
-/
theorem exists_code_qpskLowChannel_of_lt_mutualInfo
    {A σ R : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hR0 : 0 ≤ R)
    (hR : R < qpskLowMutualInfo (A ^ 2 / σ ^ 2)) :
    ∃ (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool)) (g : ∀ n, (Fin n → ℂ) → Fin (K n)),
      (∀ n, Measurable (g n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ K n ∧ R ≤ Real.logb 2 (K n) / (n : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c n m i)).real {y | g n y ≠ m}))
        Filter.atTop (𝓝 0) := by
  have hmi_eq : qpskLowChannelMutualInfo A σ = qpskLowMutualInfo (A ^ 2 / σ ^ 2) :=
    qpskLowChannelMutualInfo_eq hA hσ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hgap_bits : 0 < qpskLowChannelMutualInfo A σ - R := sub_pos.mpr (hmi_eq ▸ hR)
  set δ : ℝ := (qpskLowChannelMutualInfo A σ - R) * Real.log 2 / 2
  have hδ_pos : 0 < δ := by positivity
  set I_nat : ℝ := qpskLowChannelMutualInfo A σ * Real.log 2
  have hI_gap : I_nat = R * Real.log 2 + 2 * δ := by
    dsimp [I_nat, δ]
    ring
  set V : ℝ := variance (singleLetterLLR A σ)
    ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ)
  have hchoose : ∀ n : ℕ, ∃ (K : ℕ) (c : Fin K → (Fin n → Bool)) (g : (Fin n → ℂ) → Fin K),
      Measurable g ∧
      (1 ≤ n → 1 ≤ K ∧ R ≤ Real.logb 2 K / (n : ℝ) ∧
        (K : ℝ)⁻¹ * ∑ m : Fin K,
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c m i)).real {y | g y ≠ m} ≤
          V / ((n : ℝ) * δ ^ 2) + Real.exp (-(n : ℝ) * δ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, fun _ ↦ default, fun _ ↦ 0, measurable_const, fun h0 ↦ absurd h0 (by decide)⟩
    · obtain ⟨K, c, g, hg, hK1, hrate, herr⟩ :=
        exists_blockCode_qpskLowChannel_bound A hσ hR0 hδ_pos rfl hI_gap n hn
      exact ⟨K, c, g, hg, fun _ ↦ ⟨hK1, hrate, herr⟩⟩
  choose K c g hg hspec using hchoose
  refine ⟨K, c, g, hg, fun n hn ↦ ⟨(hspec n hn).1, (hspec n hn).2.1⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_chebyshev_plus_exp V hδ_pos) ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  · refine eventually_atTop.2 ⟨1, fun n hn ↦ (hspec n hn).2.2⟩

end OperationalAchievability

end Papers.arxiv_2105_11272
