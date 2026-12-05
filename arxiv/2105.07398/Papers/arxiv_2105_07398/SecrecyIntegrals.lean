module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Daniel
   Benevides da Costa, and Le-Nam Tran, "On the Secrecy Rate of Downlink NOMA in Underlay
   Spectrum Sharing with Imperfect CSI", arXiv:2105.07398 (v1),
   https://arxiv.org/abs/2105.07398. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07398.ChannelDistributions
public import Papers.arxiv_2105_07398.ExpIntegrals

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Secrecy Expectation Evaluation over Exponential-Mixture Channel Laws

This module bridges the probabilistic ergodic secrecy rate expectations in `SystemModel.lean` and
the channel gain densities in `ChannelDistributions.lean` to the closed-form exponential-logarithmic
integrals $\mathbb{J}_1$ and $\mathbb{J}_2$ in `ExpIntegrals.lean` (Appendices A and B of Kumar,
Flanagan, da Costa, and Tran, `arXiv:2105.07398v1`).

## Main declarations

- `Papers.«arxiv-2105.07398».innerSecrecyConstIntegral`: closed-form inner 2D secrecy integral
  $\iint_{\sigma_\epsilon^2 < z < x} \ln((1 + p x)/(1 + p z)) f_U(x) f_V(z)\,dz\,dx$
  for a finite exponential-mixture density $f_U$ and shifted-exponential density $f_V$.
- `Papers.«arxiv-2105.07398».integral_log_sub_mul_const_eq`: exact evaluation of the asymptotic
  ($P = P_{\max}$) ergodic secrecy expectation in terms of $\mathbb{J}_1$.
- `Papers.«arxiv-2105.07398».integral_log_sub_mul_transmitPower_eq`: exact four-term decomposition
  ($\mathscr{I}_1 + \mathscr{I}_2 - \mathscr{I}_3 - \mathscr{I}_4$) of the finite-threshold
  ($P = \min\{P_{\max}, I_{\mathrm{p}} / \tilde{g}_{\mathrm{p}}\}$) ergodic secrecy expectation in
  terms of $\mathbb{J}_1$ and $\mathbb{J}_2$.

## Source correspondence

- `Invited.tex` (`arXiv:2105.07398v1`, Section III and Appendices A–B, Eqs. (19) and (25)).
-/

@[expose] public section

namespace Papers.arxiv_2105_07398

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section Inner2DIntegral

/-- Closed-form value of the inner 2D secrecy integral
$\iint_{\sigma_\epsilon^2 < z < x} \ln\!\left(\frac{1 + p x}{1 + p z}\right) f_U(x) f_V(z)\,dz\,dx$
for a finite exponential mixture $f_U$ and shifted exponential $f_V$. -/
noncomputable def innerSecrecyConstIntegral {ι : Type*} [Fintype ι]
    (A calA OmegaU : ι → ℝ) (C calC OmegaV : ℝ) (p sigmaSq : ℝ) : ℝ :=
  (∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 p sigmaSq (OmegaU i) -
      calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) -
    C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
      expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹

theorem innerSecrecyConstIntegral_def {ι : Type*} [Fintype ι]
    (A calA OmegaU : ι → ℝ) (C calC OmegaV : ℝ) (p sigmaSq : ℝ) :
    innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq =
      (∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 p sigmaSq (OmegaU i) -
          calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
            expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) -
        C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ := rfl

@[simp, grind =]
theorem innerSecrecyConstIntegral_apply {ι : Type*} [Fintype ι]
    (A calA OmegaU : ι → ℝ) (C calC OmegaV : ℝ) (p sigmaSq : ℝ) :
    innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq =
      (∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 p sigmaSq (OmegaU i) -
          calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
            expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) -
        C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ := rfl

private lemma integrableOn_exp_neg_div_Ioi {Omega : ℝ} (hOmega : 0 < Omega) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x / Omega)) (Ioi c) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure Omega⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hOmega)
  have h0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / Omega)) (Ioi 0) := by
    have h1 := ((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
      (inv_pos.mpr hOmega) (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))).const_mul Omega
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hOmega.ne', one_mul, mul_one]
    congr 1; ring
  rcases le_or_gt 0 c with hc | hc
  · exact h0.mono_set (Ioi_subset_Ioi hc)
  · rw [← Ioc_union_Ioi_eq_Ioi hc.le]
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / Omega)) (Ioc c 0) :=
      ((Real.continuous_exp.comp
        (continuous_id'.neg.div_const Omega)).continuousOn.integrableOn_Icc
        (a := c) (b := 0)).mono_set Ioc_subset_Icc_self
    exact integrableOn_union.mpr ⟨h2, h0⟩

private lemma measurable_mixPDF {ι : Type*} [Fintype ι] (A OmegaU : ι → ℝ) (sigmaSq : ℝ)
    {fU : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0) :
    Measurable fU := by
  have heq : fU = fun x ↦ if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0 :=
    funext hfU_def
  rw [heq]
  exact Measurable.ite measurableSet_Ioi (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const _)))
    measurable_const

private lemma measurable_shiftExpPDF (C OmegaV sigmaSq : ℝ) {fV : ℝ → ℝ}
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0) :
    Measurable fV := by
  have heq : fV = fun z ↦ if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0 := funext hfV_def
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const _)))
    measurable_const

private lemma measurable_log_sub_pair (p : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦
      if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((Real.measurable_log.comp (measurable_const.add (measurable_fst.mul measurable_const))).sub
      (Real.measurable_log.comp (measurable_const.add (measurable_snd.mul measurable_const))))
    measurable_const

private lemma isProbabilityMeasure_withDensity_of_Ioi {f : ℝ → ℝ} {c : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ≤ c, f x = 0)
    (hf_int : ∫ t in Ioi c, f t = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hf_vol : Integrable f volume := by
    by_cases hint : IntegrableOn f (Ioi c)
    · rw [← integrableOn_univ, ← Iic_union_Ioi (a := c), integrableOn_union]
      exact ⟨integrableOn_zero.congr_fun (fun x hx ↦ (hf_zero x hx).symm) measurableSet_Iic, hint⟩
    · exfalso
      rw [integral_undef hint] at hf_int
      norm_num at hf_int
  rw [← ofReal_integral_eq_lintegral_ofReal hf_vol (ae_of_all volume hf_nn), ← setIntegral_univ,
    ← Iic_union_Ioi (a := c),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_zero.congr_fun (fun x hx ↦ (hf_zero x hx).symm) measurableSet_Iic)
      hf_vol.integrableOn,
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ hf_zero x hx), zero_add, hf_int,
    ENNReal.ofReal_one]

private lemma isProbabilityMeasure_mixPDF {ι : Type*} [Fintype ι]
    (A OmegaU : ι → ℝ) (sigmaSq : ℝ) {fU : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x) (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (fU x)) :=
  isProbabilityMeasure_withDensity_of_Ioi hfU_nn
    (fun x hx ↦ by rw [hfU_def, ite_eq_right (not_lt.mpr hx)]) hfU_int

private lemma isProbabilityMeasure_shiftExpPDF (C OmegaV sigmaSq : ℝ) {fV : ℝ → ℝ}
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z) (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1) :
    IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (fV z)) :=
  isProbabilityMeasure_withDensity_of_Ioi hfV_nn
    (fun z hz ↦ by rw [hfV_def, ite_eq_right (not_lt.mpr hz)]) hfV_int

private lemma ae_gt_of_mixPDF {ι : Type*} [Fintype ι]
    (A OmegaU : ι → ℝ) (sigmaSq : ℝ) {fU : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0) :
    ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (fU x)), sigmaSq < x := by
  rw [ae_iff, withDensity_apply _ (by measurability)]
  refine setLIntegral_eq_zero (by measurability) fun x hx ↦ ?_
  simp only [hfU_def, ite_eq_right hx, ENNReal.ofReal_zero, Pi.zero_apply]

private lemma ae_gt_of_shiftExpPDF (C OmegaV sigmaSq : ℝ) {fV : ℝ → ℝ}
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0) :
    ∀ᵐ z ∂(volume.withDensity fun z ↦ ENNReal.ofReal (fV z)), sigmaSq < z := by
  rw [ae_iff, withDensity_apply _ (by measurability)]
  refine setLIntegral_eq_zero (by measurability) fun z hz ↦ ?_
  simp only [hfV_def, ite_eq_right hz, ENNReal.ofReal_zero, Pi.zero_apply]

private lemma ae_gt_of_primaryMaxGainPDF {M : ℕ} (OmegaPR : Fin M → ℝ) :
    ∀ᵐ y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (primaryMaxGainPDF OmegaPR y)), 0 < y := by
  rw [ae_iff, withDensity_apply _ (by measurability)]
  refine setLIntegral_eq_zero (by measurability) fun y hy ↦ ?_
  simp only [primaryMaxGainPDF_apply, ite_eq_right hy, ENNReal.ofReal_zero, Pi.zero_apply]

private lemma inner_2d_fubini_evaluation {ι : Type*} [Fintype ι]
    {A calA OmegaU : ι → ℝ} {C calC OmegaV p sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hp : 0 < p) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV)) :
    Integrable (fun q : ℝ × ℝ ↦ fU q.1 * (fV q.2 *
        (if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0)))
      (volume.prod volume) ∧
      ∫ x, fU x * (∫ z, fV z *
        (if z < x then Real.log (1 + x * p) - Real.log (1 + z * p) else 0)) =
        innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq := by
  have hfU_meas := measurable_mixPDF A OmegaU sigmaSq hfU_def
  have hfV_meas := measurable_shiftExpPDF C OmegaV sigmaSq hfV_def
  have h1_int : ∀ i : ι,
      IntegrableOn (fun x : ℝ ↦ Real.log (1 + p * x) * Real.exp (-x / OmegaU i)) (Ioi sigmaSq) :=
    fun i ↦ integrableOn_log_one_add_mul_exp_neg_div hp (hOmegaU i) hsigma
  have hUV_pos : ∀ i : ι, 0 < ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ :=
    fun i ↦ inv_pos.mpr (add_pos (inv_pos.mpr (hOmegaU i)) (inv_pos.mpr hOmegaV))
  have h2_int : ∀ i : ι,
      IntegrableOn (fun x : ℝ ↦ Real.log (1 + p * x) *
        Real.exp (-x / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) (Ioi sigmaSq) :=
    fun i ↦ integrableOn_log_one_add_mul_exp_neg_div hp (hUV_pos i) hsigma
  have hexp_comb : ∀ (i : ι) (x : ℝ),
      Real.exp (-x / OmegaU i) * Real.exp (-x / OmegaV) =
        Real.exp (-x / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) := by
    intro i x
    rw [← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv]
    ring
  have hfV_Ioi : IntegrableOn fV (Ioi sigmaSq) := by
    have h0 : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-z / OmegaV)) (Ioi sigmaSq) :=
      (integrableOn_exp_neg_div_Ioi hOmegaV sigmaSq).const_mul C
    exact h0.congr_fun (fun z hz ↦ by rw [hfV_def, ite_eq_left (mem_Ioi.mp hz)]) measurableSet_Ioi
  have hfV_le_one : ∀ x : ℝ, sigmaSq ≤ x → ∫ z in Ioc sigmaSq x, fV z ≤ 1 := by
    intro x hx
    rw [← hfV_int]
    exact setIntegral_mono_set hfV_Ioi (ae_of_all _ hfV_nn) Ioc_subset_Ioi_self.eventuallySubset
  have hfU_log_int : Integrable (fun x : ℝ ↦ fU x * Real.log (1 + x * p)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := sigmaSq), integrableOn_union]
    refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic, ?_⟩
    · simp [hfU_def, not_lt.mpr (mem_Iic.mp hx)]
    · have hsum : IntegrableOn (fun x : ℝ ↦ ∑ i : ι,
          A i * (Real.log (1 + p * x) * Real.exp (-x / OmegaU i))) (Ioi sigmaSq) :=
        integrable_finsetSum Finset.univ fun i _ ↦ (h1_int i).const_mul (A i)
      refine hsum.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      rw [hfU_def, ite_eq_left (mem_Ioi.mp hx), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm x p]
      ring
  let Φ : ℝ × ℝ → ℝ := fun q ↦ fU q.1 * (fV q.2 *
    (if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0))
  let Φ₁ : ℝ × ℝ → ℝ := fun q ↦ fU q.1 * (fV q.2 *
    (if q.2 < q.1 then Real.log (1 + q.1 * p) else 0))
  let Φ₂ : ℝ × ℝ → ℝ := fun q ↦ fU q.1 * (fV q.2 *
    (if q.2 < q.1 then Real.log (1 + q.2 * p) else 0))
  have hlt_meas : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hΦ_meas : Measurable Φ :=
    (hfU_meas.comp measurable_fst).mul ((hfV_meas.comp measurable_snd).mul
      (measurable_log_sub_pair p))
  have hΦ₁_meas : Measurable Φ₁ :=
    (hfU_meas.comp measurable_fst).mul ((hfV_meas.comp measurable_snd).mul
      (Measurable.ite hlt_meas
        (Real.measurable_log.comp (measurable_const.add (measurable_fst.mul measurable_const)))
        measurable_const))
  have hΦ_nn : ∀ q : ℝ × ℝ, 0 ≤ Φ q := by
    intro q
    dsimp [Φ]
    by_cases h1 : sigmaSq < q.1
    · by_cases h2 : sigmaSq < q.2
      · refine mul_nonneg (hfU_nn q.1) (mul_nonneg (hfV_nn q.2) ?_)
        split_ifs with hlt
        · have hq2_nn : 0 ≤ q.2 := hsigma.trans h2.le
          exact sub_nonneg.mpr (Real.log_le_log (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_right hlt.le hp.le]))
        · exact le_rfl
      · rw [hfV_def, ite_eq_right h2]; simp
    · rw [hfU_def, ite_eq_right h1]; simp
  have hΦ₂_nn : ∀ q : ℝ × ℝ, 0 ≤ Φ₂ q := by
    intro q
    dsimp [Φ₂]
    by_cases h2 : sigmaSq < q.2
    · refine mul_nonneg (hfU_nn q.1) (mul_nonneg (hfV_nn q.2) ?_)
      split_ifs with hlt
      · have hq2_nn : 0 ≤ q.2 := hsigma.trans h2.le
        exact Real.log_nonneg (by linarith [mul_nonneg hq2_nn hp.le])
      · exact le_rfl
    · rw [hfV_def, ite_eq_right h2]; simp
  have hΦ_split : ∀ q : ℝ × ℝ, Φ q = Φ₁ q - Φ₂ q := by
    intro q
    dsimp [Φ, Φ₁, Φ₂]
    split_ifs <;> ring
  have hΦ_le_Φ₁ : ∀ q : ℝ × ℝ, Φ q ≤ Φ₁ q := fun q ↦ by linarith [hΦ₂_nn q, hΦ_split q]
  have h_inner_z : ∀ x : ℝ, (∫ z, Φ₁ (x, z)) =
      if sigmaSq < x then fU x * Real.log (1 + x * p) * ∫ z in Ioc sigmaSq x, fV z else 0 := by
    intro x
    by_cases hx : sigmaSq < x
    · rw [ite_eq_left hx]
      have hae_ne : ∀ᵐ z : ℝ, z ≠ x := by rw [ae_iff]; simp
      have hcongr : (fun z : ℝ ↦ Φ₁ (x, z)) =ᵐ[volume]
          (Ioc sigmaSq x).indicator fun z : ℝ ↦ fU x * Real.log (1 + x * p) * fV z := by
        filter_upwards [hae_ne] with z hne
        dsimp [Φ₁, indicator]
        by_cases hlt : z < x <;> by_cases hmem : z ∈ Ioc sigmaSq x
        · simp only [hlt, hmem, ↓reduceIte]; ring
        · simp only [hlt, hmem, ↓reduceIte]
          have hle : ¬ sigmaSq < z := fun hz ↦ hmem ⟨hz, hlt.le⟩
          rw [hfV_def, ite_eq_right hle]; simp
        · exact False.elim (hlt (lt_of_le_of_ne hmem.2 hne))
        · simp only [hlt, hmem, ↓reduceIte]; ring
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc, integral_const_mul]
    · rw [ite_eq_right hx]
      have h0 : ∀ z, Φ₁ (x, z) = 0 := fun z ↦ by
        dsimp [Φ₁]; rw [hfU_def, ite_eq_right hx]; simp
      simp [h0]
  have hΦ₁_int : Integrable Φ₁ (volume.prod volume) := by
    rw [integrable_prod_iff hΦ₁_meas.aestronglyMeasurable]
    refine ⟨ae_of_all volume fun x ↦ ?_, ?_⟩
    · by_cases hx : sigmaSq < x
      · have hae_ne : ∀ᵐ z : ℝ, z ≠ x := by rw [ae_iff]; simp
        have hcongr : (fun z : ℝ ↦ Φ₁ (x, z)) =ᵐ[volume]
            (Ioc sigmaSq x).indicator fun z : ℝ ↦ fU x * Real.log (1 + x * p) * fV z := by
          filter_upwards [hae_ne] with z hne
          dsimp [Φ₁, indicator]
          by_cases hlt : z < x <;> by_cases hmem : z ∈ Ioc sigmaSq x
          · simp only [hlt, hmem, ↓reduceIte]; ring
          · simp only [hlt, hmem, ↓reduceIte]
            have hle : ¬ sigmaSq < z := fun hz ↦ hmem ⟨hz, hlt.le⟩
            rw [hfV_def, ite_eq_right hle]; simp
          · exact False.elim (hlt (lt_of_le_of_ne hmem.2 hne))
          · simp only [hlt, hmem, ↓reduceIte]; ring
        rw [integrable_congr hcongr, integrable_indicator_iff measurableSet_Ioc]
        exact (hfV_Ioi.mono_set Ioc_subset_Ioi_self).const_mul _
      · have h0 : (fun z : ℝ ↦ Φ₁ (x, z)) = 0 := funext fun z ↦ by
          dsimp [Φ₁]; rw [hfU_def, ite_eq_right hx]; simp
        rw [h0]; exact integrable_zero ℝ ℝ volume
    · have hdom : Integrable (fun x : ℝ ↦ ‖fU x * Real.log (1 + x * p)‖) := hfU_log_int.norm
      refine hdom.mono' hΦ₁_meas.norm.aestronglyMeasurable.integral_prod_right'
        (ae_of_all volume fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm_eq : (∫ z, ‖Φ₁ (x, z)‖) = ∫ z, Φ₁ (x, z) :=
        integral_congr_ae (ae_of_all volume fun z ↦
          Real.norm_of_nonneg (le_trans (hΦ_nn (x, z)) (hΦ_le_Φ₁ (x, z))))
      rw [hnorm_eq, h_inner_z x]
      split_ifs with hx
      · have hx_nn : 0 ≤ x := hsigma.trans hx.le
        have hlog_nn : 0 ≤ Real.log (1 + x * p) :=
          Real.log_nonneg (by linarith [mul_nonneg hx_nn hp.le])
        have hprod_nn : 0 ≤ fU x * Real.log (1 + x * p) := mul_nonneg (hfU_nn x) hlog_nn
        rw [Real.norm_of_nonneg hprod_nn]
        exact mul_le_of_le_one_right hprod_nn (hfV_le_one x hx.le)
      · exact norm_nonneg _
  have hΦ_int : Integrable Φ (volume.prod volume) :=
    hΦ₁_int.mono' hΦ_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (hΦ_nn q)]; exact hΦ_le_Φ₁ q)
  have hΦ₂_int : Integrable Φ₂ (volume.prod volume) := by
    have heq : Φ₂ = fun q ↦ Φ₁ q - Φ q := funext fun q ↦ by linarith [hΦ_split q]
    rw [heq]; exact hΦ₁_int.sub hΦ_int
  refine ⟨hΦ_int, ?_⟩
  have h_prod_eq : (∫ x, fU x * (∫ z, fV z *
      (if z < x then Real.log (1 + x * p) - Real.log (1 + z * p) else 0))) =
      ∫ q, Φ q ∂(volume.prod volume) := by
    rw [integral_prod Φ hΦ_int]
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    dsimp [Φ]; rw [integral_const_mul]
  rw [h_prod_eq, show (∫ q, Φ q ∂(volume.prod volume)) =
      (∫ q, Φ₁ q ∂(volume.prod volume)) - ∫ q, Φ₂ q ∂(volume.prod volume) by
    rw [← integral_sub hΦ₁_int hΦ₂_int]; exact integral_congr_ae (ae_of_all _ hΦ_split)]
  have hI1_eval : (∫ q, Φ₁ q ∂(volume.prod volume)) =
      ∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 p sigmaSq (OmegaU i) -
        calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) := by
    rw [integral_prod Φ₁ hΦ₁_int]
    have hcongr1 : (∫ x, ∫ z, Φ₁ (x, z)) =
        ∫ x in Ioi sigmaSq, fU x * Real.log (1 + x * p) * (1 - calC * Real.exp (-x / OmegaV)) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
      by_cases hx : sigmaSq < x
      · simp [h_inner_z x, hx, hfV_Ioc x hx.le]
      · simp [h_inner_z x, hx]
    rw [hcongr1]
    have hcongr2 : (∫ x in Ioi sigmaSq,
          fU x * Real.log (1 + x * p) * (1 - calC * Real.exp (-x / OmegaV))) =
        ∫ x in Ioi sigmaSq, ∑ i : ι, A i *
          (Real.log (1 + p * x) * Real.exp (-x / OmegaU i) -
            calC * (Real.log (1 + p * x) * Real.exp (-x / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [hfU_def, ite_eq_left (mem_Ioi.mp hx), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp := hexp_comb i x
      calc A i * Real.exp (-x / OmegaU i) * Real.log (1 + x * p) *
            (1 - calC * Real.exp (-x / OmegaV))
        _ = A i * (Real.log (1 + p * x) * Real.exp (-x / OmegaU i) -
              calC * (Real.log (1 + p * x) *
                (Real.exp (-x / OmegaU i) * Real.exp (-x / OmegaV)))) := by
            rw [mul_comm x p]; ring
        _ = A i * (Real.log (1 + p * x) * Real.exp (-x / OmegaU i) -
              calC * (Real.log (1 + p * x) *
                Real.exp (-x / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) := by
            rw [hexp]
    rw [hcongr2, integral_finsetSum Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_sub (h1_int i) ((h2_int i).const_mul calC),
        integral_const_mul, integral_log_one_add_mul_exp_neg_div hp (hOmegaU i) hsigma,
        integral_log_one_add_mul_exp_neg_div hp (hUV_pos i) hsigma]
      ring
    · intro i _
      exact ((h1_int i).sub ((h2_int i).const_mul calC)).const_mul (A i)
  have hI2_eval : (∫ q, Φ₂ q ∂(volume.prod volume)) =
      C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        expLogIntegralJ1 p sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ := by
    rw [integral_prod_symm Φ₂ hΦ₂_int]
    have h_inner_x : ∀ z : ℝ, (∫ x, Φ₂ (x, z)) =
        if sigmaSq < z then fV z * Real.log (1 + z * p) * ∫ x in Ioi z, fU x else 0 := by
      intro z
      by_cases hz : sigmaSq < z
      · rw [ite_eq_left hz]
        have hcongr : (fun x : ℝ ↦ Φ₂ (x, z)) =
            (Ioi z).indicator fun x : ℝ ↦ fV z * Real.log (1 + z * p) * fU x := by
          ext x; dsimp [Φ₂, indicator]
          by_cases hlt2 : z < x <;> by_cases hmem : x ∈ Ioi z
          · simp only [hlt2, hmem, ↓reduceIte]; ring
          · exact False.elim (hmem hlt2)
          · exact False.elim (hlt2 hmem)
          · simp only [hlt2, hmem, ↓reduceIte]; ring
        rw [hcongr, integral_indicator measurableSet_Ioi, integral_const_mul]
      · rw [ite_eq_right hz]
        have h0 : ∀ x, Φ₂ (x, z) = 0 := fun x ↦ by
          dsimp [Φ₂]; rw [hfV_def, ite_eq_right hz]; simp
        simp [h0]
    have hcongr1 : (∫ z, ∫ x, Φ₂ (x, z)) =
        ∫ z in Ioi sigmaSq, fV z * Real.log (1 + z * p) * ∫ x in Ioi z, fU x := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all volume fun z ↦ ?_)
      by_cases hz : sigmaSq < z <;> simp [h_inner_x z, hz]
    rw [hcongr1]
    have hcongr2 : (∫ z in Ioi sigmaSq, fV z * Real.log (1 + z * p) * ∫ x in Ioi z, fU x) =
        ∫ z in Ioi sigmaSq, ∑ i : ι, (C * calA i) *
          (Real.log (1 + p * z) * Real.exp (-z / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      rw [hfV_def, ite_eq_left (mem_Ioi.mp hz), hfU_tail z (mem_Ioi.mp hz).le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp := hexp_comb i z
      calc C * Real.exp (-z / OmegaV) * Real.log (1 + z * p) *
            (calA i * Real.exp (-z / OmegaU i))
        _ = (C * calA i) * (Real.log (1 + p * z) *
              (Real.exp (-z / OmegaU i) * Real.exp (-z / OmegaV))) := by
            rw [mul_comm z p]; ring
        _ = (C * calA i) * (Real.log (1 + p * z) *
              Real.exp (-z / ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) := by
            rw [hexp]
    rw [hcongr2, integral_finsetSum Finset.univ, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_log_one_add_mul_exp_neg_div hp (hUV_pos i) hsigma]
      ring
    · intro i _
      exact (h2_int i).const_mul (C * calA i)
  rw [hI1_eval, hI2_eval]
  rfl

private lemma integrable_log_sub_prod {ι : Type*} [Fintype ι]
    {A calA OmegaU : ι → ℝ} {C calC OmegaV p sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hp : 0 < p) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV)) :
    Integrable (fun q : ℝ × ℝ ↦
        if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0)
      ((volume.withDensity fun x ↦ ENNReal.ofReal (fU x)).prod
        (volume.withDensity fun z ↦ ENNReal.ofReal (fV z))) := by
  have hfU_meas := measurable_mixPDF A OmegaU sigmaSq hfU_def
  have hfV_meas := measurable_shiftExpPDF C OmegaV sigmaSq hfV_def
  let μU : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fU x)
  let μV : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (fV z)
  have _ : IsProbabilityMeasure μU :=
    isProbabilityMeasure_mixPDF A OmegaU sigmaSq hfU_def hfU_nn hfU_int
  have _ : IsProbabilityMeasure μV :=
    isProbabilityMeasure_shiftExpPDF C OmegaV sigmaSq hfV_def hfV_nn hfV_int
  obtain ⟨hΦ_int, _⟩ := inner_2d_fubini_evaluation hOmegaU hOmegaV hp hsigma
    hfU_def hfU_nn hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
  let ψ : ℝ × ℝ → ℝ := fun q ↦
    if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0
  have hψ_meas : Measurable ψ := measurable_log_sub_pair p
  have hΦ_meas : Measurable (fun q : ℝ × ℝ ↦ fU q.1 * (fV q.2 * ψ q)) :=
    (hfU_meas.comp measurable_fst).mul ((hfV_meas.comp measurable_snd).mul hψ_meas)
  have hΦ_fub := (integrable_prod_iff hΦ_meas.aestronglyMeasurable).mp hΦ_int
  have hfV_Ioi : IntegrableOn fV (Ioi sigmaSq) := by
    have h0 : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-z / OmegaV)) (Ioi sigmaSq) :=
      (integrableOn_exp_neg_div_Ioi hOmegaV sigmaSq).const_mul C
    exact h0.congr_fun (fun z hz ↦ by rw [hfV_def, ite_eq_left (mem_Ioi.mp hz)]) measurableSet_Ioi
  rw [integrable_prod_iff hψ_meas.aestronglyMeasurable]
  refine ⟨ae_of_all μU fun x ↦ ?_, ?_⟩
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hfV_meas.aemeasurable
      (ae_of_all _ hfV_nn)]
    by_cases hlt : sigmaSq < x
    · have hae_ne : ∀ᵐ z : ℝ, z ≠ x := by rw [ae_iff]; simp
      have hcongr : (fun z : ℝ ↦ fV z • ψ (x, z)) =ᵐ[volume]
          (Ioc sigmaSq x).indicator fun z : ℝ ↦ fV z * ψ (x, z) := by
        filter_upwards [hae_ne] with z hne
        simp only [ψ, smul_eq_mul, indicator]
        by_cases hlt2 : z < x <;> by_cases hmem : z ∈ Ioc sigmaSq x
        · simp only [hlt2, hmem, ↓reduceIte]
        · simp only [hlt2, hmem, ↓reduceIte]
          have hle : ¬ sigmaSq < z := fun hz ↦ hmem ⟨hz, hlt2.le⟩
          rw [hfV_def, ite_eq_right hle]; simp
        · exact False.elim (hlt2 (lt_of_le_of_ne hmem.2 hne))
        · simp only [hlt2, hmem, ↓reduceIte]; simp
      rw [integrable_congr hcongr, integrable_indicator_iff measurableSet_Ioc]
      refine ((hfV_Ioi.mono_set Ioc_subset_Ioi_self).const_mul (Real.log (1 + x * p))).mono'
        (hfV_meas.mul (hψ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
      by_cases hlt2 : z < x
      · have hψ_eq : ψ (x, z) = Real.log (1 + x * p) - Real.log (1 + z * p) := by
          dsimp [ψ]; exact ite_eq_left hlt2
        rw [hψ_eq]
        have hz_nn : 0 ≤ z := hsigma.trans hz.1.le
        have hdiff_nn : 0 ≤ Real.log (1 + x * p) - Real.log (1 + z * p) :=
          sub_nonneg.mpr (Real.log_le_log (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_right hz.2 hp.le]))
        rw [Real.norm_of_nonneg (mul_nonneg (hfV_nn z) hdiff_nn), mul_comm (Real.log (1 + x * p))]
        exact mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.log_nonneg (by linarith [mul_nonneg hz_nn hp.le]))) (hfV_nn z)
      · have hψ_eq : ψ (x, z) = 0 := by dsimp [ψ]; exact ite_eq_right hlt2
        rw [hψ_eq, mul_zero, norm_zero]
        have hx_nn : 0 ≤ x := hsigma.trans hlt.le
        exact mul_nonneg (Real.log_nonneg (by linarith [mul_nonneg hx_nn hp.le])) (hfV_nn z)
    · have h0_fn : (fun z : ℝ ↦ fV z • ψ (x, z)) = 0 := by
        ext z; simp only [ψ, smul_eq_mul]; split_ifs with hlt2
        · have hz_le : z ≤ sigmaSq := (lt_of_lt_of_le hlt2 (not_lt.mp hlt)).le
          rw [hfV_def, ite_eq_right (not_lt.mpr hz_le)]; simp
        · simp
      rw [h0_fn]; exact integrable_zero ℝ ℝ volume
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hfU_meas.aemeasurable
      (ae_of_all _ hfU_nn)]
    refine hΦ_fub.2.congr (ae_of_all volume fun x ↦ ?_)
    simp only [smul_eq_mul]
    rw [TauCeti.Probability.integral_withDensity_ofReal hfV_meas.aemeasurable
      (ae_of_all _ hfV_nn)]
    symm
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun z ↦ ?_)
    simp only [smul_eq_mul]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hfU_nn x), Real.norm_of_nonneg (hfV_nn z)]

private lemma integral_log_sub_prod_eq {ι : Type*} [Fintype ι]
    {A calA OmegaU : ι → ℝ} {C calC OmegaV p sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hp : 0 < p) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV)) :
    (∫ q : ℝ × ℝ, (if q.2 < q.1 then Real.log (1 + q.1 * p) - Real.log (1 + q.2 * p) else 0)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (fU x)).prod
          (volume.withDensity fun z ↦ ENNReal.ofReal (fV z)))) =
      innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq := by
  have hfU_meas := measurable_mixPDF A OmegaU sigmaSq hfU_def
  have hfV_meas := measurable_shiftExpPDF C OmegaV sigmaSq hfV_def
  have _ := isProbabilityMeasure_mixPDF A OmegaU sigmaSq hfU_def hfU_nn hfU_int
  have _ := isProbabilityMeasure_shiftExpPDF C OmegaV sigmaSq hfV_def hfV_nn hfV_int
  obtain ⟨_, hΦ_eq⟩ := inner_2d_fubini_evaluation hOmegaU hOmegaV hp hsigma
    hfU_def hfU_nn hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
  have hint := integrable_log_sub_prod hOmegaU hOmegaV hp hsigma
    hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
  rw [integral_prod _ hint,
    TauCeti.Probability.integral_withDensity_ofReal hfU_meas.aemeasurable (ae_of_all _ hfU_nn)]
  have hcongr : (∫ x, fU x • ∫ z,
      (if z < x then Real.log (1 + x * p) - Real.log (1 + z * p) else 0)
        ∂(volume.withDensity fun z ↦ ENNReal.ofReal (fV z))) =
      ∫ x, fU x * ∫ z, fV z *
        (if z < x then Real.log (1 + x * p) - Real.log (1 + z * p) else 0) := by
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    simp only [smul_eq_mul]
    rw [TauCeti.Probability.integral_withDensity_ofReal hfV_meas.aemeasurable (ae_of_all _ hfV_nn)]
    rfl
  rw [hcongr, hΦ_eq]

private lemma innerSecrecyConstIntegral_nonneg {ι : Type*} [Fintype ι]
    {A calA OmegaU : ι → ℝ} {C calC OmegaV p sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hp : 0 < p) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV)) :
    0 ≤ innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq := by
  obtain ⟨_, h2d⟩ := inner_2d_fubini_evaluation hOmegaU hOmegaV hp hsigma
    hfU_def hfU_nn hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
  rw [← h2d]
  refine integral_nonneg fun x ↦ mul_nonneg (hfU_nn x) (integral_nonneg fun z ↦ ?_)
  by_cases hz : sigmaSq < z
  · by_cases hx : sigmaSq < x
    · refine mul_nonneg (hfV_nn z) ?_
      split_ifs with hlt2
      · have hz_nn : 0 ≤ z := hsigma.trans hz.le
        exact sub_nonneg.mpr (Real.log_le_log (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_right hlt2.le hp.le]))
      · exact le_rfl
    · have hfU0 : fU x = 0 := by rw [hfU_def, ite_eq_right hx]
      split_ifs with hlt2
      · exfalso; linarith
      · exact mul_nonneg (hfV_nn z) le_rfl
  · simp [hfV_def, ite_eq_right hz]

private lemma innerSecrecyConstIntegral_mono {ι : Type*} [Fintype ι]
    {A calA OmegaU : ι → ℝ} {C calC OmegaV p Pmax sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hp : 0 < p) (hPmax : 0 < Pmax) (hpP : p ≤ Pmax) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV)) :
    innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq ≤
      innerSecrecyConstIntegral A calA OmegaU C calC OmegaV Pmax sigmaSq := by
  have _ := isProbabilityMeasure_mixPDF A OmegaU sigmaSq hfU_def hfU_nn hfU_int
  have _ := isProbabilityMeasure_shiftExpPDF C OmegaV sigmaSq hfV_def hfV_nn hfV_int
  rw [← integral_log_sub_prod_eq hOmegaU hOmegaV hp hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc,
    ← integral_log_sub_prod_eq hOmegaU hOmegaV hPmax hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc]
  refine integral_mono_ae
    (integrable_log_sub_prod hOmegaU hOmegaV hp hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc)
    (integrable_log_sub_prod hOmegaU hOmegaV hPmax hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc) ?_
  have hU_supp := ae_gt_of_mixPDF A OmegaU sigmaSq hfU_def
  have hV_supp := ae_gt_of_shiftExpPDF C OmegaV sigmaSq hfV_def
  have h_prod_supp : ∀ᵐ q : ℝ × ℝ
      ∂((volume.withDensity fun x ↦ ENNReal.ofReal (fU x)).prod
        (volume.withDensity fun z ↦ ENNReal.ofReal (fV z))),
      sigmaSq < q.1 ∧ sigmaSq < q.2 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
      (by filter_upwards [hU_supp] with x hx; filter_upwards [hV_supp] with z hz; exact ⟨hx, hz⟩)
  filter_upwards [h_prod_supp] with q ⟨hq1, hq2⟩
  split_ifs with hlt
  · have hq1_pos : 0 < q.1 := hsigma.trans_lt hq1
    have hq2_pos : 0 < q.2 := hsigma.trans_lt hq2
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpP (sub_nonneg.mpr hlt.le)]
  · exact le_rfl

private lemma outer_tail_integrand_eq {ι : Type*} [Fintype ι] {M : ℕ}
    (OmegaPR : Fin M → ℝ) (A calA OmegaU : ι → ℝ) (C calC OmegaV Ip sigmaSq y : ℝ) :
    (-(∑ η : PrimaryBinaryVec M, kappaSign η * primaryRateSum OmegaPR η *
      Real.exp (-primaryRateSum OmegaPR η * y))) *
    ((∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i) -
        calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) -
      C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) =
    -(∑ i : ι, ∑ η : PrimaryBinaryVec M, A i * kappaSign η *
        (OmegaU i * (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) -
         calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
            expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) +
     (C * ∑ i : ι, ∑ η : PrimaryBinaryVec M, calA i * kappaSign η *
        ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) := by
  let g : ℝ := ∑ η : PrimaryBinaryVec M, kappaSign η * primaryRateSum OmegaPR η *
    Real.exp (-primaryRateSum OmegaPR η * y)
  let u₁ : ι → ℝ := fun i ↦ OmegaU i * expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)
  let u₂ : ι → ℝ := fun i ↦ calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
    expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹
  have h1 : g * ∑ i : ι, A i * (u₁ i - u₂ i) =
      ∑ i : ι, ∑ η : PrimaryBinaryVec M, A i * kappaSign η *
        (OmegaU i * (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) -
         calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
            expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g, u₁, u₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    ring
  have h2 : g * (C * ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
      expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) =
      C * ∑ i : ι, ∑ η : PrimaryBinaryVec M, calA i * kappaSign η *
        ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    ring
  rw [neg_mul, mul_sub, sub_eq_add_neg, neg_add, neg_neg, h1, h2]

private lemma outer_tail_integral_J2 {ι : Type*} [Fintype ι] {M : ℕ}
    {OmegaPR : Fin M → ℝ} (hPR : ∀ m, 0 < OmegaPR m)
    (A calA OmegaU : ι → ℝ) (C calC OmegaV Pmax Ip sigmaSq : ℝ)
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hPmax : 0 < Pmax) (hIp : 0 < Ip) (hsigma : 0 ≤ sigmaSq) :
    let Theta := Ip / Pmax
    (∫ y in Ioi Theta, primaryMaxGainPDF OmegaPR y *
      innerSecrecyConstIntegral A calA OmegaU C calC OmegaV (min Pmax (Ip / y)) sigmaSq) =
    -(∑ i : ι, ∑ η : PrimaryBinaryVec M, A i * kappaSign η *
        (OmegaU i * expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq (OmegaU i) -
          calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
            expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq
              ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) +
    (C * ∑ i : ι, ∑ η : PrimaryBinaryVec M, calA i * kappaSign η *
        ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq
          ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) := by
  dsimp only
  let Theta : ℝ := Ip / Pmax
  have hTheta : 0 < Theta := div_pos hIp hPmax
  have hcongr : (∫ y in Ioi Theta, primaryMaxGainPDF OmegaPR y *
      innerSecrecyConstIntegral A calA OmegaU C calC OmegaV (min Pmax (Ip / y)) sigmaSq) =
      ∫ y in Ioi Theta,
        (-(∑ i : ι, ∑ η : PrimaryBinaryVec M, A i * kappaSign η *
            (OmegaU i * (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
              expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) -
             calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
              (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
                expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) +
         (C * ∑ i : ι, ∑ η : PrimaryBinaryVec M, calA i * kappaSign η *
            ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
            (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
              expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hTheta.trans (mem_Ioi.mp hy)
    have hmin : min Pmax (Ip / y) = Ip / y :=
      min_eq_right (le_of_lt ((div_lt_iff₀ hy_pos).mpr (by
        have h := (div_lt_iff₀ hPmax).mp (mem_Ioi.mp hy); linarith)))
    rw [primaryMaxGainPDF_apply, ite_eq_left hy_pos, hmin]
    dsimp [innerSecrecyConstIntegral]
    exact outer_tail_integrand_eq OmegaPR A calA OmegaU C calC OmegaV Ip sigmaSq y
  have hUV_pos : ∀ i : ι, 0 < ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ :=
    fun i ↦ inv_pos.mpr (add_pos (inv_pos.mpr (hOmegaU i)) (inv_pos.mpr hOmegaV))
  have h_int_U : ∀ (i : ι) (η : PrimaryBinaryVec M),
      IntegrableOn (fun y : ℝ ↦
        primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) (Ioi Theta) :=
    fun i η ↦ integrableOn_exp_neg_mul_J1 (primaryRateSum_pos hPR η) hTheta hIp hsigma (hOmegaU i)
  have h_int_UV : ∀ (i : ι) (η : PrimaryBinaryVec M),
      IntegrableOn (fun y : ℝ ↦
        primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) (Ioi Theta) :=
    fun i η ↦ integrableOn_exp_neg_mul_J1 (primaryRateSum_pos hPR η) hTheta hIp hsigma (hUV_pos i)
  have h_sum1_int : IntegrableOn (fun y : ℝ ↦ ∑ i : ι, ∑ η : PrimaryBinaryVec M,
      A i * kappaSign η *
        (OmegaU i * (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) -
         calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
            expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))) (Ioi Theta) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun η _ ↦
        (((h_int_U i η).const_mul (OmegaU i)).sub
          ((h_int_UV i η).const_mul (calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹))).const_mul
          (A i * kappaSign η)
  have h_sum2_int : IntegrableOn (fun y : ℝ ↦ ∑ i : ι, ∑ η : PrimaryBinaryVec M,
      calA i * kappaSign η * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
        (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) (Ioi Theta) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun η _ ↦
        (h_int_UV i η).const_mul (calA i * kappaSign η * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)
  have h_neg1_int : IntegrableOn (fun y : ℝ ↦ -(∑ i : ι, ∑ η : PrimaryBinaryVec M,
      A i * kappaSign η *
        (OmegaU i * (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
          expLogIntegralJ1 (Ip / y) sigmaSq (OmegaU i)) -
         calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          (primaryRateSum OmegaPR η * Real.exp (-primaryRateSum OmegaPR η * y) *
            expLogIntegralJ1 (Ip / y) sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)))) (Ioi Theta) :=
    h_sum1_int.neg
  rw [hcongr, integral_add h_neg1_int (h_sum2_int.const_mul C)]
  congr 1
  · rw [integral_neg, integral_finsetSum Finset.univ]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [integral_const_mul,
          integral_sub ((h_int_U i η).const_mul _) ((h_int_UV i η).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_exp_neg_mul_J1 (primaryRateSum_pos hPR η) hTheta hIp hsigma (hOmegaU i),
          integral_exp_neg_mul_J1 (primaryRateSum_pos hPR η) hTheta hIp hsigma (hUV_pos i)]
      · intro η _
        exact (((h_int_U i η).const_mul _).sub ((h_int_UV i η).const_mul _)).const_mul _
    · intro i _; exact integrable_finsetSum Finset.univ fun η _ ↦
        (((h_int_U i η).const_mul _).sub ((h_int_UV i η).const_mul _)).const_mul _
  · rw [integral_const_mul, integral_finsetSum Finset.univ]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [integral_const_mul,
          integral_exp_neg_mul_J1 (primaryRateSum_pos hPR η) hTheta hIp hsigma (hUV_pos i)]
      · intro η _
        exact (h_int_UV i η).const_mul _
    · intro i _; exact integrable_finsetSum Finset.univ fun η _ ↦
        (h_int_UV i η).const_mul _

private lemma measurable_psi_triple (Pmax Ip : ℝ) :
    Measurable (fun t : (ℝ × ℝ) × ℝ ↦
      if t.1.2 < t.1.1 then
        Real.log (1 + t.1.1 * min Pmax (Ip / t.2)) - Real.log (1 + t.1.2 * min Pmax (Ip / t.2))
      else 0) := by
  have h1 : Measurable (fun t : (ℝ × ℝ) × ℝ ↦ t.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun t : (ℝ × ℝ) × ℝ ↦ t.1.2) := measurable_snd.comp measurable_fst
  have hmin : Measurable (fun y : ℝ ↦ min Pmax (Ip / y)) :=
    measurable_const.min (measurable_const.div measurable_id)
  have h3 : Measurable (fun t : (ℝ × ℝ) × ℝ ↦ min Pmax (Ip / t.2)) := hmin.comp measurable_snd
  have hm1 : Measurable (fun t : (ℝ × ℝ) × ℝ ↦ 1 + t.1.1 * min Pmax (Ip / t.2)) :=
    measurable_const.add (h1.mul h3)
  have hm2 : Measurable (fun t : (ℝ × ℝ) × ℝ ↦ 1 + t.1.2 * min Pmax (Ip / t.2)) :=
    measurable_const.add (h2.mul h3)
  exact Measurable.ite (measurableSet_lt h2 h1)
    ((Real.measurable_log.comp hm1).sub (Real.measurable_log.comp hm2))
    measurable_const

end Inner2DIntegral

section ErgodicExpectations

/-- Asymptotic ($P = P_{\max}$) ergodic secrecy expectation formula for a finite exponential
mixture `U` and shifted exponential `V` independent under `P`. -/
theorem integral_log_sub_mul_const_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {A calA OmegaU : ι → ℝ} {C calC OmegaV Pmax sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hPmax : 0 < Pmax) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV))
    {U V : Ω → ℝ} (hind : IndepFun U V P)
    (hU_law : HasLaw U (volume.withDensity fun x ↦ ENNReal.ofReal (fU x)) P)
    (hV_law : HasLaw V (volume.withDensity fun z ↦ ENNReal.ofReal (fV z)) P) :
    (Real.log 2)⁻¹ * ∫ ω, (if V ω < U ω then
        Real.log (1 + U ω * Pmax) - Real.log (1 + V ω * Pmax) else 0) ∂P =
      Real.logb 2 (Real.exp 1) *
        innerSecrecyConstIntegral A calA OmegaU C calC OmegaV Pmax sigmaSq := by
  let μU : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fU x)
  let μV : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (fV z)
  have _ : IsProbabilityMeasure μU :=
    isProbabilityMeasure_mixPDF A OmegaU sigmaSq hfU_def hfU_nn hfU_int
  have _ : IsProbabilityMeasure μV :=
    isProbabilityMeasure_shiftExpPDF C OmegaV sigmaSq hfV_def hfV_nn hfV_int
  have _ : IsProbabilityMeasure P := hU_law.isProbabilityMeasure
  have hUV_law : HasLaw (fun ω ↦ (U ω, V ω)) (μU.prod μV) P := hind.hasLaw_prod hU_law hV_law
  have hψ_meas := measurable_log_sub_pair Pmax
  have hlogb : (Real.log 2)⁻¹ = Real.logb 2 (Real.exp 1) := by rw [Real.logb, Real.log_exp, one_div]
  rw [hlogb]
  congr 1
  rw [← integral_log_sub_prod_eq hOmegaU hOmegaV hPmax hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc,
    ← hUV_law.map_eq, integral_map hUV_law.aemeasurable hψ_meas.aestronglyMeasurable]

/-- Finite-threshold ($P = \min\{P_{\max}, I_{\mathrm{p}} / G_{\mathrm{p}}\}$) ergodic secrecy
expectation decomposition into the four closed-form integrals
$\mathscr{I}_1 + \mathscr{I}_2 - \mathscr{I}_3 - \mathscr{I}_4$. -/
theorem integral_log_sub_mul_transmitPower_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {M : ℕ} (hM : 1 ≤ M) {OmegaPR : Fin M → ℝ} (hPR : ∀ m, 0 < OmegaPR m)
    {A calA OmegaU : ι → ℝ} {C calC OmegaV Pmax Ip sigmaSq : ℝ}
    (hOmegaU : ∀ i, 0 < OmegaU i) (hOmegaV : 0 < OmegaV)
    (hPmax : 0 < Pmax) (hIp : 0 < Ip) (hsigma : 0 ≤ sigmaSq)
    {fU fV : ℝ → ℝ}
    (hfU_def : ∀ x, fU x = if sigmaSq < x then ∑ i : ι, A i * Real.exp (-x / OmegaU i) else 0)
    (hfU_nn : ∀ x, 0 ≤ fU x)
    (hfU_int : ∫ t in Ioi sigmaSq, fU t = 1)
    (hfU_tail : ∀ x, sigmaSq ≤ x → ∫ t in Ioi x, fU t = ∑ i : ι, calA i * Real.exp (-x / OmegaU i))
    (hfV_def : ∀ z, fV z = if sigmaSq < z then C * Real.exp (-z / OmegaV) else 0)
    (hfV_nn : ∀ z, 0 ≤ fV z)
    (hfV_int : ∫ t in Ioi sigmaSq, fV t = 1)
    (hfV_Ioc : ∀ x, sigmaSq ≤ x → ∫ t in Ioc sigmaSq x, fV t = 1 - calC * Real.exp (-x / OmegaV))
    {U V Gp : Ω → ℝ}
    (hind_uv_gp : IndepFun (fun ω ↦ (U ω, V ω)) Gp P)
    (hind_u_v : IndepFun U V P)
    (hU_law : HasLaw U (volume.withDensity fun x ↦ ENNReal.ofReal (fU x)) P)
    (hV_law : HasLaw V (volume.withDensity fun z ↦ ENNReal.ofReal (fV z)) P)
    (hGp_law : HasLaw Gp (volume.withDensity fun y ↦
      ENNReal.ofReal (primaryMaxGainPDF OmegaPR y)) P) :
    let Theta := Ip / Pmax
    (Real.log 2)⁻¹ * ∫ ω, (if V ω < U ω then
        Real.log (1 + U ω * min Pmax (Ip / Gp ω)) -
          Real.log (1 + V ω * min Pmax (Ip / Gp ω)) else 0) ∂P =
      (-Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * Theta))) *
        ∑ i : ι, A i * (OmegaU i * expLogIntegralJ1 Pmax sigmaSq (OmegaU i) -
          calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
            expLogIntegralJ1 Pmax sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) +
      (-Real.logb 2 (Real.exp 1) *
        ∑ i : ι, ∑ η : PrimaryBinaryVec M, A i * kappaSign η *
          (OmegaU i * expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq (OmegaU i) -
            calC * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
              expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq
                ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹)) -
      (-Real.logb 2 (Real.exp 1) *
        (∑ η : PrimaryBinaryVec M, kappaSign η *
          (1 - Real.exp (-primaryRateSum OmegaPR η * Theta))) * C *
        ∑ i : ι, calA i * ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ1 Pmax sigmaSq ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) -
      (-Real.logb 2 (Real.exp 1) * C *
        ∑ i : ι, ∑ η : PrimaryBinaryVec M, calA i * kappaSign η *
          ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹ *
          expLogIntegralJ2 (primaryRateSum OmegaPR η) Theta Ip sigmaSq
            ((OmegaU i)⁻¹ + OmegaV⁻¹)⁻¹) := by
  dsimp only
  let Theta : ℝ := Ip / Pmax
  have hTheta : 0 < Theta := div_pos hIp hPmax
  have hfGp_meas := measurable_primaryMaxGainPDF OmegaPR
  have hfU_meas := measurable_mixPDF A OmegaU sigmaSq hfU_def
  have hfV_meas := measurable_shiftExpPDF C OmegaV sigmaSq hfV_def
  let μU : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fU x)
  let μV : Measure ℝ := volume.withDensity fun z ↦ ENNReal.ofReal (fV z)
  let μGp : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (primaryMaxGainPDF OmegaPR y)
  have _ : IsProbabilityMeasure μU :=
    isProbabilityMeasure_mixPDF A OmegaU sigmaSq hfU_def hfU_nn hfU_int
  have _ : IsProbabilityMeasure μV :=
    isProbabilityMeasure_shiftExpPDF C OmegaV sigmaSq hfV_def hfV_nn hfV_int
  have _ : IsProbabilityMeasure μGp := isProbabilityMeasure_withDensity_of_Ioi
    (primaryMaxGainPDF_nonneg hPR)
    (fun y hy ↦ by rw [primaryMaxGainPDF_apply, ite_eq_right (not_lt.mpr hy)])
    (integral_primaryMaxGainPDF_Ioi hM hPR)
  have _ : IsProbabilityMeasure P := hU_law.isProbabilityMeasure
  have hUV_law : HasLaw (fun ω ↦ (U ω, V ω)) (μU.prod μV) P := hind_u_v.hasLaw_prod hU_law hV_law
  have hTriple_law : HasLaw (fun ω ↦ ((U ω, V ω), Gp ω)) ((μU.prod μV).prod μGp) P :=
    hind_uv_gp.hasLaw_prod hUV_law hGp_law
  have hU_supp : ∀ᵐ x ∂μU, sigmaSq < x := ae_gt_of_mixPDF A OmegaU sigmaSq hfU_def
  have hV_supp : ∀ᵐ z ∂μV, sigmaSq < z := ae_gt_of_shiftExpPDF C OmegaV sigmaSq hfV_def
  have h_prod_supp : ∀ᵐ q : ℝ × ℝ ∂(μU.prod μV), sigmaSq < q.1 ∧ sigmaSq < q.2 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
      (by filter_upwards [hU_supp] with x hx; filter_upwards [hV_supp] with z hz; exact ⟨hx, hz⟩)
  let g_inner : ℝ → ℝ := fun p ↦
    innerSecrecyConstIntegral A calA OmegaU C calC OmegaV p sigmaSq
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun t ↦
    if t.1.2 < t.1.1 then
      Real.log (1 + t.1.1 * min Pmax (Ip / t.2)) - Real.log (1 + t.1.2 * min Pmax (Ip / t.2))
    else 0
  have hΨ_meas : Measurable Ψ := measurable_psi_triple Pmax Ip
  let Ψ_swap : ℝ × (ℝ × ℝ) → ℝ := fun s ↦ Ψ (s.2, s.1)
  have hΨ_swap_meas : Measurable Ψ_swap :=
    hΨ_meas.comp (measurable_snd.prodMk measurable_fst)
  have hΨ_swap_int : Integrable Ψ_swap (μGp.prod (μU.prod μV)) := by
    rw [integrable_prod_iff hΨ_swap_meas.aestronglyMeasurable]
    have hGp_supp : ∀ᵐ y ∂μGp, 0 < y := ae_gt_of_primaryMaxGainPDF OmegaPR
    refine ⟨?_, ?_⟩
    · filter_upwards [hGp_supp] with y hy
      have hp_pos : 0 < min Pmax (Ip / y) := lt_min hPmax (div_pos hIp hy)
      exact integrable_log_sub_prod hOmegaU hOmegaV hp_pos hsigma
        hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
    · refine (integrable_const (g_inner Pmax)).mono'
        hΨ_swap_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hGp_supp] with y hy
      have hp_pos : 0 < min Pmax (Ip / y) := lt_min hPmax (div_pos hIp hy)
      have h_nonneg : ∀ q : ℝ × ℝ, sigmaSq < q.1 → sigmaSq < q.2 → 0 ≤ Ψ (q, y) := by
        intro q hq1 hq2; dsimp [Ψ]; split_ifs with hlt
        · have hq1_pos : 0 < q.1 := hsigma.trans_lt hq1
          have hq2_pos : 0 < q.2 := hsigma.trans_lt hq2
          exact sub_nonneg.mpr (Real.log_le_log (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_right hlt.le hp_pos.le]))
        · exact le_rfl
      have hnorm_int : (∫ q, ‖Ψ (q, y)‖ ∂(μU.prod μV)) = ∫ q, Ψ (q, y) ∂(μU.prod μV) := by
        refine integral_congr_ae ?_
        filter_upwards [h_prod_supp] with q ⟨hq1, hq2⟩
        exact Real.norm_of_nonneg (h_nonneg q hq1 hq2)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        hnorm_int,
        integral_log_sub_prod_eq hOmegaU hOmegaV hp_pos hsigma
          hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc]
      exact innerSecrecyConstIntegral_mono hOmegaU hOmegaV hp_pos hPmax (min_le_left _ _) hsigma
        hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc
  have hΨ_int_triple : Integrable Ψ ((μU.prod μV).prod μGp) :=
    (Measure.measurePreserving_swap (μ := μU.prod μV) (ν := μGp)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hΨ_swap_int
  have h_expect_eq : (∫ ω, if V ω < U ω then
        Real.log (1 + U ω * min Pmax (Ip / Gp ω)) -
          Real.log (1 + V ω * min Pmax (Ip / Gp ω)) else 0 ∂P) =
      ∫ y in Ioi 0, primaryMaxGainPDF OmegaPR y * g_inner (min Pmax (Ip / y)) := by
    have h1 : (∫ ω, Ψ ((U ω, V ω), Gp ω) ∂P) = ∫ t, Ψ t ∂((μU.prod μV).prod μGp) := by
      rw [← hTriple_law.map_eq, integral_map hTriple_law.aemeasurable hΨ_meas.aestronglyMeasurable]
    change (∫ ω, Ψ ((U ω, V ω), Gp ω) ∂P) = _
    rw [h1, integral_prod_symm Ψ hΨ_int_triple,
      TauCeti.Probability.integral_withDensity_ofReal hfGp_meas.aemeasurable
        (ae_of_all _ (primaryMaxGainPDF_nonneg hPR)),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    simp only [smul_eq_mul, indicator]
    by_cases hy : 0 < y
    · simp only [mem_Ioi.mpr hy, ↓reduceIte]
      rw [integral_log_sub_prod_eq hOmegaU hOmegaV (lt_min hPmax (div_pos hIp hy)) hsigma
        hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc]
    · have hnot : y ∉ Ioi 0 := fun h ↦ hy (mem_Ioi.mp h)
      simp only [hnot, ↓reduceIte]
      rw [primaryMaxGainPDF_apply, ite_eq_right hy]; simp
  have h_g_eq : EqOn (fun y : ℝ ↦ g_inner (min Pmax (Ip / y)))
      (fun y : ℝ ↦ ∫ q, Ψ (q, y) ∂(μU.prod μV)) (Ioi 0) := fun y hy ↦
    (integral_log_sub_prod_eq hOmegaU hOmegaV (lt_min hPmax (div_pos hIp hy)) hsigma
      hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc).symm
  have h_g_meas : AEStronglyMeasurable (fun y : ℝ ↦ g_inner (min Pmax (Ip / y)))
      (volume.restrict (Ioi 0)) :=
    hΨ_swap_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (h_g_eq hy).symm)
  have h_outer_int : IntegrableOn (fun y : ℝ ↦ primaryMaxGainPDF OmegaPR y *
      g_inner (min Pmax (Ip / y))) (Ioi 0) := by
    refine ((integrable_primaryMaxGainPDF hPR).integrableOn.mul_const (g_inner Pmax)).mono'
      (hfGp_meas.aestronglyMeasurable.mul h_g_meas)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hp_pos : 0 < min Pmax (Ip / y) := lt_min hPmax (div_pos hIp hy)
    rw [Real.norm_of_nonneg (mul_nonneg (primaryMaxGainPDF_nonneg hPR y)
      (innerSecrecyConstIntegral_nonneg hOmegaU hOmegaV hp_pos hsigma
        hfU_def hfU_nn hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc))]
    exact mul_le_mul_of_nonneg_left
      (innerSecrecyConstIntegral_mono hOmegaU hOmegaV hp_pos hPmax (min_le_left _ _) hsigma
        hfU_def hfU_nn hfU_int hfU_tail hfV_def hfV_nn hfV_int hfV_Ioc)
      (primaryMaxGainPDF_nonneg hPR y)
  rw [h_expect_eq, ← Ioc_union_Ioi_eq_Ioi hTheta.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h_outer_int.mono_set Ioc_subset_Ioi_self) (h_outer_int.mono_set (Ioi_subset_Ioi hTheta.le))]
  have h_part1 : (∫ y in Ioc 0 Theta, primaryMaxGainPDF OmegaPR y * g_inner (min Pmax (Ip / y))) =
      -(∑ η : PrimaryBinaryVec M,
        kappaSign η * (1 - Real.exp (-primaryRateSum OmegaPR η * Theta))) *
        g_inner Pmax := by
    have hcongr : (∫ y in Ioc 0 Theta, primaryMaxGainPDF OmegaPR y * g_inner (min Pmax (Ip / y))) =
        (∫ y in Ioc 0 Theta, primaryMaxGainPDF OmegaPR y) * g_inner Pmax := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hmin : min Pmax (Ip / y) = Pmax :=
        min_eq_left ((le_div_iff₀ hy.1).mpr (by
          have := (le_div_iff₀ hPmax).mp hy.2; nlinarith))
      rw [hmin]
    rw [hcongr, integral_primaryMaxGainPDF_Ioc hM hPR hTheta.le, primaryMaxGainCDF_apply,
      ite_eq_left hTheta.le]
    have hsum_id :
        1 + ∑ η : PrimaryBinaryVec M, kappaSign η * Real.exp (-primaryRateSum OmegaPR η * Theta) =
        -(∑ η : PrimaryBinaryVec M,
          kappaSign η * (1 - Real.exp (-primaryRateSum OmegaPR η * Theta))) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_kappaSign_eq_neg_one hM]
      ring
    rw [hsum_id]
  have h_part2 := outer_tail_integral_J2 hPR A calA OmegaU C calC OmegaV Pmax Ip sigmaSq
    hOmegaU hOmegaV hPmax hIp hsigma
  rw [h_part1, h_part2]
  have hlogb : (Real.log 2)⁻¹ = Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div]
  rw [hlogb]
  dsimp [g_inner, innerSecrecyConstIntegral]
  ring

end ErgodicExpectations

end Papers.arxiv_2105_07398
