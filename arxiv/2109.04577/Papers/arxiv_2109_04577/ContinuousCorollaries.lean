module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2109_04577.ContinuousJointLaws
public import Papers.arxiv_2109_04577.ContinuousMarginals
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Continuous Marginal Record Laws (Corollaries 1–4) and Uniform(0, 1) Instantiation

For an independent and identically distributed real sequence `Y : ℕ → Ω → ℝ` whose common
probability law `μ` admits a nonnegative Lebesgue density `f` (`μ = volume.withDensity (fun t ↦
ENNReal.ofReal (f t))`), this module combines the simultaneous joint record laws of Propositions 1
and 2 (`ContinuousJointLaws.lean`) with the marginal integral identities and coordinate-projection
transfer theorem (`ContinuousMarginals.lean`) to establish:

1. **Measurability and almost-everywhere nonnegativity of the six marginal densities**:
   `continuousInitialUpper2PDF`, `continuousLower2Upper2PDF`, `continuousInitialUpper2Upper3PDF`,
   `continuousLower2Upper3PDF`, `continuousLower3Upper2PDF`, and `continuousLower3Upper3PDF`.
2. **Section 2.1.2 `(i)` and Corollary 1**:
   `HasLaw`, `HasPDF`, and `pdf =ᵐ[volume]` identifications for `(Y 0, Y^{(2)})` and
   `(Y_{(2)}, Y^{(2)})`.
3. **Section 2.2.2 `(i)` and Corollaries 2–4**:
   `HasLaw`, `HasPDF`, and `pdf =ᵐ[volume]` identifications for `(Y 0, Y^{(2)}, Y^{(3)})`,
   `(Y_{(2)}, Y^{(3)})`, `(Y_{(3)}, Y^{(2)})`, and `(Y_{(3)}, Y^{(3)})`.
4. **Intended-domain non-vacuity (`exists_continuous_iid_uniform_with_record_laws`)**:
   concrete instantiation on `Ω = ℕ → ℝ` equipped with the infinite product of
   `TauCeti.Probability.uniformMeasure 0 1`, witnessing joint satisfiability of all hypotheses and
   conclusions of Propositions 1–2 and Corollaries 1–4 together with strict interior positivity of
   the joint and marginal densities.

## Main declarations

- Marginal density measurability and a.e.-nonnegativity:
  `aemeasurable_continuousInitialUpper2PDF`, `ae_nonneg_continuousInitialUpper2PDF`,
  `aemeasurable_continuousLower2Upper2PDF`, `ae_nonneg_continuousLower2Upper2PDF`,
  `aemeasurable_continuousInitialUpper2Upper3PDF`, `ae_nonneg_continuousInitialUpper2Upper3PDF`,
  `aemeasurable_continuousLower2Upper3PDF`, `ae_nonneg_continuousLower2Upper3PDF`,
  `aemeasurable_continuousLower3Upper2PDF`, `ae_nonneg_continuousLower3Upper2PDF`,
  `aemeasurable_continuousLower3Upper3PDF`, `ae_nonneg_continuousLower3Upper3PDF`.
- Probability laws from `Z₂` (Section 2.1.2 `(i)` and Corollary 1):
  `hasLaw_initial_upperRecordVal_one_of_eq_withDensity`,
  `hasPDF_initial_upperRecordVal_one_of_eq_withDensity`, `pdf_initial_upperRecordVal_one_ae_eq`,
  `hasLaw_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity`,
  `hasPDF_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity`,
  `pdf_lowerRecordVal_one_upperRecordVal_one_ae_eq`.
- Probability laws from `Z₃` (Section 2.2.2 `(i)` and Corollaries 2–4):
  `hasLaw_initial_upperRecordVal_one_two_of_eq_withDensity`,
  `hasPDF_initial_upperRecordVal_one_two_of_eq_withDensity`,
  `pdf_initial_upperRecordVal_one_two_ae_eq`,
  `hasLaw_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity`,
  `hasPDF_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity`,
  `pdf_lowerRecordVal_one_upperRecordVal_two_ae_eq`,
  `hasLaw_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity`,
  `hasPDF_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity`,
  `pdf_lowerRecordVal_two_upperRecordVal_one_ae_eq`,
  `hasLaw_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity`,
  `hasPDF_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity`,
  `pdf_lowerRecordVal_two_upperRecordVal_two_ae_eq`.
- Intended-domain non-vacuity: `exists_continuous_iid_uniform_with_record_laws`.

## Source correspondence

- Section 2.1.2 `(i)` and Corollary 1.
- Section 2.2.2 `(i)` and Corollaries 2–4.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Measurability and Almost-Everywhere Nonnegativity of Marginal Record Densities -/

section MarginalDensityRegularity

private lemma ae_prod2 {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ q : ℝ × ℝ ∂volume, P q.1 ∧ P q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hP).and (Measure.quasiMeasurePreserving_snd.ae hP)

private lemma ae_prod3 {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ q : ℝ × ℝ × ℝ ∂volume, P q.1 ∧ P q.2.1 ∧ P q.2.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hP).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_prod2 hP))

private lemma cdf_nonneg' (μ : Measure ℝ) (t : ℝ) : 0 ≤ cdf μ t :=
  ProbabilityTheory.cdf_nonneg μ t

private lemma one_sub_cdf_nonneg' (μ : Measure ℝ) (t : ℝ) :
    0 ≤ 1 - cdf μ t :=
  sub_nonneg.mpr (cdf_le_one μ t)

private lemma log_div_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.log (b / a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact Real.log_nonneg ((one_le_div ha_pos).mpr hab)

private lemma log_div_nonpos_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.log (a / b) ≤ 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hb_pos : 0 < b := ha_pos.trans_le hab
    exact Real.log_nonpos (div_pos ha_pos hb_pos).le ((div_le_one hb_pos).mpr hab)

private lemma aemeasurable_mul_pair {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ f q.1 * f q.2) volume :=
  (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private lemma aemeasurable_setIntegral_Ioo_kernel {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) {K : ℝ → ℝ → ℝ → ℝ}
    (hK : Measurable fun p : (ℝ × ℝ) × ℝ ↦ K (cdf μ p.1.1) (cdf μ p.1.2) (cdf μ p.2)) :
    AEMeasurable (fun q : ℝ × ℝ ↦
      ∫ x in Ioo q.1 q.2,
        f x / (cdf μ x * (1 - cdf μ x)) * K (cdf μ q.1) (cdf μ q.2) (cdf μ x)) volume := by
  let U : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 < p.2 ∧ p.2 < p.1.2}
  have hU : MeasurableSet U :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hFx : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.2 :=
    (monotone_cdf μ).measurable.comp measurable_snd
  have hbody : AEMeasurable
      (U.indicator fun p : (ℝ × ℝ) × ℝ ↦
        f p.2 / (cdf μ p.2 * (1 - cdf μ p.2)) * K (cdf μ p.1.1) (cdf μ p.1.2) (cdf μ p.2))
      ((volume : Measure (ℝ × ℝ)).prod volume) := by
    have hfx : AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ f p.2)
        ((volume : Measure (ℝ × ℝ)).prod volume) :=
      hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact ((hfx.div (hFx.mul (measurable_const.sub hFx)).aemeasurable).mul
      hK.aemeasurable).indicator hU
  have hint_eq : (fun q : ℝ × ℝ ↦
        ∫ x in Ioo q.1 q.2,
          f x / (cdf μ x * (1 - cdf μ x)) * K (cdf μ q.1) (cdf μ q.2) (cdf μ x)) =
      fun q : ℝ × ℝ ↦ ∫ x,
        U.indicator (fun p : (ℝ × ℝ) × ℝ ↦
          f p.2 / (cdf μ p.2 * (1 - cdf μ p.2)) * K (cdf μ p.1.1) (cdf μ p.1.2) (cdf μ p.2))
          (q, x) := by
    ext q
    exact (integral_indicator measurableSet_Ioo).symm
  rw [hint_eq]
  exact hbody.aestronglyMeasurable.integral_prod_right'.aemeasurable

/-- `volume`-almost-everywhere measurability of `continuousInitialUpper2PDF` on `ℝ × ℝ`. -/
theorem aemeasurable_continuousInitialUpper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ continuousInitialUpper2PDF f (cdf μ) q.1 q.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun q : ℝ × ℝ ↦ continuousInitialUpper2PDF f (cdf μ) q.1 q.2) =
      {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ f q.1 / (1 - cdf μ q.1) * f q.2 := by
    ext q; rw [continuousInitialUpper2PDF_def]
    by_cases hq : q.1 < q.2 <;> simp [hq]
  have hF1 : Measurable fun q : ℝ × ℝ ↦ 1 - cdf μ q.1 :=
    measurable_const.sub ((monotone_cdf μ).measurable.comp measurable_fst)
  rw [heq]
  exact (((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).div
    hF1.aemeasurable).mul
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousInitialUpper2PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousInitialUpper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ continuousInitialUpper2PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod2 hnn] with q ⟨h1, h2⟩
  rw [continuousInitialUpper2PDF_def]
  split_ifs
  · exact mul_nonneg (div_nonneg h1 (one_sub_cdf_nonneg' μ q.1)) h2
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of `continuousLower2Upper2PDF` on `ℝ × ℝ`. -/
theorem aemeasurable_continuousLower2Upper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ continuousLower2Upper2PDF f (cdf μ) q.1 q.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun q : ℝ × ℝ ↦ continuousLower2Upper2PDF f (cdf μ) q.1 q.2) =
      {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ f q.1 * f q.2 *
        (Real.log (cdf μ q.2 / cdf μ q.1) + Real.log ((1 - cdf μ q.1) / (1 - cdf μ q.2))) := by
    ext q; rw [continuousLower2Upper2PDF_def]
    by_cases hq : q.1 < q.2 <;> simp [hq]
  have hF1 : Measurable fun q : ℝ × ℝ ↦ cdf μ q.1 :=
    (monotone_cdf μ).measurable.comp measurable_fst
  have hF2 : Measurable fun q : ℝ × ℝ ↦ cdf μ q.2 :=
    (monotone_cdf μ).measurable.comp measurable_snd
  have hlog : Measurable fun q : ℝ × ℝ ↦
      Real.log (cdf μ q.2 / cdf μ q.1) + Real.log ((1 - cdf μ q.1) / (1 - cdf μ q.2)) := by
    fun_prop
  rw [heq]
  exact ((aemeasurable_mul_pair hf).mul hlog.aemeasurable).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousLower2Upper2PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousLower2Upper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ continuousLower2Upper2PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod2 hnn] with q ⟨h1, h2⟩
  rw [continuousLower2Upper2PDF_def]
  split_ifs with hq
  · have hmono : cdf μ q.1 ≤ cdf μ q.2 := monotone_cdf μ hq.le
    exact mul_nonneg (mul_nonneg h1 h2)
      (add_nonneg (log_div_nonneg_of_le (cdf_nonneg' μ q.1) hmono)
        (log_div_nonneg_of_le (one_sub_cdf_nonneg' μ q.2) (sub_le_sub_left hmono 1)))
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of `continuousInitialUpper2Upper3PDF` on
`ℝ × ℝ × ℝ`. -/
theorem aemeasurable_continuousInitialUpper2Upper3PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ × ℝ ↦
      continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2) volume := by
  let S : Set (ℝ × ℝ × ℝ) := {q | q.1 < q.2.1 ∧ q.2.1 < q.2.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have heq : (fun q : ℝ × ℝ × ℝ ↦ continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2) =
      S.indicator fun q ↦
        f q.1 * f q.2.1 * f q.2.2 / ((1 - cdf μ q.1) * (1 - cdf μ q.2.1)) := by
    ext q; rw [continuousInitialUpper2Upper3PDF_def]
    by_cases hq : q.1 < q.2.1 ∧ q.2.1 < q.2.2 <;> simp [S, Set.mem_ofPred_eq, hq]
  have hden : Measurable fun q : ℝ × ℝ × ℝ ↦ (1 - cdf μ q.1) * (1 - cdf μ q.2.1) :=
    (measurable_const.sub ((monotone_cdf μ).measurable.comp measurable_fst)).mul
      (measurable_const.sub
        ((monotone_cdf μ).measurable.comp (measurable_fst.comp measurable_snd)))
  have hnum : AEMeasurable (fun q : ℝ × ℝ × ℝ ↦ f q.1 * f q.2.1 * f q.2.2) volume :=
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hf.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd))).mul
      (hf.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd))
  rw [heq]
  exact (hnum.div hden.aemeasurable).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousInitialUpper2Upper3PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousInitialUpper2Upper3PDF {μ : Measure ℝ}
    {f : ℝ → ℝ} (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ × ℝ ↦
      continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2 := by
  filter_upwards [ae_prod3 hnn] with q ⟨h1, h2, h3⟩
  rw [continuousInitialUpper2Upper3PDF_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3)
      (mul_nonneg (one_sub_cdf_nonneg' μ q.1) (one_sub_cdf_nonneg' μ q.2.1))
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of `continuousLower2Upper3PDF` on `ℝ × ℝ`. -/
theorem aemeasurable_continuousLower2Upper3PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ continuousLower2Upper3PDF f (cdf μ) q.1 q.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun q : ℝ × ℝ ↦ continuousLower2Upper3PDF f (cdf μ) q.1 q.2) =
      {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ -(f q.1 * f q.2 *
        ∫ x in Ioo q.1 q.2,
          f x / (cdf μ x * (1 - cdf μ x)) * Real.log ((1 - cdf μ q.2) / (1 - cdf μ x))) := by
    ext q; rw [continuousLower2Upper3PDF_def]
    by_cases hq : q.1 < q.2 <;> simp [hq]
  have hFz : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.1.2 :=
    (monotone_cdf μ).measurable.comp (measurable_snd.comp measurable_fst)
  have hFx : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.2 :=
    (monotone_cdf μ).measurable.comp measurable_snd
  have hint := aemeasurable_setIntegral_Ioo_kernel (μ := μ) hf
    (K := fun _ Fz Fx ↦ Real.log ((1 - Fz) / (1 - Fx))) (by fun_prop)
  rw [heq]
  exact ((aemeasurable_mul_pair hf).mul hint).neg.indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousLower2Upper3PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousLower2Upper3PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ continuousLower2Upper3PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod2 hnn] with q ⟨h1, h2⟩
  rw [Pi.zero_apply, continuousLower2Upper3PDF_def]
  split_ifs
  · rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hfx (mul_nonneg (cdf_nonneg' μ x) (one_sub_cdf_nonneg' μ x)))
      (log_div_nonpos_of_le (one_sub_cdf_nonneg' μ q.2)
        (sub_le_sub_left (monotone_cdf μ hx.2.le) 1))
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of `continuousLower3Upper2PDF` on `ℝ × ℝ`. -/
theorem aemeasurable_continuousLower3Upper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ continuousLower3Upper2PDF f (cdf μ) q.1 q.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun q : ℝ × ℝ ↦ continuousLower3Upper2PDF f (cdf μ) q.1 q.2) =
      {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ -(f q.1 * f q.2 *
        ∫ x in Ioo q.1 q.2,
          f x / (cdf μ x * (1 - cdf μ x)) * Real.log (cdf μ q.1 / cdf μ x)) := by
    ext q; rw [continuousLower3Upper2PDF_def]
    by_cases hq : q.1 < q.2 <;> simp [hq]
  have hFy : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.1.1 :=
    (monotone_cdf μ).measurable.comp (measurable_fst.comp measurable_fst)
  have hFx : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.2 :=
    (monotone_cdf μ).measurable.comp measurable_snd
  have hint := aemeasurable_setIntegral_Ioo_kernel (μ := μ) hf
    (K := fun Fy _ Fx ↦ Real.log (Fy / Fx)) (by fun_prop)
  rw [heq]
  exact ((aemeasurable_mul_pair hf).mul hint).neg.indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousLower3Upper2PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousLower3Upper2PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ continuousLower3Upper2PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod2 hnn] with q ⟨h1, h2⟩
  rw [Pi.zero_apply, continuousLower3Upper2PDF_def]
  split_ifs
  · rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hfx (mul_nonneg (cdf_nonneg' μ x) (one_sub_cdf_nonneg' μ x)))
      (log_div_nonpos_of_le (cdf_nonneg' μ q.1) (monotone_cdf μ hx.1.le))
  · exact le_rfl

/-- `volume`-almost-everywhere measurability of `continuousLower3Upper3PDF` on `ℝ × ℝ`. -/
theorem aemeasurable_continuousLower3Upper3PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    AEMeasurable (fun q : ℝ × ℝ ↦ continuousLower3Upper3PDF f (cdf μ) q.1 q.2) volume := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun q : ℝ × ℝ ↦ continuousLower3Upper3PDF f (cdf μ) q.1 q.2) =
      {q : ℝ × ℝ | q.1 < q.2}.indicator fun q ↦ f q.1 * f q.2 *
        ∫ x in Ioo q.1 q.2,
          f x / (cdf μ x * (1 - cdf μ x)) *
            (Real.log (cdf μ q.1 / cdf μ x) * Real.log ((1 - cdf μ q.2) / (1 - cdf μ x))) := by
    ext q; rw [continuousLower3Upper3PDF_def]
    by_cases hq : q.1 < q.2
    · simp only [hq, ↓reduceIte, mem_ofPred_eq, indicator_of_mem, mul_assoc]
    · simp [hq]
  have hFy : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.1.1 :=
    (monotone_cdf μ).measurable.comp (measurable_fst.comp measurable_fst)
  have hFz : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.1.2 :=
    (monotone_cdf μ).measurable.comp (measurable_snd.comp measurable_fst)
  have hFx : Measurable fun p : (ℝ × ℝ) × ℝ ↦ cdf μ p.2 :=
    (monotone_cdf μ).measurable.comp measurable_snd
  have hint := aemeasurable_setIntegral_Ioo_kernel (μ := μ) hf
    (K := fun Fy Fz Fx ↦ Real.log (Fy / Fx) * Real.log ((1 - Fz) / (1 - Fx))) (by fun_prop)
  rw [heq]
  exact ((aemeasurable_mul_pair hf).mul hint).indicator hS

/-- `volume`-almost-everywhere nonnegativity of `continuousLower3Upper3PDF` when
`0 ≤ᵐ[volume] f`. -/
theorem ae_nonneg_continuousLower3Upper3PDF {μ : Measure ℝ} {f : ℝ → ℝ}
    (hnn : 0 ≤ᵐ[volume] f) :
    0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ continuousLower3Upper3PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod2 hnn] with q ⟨h1, h2⟩
  rw [continuousLower3Upper3PDF_def]
  split_ifs
  · refine mul_nonneg (mul_nonneg h1 h2) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    rw [mul_assoc]
    exact mul_nonneg (div_nonneg hfx (mul_nonneg (cdf_nonneg' μ x) (one_sub_cdf_nonneg' μ x)))
      (mul_nonneg_of_nonpos_of_nonpos
        (log_div_nonpos_of_le (cdf_nonneg' μ q.1) (monotone_cdf μ hx.1.le))
        (log_div_nonpos_of_le (one_sub_cdf_nonneg' μ q.2)
          (sub_le_sub_left (monotone_cdf μ hx.2.le) 1)))
  · exact le_rfl

end MarginalDensityRegularity

/-! ### 2. Volume-Preserving Coordinate Decompositions -/

section CoordinateEquivalences

private lemma measurePreserving_prodComm_volume {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)] :
    MeasurePreserving (MeasurableEquiv.prodComm : α × β ≃ᵐ β × α) volume volume :=
  Measure.measurePreserving_swap

private lemma measurePreserving_prodCongr_volume {α β γ δ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ] [MeasureSpace δ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure γ)]
    {e₁ : α ≃ᵐ β} {e₂ : γ ≃ᵐ δ}
    (h₁ : MeasurePreserving e₁ volume volume) (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (e₁.prodCongr e₂) volume volume :=
  h₁.prod h₂

private def pull2nd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    α × (β × γ) ≃ᵐ β × (α × γ) :=
  MeasurableEquiv.prodAssoc.symm.trans <|
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl γ)).trans
      MeasurableEquiv.prodAssoc

private lemma measurePreserving_pull2nd {α β γ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (pull2nd : α × (β × γ) ≃ᵐ β × (α × γ)) volume volume :=
  (measurePreserving_prodAssoc volume volume volume).comp <|
    (measurePreserving_prodCongr_volume measurePreserving_prodComm_volume
      (MeasurePreserving.id volume)).comp
      (measurePreserving_prodAssoc volume volume volume).symm

private def pull3rd {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    α × (β × (γ × δ)) ≃ᵐ γ × (α × (β × δ)) :=
  ((MeasurableEquiv.refl α).prodCongr pull2nd).trans pull2nd

private lemma measurePreserving_pull3rd {α β γ δ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ] [MeasureSpace δ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] [SigmaFinite (volume : Measure δ)] :
    MeasurePreserving (pull3rd : α × (β × (γ × δ)) ≃ᵐ γ × (α × (β × δ))) volume volume :=
  measurePreserving_pull2nd.comp
    (measurePreserving_prodCongr_volume (MeasurePreserving.id volume) measurePreserving_pull2nd)

private def pullLast3 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] :
    α × (β × γ) ≃ᵐ γ × (α × β) :=
  ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm).trans pull2nd

private lemma measurePreserving_pullLast3 {α β γ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (pullLast3 : α × (β × γ) ≃ᵐ γ × (α × β)) volume volume :=
  measurePreserving_pull2nd.comp
    (measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
      measurePreserving_prodComm_volume)

private def pullLast4 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] :
    α × (β × (γ × δ)) ≃ᵐ δ × (α × (β × γ)) :=
  ((MeasurableEquiv.refl α).prodCongr pullLast3).trans pull2nd

private lemma measurePreserving_pullLast4 {α β γ δ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ] [MeasureSpace δ]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    [SigmaFinite (volume : Measure γ)] [SigmaFinite (volume : Measure δ)] :
    MeasurePreserving (pullLast4 : α × (β × (γ × δ)) ≃ᵐ δ × (α × (β × γ))) volume volume :=
  measurePreserving_pull2nd.comp
    (measurePreserving_prodCongr_volume (MeasurePreserving.id volume) measurePreserving_pullLast3)

private lemma hasLaw_proj_withDensity
    {Ω E α β : Type*} [MeasurableSpace Ω] [MeasureSpace E] [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E} {W : Ω → α}
    {g : E → ℝ} {h : α → ℝ} {e : E ≃ᵐ α × β}
    (hZ : HasLaw Z (volume.withDensity fun q ↦ ENNReal.ofReal (g q)) P)
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    (he : MeasurePreserving e volume volume)
    (hW : ∀ ω, (e (Z ω)).1 = W ω)
    (hh : (fun a ↦ ∫ b, g (e.symm (a, b))) =ᵐ[volume] h)
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) :
    HasLaw W (volume.withDensity fun a ↦ ENNReal.ofReal (h a)) P := by
  have hcomp : Prod.fst ∘ e ∘ Z = W := funext hW
  exact hcomp ▸ hasLaw_comp_fst_withDensity_of_measurePreserving hZ hg_meas hg_nn he hh hh_meas
    hh_nn

end CoordinateEquivalences

/-! ### 3. Section 2.1.2 `(i)` and Corollary 1 — Marginal Laws from `Z₂` -/

section LawsFromZ2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

/-- **Section 2.1.2 `(i)`**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common Lebesgue density
`f`, `(Y 0, Y^{(2)}) = (Y 0, upperRecordVal Y 1)` has joint Lebesgue density
`continuousInitialUpper2PDF f (cdf μ)`. -/
theorem hasLaw_initial_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (continuousInitialUpper2PDF f (cdf μ) q.1 q.2)) P := by
  let e : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_prodAssoc volume volume volume).symm.comp
      (measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
        measurePreserving_prodComm_volume)
  exact hasLaw_proj_withDensity
    (hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn hindep hlaw)
    (aemeasurable_continuousJointRecordPDF2 hf) (ae_nonneg_continuousJointRecordPDF2 hnn) he
    (fun ω ↦ by rw [jointRecordVec2_def]; rfl)
    (ae_integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF hμ hf hnn)
    (aemeasurable_continuousInitialUpper2PDF hf) (ae_nonneg_continuousInitialUpper2PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for `(Y 0, upperRecordVal Y 1)`. -/
theorem hasPDF_initial_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousInitialUpper2PDF hf).ennreal_ofReal
    (hasLaw_initial_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of `(Y 0, upperRecordVal Y 1)` with
`ENNReal.ofReal (continuousInitialUpper2PDF f (cdf μ) · ·)`. -/
theorem pdf_initial_upperRecordVal_one_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1)) P volume =ᵐ[volume]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (continuousInitialUpper2PDF f (cdf μ) q.1 q.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousInitialUpper2PDF hf).ennreal_ofReal
    (hasLaw_initial_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- **Corollary 1**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common
Lebesgue density `f`, `(Y_{(2)}, Y^{(2)}) = (lowerRecordVal Y 1, upperRecordVal Y 1)` has joint
Lebesgue density `continuousLower2Upper2PDF f (cdf μ)`. -/
theorem hasLaw_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (continuousLower2Upper2PDF f (cdf μ) q.1 q.2)) P :=
  hasLaw_proj_withDensity (e := MeasurableEquiv.prodComm)
    (hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn hindep hlaw)
    (aemeasurable_continuousJointRecordPDF2 hf) (ae_nonneg_continuousJointRecordPDF2 hnn)
    measurePreserving_prodComm_volume (fun ω ↦ by rw [jointRecordVec2_def]; rfl)
    (ae_integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF hμ hf hnn)
    (aemeasurable_continuousLower2Upper2PDF hf) (ae_nonneg_continuousLower2Upper2PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for
`(lowerRecordVal Y 1, upperRecordVal Y 1)`. -/
theorem hasPDF_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1)) P
      volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousLower2Upper2PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of
`(lowerRecordVal Y 1, upperRecordVal Y 1)` with
`ENNReal.ofReal (continuousLower2Upper2PDF f (cdf μ) · ·)`. -/
theorem pdf_lowerRecordVal_one_upperRecordVal_one_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 1)) P
        volume =ᵐ[volume]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (continuousLower2Upper2PDF f (cdf μ) q.1 q.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousLower2Upper2PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

end LawsFromZ2

/-! ### 4. Section 2.2.2 `(i)` and Corollaries 2–4 — Marginal Laws from `Z₃` -/

section LawsFromZ3

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

private lemma hasLaw_proj_jointRecordVec3
    {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {W : Ω → α} {h : α → ℝ} {e : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) ≃ᵐ α × β}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P)
    (he : MeasurePreserving e volume volume)
    (hW : ∀ ω, (e (jointRecordVec3 (fun m ↦ Y m ω))).1 = W ω)
    (hh : (fun q ↦ ∫ p, continuousJointRecordPDF3 f (cdf μ)
        (e.symm (q, p)).1 (e.symm (q, p)).2.1 (e.symm (q, p)).2.2.1
        (e.symm (q, p)).2.2.2.1 (e.symm (q, p)).2.2.2.2) =ᵐ[volume] h)
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) :
    HasLaw W (volume.withDensity fun a ↦ ENNReal.ofReal (h a)) P :=
  hasLaw_proj_withDensity
    (hasLaw_jointRecordVec3_of_eq_withDensity hμ hf hnn hindep hlaw)
    (aemeasurable_continuousJointRecordPDF3 hf) (ae_nonneg_continuousJointRecordPDF3 hnn)
    he hW hh hh_meas hh_nn

/-- **Section 2.2.2 `(i)`**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common Lebesgue density
`f`, `(Y 0, Y^{(2)}, Y^{(3)}) = (Y 0, upperRecordVal Y 1, upperRecordVal Y 2)` has joint Lebesgue
density `continuousInitialUpper2Upper3PDF f (cdf μ)`. -/
theorem hasLaw_initial_upperRecordVal_one_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦
        (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2))
      (volume.withDensity fun q : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2)) P :=
  hasLaw_proj_jointRecordVec3
    (e := ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm)
    hμ hf hnn hindep hlaw
    ((measurePreserving_prodAssoc volume volume volume).symm.comp <|
      measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
        (measurePreserving_prodComm_volume.comp
          (measurePreserving_prodAssoc volume volume volume).symm))
    (fun ω ↦ by rw [jointRecordVec3_def]; rfl)
    (ae_integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF hμ hf hnn)
    (aemeasurable_continuousInitialUpper2Upper3PDF hf)
    (ae_nonneg_continuousInitialUpper2Upper3PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for
`(Y 0, upperRecordVal Y 1, upperRecordVal Y 2)`. -/
theorem hasPDF_initial_upperRecordVal_one_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦
      (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousInitialUpper2Upper3PDF hf).ennreal_ofReal
    (hasLaw_initial_upperRecordVal_one_two_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of
`(Y 0, upperRecordVal Y 1, upperRecordVal Y 2)` with
`ENNReal.ofReal (continuousInitialUpper2Upper3PDF f (cdf μ) · · ·)`. -/
theorem pdf_initial_upperRecordVal_one_two_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦
        (Y 0 ω, upperRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2)) P
        volume =ᵐ[volume]
      fun q : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousInitialUpper2Upper3PDF hf).ennreal_ofReal
    (hasLaw_initial_upperRecordVal_one_two_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- **Corollary 2**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common
Lebesgue density `f`, `(Y_{(2)}, Y^{(3)}) = (lowerRecordVal Y 1, upperRecordVal Y 2)` has joint
Lebesgue density `continuousLower2Upper3PDF f (cdf μ)`. -/
theorem hasLaw_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (continuousLower2Upper3PDF f (cdf μ) q.1 q.2)) P :=
  hasLaw_proj_jointRecordVec3
    (e := pull2nd.trans (((MeasurableEquiv.refl ℝ).prodCongr pullLast4).trans
      MeasurableEquiv.prodAssoc.symm))
    hμ hf hnn hindep hlaw
    ((measurePreserving_prodAssoc volume volume volume).symm.comp <|
      (measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
        measurePreserving_pullLast4).comp measurePreserving_pull2nd)
    (fun ω ↦ by rw [jointRecordVec3_def]; rfl)
    (ae_integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF hμ hf hnn)
    (aemeasurable_continuousLower2Upper3PDF hf) (ae_nonneg_continuousLower2Upper3PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for
`(lowerRecordVal Y 1, upperRecordVal Y 2)`. -/
theorem hasPDF_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2)) P
      volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousLower2Upper3PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of
`(lowerRecordVal Y 1, upperRecordVal Y 2)` with
`ENNReal.ofReal (continuousLower2Upper3PDF f (cdf μ) · ·)`. -/
theorem pdf_lowerRecordVal_one_upperRecordVal_two_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 1, upperRecordVal (fun m ↦ Y m ω) 2)) P
        volume =ᵐ[volume]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (continuousLower2Upper3PDF f (cdf μ) q.1 q.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousLower2Upper3PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- **Corollary 3**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common
Lebesgue density `f`, `(Y_{(3)}, Y^{(2)}) = (lowerRecordVal Y 2, upperRecordVal Y 1)` has joint
Lebesgue density `continuousLower3Upper2PDF f (cdf μ)`. -/
theorem hasLaw_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 1))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (continuousLower3Upper2PDF f (cdf μ) q.1 q.2)) P :=
  hasLaw_proj_jointRecordVec3
    (e := pull3rd.trans (((MeasurableEquiv.refl ℝ).prodCongr pull3rd).trans
      MeasurableEquiv.prodAssoc.symm))
    hμ hf hnn hindep hlaw
    ((measurePreserving_prodAssoc volume volume volume).symm.comp <|
      (measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
        measurePreserving_pull3rd).comp measurePreserving_pull3rd)
    (fun ω ↦ by rw [jointRecordVec3_def]; rfl)
    (ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF hμ hf hnn)
    (aemeasurable_continuousLower3Upper2PDF hf) (ae_nonneg_continuousLower3Upper2PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for
`(lowerRecordVal Y 2, upperRecordVal Y 1)`. -/
theorem hasPDF_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 1)) P
      volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousLower3Upper2PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of
`(lowerRecordVal Y 2, upperRecordVal Y 1)` with
`ENNReal.ofReal (continuousLower3Upper2PDF f (cdf μ) · ·)`. -/
theorem pdf_lowerRecordVal_two_upperRecordVal_one_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 1)) P
        volume =ᵐ[volume]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (continuousLower3Upper2PDF f (cdf μ) q.1 q.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousLower3Upper2PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- **Corollary 4**: for an i.i.d. sequence `Y : ℕ → Ω → ℝ` with common
Lebesgue density `f`, `(Y_{(3)}, Y^{(3)}) = (lowerRecordVal Y 2, upperRecordVal Y 2)` has joint
Lebesgue density `continuousLower3Upper3PDF f (cdf μ)`. -/
theorem hasLaw_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasLaw (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 2))
      (volume.withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal (continuousLower3Upper3PDF f (cdf μ) q.1 q.2)) P :=
  hasLaw_proj_jointRecordVec3
    (e := pull3rd.trans (((MeasurableEquiv.refl ℝ).prodCongr pullLast4).trans
      MeasurableEquiv.prodAssoc.symm))
    hμ hf hnn hindep hlaw
    ((measurePreserving_prodAssoc volume volume volume).symm.comp <|
      (measurePreserving_prodCongr_volume (MeasurePreserving.id volume)
        measurePreserving_pullLast4).comp measurePreserving_pull3rd)
    (fun ω ↦ by rw [jointRecordVec3_def]; rfl)
    (ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF hμ hf hnn)
    (aemeasurable_continuousLower3Upper3PDF hf) (ae_nonneg_continuousLower3Upper3PDF hnn)

/-- `HasPDF` with respect to Lebesgue measure `volume` for
`(lowerRecordVal Y 2, upperRecordVal Y 2)`. -/
theorem hasPDF_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    HasPDF (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 2)) P
      volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (aemeasurable_continuousLower3Upper3PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw)

/-- Almost-everywhere identification of Mathlib's `pdf` of
`(lowerRecordVal Y 2, upperRecordVal Y 2)` with
`ENNReal.ofReal (continuousLower3Upper3PDF f (cdf μ) · ·)`. -/
theorem pdf_lowerRecordVal_two_upperRecordVal_two_ae_eq
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (hindep : iIndepFun Y P) (hlaw : ∀ n, HasLaw (Y n) μ P) :
    pdf (fun ω ↦ (lowerRecordVal (fun m ↦ Y m ω) 2, upperRecordVal (fun m ↦ Y m ω) 2)) P
        volume =ᵐ[volume]
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (continuousLower3Upper3PDF f (cdf μ) q.1 q.2) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (aemeasurable_continuousLower3Upper3PDF hf).ennreal_ofReal
    (hasLaw_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw)

end LawsFromZ3

/-! ### 5. Concrete Uniform(0, 1) Non-Vacuity Instantiation -/

section UniformNonVacuity

private lemma uniformPDFReal_zero_one_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Probability.uniformPDFReal 0 1 t = 1 := by
  rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨ht.1, ht.2.le⟩]
  norm_num

private lemma cdf_uniformMeasure_zero_one_of_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) t = t := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one t]
  simp only [not_le.mpr ht.1, not_le.mpr ht.2, ↓reduceIte]
  ring

/-- Concrete non-vacuity instantiation on `Ω = ℕ → ℝ` equipped with the infinite product of
`TauCeti.Probability.uniformMeasure 0 1`: all standing hypotheses of Propositions 1–2 and
Corollaries 1–4 are jointly satisfied by coordinate projections `Y n ω = ω n`, yielding the
simultaneous and marginal record density laws together with strict interior positivity of
`continuousJointRecordPDF2`, `continuousJointRecordPDF3`, and `continuousLower2Upper2PDF`. -/
theorem exists_continuous_iid_uniform_with_record_laws :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let f := TauCeti.Probability.uniformPDFReal 0 1
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      AEMeasurable f volume ∧
      (0 ≤ᵐ[volume] f) ∧
      iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P ∧
      (∀ n : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω n) μ P) ∧
      HasLaw (fun ω : ℕ → ℝ ↦ jointRecordVec2 ω)
        (volume.withDensity fun q : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (continuousJointRecordPDF2 f (cdf μ) q.1 q.2.1 q.2.2)) P ∧
      HasLaw (fun ω : ℕ → ℝ ↦ jointRecordVec3 ω)
        (volume.withDensity fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (continuousJointRecordPDF3 f (cdf μ)
            q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) P ∧
      HasLaw (fun ω : ℕ → ℝ ↦ (lowerRecordVal ω 1, upperRecordVal ω 1))
        (volume.withDensity fun q : ℝ × ℝ ↦
          ENNReal.ofReal (continuousLower2Upper2PDF f (cdf μ) q.1 q.2)) P ∧
      HasLaw (fun ω : ℕ → ℝ ↦ (lowerRecordVal ω 1, upperRecordVal ω 2))
        (volume.withDensity fun q : ℝ × ℝ ↦
          ENNReal.ofReal (continuousLower2Upper3PDF f (cdf μ) q.1 q.2)) P ∧
      HasLaw (fun ω : ℕ → ℝ ↦ (lowerRecordVal ω 2, upperRecordVal ω 1))
        (volume.withDensity fun q : ℝ × ℝ ↦
          ENNReal.ofReal (continuousLower3Upper2PDF f (cdf μ) q.1 q.2)) P ∧
      HasLaw (fun ω : ℕ → ℝ ↦ (lowerRecordVal ω 2, upperRecordVal ω 2))
        (volume.withDensity fun q : ℝ × ℝ ↦
          ENNReal.ofReal (continuousLower3Upper3PDF f (cdf μ) q.1 q.2)) P ∧
      0 < continuousJointRecordPDF2 f (cdf μ) (1 / 2) (1 / 4) (3 / 4) ∧
      0 < continuousJointRecordPDF3 f (cdf μ) (1 / 2) (1 / 3) (1 / 6) (2 / 3) (5 / 6) ∧
      0 < continuousLower2Upper2PDF f (cdf μ) (1 / 4) (3 / 4) := by
  dsimp only
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
  have hμ : TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 t) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    simp_rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  have hf : AEMeasurable (TauCeti.Probability.uniformPDFReal 0 1) volume :=
    TauCeti.Probability.measurable_uniformPDFReal.aemeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 1 := Eventually.of_forall fun t ↦ by
    rw [Pi.zero_apply]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem ht]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem ht]
  have hindep : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hlaw : ∀ n : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω n) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hpos2 : 0 < continuousJointRecordPDF2 (TauCeti.Probability.uniformPDFReal 0 1)
      (cdf (TauCeti.Probability.uniformMeasure 0 1)) (1 / 2) (1 / 4) (3 / 4) := by
    rw [continuousJointRecordPDF2_def]
    simp only [show (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4 by norm_num,
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (3 / 4 : ℝ) ∈ Ioo 0 1),
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)]
    norm_num
  have hpos3 : 0 < continuousJointRecordPDF3 (TauCeti.Probability.uniformPDFReal 0 1)
      (cdf (TauCeti.Probability.uniformMeasure 0 1)) (1 / 2) (1 / 3) (1 / 6) (2 / 3) (5 / 6) := by
    have hF1 : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 3) = 1 / 3 :=
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (1 / 3 : ℝ) ∈ Ioo 0 1)
    have hF2 : cdf (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) = 1 / 2 :=
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    have hF4 : cdf (TauCeti.Probability.uniformMeasure 0 1) (2 / 3) = 2 / 3 :=
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1)
    rw [continuousJointRecordPDF3_def]
    simp only [show (1 / 6 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3 ∧
        (2 / 3 : ℝ) < 5 / 6 by norm_num]
    rw [uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 3 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 6 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (5 / 6 : ℝ) ∈ Ioo 0 1),
      continuousRecordKernel3_eq_inv_prod (by linarith) (by linarith) (by linarith) (by linarith),
      hF1, hF2, hF4]
    norm_num
  have hpos_m : 0 < continuousLower2Upper2PDF (TauCeti.Probability.uniformPDFReal 0 1)
      (cdf (TauCeti.Probability.uniformMeasure 0 1)) (1 / 4) (3 / 4) := by
    rw [continuousLower2Upper2PDF_def]
    simp only [show (1 / 4 : ℝ) < 3 / 4 by norm_num, ↓reduceIte,
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1),
      uniformPDFReal_zero_one_of_Ioo (by norm_num : (3 / 4 : ℝ) ∈ Ioo 0 1),
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1),
      cdf_uniformMeasure_zero_one_of_Ioo (by norm_num : (3 / 4 : ℝ) ∈ Ioo 0 1)]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hdiv1 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
    have hdiv2 : (1 - (1 / 4 : ℝ)) / (1 - 3 / 4) = 3 := by norm_num
    rw [hdiv1, hdiv2]
    linarith
  exact ⟨P, inferInstance, hμ, hf, hnn, hindep, hlaw,
    hasLaw_jointRecordVec2_of_eq_withDensity hμ hf hnn hindep hlaw,
    hasLaw_jointRecordVec3_of_eq_withDensity hμ hf hnn hindep hlaw,
    hasLaw_lowerRecordVal_one_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw,
    hasLaw_lowerRecordVal_one_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw,
    hasLaw_lowerRecordVal_two_upperRecordVal_one_of_eq_withDensity hμ hf hnn hindep hlaw,
    hasLaw_lowerRecordVal_two_upperRecordVal_two_of_eq_withDensity hμ hf hnn hindep hlaw,
    hpos2, hpos3, hpos_m⟩

end UniformNonVacuity

end Papers.arxiv_2109_04577
