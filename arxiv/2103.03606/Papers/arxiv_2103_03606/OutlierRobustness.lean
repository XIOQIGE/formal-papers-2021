module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2103_03606.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.Support

/-!
# Outlier Robustness for Gaussian–Hellinger UOT and Balanced OT (`arXiv:2103.03606v1`)

This module formalizes Section 3 (`robust.tex:30-41`) and Appendix B.1.1 (`appendix.tex:120-195`)
of Fatras, Séjourné, Courty, and Flamary, *Unbalanced minibatch Optimal Transport; applications to
Domain Adaptation* (`arXiv:2103.03606v1`):

## Main declarations

1. **Lemma 1 and Custom Lemma 1.1 — Gaussian–Hellinger / KL-UOT outlier saturation upper bound**:
   - Mass optimization (`outlier_kl_opt_value`, `outlier_kl_opt_le`, `toReal_klDiv_smul_prob_self`),
     candidate plan bound (`ghPrimalEnergy_outlier_candidate_le`), primal outlier bounds
     (`ghPrimalValue_outlier_le_of_bddBelow`, `ghPrimalValue_outlier_le`), and compact-support
     corollary (`prod_mem_ghAdmissiblePlans_of_isCompact_support`,
     `ghPrimalValue_outlier_le_of_isCompact_support`).
2. **Lemma 1 and Custom Lemma 1.2 — Balanced Kantorovich OT outlier lower bound on `TauCeti`**:
   - Sharp $c$-transform minimizer lower bound (`transportCost_outlier_ge_of_cTransform_min`),
     compact-support attainment (`exists_transportCost_outlier_ge_of_isCompact`,
     `exists_transportCost_outlier_ge_of_isCompact_support`), and counterexample
     for arbitrary support points (`transportCost_outlier_arbitrary_support_counterexample`).

## Source correspondence

- Lemma 1 & Custom Lemma 1.1 (`\label{lemma:robust}`, `\label{lemma:eq-bound-uot-outlier}`,
  `\label{eq-bound-uot-outlier}`, `robust.tex:30-35`, `appendix.tex:125-165`): Section 1 above.
- Lemma 1 & Custom Lemma 1.2 (`\label{lemma:robust}`, `\label{lemma:eq-bound-ot-outlier}`,
  `\label{eq-bound-ot-outlier}`, `robust.tex:36-41`, `appendix.tex:168-195`): Section 2 above.

## Formalization notes

1. In Lemma 1 (`robust.tex:36-40`) and Custom Lemma 1.2 (`appendix.tex:169-181`) of
   `arXiv:2103.03606v1`, $y^*$ is introduced as a point in the support of $\nu$ without stating that
   $y^*$ minimizes $y \mapsto C(z, y) - g(y)$ over $\mathrm{supp}(\nu)$, whereas the proof
   (`appendix.tex:185-187`) defines $y^*$ as a minimizer of $y \mapsto C(z, y) - g(y)$ on
   $\mathrm{supp}(\nu)$. Theorems `transportCost_outlier_ge_of_cTransform_min` and
   `exists_transportCost_outlier_ge_of_isCompact` formalize the sharp repaired statement, and
   `transportCost_outlier_arbitrary_support_counterexample` exhibits compactly supported Borel
   probability measures on $\mathbb{R}$ showing that the inequality can fail when $y^* \in
   \mathrm{supp}(\nu)$ is chosen arbitrarily.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Lemma 1 and Custom Lemma 1.1: Gaussian–Hellinger UOT Outlier Saturation Bound -/

/-- At $\kappa^* = e^{-m_z / (2 \tau)} > 0$, $\kappa m_z + 2 \tau \phi_{\mathrm{KL}}(\kappa)$
evaluates to $2 \tau (1 - e^{-m_z / (2 \tau)})$ (`appendix.tex:160-164`). -/
theorem outlier_kl_opt_value {τ : ℝ} (hτ : 0 < τ) (m_z : ℝ) :
    let κ := Real.exp (-m_z / (2 * τ))
    κ * m_z + 2 * τ * InformationTheory.klFun κ =
      2 * τ * (1 - Real.exp (-m_z / (2 * τ))) := by
  intro κ; rw [InformationTheory.klFun_apply]; dsimp [κ]; rw [Real.log_exp]
  field_simp [hτ.ne']; ring

/-- Global optimality of $\kappa^* = e^{-m_z / (2 \tau)}$ in Custom Lemma 1.1
(`appendix.tex:160-164`). -/
theorem outlier_kl_opt_le {τ : ℝ} (hτ : 0 < τ) (m_z : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    2 * τ * (1 - Real.exp (-m_z / (2 * τ))) ≤
      κ * m_z + 2 * τ * InformationTheory.klFun κ := by
  set κ₀ := Real.exp (-m_z / (2 * τ)); have hκ₀_pos : 0 < κ₀ := Real.exp_pos _
  have hkl_ratio := InformationTheory.klFun_nonneg (div_pos hκ hκ₀_pos).le
  rw [InformationTheory.klFun_apply, Real.log_div hκ.ne' hκ₀_pos.ne',
    show Real.log κ₀ = -m_z / (2 * τ) from Real.log_exp _] at hkl_ratio
  have hmul := mul_nonneg (by positivity : 0 ≤ 2 * τ * κ₀) hkl_ratio
  rw [InformationTheory.klFun_apply]
  have hident : 2 * τ * κ₀ * (κ / κ₀ * (Real.log κ - -m_z / (2 * τ)) + 1 - κ / κ₀) =
      (κ * m_z + 2 * τ * (κ * Real.log κ + 1 - κ)) - 2 * τ * (1 - κ₀) := by
    have := hτ.ne'; have := hκ₀_pos.ne'; field_simp; ring
  linarith

/-- Relative entropy $\mathrm{KL}(\kappa \rho \Vert \rho)$ of a scaled probability measure equals
`InformationTheory.klFun κ` (`appendix.tex:160`). -/
theorem toReal_klDiv_smul_prob_self {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (κ : ℝ≥0) :
    InformationTheory.klDiv (κ • ρ) ρ ≠ ∞ ∧
      (InformationTheory.klDiv (κ • ρ) ρ).toReal = InformationTheory.klFun (κ : ℝ) := by
  have hac : ρ ≪ ρ := Measure.AbsolutelyContinuous.rfl
  have hint : Integrable (llr ρ ρ) ρ := (integrable_congr (llr_self ρ)).mpr (integrable_zero _ _ ρ)
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne κ 0 with rfl | hκ
    · simp
    · refine InformationTheory.klDiv_ne_top (hac.smul_left κ) (Integrable.smul_measure_nnreal ?_)
      rw [integrable_congr (llr_smul_nnreal_left hac κ (by simpa))]; fun_prop
  · rw [InformationTheory.toReal_klDiv_smul_left hac hint κ, InformationTheory.klDiv_self]
    simp only [ENNReal.toReal_zero, mul_zero, zero_add, probReal_univ, mul_one,
      InformationTheory.klFun_apply]; ring

/-- The zero measure always belongs to `ghAdmissiblePlans C μ ν` for finite reference measures. -/
theorem zero_mem_ghAdmissiblePlans {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (0 : Measure (α × β)) ∈ ghAdmissiblePlans C μ ν := by
  rw [mem_ghAdmissiblePlans_iff]; refine ⟨inferInstance, integrable_zero_measure, ?_, ?_⟩ <;> simp

private lemma ofReal_smul_measure {α : Type*} [MeasurableSpace α] (x : ℝ) (μ : Measure α) :
    ENNReal.ofReal x • μ = x.toNNReal • μ :=
  Measure.coe_nnreal_smul x.toNNReal μ

private lemma klDiv_smul_add_smul_toReal_le {Ω : Type*} [MeasurableSpace Ω]
    {a b κ : ℝ≥0} (hab : a + b = 1) {μ₁ ν₁ ρ : Measure Ω} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure ν₁] [IsProbabilityMeasure ρ] (hμ₁ : InformationTheory.klDiv μ₁ ν₁ ≠ ∞)
    (μ' ν' : Measure Ω) (hμ' : μ' = a • μ₁ + b • (κ • ρ)) (hν' : ν' = a • ν₁ + b • ρ) :
    InformationTheory.klDiv μ' ν' ≠ ∞ ∧ (InformationTheory.klDiv μ' ν').toReal ≤
      (a : ℝ) * (InformationTheory.klDiv μ₁ ν₁).toReal +
        (b : ℝ) * InformationTheory.klFun (κ : ℝ) := by
  have hρ := toReal_klDiv_smul_prob_self ρ κ
  have hle : InformationTheory.klDiv μ' ν' ≤
      (a : ℝ≥0∞) * InformationTheory.klDiv μ₁ ν₁ + (b : ℝ≥0∞) * InformationTheory.klDiv (κ • ρ) ρ :=
    hμ' ▸ hν' ▸ InformationTheory.klDiv_smul_add_smul_le_add hab
  have hrhs_ne : (a : ℝ≥0∞) * InformationTheory.klDiv μ₁ ν₁ +
      (b : ℝ≥0∞) * InformationTheory.klDiv (κ • ρ) ρ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hμ₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hρ.1⟩
  have hne := ne_top_of_le_ne_top hrhs_ne hle; refine ⟨hne, ?_⟩
  have h := (ENNReal.toReal_le_toReal hne hrhs_ne).mpr hle
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμ₁)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hρ.1), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, hρ.2] at h

/-- Candidate plan energy bound for Gaussian–Hellinger UOT under a Dirac outlier
(`\label{eq-bound-uot-outlier}`, `\label{lemma:eq-bound-uot-outlier}`, `robust.tex:30-35`,
`appendix.tex:125-165`). -/
theorem ghPrimalEnergy_outlier_candidate_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : α) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) {τ : ℝ} (hτ : 0 < τ) {C : α → β → ℝ}
    (hC_meas : Measurable (fun p : α × β ↦ C p.1 p.2))
    (hCz_int : Integrable (fun y : β ↦ C z y) ν)
    {γ : Measure (α × β)} (hγ : γ ∈ ghAdmissiblePlans C μ ν) :
    let m_z := ∫ y, C z y ∂ν
    let κ := Real.exp (-m_z / (2 * τ))
    let γ_tilde : Measure (α × β) :=
      ENNReal.ofReal ζ • γ + ENNReal.ofReal ((1 - ζ) * κ) • ((Measure.dirac z).prod ν)
    let μ_tilde : Measure α :=
      ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    γ_tilde ∈ ghAdmissiblePlans C μ_tilde ν ∧
      ghPrimalEnergy τ C μ_tilde ν γ_tilde ≤
        ζ * ghPrimalEnergy τ C μ ν γ +
          2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ))) := by
  intro m_z κ γ_tilde μ_tilde
  rcases mem_ghAdmissiblePlans_iff.mp hγ with ⟨hγ_fin, hγ_int, hγ_kl1, hγ_kl2⟩
  set a : ℝ≥0 := ζ.toNNReal; set b : ℝ≥0 := (1 - ζ).toNNReal; set κ_nn : ℝ≥0 := κ.toNNReal
  have ha_coe : (a : ℝ) = ζ := Real.coe_toNNReal ζ hζ.1
  have hb_coe : (b : ℝ) = 1 - ζ := Real.coe_toNNReal (1 - ζ) (sub_nonneg.mpr hζ.2)
  have hκ_coe : (κ_nn : ℝ) = κ := Real.coe_toNNReal κ (Real.exp_pos _).le
  have hab : a + b = 1 := by ext; simp [ha_coe, hb_coe]
  set η : Measure (α × β) := (Measure.dirac z).prod ν
  have hμ_tilde_eq : μ_tilde = a • μ + b • Measure.dirac z := by
    dsimp [μ_tilde, a, b]; rw [ofReal_smul_measure, ofReal_smul_measure]
  have hγ_tilde_eq : γ_tilde = a • γ + (b * κ_nn) • η := by
    dsimp [γ_tilde, a, b, κ_nn, η]
    rw [ofReal_smul_measure, ofReal_smul_measure, Real.toNNReal_mul (sub_nonneg.mpr hζ.2)]
  have hmp : η = ν.map (Prod.mk z) := by
    ext s hs; rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply measurable_prodMk_left hs]
  have hη_int : Integrable (fun p : α × β ↦ C p.1 p.2) η := by
    rw [hmp, integrable_map_measure hC_meas.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable]; exact hCz_int
  have hη_int_eq : (∫ p, C p.1 p.2 ∂η) = m_z := by
    rw [hmp, integral_map measurable_prodMk_left.aemeasurable hC_meas.aestronglyMeasurable]
  have hγ_tilde_int : Integrable (fun p : α × β ↦ C p.1 p.2) γ_tilde :=
    hγ_tilde_eq ▸ hγ_int.smul_measure_nnreal.add_measure hη_int.smul_measure_nnreal
  have hγ_tilde_fin : IsFiniteMeasure γ_tilde := by rw [hγ_tilde_eq]; infer_instance
  have hν_split : ν = a • ν + b • ν := by ext s _; simp [← add_mul, ← ENNReal.coe_add, hab]
  have : IsFiniteMeasure (γ.map Prod.fst) := Measure.isFiniteMeasure_map γ Prod.fst
  have : IsFiniteMeasure (γ.map Prod.snd) := Measure.isFiniteMeasure_map γ Prod.snd
  obtain ⟨hkl1_ne, hkl1_real⟩ := klDiv_smul_add_smul_toReal_le hab hγ_kl1
    (γ_tilde.map Prod.fst) μ_tilde (by
      rw [hγ_tilde_eq, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        show η.map Prod.fst = Measure.dirac z by simp [η], smul_smul] <;>
        exact measurable_fst.aemeasurable) hμ_tilde_eq
  obtain ⟨hkl2_ne, hkl2_real⟩ := klDiv_smul_add_smul_toReal_le hab hγ_kl2
    (γ_tilde.map Prod.snd) ν (by
      rw [hγ_tilde_eq, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
        show η.map Prod.snd = ν by simp [η], smul_smul] <;>
        exact measurable_snd.aemeasurable) hν_split
  rw [ha_coe, hb_coe, hκ_coe] at hkl1_real hkl2_real
  refine ⟨mem_ghAdmissiblePlans_iff.mpr ⟨hγ_tilde_fin, hγ_tilde_int, hkl1_ne, hkl2_ne⟩, ?_⟩
  have hint_split :
      (∫ p, C p.1 p.2 ∂γ_tilde) = ζ * (∫ p, C p.1 p.2 ∂γ) + (1 - ζ) * (κ * m_z) := by
    rw [hγ_tilde_eq, integral_add_measure hγ_int.smul_measure_nnreal hη_int.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, hη_int_eq]
    simp only [NNReal.smul_def, NNReal.coe_mul, smul_eq_mul, ha_coe, hb_coe, hκ_coe, mul_assoc]
  have hopt_mul := congrArg ((1 - ζ) * ·) (outlier_kl_opt_value hτ m_z)
  rw [ghPrimalEnergy_def, ghPrimalEnergy_def, hint_split]
  linarith [mul_le_mul_of_nonneg_left hkl1_real hτ.le, mul_le_mul_of_nonneg_left hkl2_real hτ.le]

/-- Gaussian–Hellinger / KL-UOT outlier saturation upper bound under bounded-below primal energy
(`\label{eq-bound-uot-outlier}`, `\label{lemma:eq-bound-uot-outlier}`, `robust.tex:30-35`,
`appendix.tex:125-165`). -/
theorem ghPrimalValue_outlier_le_of_bddBelow {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : α) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) {τ : ℝ} (hτ : 0 < τ) {C : α → β → ℝ}
    (hC_meas : Measurable (fun p : α × β ↦ C p.1 p.2))
    (hCz_int : Integrable (fun y : β ↦ C z y) ν)
    (hbdd : BddBelow (ghPrimalEnergy τ C
      (ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z) ν ''
      ghAdmissiblePlans C
        (ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z) ν)) :
    let m_z := ∫ y, C z y ∂ν
    let μ_tilde : Measure α := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    ghPrimalValue τ C μ_tilde ν ≤
      ζ * ghPrimalValue τ C μ ν + 2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ))) := by
  intro m_z μ_tilde
  have h0_adm := zero_mem_ghAdmissiblePlans C μ ν
  have hforall : ∀ γ ∈ ghAdmissiblePlans C μ ν, ghPrimalValue τ C μ_tilde ν ≤
      ζ * ghPrimalEnergy τ C μ ν γ + 2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ))) := by
    intro γ hγ
    obtain ⟨hadm_tilde, hle⟩ := ghPrimalEnergy_outlier_candidate_le μ ν z hζ hτ hC_meas hCz_int hγ
    rw [ghPrimalValue_def]; exact (csInf_le hbdd ⟨_, hadm_tilde, rfl⟩).trans hle
  rcases eq_or_lt_of_le hζ.1 with hζ0 | hζ_pos
  · simpa [← hζ0] using hforall 0 h0_adm
  · have hle_inf : (ghPrimalValue τ C μ_tilde ν -
        2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ)))) / ζ ≤ ghPrimalValue τ C μ ν := by
      nth_rw 2 [ghPrimalValue_def]; refine le_csInf ⟨_, 0, h0_adm, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩; rw [div_le_iff₀ hζ_pos]; linarith [hforall γ hγ]
    linarith [(div_le_iff₀ hζ_pos).mp hle_inf]

/-- Gaussian–Hellinger / KL-UOT outlier saturation upper bound for nonnegative measurable cost
(`\label{eq-bound-uot-outlier}`, `\label{lemma:eq-bound-uot-outlier}`, `robust.tex:30-35`,
`appendix.tex:125-165`). -/
theorem ghPrimalValue_outlier_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : α) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) {τ : ℝ} (hτ : 0 < τ) {C : α → β → ℝ}
    (hC_nn : ∀ x y, 0 ≤ C x y)
    (hC_meas : Measurable (fun p : α × β ↦ C p.1 p.2))
    (hCz_int : Integrable (fun y : β ↦ C z y) ν) :
    let m_z := ∫ y, C z y ∂ν
    let μ_tilde : Measure α := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    ghPrimalValue τ C μ_tilde ν ≤
      ζ * ghPrimalValue τ C μ ν + 2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ))) := by
  intro m_z μ_tilde
  refine ghPrimalValue_outlier_le_of_bddBelow μ ν z hζ hτ hC_meas hCz_int ⟨0, ?_⟩
  rintro _ ⟨γ, _, rfl⟩; rw [ghPrimalEnergy_def]
  have h1 : 0 ≤ ∫ p, C p.1 p.2 ∂γ := integral_nonneg fun p ↦ hC_nn p.1 p.2
  have h2 : 0 ≤ (InformationTheory.klDiv (γ.map Prod.fst) μ_tilde).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (InformationTheory.klDiv (γ.map Prod.snd) ν).toReal := ENNReal.toReal_nonneg
  nlinarith [hτ.le]

/-- On second-countable spaces with measurable open sets, for compactly supported probability
measures $\mu$ and $\nu$ and continuous cost $C$, $\mu \otimes \nu \in
\mathrm{ghAdmissiblePlans}\,C\,\mu\,\nu$ automatically. -/
theorem prod_mem_ghAdmissiblePlans_of_isCompact_support {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {C : α → β → ℝ} (hC_cont : Continuous (fun p : α × β ↦ C p.1 p.2)) :
    μ.prod ν ∈ ghAdmissiblePlans C μ ν := by
  rw [mem_ghAdmissiblePlans_iff]
  have hK_intOn := hC_cont.continuousOn.integrableOn_compact' (hμ_comp.prod hν_comp)
    (Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet)
    (μ := μ.prod ν)
  have hK_ae : ∀ᵐ p ∂(μ.prod ν), p ∈ μ.support ×ˢ ν.support := by
    rw [ae_iff]
    exact measure_mono_null (t := (μ.supportᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ν.supportᶜ))
      (fun ⟨x, y⟩ hxy ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_prod, not_and_or] at hxy
        exact hxy.imp (fun hx ↦ ⟨hx, trivial⟩) (fun hy ↦ ⟨trivial, hy⟩))
      (measure_union_null (by rw [Measure.prod_prod, Measure.measure_compl_support, zero_mul])
        (by rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]))
  refine ⟨inferInstance,
    by rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hK_ae] at hK_intOn, by simp, by simp⟩

/-- Compact-support corollary of Custom Lemma 1.1 (`appendix.tex:125-139`): for compactly supported
probability measures $\mu$ and $\nu$ and continuous nonnegative cost $C$,
$\mu \otimes \nu \in \mathrm{ghAdmissiblePlans}\,C\,\mu\,\nu$, $y \mapsto C(z, y)$ is automatically
integrable under $\nu$, and the saturation upper bound holds. -/
theorem ghPrimalValue_outlier_le_of_isCompact_support {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    (z : α) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) {τ : ℝ} (hτ : 0 < τ) {C : α → β → ℝ}
    (hC_nn : ∀ x y, 0 ≤ C x y) (hC_cont : Continuous (fun p : α × β ↦ C p.1 p.2)) :
    let m_z := ∫ y, C z y ∂ν
    let μ_tilde : Measure α := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    μ.prod ν ∈ ghAdmissiblePlans C μ ν ∧
      Integrable (fun y : β ↦ C z y) ν ∧
      ghPrimalValue τ C μ_tilde ν ≤
        ζ * ghPrimalValue τ C μ ν + 2 * τ * (1 - ζ) * (1 - Real.exp (-m_z / (2 * τ))) := by
  have hCz_intOn := (hC_cont.comp (Continuous.prodMk_right z)).continuousOn.integrableOn_compact'
    hν_comp Measure.isClosed_support.measurableSet (μ := ν)
  have hsupp_ae : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
  have hCz_int : Integrable (fun y : β ↦ C z y) ν := by
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp_ae] at hCz_intOn
  exact ⟨prod_mem_ghAdmissiblePlans_of_isCompact_support μ ν hμ_comp hν_comp hC_cont, hCz_int,
    ghPrimalValue_outlier_le μ ν z hζ hτ hC_nn
      (hC_cont.measurable2 measurable_fst measurable_snd) hCz_int⟩

/-! ### 2. Lemma 1 and Custom Lemma 1.2: Balanced Kantorovich OT Outlier Lower Bound -/

/-- Balanced Kantorovich OT outlier lower bound at any $c$-transform minimizer on
$\mathrm{supp}(\nu)$ (`\label{eq-bound-ot-outlier}`, `\label{lemma:eq-bound-ot-outlier}`,
`robust.tex:36-41`, `appendix.tex:168-195`). -/
theorem transportCost_outlier_ge_of_cTransform_min {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    {C : X → Y → ℝ} (hC_nn : ∀ x y, 0 ≤ C x y) {f : X → ℝ} {g : Y → ℝ}
    (hfeas : TauCeti.DualFeasible (fun p : X × Y ↦ (ENNReal.ofReal (C p.1 p.2) : EReal)) f g)
    (hf_int : Integrable f μ) (hg_int : Integrable g ν)
    (hopt : (TauCeti.transportCost (fun p : X × Y ↦ ENNReal.ofReal (C p.1 p.2)) μ ν).toReal =
      TauCeti.kantorovichDualValue μ ν f g)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (z : X)
    (hfin : TauCeti.transportCost (fun p : X × Y ↦ ENNReal.ofReal (C p.1 p.2))
      (ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z) ν ≠ ∞)
    {y_star : Y} (hmin : IsMinOn (fun y ↦ C z y - g y) ν.support y_star) :
    let c_enn : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C p.1 p.2)
    let μ_tilde : Measure X := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    ζ * (TauCeti.transportCost c_enn μ ν).toReal +
        (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) ≤
      (TauCeti.transportCost c_enn μ_tilde ν).toReal := by
  classical
  intro c_enn μ_tilde
  have hfg_le := (TauCeti.dualFeasible_ofReal_iff (fun p : X × Y ↦ hC_nn p.1 p.2) f g).mp hfeas
  let f_tilde : X → ℝ := fun x ↦ if x = z then C z y_star - g y_star else f x
  have hf_le_tilde : ∀ x, f x ≤ f_tilde x := fun x ↦ by
    dsimp [f_tilde]; by_cases hxz : x = z
    · subst hxz; rw [ite_eq_left rfl]; linarith [hfg_le x y_star]
    · rw [ite_eq_right hxz]
  have hf_tilde_μ_int : Integrable f_tilde μ := by
    rw [show f_tilde = fun x ↦
        f x + ({z} : Set X).indicator (fun _ ↦ C z y_star - g y_star - f z) x by
      ext x; dsimp [f_tilde]; by_cases hxz : x = z <;> simp [hxz]]
    exact hf_int.add ((integrable_const _).indicator (measurableSet_singleton z))
  set a : ℝ≥0 := ζ.toNNReal; set b : ℝ≥0 := (1 - ζ).toNNReal
  have ha_coe : (a : ℝ) = ζ := Real.coe_toNNReal ζ hζ.1
  have hb_coe : (b : ℝ) = 1 - ζ := Real.coe_toNNReal (1 - ζ) (sub_nonneg.mpr hζ.2)
  have hμ_tilde_eq : μ_tilde = a • μ + b • Measure.dirac z := by
    dsimp [μ_tilde, a, b]; rw [ofReal_smul_measure, ofReal_smul_measure]
  have hf_tilde_dirac_int : Integrable f_tilde (Measure.dirac z) := integrable_dirac (by simp)
  have hf_tilde_int : Integrable f_tilde μ_tilde := hμ_tilde_eq ▸
    hf_tilde_μ_int.smul_measure_nnreal.add_measure hf_tilde_dirac_int.smul_measure_nnreal
  have hdual_ge : ζ * (TauCeti.transportCost c_enn μ ν).toReal +
        (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) ≤
      TauCeti.kantorovichDualValue μ_tilde ν f_tilde g := by
    rw [TauCeti.kantorovichDualValue_def, hμ_tilde_eq,
      integral_add_measure hf_tilde_μ_int.smul_measure_nnreal
        hf_tilde_dirac_int.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac]
    simp only [NNReal.smul_def, smul_eq_mul, ha_coe, hb_coe]
    have hfz : f_tilde z = C z y_star - g y_star := by dsimp [f_tilde]; rw [ite_eq_left rfl]
    have hint_mono :=
      mul_le_mul_of_nonneg_left (integral_mono hf_int hf_tilde_μ_int hf_le_tilde) hζ.1
    have hopt_def : (TauCeti.transportCost c_enn μ ν).toReal =
        (∫ x, f x ∂μ) + (∫ y, g y ∂ν) := by rwa [TauCeti.kantorovichDualValue_def] at hopt
    rw [hfz, hopt_def, mul_add, mul_add, sub_mul]; linarith
  have hdual_le_primal : ENNReal.ofReal (TauCeti.kantorovichDualValue μ_tilde ν f_tilde g) ≤
      TauCeti.transportCost c_enn μ_tilde ν := by
    refine TauCeti.le_transportCost fun γ hγ ↦ ?_
    rw [TauCeti.kantorovichDualValue_eq_integral hγ hf_tilde_int hg_int]
    refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
      (μ := γ) (f := fun p : X × Y ↦ f_tilde p.1 + g p.2)).trans (lintegral_mono_ae ?_)
    have hγ_supp : ∀ᵐ p ∂γ, p.2 ∈ ν.support := by
      rw [ae_iff, show {p : X × Y | p.2 ∉ ν.support} = Set.univ ×ˢ ν.supportᶜ by ext ⟨_, _⟩; simp,
        hγ.measure_univ_prod Measure.isOpen_compl_support.measurableSet]
      exact Measure.measure_compl_support
    filter_upwards [hγ_supp] with p hp
    refine ENNReal.ofReal_le_ofReal ?_; dsimp [f_tilde]
    by_cases hxz : p.1 = z
    · rw [ite_eq_left hxz, hxz]
      linarith [show C z y_star - g y_star ≤ C z p.2 - g p.2 from hmin hp]
    · rw [ite_eq_right hxz]; exact hfg_le p.1 p.2
  exact hdual_ge.trans ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hdual_le_primal)

/-- Existential form of Custom Lemma 1.2 on compact target support (`appendix.tex:185-188`):
when `IsCompact ν.support` and $y \mapsto C(z, y) - g(y)$ is continuous on $\mathrm{supp}(\nu)$,
there exists $y^* \in \mathrm{supp}(\nu)$ achieving the $c$-transform infimum and the outlier
lower bound. -/
theorem exists_transportCost_outlier_ge_of_isCompact {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν_comp : IsCompact ν.support) {C : X → Y → ℝ} (hC_nn : ∀ x y, 0 ≤ C x y)
    {f : X → ℝ} {g : Y → ℝ}
    (hfeas : TauCeti.DualFeasible (fun p : X × Y ↦ (ENNReal.ofReal (C p.1 p.2) : EReal)) f g)
    (hf_int : Integrable f μ) (hg_int : Integrable g ν)
    (hopt : (TauCeti.transportCost (fun p : X × Y ↦ ENNReal.ofReal (C p.1 p.2)) μ ν).toReal =
      TauCeti.kantorovichDualValue μ ν f g)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (z : X)
    (hcont : ContinuousOn (fun y ↦ C z y - g y) ν.support)
    (hfin : TauCeti.transportCost (fun p : X × Y ↦ ENNReal.ofReal (C p.1 p.2))
      (ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z) ν ≠ ∞) :
    let c_enn : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C p.1 p.2)
    let μ_tilde : Measure X := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    ∃ y_star ∈ ν.support,
      IsMinOn (fun y ↦ C z y - g y) ν.support y_star ∧
      sInf ((fun y ↦ C z y - g y) '' ν.support) = C z y_star - g y_star ∧
      ζ * (TauCeti.transportCost c_enn μ ν).toReal +
          (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) ≤
        (TauCeti.transportCost c_enn μ_tilde ν).toReal := by
  intro c_enn μ_tilde
  obtain ⟨y_star, hy_star, hmin⟩ :=
    hν_comp.exists_isMinOn (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)) hcont
  have hsInf : sInf ((fun y ↦ C z y - g y) '' ν.support) = C z y_star - g y_star := le_antisymm
    (csInf_le ⟨C z y_star - g y_star, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
      ⟨y_star, hy_star, rfl⟩)
    (le_csInf ⟨_, y_star, hy_star, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
  exact ⟨y_star, hy_star, hmin, hsInf,
    transportCost_outlier_ge_of_cTransform_min μ ν hC_nn hfeas hf_int hg_int hopt hζ z hfin hmin⟩

/-- Compact-support corollary of Custom Lemma 1.2 (`appendix.tex:168-195`): when both `μ` and `ν`
have compact support and `C` is continuous on `(μ.support ∪ {z}) ×ˢ ν.support`, the product plan
witnesses finiteness of `TauCeti.transportCost c_enn μ_tilde ν` automatically, so no separate
finiteness hypothesis is required. -/
theorem exists_transportCost_outlier_ge_of_isCompact_support {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {C : X → Y → ℝ} (hC_nn : ∀ x y, 0 ≤ C x y)
    {f : X → ℝ} {g : Y → ℝ}
    (hfeas : TauCeti.DualFeasible (fun p : X × Y ↦ (ENNReal.ofReal (C p.1 p.2) : EReal)) f g)
    (hf_int : Integrable f μ) (hg_int : Integrable g ν)
    (hopt : (TauCeti.transportCost (fun p : X × Y ↦ ENNReal.ofReal (C p.1 p.2)) μ ν).toReal =
      TauCeti.kantorovichDualValue μ ν f g)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) (z : X)
    (hC_cont : ContinuousOn (fun p : X × Y ↦ C p.1 p.2) ((μ.support ∪ {z}) ×ˢ ν.support))
    (hg_cont : ContinuousOn g ν.support) :
    let c_enn : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C p.1 p.2)
    let μ_tilde : Measure X := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    ∃ y_star ∈ ν.support,
      IsMinOn (fun y ↦ C z y - g y) ν.support y_star ∧
      sInf ((fun y ↦ C z y - g y) '' ν.support) = C z y_star - g y_star ∧
      ζ * (TauCeti.transportCost c_enn μ ν).toReal +
          (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) ≤
        (TauCeti.transportCost c_enn μ_tilde ν).toReal := by
  intro c_enn μ_tilde
  have hμ_tilde_prob : IsProbabilityMeasure μ_tilde := by
    refine ⟨?_⟩
    simp [μ_tilde, ← ENNReal.ofReal_add hζ.1 (sub_nonneg.mpr hζ.2)]
  have hprod_coup : TauCeti.IsCoupling (μ_tilde.prod ν) μ_tilde ν :=
    TauCeti.isCoupling_prod μ_tilde ν
  have hK_comp : IsCompact ((μ.support ∪ {z}) ×ˢ ν.support) :=
    (hμ_comp.union isCompact_singleton).prod hν_comp
  have hK_meas : MeasurableSet ((μ.support ∪ {z}) ×ˢ ν.support) :=
    (Measure.isClosed_support.measurableSet.union (measurableSet_singleton z)).prod
      Measure.isClosed_support.measurableSet
  have hC_intOn := hC_cont.integrableOn_compact' hK_comp hK_meas (μ := μ_tilde.prod ν)
  have hμ_tilde_null : μ_tilde (μ.support ∪ {z})ᶜ = 0 := by
    refine measure_mono_null (s := (μ.support ∪ {z})ᶜ) (t := μ.supportᶜ ∩ {z}ᶜ)
      (fun _ hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx ⊢
        exact hx) ?_
    simp [μ_tilde, measure_mono_null Set.inter_subset_left Measure.measure_compl_support]
  have hprod_ae : ∀ᵐ p ∂(μ_tilde.prod ν), p ∈ (μ.support ∪ {z}) ×ˢ ν.support := by
    rw [ae_iff]
    refine measure_mono_null
      (t := ((μ.support ∪ {z})ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ν.supportᶜ))
      (fun ⟨x, y⟩ hxy ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_prod, not_and_or] at hxy
        exact hxy.imp (fun hx ↦ ⟨hx, trivial⟩) (fun hy ↦ ⟨trivial, hy⟩))
      (measure_union_null (by rw [Measure.prod_prod, hμ_tilde_null, zero_mul])
        (by rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]))
  have hC_int : Integrable (fun p : X × Y ↦ C p.1 p.2) (μ_tilde.prod ν) := by
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hprod_ae] at hC_intOn
  have hfin : TauCeti.transportCost c_enn μ_tilde ν ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (TauCeti.transportCost_le_lintegral hprod_coup c_enn)
    have hfin_int : HasFiniteIntegral (fun p : X × Y ↦ C p.1 p.2) (μ_tilde.prod ν) :=
      hC_int.hasFiniteIntegral
    exact ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun (p : X × Y) ↦ hC_nn p.1 p.2)).mp hfin_int).ne
  have hcont_sub : ContinuousOn (fun y ↦ C z y - g y) ν.support :=
    (hC_cont.comp (Continuous.prodMk_right z).continuousOn
      (fun _ hy ↦ ⟨Or.inr rfl, hy⟩)).sub hg_cont
  exact exists_transportCost_outlier_ge_of_isCompact μ ν hν_comp hC_nn hfeas hf_int hg_int hopt hζ
    z hcont_sub hfin

/-- Counterexample for Lemma 1 and Custom Lemma 1.2 when $y^* \in \mathrm{supp}(\nu)$ is chosen
arbitrarily rather than as a $c$-transform minimizer (`robust.tex:36-40`, `appendix.tex:169-181`):
on $X = Y = \mathbb{R}$ with $C(x, y) = (x - y)^2$, $\mu = \nu = \frac{1}{2} \delta_0 +
\frac{1}{2} \delta_2$, $z = 4 \notin \mathrm{supp}(\nu)$, $\zeta = \frac{1}{2}$, optimal
certificate $f = 0, g = 0$, and $y^* = 0 \in \mathrm{supp}(\nu)$,
$(\mathrm{transportCost}\;c_{\mathrm{enn}}\;\tilde{\mu}\;\nu).\mathrm{toReal} \le 3 < 8$. -/
theorem transportCost_outlier_arbitrary_support_counterexample :
    let C : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
    let c_enn : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C p.1 p.2)
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)
    let ν : Measure ℝ := μ
    let z : ℝ := 4
    let ζ : ℝ := 1 / 2
    let μ_tilde : Measure ℝ := ENNReal.ofReal ζ • μ + ENNReal.ofReal (1 - ζ) • Measure.dirac z
    let f : ℝ → ℝ := 0
    let g : ℝ → ℝ := 0
    let y_star : ℝ := 0
    IsProbabilityMeasure μ ∧
    IsProbabilityMeasure ν ∧
    IsCompact μ.support ∧
    IsCompact ν.support ∧
    z ∉ μ.support ∧
    z ∉ ν.support ∧
    ζ ∈ Set.Icc (0 : ℝ) 1 ∧
    TauCeti.IsDualCertificate c_enn μ.diagonalCoupling μ ν f g ∧
    (TauCeti.transportCost c_enn μ ν).toReal = TauCeti.kantorovichDualValue μ ν f g ∧
    TauCeti.transportCost c_enn μ_tilde ν ≠ ∞ ∧
    y_star ∈ ν.support ∧
    (TauCeti.transportCost c_enn μ_tilde ν).toReal <
      ζ * (TauCeti.transportCost c_enn μ ν).toReal +
        (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) := by
  intro C c_enn μ ν z ζ μ_tilde f g y_star
  have hhalf_ne : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hhalf_add : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hμ_prob := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hhalf_add
    (Measure.dirac (0 : ℝ)) (Measure.dirac (2 : ℝ))
  have hμ_supp : μ.support = ({0, 2} : Set ℝ) := by
    dsimp [μ]; rw [Measure.support_add, Measure.support_smul_measure _ _ hhalf_ne,
      Measure.support_smul_measure _ _ hhalf_ne, Measure.support_dirac, Measure.support_dirac,
      isClosed_singleton.closure_eq, isClosed_singleton.closure_eq]; ext x; simp [or_comm]
  have hμ_comp : IsCompact μ.support := by rw [hμ_supp]; exact Set.Finite.isCompact (by simp)
  have hcert : TauCeti.IsDualCertificate c_enn μ.diagonalCoupling μ ν f g :=
    { toIsCoupling := μ.isCoupling_diagonalCoupling
      dualFeasible := TauCeti.dualFeasible_zero c_enn
      integrable_left := integrable_zero _ _ μ
      integrable_right := integrable_zero _ _ ν
      ae_mem_dualContactSet := by
        have hae : ∀ᵐ p ∂μ.diagonalCoupling, p.1 = p.2 := by
          rw [ae_iff, show {a : ℝ × ℝ | ¬a.1 = a.2} = {x : ℝ × ℝ | x.1 = x.2}ᶜ from rfl,
            Measure.diagonalCoupling_apply μ
              (measurableSet_eq_fun measurable_fst measurable_snd).compl]; simp
        filter_upwards [hae] with p hp
        rw [TauCeti.mem_dualContactSet_iff_ofReal_eq]; dsimp [f, g, c_enn, C]; rw [hp]; simp }
  have hopt_μν := hcert.toReal_transportCost_eq
  let π_cand : Measure (ℝ × ℝ) := ENNReal.ofReal (1 / 4) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    ENNReal.ofReal (1 / 4) • Measure.dirac ((2 : ℝ), (0 : ℝ)) +
    ENNReal.ofReal (1 / 2) • Measure.dirac ((4 : ℝ), (2 : ℝ))
  have hπ_coupling : TauCeti.IsCoupling π_cand μ_tilde ν := by
    have h44 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by simp,
        show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
        show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by simp,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    refine TauCeti.isCoupling_of_measure_prod_univ_of_measure_univ_prod
      (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · dsimp [π_cand, μ_tilde, μ, ζ, z]
      rw [show ENNReal.ofReal (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num; simp]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hs.prod MeasurableSet.univ), Measure.dirac_apply' _ hs]
      by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;> by_cases h4 : (4 : ℝ) ∈ s <;>
        simp [h0, h2, h4, h44, h22, ENNReal.inv_two_add_inv_two]
    · dsimp [π_cand, ν, μ]
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.univ.prod ht), Measure.dirac_apply' _ ht]
      by_cases h0 : (0 : ℝ) ∈ t <;> by_cases h2 : (2 : ℝ) ∈ t <;> simp [h0, h2, h44]
  have hc_meas : Measurable c_enn := by dsimp [c_enn, C]; fun_prop
  have hπ_cost : ∫⁻ p, c_enn p ∂π_cand = ENNReal.ofReal 3 := by
    dsimp [π_cand]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hc_meas,
      lintegral_dirac' _ hc_meas, lintegral_dirac' _ hc_meas]
    dsimp [c_enn, C]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  have hcost_le : TauCeti.transportCost c_enn μ_tilde ν ≤ ENNReal.ofReal 3 :=
    hπ_cost ▸ TauCeti.transportCost_le_lintegral hπ_coupling c_enn
  have hfin_tilde := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost_le
  have hlhs_le : (TauCeti.transportCost c_enn μ_tilde ν).toReal ≤ 3 := by
    have h := (ENNReal.toReal_le_toReal hfin_tilde ENNReal.ofReal_ne_top).mpr hcost_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hrhs_eq : ζ * (TauCeti.transportCost c_enn μ ν).toReal +
      (1 - ζ) * (C z y_star - g y_star + ∫ y, g y ∂ν) = 8 := by
    rw [hopt_μν.trans TauCeti.kantorovichDualValue_zero]
    dsimp [ζ, C, z, y_star, g]; simp only [integral_zero]; norm_num
  refine ⟨hμ_prob, hμ_prob, hμ_comp, hμ_comp, by rw [hμ_supp]; norm_num [z],
    by rw [hμ_supp]; norm_num [z], ⟨by norm_num, by norm_num⟩, hcert, hopt_μν, hfin_tilde,
    by dsimp [ν]; rw [hμ_supp]; simp [y_star], by linarith⟩

end Papers.arxiv_2103_03606
