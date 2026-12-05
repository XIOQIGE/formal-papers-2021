module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Shchegolev, "On rate of
   convergence estimates for homogeneous discrete-time nonlinear Markov chains",
   arXiv:2105.09677, https://arxiv.org/abs/2105.09677. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09677.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total Variation Contraction Estimates and Completeness of `ProbabilityMeasure`

Kernel pushforward bounds in total variation distance via the lattice-meet decomposition
`μ = (μ ⊓ ν) + (μ - (μ ⊓ ν))`, yielding the one-step Lipschitz estimate (`\eqref{OneStep1lambda}`),
the two-step quadratic contraction estimate (`\eqref{lambda<alpha}` / `p₂ ≤ p₀ (1 - λ₂ p₀)`), and
Cauchy completeness of `ProbabilityMeasure E` under `MeasureTheory.tvDist`.

## Main declarations

* `Papers.arxiv_2105_09677.tvDist_comp_left_le_mul`: pushforward bound for a common finite
  measure `η`.
* `Papers.arxiv_2105_09677.tvDist_comp_pair_le_mul`: pushforward bound for equal-mass finite
  measures `μ'`, `ν'`.
* `Papers.arxiv_2105_09677.tvDist_oneStepLaw_le`: one-step bound
  `tvDist (oneStepLaw P μ) (oneStepLaw P ν) ≤ (1 + λ₁) * tvDist μ ν`.
* `Papers.arxiv_2105_09677.tvDist_twoStep_div_two_le`: two-step bound
  `p₂ ≤ p₀ * (λ₂ * (1 - p₀) + (1 - α₂))`.
* `Papers.arxiv_2105_09677.exists_tvDist_limit_probabilityMeasure`: Cauchy completeness of
  `(ProbabilityMeasure E, tvDist)` for sequences dominated by a vanishing sequence `b n → 0`.

## Source correspondence

* `main.tex` (`arXiv:2105.09677`, Section 2, lines 128–213 &
  264–271): total variation estimates for `μ Q_μ - ν Q_ν`, `μ P_μ - ν P_ν`, and Cauchy
  completeness in total variation.

## Formalization Notes

None in these contraction lemmas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2105_09677

section KernelPushforwardBounds

variable {E : Type*} [MeasurableSpace E]

private lemma measureReal_comp_eq_integral (κ : Kernel E E) [IsMarkovKernel κ]
    (η : Measure E) [IsFiniteMeasure η] {A : Set E} (hA : MeasurableSet A) :
    (κ ∘ₘ η).real A = ∫ x, (κ x).real A ∂η := by
  have hmeas : Measurable (fun x ↦ κ x A) := Kernel.measurable_coe κ hA
  have hle : ∀ x, κ x A ≤ 1 := fun x ↦ prob_le_one
  have hlint : ∫⁻ x, κ x A ∂η ≠ ⊤ := by
    have h1 : ∫⁻ x, κ x A ∂η ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂η := lintegral_mono hle
    simp only [lintegral_const, one_mul] at h1
    exact (h1.trans_lt (measure_lt_top η univ)).ne
  have hreal_int : Integrable (fun x ↦ (κ x A).toReal) η := by
    refine Integrable.of_mem_Icc 0 1 hmeas.ennreal_toReal.aemeasurable ?_
    exact ae_of_all η fun x ↦ ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle x)⟩
  rw [measureReal_def]
  change ((η.bind κ) A).toReal = ∫ x, (κ x).real A ∂η
  rw [Measure.bind_apply hA κ.aemeasurable,
    ← integral_toReal hmeas.aemeasurable (ae_of_all η fun x ↦ (hle x).trans_lt ENNReal.one_lt_top)]
  rfl

private lemma comp_add_measure (κ : Kernel E E) (μ₁ μ₂ : Measure E) :
    κ ∘ₘ (μ₁ + μ₂) = (κ ∘ₘ μ₁) + (κ ∘ₘ μ₂) := by
  ext A hA
  change (μ₁ + μ₂).bind κ A = μ₁.bind κ A + μ₂.bind κ A
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
    Measure.bind_apply hA κ.aemeasurable, lintegral_add_measure]

/-- Total variation bound for pushing a common finite measure `η` through two Markov kernels
`κ₁, κ₂` whose rows are within `C` in `tvDist`. -/
theorem tvDist_comp_left_le_mul (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (η : Measure E) [IsFiniteMeasure η] {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : E, tvDist (κ₁ x) (κ₂ x) ≤ C) :
    tvDist (κ₁ ∘ₘ η) (κ₂ ∘ₘ η) ≤ C * η.real univ := by
  have huniv : (κ₁ ∘ₘ η) univ = (κ₂ ∘ₘ η) univ := by simp
  have hnonneg : 0 ≤ (C / 2) * η.real univ := mul_nonneg (div_nonneg hC zero_le_two)
    measureReal_nonneg
  suffices hdiv : tvDist (κ₁ ∘ₘ η) (κ₂ ∘ₘ η) / 2 ≤ (C / 2) * η.real univ by linarith
  refine (tvDist_div_two_le_iff huniv hnonneg).mpr fun A hA ↦ ?_
  rw [measureReal_comp_eq_integral κ₁ η hA, measureReal_comp_eq_integral κ₂ η hA]
  have hint1 : Integrable (fun x ↦ (κ₁ x).real A) η := by
    refine Integrable.of_mem_Icc 0 1
      ((Kernel.measurable_coe κ₁ hA).ennreal_toReal.aemeasurable) ?_
    exact ae_of_all η fun x ↦ ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq
      probReal_univ⟩
  have hint2 : Integrable (fun x ↦ (κ₂ x).real A) η := by
    refine Integrable.of_mem_Icc 0 1
      ((Kernel.measurable_coe κ₂ hA).ennreal_toReal.aemeasurable) ?_
    exact ae_of_all η fun x ↦ ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq
      probReal_univ⟩
  rw [← integral_sub hint1 hint2]
  calc
    |∫ x, ((κ₁ x).real A - (κ₂ x).real A) ∂η|
      ≤ ∫ x, |(κ₁ x).real A - (κ₂ x).real A| ∂η := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ (κ₁ x).real A - (κ₂ x).real A)
    _ ≤ ∫ _, (C / 2) ∂η := by
        refine integral_mono_of_nonneg (ae_of_all η fun _ ↦ abs_nonneg _)
          (integrable_const (C / 2)) (ae_of_all η fun x ↦ ?_)
        exact (abs_measureReal_sub_le_tvDist_div_two (by simp) hA).trans
          (div_le_div_of_nonneg_right (hbound x) zero_le_two)
    _ = (C / 2) * η.real univ := by
        simp [integral_const, smul_eq_mul, mul_comm]

/-- Total variation bound for pushing two equal-mass finite measures `μ', ν'` through two Markov
kernels `κ₁, κ₂` with uniform cross-row bound `tvDist (κ₁ x) (κ₂ y) ≤ C`. -/
theorem tvDist_comp_pair_le_mul (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {μ' ν' : Measure E} [IsFiniteMeasure μ'] (hmass : μ' univ = ν' univ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x y : E, tvDist (κ₁ x) (κ₂ y) ≤ C) :
    tvDist (κ₁ ∘ₘ μ') (κ₂ ∘ₘ ν') ≤ C * μ'.real univ := by
  have : IsFiniteMeasure ν' := ⟨hmass ▸ measure_lt_top μ' univ⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ') (s := univ)) with hzero | hpos
  · have hμ0 : μ' = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (measure_ne_top μ' univ)).mp hzero.symm)
    have hν0 : ν' = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans (by simp [hμ0]))
    simp [hμ0, hν0]
  have hp_eq : ν'.real univ = μ'.real univ := by simp [measureReal_def, hmass]
  have huniv : (κ₁ ∘ₘ μ') univ = (κ₂ ∘ₘ ν') univ := by simp [hmass]
  have hnonneg : 0 ≤ (C / 2) * μ'.real univ := mul_nonneg (by positivity) hpos.le
  suffices hdiv : tvDist (κ₁ ∘ₘ μ') (κ₂ ∘ₘ ν') / 2 ≤ (C / 2) * μ'.real univ by linarith
  refine (tvDist_div_two_le_iff huniv hnonneg).mpr fun A hA ↦ ?_
  rw [measureReal_comp_eq_integral κ₁ μ' hA, measureReal_comp_eq_integral κ₂ ν' hA]
  set p : ℝ := μ'.real univ
  have hp_ne : μ'.real univ ≠ 0 := hpos.ne'
  have hint1 : Integrable (fun x ↦ (κ₁ x).real A) μ' := by
    refine Integrable.of_mem_Icc 0 1
      ((Kernel.measurable_coe κ₁ hA).ennreal_toReal.aemeasurable) ?_
    exact ae_of_all μ' fun x ↦ ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq
      probReal_univ⟩
  have hint2 : Integrable (fun y ↦ (κ₂ y).real A) ν' := by
    refine Integrable.of_mem_Icc 0 1
      ((Kernel.measurable_coe κ₂ hA).ennreal_toReal.aemeasurable) ?_
    exact ae_of_all ν' fun y ↦ ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq
      probReal_univ⟩
  have hprod1 : ∫ x, (κ₁ x).real A ∂μ' = p⁻¹ * ∫ x, (∫ _, (κ₁ x).real A ∂ν') ∂μ' := by
    simp only [integral_const, smul_eq_mul, hp_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ' fun x ↦ ?_)
    change (κ₁ x).real A = (μ'.real univ)⁻¹ * (μ'.real univ * (κ₁ x).real A)
    field_simp [hp_ne]
  have hprod2 : ∫ y, (κ₂ y).real A ∂ν' = p⁻¹ * ∫ _, (∫ y, (κ₂ y).real A ∂ν') ∂μ' := by
    simp only [integral_const, smul_eq_mul]
    change ∫ y, (κ₂ y).real A ∂ν' = (μ'.real univ)⁻¹ * (μ'.real univ * ∫ y, (κ₂ y).real A ∂ν')
    field_simp [hp_ne]
  have hconst_int : ∀ x : E, Integrable (fun _ : E ↦ (κ₁ x).real A) ν' := fun _ ↦
    integrable_const _
  have hsub_outer1 : Integrable (fun x ↦ ∫ _, (κ₁ x).real A ∂ν') μ' := by
    simpa [integral_const, smul_eq_mul, hp_eq] using hint1.const_mul p
  have hsub_outer2 : Integrable (fun _ : E ↦ ∫ y, (κ₂ y).real A ∂ν') μ' := integrable_const _
  rw [hprod1, hprod2, ← mul_sub, ← integral_sub hsub_outer1 hsub_outer2, abs_mul,
    abs_of_pos (inv_pos.mpr hpos)]
  have hinner : ∀ x : E, |(∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν')| ≤
      (C / 2) * p := fun x ↦ by
    rw [← integral_sub (hconst_int x) hint2]
    calc
      |∫ y, ((κ₁ x).real A - (κ₂ y).real A) ∂ν'|
        ≤ ∫ y, |(κ₁ x).real A - (κ₂ y).real A| ∂ν' := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ (κ₁ x).real A - (κ₂ y).real A)
      _ ≤ ∫ _, (C / 2) ∂ν' := by
          refine integral_mono_of_nonneg (ae_of_all ν' fun _ ↦ abs_nonneg _)
            (integrable_const (C / 2)) (ae_of_all ν' fun y ↦ ?_)
          exact (abs_measureReal_sub_le_tvDist_div_two (by simp) hA).trans
            (div_le_div_of_nonneg_right (hbound x y) zero_le_two)
      _ = (C / 2) * p := by simp [integral_const, smul_eq_mul, hp_eq, mul_comm]
  have houter : |∫ x, ((∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν')) ∂μ'| ≤
      ((C / 2) * p) * p := by
    calc
      |∫ x, ((∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν')) ∂μ'|
        ≤ ∫ x, |(∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν')| ∂μ' := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun x ↦ (∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν'))
      _ ≤ ∫ _, ((C / 2) * p) ∂μ' :=
          integral_mono_of_nonneg (ae_of_all μ' fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all μ' hinner)
      _ = ((C / 2) * p) * p := by simp [integral_const, smul_eq_mul, p, mul_comm]
  calc
    p⁻¹ * |∫ x, ((∫ _, (κ₁ x).real A ∂ν') - (∫ y, (κ₂ y).real A ∂ν')) ∂μ'|
      ≤ p⁻¹ * (((C / 2) * p) * p) := mul_le_mul_of_nonneg_left houter (inv_pos.mpr hpos).le
    _ = (C / 2) * p := by field_simp [hpos.ne']

private lemma tvDist_kernel_comp_overlap_le (κ₁ κ₂ : Kernel E E) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] (μ ν : ProbabilityMeasure E) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ x : E, tvDist (κ₁ x) (κ₂ x) ≤ C₁)
    (h2 : ∀ x y : E, tvDist (κ₁ x) (κ₂ y) ≤ C₂) :
    tvDist (κ₁ ∘ₘ (μ : Measure E)) (κ₂ ∘ₘ (ν : Measure E)) / 2 ≤
      (C₁ / 2) * (1 - tvDist (μ : Measure E) ν / 2) +
        (C₂ / 2) * (tvDist (μ : Measure E) ν / 2) := by
  let μm : Measure E := (μ : Measure E)
  let νm : Measure E := (ν : Measure E)
  let η : Measure E := μm ⊓ νm
  let μr : Measure E := μm - η
  let νr : Measure E := νm - η
  have hη_fin : IsFiniteMeasure η := isFiniteMeasure_of_le μm inf_le_left
  have hμr_fin : IsFiniteMeasure μr := isFiniteMeasure_of_le μm Measure.sub_le
  have hνr_fin : IsFiniteMeasure νr := isFiniteMeasure_of_le νm Measure.sub_le
  have hdecomp1 : μm = η + μr := by
    rw [add_comm, Measure.sub_add_cancel_of_le inf_le_left]
  have hdecomp2 : νm = η + νr := by
    rw [add_comm, Measure.sub_add_cancel_of_le inf_le_right]
  have hη_real : η.real univ = 1 - tvDist μm νm / 2 := by
    have hcons := two_mul_inf_real_univ_add_tvDist (μ := μm) (ν := νm)
    rw [probReal_univ (μ := μm), probReal_univ (μ := νm)] at hcons
    linarith
  have hμr_mass : μr univ = νr univ := sub_inf_univ_eq (by simp)
  have hμr_real : μr.real univ = tvDist μm νm / 2 := by
    linarith [tvDist_eq_two_mul_sub_inf_real_univ (μ := μm) (ν := νm) (by simp)]
  have htri : tvDist (κ₁ ∘ₘ μm) (κ₂ ∘ₘ νm) ≤
      tvDist (κ₁ ∘ₘ η) (κ₂ ∘ₘ η) + tvDist (κ₁ ∘ₘ μr) (κ₂ ∘ₘ νr) := by
    conv_lhs => rw [hdecomp1, hdecomp2, comp_add_measure, comp_add_measure]
    exact tvDist_add_le _ _ _ _
  have hb1 := tvDist_comp_left_le_mul κ₁ κ₂ η hC₁ h1
  have hb2 := tvDist_comp_pair_le_mul κ₁ κ₂ hμr_mass hC₂ h2
  rw [hη_real] at hb1
  rw [hμr_real] at hb2
  linarith

end KernelPushforwardBounds

section NonlinearContraction

variable {E : Type*} [MeasurableSpace E]

/-- One-step total-variation Lipschitz growth estimate: if
`∀ x μ ν, tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist μ ν`, then for any probability measures `μ, ν`,
`tvDist (oneStepLaw P μ) (oneStepLaw P ν) ≤ (1 + lam₁) * tvDist μ ν`. -/
theorem tvDist_oneStepLaw_le (P : NonlinearMarkovKernel E) {lam₁ : ℝ}
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E))
    (μ ν : ProbabilityMeasure E) :
    tvDist (oneStepLaw P μ : Measure E) (oneStepLaw P ν : Measure E) ≤
      (1 + lam₁) * tvDist (μ : Measure E) (ν : Measure E) := by
  have hx₀ : Nonempty E := by
    by_contra h
    have hempty : IsEmpty E := not_nonempty_iff.mp h
    have h1 : (μ : Measure E) univ = 1 := IsProbabilityMeasure.measure_univ
    rw [univ_eq_empty_iff.mpr hempty, measure_empty] at h1
    exact zero_ne_one h1
  let x₀ : E := Classical.choice hx₀
  have hd_nonneg : 0 ≤ tvDist (μ : Measure E) (ν : Measure E) := tvDist_nonneg
  have hC₁ : 0 ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E) :=
    tvDist_nonneg.trans (hlam₁ x₀ μ ν)
  have h2 : ∀ x y : E, tvDist (P μ x) (P ν y) ≤ 2 := fun x y ↦
    tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)
  have hcov := tvDist_kernel_comp_overlap_le (P μ) (P ν) μ ν hC₁ zero_le_two
    (fun x ↦ hlam₁ x μ ν) h2
  have hle1 : 1 - tvDist (μ : Measure E) (ν : Measure E) / 2 ≤ 1 := by linarith
  have hmul : (lam₁ * tvDist (μ : Measure E) (ν : Measure E) / 2) *
      (1 - tvDist (μ : Measure E) (ν : Measure E) / 2) ≤
      lam₁ * tvDist (μ : Measure E) (ν : Measure E) / 2 :=
    mul_le_of_le_one_right (by linarith) hle1
  rw [coe_oneStepLaw, coe_oneStepLaw]
  linarith

/-- Two-step quadratic total-variation estimate: under uniform two-step Dobrushin minorization
`tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂)` (`α₂ ≤ 1`) and two-step
Lipschitz bound `lam₂ ≥ 0`, setting `p₀ = tvDist μ ν / 2` and
`p₂ = tvDist (chainLaw P μ 2) (chainLaw P ν 2) / 2` gives
`p₂ ≤ p₀ * (lam₂ * (1 - p₀) + (1 - α₂))`. -/
theorem tvDist_twoStep_div_two_le (P : NonlinearMarkovKernel E) {α₂ lam₂ : ℝ}
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hα₂_le : α₂ ≤ 1) (hlam₂_nonneg : 0 ≤ lam₂) (μ ν : ProbabilityMeasure E) :
    tvDist (chainLaw P μ 2 : Measure E) (chainLaw P ν 2 : Measure E) / 2 ≤
      (tvDist (μ : Measure E) (ν : Measure E) / 2) *
        (lam₂ * (1 - tvDist (μ : Measure E) (ν : Measure E) / 2) + (1 - α₂)) := by
  have hC₁ : 0 ≤ lam₂ * tvDist (μ : Measure E) (ν : Measure E) :=
    mul_nonneg hlam₂_nonneg tvDist_nonneg
  have hC₂ : 0 ≤ 2 * (1 - α₂) := by linarith
  have hcov := tvDist_kernel_comp_overlap_le (twoStepKernel P μ) (twoStepKernel P ν) μ ν hC₁ hC₂
    (fun x ↦ hlam₂ x μ ν) (fun x y ↦ hα₂ x y μ ν)
  rw [coe_chainLaw_two, coe_chainLaw_two]
  linarith

/-- Linear two-step contraction:
`tvDist (chainLaw P μ 2) (chainLaw P ν 2) ≤ (1 - α₂ + lam₂) * tvDist μ ν`. -/
theorem tvDist_twoStep_le_mul (P : NonlinearMarkovKernel E) {α₂ lam₂ : ℝ}
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hα₂_le : α₂ ≤ 1) (hlam₂_nonneg : 0 ≤ lam₂) (μ ν : ProbabilityMeasure E) :
    tvDist (chainLaw P μ 2 : Measure E) (chainLaw P ν 2 : Measure E) ≤
      (1 - α₂ + lam₂) * tvDist (μ : Measure E) (ν : Measure E) := by
  have hq := tvDist_twoStep_div_two_le P hα₂ hlam₂ hα₂_le hlam₂_nonneg μ ν
  have hp0 : 0 ≤ tvDist (μ : Measure E) (ν : Measure E) / 2 := div_nonneg tvDist_nonneg zero_le_two
  have h1 : lam₂ * (1 - tvDist (μ : Measure E) (ν : Measure E) / 2) ≤ lam₂ :=
    mul_le_of_le_one_right hlam₂_nonneg
      (by linarith [tvDist_nonneg (μ := (μ : Measure E)) (ν := (ν : Measure E))])
  nlinarith

/-- Quadratic two-step bound in the critical case `lam₂ = α₂`:
`p₂ ≤ p₀ * (1 - lam₂ * p₀)`. -/
theorem tvDist_twoStep_div_two_le_critical (P : NonlinearMarkovKernel E) {lam₂ : ℝ}
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - lam₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₂_le : lam₂ ≤ 1) (hlam₂_nonneg : 0 ≤ lam₂) (μ ν : ProbabilityMeasure E) :
    tvDist (chainLaw P μ 2 : Measure E) (chainLaw P ν 2 : Measure E) / 2 ≤
      (tvDist (μ : Measure E) (ν : Measure E) / 2) *
        (1 - lam₂ * (tvDist (μ : Measure E) (ν : Measure E) / 2)) := by
  have hq := tvDist_twoStep_div_two_le P hα₂ hlam₂ hlam₂_le hlam₂_nonneg μ ν
  linarith

end NonlinearContraction

section Completeness

variable {E : Type*} [MeasurableSpace E]

private lemma tendsto_sum_range_real {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hg : ∀ i, Tendsto (fun n ↦ g n i) atTop (𝓝 (a i))) (N : ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range N, g n i) atTop (𝓝 (∑ i ∈ Finset.range N, a i)) := by
  induction N with
  | zero => simp
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hg N)

/-- Cauchy completeness of `ProbabilityMeasure E` under `MeasureTheory.tvDist`: any sequence
`μ : ℕ → ProbabilityMeasure E` with `∀ n m, n ≤ m → tvDist (μ n) (μ m) / 2 ≤ b n` where
`0 ≤ b n` and `b n → 0` converges in total variation to a probability measure `π` at rate
`tvDist (μ n) π / 2 ≤ b n`. -/
theorem exists_tvDist_limit_probabilityMeasure {μ : ℕ → ProbabilityMeasure E} {b : ℕ → ℝ}
    (hb0 : ∀ n, 0 ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hcauchy : ∀ n m, n ≤ m → tvDist (μ n : Measure E) (μ m : Measure E) / 2 ≤ b n) :
    ∃ π : ProbabilityMeasure E,
      ∀ n, tvDist (μ n : Measure E) (π : Measure E) / 2 ≤ b n := by
  classical
  have hconv : ∀ (A : Set E), MeasurableSet A →
      ∃ l : ℝ, Tendsto (fun n ↦ (μ n : Measure E).real A) atTop (𝓝 l) := fun A hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h1 := (abs_measureReal_sub_le_tvDist_div_two
      (μ := (μ m : Measure E)) (ν := (μ n : Measure E)) (by simp) hA).trans (hcauchy m n hmn)
    have h2 := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 m)] at h2
    rw [Real.dist_eq]; linarith
  let L : ∀ (A : Set E), MeasurableSet A → ℝ := fun A hA ↦ (hconv A hA).choose
  have hL : ∀ A hA, Tendsto (fun n ↦ (μ n : Measure E).real A) atTop (𝓝 (L A hA)) :=
    fun A hA ↦ (hconv A hA).choose_spec
  have hL0 : ∀ A hA, 0 ≤ L A hA := fun A hA ↦
    ge_of_tendsto (hL A hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hLunif : ∀ n A hA, |(μ n : Measure E).real A - L A hA| ≤ b n := fun n A hA ↦
    le_of_tendsto (tendsto_const_nhds.sub (hL A hA)).abs
      (eventually_atTop.mpr ⟨n, fun m hnm ↦
        (abs_measureReal_sub_le_tvDist_div_two
          (μ := (μ n : Measure E)) (ν := (μ m : Measure E)) (by simp) hA).trans
          (hcauchy n m hnm)⟩)
  have hL_empty : L ∅ .empty = 0 := tendsto_nhds_unique (hL ∅ .empty) (by simp)
  have hL_univ : L univ .univ = 1 := tendsto_nhds_unique (hL univ .univ) (by simp [Measure.real])
  let πm : Measure E := Measure.ofMeasurable (fun A hA ↦ ENNReal.ofReal (L A hA))
    (by simp [hL_empty]) (by
      intro f hf hdisj
      have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
      let T : ℕ → Set E := fun N ↦ ⋃ i : ℕ, f (i + N)
      have hTm : ∀ N, MeasurableSet (T N) := fun N ↦ MeasurableSet.iUnion fun i ↦ hf (i + N)
      have hpartial : ∀ N,
          L (⋃ i, f i) hU = (∑ i ∈ Finset.range N, L (f i) (hf i)) + L (T N) (hTm N) := fun N ↦ by
        let S : Set E := ⋃ i ∈ Finset.range N, f i
        have hST_u : S ∪ T N = ⋃ i, f i := by
          ext x; simp only [S, T, mem_union, mem_iUnion, Finset.mem_range]
          refine ⟨by rintro (⟨i, _, hi⟩ | ⟨i, hi⟩); exacts [⟨i, hi⟩, ⟨i + N, hi⟩], ?_⟩
          rintro ⟨i, hi⟩
          by_cases hlt : i < N
          · exact Or.inl ⟨i, hlt, hi⟩
          · exact Or.inr ⟨i - N, by rwa [Nat.sub_add_cancel (not_lt.mp hlt)]⟩
        have hST_d : Disjoint S (T N) := Set.disjoint_left.mpr fun x hxS hxT ↦ by
          simp only [S, T, mem_iUnion, Finset.mem_range] at hxS hxT
          obtain ⟨i, _, hxi⟩ := hxS; obtain ⟨j, hxj⟩ := hxT
          exact (hdisj (by omega : i ≠ j + N)).le_bot ⟨hxi, hxj⟩
        have heq_n : ∀ n, (μ n : Measure E).real (⋃ i, f i) =
            (∑ i ∈ Finset.range N, (μ n : Measure E).real (f i)) +
              (μ n : Measure E).real (T N) := fun n ↦ by
          rw [← hST_u, measureReal_union (h₁ := measure_ne_top _ S)
            (h₂ := measure_ne_top _ (T N)) hST_d (hTm N),
            measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)]
        exact tendsto_nhds_unique (hL (⋃ i, f i) hU)
          (by simpa only [← heq_n] using
            (tendsto_sum_range_real (fun i ↦ hL (f i) (hf i)) N).add (hL (T N) (hTm N)))
      have htail : Tendsto (fun N ↦ L (T N) (hTm N)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
        have hbn : b n < δ / 2 := by
          have h := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 n)] at h
        have hT_anti : Antitone T := fun a b hab x hx ↦ by
          simp only [T, mem_iUnion] at hx ⊢; obtain ⟨i, hi⟩ := hx
          exact ⟨i + (b - a), by rwa [Nat.add_assoc, Nat.sub_add_cancel hab]⟩
        have hT_inter : (⋂ N : ℕ, T N) = ∅ := by
          ext x; simp only [T, mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall]
          by_cases hx : ∃ i, x ∈ f i
          · obtain ⟨i, hxi⟩ := hx
            exact ⟨i + 1, fun ⟨j, hxj⟩ ↦ (hdisj (by omega : i ≠ j + (i + 1))).le_bot ⟨hxi, hxj⟩⟩
          · push Not at hx; exact ⟨0, fun ⟨j, hxj⟩ ↦ hx j (by simpa using hxj)⟩
        have hμ_t : Tendsto (fun N ↦ (μ n : Measure E).real (T N)) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun N ↦ (μ n : Measure E) (T N)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, hT_inter, measure_empty] using
              tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
                ⟨0, measure_ne_top _ _⟩
          simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht1
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμ_t) (δ / 2) (half_pos hδ)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL0 (T N) (hTm N))]
        have h1 := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
        have h2 := hLunif n (T N) (hTm N); rw [abs_sub_comm] at h2
        linarith [(abs_sub_le_iff.mp h2).1]
      have hhasSum : HasSum (fun i ↦ L (f i) (hf i)) (L (⋃ i, f i) hU) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL0 (f i) (hf i))]
        have hsub : (fun N ↦ ∑ i ∈ Finset.range N, L (f i) (hf i)) =
            fun N ↦ L (⋃ i, f i) hU - L (T N) (hTm N) := by ext N; linarith [hpartial N]
        rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub htail
      rw [← hhasSum.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL0 (f i) (hf i)) hhasSum.summable])
  have hπ_prob : IsProbabilityMeasure πm :=
    ⟨by rw [Measure.ofMeasurable_apply univ .univ, hL_univ, ENNReal.ofReal_one]⟩
  refine ⟨⟨πm, hπ_prob⟩, fun n ↦
    (tvDist_div_two_le_iff (μ := (μ n : Measure E)) (ν := πm) (by simp) (hb0 n)).mpr fun A hA ↦ ?_⟩
  have hπA : πm.real A = L A hA := by
    rw [measureReal_def, Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hL0 A hA)]
  rw [hπA]; exact hLunif n A hA

end Completeness

end Papers.arxiv_2105_09677
