module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
public import Papers.arxiv_2112_14189.Section4Theorem3

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4, Remark 1: Kolmogorov Continuous Modification for Kernel Itô Integrals

Formalizes Remark 1 of Section 4 of `arXiv:2112.14189v1` (`main.tex`,
lines 752–754): if `𝒦(t, s)` is jointly measurable, vanishes for `t ≤ s`, and satisfies
`∫₀ᵀ |𝒦(t, s) - 𝒦(t', s)|² ds ≤ C |t - t'|²`, then for every Itô process
`X_t = X_0 + ∫₀ᵗ σ_s dW_s + ∫₀ᵗ b_s ds` with bounded strongly predictable `b, σ`, the kernel
integral `∫₀ᵗ 𝒦(t, s) dX_s` admits a continuous (and `γ`-Hölder for every `0 < γ < 1 / 2`)
modification on `[0, T]`.

## Main declarations

* `Papers.arxiv_2112_14189.sq_setIntegral_le_measure_mul_integral_sq` (Cauchy–Schwarz helper),
* `Papers.arxiv_2112_14189.remark_1_continuous_modification`.

## Source correspondence

* `main.tex` (Section 4, lines 752–754): Remark 1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

section Remark1

lemma sq_setIntegral_le_measure_mul_integral_sq {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsFiniteMeasure μ] {E : Set Ω'} (_hE : MeasurableSet E)
    {g : Ω' → ℝ} (hg_int : Integrable g μ) (hg_sq : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω in E, |g ω| ∂μ) ^ 2 ≤ μ.real E * ∫ ω, g ω ^ 2 ∂μ := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := E)) with h0 | hpos
  · have hμ0 : μ E = 0 := by
      have hfin : μ E ≠ ⊤ := measure_ne_top μ E
      rw [← ENNReal.ofReal_toReal hfin]; change ENNReal.ofReal (μ.real E) = 0
      rw [← h0, ENNReal.ofReal_zero]
    rw [Measure.restrict_eq_zero.mpr hμ0, ← h0]; norm_num
  · let ν : Measure Ω' := μ.restrict E
    have hν : ν Set.univ = ENNReal.ofReal (μ.real E) := by
      rw [Measure.restrict_apply_univ, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ E)]
    let c : ℝ := (∫ ω, |g ω| ∂ν) / μ.real E
    have hnonneg : 0 ≤ ∫ ω, (|g ω| - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    have hint_abs : Integrable (fun ω ↦ |g ω|) ν := hg_int.abs.restrict
    have hint_sq : Integrable (fun ω ↦ |g ω| ^ 2) ν := by simpa only [sq_abs] using hg_sq.restrict
    have hint_c : Integrable (fun _ : Ω' ↦ c ^ 2) ν := integrable_const _
    have hint_cross : Integrable (fun ω ↦ 2 * c * |g ω|) ν := hint_abs.const_mul _
    have h_exp : ∫ ω, (|g ω| - c) ^ 2 ∂ν =
        (∫ ω, |g ω| ^ 2 ∂ν) - (∫ ω, 2 * c * |g ω| ∂ν) + ∫ _ : Ω', c ^ 2 ∂ν := by
      have h_id (ω : Ω') : (|g ω| - c) ^ 2 = (|g ω| ^ 2 - 2 * c * |g ω|) + c ^ 2 := by ring
      have hsub1 : Integrable (fun ω ↦ |g ω| ^ 2 - 2 * c * |g ω|) ν := hint_sq.sub hint_cross
      rw [integral_congr_ae (.of_forall h_id), integral_add hsub1 hint_c]
      congr 1; exact integral_sub hint_sq hint_cross
    have hconst : ∫ _ : Ω', c ^ 2 ∂ν = μ.real E * c ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real_def, hν, ENNReal.toReal_ofReal hpos.le,
        mul_comm]
    rw [hconst, integral_const_mul] at h_exp
    have hc_def : c * μ.real E = ∫ ω, |g ω| ∂ν := div_mul_cancel₀ _ hpos.ne'
    have hsq_le : ∫ ω, |g ω| ^ 2 ∂ν ≤ ∫ ω, g ω ^ 2 ∂μ := by
      simp_rw [sq_abs]
      exact setIntegral_le_integral hg_sq (.of_forall fun _ ↦ sq_nonneg _)
    have h_quad : 0 ≤ (∫ ω, g ω ^ 2 ∂μ) - 2 * c * (c * μ.real E) + μ.real E * c ^ 2 := by
      rw [hc_def]; linarith
    have hle : c ^ 2 * μ.real E ≤ ∫ ω, g ω ^ 2 ∂μ := by linarith
    have hfinal : (∫ ω in E, |g ω| ∂μ) ^ 2 = (c ^ 2 * μ.real E) * μ.real E := by
      change (∫ ω, |g ω| ∂ν) ^ 2 = (c ^ 2 * μ.real E) * μ.real E
      rw [← hc_def]; ring
    rw [hfinal]; nlinarith

private lemma nnvolume_lintegral_Ioc_le_Icc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf_zero : ∀ s, T ≤ s → f s = 0) (u : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 u, f (s : ℝ) ∂nnvolume ≤
      ∫⁻ s in Set.Icc (0 : ℝ) T, f s ∂volume := by
  let T_nn : ℝ≥0 := ⟨T, hT⟩
  have h_sub : ∫⁻ s in Set.Ioc 0 u, f (s : ℝ) ∂nnvolume ≤
      ∫⁻ s in Set.Icc 0 T_nn, f (s : ℝ) ∂nnvolume := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioc 0 u
    · by_cases hsT : (s : ℝ) ≤ T
      · rw [indicator_of_mem hs, indicator_of_mem (⟨s.coe_nonneg, hsT⟩ : s ∈ Set.Icc 0 T_nn)]
      · push Not at hsT; rw [indicator_of_mem hs, hf_zero s hsT.le]; simp
    · rw [indicator_of_notMem hs]; simp
  refine h_sub.trans_eq ?_
  have hmap : ∫⁻ s in Set.Icc (0 : ℝ) T, f s ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫⁻ s in Set.Icc (0 : ℝ) T, f s ∂volume := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (fun x hx ↦ (Set.mem_Icc.mp hx).1)]
  have hpre : NNReal.toReal ⁻¹' Set.Icc (0 : ℝ) T = Set.Icc 0 T_nn := by
    ext s; exact ⟨fun hs ↦ ⟨_root_.zero_le, NNReal.coe_le_coe.mp hs.2⟩,
      fun hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩⟩
  rw [← hmap, setLIntegral_map measurableSet_Icc hf NNReal.continuous_coe.measurable, hpre]

private lemma integrable_sq_and_integral_le_of_lintegral_le {T : ℝ}
    {g : ℝ → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB0 : 0 ≤ B)
    (hg_le : ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (g s ^ 2) ∂volume ≤ ENNReal.ofReal B) :
    IntegrableOn (fun s ↦ g s ^ 2) (Set.Icc (0 : ℝ) T) volume ∧
      ∫ s in Set.Icc (0 : ℝ) T, g s ^ 2 ∂volume ≤ B := by
  have hint : IntegrableOn (fun s ↦ g s ^ 2) (Set.Icc (0 : ℝ) T) volume := by
    refine ⟨(hg_meas.pow_const 2).aestronglyMeasurable.restrict, ?_⟩
    change ∫⁻ s in Set.Icc (0 : ℝ) T, ‖g s ^ 2‖ₑ ∂volume < ⊤
    have hlt : ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (g s ^ 2) ∂volume < ⊤ :=
      hg_le.trans_lt ENNReal.ofReal_lt_top
    refine hlt.trans_eq' (setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB0,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  exact hg_le

private lemma integrableOn_nnvolume_Ioc_of_Icc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_int : IntegrableOn g (Set.Icc (0 : ℝ) T) volume) :
    IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Set.Ioc 0 ⟨T, hT⟩) nnvolume := by
  refine ⟨(hg_meas.comp NNReal.continuous_coe.measurable).aestronglyMeasurable.restrict, ?_⟩
  have hmap : ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖g s‖ₑ ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖g s‖ₑ ∂volume := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun x hx ↦ (Set.mem_Ioc.mp hx).1.le)]
  have hpre : NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) T = Set.Ioc 0 ⟨T, hT⟩ := by
    ext s; exact ⟨fun hs ↦ ⟨NNReal.coe_pos.mp hs.1, NNReal.coe_le_coe.mp hs.2⟩,
      fun hs ↦ ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩⟩
  have hle : ∫⁻ s in Set.Ioc (0 : ℝ≥0) ⟨T, hT⟩, ‖g (s : ℝ)‖ₑ ∂nnvolume =
      ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖g s‖ₑ ∂volume := by
    rw [← hmap, setLIntegral_map measurableSet_Ioc (by fun_prop) NNReal.continuous_coe.measurable,
      hpre]
  change ∫⁻ s in Set.Ioc (0 : ℝ≥0) ⟨T, hT⟩, ‖g (s : ℝ)‖ₑ ∂nnvolume < ⊤
  rw [hle]
  exact (hg_int.mono_set Ioc_subset_Icc_self).2

private lemma integral_nnvolume_Ioc_eq_volume {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg_meas : Measurable g) :
    ∫ s in Set.Ioc (0 : ℝ≥0) ⟨T, hT⟩, g (s : ℝ) ∂nnvolume =
      ∫ s in Set.Ioc (0 : ℝ) T, g s ∂volume := by
  have hmap : ∫ s in Set.Ioc (0 : ℝ) T, g s ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) =
      ∫ s in Set.Ioc (0 : ℝ) T, g s ∂volume := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun x hx ↦ (Set.mem_Ioc.mp hx).1.le)]
  have hpre : NNReal.toReal ⁻¹' Set.Ioc (0 : ℝ) T = Set.Ioc 0 ⟨T, hT⟩ := by
    ext s; exact ⟨fun hs ↦ ⟨NNReal.coe_pos.mp hs.1, NNReal.coe_le_coe.mp hs.2⟩,
      fun hs ↦ ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩⟩
  rw [← hmap, setIntegral_map measurableSet_Ioc hg_meas.aestronglyMeasurable
    NNReal.continuous_coe.aemeasurable, hpre]

private lemma brownianIntegrable_of_sq_lintegral_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {k : ℝ → ℝ} (hk_meas : Measurable k) (hk_zero : ∀ s, T ≤ s → k s = 0)
    {B : ℝ} (_hB0 : 0 ≤ B)
    (hk_sq : ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (k s ^ 2) ∂volume ≤ ENNReal.ofReal B)
    {σ : ℝ≥0 → Ω → ℝ} (hσ_pred : IsStronglyPredictable ℱ σ) {M : ℝ} (hσ_bdd : ∀ s ω, |σ s ω| ≤ M) :
    BrownianIntegrable ℱ P (fun s ω ↦ k (s : ℝ) * σ s ω) := by
  have hk_pred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ k (s : ℝ)) :=
    (hk_meas.comp NNReal.continuous_coe.measurable).stronglyMeasurable.comp_measurable
      ℱ.measurable_fst_predictable
  refine ⟨hk_pred.mul hσ_pred, fun u ↦ ?_⟩
  have hsm : AEStronglyMeasurable (Function.uncurry (fun (s : ℝ≥0) (ω : Ω) ↦ k (s : ℝ) * σ s ω))
      ((timeMeasure u).prod P) :=
    ((hk_pred.mul hσ_pred).mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, memLp_two_iff_integrable_sq hsm]
  refine ⟨hsm.pow 2, ?_⟩
  have hbound : ∫⁻ p : ℝ≥0 × Ω,
      ‖(Function.uncurry (fun (s : ℝ≥0) (ω : Ω) ↦ k (s : ℝ) * σ s ω) p) ^ 2‖ₑ
      ∂((timeMeasure u).prod P) ≤ ENNReal.ofReal (M ^ 2 * B) := by
    calc ∫⁻ p : ℝ≥0 × Ω,
          ‖(Function.uncurry (fun (s : ℝ≥0) (ω : Ω) ↦ k (s : ℝ) * σ s ω) p) ^ 2‖ₑ
          ∂((timeMeasure u).prod P)
        ≤ ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (k (p.1 : ℝ) ^ 2)
            ∂((timeMeasure u).prod P) := by
          refine lintegral_mono fun p ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), Function.uncurry_apply_pair,
            mul_pow, ← ENNReal.ofReal_mul (sq_nonneg M)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm (k (p.1 : ℝ) ^ 2)]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (σ p.1 p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd p.1 p.2) 2
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ s in Set.Ioc 0 u, ENNReal.ofReal (k (s : ℝ) ^ 2) ∂nnvolume := by
          rw [lintegral_prod _ (by fun_prop : Measurable _).aemeasurable]
          simp_rw [lintegral_const, measure_univ, mul_one]
          rw [lintegral_const_mul _ (by fun_prop : Measurable _), timeMeasure_def, ← nnvolume_def]
      _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal B := by
          gcongr
          exact (nnvolume_lintegral_Ioc_le_Icc hT
            (ENNReal.measurable_ofReal.comp (hk_meas.pow_const 2))
            (fun s hs ↦ by simp [hk_zero s hs]) u).trans hk_sq
      _ = ENNReal.ofReal (M ^ 2 * B) := (ENNReal.ofReal_mul (sq_nonneg M)).symm
  exact hbound.trans_lt ENNReal.ofReal_lt_top

/-- **Remark 1**: if `𝒦(t, s)` is jointly measurable, vanishes for `t ≤ s`, and satisfies the
`L²` Lipschitz bound `∫₀ᵀ |𝒦(t, s) - 𝒦(t', s)|² ds ≤ C |t - t'|²`, then for every Itô process
`X_t = X_0 + ∫₀ᵗ σ_s dW_s + ∫₀ᵗ b_s ds` with bounded strongly predictable `b, σ`, the process
`I_t = ∫₀ᵗ 𝒦(t, s) dX_s` admits a continuous (and `γ`-Hölder for every `0 < γ < 1 / 2`)
modification on `[0, T]`. -/
theorem remark_1_continuous_modification {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W b σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ} (hT : 0 ≤ T) {𝒦 : ℝ → ℝ → ℝ} (hK_meas : Measurable (Function.uncurry 𝒦))
    (hK_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, t ≤ s → 𝒦 t s = 0)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ t' ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal ((𝒦 t s - 𝒦 t' s) ^ 2) ∂volume ≤
        ENNReal.ofReal (C * (t - t') ^ 2))
    (hb_pred : IsStronglyPredictable ℱ b) (hσ_pred : IsStronglyPredictable ℱ σ)
    {M : ℝ} (hb_bdd : ∀ s ω, |b s ω| ≤ M) (hσ_bdd : ∀ s ω, |σ s ω| ≤ M) :
    let I : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω ↦
      hW.itoIntegral (fun s ω' ↦ 𝒦 t.1 (s : ℝ) * σ s ω') ⟨t.1, t.2.1⟩ ω +
        ∫ s in Set.Ioc 0 (⟨t.1, t.2.1⟩ : ℝ≥0), 𝒦 t.1 (s : ℝ) * b s ω ∂nnvolume
    ∃ Y : Set.Icc (0 : ℝ) T → Ω → ℝ, IsModification P I Y ∧ (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        MemHolder γ (fun t ↦ Y t ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro I
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC_pos (t t' : Set.Icc (0 : ℝ) T) :
      ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal ((𝒦 t.1 s - 𝒦 t'.1 s) ^ 2) ∂volume ≤
        ENNReal.ofReal (C₀ * (t.1 - t'.1) ^ 2) :=
    (hC t.1 t.2 t'.1 t'.2).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)))
  have hK_slice_meas (t : ℝ) : Measurable (𝒦 t) :=
    hK_meas.comp (measurable_const.prodMk measurable_id)
  have hK_slice_sq (t : Set.Icc (0 : ℝ) T) :
      ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal (𝒦 t.1 s ^ 2) ∂volume ≤
        ENNReal.ofReal (C₀ * t.1 ^ 2) := by
    have h0 := hC_pos t ⟨0, left_mem_Icc.mpr hT⟩
    change ∫⁻ s in Set.Icc (0 : ℝ) T, ENNReal.ofReal ((𝒦 t.1 s - 𝒦 0 s) ^ 2) ∂volume ≤
      ENNReal.ofReal (C₀ * (t.1 - 0) ^ 2) at h0
    rw [sub_zero] at h0
    refine h0.trans_eq' (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
    rw [hK_zero 0 (left_mem_Icc.mpr hT) s (Set.mem_Icc.mp hs).1, sub_zero]
  have hK_zero_T (t : Set.Icc (0 : ℝ) T) (s : ℝ) (hs : T ≤ s) : 𝒦 t.1 s = 0 :=
    hK_zero t.1 t.2 s (t.2.2.trans hs)
  have hH_bi (t : Set.Icc (0 : ℝ) T) :
      BrownianIntegrable ℱ P (fun s ω ↦ 𝒦 t.1 (s : ℝ) * σ s ω) :=
    brownianIntegrable_of_sq_lintegral_bound hT (hK_slice_meas t.1) (hK_zero_T t)
      (mul_nonneg hC₀ (sq_nonneg t.1)) (hK_slice_sq t) hσ_pred hσ_bdd
  let T_nn : ℝ≥0 := ⟨T, hT⟩
  have hM₀ : 0 ≤ M := by
    by_contra hlt; push Not at hlt
    have h_empty : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ by
      linarith [abs_nonneg (b 0 ω), hb_bdd 0 ω]
    have h_one : (1 : ℝ≥0∞) = 0 := by simpa [h_empty] using (measure_univ : P Set.univ = 1)
    exact one_ne_zero h_one
  let K_kol : ℝ≥0 := ⟨2 * M ^ 2 * (1 + T) * C₀, by positivity⟩
  have hI_meas_drift (t : Set.Icc (0 : ℝ) T) :
      StronglyMeasurable (fun ω ↦
        ∫ s in Set.Ioc 0 (⟨t.1, t.2.1⟩ : ℝ≥0), 𝒦 t.1 (s : ℝ) * b s ω ∂nnvolume) := by
    have hsm_uncurry :
        StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦ 𝒦 t.1 (s : ℝ) * b s ω) :=
      ((hK_slice_meas t.1).comp NNReal.continuous_coe.measurable).stronglyMeasurable.comp_measurable
        measurable_fst |>.mul (hb_pred.mono ℱ.predictable_le_prod)
    exact hsm_uncurry.integral_prod_left'
  have hI_aem (t : Set.Icc (0 : ℝ) T) : AEStronglyMeasurable (I t) P :=
    (hW.memLp_itoIntegral hc (hH_bi t) ⟨t.1, t.2.1⟩).aestronglyMeasurable.add
      (hI_meas_drift t).aestronglyMeasurable
  let J : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ↦ (hI_aem t).mk (I t)
  have hIJ (t : Set.Icc (0 : ℝ) T) : I t =ᵐ[P] J t := (hI_aem t).ae_eq_mk
  have hkol_bound (t t' : Set.Icc (0 : ℝ) T) :
      ∫⁻ ω, edist (I t ω) (I t' ω) ^ (2 : ℝ) ∂P ≤ K_kol * edist t t' ^ (2 : ℝ) := by
    let H : Set.Icc (0 : ℝ) T → ℝ≥0 → Ω → ℝ := fun u s ω ↦ 𝒦 u.1 (s : ℝ) * σ s ω
    have hH_T (u : Set.Icc (0 : ℝ) T) :
        hW.itoIntegral (H u) ⟨u.1, u.2.1⟩ =ᵐ[P] hW.itoIntegral (H u) T_nn := by
      let u_nn : ℝ≥0 := ⟨u.1, u.2.1⟩
      have huT : u_nn ≤ T_nn := NNReal.coe_le_coe.mp u.2.2
      have hind := (hW.itoIntegral_indicator_Iic_indist hc (hH_bi u) u_nn).ae_eq_eval T_nn
      rw [min_eq_right huT] at hind
      refine hind.symm.trans (EventuallyEq.of_eq ?_)
      congr 1; ext s ω
      by_cases hs : s ≤ u_nn
      · rw [ite_eq_left hs]
      · push Not at hs; rw [ite_eq_right hs.not_ge]
        dsimp only [H]; rw [hK_zero u.1 u.2 s (NNReal.coe_lt_coe.mpr hs).le, zero_mul]
    have hdiff_bi : BrownianIntegrable ℱ P (H t - H t') := by
      have hsub_pred : IsStronglyPredictable ℱ (H t - H t') :=
        (hH_bi t).isStronglyPredictable.sub (hH_bi t').isStronglyPredictable
      refine ((hH_bi t).add ((hH_bi t').const_mul (-1))).congr hsub_pred fun _ ↦
        EventuallyEq.of_eq (funext fun ⟨s, ω⟩ ↦ by
          change H t s ω + (-1) * H t' s ω = H t s ω - H t' s ω; ring)
    have hdiff_ito_ae :
        (fun ω ↦ hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
          hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) =ᵐ[P]
          hW.itoIntegral (H t - H t') T_nn := by
      filter_upwards [hH_T t, hH_T t',
        (hW.itoIntegral_sub_indist hc (hH_bi t) (hH_bi t')).ae_eq_eval T_nn] with ω ht1 ht2 hsub
      rw [ht1, ht2]
      exact hsub.symm
    have hdiff_k_int := integrable_sq_and_integral_le_of_lintegral_le
      ((hK_slice_meas t.1).sub (hK_slice_meas t'.1)) (mul_nonneg hC₀ (sq_nonneg _)) (hC_pos t t')
    have h_ito_sq_le :
        ∫ ω, (hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
            hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) ^ 2 ∂P ≤
          M ^ 2 * (C₀ * (t.1 - t'.1) ^ 2) := by
      have hsq_ae :
          (fun ω ↦ (hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
            hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) ^ 2) =ᵐ[P]
            fun ω ↦ (hW.itoIntegral (H t - H t') T_nn ω) ^ 2 :=
        hdiff_ito_ae.mono fun ω hω ↦ congrArg (· ^ 2) hω
      rw [integral_congr_ae hsq_ae, hW.integral_sq_itoIntegral hc hdiff_bi T_nn]
      have h_integrand_le : ∀ p : ℝ≥0 × Ω,
          ((H t - H t') p.1 p.2) ^ 2 ≤ M ^ 2 * (𝒦 t.1 (p.1 : ℝ) - 𝒦 t'.1 (p.1 : ℝ)) ^ 2 := by
        intro ⟨s, ω⟩
        dsimp only [Pi.sub_apply, H]
        rw [show 𝒦 t.1 (s : ℝ) * σ s ω - 𝒦 t'.1 (s : ℝ) * σ s ω =
            (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) * σ s ω by ring, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _) |>.trans_eq (mul_comm _ _)
        rw [← sq_abs (σ s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bdd s ω) 2
      have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦
          M ^ 2 * (𝒦 t.1 (p.1 : ℝ) - 𝒦 t'.1 (p.1 : ℝ)) ^ 2) ((timeMeasure T_nn).prod P) := by
        have h_nn_int : Integrable (fun s : ℝ≥0 ↦
            M ^ 2 * (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2) (timeMeasure T_nn) := by
          refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
          have hl := nnvolume_lintegral_Ioc_le_Icc hT
            (ENNReal.measurable_ofReal.comp
              (((hK_slice_meas t.1).sub (hK_slice_meas t'.1)).pow_const 2))
            (fun s hs ↦ by simp [hK_zero_T t s hs, hK_zero_T t' s hs]) T_nn
          have hl2 : ∫⁻ s : ℝ≥0, ‖M ^ 2 * (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2‖ₑ
              ∂timeMeasure T_nn ≤ ENNReal.ofReal (M ^ 2 * (C₀ * (t.1 - t'.1) ^ 2)) := by
            simp_rw [Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg _)),
              ENNReal.ofReal_mul (sq_nonneg M)]
            rw [lintegral_const_mul _ (by fun_prop : Measurable _), timeMeasure_def, ← nnvolume_def]
            gcongr
            exact hl.trans (hC_pos t t')
          exact hl2.trans_lt ENNReal.ofReal_lt_top
        exact h_nn_int.comp_fst P
      have hmem2' : MemLp (fun p : ℝ≥0 × Ω ↦ (H t - H t') p.1 p.2) 2
          ((timeMeasure T_nn).prod P) := by
        change MemLp (Function.uncurry (H t - H t')) 2 ((timeMeasure T_nn).prod P)
        simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hdiff_bi.memLp T_nn
      calc ∫ p, ((H t - H t') p.1 p.2) ^ 2 ∂((timeMeasure T_nn).prod P)
          ≤ ∫ p, M ^ 2 * (𝒦 t.1 (p.1 : ℝ) - 𝒦 t'.1 (p.1 : ℝ)) ^ 2 ∂((timeMeasure T_nn).prod P) :=
            integral_mono hmem2'.integrable_sq hprod_int h_integrand_le
        _ = M ^ 2 * ∫ s in Set.Ioc 0 T_nn, (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2 ∂nnvolume := by
            rw [integral_prod _ hprod_int]
            simp_rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
              ENNReal.toReal_one, one_mul]
            rw [integral_const_mul, timeMeasure_def, ← nnvolume_def]
        _ ≤ M ^ 2 * (C₀ * (t.1 - t'.1) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
            have hle_nn : ∫⁻ s in Set.Ioc 0 T_nn,
                ENNReal.ofReal ((𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2) ∂nnvolume ≤
                ENNReal.ofReal (C₀ * (t.1 - t'.1) ^ 2) :=
              (nnvolume_lintegral_Ioc_le_Icc hT
                (ENNReal.measurable_ofReal.comp
                  (((hK_slice_meas t.1).sub (hK_slice_meas t'.1)).pow_const 2))
                (fun s hs ↦ by simp [hK_zero_T t s hs, hK_zero_T t' s hs]) T_nn).trans
                (hC_pos t t')
            have hint_nn : IntegrableOn (fun s : ℝ≥0 ↦ (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2)
                (Set.Ioc 0 T_nn) nnvolume :=
              ⟨(by fun_prop : Measurable _).aestronglyMeasurable.restrict, by
                change ∫⁻ s in Set.Ioc 0 T_nn,
                  ‖(𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) ^ 2‖ₑ ∂nnvolume < ⊤
                have hlt := hle_nn.trans_lt ENNReal.ofReal_lt_top
                refine hlt.trans_eq' (setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]⟩
            rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (sq_nonneg _)),
              ofReal_integral_eq_lintegral_ofReal hint_nn (.of_forall fun _ ↦ sq_nonneg _)]
            exact hle_nn
    have hk_abs_int (u : Set.Icc (0 : ℝ) T) :
        IntegrableOn (fun s ↦ 𝒦 u.1 s) (Set.Icc (0 : ℝ) T) volume := by
      have hsq_u := integrable_sq_and_integral_le_of_lintegral_le (hK_slice_meas u.1)
        (mul_nonneg hC₀ (sq_nonneg u.1)) (hK_slice_sq u)
      exact ((memLp_two_iff_integrable_sq (hK_slice_meas u.1).aestronglyMeasurable.restrict).mpr
        hsq_u.1).integrable one_le_two
    have hk_diff_abs_int :
        IntegrableOn (fun s ↦ 𝒦 t.1 s - 𝒦 t'.1 s) (Set.Icc (0 : ℝ) T) volume :=
      ((memLp_two_iff_integrable_sq
        ((hK_slice_meas t.1).sub (hK_slice_meas t'.1)).aestronglyMeasurable.restrict).mpr
        hdiff_k_int.1).integrable one_le_two
    let D : Set.Icc (0 : ℝ) T → Ω → ℝ := fun u ω ↦
      ∫ s in Set.Ioc 0 (⟨u.1, u.2.1⟩ : ℝ≥0), 𝒦 u.1 (s : ℝ) * b s ω ∂nnvolume
    have hD_int_T (u : Set.Icc (0 : ℝ) T) (ω : Ω) :
        IntegrableOn (fun s : ℝ≥0 ↦ 𝒦 u.1 (s : ℝ) * b s ω) (Set.Ioc 0 T_nn) nnvolume := by
      have hk_nn := integrableOn_nnvolume_Ioc_of_Icc hT (hK_slice_meas u.1) (hk_abs_int u)
      have hb_sm : StronglyMeasurable (fun s : ℝ≥0 ↦ b s ω) :=
        (hb_pred.mono ℱ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)
      refine (hk_nn.abs.const_mul M).mono
        ((((hK_slice_meas u.1).comp NNReal.continuous_coe.measurable).stronglyMeasurable.mul
          hb_sm).aestronglyMeasurable.restrict)
        (.of_forall fun (s : ℝ≥0) ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₀, abs_abs]
      exact (mul_le_mul_of_nonneg_left (hb_bdd s ω) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hD_eq_T (u : Set.Icc (0 : ℝ) T) (ω : Ω) :
        D u ω = ∫ s in Set.Ioc 0 T_nn, 𝒦 u.1 (s : ℝ) * b s ω ∂nnvolume := by
      let u_nn : ℝ≥0 := ⟨u.1, u.2.1⟩
      have huT : u_nn ≤ T_nn := NNReal.coe_le_coe.mp u.2.2
      have hdisj : Disjoint (Set.Ioc 0 u_nn) (Set.Ioc u_nn T_nn) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      have hunion : Set.Ioc 0 u_nn ∪ Set.Ioc u_nn T_nn = Set.Ioc 0 T_nn :=
        Ioc_union_Ioc_eq_Ioc zero_le huT
      have h0_tail : ∫ s in Set.Ioc u_nn T_nn, 𝒦 u.1 (s : ℝ) * b s ω ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          rw [hK_zero u.1 u.2 s (NNReal.coe_lt_coe.mpr hs.1).le, zero_mul]
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        ((hD_int_T u ω).mono_set (Ioc_subset_Ioc_right huT))
        ((hD_int_T u ω).mono_set (Ioc_subset_Ioc_left zero_le)), h0_tail, add_zero]
    have h_drift_pt (ω : Ω) : (D t ω - D t' ω) ^ 2 ≤ M ^ 2 * (T * (C₀ * (t.1 - t'.1) ^ 2)) := by
      rw [hD_eq_T t ω, hD_eq_T t' ω, ← integral_sub (hD_int_T t ω) (hD_int_T t' ω)]
      have hdiff_abs_meas : Measurable (fun s : ℝ ↦ |𝒦 t.1 s - 𝒦 t'.1 s|) :=
        continuous_abs.measurable.comp ((hK_slice_meas t.1).sub (hK_slice_meas t'.1))
      have hdiff_abs_nn := integrableOn_nnvolume_Ioc_of_Icc hT hdiff_abs_meas hk_diff_abs_int.abs
      have h_abs_le :
          |∫ s in Set.Ioc 0 T_nn, (𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω) ∂nnvolume| ≤
            M * ∫ s in Set.Icc (0 : ℝ) T, |𝒦 t.1 s - 𝒦 t'.1 s| ∂volume := by
        calc |∫ s in Set.Ioc 0 T_nn, (𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω) ∂nnvolume|
            ≤ ∫ s in Set.Ioc 0 T_nn,
                |𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω| ∂nnvolume := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun s : ℝ≥0 ↦ 𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω)
          _ ≤ ∫ s in Set.Ioc 0 T_nn, M * |𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)| ∂nnvolume := by
              refine setIntegral_mono_on
                ((hD_int_T t ω).sub (hD_int_T t' ω)).norm (hdiff_abs_nn.const_mul M)
                measurableSet_Ioc fun (s : ℝ≥0) _ ↦ ?_
              rw [show 𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω =
                  (𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)) * b s ω by ring, abs_mul]
              exact (mul_le_mul_of_nonneg_left (hb_bdd s ω) (abs_nonneg _)).trans_eq (mul_comm _ _)
          _ = M * ∫ s in Set.Ioc 0 T_nn, |𝒦 t.1 (s : ℝ) - 𝒦 t'.1 (s : ℝ)| ∂nnvolume :=
              integral_const_mul _ _
          _ = M * ∫ s in Set.Ioc (0 : ℝ) T, |𝒦 t.1 s - 𝒦 t'.1 s| ∂volume := by
              rw [integral_nnvolume_Ioc_eq_volume hT hdiff_abs_meas]
          _ ≤ M * ∫ s in Set.Icc (0 : ℝ) T, |𝒦 t.1 s - 𝒦 t'.1 s| ∂volume :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hk_diff_abs_int.abs
                (.of_forall fun _ ↦ abs_nonneg _)
                (Set.Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T)).eventuallySubset) hM₀
      let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
      have hν_fin : IsFiniteMeasure ν :=
        ⟨by simp [ν, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
      have hcs := @sq_setIntegral_le_measure_mul_integral_sq ℝ _ ν hν_fin univ MeasurableSet.univ
        (fun s ↦ 𝒦 t.1 s - 𝒦 t'.1 s) hk_diff_abs_int hdiff_k_int.1
      rw [Measure.restrict_univ, Measure.real_def,
        show ν univ = ENNReal.ofReal T by simp [ν, Real.volume_Icc, sub_zero],
        ENNReal.toReal_ofReal hT] at hcs
      calc (∫ s in Set.Ioc 0 T_nn, (𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω) ∂nnvolume) ^ 2
          = |∫ s in Set.Ioc 0 T_nn,
              (𝒦 t.1 (s : ℝ) * b s ω - 𝒦 t'.1 (s : ℝ) * b s ω) ∂nnvolume| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ∫ s in Set.Icc (0 : ℝ) T, |𝒦 t.1 s - 𝒦 t'.1 s| ∂volume) ^ 2 := by gcongr
        _ = M ^ 2 * (∫ s in Set.Icc (0 : ℝ) T, |𝒦 t.1 s - 𝒦 t'.1 s| ∂volume) ^ 2 := by ring
        _ ≤ M ^ 2 * (T * ∫ s in Set.Icc (0 : ℝ) T, (𝒦 t.1 s - 𝒦 t'.1 s) ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ ≤ M ^ 2 * (T * (C₀ * (t.1 - t'.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_k_int.2 hT) (sq_nonneg M)
    have hD_memLp (u : Set.Icc (0 : ℝ) T) : MemLp (D u) 2 P :=
      MemLp.of_bound (hI_meas_drift u).aestronglyMeasurable
        (M * ∫ s in Set.Icc (0 : ℝ) T, |𝒦 u.1 s| ∂volume) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, hD_eq_T u ω]
          have hk_abs_meas : Measurable (fun s : ℝ ↦ |𝒦 u.1 s|) :=
            continuous_abs.measurable.comp (hK_slice_meas u.1)
          have hk_abs_nn := integrableOn_nnvolume_Ioc_of_Icc hT hk_abs_meas (hk_abs_int u).abs
          calc |∫ s in Set.Ioc 0 T_nn, 𝒦 u.1 (s : ℝ) * b s ω ∂nnvolume|
              ≤ ∫ s in Set.Ioc 0 T_nn, |𝒦 u.1 (s : ℝ) * b s ω| ∂nnvolume := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun s : ℝ≥0 ↦ 𝒦 u.1 (s : ℝ) * b s ω)
            _ ≤ ∫ s in Set.Ioc 0 T_nn, M * |𝒦 u.1 (s : ℝ)| ∂nnvolume := by
                refine setIntegral_mono_on (hD_int_T u ω).norm (hk_abs_nn.const_mul M)
                  measurableSet_Ioc fun (s : ℝ≥0) _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_mul_of_nonneg_left (hb_bdd s ω) (abs_nonneg _)).trans_eq
                  (mul_comm _ _)
            _ = M * ∫ s in Set.Ioc 0 T_nn, |𝒦 u.1 (s : ℝ)| ∂nnvolume := integral_const_mul _ _
            _ = M * ∫ s in Set.Ioc (0 : ℝ) T, |𝒦 u.1 s| ∂volume := by
                rw [integral_nnvolume_Ioc_eq_volume hT hk_abs_meas]
            _ ≤ M * ∫ s in Set.Icc (0 : ℝ) T, |𝒦 u.1 s| ∂volume :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_set (hk_abs_int u).abs
                  (.of_forall fun _ ↦ abs_nonneg _)
                  (Set.Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T)).eventuallySubset) hM₀)
    have hI_memLp (u : Set.Icc (0 : ℝ) T) : MemLp (I u) 2 P :=
      (hW.memLp_itoIntegral hc (hH_bi u) ⟨u.1, u.2.1⟩).add (hD_memLp u)
    have h_diff_memLp : MemLp (fun ω ↦ I t ω - I t' ω) 2 P := (hI_memLp t).sub (hI_memLp t')
    have h_int_I_le : ∫ ω, (I t ω - I t' ω) ^ 2 ∂P ≤ K_kol * (t.1 - t'.1) ^ 2 := by
      have h1 : MemLp (fun ω ↦ hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
          hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) 2 P :=
        (hW.memLp_itoIntegral hc (hH_bi t) ⟨t.1, t.2.1⟩).sub
          (hW.memLp_itoIntegral hc (hH_bi t') ⟨t'.1, t'.2.1⟩)
      have h2 : MemLp (fun ω ↦ D t ω - D t' ω) 2 P := (hD_memLp t).sub (hD_memLp t')
      have h_split : (fun ω ↦ (I t ω - I t' ω) ^ 2) ≤
          fun ω ↦ 2 * (hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
            hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) ^ 2 + 2 * (D t ω - D t' ω) ^ 2 := fun ω ↦ by
        have hsq := sq_nonneg ((hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
          hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) - (D t ω - D t' ω))
        change (I t ω - I t' ω) ^ 2 ≤ _
        dsimp only [I, D]; linarith
      calc ∫ ω, (I t ω - I t' ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
              hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) ^ 2 + 2 * (D t ω - D t' ω) ^ 2) ∂P :=
            integral_mono h_diff_memLp.integrable_sq
              ((h1.integrable_sq.const_mul 2).add (h2.integrable_sq.const_mul 2)) h_split
        _ = 2 * ∫ ω, (hW.itoIntegral (H t) ⟨t.1, t.2.1⟩ ω -
              hW.itoIntegral (H t') ⟨t'.1, t'.2.1⟩ ω) ^ 2 ∂P +
            2 * ∫ ω, (D t ω - D t' ω) ^ 2 ∂P := by
            rw [integral_add (h1.integrable_sq.const_mul 2) (h2.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (M ^ 2 * (C₀ * (t.1 - t'.1) ^ 2)) +
              2 * (M ^ 2 * (T * (C₀ * (t.1 - t'.1) ^ 2))) := by
            refine add_le_add (mul_le_mul_of_nonneg_left h_ito_sq_le (by norm_num))
              (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            calc ∫ ω, (D t ω - D t' ω) ^ 2 ∂P
                ≤ ∫ _ : Ω, M ^ 2 * (T * (C₀ * (t.1 - t'.1) ^ 2)) ∂P :=
                  integral_mono h2.integrable_sq (integrable_const _) h_drift_pt
              _ = M ^ 2 * (T * (C₀ * (t.1 - t'.1) ^ 2)) := by simp
        _ = K_kol * (t.1 - t'.1) ^ 2 := by
            change _ = (2 * M ^ 2 * (1 + T) * C₀) * (t.1 - t'.1) ^ 2; ring
    have h_lint_eq : ∫⁻ ω, edist (I t ω) (I t' ω) ^ (2 : ℝ) ∂P =
        ENNReal.ofReal (∫ ω, (I t ω - I t' ω) ^ 2 ∂P) := by
      have h_eq : (fun ω ↦ edist (I t ω) (I t' ω) ^ (2 : ℝ)) =
          fun ω ↦ ENNReal.ofReal ((I t ω - I t' ω) ^ 2) := funext fun ω ↦ by
        rw [edist_dist, Real.dist_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
          ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [h_eq, ofReal_integral_eq_lintegral_ofReal h_diff_memLp.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
    have hed_eq : edist t t' ^ (2 : ℝ) = ENNReal.ofReal ((t.1 - t'.1) ^ 2) := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h_lint_eq, hed_eq, show (K_kol : ℝ≥0∞) = ENNReal.ofReal (K_kol : ℝ) from by simp,
      ← ENNReal.ofReal_mul K_kol.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h_int_I_le
  have hJ_kol : IsKolmogorovProcess J P 2 2 K_kol :=
    IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ (hI_aem t).stronglyMeasurable_mk.measurable)
      (fun t t' ↦ (lintegral_congr_ae (by
        filter_upwards [hIJ t, hIJ t'] with ω h1 h2; rw [h1, h2])).symm.trans_le
        (hkol_bound t t'))
      (by norm_num) (by norm_num)
  have hI_ae_kol : IsAEKolmogorovProcess I P 2 2 K_kol := ⟨J, hJ_kol, hIJ⟩
  obtain ⟨Y, hY_mod, hY_cont, hY_hold, _⟩ :=
    hI_ae_kol.exists_holderModification_Icc hT (by norm_num : (1 : ℝ) < 2)
  exact ⟨Y, hY_mod, hY_cont, fun ω γ hγ0 hγ ↦ hY_hold ω γ hγ0 (by norm_num; exact hγ)⟩

end Remark1

end Papers.arxiv_2112_14189
