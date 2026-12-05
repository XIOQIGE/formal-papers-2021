module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import PaperLib.Probability.Process.KolmogorovChentsov
public import PaperLib.Probability.VariationalSPDE.CylindricalBdgLp
public import PaperLib.Probability.VariationalSPDE.CylindricalExistence
public import Papers.arxiv_2107_11875.PicardLimit

import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import Mathlib.Analysis.Convex.Integral

/-!
# Path Continuity, Global Solutions (Theorem 7), and A Priori Bounds

This file imports `PicardLimit` (Section 4) and formalizes Sections 5, 2 (Theorem 7), and 6 of
`arXiv:2107.11875v2`:
- **Section 5 (Theorem 18 & Remark 19)**: the $L^p$-increment estimate
  `𝔼[‖ξ₀(t) - ξ₀(s)‖^p] ≤ C * (t - s)^(p / 2)` on `[0, T]` (`2 ≤ p < q`) and existence of a
  `StronglyAdapted ℱ` continuous modification `η` (`2 < p < q`) solving the integral equation and
  satisfying `processNorm P T p (ξ₀ - η) = 0`.
- **Section 2 (Theorem 7)**: global
  existence and uniqueness for general initial datum `u₀ : X.space α₀` (`α₀ < b`), `q > 2`, and
  `T : ℝ≥0` via `X.restrict`, establishing (1) unique solution in $Z_{b, T}^2$, (2) membership in
  $Z_{\beta, T}^p$ for every `p ∈ [2, q)` and `α₀ < β ≤ b`, and (3) everywhere continuous sample
  paths.
- **Section 6 (Lemma 20)**: a priori norm bounds on
  `picardLimitProcess` in $Z_{\beta, T}^p$ in terms of `ovsyannikovSeries` and `1 + ‖u₀‖`.

## Main declarations

- `Papers.arxiv_2107_11875.picardLimitProcess_integral_norm_sub_rpow_le`,
  `Papers.arxiv_2107_11875.exists_continuous_modification_picardLimitProcess`.
- `Papers.arxiv_2107_11875.global_existence_uniqueness`.
- `Papers.arxiv_2107_11875.picardLimitProcess_norm_le`,
  `Papers.arxiv_2107_11875.picardLimitProcess_norm_le_rpow`,
  `Papers.arxiv_2107_11875.picardLimitProcess_norm_le_rpow_of_lt`.

## Source correspondence

- Section 5 (Theorem 18 & Remark 19):
  `picardLimitProcess_integral_norm_sub_rpow_le`,
  `exists_continuous_modification_picardLimitProcess`.
- Section 2 (Theorem 7):
  `global_existence_uniqueness`.
- Section 6 (Lemma 20): `picardLimitProcess_norm_le`,
  `picardLimitProcess_norm_le_rpow`, `picardLimitProcess_norm_le_rpow_of_lt`.

## Formalization notes

- In Lemma 20 (Section 6), the statement writes `\beta - \alpha` in
  `E^{(p)}(\sqrt[p]{\hat{L}(T) T}, \beta - \alpha, q^{-1})` instead of `\beta - \alpha_*` (whereas
  the initial datum lies in `X_{\alpha_*}` and the proof uses `\beta - \alpha_*`), and taking the
  `1 / p`-th power of the `L^p` norm bound `(1 + ‖\zeta_{\alpha_*}‖_{X_{\alpha_*}})^p` yields
  `(1 + ‖u_0‖)^1` rather than `(1 + ‖u_0‖)^p`. `picardLimitProcess_norm_le` proves the sharp
  exponent-`1` bound (under the Remark 4 zero-value bound on `f(0)` and `B(0)`),
  `picardLimitProcess_norm_le_rpow` deduces the `^ p` bound at `β - a`, and
  `picardLimitProcess_norm_le_rpow_of_lt` deduces the literal `\beta - \alpha` statement via
  monotonicity of `ovsyannikovSeries` since `1 ≤ 1 + ‖u_0‖`, `1 ≤ p`, and
  `\beta - \alpha ≤ \beta - a`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

/-! ### Private Auxiliary Lemmas -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrableOn_shift_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℝ} (hst : s ≤ t) {φ : ℝ → F} (hφ : IntegrableOn φ (Set.Ioc s t)) :
    IntegrableOn (fun r : ℝ ↦ φ (s + r)) (Set.Icc 0 (t - s)) ∧
      ∫ r in Set.Ioc s t, φ r = ∫ r in Set.Icc 0 (t - s), φ (s + r) := by
  have hlen : 0 ≤ t - s := sub_nonneg.mpr hst
  have hi : IntervalIntegrable (fun r ↦ φ (s + r)) volume 0 (t - s) := by
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hφ).comp_add_left s
    simpa only [sub_self] using h1
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hlen).mp hi, ?_⟩
  have hceq := intervalIntegral.integral_comp_add_left φ s (a := 0) (b := t - s)
  simp only [add_zero, add_sub_cancel] at hceq
  rw [← intervalIntegral.integral_of_le hst, ← hceq,
    intervalIntegral.integral_of_le hlen, integral_Icc_eq_integral_Ioc]

private lemma norm_bochner_integral_Ioc_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s t p : ℝ} (hst : s ≤ t) (hp : 1 ≤ p)
    {g : ℝ → E} (hg : IntegrableOn g (Set.Ioc s t))
    (hgp : IntegrableOn (fun r : ℝ ↦ ‖g r‖ ^ p) (Set.Ioc s t)) :
    ‖∫ r in Set.Ioc s t, g r‖ ^ p ≤ (t - s) ^ (p - 1) * ∫ r in Set.Ioc s t, ‖g r‖ ^ p := by
  have hlen : 0 ≤ t - s := sub_nonneg.mpr hst
  obtain ⟨hg', hge⟩ := integrableOn_shift_Icc hst hg
  obtain ⟨hgp', hgpe⟩ := integrableOn_shift_Icc hst hgp
  rw [hge, hgpe]; simpa only [sub_zero] using norm_bochner_integral_Icc_rpow_le hlen hp hg' hgp'

private lemma aestronglyMeasurable_toNNReal_Icc {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T) {φ : ℝ≥0 → Ω → E}
    (hφ : IsStronglyProgressiveOn ℱ T φ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ ↦ φ r.toNNReal ω) (volume.restrict (Set.Icc 0 t)) :=
  ((hφ.stronglyMeasurable_indicator_Icc.comp_measurable
    (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
    Measure.restrict_le_self).congr ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
      simp only [Function.comp_apply, id_eq,
        Set.indicator_of_mem (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht) hr)])

private lemma integrableOn_integral_rpow_Icc {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T s : ℝ≥0} (hs : s ≤ T) {p : ℝ} (hp0 : 0 < p) {w : ℝ≥0 → Ω → E}
    (hw : IsInProcessSpace ℱ P T p E w) :
    IntegrableOn (fun r : ℝ ↦ ∫ ω, ‖w r.toNNReal ω‖ ^ p ∂P) (Set.Icc 0 s) := by
  have hw' := hw; rw [isInProcessSpace_def] at hw'
  have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖w r ω‖ ^ p) := fun r hr ↦
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable (hw'.1 r hr)
  have hprod_T : StronglyMeasurable
      (Function.uncurry fun ω (r : ℝ) ↦
        (Set.Icc (0 : ℝ) T).indicator (fun r ↦ ‖w r.toNNReal ω‖ ^ p) r) :=
    hprog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  refine (integrableOn_const (C := processNorm P T p w ^ p) (hs := measure_Icc_lt_top.ne)).mono'
    (((hprod_T.integral_prod_left (μ := P)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).congr ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
        dsimp only [Function.uncurry_apply_pair]
        rw [integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem
          (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs) hr) _)])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  exact integral_norm_rpow_le_processNorm_rpow hp0 hw
    ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs)

private lemma integrableOn_integral_norm_sub_rpow' {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T s : ℝ≥0} (hs : s ≤ T) {p : ℝ} (hp : 1 ≤ p) {u v : ℝ≥0 → Ω → E}
    (hu : IsInProcessSpace ℱ P T p E u) (hv : IsInProcessSpace ℱ P T p E v) :
    IntegrableOn (fun r : ℝ ↦ ∫ ω, ‖u r.toNNReal ω - v r.toNNReal ω‖ ^ p ∂P) (Set.Icc 0 s) :=
  integrableOn_integral_rpow_Icc hs (by linarith) (hu.sub hp hv)

private lemma setIntegral_Icc_sub_Icc_eq_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s t : ℝ≥0} (hst : s ≤ t) {g : ℝ → E}
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) t)) :
    (∫ r in Set.Icc (0 : ℝ) t, g r) - (∫ r in Set.Icc (0 : ℝ) s, g r) =
      ∫ r in Set.Ioc (s : ℝ) t, g r := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hdisj : Disjoint (Set.Icc (0 : ℝ) s) (Set.Ioc (s : ℝ) t) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
  have hunion := setIntegral_union hdisj measurableSet_Ioc
    (hg.mono_set (Set.Icc_subset_Icc_right hst'))
    (hg.mono_set fun r hr ↦ ⟨le_trans s.2 hr.1.le, hr.2⟩)
  have hu_set : Set.Icc (0 : ℝ) s ∪ Set.Ioc (s : ℝ) t = Set.Icc (0 : ℝ) t :=
    Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg s) hst'
  rw [hu_set] at hunion; rw [hunion, add_sub_cancel_left]

private lemma progressive_Ioc_integral_bound
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {p A B : ℝ} (hp : 1 ≤ p) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    {E : Type*} [NormedAddCommGroup E] {u : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressiveOn ℱ T g) (hg_nn : ∀ r ≤ T, ∀ ω, 0 ≤ g r ω)
    (hg_le : ∀ r ≤ T, ∀ ω, g r ω ≤ A + B * ‖u r ω‖ ^ p) :
    (∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Icc (0 : ℝ) t)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc (s : ℝ) t)) ∧
      Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω) P ∧
      ∫ ω, (∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω) ∂P ≤
        ((t : ℝ) - (s : ℝ)) * (A + B * processNorm P T p u ^ p) := by
  have hp0 : 0 < p := by linarith
  have hlen_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hsub_st : Set.Ioc (s : ℝ) t ⊆ Set.Icc (0 : ℝ) t := fun r hr ↦ ⟨le_trans s.2 hr.1.le, hr.2⟩
  have hrT {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) t) : r.toNNReal ≤ T :=
    (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
  obtain ⟨hu_ae, _, _⟩ := process_rpow_integrable_Icc ht hp hu
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, hu_mem, _⟩ := hu'
  let μ_st : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) t)
  have _ : IsFiniteMeasure μ_st := ⟨by simp [μ_st, Real.volume_Ioc]⟩
  have hprog_u : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖u r ω‖ ^ p) := fun r hr ↦
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable (hu_prog r hr)
  have hprod_base : StronglyMeasurable
      (Function.uncurry fun ω (r : ℝ) ↦
        (Set.Icc (0 : ℝ) T).indicator (fun r ↦ ‖u r.toNNReal ω‖ ^ p) r) :=
    hprog_u.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have hae_snd : ∀ᵐ q : Ω × ℝ ∂P.prod μ_st, q ∈ Set.univ ×ˢ Set.Ioc (s : ℝ) t :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
      (Eventually.of_forall fun _ ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦ ⟨trivial, hr⟩)
  have hprod_sm : AEStronglyMeasurable
      (Function.uncurry fun ω (r : ℝ) ↦ ‖u r.toNNReal ω‖ ^ p) (P.prod μ_st) :=
    (hprod_base.aestronglyMeasurable.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).congr
      (hae_snd.mono fun ⟨_, r⟩ hr ↦ by
        dsimp only [Function.uncurry_apply_pair]
        exact Set.indicator_of_mem (hsub_t (hsub_st hr.2)) _)
  have hint_r : Integrable (fun r : ℝ ↦ ∫ ω, ‖u r.toNNReal ω‖ ^ p ∂P) μ_st :=
    (integrableOn_integral_rpow_Icc ht hp0 hu).mono_set hsub_st
  have hprod_int : Integrable (Function.uncurry fun ω (r : ℝ) ↦ ‖u r.toNNReal ω‖ ^ p)
      (P.prod μ_st) := by
    refine (integrable_prod_iff' hprod_sm).mpr
      ⟨(ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        integrable_norm_rpow_of_memLp hp0 (hu_mem r.toNNReal (hrT (hsub_st hr))), ?_⟩
    have heq : (fun y : ℝ ↦ ∫ ω, ‖Function.uncurry (fun ω r ↦ ‖u r.toNNReal ω‖ ^ p) (ω, y)‖
        ∂P) = fun r : ℝ ↦ ∫ ω, ‖u r.toNNReal ω‖ ^ p ∂P := by
      ext r; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
    rw [heq]; exact hint_r
  have hu_ioc_le : ∫ ω, (∫ r in Set.Ioc (s : ℝ) t, ‖u r.toNNReal ω‖ ^ p) ∂P ≤
      ((t : ℝ) - (s : ℝ)) * processNorm P T p u ^ p := by
    rw [integral_integral_swap hprod_int]
    refine (integral_mono_ae hint_r (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono
      fun r hr ↦ integral_norm_rpow_le_processNorm_rpow hp0 hu (hrT (hsub_st hr)))).trans_eq ?_
    simp [μ_st, Measure.real, Real.volume_Ioc, NNReal.coe_le_coe.mpr hst]
  have hg_ae_icc : ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Icc 0 t) := by
    filter_upwards [hu_ae] with ω hω
    refine ((integrableOn_const (C := A) (hs := measure_Icc_lt_top.ne)).add
      (hω.const_mul B)).mono' (aestronglyMeasurable_toNNReal_Icc ht hg_prog ω) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (hg_nn r.toNNReal (hrT hr) ω)]; exact hg_le r.toNNReal (hrT hr) ω
  have hg_ae_ioc := hg_ae_icc.mono fun _ hω ↦ hω.mono_set hsub_st
  have hu_outer_int :
      Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) t, ‖u r.toNNReal ω‖ ^ p) P :=
    hprod_int.integral_prod_left
  have hdom := (integrable_const (((t : ℝ) - (s : ℝ)) * A)).add (hu_outer_int.const_mul B)
  have hae_bd : ∀ᵐ ω ∂P, ∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω ≤
      ((t : ℝ) - (s : ℝ)) * A + B * ∫ r in Set.Ioc (s : ℝ) t, ‖u r.toNNReal ω‖ ^ p := by
    filter_upwards [hg_ae_ioc, hu_ae] with ω hgω huω
    refine (setIntegral_mono_on hgω ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      ((huω.mono_set hsub_st).const_mul _)) measurableSet_Ioc fun r hr ↦
      hg_le r.toNNReal (hrT (hsub_st hr)) ω).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((huω.mono_set hsub_st).const_mul _), setIntegral_const, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal hlen_nn, smul_eq_mul, integral_const_mul]
  have hint_outer : Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω) P := by
    refine hdom.mono' (((((hg_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).sub
      ((hg_prog.stronglyMeasurable_setIntegral_Icc (hst.trans ht)).mono (ℱ.le s))
      ).aestronglyMeasurable).congr
      (hg_ae_icc.mono fun ω hω ↦ setIntegral_Icc_sub_Icc_eq_Ioc hst hω)) ?_
    filter_upwards [hae_bd] with ω hω
    have hnn : 0 ≤ ∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω :=
      setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hg_nn r.toNNReal (hrT (hsub_st hr)) ω
    rwa [Real.norm_of_nonneg hnn]
  refine ⟨hg_ae_icc, hg_ae_ioc, hint_outer, ?_⟩
  calc ∫ ω, (∫ r in Set.Ioc (s : ℝ) t, g r.toNNReal ω) ∂P
      ≤ ∫ ω, (((t : ℝ) - (s : ℝ)) * A + B * ∫ r in Set.Ioc (s : ℝ) t, ‖u r.toNNReal ω‖ ^ p) ∂P :=
        integral_mono_ae hint_outer hdom hae_bd
    _ = ((t : ℝ) - (s : ℝ)) * A + B * ∫ ω, (∫ r in Set.Ioc (s : ℝ) t, ‖u r.toNNReal ω‖ ^ p) ∂P := by
        rw [integral_add (integrable_const _) (hu_outer_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ ≤ ((t : ℝ) - (s : ℝ)) * A + B * (((t : ℝ) - (s : ℝ)) * processNorm P T p u ^ p) := by gcongr
    _ = ((t : ℝ) - (s : ℝ)) * (A + B * processNorm P T p u ^ p) := by ring

private lemma isInProcessSpace_ae_eq_of_continuous {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ}
    {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv_adapt : StronglyAdapted ℱ v) (hv_cont : ∀ ω, Continuous (fun t ↦ v t ω))
    (hae : ∀ t ≤ T, v t =ᵐ[P] u t) : IsInProcessSpace ℱ P T p E v := by
  have hu' := hu; rw [isInProcessSpace_def] at hu'
  refine (isInProcessSpace_def _ _ _ _ _).mpr ⟨isStronglyProgressiveOn_of_continuousOn
    (fun t _ ↦ hv_adapt t) (fun ω ↦ (hv_cont ω).continuousOn),
    fun t ht ↦ (hu'.2.1 t ht).ae_eq (hae t ht).symm, ⟨processNorm P T p u, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [integral_congr_ae ((hae t ht).mono fun ω hω ↦ by rw [hω])]
  exact rpow_integral_norm_rpow_le_processNorm hu ht

private lemma rpow_sub_one_mul_self {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x ^ (r - 1) * x = x ^ r := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [mul_zero, Real.zero_rpow hr.ne']
  · have h := (Real.rpow_add hpos (r - 1) 1).symm; rw [Real.rpow_one] at h; rw [h]; congr 1; ring

private lemma norm_add_rpow_le {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p) (x y : E) :
    ‖x + y‖ ^ p ≤ 2 ^ (p - 1) * ‖x‖ ^ p + 2 ^ (p - 1) * ‖y‖ ^ p := by
  have hconv := rpow_linear_bound hp (norm_nonneg x) zero_le_one (norm_nonneg y)
  simp only [Real.one_rpow, mul_one, one_mul] at hconv
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) (by linarith)).trans hconv

private lemma tendsto_processNorm_of_sub_tendsto {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u : ℕ → ℝ≥0 → Ω → E} (hu : ∀ n, IsInProcessSpace ℱ P T p E (u n))
    {v : ℝ≥0 → Ω → E} (hv : IsInProcessSpace ℱ P T p E v)
    (hlim : Tendsto (fun n ↦ processNorm P T p (fun t ω ↦ u n t ω - v t ω)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ processNorm P T p (u n)) atTop (𝓝 (processNorm P T p v)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim)
  rw [Real.dist_eq, abs_le]
  have h1 : (fun t ω ↦ (u n t ω - v t ω) + v t ω) = u n := by ext t ω; abel
  have h2 : (fun t ω ↦ (v t ω - u n t ω) + u n t ω) = v := by ext t ω; abel
  have ht1 := processNorm_add_le hp ((hu n).sub hp hv) hv; rw [h1] at ht1
  have ht2 := processNorm_add_le hp (hv.sub hp (hu n)) (hu n); rw [h2] at ht2
  rw [← processNorm_sub_symm P T p (u n) v] at ht2; constructor <;> linarith

private lemma hilbert_cast_picardChainIter'
    {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    {a b : ℝ} {X : NormedSpace.HilbertScale a b}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 1) → Set.Icc a b) (hψ : StrictMono ψ)
    (hα₀ : α₀ ≤ ψ 0) (u : ℝ≥0 → Ω → X.space (ψ 0))
    {i j : Fin (n + 1)} (h : i = j) (t : ℝ≥0) (ω : Ω) :
    X.embed (le_of_eq (congrArg ψ h))
        (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u i t ω) =
      picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u j t ω := by
  cases h; rw [X.embed_refl, ContinuousLinearMap.id_apply]

private lemma picardChainIter_castSucc_ae'
    {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [TopologicalSpace.SeparableSpace ℋ]
    {a b : ℝ} {X : NormedSpace.HilbertScale a b} [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {n : ℕ} (ψ : Fin (n + 2) → Set.Icc a b) (hψ : StrictMono ψ)
    {φ : Fin (n + 1) → Set.Icc a b} (hφ : StrictMono φ) (hψφ : ∀ j, ψ j.castSucc = φ j)
    (hα₀ : α₀ ≤ ψ 0) {u : ℝ≥0 → Ω → X.space (ψ 0)}
    (hu : IsInProcessSpace ℱ P T p (X.space (ψ 0)) u)
    {uφ : ℝ≥0 → Ω → X.space (φ 0)} (huφ : IsInProcessSpace ℱ P T p (X.space (φ 0)) uφ)
    (hu_eq : ∀ s ≤ T, ∀ᵐ ω ∂P,
      X.embed (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0))) (u s ω) = uφ s ω)
    (k : Fin (n + 1)) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P,
      X.embed (le_of_eq (hψφ k)) (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ u k.castSucc t ω) =
        picardChainIter ℱ P W e T f B u₀ φ hφ
          (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0)))) uφ k t ω := by
  induction k using Fin.induction generalizing t with
  | zero =>
    filter_upwards [hu_eq t ht] with ω hω
    have hcast := hilbert_cast_picardChainIter' ℱ P W e T f B u₀ ψ hψ hα₀ u
      (Fin.castSucc_zero (n := n + 1)) t ω
    rw [picardChainIter_zero] at hcast
    rw [picardChainIter_zero, ← hω, ← hcast, ← ContinuousLinearMap.comp_apply, X.embed_comp]
  | succ k₀ ih =>
    have hstep₁ : ψ k₀.castSucc.castSucc < ψ k₀.castSucc.succ := hψ Fin.castSucc_lt_succ
    have hstep₂ : φ k₀.castSucc < φ k₀.succ := hφ Fin.castSucc_lt_succ
    have hk₀_mem₁ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hu
      k₀.castSucc.castSucc
    have hk₀_mem₂ := picardChainIter_mem_processSpace hW e T hp hf hB u₀ φ hφ
      (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0)))) huφ k₀.castSucc
    have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
      (hα₀.trans (hψ.monotone (Fin.zero_le k₀.castSucc.succ))) hstep₁
      (le_of_eq ((congrArg ψ (Fin.castSucc_succ k₀)).symm.trans (hψφ k₀.succ))) hk₀_mem₁
    have hdom := picardMap_embed_ae hW e T hp hf hB u₀
      (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans (hψφ 0))) |>.trans
        (hφ.monotone (Fin.zero_le k₀.succ)))
      (le_of_eq (hψφ k₀.castSucc)) hstep₂ hk₀_mem₁ hk₀_mem₂ (fun s hs ↦ ih hs) ht
    filter_upwards [hcod, hdom] with ω hω1 hω2
    have hcast := hilbert_cast_picardChainIter' ℱ P W e T f B u₀ ψ hψ hα₀ u
      (Fin.castSucc_succ k₀) t ω
    rw [picardChainIter_succ] at hcast
    rw [picardChainIter_succ, ← hω2, ← hω1 t ht, ← hcast, ← ContinuousLinearMap.comp_apply,
      X.embed_comp]

end Helpers

/-! ### Section 5: Path Continuity via Kolmogorov–Chentsov -/

section ContinuityTheorem

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}
  [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
  (hW : IsNormalCylindricalBrownian ℱ W P)
  (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ}
  {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
  {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
    NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
  (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
  (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
  (hab : a < b) (u₀ : X.space ⟨a, le_rfl, hab.le⟩)

include hW hf hB in
/-- Kolmogorov $L^p$-increment bound: for `2 ≤ p < q` and `a < α < β ≤ b`, there exists a
constant `C ≥ 0` such that for all `0 ≤ s ≤ t ≤ T`,
`𝔼[‖ξ₀(t) - ξ₀(s)‖_{X_β}^p] ≤ C * (t - s)^(p / 2)`. -/
theorem picardLimitProcess_integral_norm_sub_rpow_le (hp : 2 ≤ p) (hpq : p < q)
    {α β : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t : ℝ≥0}, s ≤ t → t ≤ T →
      ∫ ω, ‖picardLimitProcess ℱ P W e T p f B hab u₀ (lt_trans hα hαβ) t ω -
          picardLimitProcess ℱ P W e T p f B hab u₀ (lt_trans hα hαβ) s ω‖ ^ p ∂P ≤
        C * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  let hβ : a < (β : ℝ) := lt_trans hα hαβ
  let ξ_α := picardLimitProcess ℱ P W e T p f B hab u₀ hα
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_α := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hα
  have hξ_α' := hξ_α; rw [isInProcessSpace_def] at hξ_α'
  let Cf₁ : ℝ := Lf / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
  have hCf₁ : 0 ≤ Cf₁ := by have := hf.L_pos; positivity
  let Mf : ℝ := 2 ^ (p - 1) * ‖f hαβ 0‖ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * processNorm P T p ξ_α ^ p
  have hMf_nn : 0 ≤ Mf := by have := processNorm_nonneg P T p ξ_α; positivity
  let CB₁ : ℝ := LB / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
  have hCB₁ : 0 ≤ CB₁ := by have := hB.L_pos; positivity
  let MB : ℝ := 2 ^ (p - 1) * ‖B hαβ 0‖ ^ p + 2 ^ (p - 1) * CB₁ ^ p * processNorm P T p ξ_α ^ p
  have hMB_nn : 0 ≤ MB := by have := processNorm_nonneg P T p ξ_α; positivity
  let C : ℝ := 2 ^ (p - 1) * ((T : ℝ) ^ (p / 2) * Mf) +
    2 ^ (p - 1) * ((p * (p - 1) / 2) ^ (p / 2) * MB)
  refine ⟨C, by
    have : 0 ≤ p * (p - 1) / 2 := by nlinarith
    dsimp only [C]
    positivity, fun {s t} hst ht ↦ ?_⟩
  have hlen_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hlen_le_T : (t : ℝ) - (s : ℝ) ≤ (T : ℝ) := by
    have ht' : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
    linarith
  have hsub_st : Set.Ioc (s : ℝ) t ⊆ Set.Icc (0 : ℝ) t := fun r hr ↦ ⟨le_trans s.2 hr.1.le, hr.2⟩
  have hcongr_lhs : ∫ ω, ‖ξ_β t ω - ξ_β s ω‖ ^ p ∂P =
      ∫ ω, ‖picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α t ω -
        picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω‖ ^ p ∂P := integral_congr_ae (by
    filter_upwards [picardMap_picardLimitProcess_ae hW e T hf hB hab u₀ hp hpq hα hαβ ht,
      picardMap_picardLimitProcess_ae hW e T hf hB hab u₀ hp hpq hα hαβ (hst.trans ht)] with ω h1 h2
    dsimp only [ξ_α, ξ_β]
    rw [← h1, ← h2])
  rw [hcongr_lhs]
  have hf_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ f hαβ (ξ_α r ω)) :=
    hξ_α'.1.comp_continuous (hf.continuous hαβ)
  obtain ⟨hf_icc_p, hf_ioc_ae, hf_ioc_int, hf_ioc_le⟩ := progressive_Ioc_integral_bound hst ht hp1
    (A := 2 ^ (p - 1) * ‖f hαβ 0‖ ^ p) (B := 2 ^ (p - 1) * Cf₁ ^ p)
    (by positivity) (by positivity) hξ_α
    (fun r hr ↦ (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_stronglyMeasurable
      (hf_prog r hr)) (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (fun r _ ω ↦ (Real.rpow_le_rpow (norm_nonneg _) (hf.norm_apply_le hαβ (ξ_α r ω)) hp0.le).trans
      (rpow_linear_bound hp1 (norm_nonneg _) hCf₁ (norm_nonneg _)))
  have hf_ae_1 : ∀ᵐ ω ∂P, IntegrableOn (fun r : ℝ ↦ f hαβ (ξ_α r.toNNReal ω)) (Set.Icc 0 t) := by
    filter_upwards [hf_icc_p] with ω hω
    have _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) t)) := ⟨by simp [Real.volume_Icc]⟩
    exact memLp_one_iff_integrable.mp
      (((integrable_norm_rpow_iff (aestronglyMeasurable_toNNReal_Icc ht hf_prog ω) hp_ne0
        ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal hp0.le])).mono_exponent
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1))
  have hdrift_ae_bd : ∀ᵐ ω ∂P, ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p ≤
      ((t : ℝ) - (s : ℝ)) ^ (p - 1) * ∫ r in Set.Ioc (s : ℝ) t, ‖f hαβ (ξ_α r.toNNReal ω)‖ ^ p := by
    filter_upwards [hf_ae_1, hf_ioc_ae] with ω h1ω hpω
    rw [driftIntegral_def, driftIntegral_def, setIntegral_Icc_sub_Icc_eq_Ioc hst h1ω]
    exact norm_bochner_integral_Ioc_rpow_le (NNReal.coe_le_coe.mpr hst) hp1
      (h1ω.mono_set hsub_st) hpω
  have hdrift_int : Integrable
      (fun ω ↦ ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p) P := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω) P := by
      simp only [driftIntegral_def]
      exact (((hf_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).sub
        ((hf_prog.stronglyMeasurable_setIntegral_Icc (hst.trans ht)).mono (ℱ.le s))
        ).aestronglyMeasurable
    refine (hf_ioc_int.const_mul (((t : ℝ) - (s : ℝ)) ^ (p - 1))).mono'
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hsm) ?_
    filter_upwards [hdrift_ae_bd] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hB_prog : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ (B hαβ (ξ_α r ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) := by
    have heq : (fun r ω ↦ (B hαβ (ξ_α r ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) =
        fun r ω ↦ ‖B hαβ (ξ_α r ω)‖ ^ p := by
      ext r ω; rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
    rw [heq]; exact hξ_α'.1.comp_continuous
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp (hB.continuous hαβ))
  obtain ⟨_, hB_ae_p, hB_int_p, hB_ioc_le⟩ := progressive_Ioc_integral_bound hst ht hp1
    (A := 2 ^ (p - 1) * ‖B hαβ 0‖ ^ p) (B := 2 ^ (p - 1) * CB₁ ^ p)
    (by positivity) (by positivity) hξ_α hB_prog
    (fun _ _ _ ↦ Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)
    (fun r _ ω ↦ by
      have hBnorm : (B hαβ (ξ_α r ω)).toContinuousLinearMap.hilbertSchmidtNorm ≤
          ‖B hαβ 0‖ + CB₁ * ‖ξ_α r ω‖ := by
        rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
        exact hB.norm_apply_le hαβ (ξ_α r ω)
      exact (Real.rpow_le_rpow (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        hBnorm hp0.le).trans (rpow_linear_bound hp1 (norm_nonneg _) hCB₁ (norm_nonneg _)))
  let I := picardWienerIntegral ℱ P W e T B hαβ ξ_α
  have hbdg := (isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ hξ_α
    ).memLp_and_integral_norm_sub_rpow_le hW hst ht hp hB_ae_p hB_int_p
  have hbdg_int := integrable_norm_rpow_of_memLp hp0 hbdg.1
  have hdrift_mom : ∫ ω, ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p ∂P ≤
      ((T : ℝ) ^ (p / 2) * Mf) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
    have h1 : ∫ ω, ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p ∂P ≤
        ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (((t : ℝ) - (s : ℝ)) * Mf) := by
      refine (integral_mono_ae hdrift_int (hf_ioc_int.const_mul _) hdrift_ae_bd).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hf_ioc_le (Real.rpow_nonneg hlen_nn _)
    have hhalf_le : ((t : ℝ) - (s : ℝ)) ^ (p / 2) ≤ (T : ℝ) ^ (p / 2) :=
      Real.rpow_le_rpow hlen_nn hlen_le_T (by linarith)
    have hpow : ((t : ℝ) - (s : ℝ)) ^ (p - 1) * ((t : ℝ) - (s : ℝ)) =
        ((t : ℝ) - (s : ℝ)) ^ (p / 2) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
      rw [rpow_sub_one_mul_self hlen_nn hp0, ← Real.rpow_add_of_nonneg hlen_nn
        (by linarith) (by linarith)]; congr 1; ring
    calc ∫ ω, ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p ∂P
        ≤ ((t : ℝ) - (s : ℝ)) ^ (p - 1) * (((t : ℝ) - (s : ℝ)) * Mf) := h1
      _ = ((t : ℝ) - (s : ℝ)) ^ (p / 2) * Mf * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
          rw [← mul_assoc, hpow]; ring
      _ ≤ ((T : ℝ) ^ (p / 2) * Mf) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by gcongr
  have hwiener_mom : ∫ ω, ‖I t ω - I s ω‖ ^ p ∂P ≤
      ((p * (p - 1) / 2) ^ (p / 2) * MB) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
    have hc_nn : 0 ≤ (p * (p - 1) / 2) ^ (p / 2) * ((t : ℝ) - (s : ℝ)) ^ (p / 2 - 1) :=
      mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (Real.rpow_nonneg hlen_nn _)
    calc ∫ ω, ‖I t ω - I s ω‖ ^ p ∂P
        ≤ (p * (p - 1) / 2) ^ (p / 2) * ((t : ℝ) - (s : ℝ)) ^ (p / 2 - 1) *
            (((t : ℝ) - (s : ℝ)) * MB) := hbdg.2.trans (mul_le_mul_of_nonneg_left hB_ioc_le hc_nn)
      _ = ((p * (p - 1) / 2) ^ (p / 2) * MB) *
            (((t : ℝ) - (s : ℝ)) ^ (p / 2 - 1) * ((t : ℝ) - (s : ℝ))) := by ring
      _ = ((p * (p - 1) / 2) ^ (p / 2) * MB) * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by
          rw [rpow_sub_one_mul_self hlen_nn (by linarith)]
  have htot_int : Integrable (fun ω ↦ ‖picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α t ω -
      picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω‖ ^ p) P := by
    have hT := picardMap_mem_processSpace hW e T hp hf hB u₀ β.2.1 hαβ hξ_α
    have hT' := hT; rw [isInProcessSpace_def] at hT'
    exact integrable_norm_rpow_of_memLp hp0 ((hT'.2.1 t ht).sub (hT'.2.1 s (hst.trans ht)))
  calc ∫ ω, ‖picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α t ω -
          picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω‖ ^ p ∂P
      ≤ ∫ ω, (2 ^ (p - 1) * ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p +
          2 ^ (p - 1) * ‖I t ω - I s ω‖ ^ p) ∂P := by
        refine integral_mono_ae htot_int
          ((hdrift_int.const_mul _).add (hbdg_int.const_mul _)) (Eventually.of_forall fun ω ↦ ?_)
        have hdiff_eq : picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α t ω -
            picardMap ℱ P W e T f B u₀ β.2.1 hαβ ξ_α s ω =
            (driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω) + (I t ω - I s ω) := by
          simp only [picardMap_def, I]; abel
        dsimp only; rw [hdiff_eq]; exact norm_add_rpow_le hp1 _ _
    _ = 2 ^ (p - 1) * ∫ ω, ‖driftIntegral f hαβ ξ_α t ω - driftIntegral f hαβ ξ_α s ω‖ ^ p ∂P +
          2 ^ (p - 1) * ∫ ω, ‖I t ω - I s ω‖ ^ p ∂P := by
        rw [integral_add (hdrift_int.const_mul _) (hbdg_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (p - 1) * (((T : ℝ) ^ (p / 2) * Mf) * ((t : ℝ) - (s : ℝ)) ^ (p / 2)) +
          2 ^ (p - 1) * (((p * (p - 1) / 2) ^ (p / 2) * MB) * ((t : ℝ) - (s : ℝ)) ^ (p / 2)) := by
        gcongr
    _ = C * ((t : ℝ) - (s : ℝ)) ^ (p / 2) := by dsimp only [C]; ring

include hW hf hB in
/-- Continuous modification of the Picard limit process: for `2 < p < q` and `a < β ≤ b`,
`picardLimitProcess` admits a `StronglyAdapted ℱ` modification `η` in $Z_{\beta, T}^p$ with
everywhere continuous sample paths (`∀ ω, Continuous (fun t ↦ η t ω)`), zero $Z_{\beta, T}^p$
distance from `picardLimitProcess`, and solving the integral equation. -/
theorem exists_continuous_modification_picardLimitProcess (hp : 2 < p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    ∃ η : ℝ≥0 → Ω → X.space β,
      StronglyAdapted ℱ η ∧
      IsInProcessSpace ℱ P T p (X.space β) η ∧
      (∀ t ≤ T, η t =ᵐ[P] picardLimitProcess ℱ P W e T p f B hab u₀ hβ t) ∧
      processNorm P T p
        (fun t ω ↦ picardLimitProcess ℱ P W e T p f B hab u₀ hβ t ω - η t ω) = 0 ∧
      (∀ ω : Ω, Continuous (fun t ↦ η t ω)) ∧
      (∀ {α : Set.Icc a b} (hα : a < (α : ℝ)) (hαβ : α < β) {t : ℝ≥0},
        t ≤ T → ∀ᵐ ω ∂P,
          picardMap ℱ P W e T f B u₀ β.2.1 hαβ
            (picardLimitProcess ℱ P W e T p f B hab u₀ hα) t ω = η t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let _ : MeasurableSpace (X.space β) := borel (X.space β)
  let _ : BorelSpace (X.space β) := ⟨rfl⟩
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  let αMid : Set.Icc a b := ⟨(a + (β : ℝ)) / 2, by constructor <;> linarith [β.2.2]⟩
  have hαMid : a < (αMid : ℝ) := by dsimp only [αMid]; linarith
  have hαMid_β : αMid < β := by change (αMid : ℝ) < (β : ℝ); dsimp only [αMid]; linarith
  obtain ⟨C, hC_nn, hC_inc⟩ := picardLimitProcess_integral_norm_sub_rpow_le hW e T hf hB hab u₀
    hp.le hpq hαMid hαMid_β
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_β := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp.le hpq hβ
  have hξ_β' := hξ_β; rw [isInProcessSpace_def] at hξ_β'; obtain ⟨hξ_prog, hξ_mem, _⟩ := hξ_β'
  let Y : ℝ≥0 → Ω → X.space β := fun t ω ↦ ξ_β (min t T) ω
  have hY_adapt : StronglyAdapted ℱ Y := fun t ↦
    ((hξ_prog (min t T) (min_le_right t T)).comp_measurable
      (measurable_const (a := (⟨min t T, le_rfl⟩ : Set.Iic (min t T))).prodMk measurable_id)).mono
      (ℱ.mono (min_le_left t T))
  let M_kc : ℝ≥0 := ⟨C, hC_nn⟩
  have hY_kol : IsKolmogorovProcess Y P p (p / 2) M_kc := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun s ↦ ((hY_adapt s).mono (ℱ.le s)).measurable) (fun s t ↦ ?_) hp0 (by linarith)
    let s' : ℝ≥0 := min s T; let t' : ℝ≥0 := min t T
    have hed_clamp : edist s' t' ≤ edist s t := by
      rw [edist_dist, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      rw [NNReal.dist_eq, NNReal.dist_eq]
      change |min (s : ℝ) (T : ℝ) - min (t : ℝ) (T : ℝ)| ≤ |(s : ℝ) - (t : ℝ)|
      rcases le_total (s : ℝ) T with hs | hs <;> rcases le_total (t : ℝ) T with ht | ht
      · simp [min_eq_left hs, min_eq_left ht]
      · rw [min_eq_left hs, min_eq_right ht, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hs, min_eq_left ht, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right hs, min_eq_right ht]
    have hbound_pair : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
        ∫⁻ ω, edist (ξ_β u ω) (ξ_β v ω) ^ p ∂P ≤ (M_kc : ℝ≥0∞) * edist u v ^ (p / 2) := by
      intro u v huv hvT
      have hlin_eq : ∫⁻ ω, edist (ξ_β u ω) (ξ_β v ω) ^ p ∂P =
          ENNReal.ofReal (∫ ω, ‖ξ_β v ω - ξ_β u ω‖ ^ p ∂P) := by
        have hint : Integrable (fun ω ↦ ‖ξ_β v ω - ξ_β u ω‖ ^ p) P :=
          integrable_norm_rpow_of_memLp hp0 ((hξ_mem v hvT).sub (hξ_mem u (huv.trans hvT)))
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
        exact lintegral_congr fun ω ↦ by
          rw [edist_comm, edist_dist, dist_eq_norm,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      have hlen_nn : 0 ≤ (v : ℝ) - (u : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)
      have hed_eq : edist u v = ENNReal.ofReal ((v : ℝ) - (u : ℝ)) := by
        rw [edist_comm, edist_dist, NNReal.dist_eq, abs_of_nonneg hlen_nn]
      have hrew : (M_kc : ℝ≥0∞) * ENNReal.ofReal ((v : ℝ) - (u : ℝ)) ^ (p / 2) =
          ENNReal.ofReal (C * ((v : ℝ) - (u : ℝ)) ^ (p / 2)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hlen_nn (by linarith : 0 ≤ p / 2),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M_kc)]
        rfl
      rw [hlin_eq, hed_eq, hrew]
      exact ENNReal.ofReal_le_ofReal (hC_inc huv hvT)
    rcases le_total s' t' with hst' | hts'
    · exact (hbound_pair hst' (min_le_right t T)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hed_clamp (by linarith)) bot_le)
    · have hcomm : ∫⁻ ω, edist (Y s ω) (Y t ω) ^ p ∂P = ∫⁻ ω, edist (ξ_β t' ω) (ξ_β s' ω) ^ p ∂P :=
        lintegral_congr fun ω ↦ by dsimp only [Y, s', t']; rw [edist_comm]
      rw [hcomm, edist_comm]
      exact (hbound_pair hts' (min_le_right s T)).trans (mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow (edist_comm t' s' ▸ hed_clamp.trans_eq (edist_comm s t))
          (by linarith)) bot_le)
  obtain ⟨η₀, hη₀_adapt, hη₀_mod, hη₀_ae_cont⟩ :=
    (hY_kol.IsAEKolmogorovProcess).exists_stronglyAdapted_ae_holderOnWith_isModification
      (by linarith : 1 < p / 2) hY_adapt
  obtain ⟨S, hS_sub, hS_meas, hPS⟩ := exists_measurable_superset_of_null (ae_iff.mp hη₀_ae_cont)
  let η : ℝ≥0 → Ω → X.space β := fun t ω ↦ if ω ∈ S then 0 else η₀ t ω
  have hη_adapt : StronglyAdapted ℱ η := fun t ↦
    stronglyMeasurable_const.ite (ℱ.mono zero_le _ (hW.measurableSet_zero_of_null hS_meas hPS))
      (hη₀_adapt t)
  have hη_cont : ∀ ω : Ω, Continuous (fun t ↦ η t ω) := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simpa only [η, ite_eq_left_iff.mpr fun h ↦ (h hω).elim] using continuous_const
    · simpa only [η, ite_eq_right_iff.mpr fun h ↦ (hω h).elim] using
        (by by_contra hnc; exact hω (hS_sub fun ⟨hc, _⟩ ↦ hnc hc) : Continuous (fun t ↦ η₀ t ω))
  have hη_ae : ∀ t ≤ T, η t =ᵐ[P] ξ_β t := fun t ht ↦ by
    filter_upwards [compl_mem_ae_iff.mpr hPS, hη₀_mod t] with ω hωS hωY
    simp only [η, ite_eq_right_iff.mpr fun h ↦ (hωS h).elim]
    rw [hωY]; dsimp only [Y]; rw [min_eq_left ht]
  have hη_mem := isInProcessSpace_ae_eq_of_continuous hξ_β hη_adapt hη_cont hη_ae
  refine ⟨η, hη_adapt, hη_mem, hη_ae,
    (processNorm_sub_eq_zero_iff hp1 hξ_β hη_mem).mpr fun t ht ↦ (hη_ae t ht).symm, hη_cont, ?_⟩
  intro α hα hαβ t ht
  filter_upwards [picardMap_picardLimitProcess_ae hW e T hf hB hab u₀ hp.le hpq hα hαβ ht,
    hη_ae t ht] with ω hω1 hω2
  exact hω1.trans hω2.symm

end ContinuityTheorem

/-! ### Section 2: Global Existence and Uniqueness for General Initial Datum (Theorem 7) -/

section GlobalAndBounds

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ] {a b : ℝ} {X : NormedSpace.HilbertScale a b}
  [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
  (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ}
  {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
  {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
    NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
  (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
  (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)

include hW hf hB in
/-- Global existence, uniqueness, $L^p$-regularity, and sample-path continuity for stochastic
integral equations in a Hilbert scale: given `f ∈ 𝒢ℒ_q(𝔛)` and `B ∈ 𝒢ℒ_q(𝔛, ℌ)` with `q > 2`,
initial datum `u₀ ∈ X_{α₀}` (`α₀ < b`), and horizon `T : ℝ≥0`, restricting `X` to `[α₀, b]` yields
a `StronglyAdapted ℱ` process `u` at top scale level `βTop = ⟨b, _⟩` such that:
1. `u ∈ Z_{βTop, T}^2` solves the integral equation via compatible preimages `u_α` and is unique
   among scale-compatible families in `Z_{β, T}^2` (`α₀ < β ≤ βTop`);
2. for every `p ∈ [2, q)` and `α₀ < β`, there is a scale-consistent solution `u_β ∈ Z_{β, T}^p`
   embedding into `u`, and `u ∈ Z_{βTop, T}^p`;
3. `u` has continuous sample paths everywhere (`∀ ω, Continuous (fun t ↦ u t ω)`). -/
theorem global_existence_uniqueness
    (hq : 2 < q) {α₀ : Set.Icc a b} (hα₀b : (α₀ : ℝ) < b) (u₀ : X.space α₀) :
    let βTop : Set.Icc a b := ⟨b, le_trans α₀.2.1 hα₀b.le, le_rfl⟩
    ∃ u : ℝ≥0 → Ω → X.space βTop, StronglyAdapted ℱ u ∧
      IsInProcessSpace ℱ P T 2 (X.space βTop) u ∧
      (∀ {α : Set.Icc a b} (hα₀α : α₀ < α) (hαTop : α < βTop),
        ∃ u_α : ℝ≥0 → Ω → X.space α, IsInProcessSpace ℱ P T 2 (X.space α) u_α ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P, X.embed hαTop.le (u_α t ω) = u t ω) ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P,
            picardMap ℱ P W e T f B u₀ (hα₀α.le.trans hαTop.le) hαTop u_α t ω = u t ω)) ∧
      (∀ {η : ∀ β : Set.Icc a b, α₀ < β → ℝ≥0 → Ω → X.space β},
        (∀ β (hβ : α₀ < β), IsInProcessSpace ℱ P T 2 (X.space β) (η β hβ)) →
        (∀ {α β : Set.Icc a b} (hα : α₀ < α) (hαβ : α ≤ β) {t : ℝ≥0},
          t ≤ T → ∀ᵐ ω ∂P, X.embed hαβ (η α hα t ω) = η β (lt_of_lt_of_le hα hαβ) t ω) →
        (∀ {α β : Set.Icc a b} (hα : α₀ < α) (hαβ : α < β) {t : ℝ≥0},
          t ≤ T → ∀ᵐ ω ∂P, picardMap ℱ P W e T f B u₀ (hα.le.trans hαβ.le) hαβ (η α hα) t ω =
            η β (lt_trans hα hαβ) t ω) →
        ∀ t ≤ T, ∀ᵐ ω ∂P, η βTop (hα₀b : α₀ < βTop) t ω = u t ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p < q → ∀ {β : Set.Icc a b}, α₀ < β →
        ∃ u_β : ℝ≥0 → Ω → X.space β, IsInProcessSpace ℱ P T p (X.space β) u_β ∧
          (∀ t ≤ T, ∀ᵐ ω ∂P, X.embed β.2.2 (u_β t ω) = u t ω)) ∧
      (∀ {p : ℝ}, 2 ≤ p → p < q → IsInProcessSpace ℱ P T p (X.space βTop) u) ∧
      (∀ ω : Ω, Continuous (fun t ↦ u t ω)) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let X' : NormedSpace.HilbertScale (α₀ : ℝ) b := X.restrict α₀.2.1 le_rfl
  let hf' := hf.restrict α₀.2.1 le_rfl
  let hB' := hB.restrict α₀.2.1 le_rfl
  let βTop' : Set.Icc (α₀ : ℝ) b := ⟨b, hα₀b.le, le_rfl⟩
  let liftIdx (γ : Set.Icc (α₀ : ℝ) b) : Set.Icc a b :=
    ⟨(γ : ℝ), le_trans α₀.2.1 γ.2.1, γ.2.2⟩
  let _ (α : Set.Icc (α₀ : ℝ) b) : TopologicalSpace.SeparableSpace (X'.space α) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (X.space (liftIdx α)))
  have hpm_restrict_ae : ∀ {γ₁ γ₂ : Set.Icc (α₀ : ℝ) b} (hγ₁₂ : γ₁ < γ₂)
      {v : ℝ≥0 → Ω → X'.space γ₁} (hv : IsInProcessSpace ℱ P T 2 (X'.space γ₁) v)
      {s : ℝ≥0} (hs : s ≤ T),
      ∀ᵐ ω ∂P, picardMap (X := X') ℱ P W e T
          (fun {_ _} h u ↦ f h u) (fun {_ _} h u ↦ B h u)
          (α₀ := (⟨(α₀ : ℝ), le_rfl, hα₀b.le⟩ : Set.Icc (α₀ : ℝ) b)) u₀
          (Subtype.mk_le_mk.mpr γ₂.2.1) hγ₁₂ v s ω =
        picardMap (X := X) ℱ P W e T f B u₀ (γ₂.2.1 : α₀ ≤ liftIdx γ₂)
          (hγ₁₂ : liftIdx γ₁ < liftIdx γ₂) v s ω := by
    intro γ₁ γ₂ hγ₁₂ v hv s hs
    have hI₁ := isCylindricalHSWienerIntegral_picardWienerIntegral (X := X') hW e T le_rfl
      hB' hγ₁₂ hv
    have hI₂ := isCylindricalHSWienerIntegral_picardWienerIntegral (X := X) hW e T le_rfl
      hB (Subtype.mk_lt_mk.mpr hγ₁₂ : _ < liftIdx γ₂) hv
    have hwiener := (hI₁.ae_forall_eq_of_ae_eq hW hI₂
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)).mono
      fun ω hω ↦ hω s hs
    filter_upwards [hwiener] with ω hω
    have hL := picardMap_def (X := X') ℱ P W e T
      (fun {_ _} h u ↦ f h u) (fun {_ _} h u ↦ B h u)
      (α₀ := (⟨(α₀ : ℝ), le_rfl, hα₀b.le⟩ : Set.Icc (α₀ : ℝ) b)) u₀
      (Subtype.mk_le_mk.mpr γ₂.2.1) hγ₁₂ v s ω
    have hR := picardMap_def (X := X) ℱ P W e T f B u₀
      (γ₂.2.1 : α₀ ≤ liftIdx γ₂) (Subtype.mk_lt_mk.mpr hγ₁₂ : _ < liftIdx γ₂) v s ω
    have hdL := driftIntegral_def (X := X') (fun {_ _} h u ↦ f h u) hγ₁₂ v s ω
    have hdR := driftIntegral_def (X := X) f (Subtype.mk_lt_mk.mpr hγ₁₂ : _ < liftIdx γ₂) v s ω
    have hW_eq :
        picardWienerIntegral (X := X') ℱ P W e T (fun {_ _} h u ↦ B h u) hγ₁₂ v s ω =
          picardWienerIntegral (X := X) ℱ P W e T B (hγ₁₂ : liftIdx γ₁ < liftIdx γ₂) v s ω :=
      hω
    rw [hL, hR, hdL, hdR, hW_eq]
    dsimp only [X']
    rw [X.restrict_embed]
    rfl
  let p_mid : ℝ := (2 + q) / 2
  have hp_mid2 : 2 < p_mid := by dsimp only [p_mid]; linarith
  have hp_midq : p_mid < q := by dsimp only [p_mid]; linarith
  obtain ⟨u, hu_adapt, _, hu_ae_pmid, _, hu_cont, _⟩ :=
    exists_continuous_modification_picardLimitProcess (X := X') hW e T hf' hB' hα₀b u₀
      hp_mid2 hp_midq (β := βTop') hα₀b
  have hq0 : 0 < q := by linarith
  have hu_ae_p : ∀ {p : ℝ}, 2 ≤ p → p < q → ∀ t ≤ T,
      u t =ᵐ[P] picardLimitProcess (X := X') ℱ P W e T p
        (fun {_ _} h u ↦ f h u) (fun {_ _} h u ↦ B h u) hα₀b u₀ (β := βTop') hα₀b t := by
    intro p hp2 hpq t ht
    have hp_maxq : max p p_mid < q := max_lt hpq hp_midq
    filter_upwards [hu_ae_pmid t ht,
      picardLimitProcess_ae_eq_of_le (X := X') hW e T hf' hB' hα₀b u₀
        hp_mid2.le (le_max_right p p_mid) hp_maxq (β := βTop') hα₀b ht,
      picardLimitProcess_ae_eq_of_le (X := X') hW e T hf' hB' hα₀b u₀
        hp2 (le_max_left p p_mid) hp_maxq (β := βTop') hα₀b ht] with ω hω0 hω1 hω2
    exact hω0.trans (hω1.symm.trans hω2)
  have hu_mem_all : ∀ {p : ℝ}, 2 ≤ p → p < q → IsInProcessSpace ℱ P T p _ u := fun {p} hp2 hpq ↦
    isInProcessSpace_ae_eq_of_continuous
      (picardLimitProcess_mem_processSpace (X := X') hW e T hf' hB' hα₀b u₀ hp2 hpq
        (β := βTop') hα₀b)
      hu_adapt hu_cont (hu_ae_p hp2 hpq)
  refine ⟨u, hu_adapt, hu_mem_all le_rfl hq, ?_, ?_, ?_, hu_mem_all, hu_cont⟩
  · intro α hα₀α hαTop
    have hα₀α_real : (α₀ : ℝ) < (α : ℝ) := hα₀α
    let α' : Set.Icc (α₀ : ℝ) b := ⟨(α : ℝ), hα₀α_real.le, α.2.2⟩
    let u_α := picardLimitProcess (X := X') ℱ P W e T 2
      (fun {_ _} h u ↦ f h u) (fun {_ _} h u ↦ B h u) hα₀b u₀ (β := α') hα₀α_real
    have hu_α := picardLimitProcess_mem_processSpace (X := X') hW e T hf' hB' hα₀b u₀
      le_rfl hq (β := α') hα₀α_real
    refine ⟨u_α, hu_α, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · filter_upwards [picardLimitProcess_embed_ae (X := X') hW e T hf' hB' hα₀b u₀
          le_rfl hq (α := α') hα₀α_real (show α' ≤ βTop' from hαTop.le) ht,
        hu_ae_p le_rfl hq t ht] with ω hω1 hω2
      have hemb :
          X.embed hαTop.le (u_α t ω) = X'.embed (show α' ≤ βTop' from hαTop.le) (u_α t ω) := by
        dsimp only [X']
        rw [X.restrict_embed]
        rfl
      exact hemb.trans (hω1.trans hω2.symm)
    · filter_upwards [hpm_restrict_ae (Subtype.mk_lt_mk.mpr hαTop : α' < βTop') hu_α ht,
        picardMap_picardLimitProcess_ae (X := X') hW e T hf' hB' hα₀b u₀
          le_rfl hq (α := α') (β := βTop') hα₀α_real (hαTop : α' < βTop') ht,
        hu_ae_p le_rfl hq t ht] with ω hω0 hω1 hω2
      exact hω0.symm.trans (hω1.trans hω2.symm)
  · intro η hη_mem hη_embed hη_fix t ht
    filter_upwards [picardLimitProcess_unique (X := X') hW e T hf' hB' hα₀b u₀ le_rfl hq
      (fun γ (hγ : (α₀ : ℝ) < (γ : ℝ)) ↦ hη_mem (liftIdx γ) hγ)
      (fun {γ₁ γ₂} (hγ₁ : (α₀ : ℝ) < (γ₁ : ℝ)) (hγ₁₂ : γ₁ ≤ γ₂) {s} hs ↦
        @hη_embed (liftIdx γ₁) (liftIdx γ₂) hγ₁ hγ₁₂ s hs)
      (fun {γ₁ γ₂} (hγ₁ : (α₀ : ℝ) < (γ₁ : ℝ)) (hγ₁₂ : γ₁ < γ₂) {s} hs ↦ by
        filter_upwards [hpm_restrict_ae hγ₁₂ (hη_mem (liftIdx γ₁) hγ₁) hs,
          @hη_fix (liftIdx γ₁) (liftIdx γ₂) hγ₁ hγ₁₂ s hs] with ω hωr hωf
        exact hωr.trans hωf)
      (β := βTop') hα₀b ht, hu_ae_p le_rfl hq t ht] with ω hω1 hω2
    exact hω1.trans hω2.symm
  · intro p hp2 hpq β hα₀β
    have hα₀β_real : (α₀ : ℝ) < (β : ℝ) := hα₀β
    let β' : Set.Icc (α₀ : ℝ) b := ⟨(β : ℝ), hα₀β_real.le, β.2.2⟩
    refine ⟨picardLimitProcess (X := X') ℱ P W e T p
        (fun {_ _} h u ↦ f h u) (fun {_ _} h u ↦ B h u) hα₀b u₀ (β := β') hα₀β_real,
      picardLimitProcess_mem_processSpace (X := X') hW e T hf' hB' hα₀b u₀
        hp2 hpq (β := β') hα₀β_real,
      fun t ht ↦ ?_⟩
    filter_upwards [picardLimitProcess_embed_ae (X := X') hW e T hf' hB' hα₀b u₀
      hp2 hpq (α := β') hα₀β_real (show β' ≤ βTop' from β.2.2) ht,
      hu_ae_p hp2 hpq t ht] with ω hω1 hω2
    exact hω1.trans hω2.symm

end GlobalAndBounds

/-! ### Section 6: A Priori Norm Bound on the Picard Limit Solution (Lemma 20) -/

section Bounds

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ] {a b : ℝ} {X : NormedSpace.HilbertScale a b}
  [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
  (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ}
  {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
  {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
    NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
  (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
  (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
  {Mf MB : ℝ}
  (hf0 : ∀ {α β : Set.Icc a b} (hαβ : α < β), ‖f hαβ 0‖ ≤ Mf / ((β : ℝ) - (α : ℝ)) ^ (1 / q))
  (hB0 : ∀ {α β : Set.Icc a b} (hαβ : α < β), ‖B hαβ 0‖ ≤ MB / ((β : ℝ) - (α : ℝ)) ^ (1 / q))
  (hab : a < b) (u₀ : X.space ⟨a, le_rfl, hab.le⟩)

private lemma norm_rpow_le_of_bound {F : Type*} [NormedAddCommGroup F] (y : F)
    {c0 cL K gap p q uNorm M₀ : ℝ} (hp0 : 0 < p) (hgap : 0 ≤ gap)
    (hc0 : c0 ≤ K) (hcL : cL ≤ K) (huNorm : 0 ≤ uNorm)
    (hM₀ : ((K / gap ^ (1 / q)) * (1 + uNorm)) ^ p = M₀)
    (hy : ‖y‖ ≤ c0 / gap ^ (1 / q) + (cL / gap ^ (1 / q)) * uNorm) :
    ‖y‖ ^ p ≤ M₀ := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (hy.trans ?_) hp0.le).trans_eq hM₀
  have hden : 0 ≤ gap ^ (1 / q) := Real.rpow_nonneg hgap _
  calc c0 / gap ^ (1 / q) + (cL / gap ^ (1 / q)) * uNorm
      ≤ K / gap ^ (1 / q) + (K / gap ^ (1 / q)) * uNorm := by gcongr
    _ = (K / gap ^ (1 / q)) * (1 + uNorm) := by ring

include hW hf hB hf0 hB0 in
private lemma picardMap_const_anchor_integral_norm_rpow_le
    (hp : 2 ≤ p) {α γ : Set.Icc a b} (hαγ : α < γ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardMap ℱ P W e T f B u₀ γ.2.1 hαγ (fun _ _ ↦ X.embed α.2.1 u₀) t ω -
        X.embed γ.2.1 u₀‖ ^ p ∂P ≤
      (picardLipConst p (max (max Lf Mf) (max LB MB)) T /
        ((γ : ℝ) - (α : ℝ)) ^ (p / q) * (1 + ‖u₀‖) ^ p) * (t : ℝ) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hq : 0 < q := hf.q_pos
  have hγα : 0 < (γ : ℝ) - (α : ℝ) := sub_pos.mpr hαγ
  let K : ℝ := max (max Lf Mf) (max LB MB)
  have hK_pos : 0 < K := lt_of_lt_of_le hf.L_pos ((le_max_left Lf Mf).trans (le_max_left _ _))
  let v : ℝ≥0 → Ω → X.space α := fun _ _ ↦ X.embed α.2.1 u₀
  have hv := IsInProcessSpace.const ℱ (P := P) T hp0 (X.embed α.2.1 u₀)
  let M₀ : ℝ := K ^ p / ((γ : ℝ) - (α : ℝ)) ^ (p / q) * (1 + ‖u₀‖) ^ p
  have hM₀_eq : ((K / ((γ : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u₀‖)) ^ p = M₀ := by
    dsimp only [M₀]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hK_pos.le (Real.rpow_nonneg hγα.le _),
      ← Real.rpow_mul hγα.le, one_div_mul_eq_div]
  have hnorm_f : ‖f hαγ (X.embed α.2.1 u₀)‖ ^ p ≤ M₀ :=
    norm_rpow_le_of_bound _ hp0 hγα.le ((le_max_right Lf Mf).trans (le_max_left _ _))
      ((le_max_left Lf Mf).trans (le_max_left _ _)) (norm_nonneg u₀) hM₀_eq
      ((hf.norm_apply_le hαγ _).trans
        (add_le_add (hf0 hαγ) (mul_le_mul_of_nonneg_left (X.norm_embed_le α.2.1 u₀)
          (by have := hf.L_pos; positivity))))
  have hnorm_B :
      (B hαγ (X.embed α.2.1 u₀)).toContinuousLinearMap.hilbertSchmidtNorm ^ p ≤ M₀ := by
    rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
    exact norm_rpow_le_of_bound _ hp0 hγα.le ((le_max_right LB MB).trans (le_max_right _ _))
      ((le_max_left LB MB).trans (le_max_right _ _)) (norm_nonneg u₀) hM₀_eq
      ((hB.norm_apply_le hαγ _).trans
        (add_le_add (hB0 hαγ) (mul_le_mul_of_nonneg_left (X.norm_embed_le α.2.1 u₀)
          (by have := hB.L_pos; positivity))))
  have hdrift_eq (ω : Ω) : driftIntegral f hαγ v t ω = (t : ℝ) • f hαγ (X.embed α.2.1 u₀) := by
    simp [driftIntegral_def, v, Measure.real, Real.volume_Icc]
  have hdrift_pt (ω : Ω) :
      ‖driftIntegral f hαγ v t ω‖ ^ p ≤ ((T : ℝ) ^ (p - 1) * M₀) * (t : ℝ) := by
    rw [hdrift_eq ω, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg t),
      Real.mul_rpow (NNReal.coe_nonneg t) (norm_nonneg _),
      ← rpow_sub_one_mul_self (NNReal.coe_nonneg t) hp0]
    have htp_le : (t : ℝ) ^ (p - 1) ≤ (T : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht) (by linarith)
    calc ((t : ℝ) ^ (p - 1) * (t : ℝ)) * ‖f hαγ (X.embed α.2.1 u₀)‖ ^ p
        ≤ ((T : ℝ) ^ (p - 1) * (t : ℝ)) * M₀ := by gcongr
      _ = ((T : ℝ) ^ (p - 1) * M₀) * (t : ℝ) := by ring
  let I := picardWienerIntegral ℱ P W e T B hαγ v
  have hbdg := (isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαγ hv
    ).memLp_and_integral_norm_rpow_le hW ht hp
    (Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne))
    (integrable_const _)
  have hwiener_mom :
      ∫ ω, ‖I t ω‖ ^ p ∂P ≤ ((p * (p - 1) / 2) ^ p * (T : ℝ) ^ (p / 2 - 1) * M₀) * (t : ℝ) := by
    have hcoef_le : (p * (p - 1) / 2) ^ (p / 2) ≤ (p * (p - 1) / 2) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    have htp_le : (t : ℝ) ^ (p / 2 - 1) ≤ (T : ℝ) ^ (p / 2 - 1) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr ht) (by linarith)
    have hinner : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (B hαγ (v s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) ∂P ≤
        (t : ℝ) * M₀ := by
      simp only [v, integral_const, probReal_univ, one_smul]
      have hlen_t : (volume.restrict (Set.Icc (0 : ℝ) t)).real Set.univ = (t : ℝ) := by
        simp [Measure.real, Real.volume_Icc]
      rw [hlen_t, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hnorm_B (NNReal.coe_nonneg t)
    have hc_nn : 0 ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) := by positivity
    calc ∫ ω, ‖I t ω‖ ^ p ∂P
        ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) * ((t : ℝ) * M₀) :=
          hbdg.2.trans (mul_le_mul_of_nonneg_left hinner hc_nn)
      _ ≤ (p * (p - 1) / 2) ^ p * (T : ℝ) ^ (p / 2 - 1) * ((t : ℝ) * M₀) := by gcongr
      _ = ((p * (p - 1) / 2) ^ p * (T : ℝ) ^ (p / 2 - 1) * M₀) * (t : ℝ) := by ring
  have hdrift_int_p : Integrable (fun ω ↦ ‖driftIntegral f hαγ v t ω‖ ^ p) P := by
    have heq : (fun ω ↦ ‖driftIntegral f hαγ v t ω‖ ^ p) =
        fun _ ↦ ‖(t : ℝ) • f hαγ (X.embed α.2.1 u₀)‖ ^ p := funext fun ω ↦ by rw [hdrift_eq ω]
    rw [heq]; exact integrable_const _
  have hdrift_mom :
      ∫ ω, ‖driftIntegral f hαγ v t ω‖ ^ p ∂P ≤ ((T : ℝ) ^ (p - 1) * M₀) * (t : ℝ) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (integrable_const _) (Eventually.of_forall hdrift_pt)).trans_eq ?_
    simp only [integral_const, probReal_univ, one_smul]
  have hbdg_int := integrable_norm_rpow_of_memLp hp0 hbdg.1
  have hdom_int : Integrable (fun ω ↦
      2 ^ (p - 1) * ‖driftIntegral f hαγ v t ω‖ ^ p + 2 ^ (p - 1) * ‖I t ω‖ ^ p) P :=
    (hdrift_int_p.const_mul _).add (hbdg_int.const_mul _)
  have htot_int : Integrable
      (fun ω ↦ ‖picardMap ℱ P W e T f B u₀ γ.2.1 hαγ v t ω - X.embed γ.2.1 u₀‖ ^ p) P := by
    have hT := (picardMap_mem_processSpace hW e T hp hf hB u₀ γ.2.1 hαγ hv).sub hp1
      (IsInProcessSpace.const ℱ T hp0 (X.embed γ.2.1 u₀))
    rw [isInProcessSpace_def] at hT; exact integrable_norm_rpow_of_memLp hp0 (hT.2.1 t ht)
  calc ∫ ω, ‖picardMap ℱ P W e T f B u₀ γ.2.1 hαγ v t ω - X.embed γ.2.1 u₀‖ ^ p ∂P
      ≤ ∫ ω, (2 ^ (p - 1) * ‖driftIntegral f hαγ v t ω‖ ^ p + 2 ^ (p - 1) * ‖I t ω‖ ^ p) ∂P := by
        refine integral_mono_ae htot_int hdom_int (Eventually.of_forall fun ω ↦ ?_)
        have hdiff : picardMap ℱ P W e T f B u₀ γ.2.1 hαγ v t ω - X.embed γ.2.1 u₀ =
            driftIntegral f hαγ v t ω + I t ω := by simp only [picardMap_def, I]; abel
        dsimp only; rw [hdiff]; exact norm_add_rpow_le hp1 _ _
    _ = 2 ^ (p - 1) * ∫ ω, ‖driftIntegral f hαγ v t ω‖ ^ p ∂P +
          2 ^ (p - 1) * ∫ ω, ‖I t ω‖ ^ p ∂P := by
        rw [integral_add (hdrift_int_p.const_mul _) (hbdg_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 ^ (p - 1) * (((T : ℝ) ^ (p - 1) * M₀) * (t : ℝ)) +
          2 ^ (p - 1) * (((p * (p - 1) / 2) ^ p * (T : ℝ) ^ (p / 2 - 1) * M₀) * (t : ℝ)) := by
        gcongr
    _ = (picardLipConst p K T / ((γ : ℝ) - (α : ℝ)) ^ (p / q) * (1 + ‖u₀‖) ^ p) * (t : ℝ) := by
        rw [picardLipConst_def]; dsimp only [M₀]; ring

include hW hf hB hf0 hB0 in
/-- Sharp exponent-`1` a priori bound on `picardLimitProcess`: under the zero-value bounds `hf0`
and `hB0` with `K = max (max Lf Mf) (max LB MB)`, for any `2 ≤ p < q` and `a < β ≤ b`,
`‖ξ₀‖_{Z_{\beta, T}^p} ≤ E^{(p)}((L̂_K(T) * T)^{1/p}, β - a, q^{-1}) * (1 + ‖u₀‖)`. -/
theorem picardLimitProcess_norm_le (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    processNorm P T p (picardLimitProcess ℱ P W e T p f B hab u₀ hβ) ≤
      ovsyannikovSeries p
        ((picardLipConst p (max (max Lf Mf) (max LB MB)) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - a) (1 / q) * (1 + ‖u₀‖) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hq : 0 < q := hp0.trans hpq
  let K : ℝ := max (max Lf Mf) (max LB MB)
  have hK_nn : 0 ≤ K := le_trans hf.L_pos.le ((le_max_left Lf Mf).trans (le_max_left _ _))
  have hLK_nn : 0 ≤ picardLipConst p K T := picardLipConst_nonneg hp1 hK_nn T.2
  have ht_nn : 0 ≤ (picardLipConst p K T * (T : ℝ)) ^ (1 / p) :=
    Real.rpow_nonneg (mul_nonneg hLK_nn T.2) _
  have hε_pos : 0 < (β : ℝ) - a := sub_pos.mpr hβ
  let αStar : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  have hαStar_lt : αStar < β := hβ
  have hαStar_le : αStar ≤ β := hαStar_lt.le
  let ζ₀ : ℝ≥0 → Ω → X.space αStar := fun _ _ ↦ u₀
  have hζ₀ := IsInProcessSpace.const ℱ (P := P) T hp0 u₀
  let u_iter (k : ℕ) := picardIter ℱ P W e T f B u₀ le_rfl hαStar_lt k ζ₀
  have hu_iter (k : ℕ) :=
    picardIter_mem_processSpace hW e T hp hf hB u₀ le_rfl hαStar_lt k hζ₀
  let ξ_β := picardLimitProcess ℱ P W e T p f B hab u₀ hβ
  have hξ_β := picardLimitProcess_mem_processSpace hW e T hf hB hab u₀ hp hpq hβ
  have hstep_norm : ∀ m : ℕ, processNorm P T p (fun t ω ↦ u_iter (m + 1) t ω - u_iter m t ω) ≤
      ovsyannikovTerm p ((picardLipConst p K T * (T : ℝ)) ^ (1 / p)) ((β : ℝ) - a) (1 / q)
        (m + 1) * (1 + ‖u₀‖) := by
    intro m
    let n : ℕ := m + 1
    have hn_pos : 0 < n := Nat.succ_pos m
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let ψ := picardPartition hαStar_le n
    have hψ := picardPartition_strictMono hαStar_lt hn_pos
    let hα₀ : αStar ≤ ψ 0 := le_of_eq (picardPartition_zero _ n).symm
    let hlast : ψ (Fin.last n) ≤ β := le_of_eq (picardPartition_last _ hn_pos)
    let w₀ : ℝ≥0 → Ω → X.space (ψ 0) := fun _ _ ↦ X.embed hα₀ u₀
    have hw₀ := IsInProcessSpace.const ℱ (P := P) T hp0 (X.embed hα₀ u₀)
    let w (k : Fin (n + 1)) := picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ k
    let C_step : ℝ := picardLipConst p K T / (((β : ℝ) - a) / (n : ℝ)) ^ (p / q)
    let M : ℝ := C_step * (1 + ‖u₀‖) ^ p
    have hC_step_nn : 0 ≤ C_step := by positivity
    let g : ℕ → ℝ → ℝ := fun j s ↦ if hj : j < n then
      ∫ ω, ‖w ⟨j + 1, Nat.succ_lt_succ hj⟩ s.toNNReal ω -
        X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).le
          (w ⟨j, Nat.lt_succ_of_lt hj⟩ s.toNNReal ω)‖ ^ p ∂P else 0
    have hgap (j : Fin n) : ((ψ j.succ : Set.Icc a b) : ℝ) - ((ψ j.castSucc : Set.Icc a b) : ℝ) =
        ((β : ℝ) - a) / (n : ℝ) := picardPartition_step hαStar_le hn_pos j
    have hg0 : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), g 0 s ≤ M * s := by
      intro s hs; simp only [g, hn_pos, ↓reduceDIte]
      have hstep0_lt : ψ (0 : Fin (n + 1)) < ψ ⟨1, Nat.succ_lt_succ hn_pos⟩ :=
        hψ (show (0 : Fin (n + 1)) < ⟨1, Nat.succ_lt_succ hn_pos⟩ by rw [Fin.lt_def]; simp)
      have h1_eq : ∀ ω, X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 0))).le
          (w ⟨0, Nat.lt_succ_of_lt hn_pos⟩ s.toNNReal ω) =
          X.embed (ψ ⟨1, Nat.succ_lt_succ hn_pos⟩).2.1 u₀ := fun _ ↦ by
        change X.embed _ (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ 0 s.toNNReal _) = _
        have hcomp := X.embed_comp hα₀ hstep0_lt.le
        rw [picardChainIter_zero]; dsimp only [w₀]
        rw [← ContinuousLinearMap.comp_apply, hcomp]
      simp_rw [h1_eq]
      have h0_fn : w ⟨0 + 1, Nat.succ_lt_succ hn_pos⟩ =
          picardMap ℱ P W e T f B u₀ (ψ ⟨1, Nat.succ_lt_succ hn_pos⟩).2.1 hstep0_lt
            (fun _ _ ↦ X.embed (ψ (0 : Fin (n + 1))).2.1 u₀) := by
        change picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ (⟨0, hn_pos⟩ : Fin n).succ = _
        rw [picardChainIter_succ ℱ P W e T f B u₀ ψ hψ hα₀ w₀ ⟨0, hn_pos⟩]
        have hwz : picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ (⟨0, hn_pos⟩ : Fin n).castSucc =
            fun _ _ ↦ X.embed (ψ (0 : Fin (n + 1))).2.1 u₀ := by
          change picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ 0 = _
          rw [picardChainIter_zero]
        rw [hwz]; rfl
      have hest := picardMap_const_anchor_integral_norm_rpow_le hW e T hf hB hf0 hB0
        hab u₀ hp hstep0_lt (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have hgap0 : ((ψ ⟨1, Nat.succ_lt_succ hn_pos⟩ : Set.Icc a b) : ℝ) -
          ((ψ (0 : Fin (n + 1)) : Set.Icc a b) : ℝ) = ((β : ℝ) - a) / (n : ℝ) :=
        hgap ⟨0, hn_pos⟩
      rw [h0_fn]
      rw [hgap0, Real.coe_toNNReal s hs.1] at hest; exact hest
    have hg_nonneg (k : ℕ) (r : ℝ) : 0 ≤ g k r := by
      by_cases hk : k < n
      · simp only [g, hk, ↓reduceDIte]
        exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      · simp [g, hk]
    have hg_step : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ),
        IntegrableOn (g j) (Set.Icc 0 s) ∧ g (j + 1) s ≤ C_step * ∫ r in Set.Icc 0 s, g j r := by
      intro j s hs
      have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      by_cases hj0 : j < n
      · let j₀ : Fin n := ⟨j, hj0⟩
        have hw_j0 := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hw₀ j₀.castSucc
        have hw_j0' := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hw₀ j₀.succ
        refine ⟨by
          have heq_g : g j = fun r : ℝ ↦ ∫ ω, ‖w j₀.succ r.toNNReal ω -
              X.embed (hψ Fin.castSucc_lt_succ).le (w j₀.castSucc r.toNNReal ω)‖ ^ p ∂P := by
            ext r; simp [g, hj0, j₀]
          rw [heq_g, ← Real.coe_toNNReal s hs.1]
          exact integrableOn_integral_norm_sub_rpow' hs_nn hp1 hw_j0'
            (hw_j0.embed_hilbert (hψ Fin.castSucc_lt_succ).le hp0), ?_⟩
        by_cases hj1 : j + 1 < n
        · let j₁ : Fin n := ⟨j + 1, hj1⟩
          have hstep_j0 : ψ j₀.castSucc ≤ ψ j₁.castSucc :=
            (hψ (Fin.castSucc_lt_succ (i := j₀))).le
          have hcod := embedProcess_picardMap_ae hW e T hp hf hB u₀
            (hα₀.trans (hψ.monotone (Fin.zero_le j₀.succ)))
            (hψ (Fin.castSucc_lt_succ (i := j₀)))
            (show ψ j₀.succ ≤ ψ j₁.succ from (hψ (Fin.castSucc_lt_succ (i := j₁))).le) hw_j0
          have hdom := picardMap_embed_ae hW e T hp hf hB u₀
            (hα₀.trans (hψ.monotone (Fin.zero_le j₁.succ)))
            hstep_j0
            (hψ (Fin.castSucc_lt_succ (i := j₁))) hw_j0
            (hw_j0.embed_hilbert hstep_j0 hp0)
            (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) hs_nn
          have hcongr_lhs : g (j + 1) s = ∫ ω, ‖picardMap ℱ P W e T f B u₀
              (hα₀.trans (hψ.monotone (Fin.zero_le j₁.succ)))
              (hψ (Fin.castSucc_lt_succ (i := j₁)))
              (w j₁.castSucc) s.toNNReal ω - picardMap ℱ P W e T f B u₀
              (hα₀.trans (hψ.monotone (Fin.zero_le j₁.succ)))
              (hψ (Fin.castSucc_lt_succ (i := j₁)))
              (fun r ω' ↦ X.embed hstep_j0 (w j₀.castSucc r ω'))
              s.toNNReal ω‖ ^ p ∂P := by
            simp only [g, hj1, ↓reduceDIte]; refine integral_congr_ae ?_
            filter_upwards [hcod, hdom] with ω hwc hwd
            have hl : w ⟨j + 1 + 1, Nat.succ_lt_succ hj1⟩ s.toNNReal ω =
                picardMap ℱ P W e T f B u₀
                  (hα₀.trans (hψ.monotone (Fin.zero_le j₁.succ)))
                  (hψ (Fin.castSucc_lt_succ (i := j₁)))
                  (w j₁.castSucc) s.toNNReal ω := by
              change w j₁.succ s.toNNReal ω = _
              dsimp only [w]
              rw [picardChainIter_succ ℱ P W e T f B u₀ ψ hψ hα₀ w₀ j₁]
            have hr : X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (j + 1)))).le
                  (w ⟨j + 1, Nat.lt_succ_of_lt hj1⟩ s.toNNReal ω) =
                X.embed (show ψ j₀.succ ≤ ψ j₁.succ from
                    (hψ (Fin.castSucc_lt_succ (i := j₁))).le)
                  (picardMap ℱ P W e T f B u₀
                    (hα₀.trans (hψ.monotone (Fin.zero_le j₀.succ)))
                    (hψ (Fin.castSucc_lt_succ (i := j₀)))
                    (w j₀.castSucc) s.toNNReal ω) := by
              change X.embed _ (w j₀.succ s.toNNReal ω) = _
              dsimp only [w]
              rw [picardChainIter_succ ℱ P W e T f B u₀ ψ hψ hα₀ w₀ j₀]
            rw [hl, hr, hwc s.toNNReal hs_nn, hwd]
          rw [hcongr_lhs]
          have hest := picardMap_integral_sub_norm_rpow_le hW e T hp hf hB u₀
            (hα₀.trans (hψ.monotone (Fin.zero_le j₁.succ)))
            (hψ (Fin.castSucc_lt_succ (i := j₁)))
            (picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hw₀ j₁.castSucc)
            (hw_j0.embed_hilbert hstep_j0 hp0) hs_nn
          have hconst_eq : picardLipConst p (max Lf LB) T /
              (((ψ j₁.succ : Set.Icc a b) : ℝ) - ((ψ j₁.castSucc : Set.Icc a b) : ℝ)) ^ (p / q) ≤
              C_step := by
            rw [hgap j₁]; dsimp only [C_step]
            have hmax_K : max Lf LB ≤ K := max_le ((le_max_left Lf Mf).trans (le_max_left _ _))
              ((le_max_left LB MB).trans (le_max_right _ _))
            have hL_nn : 0 ≤ max Lf LB := le_trans hf.L_pos.le (le_max_left _ _)
            have hLK_le : picardLipConst p (max Lf LB) T ≤ picardLipConst p K T := by
              simp only [picardLipConst_def]; gcongr
            exact div_le_div_of_nonneg_right hLK_le (by positivity)
          have heq_int :
              (∫ r in Set.Icc (0 : ℝ) s.toNNReal, ∫ ω,
                ‖w j₁.castSucc r.toNNReal ω -
                  X.embed hstep_j0 (w j₀.castSucc r.toNNReal ω)‖ ^ p ∂P) =
                ∫ r in Set.Icc (0 : ℝ) s, g j r := by
            rw [Real.coe_toNNReal s hs.1]
            refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
            dsimp only [g, ψ]; rw [dite_eq_left_of_eq_true (eq_true hj0)]; rfl
          rw [heq_int] at hest
          exact hest.trans
            (mul_le_mul_of_nonneg_right hconst_eq (integral_nonneg fun r ↦ hg_nonneg j r))
        · simp [g, hj1, mul_nonneg hC_step_nn (integral_nonneg fun r ↦ hg_nonneg j r)]
      · have hgj : g j = 0 := by ext r; simp [g, hj0]
        have hgj1 : g (j + 1) = 0 := by ext r; simp [g, show ¬ j + 1 < n by omega]
        rw [hgj, hgj1]; exact ⟨integrableOn_zero, by simp⟩
    let R : ℝ := (((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
        (picardLipConst p K T * (T : ℝ) / ((β : ℝ) - a) ^ (p / q)) ^ n) * (1 + ‖u₀‖) ^ p
    have hR_nn : 0 ≤ R := by positivity
    have hnorm_le :
        processNorm P T p (fun t ω ↦ u_iter (m + 1) t ω - u_iter m t ω) ≤ R ^ (1 / p) := by
      refine processNorm_le_of_forall_integral_le P T hp0 (Real.rpow_nonneg hR_nn _) fun t ht ↦ ?_
      rw [← Real.rpow_mul hR_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hgm := iteratedIntegral_bound_mul_self hC_step_nn hg0 hg_step m (t : ℝ) ⟨t.2, ht⟩
      have hgm_le : ∫ ω, ‖u_iter (m + 1) t ω - u_iter m t ω‖ ^ p ∂P ≤ g m (t : ℝ) := by
        dsimp only [g]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self m)), Real.toNNReal_coe]
        have hw_m := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hw₀
          ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
        have hw_m1 := picardChainIter_mem_processSpace hW e T hp hf hB u₀ ψ hψ hα₀ hw₀
          ⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_self m)⟩
        have hdiff_m := hw_m1.sub hp1
          (hw_m.embed_hilbert (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))).le hp0)
        rw [isInProcessSpace_def] at hdiff_m
        have hg_int := integrable_norm_rpow_of_memLp hp0 (hdiff_m.2.1 t ht)
        have hhead : ∀ ω, X.embed hlast (w (Fin.last n) t ω) = u_iter (m + 1) t ω := fun ω ↦ by
          dsimp only [u_iter, w, w₀, ζ₀, n, ψ]
          rw [picardIter_succ_eq]
        have hpt : ∀ᵐ ω ∂P,
            ‖u_iter (m + 1) t ω - u_iter m t ω‖ ^ p ≤
              ‖w ⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_self m)⟩ t ω -
                X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))).le
                  (w ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ t ω)‖ ^ p := by
          cases m with
          | zero =>
            refine Eventually.of_forall fun ω ↦ ?_
            have h01 : ψ (0 : Fin (n + 1)) ≤ ψ (Fin.last n) :=
              (hψ (show (0 : Fin (n + 1)) < Fin.last n by rw [Fin.lt_def]; exact hn_pos)).le
            have h12 := X.embed_comp h01 hlast
            have h123 := congrArg (· u₀) (X.embed_comp hα₀ (h01.trans hlast))
            have htail : X.embed hlast (X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 0))).le
                (w ⟨0, Nat.lt_succ_of_lt (Nat.lt_succ_self 0)⟩ t ω)) = u_iter 0 t ω := by
              change X.embed hlast (X.embed _
                (picardChainIter ℱ P W e T f B u₀ ψ hψ hα₀ w₀ 0 t ω)) = _
              dsimp only [w₀, u_iter, ζ₀]
              rw [picardChainIter_zero, picardIter_zero]
              rw [← ContinuousLinearMap.comp_apply, h12, ← ContinuousLinearMap.comp_apply]
              exact h123
            rw [← hhead ω, ← htail, ← map_sub]
            exact Real.rpow_le_rpow (norm_nonneg _) (X.norm_embed_le hlast _) hp0.le
          | succ m' =>
            let φ : Fin (m' + 2) → Set.Icc a b := fun k ↦ ψ k.castSucc
            have hφ : StrictMono φ :=
              hψ.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
            let γ : Set.Icc a b := φ (Fin.last (m' + 1))
            have hγ : αStar < γ := hα₀.trans_lt
              (hψ (show (0 : Fin (n + 1)) < (Fin.last (m' + 1)).castSucc by rw [Fin.lt_def]; simp))
            have hγβ : γ ≤ β := (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (m' + 1)))).le.trans hlast
            have hφ0 : φ 0 = αStar := picardPartition_zero _ _
            let uφ : ℝ≥0 → Ω → X.space (φ 0) :=
              fun s ω' ↦ X.embed (le_of_eq hφ0.symm) (ζ₀ s ω')
            have huφ := hζ₀.embed_hilbert (le_of_eq hφ0.symm) hp0
            let χ := picardPartition hγ.le (m' + 1)
            have hχ := picardPartition_strictMono hγ (Nat.succ_pos m')
            have hχ0 : χ 0 = αStar := picardPartition_zero hγ.le (m' + 1)
            have hχ_last : χ (Fin.last (m' + 1)) = γ := picardPartition_last hγ.le (Nat.succ_pos m')
            filter_upwards [picardChainIter_castSucc_ae' hW e T hp hf hB u₀ ψ hψ hφ
                (fun _ ↦ rfl) hα₀ hw₀ huφ
                (fun _ _ ↦ Eventually.of_forall fun _ ↦ by
                  have h00 := X.embed_comp hα₀
                    (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans rfl))
                  exact (ContinuousLinearMap.comp_apply _ _ _).symm.trans (congrArg (· u₀) h00))
                (Fin.last (m' + 1)) ht,
              picardChainIter_last_ae_eq hW e T hp hf hB u₀ le_rfl hφ hχ hφ0 hχ0 rfl hχ_last hζ₀
                ht,
              picardIter_embed_ae hW e T hp hf hB u₀ le_rfl hγ hγβ (m' + 1) hζ₀ ht]
                with ω h1 h2 h3
            have htail : X.embed hlast
                (X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (m' + 1)))).le
                  (w ⟨m' + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m' + 1))⟩ t ω)) =
                u_iter (m' + 1) t ω := by
              have h1' : X.embed hlast
                  (X.embed (hψ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (m' + 1)))).le
                    (w ⟨m' + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (m' + 1))⟩ t ω)) =
                  X.embed hγβ (X.embed (le_of_eq rfl) (w (Fin.last (m' + 1)).castSucc t ω)) := by
                simp only [← ContinuousLinearMap.comp_apply, X.embed_comp]; rfl
              have h2' : X.embed hγβ
                  (picardChainIter ℱ P W e T f B u₀ φ hφ
                    (hα₀.trans (le_of_eq ((congrArg ψ Fin.castSucc_zero).symm.trans rfl)))
                    uφ (Fin.last (m' + 1)) t ω) =
                  X.embed hγβ (X.embed (le_of_eq rfl)
                    (picardChainIter ℱ P W e T f B u₀ φ hφ (le_rfl.trans (le_of_eq hφ0.symm))
                      uφ (Fin.last (m' + 1)) t ω)) := by
                rw [X.embed_refl, ContinuousLinearMap.id_apply]
              have h3' : X.embed hγβ
                  (X.embed (le_of_eq hχ_last)
                    (picardChainIter ℱ P W e T f B u₀ χ hχ (le_rfl.trans (le_of_eq hχ0.symm))
                      (fun s ω' ↦ X.embed (le_of_eq hχ0.symm) (ζ₀ s ω'))
                      (Fin.last (m' + 1)) t ω)) =
                  X.embed hγβ (picardIter ℱ P W e T f B u₀ le_rfl hγ (m' + 1) ζ₀ t ω) := by
                congr 1; exact (picardIter_succ_eq ℱ P W e T f B u₀ le_rfl hγ m' ζ₀ t ω).symm
              rw [h1', h1, h2', h2, h3', h3]
            rw [← hhead ω, ← htail, ← map_sub]
            exact Real.rpow_le_rpow (norm_nonneg _) (X.norm_embed_le hlast _) hp0.le
        exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) hg_int hpt
      have hgm' := hgm_le.trans hgm
      have hrearr : M * C_step ^ m * (t : ℝ) ^ (m + 1) / ((n.factorial : ℕ) : ℝ) =
          (((n : ℝ) ^ ((n : ℝ) * p / q) / (n.factorial : ℝ)) *
            (picardLipConst p K T * (t : ℝ) / ((β : ℝ) - a) ^ (p / q)) ^ n) * (1 + ‖u₀‖) ^ p := by
        have hpow1 : M * C_step ^ m = C_step ^ n * (1 + ‖u₀‖) ^ p := by
          dsimp only [M, n]; rw [pow_succ']; ring
        have hpow2 : C_step ^ n * (t : ℝ) ^ n = (n : ℝ) ^ ((n : ℝ) * p / q) *
            (picardLipConst p K T * (t : ℝ) / ((β : ℝ) - a) ^ (p / q)) ^ n := by
          have hstep_rew :
              picardLipConst p K T / (((β : ℝ) - a) / (n : ℝ)) ^ (p / q) * (t : ℝ) =
                (n : ℝ) ^ (p / q) *
                  (picardLipConst p K T * (t : ℝ) / ((β : ℝ) - a) ^ (p / q)) := by
            rw [Real.div_rpow hε_pos.le hn_real_pos.le, div_div_eq_mul_div]; ring
          dsimp only [C_step]
          rw [← mul_pow, hstep_rew, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (p / q)) n,
            ← Real.rpow_mul hn_real_pos.le]
          congr 2; ring
        rw [hpow1, show m + 1 = n from rfl]
        calc (C_step ^ n * (1 + ‖u₀‖) ^ p) * (t : ℝ) ^ n / ((n.factorial : ℕ) : ℝ)
            = (C_step ^ n * (t : ℝ) ^ n) * (1 + ‖u₀‖) ^ p / ((n.factorial : ℕ) : ℝ) := by ring
          _ = _ := by rw [hpow2]; ring
      rw [hrearr] at hgm'; refine hgm'.trans ?_; dsimp only [R]
      have ht_le : picardLipConst p K T * (t : ℝ) / ((β : ℝ) - a) ^ (p / q) ≤
          picardLipConst p K T * (T : ℝ) / ((β : ℝ) - a) ^ (p / q) := by gcongr
      have hpow_t := pow_le_pow_left₀ (by positivity) ht_le n
      gcongr
    exact processNorm_le_ovsyannikovTerm_mul hp0 (mul_nonneg hLK_nn T.2) hε_pos.le (by positivity) n
      ((Real.rpow_le_rpow (processNorm_nonneg _ _ _ _) hnorm_le hp0.le).trans_eq (by
        rw [← Real.rpow_mul hR_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]; dsimp only [R]; rfl))
  have hsum_iter : ∀ N : ℕ, processNorm P T p (u_iter N) ≤
      (∑ k ∈ Finset.range (N + 1), ovsyannikovTerm p
        ((picardLipConst p K T * (T : ℝ)) ^ (1 / p)) ((β : ℝ) - a) (1 / q) k) * (1 + ‖u₀‖) := by
    intro N; induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, ovsyannikovTerm_zero, one_mul,
        u_iter, picardIter_zero]
      refine processNorm_le_of_forall_integral_le P T hp0 (by positivity) fun t _ ↦ ?_
      simp only [ζ₀, integral_const, probReal_univ, one_smul]
      exact Real.rpow_le_rpow (norm_nonneg _) ((X.norm_embed_le _ u₀).trans (by linarith)) hp0.le
    | succ N ih =>
      have hsplit : u_iter (N + 1) =
          fun t ω ↦ u_iter N t ω + (u_iter (N + 1) t ω - u_iter N t ω) := by ext t ω; abel
      rw [hsplit, Finset.sum_range_succ, add_mul]
      have hadd := processNorm_add_le hp1 (hu_iter N) ((hu_iter (N + 1)).sub hp1 (hu_iter N))
      have hst := add_le_add ih (hstep_norm N)
      have hfinal := hadd.trans hst
      exact hfinal.trans_eq (by ring)
  have hsumb := summable_ovsyannikovTerm_of_nonneg ht_nn hp0 hε_pos (one_div_nonneg.mpr hq.le)
    (one_div_lt_one_div_of_lt hp0 hpq)
  have hlim_iter := tendsto_processNorm_of_sub_tendsto hp1 hu_iter hξ_β
    (tendsto_picardIter_const_picardLimitProcess hW e T hf hB hab u₀ hp hpq hβ)
  rw [ovsyannikovSeries_def]
  exact le_of_tendsto' hlim_iter fun N ↦ (hsum_iter N).trans (mul_le_mul_of_nonneg_right
    (hsumb.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ ovsyannikovTerm_nonneg ht_nn hε_pos k)
    (by positivity))

include hW hf hB hf0 hB0 in
/-- Power-`p` a priori bound on `picardLimitProcess` at gap `β - a`: since `1 ≤ 1 + ‖u₀‖` and
`1 ≤ p`, `picardLimitProcess_norm_le` implies the bound with `(1 + ‖u₀‖) ^ p`. -/
theorem picardLimitProcess_norm_le_rpow (hp : 2 ≤ p) (hpq : p < q)
    {β : Set.Icc a b} (hβ : a < (β : ℝ)) :
    processNorm P T p (picardLimitProcess ℱ P W e T p f B hab u₀ hβ) ≤
      ovsyannikovSeries p
        ((picardLipConst p (max (max Lf Mf) (max LB MB)) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - a) (1 / q) * (1 + ‖u₀‖) ^ p := by
  have hp1 : 1 ≤ p := by linarith
  have hpow : (1 + ‖u₀‖) ≤ (1 + ‖u₀‖) ^ p := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u₀]) hp1
  rw [ovsyannikovSeries_def]
  exact (picardLimitProcess_norm_le hW e T hf hB hf0 hB0 hab u₀ hp hpq hβ).trans
    (mul_le_mul_of_nonneg_left hpow (tsum_nonneg fun k ↦ ovsyannikovTerm_nonneg
      (Real.rpow_nonneg (mul_nonneg (picardLipConst_nonneg hp1
        (le_trans hf.L_pos.le ((le_max_left Lf Mf).trans (le_max_left _ _))) T.2) T.2) _)
      (sub_pos.mpr hβ) k))

include hW hf hB hf0 hB0 in
/-- Power-`p` a priori bound on `picardLimitProcess` at gap `β - α`: for any `α < β` in `[a, b]`
and `2 ≤ p < q`, `β - α ≤ β - a` implies monotonicity of `ovsyannikovSeries`, yielding the bound
with `β - α` and `(1 + ‖u₀‖) ^ p`. -/
theorem picardLimitProcess_norm_le_rpow_of_lt (hp : 2 ≤ p) (hpq : p < q)
    {α β : Set.Icc a b} (hαβ : α < β) :
    processNorm P T p
        (picardLimitProcess ℱ P W e T p f B hab u₀ (lt_of_le_of_lt α.2.1 hαβ)) ≤
      ovsyannikovSeries p
        ((picardLipConst p (max (max Lf Mf) (max LB MB)) T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - (α : ℝ)) (1 / q) * (1 + ‖u₀‖) ^ p := by
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ 1 ≤ p := ⟨by linarith, by linarith⟩
  have hq : 0 < q := hp0.trans hpq
  let K : ℝ := max (max Lf Mf) (max LB MB)
  have hK_nn : 0 ≤ K := le_trans hf.L_pos.le ((le_max_left Lf Mf).trans (le_max_left _ _))
  have ht_nn : 0 ≤ (picardLipConst p K T * (T : ℝ)) ^ (1 / p) :=
    Real.rpow_nonneg (mul_nonneg (picardLipConst_nonneg hp1 hK_nn T.2) T.2) _
  have hβα_pos : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hβa_pos : 0 < (β : ℝ) - a := sub_pos.mpr (lt_of_le_of_lt α.2.1 hαβ)
  have hgap_le : (β : ℝ) - (α : ℝ) ≤ (β : ℝ) - a := sub_le_sub_left α.2.1 (β : ℝ)
  have hterm_le : ∀ k : ℕ,
      ovsyannikovTerm p ((picardLipConst p K T * (T : ℝ)) ^ (1 / p)) ((β : ℝ) - a) (1 / q) k ≤
        ovsyannikovTerm p ((picardLipConst p K T * (T : ℝ)) ^ (1 / p))
          ((β : ℝ) - (α : ℝ)) (1 / q) k := fun k ↦ by
    simp only [ovsyannikovTerm_def]
    gcongr
  have hsumb₁ := summable_ovsyannikovTerm_of_nonneg ht_nn hp0 hβa_pos (one_div_nonneg.mpr hq.le)
    (one_div_lt_one_div_of_lt hp0 hpq)
  have hsumb₂ := summable_ovsyannikovTerm_of_nonneg ht_nn hp0 hβα_pos (one_div_nonneg.mpr hq.le)
    (one_div_lt_one_div_of_lt hp0 hpq)
  have hser_le : ovsyannikovSeries p ((picardLipConst p K T * (T : ℝ)) ^ (1 / p))
      ((β : ℝ) - a) (1 / q) ≤
      ovsyannikovSeries p ((picardLipConst p K T * (T : ℝ)) ^ (1 / p))
        ((β : ℝ) - (α : ℝ)) (1 / q) := by
    rw [ovsyannikovSeries_def, ovsyannikovSeries_def]
    exact Summable.tsum_le_tsum hterm_le hsumb₁ hsumb₂
  exact (picardLimitProcess_norm_le_rpow hW e T hf hB hf0 hB0 hab u₀ hp hpq
    (lt_of_le_of_lt α.2.1 hαβ)).trans (mul_le_mul_of_nonneg_right hser_le (by positivity))

end Bounds

end Papers.arxiv_2107_11875

end
