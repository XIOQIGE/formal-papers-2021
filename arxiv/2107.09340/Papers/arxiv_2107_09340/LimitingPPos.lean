module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2107_09340.LipschitzBridge

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Papers.arxiv_2107_09340.FrechetPPos
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Limiting and Singular Subdifferentials and Nowhere Lipschitzness of $q_{s,p}$ for $p \in (0, 1)$

Complete formalization of §4.2 ("The case $p \in (0, 1)$: Limiting subdifferential") of
Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting functionals
on Lebesgue spaces* (`SubdifferentialsSparsity.tex`,
`arXiv:2107.09340v1`, lines 1960–2133), on general finite measure spaces, invoking `[NeZero μ]` and
`[IsAtomless μ]` solely for the nowhere SNEC / nowhere local Lipschitzness results and the explicit
emptiness witness where positive-measure sets are split, together with dual-space characterizations
and hypothesis-sharpness witnesses.

## Main declarations

- `lpLimitingSubdiff_sparsityFunctional`, `lpLimitingSubdiff_sparsityFunctional_eq`,
  `mem_mordukhovichSubdiffReal_sparsityFunctional_iff`,
  `lpLimitingSubdiff_sparsityFunctional_eq_empty_of_not_memLp`,
  `nonempty_lpLimitingSubdiff_sparsityFunctional_iff`,
  `exists_lpLimitingSubdiff_sparsityFunctional_eq_empty`.
- `lpSingularSubdiff_sparsityFunctional`,
  `mem_singularSubdiffReal_sparsityFunctional_iff`,
  `zero_mem_lpSingularSubdiff_sparsityFunctional`,
  `nonempty_lpSingularSubdiff_sparsityFunctional`.
- `not_isLpSNECAt_sparsityFunctional`, `not_isLocallyLipschitzAt_sparsityFunctional`.
- `isLocallyLipschitzAt_sparsityFunctional_dirac_of_ne_zero`,
  `isLocallyLipschitzAt_sparsityFunctional_zero_measure`.

## Source correspondence

- Theorem 4.6:
  `lpLimitingSubdiff_sparsityFunctional`, `lpLimitingSubdiff_sparsityFunctional_eq`,
  `mem_mordukhovichSubdiffReal_sparsityFunctional_iff`.
- Theorem 4.7:
  `lpSingularSubdiff_sparsityFunctional`, `mem_singularSubdiffReal_sparsityFunctional_iff`.
- Remark on emptiness of $\partial q_{s,p}$ versus nonemptiness of $\partial^\infty q_{s,p}$
  (`SubdifferentialsSparsity.tex`, lines 2075–2079):
  `lpLimitingSubdiff_sparsityFunctional_eq_empty_of_not_memLp`,
  `nonempty_lpLimitingSubdiff_sparsityFunctional_iff`,
  `exists_lpLimitingSubdiff_sparsityFunctional_eq_empty`,
  `zero_mem_lpSingularSubdiff_sparsityFunctional`,
  `nonempty_lpSingularSubdiff_sparsityFunctional`.
- Corollary 4.8:
  `not_isLpSNECAt_sparsityFunctional`, `not_isLocallyLipschitzAt_sparsityFunctional`,
  `isLocallyLipschitzAt_sparsityFunctional_dirac_of_ne_zero`,
  `isLocallyLipschitzAt_sparsityFunctional_zero_measure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise, Truncation, and Atomless Exhaustion Helpers -/

section Helpers

private lemma continuousAt_mul_abs_rpow_mul {p y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ p * |t| ^ (p - 2) * t) y :=
  (continuousAt_const.mul
    (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.2 hy)))).mul continuousAt_id

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma norm_lp_le_of_ae_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    {r : ℝ≥0∞} {f : Lp ℝ r μ} {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖f‖ ≤ C * μ.real Set.univ ^ (1 / r.toReal) := by
  calc ‖f‖ ≤ ‖Lp.const r μ C‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hae, Lp.coeFn_const r μ C] with x hx hc
        rw [hc, Function.const_apply, Real.norm_of_nonneg hC]
        exact hx
    _ ≤ ‖C‖ * μ.real Set.univ ^ (1 / r.toReal) := Lp.norm_const_le _ _ _
    _ = C * μ.real Set.univ ^ (1 / r.toReal) := by rw [Real.norm_of_nonneg hC]

omit [MeasurableSpace Ω] in
private lemma norm_indicator_deriv_le {u : Ω → ℝ} {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ : 0 < δ) {E : Set Ω} (hE_lb : ∀ x ∈ E, δ ≤ |u x|) (x : Ω) :
    ‖E.indicator (fun y ↦ p * |u y| ^ (p - 2) * u y) x‖ ≤ p * δ ^ (p - 1) := by
  by_cases hxE : x ∈ E
  · rw [Set.indicator_of_mem hxE, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
      ← Real.rpow_add_one (hδ.trans_le (hE_lb x hxE)).ne', show p - 2 + 1 = p - 1 by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ (hE_lb x hxE) (sub_nonpos.2 hp1.le)) hp0.le
  · rw [Set.indicator_of_notMem hxE, norm_zero]
    positivity

private lemma memLp_indicator_deriv_of_ge {μ : Measure Ω} [IsFiniteMeasure μ] (r : ℝ≥0∞)
    {u : Ω → ℝ} (hu_m : Measurable u) {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    {E : Set Ω} (hE_m : MeasurableSet E) (hE_lb : ∀ x ∈ E, δ ≤ |u x|) :
    MemLp (E.indicator (fun y ↦ p * |u y| ^ (p - 2) * u y)) r μ := by
  have hm : Measurable (E.indicator (fun y ↦ p * |u y| ^ (p - 2) * u y)) :=
    ((measurable_const.mul ((continuous_abs.measurable.comp hu_m).pow_const (p - 2))).mul
      hu_m).indicator hE_m
  exact MemLp.of_bound hm.aestronglyMeasurable (p * δ ^ (p - 1))
    (Eventually.of_forall (norm_indicator_deriv_le hp0 hp1 hδ hE_lb))

private lemma tendsto_smul_indicator_deriv_zero {μ : Measure Ω} [IsFiniteMeasure μ] (r : ℝ≥0∞)
    [Fact (1 ≤ r)] {u : Ω → ℝ} (hu_m : Measurable u) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {E : ℕ → Set Ω} (hE_m : ∀ k, MeasurableSet (E k))
    (hE_lb : ∀ k, ∀ x ∈ E k, ((k : ℝ) + 1)⁻¹ ≤ |u x|) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ •
      (memLp_indicator_deriv_of_ge (μ := μ) r hu_m hp0 hp1
        (inv_pos.2 (by positivity)) (hE_m k) (hE_lb k)).toLp _)
      atTop (𝓝 (0 : Lp ℝ r μ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := p * μ.real Set.univ ^ (1 / r.toReal)
  have ht_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hrpow_lim : Tendsto (fun k : ℕ ↦ C * (((k : ℝ) + 1)⁻¹) ^ p) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ C * |t| ^ p) 0 :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)).continuousAt
    have h0 := hc.tendsto.comp ht_lim
    rw [Function.comp_def, abs_zero, Real.zero_rpow hp0.ne', mul_zero] at h0
    exact h0.congr fun k ↦ by
      rw [abs_of_pos (inv_pos.2 (by positivity))]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrpow_lim
  let tk : ℝ := ((k : ℝ) + 1)⁻¹
  have htk_pos : 0 < tk := inv_pos.2 (by positivity)
  let hm := memLp_indicator_deriv_of_ge (μ := μ) r hu_m hp0 hp1 htk_pos (hE_m k) (hE_lb k)
  change ‖tk • hm.toLp _‖ ≤ C * tk ^ p
  rw [norm_smul, Real.norm_of_nonneg htk_pos.le]
  have hnorm_le : ‖hm.toLp _‖ ≤ (p * tk ^ (p - 1)) * μ.real Set.univ ^ (1 / r.toReal) := by
    refine norm_lp_le_of_ae_bound (by positivity) ?_
    filter_upwards [MemLp.coeFn_toLp hm] with x hx
    rw [hx]
    exact norm_indicator_deriv_le hp0 hp1 htk_pos (hE_lb k) x
  calc tk * ‖hm.toLp _‖
      ≤ tk * ((p * tk ^ (p - 1)) * μ.real Set.univ ^ (1 / r.toReal)) :=
        mul_le_mul_of_nonneg_left hnorm_le htk_pos.le
    _ = C * (tk ^ (p - 1) * tk) := by dsimp [C]; ring
    _ = C * tk ^ p := by rw [← Real.rpow_add_one htk_pos.ne', sub_add_cancel]

private lemma exists_atomless_null_measure_seq {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    {E : Set Ω} (hE_m : MeasurableSet E) (hE_pos : 0 < μ E) :
    ∃ B : ℕ → Set Ω, (∀ k, MeasurableSet (B k)) ∧
      (∀ k, 0 < μ.real (B k)) ∧ Tendsto (fun k ↦ μ (B k)) atTop (𝓝 0) := by
  have hm_le : ∀ k : ℕ, μ E / ((k : ℝ≥0∞) + 1) ≤ μ E := fun k ↦
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le (by simp))
  choose B hB_m _ hB_meas using fun k ↦ IsAtomless.exists_subset_measure_eq hE_m (hm_le k)
  have hreal_lim : Tendsto (fun k ↦ μ.real (B k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ μ.real E * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (μ.real E)
    refine h1.congr fun k ↦ ?_
    rw [measureReal_def, measureReal_def, hB_meas k, ENNReal.toReal_div,
      ENNReal.toReal_add (ENNReal.natCast_ne_top k) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one, div_eq_mul_inv]
  refine ⟨B, hB_m, fun k ↦ ?_, ?_⟩
  · have hk_ne : ((k : ℝ≥0∞) + 1) ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, by simp⟩
    rw [measureReal_def, hB_meas k]
    exact ENNReal.toReal_pos (ENNReal.div_pos hE_pos.ne' hk_ne).ne'
      ((hm_le k).trans_lt (measure_lt_top μ E)).ne
  · have hof : Tendsto (fun k ↦ ENNReal.ofReal (μ.real (B k))) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_lim
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    exact hof.congr fun k ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

private lemma tendsto_norm_indicator_lp_zero {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ∞) (h : Lp ℝ s μ) {B : ℕ → Set Ω} (hB_m : ∀ k, MeasurableSet (B k))
    (hB_lim : Tendsto (fun k ↦ μ (B k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖((Lp.memLp h).indicator (hB_m k).nullMeasurableSet).toLp _‖)
      atTop (𝓝 0) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hint : Integrable (fun x ↦ ‖h x‖ ^ s.toReal) μ :=
    (Lp.memLp h).integrable_norm_rpow hs0 hs_top
  have hint_zero : Tendsto (fun k ↦ ∫ x in B k, ‖h x‖ ^ s.toReal ∂μ) atTop (𝓝 0) :=
    hint.tendsto_setIntegral_nhds_zero hB_lim
  have hcont : Continuous (fun y : ℝ ↦ y ^ (s.toReal)⁻¹) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hs_pos.le)
  have hrpow := (hcont.tendsto 0).comp hint_zero
  rw [Real.zero_rpow (inv_ne_zero hs_pos.ne')] at hrpow
  refine hrpow.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  let hk : Lp ℝ s μ := ((Lp.memLp h).indicator (hB_m k).nullMeasurableSet).toLp _
  have hpow : ‖hk‖ ^ s.toReal = ∫ x in B k, ‖h x‖ ^ s.toReal ∂μ := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hs0 hs_top hk, ← integral_indicator (hB_m k)]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp h).indicator (hB_m k).nullMeasurableSet)]
      with x hx
    change ‖hk x‖ ^ s.toReal = (B k).indicator (fun y ↦ ‖h y‖ ^ s.toReal) x
    rw [hx]
    by_cases hxB : x ∈ B k <;> simp [hxB, Real.zero_rpow hs_pos.ne']
  change (∫ x in B k, ‖h x‖ ^ s.toReal ∂μ) ^ (s.toReal)⁻¹ = ‖hk‖
  rw [← hpow, Real.rpow_rpow_inv (norm_nonneg _) hs_pos.ne']

end Helpers

/-! ### 2. Limiting and Singular Subdifferentials of $q_{s,p}$ for $1 < s < \infty$ -/

section LimitingAndSingular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space with $1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$,
the limiting subdifferential $\partial q_{s,p}(\bar u)$ coincides with the Fréchet subdifferential
$\widehat{\partial} q_{s,p}(\bar u)$ at every $\bar u \in L^s(\mu)$. -/
theorem lpLimitingSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar =
      lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar := by
  refine Subset.antisymm ?_
    (lpFrechetSubdiff_subset_lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar)
  rw [lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar]
  intro η hη
  obtain ⟨uSeq, ηSeq, hu_lim, -, hweak, hmem⟩ := mem_lpLimitingSubdiff_iff.1 hη
  obtain ⟨φ, hφ_mono, hae_conv⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
  have hweak_sub : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) := hweak.comp hφ_mono.tendsto_atTop
  have hfrechet : ∀ k, ∀ᵐ x ∂μ, uSeq (φ k) x ≠ 0 →
      ηSeq (φ k) x = p * |uSeq (φ k) x| ^ (p - 2) * uSeq (φ k) x := fun k ↦
    ae_eq_mul_rpow_of_mem_lpFrechetSubdiff hs_top hp0 hp1 (hmem (φ k))
  let u_mk := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_mk : uBar =ᵐ[μ] u_mk := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  let A : Set Ω := {x | u_mk x ≠ 0}
  have hA_m : MeasurableSet A :=
    ((Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
      (measurableSet_singleton 0)).compl
  have hae_lim : ∀ᵐ x ∂μ, x ∈ A →
      Tendsto (fun k ↦ ηSeq (φ k) x) atTop (𝓝 (p * |uBar x| ^ (p - 2) * uBar x)) := by
    filter_upwards [hae_conv, ae_all_iff.2 hfrechet, hu_mk] with x hx_conv hx_eq hux hxA
    have hne : uBar x ≠ 0 := hux.symm ▸ hxA
    have hev_ne : ∀ᶠ k in atTop, uSeq (φ k) x ≠ 0 :=
      hx_conv.eventually (isOpen_compl_singleton.mem_nhds hne)
    have hlim_rhs : Tendsto (fun k ↦ p * |uSeq (φ k) x| ^ (p - 2) * uSeq (φ k) x) atTop
        (𝓝 (p * |uBar x| ^ (p - 2) * uBar x)) :=
      (continuousAt_mul_abs_rpow_mul hne).tendsto.comp hx_conv
    exact hlim_rhs.congr' (hev_ne.mono fun k hk ↦ (hx_eq k hk).symm)
  have hae_on_A := ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto hs hs_top hA_m hweak_sub hae_lim
  filter_upwards [hae_on_A, hu_mk] with x hx hux hne
  exact hx (by change u_mk x ≠ 0; rwa [← hux])

/-- Explicit pointwise description of the limiting subdifferential $\partial q_{s,p}(\bar u)$ on a
finite measure space for $1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$. -/
theorem lpLimitingSubdiff_sparsityFunctional_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar =
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = p * |uBar x| ^ (p - 2) * uBar x} := by
  rw [lpLimitingSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar,
    lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar]

/-- Dual-space characterization of `VariationalAnalysis.mordukhovichSubdiffReal` for
`sparsityFunctional μ p` on `Lp ℝ s μ` ($1 < s < \infty$, Hölder conjugate $r$, $0 < p < 1$). -/
theorem mem_mordukhovichSubdiffReal_sparsityFunctional_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {uBar : Lp ℝ s μ} {ξ : StrongDual ℝ (Lp ℝ s μ)} :
    ξ ∈ VariationalAnalysis.mordukhovichSubdiffReal (sparsityFunctional μ p) uBar ↔
      ∀ᵐ x ∂μ, uBar x ≠ 0 →
        (lpDualEquiv μ r s hs_top).symm ξ x = p * |uBar x| ^ (p - 2) * uBar x := by
  let η : Lp ℝ r μ := (lpDualEquiv μ r s hs_top).symm ξ
  have hξ : Lp.toDual ℝ μ r s η = ξ := toDual_lpDualEquiv_symm μ r s hs_top ξ
  have hlsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt (sparsityFunctional μ p) u :=
    Eventually.of_forall fun u ↦
      (lowerSemicontinuous_sparsityFunctional hs_top hp0.le hp1.le).lowerSemicontinuousAt u
  conv_lhs => rw [← hξ]
  rw [← mem_lpLimitingSubdiff_iff_toDual_mem_mordukhovichSubdiffReal hs hs_top hlsc,
    lpLimitingSubdiff_sparsityFunctional_eq hs hs_top hp0 hp1 uBar]
  rfl

/-- If $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \notin L^r(\mu)$, then the limiting subdifferential
$\partial q_{s,p}(\bar u)$ is empty ($1 < s < \infty$, $r$ Hölder conjugate to $s$, $0 < p < 1$). -/
theorem lpLimitingSubdiff_sparsityFunctional_eq_empty_of_not_memLp {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ}
    (hnot : ¬ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ) :
    lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar = ∅ := by
  rw [lpLimitingSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar,
    lpFrechetSubdiff_sparsityFunctional_eq_empty_of_not_memLp hs hs_top hp0 hp1 hnot]

/-- On a finite measure space with $1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$,
$\partial q_{s,p}(\bar u)$ is nonempty if and only if
$|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$. -/
theorem nonempty_lpLimitingSubdiff_sparsityFunctional_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    (lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar).Nonempty ↔
      MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ := by
  rw [lpLimitingSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ ?_, fun hmem ↦
    ⟨_, derivFun_mem_lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 hmem⟩⟩
  rw [lpFrechetSubdiff_sparsityFunctional_eq_empty_of_not_memLp hs hs_top hp0 hp1 hnot] at hne
  exact Set.not_nonempty_empty hne

/-- Full characterization of the singular subdifferential $\partial^\infty q_{s,p}(\bar u)$ on a
finite measure space for $1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$: it
consists precisely of those $\eta \in L^r(\mu)$ vanishing a.e. on $\{\bar u \neq 0\}$. -/
theorem lpSingularSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    lpSingularSubdiff μ r (sparsityFunctional μ p) uBar =
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0} := by
  refine Subset.antisymm ?_ ?_
  · intro η hη
    obtain ⟨uSeq, t, ηSeq, -, ht0, hu_lim, -, hweak, hmem⟩ := mem_lpSingularSubdiff_iff.1 hη
    obtain ⟨φ, hφ_mono, hae_conv⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
    have ht_sub : Tendsto (fun k ↦ t (φ k)) atTop (𝓝 0) := ht0.comp hφ_mono.tendsto_atTop
    have hweak_sub : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t (φ k) • ηSeq (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) := hweak.comp hφ_mono.tendsto_atTop
    have hfrechet : ∀ k, ∀ᵐ x ∂μ, uSeq (φ k) x ≠ 0 →
        ηSeq (φ k) x = p * |uSeq (φ k) x| ^ (p - 2) * uSeq (φ k) x := fun k ↦
      ae_eq_mul_rpow_of_mem_lpFrechetSubdiff hs_top hp0 hp1 (hmem (φ k))
    have hsmul_coe : ∀ k, ((t (φ k) • ηSeq (φ k) : Lp ℝ r μ) : Ω → ℝ) =ᵐ[μ]
        fun x ↦ t (φ k) * ηSeq (φ k) x := fun k ↦ Lp.coeFn_smul (t (φ k)) (ηSeq (φ k))
    let u_mk := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu_mk : uBar =ᵐ[μ] u_mk := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    let A : Set Ω := {x | u_mk x ≠ 0}
    have hA_m : MeasurableSet A :=
      ((Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
        (measurableSet_singleton 0)).compl
    have hae_zero : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun k ↦ (t (φ k) • ηSeq (φ k)) x) atTop (𝓝 0) := by
      filter_upwards [hae_conv, ae_all_iff.2 hfrechet, ae_all_iff.2 hsmul_coe, hu_mk]
        with x hx_conv hx_eq hx_smul hux hxA
      have hne : uBar x ≠ 0 := hux.symm ▸ hxA
      have hev_ne : ∀ᶠ k in atTop, uSeq (φ k) x ≠ 0 :=
        hx_conv.eventually (isOpen_compl_singleton.mem_nhds hne)
      have hlim_prod : Tendsto
          (fun k ↦ t (φ k) * (p * |uSeq (φ k) x| ^ (p - 2) * uSeq (φ k) x)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          ht_sub.mul ((continuousAt_mul_abs_rpow_mul hne).tendsto.comp hx_conv)
      refine hlim_prod.congr' (hev_ne.mono fun k hk ↦ ?_)
      dsimp only
      rw [hx_smul k, hx_eq k hk]
    have hae_on_A := ae_eq_zero_of_tendsto_toWeakSpace_of_ae_tendsto_zero hs hs_top hA_m
      hweak_sub hae_zero
    filter_upwards [hae_on_A, hu_mk] with x hx hux hne
    exact hx (by change u_mk x ≠ 0; rwa [← hux])
  · intro η hη_zero
    rw [mem_lpSingularSubdiff_iff]
    let u_mk := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu_mk : uBar =ᵐ[μ] u_mk := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hu_m : Measurable u_mk := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.2 (by positivity)
    have ht0 : Tendsto t atTop (𝓝 0) := by
      simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let ΩSeq : ℕ → Set Ω := fun k ↦ {x | t k ≤ |u_mk x|}
    have hΩ_m : ∀ k, MeasurableSet (ΩSeq k) := fun k ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
    let hu_ind : ∀ k, MemLp ((ΩSeq k).indicator uBar) s μ := fun k ↦
      (Lp.memLp uBar).indicator (hΩ_m k).nullMeasurableSet
    let uSeq : ℕ → Lp ℝ s μ := fun k ↦ (hu_ind k).toLp _
    have hmeas_diff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ ΩSeq k)) atTop (𝓝 0) := by
      refine (tendsto_measure_ne_zero_sdiff_abs_ge uBar ht0).congr fun k ↦ measure_congr ?_
      filter_upwards [hu_mk] with x hux
      simp [ΩSeq, hux]
    have hu_lim : Tendsto uSeq atTop (𝓝 uBar) :=
      tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero hs_top hΩ_m
        (fun k ↦ MemLp.coeFn_toLp (hu_ind k)) hmeas_diff
    have hq_lim : Tendsto (fun k ↦ sparsityFunctional μ p (uSeq k)) atTop
        (𝓝 (sparsityFunctional μ p uBar)) :=
      ((continuous_sparsityFunctional hs_top hp0 hp1.le).tendsto uBar).comp hu_lim
    have hΩ_lb : ∀ k, ∀ x ∈ ΩSeq k, ((k : ℝ) + 1)⁻¹ ≤ |u_mk x| := fun _ _ hx ↦ hx
    let ζ : ℕ → Lp ℝ r μ := fun k ↦
      (memLp_indicator_deriv_of_ge r hu_m hp0 hp1 (ht_pos k) (hΩ_m k) (hΩ_lb k)).toLp _
    let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ ζ k + ((k : ℝ) + 1) • η
    have hsmul_eq : ∀ k, t k • ηSeq k = t k • ζ k + η := fun k ↦ by
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      dsimp [ηSeq, t]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    have hstrong : Tendsto (fun k ↦ t k • ηSeq k) atTop (𝓝 η) := by
      have hζ_lim : Tendsto (fun k ↦ t k • ζ k) atTop (𝓝 0) :=
        tendsto_smul_indicator_deriv_zero r hu_m hp0 hp1 hΩ_m hΩ_lb
      have hadd := hζ_lim.add (tendsto_const_nhds (x := η))
      rw [zero_add] at hadd
      exact hadd.congr fun k ↦ (hsmul_eq k).symm
    have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)) :=
      ((toWeakSpaceCLM ℝ (Lp ℝ r μ)).continuous.tendsto η).comp hstrong
    refine ⟨uSeq, t, ηSeq, ht_pos, ht0, hu_lim, hq_lim, hweak, fun k ↦ ?_⟩
    rw [lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 (uSeq k), mem_ofPred_eq]
    filter_upwards [MemLp.coeFn_toLp (hu_ind k), Lp.coeFn_add (ζ k) (((k : ℝ) + 1) • η),
      Lp.coeFn_smul ((k : ℝ) + 1) η,
      MemLp.coeFn_toLp (memLp_indicator_deriv_of_ge (μ := μ) r hu_m hp0 hp1 (ht_pos k)
        (hΩ_m k) (hΩ_lb k)),
      hu_mk, hη_zero] with x hu_x hadd_x hsmul_x hζ_x hux hηx hne
    have hxΩ : x ∈ ΩSeq k := by
      by_contra hxnot
      exact hne (by rw [hu_x, Set.indicator_of_notMem hxnot])
    have hu_eq : uSeq k x = uBar x := by rw [hu_x, Set.indicator_of_mem hxΩ]
    have huBar_ne : uBar x ≠ 0 := hu_eq ▸ hne
    change ηSeq k x = _
    rw [hadd_x, Pi.add_apply, hsmul_x, Pi.smul_apply, smul_eq_mul, hηx huBar_ne, mul_zero,
      add_zero, hζ_x, Set.indicator_of_mem hxΩ, hu_eq, hux]

/-- Dual-space characterization of `VariationalAnalysis.singularSubdiffReal` for
`sparsityFunctional μ p` on `Lp ℝ s μ` ($1 < s < \infty$, Hölder conjugate $r$, $0 < p < 1$). -/
theorem mem_singularSubdiffReal_sparsityFunctional_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {uBar : Lp ℝ s μ} {ξ : StrongDual ℝ (Lp ℝ s μ)} :
    ξ ∈ VariationalAnalysis.singularSubdiffReal (sparsityFunctional μ p) uBar ↔
      ∀ᵐ x ∂μ, uBar x ≠ 0 → (lpDualEquiv μ r s hs_top).symm ξ x = 0 := by
  let η : Lp ℝ r μ := (lpDualEquiv μ r s hs_top).symm ξ
  have hξ : Lp.toDual ℝ μ r s η = ξ := toDual_lpDualEquiv_symm μ r s hs_top ξ
  have hlsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt (sparsityFunctional μ p) u :=
    Eventually.of_forall fun u ↦
      (lowerSemicontinuous_sparsityFunctional hs_top hp0.le hp1.le).lowerSemicontinuousAt u
  conv_lhs => rw [← hξ]
  rw [← mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal hs hs_top hlsc,
    lpSingularSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar]
  rfl

/-- On a finite measure space with $1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$,
$0 \in \partial^\infty q_{s,p}(\bar u)$ holds at every $\bar u \in L^s(\mu)$. -/
theorem zero_mem_lpSingularSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    (0 : Lp ℝ r μ) ∈ lpSingularSubdiff μ r (sparsityFunctional μ p) uBar := by
  rw [lpSingularSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar]
  exact (Lp.coeFn_zero ℝ r μ).mono fun _ hx ↦ Function.const _ hx

/-- In contrast to the limiting subdifferential $\partial q_{s,p}(\bar u)$, the singular
subdifferential $\partial^\infty q_{s,p}(\bar u)$ is never empty ($1 < s < \infty$, $r$ Hölder
conjugate to $s$, $0 < p < 1$). -/
theorem nonempty_lpSingularSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    (lpSingularSubdiff μ r (sparsityFunctional μ p) uBar).Nonempty :=
  ⟨0, zero_mem_lpSingularSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar⟩

end LimitingAndSingular

/-! ### 3. Atomless Emptiness Witness and Nowhere Local Lipschitz Continuity -/

section AtomlessConsequences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On any nonzero finite atomless measure space with $1 < s < \infty$, $r$ Hölder conjugate to $s$,
and $0 < p < 1$, there exists $\bar u \in L^s(\mu)$ with $\mu(\{\bar u \neq 0\}) > 0$ whose limiting
subdifferential $\partial q_{s,p}(\bar u)$ is empty. -/
theorem exists_lpLimitingSubdiff_sparsityFunctional_eq_empty {μ : Measure Ω} [NeZero μ]
    [IsFiniteMeasure μ] [IsAtomless μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ uBar : Lp ℝ s μ, 0 < μ {x | uBar x ≠ 0} ∧
      lpLimitingSubdiff μ r (sparsityFunctional μ p) uBar = ∅ := by
  have hr0 : r ≠ 0 := (ENNReal.HolderConjugate.pos r s).ne'
  have hr_top : r ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs).ne
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have huniv_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.2 (NeZero.ne μ)) (measure_ne_top μ Set.univ)
  let step : ∀ E : {S : Set Ω // MeasurableSet S},
      {S' : Set Ω // MeasurableSet S' ∧ S' ⊆ E.1 ∧ μ S' = μ E.1 / 2} := fun E ↦
    let hex := IsAtomless.exists_subset_measure_eq E.2 (ENNReal.half_le_self : μ E.1 / 2 ≤ μ E.1)
    ⟨Classical.choose hex, (Classical.choose_spec hex).1,
      (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2⟩
  let chain : ℕ → {S : Set Ω // MeasurableSet S} :=
    Nat.rec ⟨Set.univ, MeasurableSet.univ⟩ fun _ E ↦ ⟨(step E).1, (step E).2.1⟩
  let A : ℕ → Set Ω := fun j ↦ (chain j).1
  have hA_m : ∀ j, MeasurableSet (A j) := fun j ↦ (chain j).2
  have hA_sub : ∀ j, A (j + 1) ⊆ A j := fun j ↦ (step (chain j)).2.2.1
  have hA_anti : Antitone A := antitone_nat_of_succ_le hA_sub
  have hA_real : ∀ j, μ.real (A j) = μ.real Set.univ * (2 : ℝ)⁻¹ ^ j := by
    intro j
    induction j with
    | zero => simp [A, chain]
    | succ j ih =>
      have hm : μ (A (j + 1)) = μ (A j) / 2 := (step (chain j)).2.2.2
      rw [measureReal_def, hm, ENNReal.toReal_div, ENNReal.toReal_ofNat, ← measureReal_def, ih,
        pow_succ]
      ring
  let B : ℕ → Set Ω := fun j ↦ A j \ A (j + 1)
  have hB_m : ∀ j, MeasurableSet (B j) := fun j ↦ (hA_m j).diff (hA_m (j + 1))
  have hB_disj : Pairwise (Function.onFun Disjoint B) :=
    Pairwise.of_lt fun i j hij ↦
      disjoint_sdiff_left.mono_right (sdiff_subset.trans (hA_anti hij))
  have hB_real : ∀ j, μ.real (B j) = μ.real Set.univ * (2 : ℝ)⁻¹ ^ (j + 1) := fun j ↦ by
    rw [measureReal_sdiff (hA_sub j) (hA_m (j + 1)), hA_real j, hA_real (j + 1), pow_succ]
    ring
  let β : ℝ := (1 - p) * r.toReal
  have hβ_pos : 0 < β := mul_pos (sub_pos.2 hp1) hr_pos
  let γ : ℕ → ℝ := fun j ↦ ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (1 / β)
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ Real.rpow_pos_of_pos (by positivity) _
  have hγ_le1 : ∀ j, γ j ≤ 1 := fun j ↦
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
  let f : Ω → ℝ := fun x ↦ ∑' j : ℕ, (B j).indicator (fun _ ↦ γ j) x
  have hf_on_B : ∀ j, ∀ x ∈ B j, f x = γ j := fun j x hx ↦ by
    dsimp [f]
    rw [tsum_eq_single j fun k hkj ↦
      Set.indicator_of_notMem (Set.disjoint_left.1 (hB_disj hkj.symm) hx) _]
    exact Set.indicator_of_mem hx _
  have hf_m : Measurable f := by
    have hpart : ∀ n : ℕ, Measurable (fun x ↦ ∑ j ∈ Finset.range n,
        (B j).indicator (fun _ ↦ γ j) x) := fun n ↦
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hB_m j)
    refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.2 fun x ↦ ?_)
    by_cases hex : ∃ j, x ∈ B j
    · obtain ⟨j, hj⟩ := hex
      have hsingle : HasSum (fun k : ℕ ↦ (B k).indicator (fun _ ↦ γ k) x)
          ((B j).indicator (fun _ ↦ γ j) x) :=
        hasSum_single j fun k hkj ↦
          Set.indicator_of_notMem (Set.disjoint_left.1 (hB_disj hkj.symm) hj) _
      simpa only [f, hf_on_B j x hj, Set.indicator_of_mem hj] using hsingle.tendsto_sum_nat
    · push Not at hex
      have hzero : ∀ j, (B j).indicator (fun _ ↦ γ j) x = 0 := fun j ↦
        Set.indicator_of_notMem (hex j) _
      simp [f, hzero]
  have hf_memLp : MemLp f s μ := by
    refine MemLp.of_bound hf_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    by_cases hex : ∃ j, x ∈ B j
    · obtain ⟨j, hj⟩ := hex
      rw [hf_on_B j x hj, Real.norm_of_nonneg (hγ_pos j).le]
      exact hγ_le1 j
    · push Not at hex
      have hzero : ∀ j, (B j).indicator (fun _ ↦ γ j) x = 0 := fun j ↦
        Set.indicator_of_notMem (hex j) _
      have h0 : f x = 0 := by simp [f, hzero]
      rw [h0, norm_zero]
      exact zero_le_one
  let uBar : Lp ℝ s μ := hf_memLp.toLp f
  have hu_ae : uBar =ᵐ[μ] f := MemLp.coeFn_toLp hf_memLp
  have hsupp_pos : 0 < μ {x | uBar x ≠ 0} := by
    have hB0_pos : 0 < μ (B 0) := by
      by_contra h0
      have h0' : μ (B 0) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      have hr0' : μ.real (B 0) = 0 := by simp [measureReal_def, h0']
      linarith [hB_real 0, show 0 < μ.real Set.univ * (2 : ℝ)⁻¹ ^ 1 by positivity]
    refine hB0_pos.trans_le (measure_mono_ae ?_)
    filter_upwards [hu_ae] with x hux hxB0
    rw [hux, hf_on_B 0 x hxB0]
    exact (hγ_pos 0).ne'
  have hnot_mem : ¬ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ := by
    intro hmem
    let w : Ω → ℝ := fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)
    have hint : Integrable (fun x ↦ ‖w x‖ ^ r.toReal) μ :=
      hmem.integrable_norm_rpow hr0 hr_top
    have hterm : ∀ j : ℕ, ∫ x in B j, ‖w x‖ ^ r.toReal ∂μ = μ.real Set.univ := fun j ↦ by
      have hcongr : ∫ x in B j, ‖w x‖ ^ r.toReal ∂μ =
          ∫ _ in B j, ((2 : ℝ)⁻¹ ^ (j + 1))⁻¹ ∂μ := by
        refine setIntegral_congr_ae (hB_m j) (hu_ae.mono fun x hux hxB ↦ ?_)
        have hfx : uBar x = γ j := hux.trans (hf_on_B j x hxB)
        have hne : uBar x ≠ 0 := hfx ▸ (hγ_pos j).ne'
        dsimp only [w]
        rw [ite_eq_right hne, hfx, abs_of_pos (hγ_pos j),
          Real.norm_of_nonneg (Real.rpow_nonneg (hγ_pos j).le _),
          ← Real.rpow_mul (hγ_pos j).le, show (p - 1) * r.toReal = -β by dsimp [β]; ring]
        dsimp [γ]
        rw [← Real.rpow_mul (by positivity),
          show (1 / β) * -β = (-1 : ℝ) by field_simp [hβ_pos.ne'], Real.rpow_neg_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, hB_real j, mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]
    have hsum_le : ∀ n : ℕ, (n : ℝ) * μ.real Set.univ ≤ ∫ x, ‖w x‖ ^ r.toReal ∂μ := fun n ↦ by
      have hsum_eq : (n : ℝ) * μ.real Set.univ =
          ∫ x in ⋃ j ∈ Finset.range n, B j, ‖w x‖ ^ r.toReal ∂μ := by
        rw [integral_biUnion_finset (Finset.range n) (fun j _ ↦ hB_m j)
          (fun _ _ _ _ hab ↦ hB_disj hab) (fun _ _ ↦ hint.integrableOn),
          Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      rw [hsum_eq]
      exact setIntegral_le_integral hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ x, ‖w x‖ ^ r.toReal ∂μ) / μ.real Set.univ)
    exact ((div_lt_iff₀ huniv_pos).1 hn).not_ge (hsum_le n)
  exact ⟨uBar, hsupp_pos,
    lpLimitingSubdiff_sparsityFunctional_eq_empty_of_not_memLp hs hs_top hp0 hp1 hnot_mem⟩

/-- On any nonzero finite atomless measure space with $1 < s < \infty$, $r$ Hölder conjugate to $s$,
and $0 < p < 1$, $q_{s,p}$ fails sequential normal epi-compactness (`IsLpSNECAt`) at every point
$\bar u \in L^s(\mu)$. -/
theorem not_isLpSNECAt_sparsityFunctional {μ : Measure Ω} [NeZero μ]
    [IsFiniteMeasure μ] [IsAtomless μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (uBar : Lp ℝ s μ) :
    ¬ IsLpSNECAt μ r (sparsityFunctional μ p) uBar := by
  intro hsnec
  have hr0 : r ≠ 0 := (ENNReal.HolderConjugate.pos r s).ne'
  have hr_top : r ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs).ne
  have huniv_pos : 0 < μ Set.univ :=
    pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
  obtain ⟨Ω', hΩ'_m, hΩ'_pos, hΩ'_lim⟩ :=
    exists_atomless_null_measure_seq MeasurableSet.univ huniv_pos
  let u_mk := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_mk : uBar =ᵐ[μ] u_mk := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u_mk := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.2 (by positivity)
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let ΩSeq : ℕ → Set Ω := fun k ↦ {x | t k ≤ |u_mk x|}
  have hΩ_m : ∀ k, MeasurableSet (ΩSeq k) := fun k ↦
    measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
  let D : ℕ → Set Ω := fun k ↦ ΩSeq k \ Ω' k
  have hD_m : ∀ k, MeasurableSet (D k) := fun k ↦ (hΩ_m k).diff (hΩ'_m k)
  let hu_ind : ∀ k, MemLp ((D k).indicator uBar) s μ := fun k ↦
    (Lp.memLp uBar).indicator (hD_m k).nullMeasurableSet
  let uSeq : ℕ → Lp ℝ s μ := fun k ↦ (hu_ind k).toLp _
  have hmeas_diff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ D k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ ΩSeq k)) atTop (𝓝 0) := by
      refine (tendsto_measure_ne_zero_sdiff_abs_ge uBar ht0).congr fun k ↦ measure_congr ?_
      filter_upwards [hu_mk] with x hux
      simp [ΩSeq, hux]
    have hsum : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ ΩSeq k) + μ (Ω' k)) atTop (𝓝 0) := by
      simpa using h1.add hΩ'_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    have hsub : {x | uBar x ≠ 0} \ D k ⊆ ({x | uBar x ≠ 0} \ ΩSeq k) ∪ Ω' k := fun x hx ↦ by
      by_cases hx' : x ∈ Ω' k
      · exact Or.inr hx'
      · exact Or.inl ⟨hx.1, fun hxΩ ↦ hx.2 ⟨hxΩ, hx'⟩⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hu_lim : Tendsto uSeq atTop (𝓝 uBar) :=
    tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero hs_top hD_m
      (fun k ↦ MemLp.coeFn_toLp (hu_ind k)) hmeas_diff
  have hq_lim : Tendsto (fun k ↦ sparsityFunctional μ p (uSeq k)) atTop
      (𝓝 (sparsityFunctional μ p uBar)) :=
    ((continuous_sparsityFunctional hs_top hp0 hp1.le).tendsto uBar).comp hu_lim
  have hD_lb : ∀ k, ∀ x ∈ D k, ((k : ℝ) + 1)⁻¹ ≤ |u_mk x| := fun _ _ hx ↦ hx.1
  let ζ : ℕ → Lp ℝ r μ := fun k ↦
    (memLp_indicator_deriv_of_ge r hu_m hp0 hp1 (ht_pos k) (hD_m k) (hD_lb k)).toLp _
  let ξ₁ : ℕ → Lp ℝ r μ := fun k ↦ t k • ζ k
  let ξ₂ : ℕ → Lp ℝ r μ := fun k ↦
    indicatorConstLp r (hΩ'_m k) (measure_ne_top μ (Ω' k)) ((μ.real (Ω' k)) ^ (-(1 / r.toReal)))
  let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ ((k : ℝ) + 1) • (ξ₁ k + ξ₂ k)
  have hsmul_eq : ∀ k, t k • ηSeq k = ξ₁ k + ξ₂ k := fun k ↦ by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    dsimp [ηSeq, t]
    rw [smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
  have hξ₂_norm : ∀ k, ‖ξ₂ k‖ = 1 := fun k ↦ by
    dsimp [ξ₂]
    rw [norm_indicatorConstLp hr0 hr_top,
      Real.norm_of_nonneg (Real.rpow_nonneg (hΩ'_pos k).le _),
      ← Real.rpow_add (hΩ'_pos k), neg_add_cancel, Real.rpow_zero]
  have hξ₁_lim : Tendsto ξ₁ atTop (𝓝 0) :=
    tendsto_smul_indicator_deriv_zero r hu_m hp0 hp1 hD_m hD_lb
  have hξ₂_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ξ₂ k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) 0)) := by
    rw [tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto hs hs_top]
    intro h
    have hint0 : ∫ x, (0 : Lp ℝ r μ) x * h x ∂μ = 0 := integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ r μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])
    rw [hint0]
    let h_ind : ℕ → Lp ℝ s μ := fun k ↦
      ((Lp.memLp h).indicator (hΩ'_m k).nullMeasurableSet).toLp _
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_norm_indicator_lp_zero hs_top h hΩ'_m hΩ'_lim)
    have heq : ∫ x, ξ₂ k x * h x ∂μ = Lp.toDual ℝ μ r s (ξ₂ k) (h_ind k) := by
      rw [Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := r) (hs := hΩ'_m k)
        (hμs := measure_ne_top μ (Ω' k)) (c := (μ.real (Ω' k)) ^ (-(1 / r.toReal))),
        MemLp.coeFn_toLp ((Lp.memLp h).indicator (hΩ'_m k).nullMeasurableSet)] with x hξ_x hh_x
      dsimp only [ξ₂, h_ind]
      rw [hξ_x, hh_x]
      by_cases hx' : x ∈ Ω' k <;> simp [hx']
    rw [heq]
    calc ‖Lp.toDual ℝ μ r s (ξ₂ k) (h_ind k)‖
        ≤ ‖Lp.toDual ℝ μ r s (ξ₂ k)‖ * ‖h_ind k‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖h_ind k‖ := by rw [(Lp.toDual ℝ μ r s).norm_map, hξ₂_norm k, one_mul]
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) := by
    have hw1 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ξ₁ k)) atTop (𝓝 0) := by
      have h := ((toWeakSpaceCLM ℝ (Lp ℝ r μ)).continuous.tendsto 0).comp hξ₁_lim
      rw [map_zero] at h
      exact h
    have hw2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ξ₂ k)) atTop (𝓝 0) := by
      simpa using hξ₂_weak
    have hadd := hw1.add hw2
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ by rw [hsmul_eq k, map_add]
  have hfrechet : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r (sparsityFunctional μ p) (uSeq k) :=
    fun k ↦ by
      rw [lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 (uSeq k)]
      filter_upwards [MemLp.coeFn_toLp (hu_ind k),
        Lp.coeFn_smul ((k : ℝ) + 1) (ξ₁ k + ξ₂ k), Lp.coeFn_add (ξ₁ k) (ξ₂ k),
        Lp.coeFn_smul (t k) (ζ k),
        MemLp.coeFn_toLp (memLp_indicator_deriv_of_ge r hu_m hp0 hp1
          (ht_pos k) (hD_m k) (hD_lb k)),
        indicatorConstLp_coeFn (p := r) (hs := hΩ'_m k) (hμs := measure_ne_top μ (Ω' k))
          (c := (μ.real (Ω' k)) ^ (-(1 / r.toReal))),
        hu_mk] with x hu_x hη_x hadd_x hξ₁_x hζ_x hξ₂_x hux hne
      have hxD : x ∈ D k := by
        by_contra hxnot
        exact hne (by rw [hu_x, Set.indicator_of_notMem hxnot])
      have hu_eq : uSeq k x = uBar x := by rw [hu_x, Set.indicator_of_mem hxD]
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      change ηSeq k x = _
      rw [hη_x, Pi.smul_apply, hadd_x, Pi.add_apply, hξ₁_x, Pi.smul_apply, hζ_x]
      dsimp only [ξ₂]
      rw [hξ₂_x, Set.indicator_of_mem hxD, Set.indicator_of_notMem hxD.2, add_zero, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      dsimp [t]
      rw [mul_inv_cancel₀ hk_ne, one_mul, hu_eq, hux]
  have hstrong := isLpSNECAt_iff.1 hsnec uSeq t ηSeq ht_pos ht0 hu_lim hq_lim hweak hfrechet
  have hξ₂_lim : Tendsto ξ₂ atTop (𝓝 0) := by
    have hsub := hstrong.sub hξ₁_lim
    rw [sub_zero] at hsub
    exact hsub.congr fun k ↦ by rw [hsmul_eq k, add_sub_cancel_left]
  have hnorm_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hξ₂_lim).congr fun k ↦ hξ₂_norm k
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)

/-- On any nonzero finite atomless measure space with $1 < s < \infty$ and $0 < p < 1$, the
sparsity-promoting functional $q_{s,p}$ is nowhere locally Lipschitz continuous on $L^s(\mu)$. -/
theorem not_isLocallyLipschitzAt_sparsityFunctional {μ : Measure Ω} [NeZero μ]
    [IsFiniteMeasure μ] [IsAtomless μ] {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt (sparsityFunctional μ p) uBar := by
  intro hlip
  let r : ℝ≥0∞ := (1 - s⁻¹)⁻¹
  have : r.HolderConjugate s := ENNReal.holderConjugate_iff.2
    (by rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hs.le)])
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  exact not_isLpSNECAt_sparsityFunctional (r := r) hs hs_top hp0 hp1 uBar
    ((isLocallyLipschitzAt_sparsityFunctional_iff (r := r) hs hs_top hp0.le hp1 uBar).1 hlip).2

end AtomlessConsequences

/-! ### 4. Hypothesis-Sharpness Witnesses for Nowhere Local Lipschitzness -/

section SharpnessWitnesses

/-- Sharpness of `[IsAtomless μ]` in `not_isLocallyLipschitzAt_sparsityFunctional`: on the purely
atomic probability measure `Measure.dirac (0 : ℝ)`, `sparsityFunctional` for `0 < p < 1` reduces to
`u ↦ |u 0| ^ p`, which is smooth and hence locally Lipschitz at every nonzero `uBar : Lp ℝ s μ`. -/
theorem isLocallyLipschitzAt_sparsityFunctional_dirac_of_ne_zero {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s (Measure.dirac (0 : ℝ))} (hu : uBar ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (sparsityFunctional (Measure.dirac (0 : ℝ)) p) uBar := by
  let μ := Measure.dirac (0 : ℝ)
  have hμ_univ : μ.real Set.univ = 1 := by simp [μ, measureReal_def]
  have hae0 : ∀ᵐ x ∂μ, x = (0 : ℝ) := (ae_dirac_iff (measurableSet_singleton (0 : ℝ))).2 rfl
  let e : Lp ℝ s μ := indicatorConstLp s MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  let val : Lp ℝ s μ → ℝ := fun u ↦ ∫ x, u x ∂μ
  have hu_ae : ∀ u : Lp ℝ s μ, (u : ℝ → ℝ) =ᵐ[μ] fun _ ↦ val u := fun u ↦ by
    let g := (Lp.aestronglyMeasurable u).mk u
    have hmk : (u : ℝ → ℝ) =ᵐ[μ] fun _ ↦ g 0 := by
      filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk, hae0] with x hgx hx0
      rw [hgx, hx0]
    have hval : val u = g 0 := by
      dsimp [val]
      rw [integral_congr_ae hmk, integral_const, hμ_univ, one_smul]
    exact hmk.mono fun _ hx ↦ hx.trans hval.symm
  have hu_eq : ∀ u : Lp ℝ s μ, u = val u • e := fun u ↦ Lp.ext <| by
    filter_upwards [hu_ae u, Lp.coeFn_smul (val u) e,
      indicatorConstLp_coeFn (p := s) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ))] with x hux hsmul hind
    rw [hux, hsmul, Pi.smul_apply, hind, Set.indicator_univ, smul_eq_mul, mul_one]
  have hq_eq : ∀ u : Lp ℝ s μ, sparsityFunctional μ p u = |val u| ^ p := fun u ↦ by
    rw [sparsityFunctional_of_ne_zero μ hp0.ne']
    have hcongr : (fun x ↦ |u x| ^ p) =ᵐ[μ] fun _ ↦ |val u| ^ p :=
      (hu_ae u).mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hcongr, integral_const, hμ_univ, one_smul]
  have huBar_norm : 0 < ‖uBar‖ := norm_pos_iff.2 hu
  have hnorm_prod : ‖uBar‖ = |val uBar| * ‖e‖ := by
    conv_lhs => rw [hu_eq uBar, norm_smul, Real.norm_eq_abs]
  have hc_pos : 0 < |val uBar| := by
    by_contra hle
    have h0 : |val uBar| = 0 := le_antisymm (not_lt.1 hle) (abs_nonneg _)
    rw [h0, zero_mul] at hnorm_prod
    exact huBar_norm.ne' hnorm_prod
  have he_pos : 0 < ‖e‖ := by
    by_contra hle
    have h0 : ‖e‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    rw [h0, mul_zero] at hnorm_prod
    exact huBar_norm.ne' hnorm_prod
  have hdiff_norm : ∀ y z : Lp ℝ s μ, ‖y - z‖ = |val y - val z| * ‖e‖ := fun y z ↦ by
    have hsub : y - z = (val y - val z) • e := by
      conv_lhs => rw [hu_eq y, hu_eq z, ← sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
  let m : ℝ := |val uBar| / 2
  have hm_pos : 0 < m := half_pos hc_pos
  have hrpow_lip : ∀ {a b : ℝ}, m ≤ a → a ≤ b → b ^ p - a ^ p ≤ m ^ (p - 1) * (b - a) := by
    intro a b ha hab
    have ha_pos : 0 < a := hm_pos.trans_le ha
    have h1 : 1 ≤ b / a := (one_le_div ha_pos).2 hab
    have hrpow : (b / a) ^ p ≤ b / a := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hp1.le
    have hmul : a ^ p * (b / a) ^ p ≤ a ^ p * (b / a) :=
      mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg ha_pos.le _)
    have hlhs : a ^ p * (b / a) ^ p = b ^ p := by
      rw [← Real.mul_rpow ha_pos.le (div_nonneg (ha_pos.le.trans hab) ha_pos.le),
        mul_div_cancel₀ _ ha_pos.ne']
    have hrhs : a ^ p * (b / a) - a ^ p = a ^ (p - 1) * (b - a) := by
      have hp_eq : a ^ p = a ^ (p - 1) * a := by
        rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
      rw [hp_eq]
      field_simp [ha_pos.ne']
    have hstep1 : b ^ p - a ^ p ≤ a ^ (p - 1) * (b - a) := by linarith
    have hmono : a ^ (p - 1) ≤ m ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos hm_pos ha (sub_nonpos.2 hp1.le)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hmono (sub_nonneg.2 hab))
  let K : ℝ := m ^ (p - 1) / ‖e‖
  refine VariationalAnalysis.IsLocallyLipschitzWithAt.isLocallyLipschitzAt (K := K) ?_
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine ⟨by positivity, Metric.ball uBar (‖uBar‖ / 2),
    Metric.ball_mem_nhds uBar (half_pos huBar_norm), fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, hdiff_norm, hnorm_prod] at hy hz
  have hy_lt : |val y - val uBar| < m := by
    have : |val y - val uBar| * ‖e‖ < m * ‖e‖ := by dsimp [m]; linarith
    exact lt_of_mul_lt_mul_right this he_pos.le
  have hz_lt : |val z - val uBar| < m := by
    have : |val z - val uBar| * ‖e‖ < m * ‖e‖ := by dsimp [m]; linarith
    exact lt_of_mul_lt_mul_right this he_pos.le
  have hy_ge : m ≤ |val y| := by
    have htri : |val uBar| - |val y - val uBar| ≤ |val y| := by
      linarith [abs_sub_abs_le_abs_sub (val uBar) (val y), abs_sub_comm (val uBar) (val y)]
    dsimp [m] at hy_lt ⊢; linarith
  have hz_ge : m ≤ |val z| := by
    have htri : |val uBar| - |val z - val uBar| ≤ |val z| := by
      linarith [abs_sub_abs_le_abs_sub (val uBar) (val z), abs_sub_comm (val uBar) (val z)]
    dsimp [m] at hz_lt ⊢; linarith
  have habs_le : |(|val y| ^ p - |val z| ^ p)| ≤ m ^ (p - 1) * |(|val y| - |val z|)| := by
    rcases le_total |val y| |val z| with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow (abs_nonneg _) hle hp0.le)),
        abs_of_nonpos (sub_nonpos.2 hle), neg_sub, neg_sub]
      exact hrpow_lip hy_ge hle
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (abs_nonneg _) hle hp0.le)),
        abs_of_nonneg (sub_nonneg.2 hle)]
      exact hrpow_lip hz_ge hle
  rw [hq_eq y, hq_eq z]
  calc |(|val y| ^ p - |val z| ^ p)|
      ≤ m ^ (p - 1) * |(|val y| - |val z|)| := habs_le
    _ ≤ m ^ (p - 1) * |val y - val z| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (val y) (val z)) (by positivity)
    _ = K * ‖y - z‖ := by
        rw [hdiff_norm]
        dsimp [K]
        field_simp [he_pos.ne']

/-- Sharpness of `[NeZero μ]` in `not_isLocallyLipschitzAt_sparsityFunctional`: on the zero measure
`0 : Measure ℝ` (which is finite and atomless), `sparsityFunctional` is identically `0` and hence
locally Lipschitz everywhere. -/
theorem isLocallyLipschitzAt_sparsityFunctional_zero_measure {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (p : ℝ) (uBar : Lp ℝ s (0 : Measure ℝ)) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (sparsityFunctional (0 : Measure ℝ) p) uBar := by
  refine VariationalAnalysis.IsLocallyLipschitzWithAt.isLocallyLipschitzAt (K := 0) ?_
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine ⟨le_rfl, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [sparsityFunctional_of_ne_zero (0 : Measure ℝ) hp]

end SharpnessWitnesses

end Papers.arxiv_2107_09340
