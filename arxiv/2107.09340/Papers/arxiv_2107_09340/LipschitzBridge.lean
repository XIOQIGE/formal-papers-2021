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

public import PaperLib.Optimization.VariationalAnalysis.AsplundLipschitz
public import Papers.arxiv_2107_09340.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Reflexive $L^s$-$L^r$ Variational Bridge, Lipschitz Criterion, and Convergence Helpers

Bridge between the $L^r(\mu)$-represented limiting/singular subdifferentials and SNEC predicate
from `Papers.arxiv_2107_09340.Basic` and the Banach-space Mordukhovich variational analysis of
`PaperLib.Optimization.VariationalAnalysis.AsplundLipschitz` on reflexive Lebesgue spaces
`Lp ℝ s μ` (`1 < s < ∞`), together with shared weak-convergence and exhaustion helpers used across
the limiting-subdifferential analyses.

## Main declarations

- `mem_lpLimitingSubdiff_iff_toDual_mem_mordukhovichSubdiffReal`,
  `mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal`,
  `lpSingularSubdiff_eq_singleton_zero_iff_singularSubdiffReal`,
  `isLpSNECAt_iff_frechetSNEC`,
  `isLocallyLipschitzAt_lp_iff_lpSingularSubdiff_and_isLpSNECAt`.
- `isLocallyLipschitzAt_sparsityFunctional_iff`.
- `ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto`,
  `ae_eq_zero_of_tendsto_toWeakSpace_of_ae_tendsto_zero`,
  `tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero`,
  `tendsto_measure_ne_zero_sdiff_abs_ge`.

## Source correspondence

Anchored to `SubdifferentialsSparsity.tex` (`arXiv:2107.09340v1`,
§2.3):

- Section 2.3:
  `mem_lpLimitingSubdiff_iff_toDual_mem_mordukhovichSubdiffReal`,
  `mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal`,
  `lpSingularSubdiff_eq_singleton_zero_iff_singularSubdiffReal`,
  `isLpSNECAt_iff_frechetSNEC`,
  `isLocallyLipschitzAt_lp_iff_lpSingularSubdiff_and_isLpSNECAt`.
- Lemma 2.1, Lemma 2.1(b):
  `isLocallyLipschitzAt_sparsityFunctional_iff`.
- Shared convergence and truncation helpers:
  `ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto`,
  `ae_eq_zero_of_tendsto_toWeakSpace_of_ae_tendsto_zero`,
  `tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero`,
  `tendsto_measure_ne_zero_sdiff_abs_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section VariationalBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)] [r.HolderConjugate s]

/-- On `Lp ℝ s μ` with `1 < s < ∞` and finite measure `μ`, the $L^r(\mu)$-represented limiting
subdifferential `lpLimitingSubdiff` corresponds via `Lp.toDual` to
`VariationalAnalysis.mordukhovichSubdiffReal` for every locally lower semicontinuous functional. -/
theorem mem_lpLimitingSubdiff_iff_toDual_mem_mordukhovichSubdiffReal
    (hs : 1 < s) (hs_top : s ≠ ∞) {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    (hφ_lsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt φ u) {η : Lp ℝ r μ} :
    η ∈ lpLimitingSubdiff μ r φ uBar ↔
      Lp.toDual ℝ μ r s η ∈ VariationalAnalysis.mordukhovichSubdiffReal φ uBar := by
  rw [mem_lpLimitingSubdiff_iff,
    VariationalAnalysis.mem_mordukhovichSubdiffReal_iff_exists_frechetSubdiff
      (VariationalAnalysis.isFrechetSmoothSpace_lp hs hs_top) hφ_lsc]
  refine ⟨fun ⟨u, ηSeq, hu, hφ, hweak, hmem⟩ ↦ ?_, fun ⟨u, ξSeq, hu, hφ, hmem, hweak⟩ ↦ ?_⟩
  · refine ⟨u, fun k ↦ Lp.toDual ℝ μ r s (ηSeq k), hu, hφ,
      fun k ↦ mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff.1 (hmem k),
      (tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top).1 hweak⟩
  · let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ (lpDualEquiv μ r s hs_top).symm (ξSeq k)
    have htoDual : ∀ k, Lp.toDual ℝ μ r s (ηSeq k) = ξSeq k := fun k ↦
      toDual_lpDualEquiv_symm μ r s hs_top (ξSeq k)
    refine ⟨u, ηSeq, hu, hφ, ?_, fun k ↦ ?_⟩
    · rw [tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top]
      simpa only [htoDual] using hweak
    · rw [mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff, htoDual]
      exact hmem k

/-- On `Lp ℝ s μ` with `1 < s < ∞` and finite measure `μ`, the $L^r(\mu)$-represented singular
subdifferential `lpSingularSubdiff` corresponds via `Lp.toDual` to
`VariationalAnalysis.singularSubdiffReal` for every locally lower semicontinuous functional. -/
theorem mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal
    (hs : 1 < s) (hs_top : s ≠ ∞) {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    (hφ_lsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt φ u) {η : Lp ℝ r μ} :
    η ∈ lpSingularSubdiff μ r φ uBar ↔
      Lp.toDual ℝ μ r s η ∈ VariationalAnalysis.singularSubdiffReal φ uBar := by
  rw [mem_lpSingularSubdiff_iff_antitone,
    VariationalAnalysis.mem_singularSubdiffReal_iff_exists_frechetSubdiff
      (VariationalAnalysis.isFrechetSmoothSpace_lp hs hs_top) hφ_lsc]
  refine ⟨fun ⟨u, t, ηSeq, ht_pos, ht_anti, ht0, hu, hφ, hweak, hmem⟩ ↦ ?_,
    fun ⟨u, t, ξSeq, ht_pos, ht_anti, ht0, hu, hφ, hmem, hweak⟩ ↦ ?_⟩
  · refine ⟨u, t, fun k ↦ Lp.toDual ℝ μ r s (ηSeq k), ht_pos, ht_anti, ht0, hu, hφ,
      fun k ↦ mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff.1 (hmem k), ?_⟩
    simpa only [map_smul] using (tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top).1 hweak
  · let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ (lpDualEquiv μ r s hs_top).symm (ξSeq k)
    have htoDual : ∀ k, Lp.toDual ℝ μ r s (ηSeq k) = ξSeq k := fun k ↦
      toDual_lpDualEquiv_symm μ r s hs_top (ξSeq k)
    refine ⟨u, t, ηSeq, ht_pos, ht_anti, ht0, hu, hφ, ?_, fun k ↦ ?_⟩
    · rw [tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top]
      simpa only [map_smul, htoDual] using hweak
    · rw [mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff, htoDual]
      exact hmem k

/-- On `Lp ℝ s μ` with `1 < s < ∞` and finite measure `μ`, triviality of `lpSingularSubdiff` is
equivalent to triviality of `VariationalAnalysis.singularSubdiffReal`. -/
theorem lpSingularSubdiff_eq_singleton_zero_iff_singularSubdiffReal
    (hs : 1 < s) (hs_top : s ≠ ∞) {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    (hφ_lsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt φ u) :
    lpSingularSubdiff μ r φ uBar = {0} ↔
      VariationalAnalysis.singularSubdiffReal φ uBar = {0} := by
  have hbij := (lpDualEquiv μ r s hs_top).bijective
  have hcoe := coe_lpDualEquiv μ r s hs_top
  refine ⟨fun hlp ↦ Set.ext fun ξ ↦ ?_, fun hsing ↦ Set.ext fun η ↦ ?_⟩
  · obtain ⟨η, rfl⟩ := hbij.2 ξ
    rw [hcoe, ← mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal hs hs_top hφ_lsc, hlp,
      mem_singleton_iff, mem_singleton_iff, ← map_zero (Lp.toDual ℝ μ r s)]
    exact ⟨fun h ↦ by rw [h], fun h ↦ hbij.1 (by simpa only [hcoe] using h)⟩
  · rw [mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal hs hs_top hφ_lsc, hsing,
      mem_singleton_iff, mem_singleton_iff, ← map_zero (Lp.toDual ℝ μ r s)]
    exact ⟨fun h ↦ hbij.1 (by simpa only [hcoe] using h), fun h ↦ by rw [h]⟩

/-- Equivalence between `IsLpSNECAt μ r φ uBar` and the `StrongDual`-level Fréchet-SNEC condition
on `Lp ℝ s μ` (`1 < s < ∞`, finite measure `μ`). -/
theorem isLpSNECAt_iff_frechetSNEC (hs : 1 < s) (hs_top : s ≠ ∞)
    {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} :
    IsLpSNECAt μ r φ uBar ↔
      ∀ (u : ℕ → Lp ℝ s μ) (t : ℕ → ℝ) (ξ : ℕ → StrongDual ℝ (Lp ℝ s μ)),
        (∀ k, 0 < t k) → Antitone t → Tendsto t atTop (𝓝 0) →
        Tendsto u atTop (𝓝 uBar) → Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ uBar)) →
        (∀ k, ξ k ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ (φ x : EReal)) (u k)) →
        Tendsto (fun k ↦ WeakDual.toStrongDual.symm (t k • ξ k)) atTop (𝓝 0) →
        Tendsto (fun k ↦ ‖t k • ξ k‖) atTop (𝓝 0) := by
  rw [isLpSNECAt_iff_antitone]
  refine ⟨fun hlp u t ξ ht_pos ht_anti ht0 hu hφ hmem hweak ↦ ?_,
    fun hdual u t ηSeq ht_pos ht_anti ht0 hu hφ hweak hmem ↦ ?_⟩
  · let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ (lpDualEquiv μ r s hs_top).symm (ξ k)
    have htoDual : ∀ k, Lp.toDual ℝ μ r s (ηSeq k) = ξ k := fun k ↦
      toDual_lpDualEquiv_symm μ r s hs_top (ξ k)
    have hweak_lp : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) 0))
      rw [tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top]
      simpa only [map_smul, map_zero, htoDual] using hweak
    have hmem_lp : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r φ (u k) := fun k ↦ by
      rw [mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff, htoDual]
      exact hmem k
    have hstrong := hlp u t ηSeq ht_pos ht_anti ht0 hu hφ hweak_lp hmem_lp
    have hnorm : Tendsto (fun k ↦ ‖t k • ηSeq k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 hstrong
    refine hnorm.congr fun k ↦ ?_
    rw [← (Lp.toDual ℝ μ r s).norm_map, map_smul, htoDual]
  · have hweak_dual :
        Tendsto (fun k ↦ WeakDual.toStrongDual.symm (t k • Lp.toDual ℝ μ r s (ηSeq k)))
          atTop (𝓝 0) := by
      have hw : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (t k • ηSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) 0)) := hweak
      simpa only [map_smul, map_zero] using
        (tendsto_toWeakSpace_lp_iff_weakDual_toDual hs hs_top).1 hw
    have hnorm_dual := hdual u t (fun k ↦ Lp.toDual ℝ μ r s (ηSeq k)) ht_pos ht_anti ht0 hu hφ
      (fun k ↦ mem_lpFrechetSubdiff_iff_toDual_mem_frechetSubdiff.1 (hmem k)) hweak_dual
    refine tendsto_zero_iff_norm_tendsto_zero.2 (hnorm_dual.congr fun k ↦ ?_)
    rw [← map_smul, (Lp.toDual ℝ μ r s).norm_map]

/-- Mordukhovich's Lipschitz criterion on `Lp ℝ s μ` (`1 < s < ∞`, finite measure `μ`): a locally
lower semicontinuous functional `φ : Lp ℝ s μ → ℝ` is locally Lipschitz at `uBar` if and only if
`lpSingularSubdiff μ r φ uBar = {0}` and `IsLpSNECAt μ r φ uBar`. -/
theorem isLocallyLipschitzAt_lp_iff_lpSingularSubdiff_and_isLpSNECAt
    (hs : 1 < s) (hs_top : s ≠ ∞) {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ}
    (hφ_lsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt φ u) :
    VariationalAnalysis.IsLocallyLipschitzAt φ uBar ↔
      lpSingularSubdiff μ r φ uBar = {0} ∧ IsLpSNECAt μ r φ uBar := by
  open VariationalAnalysis in
  rw [isLocallyLipschitzAt_iff_singularSubdiffReal_eq_singleton_zero_and_frechetSNEC
      (isAsplundSpace_lp hs hs_top) (isFrechetSmoothSpace_lp hs hs_top) hφ_lsc,
    lpSingularSubdiff_eq_singleton_zero_iff_singularSubdiffReal hs hs_top hφ_lsc,
    isLpSNECAt_iff_frechetSNEC hs hs_top]

/-- Local Lipschitz characterization of `sparsityFunctional μ p` on `Lp ℝ s μ` for `1 < s < ∞`,
`0 ≤ p < 1`, and finite measure `μ`. -/
theorem isLocallyLipschitzAt_sparsityFunctional_iff
    (hs : 1 < s) (hs_top : s ≠ ∞) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    VariationalAnalysis.IsLocallyLipschitzAt (sparsityFunctional (s := s) μ p) uBar ↔
      lpSingularSubdiff μ r (sparsityFunctional (s := s) μ p) uBar = {0} ∧
      IsLpSNECAt μ r (sparsityFunctional (s := s) μ p) uBar :=
  isLocallyLipschitzAt_lp_iff_lpSingularSubdiff_and_isLpSNECAt hs hs_top
    (Eventually.of_forall fun u ↦
      (lowerSemicontinuous_sparsityFunctional hs_top hp0 hp1.le).lowerSemicontinuousAt u)

end VariationalBridge

section WeakConvergenceAndExhaustion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a finite measure space with `1 < s < ∞` and conjugate exponent `r`, if `ηSeq` converges
weakly to `η` in `Lp ℝ r μ` and pointwise a.e. to `g` on a measurable set `A`, then `η = g` a.e.
on `A`. -/
theorem ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)] [r.HolderConjugate s]
    (hs : 1 < s) (hs_top : s ≠ ∞) {A : Set Ω} (hA : MeasurableSet A)
    {ηSeq : ℕ → Lp ℝ r μ} {η : Lp ℝ r μ} {g : Ω → ℝ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)))
    (hae : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun k ↦ ηSeq k x) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂μ, x ∈ A → η x = g x := by
  have hpair := (tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto hs hs_top).1 hweak
  have hg_aem : AEStronglyMeasurable g (μ.restrict A) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (Lp.aestronglyMeasurable (ηSeq k)).restrict)
      ((ae_restrict_iff' hA).2 hae)
  have hη_int : Integrable (fun x ↦ η x) μ :=
    (Lp.memLp η).integrable (Fact.out : 1 ≤ r)
  have hηSeq_int : ∀ k, Integrable (fun x ↦ ηSeq k x) μ := fun k ↦
    (Lp.memLp (ηSeq k)).integrable (Fact.out : 1 ≤ r)
  have hstep : ∀ n : ℕ, ∃ t ⊆ A, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
      ∀ᵐ x ∂μ, x ∈ A \ t → η x = g x := fun n ↦ by
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨t, ht_meas, ht_le, hunif⟩ :=
      tendstoUniformlyOn_of_ae_tendsto' (μ := μ.restrict A)
        (fun k ↦ (Lp.aestronglyMeasurable (ηSeq k)).restrict)
        ((ae_restrict_iff' hA).2 hae) hε
    let t' : Set Ω := t ∩ A
    have ht'_meas : MeasurableSet t' := ht_meas.inter hA
    have ht'_sub : t' ⊆ A := inter_subset_right
    have ht'_le : μ t' ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      simpa only [t', Measure.restrict_apply ht_meas] using ht_le
    have hunif' : TendstoUniformlyOn (fun k x ↦ ηSeq k x) g atTop (A \ t') :=
      hunif.mono fun x hx hxt ↦ hx.2 ⟨hxt, hx.1⟩
    have hE_meas : MeasurableSet (A \ t') := hA.diff ht'_meas
    obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif' 1 zero_lt_one)
    have hg_intOn : IntegrableOn g (A \ t') μ := by
      have hdom : IntegrableOn (fun x ↦ ‖ηSeq K x‖ + 1) (A \ t') μ :=
        ((hηSeq_int K).norm.add (integrable_const (1 : ℝ))).integrableOn
      refine Integrable.mono' hdom (hg_aem.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
        ((ae_restrict_iff' hE_meas).2 (Eventually.of_forall fun x hx ↦ ?_))
      have hd : dist (g x) (ηSeq K x) < 1 := hK K le_rfl x hx
      rw [Real.dist_eq] at hd
      have htri : |g x| ≤ |ηSeq K x| + |g x - ηSeq K x| := by
        simpa [sub_add_cancel] using abs_add_le (ηSeq K x) (g x - ηSeq K x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    have hset_eq : ∀ B : Set Ω, MeasurableSet B →
        ∫ x in B, η x ∂(μ.restrict (A \ t')) = ∫ x in B, g x ∂(μ.restrict (A \ t')) := by
      intro B hB
      have hBE_meas : MeasurableSet (B ∩ (A \ t')) := hB.inter hE_meas
      have hpair_B : Tendsto (fun k ↦ ∫ x in B ∩ (A \ t'), ηSeq k x ∂μ) atTop
          (𝓝 (∫ x in B ∩ (A \ t'), η x ∂μ)) := by
        let h : Lp ℝ s μ := indicatorConstLp s hBE_meas (measure_ne_top μ _) (1 : ℝ)
        have hcoe := indicatorConstLp_coeFn (p := s) (hs := hBE_meas)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))
        have hrew : ∀ f : Lp ℝ r μ,
            ∫ x, f x * h x ∂μ = ∫ x in B ∩ (A \ t'), f x ∂μ := fun f ↦ by
          rw [← integral_indicator hBE_meas]
          refine integral_congr_ae (hcoe.mono fun x hx ↦ ?_)
          dsimp only; rw [hx]
          by_cases hxB : x ∈ B ∩ (A \ t') <;> simp [hxB]
        simpa only [hrew] using hpair h
      have hunif_B : Tendsto (fun k ↦ ∫ x in B ∩ (A \ t'), ηSeq k x ∂μ) atTop
          (𝓝 (∫ x in B ∩ (A \ t'), g x ∂μ)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hpos : 0 < δ / (μ.real (B ∩ (A \ t')) + 1) := by positivity
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (Metric.tendstoUniformlyOn_iff.1 hunif' (δ / (μ.real (B ∩ (A \ t')) + 1)) hpos)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, ← integral_sub (hηSeq_int k).integrableOn
          (hg_intOn.mono_set inter_subset_right)]
        have hbound : ∫ x in B ∩ (A \ t'), ‖ηSeq k x - g x‖ ∂μ ≤
            ∫ _ in B ∩ (A \ t'), δ / (μ.real (B ∩ (A \ t')) + 1) ∂μ := by
          refine setIntegral_mono_on ((hηSeq_int k).integrableOn.sub
            (hg_intOn.mono_set inter_subset_right)).norm (integrableOn_const (measure_ne_top μ _))
            hBE_meas fun x hx ↦ ?_
          have hd := hN k hk x hx.2
          rw [Real.dist_eq, abs_sub_comm] at hd
          simpa [Real.norm_eq_abs] using hd.le
        have hconst : ∫ _ in B ∩ (A \ t'), δ / (μ.real (B ∩ (A \ t')) + 1) ∂μ =
            μ.real (B ∩ (A \ t')) * (δ / (μ.real (B ∩ (A \ t')) + 1)) := by
          rw [setIntegral_const, smul_eq_mul]
        have hlt : μ.real (B ∩ (A \ t')) * (δ / (μ.real (B ∩ (A \ t')) + 1)) < δ := by
          have h1 : μ.real (B ∩ (A \ t')) < μ.real (B ∩ (A \ t')) + 1 := lt_add_one _
          calc μ.real (B ∩ (A \ t')) * (δ / (μ.real (B ∩ (A \ t')) + 1))
              < (μ.real (B ∩ (A \ t')) + 1) * (δ / (μ.real (B ∩ (A \ t')) + 1)) :=
                mul_lt_mul_of_pos_right h1 hpos
            _ = δ := mul_div_cancel₀ _ (by positivity)
        exact ((abs_integral_le_integral_abs).trans hbound).trans_lt (hconst ▸ hlt)
      have heq := tendsto_nhds_unique hpair_B hunif_B
      simpa only [Measure.restrict_restrict hB] using heq
    have hae_E : η =ᵐ[μ.restrict (A \ t')] g :=
      Integrable.ae_eq_of_forall_setIntegral_eq _ _ hη_int.integrableOn hg_intOn
        fun B hB _ ↦ hset_eq B hB
    exact ⟨t', ht'_sub, ht'_meas, ht'_le, (ae_restrict_iff' hE_meas).1 hae_E⟩
  choose t ht_sub ht_meas ht_le ht_ae using hstep
  have hInter_zero : μ (⋂ n, t n) = 0 := by
    refine le_antisymm ?_ zero_le
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    exact ge_of_tendsto' h0 fun n ↦ (measure_mono (iInter_subset t n)).trans (ht_le n)
  have hnot_Inter : ∀ᵐ x ∂μ, x ∉ ⋂ n, t n := measure_eq_zero_iff_ae_notMem.1 hInter_zero
  filter_upwards [ae_all_iff.2 ht_ae, hnot_Inter] with x hx_all hx_not hxA
  rw [mem_iInter] at hx_not; push Not at hx_not
  obtain ⟨n, hxn⟩ := hx_not
  exact hx_all n ⟨hxA, hxn⟩

/-- Specialization of `ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto` to zero pointwise limits. -/
theorem ae_eq_zero_of_tendsto_toWeakSpace_of_ae_tendsto_zero [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ r)] [r.HolderConjugate s]
    (hs : 1 < s) (hs_top : s ≠ ∞) {A : Set Ω} (hA : MeasurableSet A)
    {ηSeq : ℕ → Lp ℝ r μ} {η : Lp ℝ r μ}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ηSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)))
    (hae : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun k ↦ ηSeq k x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ A → η x = 0 :=
  ae_eq_of_tendsto_toWeakSpace_of_ae_tendsto hs hs_top hA hweak hae

/-- Truncation convergence in `Lp ℝ s μ` (`1 ≤ s < ∞`): if each `uSeq k` agrees a.e. with
`(E k).indicator uBar` for measurable sets `E k` satisfying
`μ ({x | uBar x ≠ 0} \ E k) → 0`, then `uSeq → uBar` strongly in `Lp ℝ s μ`. -/
theorem tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    {uSeq : ℕ → Lp ℝ s μ} (hu : ∀ k, ∀ᵐ x ∂μ, uSeq k x = (E k).indicator uBar x)
    (hmeas : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ E k)) atTop (𝓝 0)) :
    Tendsto uSeq atTop (𝓝 uBar) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hint : Integrable (fun x ↦ |uBar x| ^ s.toReal) μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp uBar).integrable_norm_rpow hs0 hs_top
  have hint_zero :
      Tendsto (fun k ↦ ∫ x in {x | uBar x ≠ 0} \ E k, |uBar x| ^ s.toReal ∂μ) atTop (𝓝 0) :=
    hint.tendsto_setIntegral_nhds_zero hmeas
  have hnorm_eq : ∀ k, ‖uSeq k - uBar‖ ^ s.toReal =
      ∫ x in {x | uBar x ≠ 0} \ E k, |uBar x| ^ s.toReal ∂μ := fun k ↦ by
    have hpow : ∫ x, |(uSeq k - uBar) x| ^ s.toReal ∂μ = ‖uSeq k - uBar‖ ^ s.toReal := by
      simpa [Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hs0 hs_top (uSeq k - uBar)
    rw [← hpow]
    have hnull : NullMeasurableSet ({x | uBar x ≠ 0} \ E k) μ := by
      have hae_ne : NullMeasurableSet {x | uBar x ≠ 0} μ :=
        (Lp.aestronglyMeasurable uBar).aemeasurable.nullMeasurable
          (measurableSet_singleton (0 : ℝ)).compl
      exact hae_ne.diff (hE k).nullMeasurableSet
    rw [← integral_indicator₀ hnull]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (uSeq k) uBar, hu k] with x hsub hux
    rw [hsub, Pi.sub_apply, hux]
    by_cases hxE : x ∈ E k
    · have hnot : x ∉ {x | uBar x ≠ 0} \ E k := fun h ↦ h.2 hxE
      simp [Set.indicator_of_mem hxE, Set.indicator_of_notMem hnot,
        Real.zero_rpow hs_pos.ne']
    · by_cases hxu : uBar x = 0
      · simp [Set.indicator_of_notMem hxE, hxu, Real.zero_rpow hs_pos.ne']
      · have hmem : x ∈ {x | uBar x ≠ 0} \ E k := ⟨hxu, hxE⟩
        simp [Set.indicator_of_notMem hxE, Set.indicator_of_mem hmem]
  have hnorm_zero : Tendsto (fun k ↦ ‖uSeq k - uBar‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ y ^ (s.toReal)⁻¹) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hs_pos.le)
    have hrpow := (hcont.tendsto 0).comp hint_zero
    rw [Real.zero_rpow (inv_ne_zero hs_pos.ne')] at hrpow
    refine hrpow.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [← hnorm_eq k, Real.rpow_rpow_inv (norm_nonneg _) hs_pos.ne']
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm_zero

/-- On a finite measure space, for any `uBar : Lp ℝ s μ` and any sequence `c : ℕ → ℝ` converging
to `0`, the excluded support measure `μ ({x | uBar x ≠ 0} \ {x | c k ≤ |uBar x|})` tends to `0`. -/
theorem tendsto_measure_ne_zero_sdiff_abs_ge [IsFiniteMeasure μ] {s : ℝ≥0∞} (uBar : Lp ℝ s μ)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ {x | c k ≤ |uBar x|})) atTop (𝓝 0) := by
  let S : ℕ → Set Ω := fun n ↦ {x | uBar x ≠ 0} ∩ {x | |uBar x| < 1 / (n + 1 : ℝ)}
  have hS_null : ∀ n, NullMeasurableSet (S n) μ := fun n ↦
    ((Lp.aestronglyMeasurable uBar).aemeasurable.nullMeasurable
      (measurableSet_singleton (0 : ℝ)).compl).inter
      (((continuous_abs.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable uBar).aemeasurable)).nullMeasurable measurableSet_Iio)
  have hS_anti : Antitone S := fun m n hmn x hx ↦
    ⟨hx.1, hx.2.trans_le (one_div_le_one_div_of_le (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩
  have hS_iInter : ⋂ n, S n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [mem_iInter] at hx
    have hpos : 0 < |uBar x| := abs_pos.2 (hx 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hpos
    exact (hx n).2.not_ge hn.le
  have hS_tendsto : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hS_null hS_anti ⟨0, measure_ne_top μ (S 0)⟩
    rwa [hS_iInter, measure_empty] at h
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := ENNReal.tendsto_atTop_zero.1 hS_tendsto ε hε
  have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hpos_n))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsub : {x | uBar x ≠ 0} \ {x | c k ≤ |uBar x|} ⊆ S n := fun x hx ↦
    ⟨hx.1, (lt_of_not_ge hx.2).trans (hN k hk)⟩
  exact (measure_mono hsub).trans (hn n le_rfl)

end WeakConvergenceAndExhaustion

end Papers.arxiv_2107_09340
