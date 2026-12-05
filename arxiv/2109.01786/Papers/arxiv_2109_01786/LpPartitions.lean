module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Simple-Function Subspaces `L_p^0(X)` and Finite-Partition Contractive Projections

This module formalizes simple-function subspaces and partition projections from
Helemskii and Oikhberg (*Free and projective generalized multinormed spaces*, `arXiv:2109.01786v1`):
1. The simple-function subspace `LpSimpleSubmodule` / `LpSimple` (`L_p^0(X)`) inside `Lp 𝕜 p μ`
   for any measure `μ` and any `1 ≤ p ≤ ∞`, including density of `L_p^0(X)` in `L_p(X)`
   (`denseRange_lpSimple_subtype`).
2. Finite measurable partitions (`FiniteMeasPartition`), their subspaces `L^ν`
   (`partitionSubmodule` / `partitionSimpleSubmodule`), linear isometric identifications with
   `PiLp p (fun _ : Fin ν.card ↦ 𝕜)`, and explicit contractive projections `Q^ν` (`Qν` and
   `QνSimple`) for all `[SigmaFinite μ]` and all `1 ≤ p ≤ ∞` (Example 2.3), together with proper
   presentation of `L_p^0(X)` and containment of any finite-dimensional subspace `Z ≤ L_p^0(X)` in
   some `L^ν`.

## Source correspondence

- Section 1 (`L_p^0(X)` inside `L_p(X)`): `LpSimpleSubmodule`, `LpSimple`,
  `denseRange_lpSimple_subtype`, `denseRange_lpSimple_subtypeL`, `nontrivial_lpSimple_iff`.
- Example 2.3 & Section 2 (`Q^ν` and proper presentation): `FiniteMeasPartition`,
  `partitionSubmodule`, `partitionSimpleSubmodule`, `partitionSubmodule_linearIsometryEquiv`,
  `partitionSimpleSubmodule_linearIsometryEquiv`, `Qν`, `QνToSimple`, `QνSimple`,
  `lpSimple_isProperlyPresented`, `exists_partition_norm_Qν_sub_lt`.
- Section 3 (`l:well composed` setup): `exists_partition_le_of_finiteDimensional`,
  `restrict_contractive_proj_to_partition`,
  `exists_partition_contractive_proj_of_finiteDimensional`.

## Formalization notes

None in this section.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_01786

section IndicatorAndSimple

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Indicator of a measurable set `s` in `Lp 𝕜 p μ`, requiring `μ s ≠ ∞` only when `p ≠ ∞`. -/
def indicatorLp (p : ℝ≥0∞) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) (c : 𝕜) : Lp 𝕜 p μ :=
  MemLp.toLp (s.indicator fun _ ↦ c) <| by
    rcases hμs with hμs | rfl
    · exact memLp_indicator_const p hs.nullMeasurableSet c (Or.inr hμs)
    · exact memLp_top_of_bound (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
        ‖c‖ (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])

/-- Almost-everywhere representative of `indicatorLp`. -/
theorem indicatorLp_coeFn {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) (c : 𝕜) :
    ⇑(indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs c) =ᵐ[μ] s.indicator fun _ ↦ c :=
  MemLp.coeFn_toLp _

/-- When `μ s ≠ ∞`, `indicatorLp` coincides with `MeasureTheory.indicatorConstLp`. -/
theorem indicatorLp_eq_indicatorConstLp {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs (Or.inl hμs) c = indicatorConstLp p hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs (Or.inl hμs) c,
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp p hs hμs c) =ᵐ[μ] _)] with ω h1 h2
  exact h1.trans h2.symm

/-- `indicatorLp` at `0` vanishes. -/
@[simp]
theorem indicatorLp_zero {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs (0 : 𝕜) = 0 := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs (0 : 𝕜),
    Lp.coeFn_zero 𝕜 p μ] with ω h1 h2
  rw [h1, h2]; simp

/-- Additivity of `indicatorLp` in the constant. -/
theorem indicatorLp_add {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) (c₁ c₂ : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs (c₁ + c₂) =
      indicatorLp p hs hμs c₁ + indicatorLp p hs hμs c₂ := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs (c₁ + c₂),
    indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c₁,
    indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c₂,
    Lp.coeFn_add (indicatorLp p hs hμs c₁) (indicatorLp p hs hμs c₂)] with ω h12 h1 h2 hadd
  rw [hadd, Pi.add_apply, h12, h1, h2, Set.indicator_add]

/-- Scalar homogeneity of `indicatorLp` in the constant. -/
theorem indicatorLp_smul {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) (a c : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs (a * c) = a • indicatorLp p hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs (a * c),
    indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c,
    Lp.coeFn_smul a (indicatorLp p hs hμs c)] with ω h1 h2 hsmul
  rw [h1, hsmul, Pi.smul_apply, h2]
  by_cases hω : ω ∈ s <;> simp [hω]

/-- `indicatorLp` vanishes on null sets. -/
theorem indicatorLp_of_measure_eq_zero {p : ℝ≥0∞} {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ p = ∞) (h0 : μ s = 0) (c : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs c = 0 := by
  refine Lp.ext ?_
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c, Lp.coeFn_zero 𝕜 p μ,
    measure_eq_zero_iff_ae_notMem.mp h0] with ω h1 h2 hnot
  rw [h1, h2, Set.indicator_of_notMem hnot, Pi.zero_apply]

/-- Norm of `indicatorLp` in `L^∞` when `μ s ≠ 0`. -/
theorem norm_indicatorLp_top {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞ ∨ (∞ : ℝ≥0∞) = ∞) (hpos : μ s ≠ 0) (c : 𝕜) :
    ‖indicatorLp (𝕜 := 𝕜) (μ := μ) ∞ hs hμs c‖ = ‖c‖ := by
  let g := indicatorLp (𝕜 := 𝕜) (μ := μ) ∞ hs hμs c
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound (norm_nonneg c) ?_
    filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c] with ω hω
    rw [hω]; by_cases hmem : ω ∈ s <;> simp [hmem]
  · by_contra hlt
    push Not at hlt
    have hnull := ae_iff.mp
      ((Lp.ae_norm_le_norm_top g).and (indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c))
    have hsub : s ⊆ {ω | ¬ (‖g ω‖ ≤ ‖g‖ ∧ g ω = s.indicator (fun _ ↦ c) ω)} := by
      intro ω hω ⟨h1, h2⟩
      rw [h2, Set.indicator_of_mem hω] at h1; linarith
    exact hpos (measure_mono_null hsub hnull)

/-- Norm of `indicatorLp` for `0 < p < ∞`. -/
theorem norm_indicatorLp {p : ℝ≥0∞} {s : Set α} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : 𝕜) :
    ‖indicatorLp (𝕜 := 𝕜) (μ := μ) p hs (Or.inl hμs) c‖ =
      ‖c‖ * μ.real s ^ (1 / p.toReal) := by
  rw [indicatorLp_eq_indicatorConstLp hs hμs c, norm_indicatorConstLp hp0 hp_top]

variable (𝕜) in
/-- The submodule `L_p^0(X)` of simple functions inside `Lp 𝕜 p μ`. -/
def LpSimpleSubmodule (p : ℝ≥0∞) (μ : Measure α) :
    Submodule 𝕜 (Lp 𝕜 p μ) where
  __ := Lp.simpleFunc 𝕜 p μ
  smul_mem' c f hf := by
    rcases hf with ⟨s, hs⟩
    refine ⟨c • s, ?_⟩
    exact (AEEqFun.smul_mk c (⇑s) s.aestronglyMeasurable).symm.trans (congrArg (c • ·) hs)

variable (𝕜) in
/-- The space `L_p^0(X)` of simple functions in `L_p(X)`. -/
abbrev LpSimple (p : ℝ≥0∞) (μ : Measure α) : Type _ :=
  LpSimpleSubmodule 𝕜 p μ

/-- Membership in `LpSimpleSubmodule 𝕜 p μ` characterizes `MemLp` simple functions. -/
theorem mem_lpSimpleSubmodule_iff {p : ℝ≥0∞} {f : Lp 𝕜 p μ} :
    f ∈ LpSimpleSubmodule 𝕜 p μ ↔
      ∃ (s : SimpleFunc α 𝕜) (hs : MemLp s p μ), f = hs.toLp s := by
  constructor
  · rintro ⟨s, hs⟩
    have hcoe : (s : α → 𝕜) =ᵐ[μ] f :=
      (AEEqFun.coeFn_mk s s.aestronglyMeasurable).symm.trans (by rw [hs])
    have hmem : MemLp s p μ := (Lp.memLp f).ae_eq hcoe.symm
    exact ⟨s, hmem, Lp.ext (hcoe.symm.trans hmem.coeFn_toLp.symm)⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, rfl⟩

/-- Every `MemLp` simple function lies in `LpSimpleSubmodule 𝕜 p μ`. -/
theorem toLp_mem_lpSimpleSubmodule {p : ℝ≥0∞} (s : SimpleFunc α 𝕜)
    (hs : MemLp s p μ) : hs.toLp s ∈ LpSimpleSubmodule 𝕜 p μ :=
  mem_lpSimpleSubmodule_iff.mpr ⟨s, hs, rfl⟩

/-- Every `indicatorLp` lies in `LpSimpleSubmodule 𝕜 p μ`. -/
theorem indicatorLp_mem_lpSimpleSubmodule {p : ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞ ∨ p = ∞) (c : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p hs hμs c ∈ LpSimpleSubmodule 𝕜 p μ := by
  let sf : SimpleFunc α 𝕜 := (SimpleFunc.const α c).piecewise s hs (SimpleFunc.const α 0)
  have hcoe : (sf : α → 𝕜) = s.indicator (fun _ ↦ c) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [sf, hω]
  have hmem : MemLp sf p μ := by
    rw [hcoe]
    rcases hμs with hμs | rfl
    · exact memLp_indicator_const p hs.nullMeasurableSet c (Or.inr hμs)
    · exact memLp_top_of_bound (stronglyMeasurable_const.indicator hs).aestronglyMeasurable
        ‖c‖ (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])
  refine mem_lpSimpleSubmodule_iff.mpr ⟨sf, hmem, Lp.ext ?_⟩
  filter_upwards [indicatorLp_coeFn (𝕜 := 𝕜) (μ := μ) hs hμs c, hmem.coeFn_toLp] with ω h1 h2
  rw [h1, h2, hcoe]

/-- Every `indicatorConstLp` lies in `LpSimpleSubmodule 𝕜 p μ`. -/
theorem indicatorConstLp_mem_lpSimpleSubmodule {p : ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : 𝕜) :
    indicatorConstLp p hs hμs c ∈ LpSimpleSubmodule 𝕜 p μ := by
  rw [← indicatorLp_eq_indicatorConstLp hs hμs c]
  exact indicatorLp_mem_lpSimpleSubmodule hs (Or.inl hμs) c

end IndicatorAndSimple

section SimpleDensity

private theorem norm_rclike_I_le {K : Type*} [RCLike K] : ‖(RCLike.I : K)‖ ≤ 1 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
  · simp [hI]
  · rw [RCLike.norm_I_of_ne_zero fun h0 ↦ by simp [h0] at hI]

private theorem denseRange_lpSimple_top (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) :
    DenseRange (LpSimpleSubmodule 𝕜 ∞ μ).subtype := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  let f_re : Lp ℝ ∞ μ := RCLike.reCLM.compLp f
  let f_im : Lp ℝ ∞ μ := RCLike.imCLM.compLp f
  have approx_real : ∀ u : Lp ℝ ∞ μ,
      ∃ s : SimpleFunc α ℝ, ‖SimpleFunc.toLpTop μ ℝ s - u‖ < ε / 2 := fun u ↦ by
    have hd := (SimpleFunc.denseRange_toLpTop (μ := μ)).closure_range ▸ Set.mem_univ u
    rcases Metric.mem_closure_iff.mp hd (ε / 2) (half_pos hε) with ⟨_, ⟨s, rfl⟩, hdist⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist; exact ⟨s, hdist⟩
  obtain ⟨s₁, hs₁⟩ := approx_real f_re
  obtain ⟨s₂, hs₂⟩ := approx_real f_im
  let s : SimpleFunc α 𝕜 :=
    s₁.map (RCLike.ofReal : ℝ → 𝕜) + (RCLike.I : 𝕜) • s₂.map (RCLike.ofReal : ℝ → 𝕜)
  have hs_mem : MemLp s ∞ μ := s.memLp_top μ
  let g : LpSimple 𝕜 ∞ μ := ⟨hs_mem.toLp s, toLp_mem_lpSimpleSubmodule s hs_mem⟩
  refine ⟨(g : Lp 𝕜 ∞ μ), ⟨g, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hbound : ∀ᵐ ω ∂μ, ‖(g : Lp 𝕜 ∞ μ) ω - f ω‖ ≤
      ‖SimpleFunc.toLpTop μ ℝ s₁ - f_re‖ + ‖SimpleFunc.toLpTop μ ℝ s₂ - f_im‖ := by
    filter_upwards [hs_mem.coeFn_toLp, Lp.coeFn_sub (SimpleFunc.toLpTop μ ℝ s₁) f_re,
      Lp.coeFn_sub (SimpleFunc.toLpTop μ ℝ s₂) f_im,
      SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := ℝ) s₁,
      SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := ℝ) s₂, RCLike.reCLM.coeFn_compLp f,
      RCLike.imCLM.coeFn_compLp f, Lp.ae_norm_le_norm_top (SimpleFunc.toLpTop μ ℝ s₁ - f_re),
      Lp.ae_norm_le_norm_top (SimpleFunc.toLpTop μ ℝ s₂ - f_im)] with
      ω hg hsub1 hsub2 hs1ω hs2ω hreω himω hbd1 hbd2
    have hre_sub : s₁ ω - f_re ω = (SimpleFunc.toLpTop μ ℝ s₁ - f_re) ω := by
      rw [hsub1, Pi.sub_apply, hs1ω]
    have him_sub : s₂ ω - f_im ω = (SimpleFunc.toLpTop μ ℝ s₂ - f_im) ω := by
      rw [hsub2, Pi.sub_apply, hs2ω]
    have hgf : (g : Lp 𝕜 ∞ μ) ω - f ω =
        ((s₁ ω - f_re ω : ℝ) : 𝕜) + (RCLike.I : 𝕜) * ((s₂ ω - f_im ω : ℝ) : 𝕜) := by
      have hgω : (g : Lp 𝕜 ∞ μ) ω = (s₁ ω : 𝕜) + (RCLike.I : 𝕜) * (s₂ ω : 𝕜) := by
        simpa [g, s, smul_eq_mul] using hg
      have hfω : f ω = (f_re ω : 𝕜) + (RCLike.I : 𝕜) * (f_im ω : 𝕜) := by
        rw [hreω, himω]
        change f ω = (RCLike.re (f ω) : 𝕜) + (RCLike.I : 𝕜) * (RCLike.im (f ω) : 𝕜)
        rw [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
      rw [hgω, hfω]; push_cast; ring
    rw [hgf]
    calc ‖((s₁ ω - f_re ω : ℝ) : 𝕜) + (RCLike.I : 𝕜) * ((s₂ ω - f_im ω : ℝ) : 𝕜)‖
        ≤ ‖((s₁ ω - f_re ω : ℝ) : 𝕜)‖ + ‖(RCLike.I : 𝕜) * ((s₂ ω - f_im ω : ℝ) : 𝕜)‖ :=
          norm_add_le _ _
      _ = ‖s₁ ω - f_re ω‖ + ‖(RCLike.I : 𝕜)‖ * ‖s₂ ω - f_im ω‖ := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ ‖s₁ ω - f_re ω‖ + 1 * ‖s₂ ω - f_im ω‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right norm_rclike_I_le (norm_nonneg _))
      _ = ‖(SimpleFunc.toLpTop μ ℝ s₁ - f_re) ω‖ + ‖(SimpleFunc.toLpTop μ ℝ s₂ - f_im) ω‖ := by
          rw [one_mul, hre_sub, him_sub]
      _ ≤ ‖SimpleFunc.toLpTop μ ℝ s₁ - f_re‖ + ‖SimpleFunc.toLpTop μ ℝ s₂ - f_im‖ :=
          add_le_add hbd1 hbd2
  have hle := Lp.norm_top_le_of_ae_bound (add_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
    filter_upwards [Lp.coeFn_sub (g : Lp 𝕜 ∞ μ) f, hbound] with ω hsub hω
    rwa [hsub, Pi.sub_apply]
  linarith

/-- Density of `L_p^0(X)` (`LpSimpleSubmodule`) in `L_p(X)` for all `1 ≤ p ≤ ∞`. -/
theorem denseRange_lpSimple_subtype (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    DenseRange (LpSimpleSubmodule 𝕜 p μ).subtype := by
  by_cases hp : p = ∞
  · subst hp; exact denseRange_lpSimple_top 𝕜 μ
  · intro f
    refine closure_mono ?_ ((Lp.simpleFunc.denseRange (E := 𝕜) (μ := μ) hp) f)
    rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, g.2⟩, rfl⟩

/-- Density of `(LpSimpleSubmodule 𝕜 p μ).subtypeL` in `Lp 𝕜 p μ`. -/
theorem denseRange_lpSimple_subtypeL (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    DenseRange (LpSimpleSubmodule 𝕜 p μ).subtypeL :=
  denseRange_lpSimple_subtype 𝕜 p μ

/-- `LpSimple 𝕜 p μ` is nontrivial iff `Lp 𝕜 p μ` is nontrivial. -/
theorem nontrivial_lpSimple_iff {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Nontrivial (LpSimple 𝕜 p μ) ↔ Nontrivial (Lp 𝕜 p μ) := by
  constructor
  · rintro ⟨⟨x, y, hxy⟩⟩; exact ⟨⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩⟩
  · intro hnt; by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : ∀ f : Lp 𝕜 p μ, f = 0 := fun f ↦
      (denseRange_lpSimple_subtype 𝕜 p μ).induction_on f isClosed_singleton fun x ↦ by
        have hx : x = 0 := Subsingleton.elim x 0; simp [hx]
    obtain ⟨a, b, hab⟩ := hnt; exact hab ((h0 a).trans (h0 b).symm)

end SimpleDensity

section FinitePartitions

variable {α : Type*} [MeasurableSpace α]

/-- A finite measurable partition `ν` of positive-measure sets (finite measure when `p ≠ ∞`). -/
structure FiniteMeasPartition (μ : Measure α) (p : ℝ≥0∞) where
  /-- Number of atoms in the partition. -/
  card : ℕ
  /-- The pairwise disjoint measurable atoms. -/
  sets : Fin card → Set α
  /-- Measurability of each atom. -/
  measurableSet : ∀ i, MeasurableSet (sets i)
  /-- Pairwise disjointness of the atoms. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (sets i) (sets j)
  /-- Positivity of the measure of each atom. -/
  measure_pos : ∀ i, 0 < μ (sets i)
  /-- Each atom has finite measure unless `p = ∞`. -/
  measure_ne_top_or_top : ∀ i, μ (sets i) ≠ ∞ ∨ p = ∞

instance instNonemptyFiniteMeasPartition (μ : Measure α) (p : ℝ≥0∞) :
    Nonempty (FiniteMeasPartition μ p) :=
  ⟨{ card := 0
     sets := Fin.elim0
     measurableSet := fun i ↦ i.elim0
     pairwise_disjoint := fun i ↦ i.elim0
     measure_pos := fun i ↦ i.elim0
     measure_ne_top_or_top := fun i ↦ i.elim0 }⟩

private def atomInd {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {μ : Measure α}
    (ν : FiniteMeasPartition μ p) (i : Fin ν.card) : Lp 𝕜 p μ :=
  indicatorLp p (ν.measurableSet i) (ν.measure_ne_top_or_top i) (1 : 𝕜)

private theorem rpow_rpow_inv {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) : (x ^ r) ^ (1 / r) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hr, Real.rpow_one]

private theorem sum_indicator_mem {M : Type*} [AddCommMonoid M] {p : ℝ≥0∞} {μ : Measure α}
    (ν : FiniteMeasPartition μ p) (f : Fin ν.card → M) {j : Fin ν.card} {ω : α}
    (hj : ω ∈ ν.sets j) :
    (∑ i : Fin ν.card, (ν.sets i).indicator (fun _ ↦ f i) ω) = f j := by
  rw [Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
    (fun hωi ↦ (ν.pairwise_disjoint hij).le_bot ⟨hωi, hj⟩) _)
    (fun h ↦ (h (Finset.mem_univ j)).elim), Set.indicator_of_mem hj]

private theorem sum_indicator_notMem {M : Type*} [AddCommMonoid M] {p : ℝ≥0∞} {μ : Measure α}
    (ν : FiniteMeasPartition μ p) (f : Fin ν.card → M) {ω : α} (hnot : ∀ i, ω ∉ ν.sets i) :
    (∑ i : Fin ν.card, (ν.sets i).indicator (fun _ ↦ f i) ω) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hnot i) _

private def partitionScale (p : ℝ≥0∞) (μ : Measure α) (s : Set α) : ℝ :=
  if p = ∞ then 1 else μ.real s ^ (1 / p.toReal)

private theorem partitionScale_pos (p : ℝ≥0∞) (μ : Measure α) {s : Set α} (hpos : 0 < μ s)
    (hfin : μ s ≠ ∞ ∨ p = ∞) : 0 < partitionScale p μ s := by
  dsimp [partitionScale]; split_ifs with hp
  · exact one_pos
  · exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' (hfin.resolve_right hp)) _

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (μ : Measure α)

/-- The finite-dimensional subspace `L^ν ≤ Lp 𝕜 p μ` spanned by indicators of atoms of `ν`. -/
def partitionSubmodule (ν : FiniteMeasPartition μ p) : Submodule 𝕜 (Lp 𝕜 p μ) :=
  Submodule.span 𝕜 (Set.range (atomInd (𝕜 := 𝕜) ν))

/-- Definitional equality for `partitionSubmodule`. -/
theorem partitionSubmodule_def (ν : FiniteMeasPartition μ p) :
    partitionSubmodule 𝕜 p μ ν =
      Submodule.span 𝕜 (Set.range fun i : Fin ν.card ↦
        indicatorLp p (ν.measurableSet i) (ν.measure_ne_top_or_top i) (1 : 𝕜)) := by
  unfold partitionSubmodule atomInd; rfl

/-- Every atom indicator of `ν` belongs to `partitionSubmodule 𝕜 p μ ν`. -/
theorem indicatorLp_mem_partitionSubmodule (ν : FiniteMeasPartition μ p) (i : Fin ν.card)
    (c : 𝕜) :
    indicatorLp (𝕜 := 𝕜) (μ := μ) p (ν.measurableSet i) (ν.measure_ne_top_or_top i) c ∈
      partitionSubmodule 𝕜 p μ ν := by
  have h : indicatorLp (𝕜 := 𝕜) (μ := μ) p (ν.measurableSet i) (ν.measure_ne_top_or_top i) c =
      c • indicatorLp p (ν.measurableSet i) (ν.measure_ne_top_or_top i) (1 : 𝕜) := by
    rw [← indicatorLp_smul, mul_one]
  rw [h, partitionSubmodule_def]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

/-- Every finite-partition subspace `L^ν` lies in `L_p^0(X)`. -/
theorem partitionSubmodule_le_lpSimpleSubmodule (ν : FiniteMeasPartition μ p) :
    partitionSubmodule 𝕜 p μ ν ≤ LpSimpleSubmodule 𝕜 p μ := by
  rw [partitionSubmodule_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact indicatorLp_mem_lpSimpleSubmodule (ν.measurableSet i) (ν.measure_ne_top_or_top i) (1 : 𝕜)

/-- Every finite-partition subspace `L^ν` is finite-dimensional. -/
instance instFiniteDimensionalPartitionSubmodule (ν : FiniteMeasPartition μ p) :
    FiniteDimensional 𝕜 (partitionSubmodule 𝕜 p μ ν) := by
  rw [partitionSubmodule_def]; exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

/-- The finite-partition subspace `L^ν` viewed inside `LpSimple 𝕜 p μ`. -/
def partitionSimpleSubmodule (ν : FiniteMeasPartition μ p) :
    Submodule 𝕜 (LpSimple 𝕜 p μ) :=
  (partitionSubmodule 𝕜 p μ ν).comap (LpSimpleSubmodule 𝕜 p μ).subtype

/-- Membership in `partitionSimpleSubmodule` reduces to membership in `partitionSubmodule`. -/
@[simp]
theorem mem_partitionSimpleSubmodule_iff (ν : FiniteMeasPartition μ p)
    {f : LpSimple 𝕜 p μ} :
    f ∈ partitionSimpleSubmodule 𝕜 p μ ν ↔ (f : Lp 𝕜 p μ) ∈ partitionSubmodule 𝕜 p μ ν := by
  unfold partitionSimpleSubmodule; rfl

/-- Mapping `partitionSimpleSubmodule` into `Lp 𝕜 p μ` recovers `partitionSubmodule`. -/
theorem map_subtype_partitionSimpleSubmodule (ν : FiniteMeasPartition μ p) :
    (partitionSimpleSubmodule 𝕜 p μ ν).map (LpSimpleSubmodule 𝕜 p μ).subtype =
      partitionSubmodule 𝕜 p μ ν := by
  unfold partitionSimpleSubmodule
  rw [Submodule.map_comap_eq, Submodule.range_subtype,
    inf_of_le_right (partitionSubmodule_le_lpSimpleSubmodule 𝕜 p μ ν)]

/-- `partitionSimpleSubmodule 𝕜 p μ ν` is finite-dimensional. -/
instance instFiniteDimensionalPartitionSimpleSubmodule
    (ν : FiniteMeasPartition μ p) :
    FiniteDimensional 𝕜 (partitionSimpleSubmodule 𝕜 p μ ν) := by
  have hinj : Function.Injective ((LpSimpleSubmodule 𝕜 p μ).subtype.restrict
      (fun _ h ↦ h) : partitionSimpleSubmodule 𝕜 p μ ν →ₗ[𝕜] partitionSubmodule 𝕜 p μ ν) :=
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hxy))
  exact FiniteDimensional.of_injective _ hinj

private theorem coeFn_sum_atomInd (ν : FiniteMeasPartition μ p) (c : Fin ν.card → 𝕜) :
    ⇑(∑ i : Fin ν.card, c i • atomInd (𝕜 := 𝕜) ν i) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin ν.card, (ν.sets i).indicator (fun _ ↦ c i) ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin ν.card,
      atomInd (𝕜 := 𝕜) ν i ω = (ν.sets i).indicator (fun _ ↦ (1 : 𝕜)) ω :=
    ae_all_iff.mpr fun i ↦ indicatorLp_coeFn (ν.measurableSet i) (ν.measure_ne_top_or_top i) 1
  have hsmul : ∀ᵐ ω ∂μ, ∀ i : Fin ν.card,
      (c i • atomInd (𝕜 := 𝕜) ν i) ω = c i • atomInd (𝕜 := 𝕜) ν i ω :=
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (c i) _
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin ν.card ↦ c i • atomInd (𝕜 := 𝕜) ν i), hall, hsmul] with ω hsum hi hsm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsm i, hi i]; by_cases hω : ω ∈ ν.sets i <;> simp [hω]

private theorem norm_sum_atomInd_ne_top [Fact (1 ≤ p)] (ν : FiniteMeasPartition μ p)
    (hp_top : p ≠ ∞) (c : Fin ν.card → 𝕜) :
    ‖∑ i : Fin ν.card, c i • atomInd (𝕜 := 𝕜) ν i‖ ^ p.toReal =
      ∑ i : Fin ν.card, μ.real (ν.sets i) * ‖c i‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let g : Lp 𝕜 p μ := ∑ i : Fin ν.card, c i • atomInd ν i
  have hae : (fun ω ↦ ‖g ω‖ ^ p.toReal) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin ν.card, (ν.sets i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) ω := by
    filter_upwards [coeFn_sum_atomInd 𝕜 p μ ν c] with ω hω
    rw [hω]
    by_cases hex : ∃ j : Fin ν.card, ω ∈ ν.sets j
    · obtain ⟨j, hj⟩ := hex
      rw [sum_indicator_mem ν c hj, sum_indicator_mem ν (fun i ↦ ‖c i‖ ^ p.toReal) hj]
    · push Not at hex
      rw [sum_indicator_notMem ν c hex, sum_indicator_notMem ν (fun i ↦ ‖c i‖ ^ p.toReal) hex,
        norm_zero, Real.zero_rpow hr_pos.ne']
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin ν.card)),
      Integrable (fun ω ↦ (ν.sets i).indicator (fun _ ↦ ‖c i‖ ^ p.toReal) ω) μ := fun i _ ↦
    (integrableOn_const ((ν.measure_ne_top_or_top i).resolve_right hp_top)).integrable_indicator
      (ν.measurableSet i)
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top g, integral_congr_ae hae,
    integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (ν.measurableSet i), smul_eq_mul]

private theorem norm_sum_atomInd_top (ν : FiniteMeasPartition μ ∞) (c : Fin ν.card → 𝕜) :
    ‖∑ i : Fin ν.card, c i • atomInd (𝕜 := 𝕜) ν i‖ = ‖WithLp.toLp ∞ c‖ := by
  let g : Lp 𝕜 ∞ μ := ∑ i : Fin ν.card, c i • atomInd ν i
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound (norm_nonneg (WithLp.toLp ∞ c)) ?_
    filter_upwards [coeFn_sum_atomInd 𝕜 ∞ μ ν c] with ω hω
    rw [hω]
    by_cases hex : ∃ j : Fin ν.card, ω ∈ ν.sets j
    · obtain ⟨j, hj⟩ := hex
      rw [sum_indicator_mem ν c hj]; exact PiLp.norm_apply_le (WithLp.toLp ∞ c) j
    · push Not at hex
      rw [sum_indicator_notMem ν c hex, norm_zero]; exact norm_nonneg _
  · rcases Nat.eq_zero_or_pos ν.card with h0 | hpos
    · have hc0 : WithLp.toLp ∞ c = 0 := by ext i; exact Fin.elim0 (h0 ▸ i)
      rw [hc0, norm_zero]; exact norm_nonneg g
    · have : Nonempty (Fin ν.card) := ⟨⟨0, hpos⟩⟩
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      by_contra hlt; push Not at hlt
      have hnull := ae_iff.mp ((Lp.ae_norm_le_norm_top g).and (coeFn_sum_atomInd 𝕜 ∞ μ ν c))
      have hsub : ν.sets i ⊆ {ω | ¬ (‖g ω‖ ≤ ‖g‖ ∧
          g ω = ∑ j : Fin ν.card, (ν.sets j).indicator (fun _ ↦ c j) ω)} := by
        intro ω hω ⟨h1, h2⟩
        rw [sum_indicator_mem ν c hω] at h2; rw [h2] at h1; linarith
      exact (ν.measure_pos i).ne' (measure_mono_null hsub hnull)

private noncomputable def partitionUnitInd (ν : FiniteMeasPartition μ p) (i : Fin ν.card) :
    Lp 𝕜 p μ :=
  ((partitionScale p μ (ν.sets i))⁻¹ : 𝕜) • atomInd ν i

private theorem partitionUnitInd_mem (ν : FiniteMeasPartition μ p) (i : Fin ν.card) :
    partitionUnitInd 𝕜 p μ ν i ∈ partitionSubmodule 𝕜 p μ ν := by
  rw [partitionSubmodule_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem span_partitionUnitInd (ν : FiniteMeasPartition μ p) :
    Submodule.span 𝕜 (Set.range (partitionUnitInd 𝕜 p μ ν)) = partitionSubmodule 𝕜 p μ ν := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact partitionUnitInd_mem 𝕜 p μ ν i
  · rw [partitionSubmodule_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hs := (partitionScale_pos p μ (ν.measure_pos i) (ν.measure_ne_top_or_top i)).ne'
    have heq : atomInd (𝕜 := 𝕜) ν i =
        (partitionScale p μ (ν.sets i) : 𝕜) • partitionUnitInd 𝕜 p μ ν i := by
      dsimp [partitionUnitInd]
      rw [smul_smul, show (partitionScale p μ (ν.sets i) : 𝕜) *
        ((partitionScale p μ (ν.sets i))⁻¹ : 𝕜) = 1 from by norm_cast; exact mul_inv_cancel₀ hs,
        one_smul]
    change atomInd (𝕜 := 𝕜) ν i ∈ _
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def piLpToPartitionLI [Fact (1 ≤ p)] (ν : FiniteMeasPartition μ p) :
    PiLp p (fun _ : Fin ν.card ↦ 𝕜) →ₗᵢ[𝕜] partitionSubmodule 𝕜 p μ ν where
  toFun d :=
    ⟨∑ i : Fin ν.card, d i • partitionUnitInd 𝕜 p μ ν i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (partitionUnitInd_mem 𝕜 p μ ν i)⟩
  map_add' d₁ d₂ := by ext1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' a d := by ext1; simp [Finset.smul_sum, smul_smul]
  norm_map' d := by
    change ‖∑ i : Fin ν.card, d i • partitionUnitInd 𝕜 p μ ν i‖ = ‖d‖
    let c : Fin ν.card → 𝕜 := fun i ↦ d i * ((partitionScale p μ (ν.sets i))⁻¹ : 𝕜)
    have hrewrite : (∑ i : Fin ν.card, d i • partitionUnitInd 𝕜 p μ ν i) =
        ∑ i : Fin ν.card, c i • atomInd ν i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [partitionUnitInd, c]; rw [smul_smul]
    rw [hrewrite]
    by_cases hp_top : p = ∞
    · subst hp_top
      have hc : c = d := by ext i; simp [c, partitionScale]
      rw [hc, norm_sum_atomInd_top]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      let g : Lp 𝕜 p μ := ∑ i : Fin ν.card, c i • atomInd ν i
      have hpow := norm_sum_atomInd_ne_top 𝕜 p μ ν hp_top c
      have hsum : (∑ i : Fin ν.card, μ.real (ν.sets i) * ‖c i‖ ^ p.toReal) =
          ∑ i : Fin ν.card, ‖d i‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hμi : μ (ν.sets i) ≠ ∞ := (ν.measure_ne_top_or_top i).resolve_right hp_top
        have hμ_pos : 0 < μ.real (ν.sets i) := ENNReal.toReal_pos (ν.measure_pos i).ne' hμi
        have hsc_pos := partitionScale_pos p μ (ν.measure_pos i) (ν.measure_ne_top_or_top i)
        have hs_eq : partitionScale p μ (ν.sets i) = μ.real (ν.sets i) ^ (1 / p.toReal) := by
          dsimp [partitionScale]; exact ite_eq_right_iff.mpr fun h ↦ (hp_top h).elim
        dsimp [c]
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hsc_pos,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hsc_pos.le), hs_eq,
          Real.inv_rpow (Real.rpow_nonneg hμ_pos.le _), ← Real.rpow_mul hμ_pos.le,
          one_div_mul_cancel hr_pos.ne', Real.rpow_one, mul_comm (‖_‖ ^ p.toReal),
          ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
      rw [hsum] at hpow
      change ‖g‖ = ‖d‖
      calc ‖g‖ = (‖g‖ ^ p.toReal) ^ (1 / p.toReal) :=
            (rpow_rpow_inv (norm_nonneg g) hr_pos.ne').symm
        _ = (∑ i : Fin ν.card, ‖d i‖ ^ p.toReal) ^ (1 / p.toReal) := by rw [hpow]
        _ = ‖d‖ := (PiLp.norm_eq_sum hr_pos d).symm

/-- Linear isometric equivalence `L^ν ≃ₗᵢ[𝕜] PiLp p (Fin ν.card)`. -/
def partitionSubmodule_linearIsometryEquiv [Fact (1 ≤ p)] (ν : FiniteMeasPartition μ p) :
    partitionSubmodule 𝕜 p μ ν ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin ν.card ↦ 𝕜) := by
  have hsurj : Function.Surjective (piLpToPartitionLI 𝕜 p μ ν) := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span 𝕜 (Set.range (partitionUnitInd 𝕜 p μ ν)) := by
      rwa [span_partitionUnitInd]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hy'
    refine ⟨WithLp.toLp p c, Subtype.ext ?_⟩
    simpa [piLpToPartitionLI] using hc
  exact LinearIsometryEquiv.symm
    { LinearEquiv.ofBijective (piLpToPartitionLI 𝕜 p μ ν).toLinearMap
        ⟨(piLpToPartitionLI 𝕜 p μ ν).injective, hsurj⟩ with
      norm_map' := (piLpToPartitionLI 𝕜 p μ ν).norm_map }

/-- Linear isometric equivalence `partitionSimpleSubmodule 𝕜 p μ ν ≃ₗᵢ[𝕜] PiLp p (Fin ν.card)`. -/
def partitionSimpleSubmodule_linearIsometryEquiv [Fact (1 ≤ p)]
    (ν : FiniteMeasPartition μ p) :
    partitionSimpleSubmodule 𝕜 p μ ν ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin ν.card ↦ 𝕜) :=
  let eSub : partitionSimpleSubmodule 𝕜 p μ ν ≃ₗᵢ[𝕜] partitionSubmodule 𝕜 p μ ν :=
    { toFun := fun f ↦ ⟨(f.1 : Lp 𝕜 p μ), f.2⟩
      invFun := fun f ↦ ⟨⟨f.1, partitionSubmodule_le_lpSimpleSubmodule 𝕜 p μ ν f.2⟩, f.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  eSub.trans (partitionSubmodule_linearIsometryEquiv 𝕜 p μ ν)

end FinitePartitions

section ContractiveProjections

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α}

/-- Witness subset `B_i ⊆ ν.sets i` with `0 < μ(B_i) < ∞` (equal to `ν.sets i` when `p < ∞`). -/
def partitionWitnessSet [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (i : Fin ν.card) :
    Set α :=
  if p = ∞ then
    (Measure.exists_subset_measure_lt_top (ν.measurableSet i) (ν.measure_pos i)).choose
  else ν.sets i

private theorem partitionWitnessSet_spec [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) :
    let B := partitionWitnessSet ν i
    MeasurableSet B ∧ B ⊆ ν.sets i ∧ 0 < μ B ∧ μ B < ∞ := by
  unfold partitionWitnessSet
  split_ifs with hp
  · exact (Measure.exists_subset_measure_lt_top (ν.measurableSet i) (ν.measure_pos i)).choose_spec
  · exact ⟨ν.measurableSet i, Set.Subset.rfl, ν.measure_pos i,
      ((ν.measure_ne_top_or_top i).resolve_right hp).lt_top⟩

/-- Measurability of `partitionWitnessSet`. -/
theorem partitionWitnessSet_measurableSet [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) : MeasurableSet (partitionWitnessSet ν i) :=
  (partitionWitnessSet_spec ν i).1

/-- `partitionWitnessSet ν i` is a subset of `ν.sets i`. -/
theorem partitionWitnessSet_subset [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) : partitionWitnessSet ν i ⊆ ν.sets i :=
  (partitionWitnessSet_spec ν i).2.1

/-- `partitionWitnessSet ν i` has strictly positive measure. -/
theorem partitionWitnessSet_measure_pos [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) : 0 < μ (partitionWitnessSet ν i) :=
  (partitionWitnessSet_spec ν i).2.2.1

/-- `partitionWitnessSet ν i` has finite measure. -/
theorem partitionWitnessSet_measure_lt_top [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) : μ (partitionWitnessSet ν i) < ∞ :=
  (partitionWitnessSet_spec ν i).2.2.2

/-- When `p ≠ ∞`, `partitionWitnessSet ν i = ν.sets i`. -/
theorem partitionWitnessSet_eq_of_ne_top [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (hp : p ≠ ∞) (i : Fin ν.card) :
    partitionWitnessSet ν i = ν.sets i := by
  unfold partitionWitnessSet; exact ite_eq_right_iff.mpr fun h ↦ (hp h).elim

variable [Fact (1 ≤ p)]

private theorem integrableOn_of_measure_lt_top {s : Set α} (hs : μ s < ∞) (f : Lp 𝕜 p μ) :
    IntegrableOn (f : α → 𝕜) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
  exact ((Lp.memLp f).restrict s).integrable Fact.out

private theorem setIntegral_norm_le_restrict {s : Set α} (hs : μ s < ∞) (f : Lp 𝕜 p μ) :
    let f_s : Lp 𝕜 p (μ.restrict s) := ((Lp.memLp f).restrict s).toLp f
    ∫ ω in s, ‖f ω‖ ∂μ ≤ (μ s ^ (1 - 1 / p.toReal)).toReal * ‖f_s‖ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
  let f_s : Lp 𝕜 p (μ.restrict s) := ((Lp.memLp f).restrict s).toLp f
  have hint_eq : ∫ ω in s, ‖f ω‖ ∂μ = ∫ ω, ‖f_s ω‖ ∂μ.restrict s :=
    integral_congr_ae ((((Lp.memLp f).restrict s).coeFn_toLp).mono fun _ hω ↦ congrArg norm hω.symm)
  rw [hint_eq]
  have h := Lp.integral_norm_le_mul_norm f_s
  rwa [Measure.restrict_apply_univ] at h

private noncomputable def partitionCoeff [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) : Lp 𝕜 p μ →L[𝕜] 𝕜 :=
  let B := partitionWitnessSet ν i
  have hB_lt : μ B < ∞ := partitionWitnessSet_measure_lt_top ν i
  have hB_real_pos : 0 < μ.real B :=
    ENNReal.toReal_pos (partitionWitnessSet_measure_pos ν i).ne' hB_lt.ne
  let lin : Lp 𝕜 p μ →ₗ[𝕜] 𝕜 :=
    { toFun := fun f ↦ ((μ.real B)⁻¹ : 𝕜) * ∫ ω in B, f ω ∂μ
      map_add' := fun f g ↦ by
        have hcongr : ∫ ω in B, (f + g : Lp 𝕜 p μ) ω ∂μ = ∫ ω in B, (f ω + g ω) ∂μ :=
          setIntegral_congr_ae (partitionWitnessSet_measurableSet ν i)
            ((Lp.coeFn_add f g).mono fun ω hω _ ↦ by rw [hω, Pi.add_apply])
        rw [hcongr, integral_add (integrableOn_of_measure_lt_top hB_lt f)
          (integrableOn_of_measure_lt_top hB_lt g), mul_add]
      map_smul' := fun c f ↦ by
        have hcongr : ∫ ω in B, (c • f : Lp 𝕜 p μ) ω ∂μ = ∫ ω in B, c • f ω ∂μ :=
          setIntegral_congr_ae (partitionWitnessSet_measurableSet ν i)
            ((Lp.coeFn_smul c f).mono fun ω hω _ ↦ by rw [hω, Pi.smul_apply])
        rw [hcongr, integral_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring }
  lin.mkContinuous ((μ.real B)⁻¹ * (μ B ^ (1 - 1 / p.toReal)).toReal) fun f ↦ by
    let fB : Lp 𝕜 p (μ.restrict B) := ((Lp.memLp f).restrict B).toLp f
    have hfB_norm : ‖fB‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hint_le : ∫ ω in B, ‖f ω‖ ∂μ ≤ (μ B ^ (1 - 1 / p.toReal)).toReal * ‖f‖ :=
      (setIntegral_norm_le_restrict hB_lt f).trans
        (mul_le_mul_of_nonneg_left hfB_norm ENNReal.toReal_nonneg)
    have hnorm : ‖lin f‖ ≤ (μ.real B)⁻¹ * ∫ ω in B, ‖f ω‖ ∂μ := by
      change ‖((μ.real B)⁻¹ : 𝕜) * ∫ ω in B, f ω ∂μ‖ ≤ _
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hB_real_pos]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.mpr hB_real_pos.le)
    calc ‖lin f‖ ≤ (μ.real B)⁻¹ * ∫ ω in B, ‖f ω‖ ∂μ := hnorm
      _ ≤ (μ.real B)⁻¹ * ((μ B ^ (1 - 1 / p.toReal)).toReal * ‖f‖) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hB_real_pos.le)
      _ = (μ.real B)⁻¹ * (μ B ^ (1 - 1 / p.toReal)).toReal * ‖f‖ := (mul_assoc _ _ _).symm

private theorem partitionCoeff_apply [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (i : Fin ν.card) (f : Lp 𝕜 p μ) :
    partitionCoeff ν i f =
      ((μ.real (partitionWitnessSet ν i))⁻¹ : 𝕜) *
        ∫ ω in partitionWitnessSet ν i, f ω ∂μ :=
  rfl

private theorem partitionCoeff_norm_le_top [SigmaFinite μ] (ν : FiniteMeasPartition μ ∞)
    (i : Fin ν.card) (f : Lp 𝕜 ∞ μ) :
    ‖partitionCoeff ν i f‖ ≤ ‖f‖ := by
  let B := partitionWitnessSet ν i
  have hB_lt : μ B < ∞ := partitionWitnessSet_measure_lt_top ν i
  have hB_real_pos : 0 < μ.real B :=
    ENNReal.toReal_pos (partitionWitnessSet_measure_pos ν i).ne' hB_lt.ne
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 hB_lt.ne
  have hint_le : ‖∫ ω in B, f ω ∂μ‖ ≤ ∫ ω in B, ‖f‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_ae (integrableOn_of_measure_lt_top hB_lt f).norm
        (integrableOn_const hB_lt.ne) (ae_restrict_of_ae (Lp.ae_norm_le_norm_top f))
  have hconst : ∫ _ in B, ‖f‖ ∂μ = μ.real B * ‖f‖ := by rw [setIntegral_const, smul_eq_mul]
  rw [partitionCoeff_apply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hB_real_pos]
  calc (μ.real B)⁻¹ * ‖∫ ω in B, f ω ∂μ‖
      ≤ (μ.real B)⁻¹ * (μ.real B * ‖f‖) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hconst) (inv_nonneg.mpr hB_real_pos.le)
    _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hB_real_pos.ne', one_mul]

private theorem partitionCoeff_norm_rpow_mul_le [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (hp_top : p ≠ ∞) (i : Fin ν.card) (f : Lp 𝕜 p μ) :
    μ.real (ν.sets i) * ‖partitionCoeff ν i f‖ ^ p.toReal ≤
      ∫ ω in ν.sets i, ‖f ω‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [partitionCoeff_apply, partitionWitnessSet_eq_of_ne_top ν hp_top i]
  have hμi : μ (ν.sets i) ≠ ∞ := (ν.measure_ne_top_or_top i).resolve_right hp_top
  have hμ_pos : 0 < μ.real (ν.sets i) := ENNReal.toReal_pos (ν.measure_pos i).ne' hμi
  have hfin : IsFiniteMeasure (μ.restrict (ν.sets i)) := isFiniteMeasure_restrict.2 hμi
  let f_i : Lp 𝕜 p (μ.restrict (ν.sets i)) := ((Lp.memLp f).restrict (ν.sets i)).toLp f
  have hhold : ∫ ω in ν.sets i, ‖f ω‖ ∂μ ≤ μ.real (ν.sets i) ^ (1 - 1 / p.toReal) * ‖f_i‖ := by
    rw [Measure.real_def, ENNReal.toReal_rpow]
    exact setIntegral_norm_le_restrict hμi.lt_top f
  have hcoeff_le : ‖((μ.real (ν.sets i))⁻¹ : 𝕜) * ∫ ω in ν.sets i, f ω ∂μ‖ ≤
      μ.real (ν.sets i) ^ (-1 / p.toReal) * ‖f_i‖ := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hμ_pos]
    calc (μ.real (ν.sets i))⁻¹ * ‖∫ ω in ν.sets i, f ω ∂μ‖
        ≤ (μ.real (ν.sets i))⁻¹ * ∫ ω in ν.sets i, ‖f ω‖ ∂μ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr hμ_pos.le)
      _ ≤ (μ.real (ν.sets i))⁻¹ * (μ.real (ν.sets i) ^ (1 - 1 / p.toReal) * ‖f_i‖) :=
          mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hμ_pos.le)
      _ = ((μ.real (ν.sets i))⁻¹ * μ.real (ν.sets i) ^ (1 - 1 / p.toReal)) * ‖f_i‖ :=
          (mul_assoc _ _ _).symm
      _ = μ.real (ν.sets i) ^ (-1 / p.toReal) * ‖f_i‖ := by
          congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add hμ_pos]; congr 1; ring
  have hrpow_le := Real.rpow_le_rpow (norm_nonneg _) hcoeff_le hr_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hμ_pos.le _) (norm_nonneg _),
    ← Real.rpow_mul hμ_pos.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hr_pos.ne',
    Real.rpow_neg_one] at hrpow_le
  have hfi_pow : ‖f_i‖ ^ p.toReal = ∫ ω in ν.sets i, ‖f ω‖ ^ p.toReal ∂μ := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f_i]
    exact integral_congr_ae
      ((((Lp.memLp f).restrict (ν.sets i)).coeFn_toLp).mono fun _ hω ↦
        congrArg (fun z ↦ ‖z‖ ^ p.toReal) hω)
  calc μ.real (ν.sets i) * ‖((μ.real (ν.sets i))⁻¹ : 𝕜) * ∫ ω in ν.sets i, f ω ∂μ‖ ^ p.toReal
      ≤ μ.real (ν.sets i) * ((μ.real (ν.sets i))⁻¹ * ‖f_i‖ ^ p.toReal) :=
        mul_le_mul_of_nonneg_left hrpow_le hμ_pos.le
    _ = ‖f_i‖ ^ p.toReal := by rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
    _ = ∫ ω in ν.sets i, ‖f ω‖ ^ p.toReal ∂μ := hfi_pow

private theorem sum_setIntegral_norm_rpow_le (ν : FiniteMeasPartition μ p) (hp_top : p ≠ ∞)
    (f : Lp 𝕜 p μ) :
    (∑ i : Fin ν.card, ∫ ω in ν.sets i, ‖f ω‖ ^ p.toReal ∂μ) ≤ ‖f‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hint_f : Integrable (fun ω ↦ ‖f ω‖ ^ p.toReal) μ :=
    (Lp.memLp f).integrable_norm_rpow hp0 hp_top
  calc (∑ i : Fin ν.card, ∫ ω in ν.sets i, ‖f ω‖ ^ p.toReal ∂μ)
      = ∑ i : Fin ν.card, ∫ ω, (ν.sets i).indicator (fun ω ↦ ‖f ω‖ ^ p.toReal) ω ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_indicator (ν.measurableSet i)).symm
    _ = ∫ ω, ∑ i : Fin ν.card, (ν.sets i).indicator (fun ω ↦ ‖f ω‖ ^ p.toReal) ω ∂μ :=
        (integral_finsetSum Finset.univ fun i _ ↦ hint_f.indicator (ν.measurableSet i)).symm
    _ ≤ ∫ ω, ‖f ω‖ ^ p.toReal ∂μ := by
        refine integral_mono (MeasureTheory.integrable_finsetSum _ fun i _ ↦
          hint_f.indicator (ν.measurableSet i)) hint_f fun ω ↦ ?_
        by_cases hex : ∃ j : Fin ν.card, ω ∈ ν.sets j
        · obtain ⟨j, hj⟩ := hex
          rw [Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
            (fun hωi ↦ (ν.pairwise_disjoint hij).le_bot ⟨hωi, hj⟩) _)
            (fun h ↦ (h (Finset.mem_univ j)).elim), Set.indicator_of_mem hj]
        · push Not at hex
          rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hex i) _]
          exact Real.rpow_nonneg (norm_nonneg _) _
    _ = ‖f‖ ^ p.toReal := Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f

variable (𝕜 p μ) in
/-- The explicit contractive finite-partition projection `Q^ν : L_p(μ) → L_p(μ)` for any
`[SigmaFinite μ]` and all `1 ≤ p ≤ ∞`. -/
def Qν [SigmaFinite μ] (ν : FiniteMeasPartition μ p) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  ∑ i : Fin ν.card, (partitionCoeff ν i).smulRight (atomInd ν i)

/-- Formula for `Qν 𝕜 p μ ν f`. -/
theorem Qν_apply [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (f : Lp 𝕜 p μ) :
    Qν 𝕜 p μ ν f =
      ∑ i : Fin ν.card,
        (((μ.real (partitionWitnessSet ν i))⁻¹ : 𝕜) *
          ∫ ω in partitionWitnessSet ν i, f ω ∂μ) •
        indicatorLp p (ν.measurableSet i) (ν.measure_ne_top_or_top i) 1 := by
  unfold Qν; rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.smulRight_apply ..

/-- `Qν 𝕜 p μ ν f` always lies in `partitionSubmodule 𝕜 p μ ν`. -/
theorem Qν_mem_partitionSubmodule [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (f : Lp 𝕜 p μ) : Qν 𝕜 p μ ν f ∈ partitionSubmodule 𝕜 p μ ν := by
  rw [Qν_apply, partitionSubmodule_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `Qν 𝕜 p μ ν f` always lies in `LpSimpleSubmodule 𝕜 p μ`. -/
theorem Qν_mem_lpSimpleSubmodule [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (f : Lp 𝕜 p μ) : Qν 𝕜 p μ ν f ∈ LpSimpleSubmodule 𝕜 p μ :=
  partitionSubmodule_le_lpSimpleSubmodule 𝕜 p μ ν (Qν_mem_partitionSubmodule ν f)

/-- `Qν` is a contraction (`‖Qν‖ ≤ 1`) for all `[SigmaFinite μ]` and all `1 ≤ p ≤ ∞`. -/
theorem opNorm_Qν_le [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    ‖Qν 𝕜 p μ ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  have hqf : Qν 𝕜 p μ ν f = ∑ i : Fin ν.card, partitionCoeff ν i f • atomInd ν i := by
    unfold Qν; rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ ContinuousLinearMap.smulRight_apply ..
  rw [hqf]
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [norm_sum_atomInd_top]
    rcases Nat.eq_zero_or_pos ν.card with h0 | hpos
    · have hc0 : (WithLp.toLp ∞ fun i : Fin ν.card ↦ partitionCoeff ν i f) = 0 := by
        ext i; exact Fin.elim0 (h0 ▸ i)
      rw [hc0, norm_zero]; exact norm_nonneg f
    · have : Nonempty (Fin ν.card) := ⟨⟨0, hpos⟩⟩
      rw [PiLp.norm_eq_ciSup]; exact ciSup_le fun i ↦ partitionCoeff_norm_le_top ν i f
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let s : Lp 𝕜 p μ := ∑ i : Fin ν.card, partitionCoeff ν i f • atomInd ν i
    have hpow := norm_sum_atomInd_ne_top 𝕜 p μ ν hp_top (fun i ↦ partitionCoeff ν i f)
    have hsum_le : (∑ i : Fin ν.card, μ.real (ν.sets i) * ‖partitionCoeff ν i f‖ ^ p.toReal) ≤
        ‖f‖ ^ p.toReal :=
      (Finset.sum_le_sum fun i _ ↦ partitionCoeff_norm_rpow_mul_le ν hp_top i f).trans
        (sum_setIntegral_norm_rpow_le ν hp_top f)
    rw [← hpow] at hsum_le
    change ‖s‖ ≤ ‖f‖
    calc ‖s‖ = (‖s‖ ^ p.toReal) ^ (1 / p.toReal) :=
          (rpow_rpow_inv (norm_nonneg s) hr_pos.ne').symm
      _ ≤ (‖f‖ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg s) _) hsum_le
            (one_div_pos.mpr hr_pos).le
      _ = ‖f‖ := rpow_rpow_inv (norm_nonneg f) hr_pos.ne'

/-- `Qν` fixes each atom indicator `indicatorLp` of `ν`. -/
theorem Qν_apply_indicatorLp [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    (j : Fin ν.card) :
    Qν 𝕜 p μ ν (indicatorLp p (ν.measurableSet j) (ν.measure_ne_top_or_top j) (1 : 𝕜)) =
      indicatorLp p (ν.measurableSet j) (ν.measure_ne_top_or_top j) (1 : 𝕜) := by
  rw [Qν_apply]
  have hcoeff : ∀ i : Fin ν.card,
      (((μ.real (partitionWitnessSet ν i))⁻¹ : 𝕜) *
        ∫ ω in partitionWitnessSet ν i, atomInd (𝕜 := 𝕜) ν j ω ∂μ) =
      if i = j then (1 : 𝕜) else 0 := by
    intro i
    let Bi := partitionWitnessSet ν i
    have hBi_real_pos : 0 < μ.real Bi := ENNReal.toReal_pos
      (partitionWitnessSet_measure_pos ν i).ne' (partitionWitnessSet_measure_lt_top ν i).ne
    have hint : ∫ ω in partitionWitnessSet ν i, atomInd (𝕜 := 𝕜) ν j ω ∂μ =
        (μ.real (ν.sets j ∩ Bi) : 𝕜) := by
      have hcongr : ∫ ω in Bi, atomInd (𝕜 := 𝕜) ν j ω ∂μ =
          ∫ ω in Bi, (ν.sets j).indicator (fun _ ↦ (1 : 𝕜)) ω ∂μ :=
        setIntegral_congr_ae (partitionWitnessSet_measurableSet ν i)
          ((indicatorLp_coeFn (ν.measurableSet j) (ν.measure_ne_top_or_top j) 1).mono
            fun _ hω _ ↦ hω)
      change ∫ ω in Bi, atomInd (𝕜 := 𝕜) ν j ω ∂μ = (μ.real (ν.sets j ∩ Bi) : 𝕜)
      rw [hcongr, integral_indicator_const _ (ν.measurableSet j),
        measureReal_restrict_apply (ν.measurableSet j), RCLike.real_smul_eq_coe_mul, mul_one]
    rw [hint]
    change ((μ.real Bi)⁻¹ : 𝕜) * (μ.real (ν.sets j ∩ Bi) : 𝕜) = if i = j then (1 : 𝕜) else 0
    split_ifs with hij
    · subst hij
      rw [Set.inter_eq_right.mpr (partitionWitnessSet_subset ν i)]
      norm_cast; exact inv_mul_cancel₀ hBi_real_pos.ne'
    · have hinter : ν.sets j ∩ Bi = ∅ := by
        rw [Set.inter_comm]
        exact Set.disjoint_iff_inter_eq_empty.mp
          ((ν.pairwise_disjoint hij).mono_left (partitionWitnessSet_subset ν i))
      simp [hinter]
  have hcongr : (∑ i : Fin ν.card,
      (((μ.real (partitionWitnessSet ν i))⁻¹ : 𝕜) *
        ∫ ω in partitionWitnessSet ν i, atomInd (𝕜 := 𝕜) ν j ω ∂μ) • atomInd (𝕜 := 𝕜) ν i) =
      ∑ i : Fin ν.card, (if i = j then (1 : 𝕜) else 0) • atomInd (𝕜 := 𝕜) ν i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
  change (∑ i : Fin ν.card,
      (((μ.real (partitionWitnessSet ν i))⁻¹ : 𝕜) *
        ∫ ω in partitionWitnessSet ν i, atomInd (𝕜 := 𝕜) ν j ω ∂μ) • atomInd (𝕜 := 𝕜) ν i) =
      atomInd (𝕜 := 𝕜) ν j
  rw [hcongr, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp

/-- `Qν` acts as the identity on `partitionSubmodule 𝕜 p μ ν`. -/
@[simp]
theorem Qν_apply_of_mem [SigmaFinite μ] (ν : FiniteMeasPartition μ p) {f : Lp 𝕜 p μ}
    (hf : f ∈ partitionSubmodule 𝕜 p μ ν) :
    Qν 𝕜 p μ ν f = f := by
  rw [partitionSubmodule_def] at hf
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
    (fun c x _ hx ↦ by rw [map_smul, hx]) hf
  rintro _ ⟨i, rfl⟩; exact Qν_apply_indicatorLp ν i

/-- `Qν` is idempotent: `(Qν 𝕜 p μ ν).comp (Qν 𝕜 p μ ν) = Qν 𝕜 p μ ν`. -/
@[simp]
theorem Qν_comp_Qν [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    (Qν 𝕜 p μ ν).comp (Qν 𝕜 p μ ν) = Qν 𝕜 p μ ν := by
  ext1 f; exact Qν_apply_of_mem ν (Qν_mem_partitionSubmodule ν f)

/-- The range of `Qν` equals `partitionSubmodule 𝕜 p μ ν`. -/
theorem range_Qν [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    LinearMap.range (Qν 𝕜 p μ ν).toLinearMap = partitionSubmodule 𝕜 p μ ν :=
  le_antisymm (by rintro _ ⟨f, rfl⟩; exact Qν_mem_partitionSubmodule ν f)
    fun f hf ↦ ⟨f, Qν_apply_of_mem ν hf⟩

/-- `Qν f = f` iff `f ∈ partitionSubmodule 𝕜 p μ ν`. -/
theorem Qν_eq_self_iff [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (f : Lp 𝕜 p μ) :
    Qν 𝕜 p μ ν f = f ↔ f ∈ partitionSubmodule 𝕜 p μ ν :=
  ⟨fun h ↦ h ▸ Qν_mem_partitionSubmodule ν f, Qν_apply_of_mem ν⟩

variable (𝕜 p μ) in
/-- Corestriction of `Qν` into `LpSimple 𝕜 p μ`. -/
def QνToSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    Lp 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ :=
  (Qν 𝕜 p μ ν).codRestrict (LpSimpleSubmodule 𝕜 p μ) (Qν_mem_lpSimpleSubmodule ν)

/-- Coercing `QνToSimple` to `Lp 𝕜 p μ` recovers `Qν`. -/
@[simp]
theorem coe_QνToSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (f : Lp 𝕜 p μ) :
    ((QνToSimple 𝕜 p μ ν f : LpSimple 𝕜 p μ) : Lp 𝕜 p μ) = Qν 𝕜 p μ ν f := by
  unfold QνToSimple; rfl

/-- `QνToSimple` is contractive (`‖QνToSimple‖ ≤ 1`). -/
theorem opNorm_QνToSimple_le [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    ‖QνToSimple 𝕜 p μ ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]; change ‖Qν 𝕜 p μ ν f‖ ≤ ‖f‖
  exact ((Qν 𝕜 p μ ν).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) (opNorm_Qν_le ν))

variable (𝕜 p μ) in
/-- Contractive projection `QνSimple : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ`. -/
def QνSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ :=
  (QνToSimple 𝕜 p μ ν).comp (LpSimpleSubmodule 𝕜 p μ).subtypeL

/-- Evaluation of `QνSimple` in terms of `QνToSimple`. -/
theorem QνSimple_apply [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (f : LpSimple 𝕜 p μ) :
    QνSimple 𝕜 p μ ν f = QνToSimple 𝕜 p μ ν (f : Lp 𝕜 p μ) := by
  unfold QνSimple; rfl

/-- Coercing `QνSimple` to `Lp 𝕜 p μ` recovers `Qν`. -/
@[simp]
theorem coe_QνSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) (f : LpSimple 𝕜 p μ) :
    ((QνSimple 𝕜 p μ ν f : LpSimple 𝕜 p μ) : Lp 𝕜 p μ) = Qν 𝕜 p μ ν f := by
  unfold QνSimple QνToSimple; rfl

/-- `QνSimple` is contractive (`‖QνSimple‖ ≤ 1`). -/
theorem opNorm_QνSimple_le [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    ‖QνSimple 𝕜 p μ ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact ((QνToSimple 𝕜 p μ ν).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (opNorm_QνToSimple_le ν))

/-- `QνSimple` acts as the identity on `partitionSimpleSubmodule 𝕜 p μ ν`. -/
@[simp]
theorem QνSimple_apply_of_mem [SigmaFinite μ] (ν : FiniteMeasPartition μ p)
    {f : LpSimple 𝕜 p μ} (hf : f ∈ partitionSimpleSubmodule 𝕜 p μ ν) :
    QνSimple 𝕜 p μ ν f = f :=
  Subtype.ext ((coe_QνSimple ν f).trans
    (Qν_apply_of_mem ν ((mem_partitionSimpleSubmodule_iff 𝕜 p μ ν).mp hf)))

/-- `QνSimple` is idempotent. -/
@[simp]
theorem QνSimple_comp_QνSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    (QνSimple 𝕜 p μ ν).comp (QνSimple 𝕜 p μ ν) = QνSimple 𝕜 p μ ν := by
  ext1 f; refine Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, coe_QνSimple]
  exact Qν_apply_of_mem ν (Qν_mem_partitionSubmodule ν (f : Lp 𝕜 p μ))

/-- The range of `QνSimple` equals `partitionSimpleSubmodule 𝕜 p μ ν`. -/
theorem range_QνSimple [SigmaFinite μ] (ν : FiniteMeasPartition μ p) :
    LinearMap.range (QνSimple 𝕜 p μ ν).toLinearMap = partitionSimpleSubmodule 𝕜 p μ ν := by
  refine le_antisymm ?_ fun f hf ↦ ⟨f, QνSimple_apply_of_mem ν hf⟩
  rintro _ ⟨f, rfl⟩
  rw [mem_partitionSimpleSubmodule_iff]
  exact (coe_QνSimple ν f) ▸ Qν_mem_partitionSubmodule ν (f : Lp 𝕜 p μ)

/-- **Proper presentation** of `L_p^0(X)`: any finite family of functions in `LpSimple 𝕜 p μ`
lies in a common finite-partition subspace `L^ν`. -/
theorem lpSimple_isProperlyPresented {N : ℕ} (f : Fin N → LpSimple 𝕜 p μ) :
    ∃ ν : FiniteMeasPartition μ p, ∀ k : Fin N, f k ∈ partitionSimpleSubmodule 𝕜 p μ ν := by
  classical
  have hrep : ∀ k : Fin N, ∃ s : SimpleFunc α 𝕜, ∃ hs : MemLp s p μ,
      (f k : Lp 𝕜 p μ) = hs.toLp s := fun k ↦ mem_lpSimpleSubmodule_iff.mp (f k).2
  choose s hs hfeq using hrep
  let R : Finset (Fin N → 𝕜) := Fintype.piFinset fun k ↦ (s k).range
  let A : (Fin N → 𝕜) → Set α := fun v ↦ ⋂ k : Fin N, (s k) ⁻¹' {v k}
  let V : Finset (Fin N → 𝕜) := (R.erase 0).filter fun v ↦ 0 < μ (A v)
  let e : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hA_disj : Pairwise fun i j : Fin V.card ↦ Disjoint (A (e i).1) (A (e j).1) := by
    intro i j hij; rw [Set.disjoint_left]; intro ω hωi hωj
    apply hij; apply e.injective; apply Subtype.ext; ext k
    exact (Set.mem_iInter.mp hωi k).symm.trans (Set.mem_iInter.mp hωj k)
  have hA_fin : ∀ i : Fin V.card, μ (A (e i).1) ≠ ∞ ∨ p = ∞ := by
    intro i; by_cases hp_top : p = ∞
    · exact Or.inr hp_top
    · refine Or.inl ?_
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (e i).2).1).1
      exact (lt_of_le_of_lt (measure_mono (Set.iInter_subset _ k))
        (SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hp_top (s k) (hs k)
          ((e i).1 k) hk)).ne
  let ν : FiniteMeasPartition μ p :=
    { card := V.card
      sets := fun i ↦ A (e i).1
      measurableSet := fun i ↦
        MeasurableSet.iInter fun k ↦ (s k).measurableSet_preimage {(e i).1 k}
      pairwise_disjoint := hA_disj
      measure_pos := fun i ↦ (Finset.mem_filter.mp (e i).2).2
      measure_ne_top_or_top := hA_fin }
  refine ⟨ν, fun k ↦ ?_⟩
  rw [mem_partitionSimpleSubmodule_iff]
  let S : α → (Fin N → 𝕜) := fun ω j ↦ s j ω
  let T : Finset (Fin N → 𝕜) := (R.erase 0).filter fun v ↦ μ (A v) = 0
  let Z0 : Set α := ⋃ v ∈ T, A v
  have hZ0 : μ Z0 = 0 := nonpos_iff_eq_zero.mp <|
    (measure_biUnion_finset_le T A).trans_eq
      (Finset.sum_eq_zero fun v hv ↦ (Finset.mem_filter.mp hv).2)
  have heq : (f k : Lp 𝕜 p μ) = ∑ i : Fin V.card, ((e i).1 k) • atomInd ν i := by
    refine Lp.ext ?_
    filter_upwards [hfeq k ▸ (hs k).coeFn_toLp,
      coeFn_sum_atomInd 𝕜 p μ ν (fun i ↦ (e i).1 k),
      measure_eq_zero_iff_ae_notMem.mp hZ0] with ω hsk hsum hnotZ
    rw [hsk, hsum]
    by_cases hS0 : S ω = 0
    · have hsk0 : s k ω = 0 := congrFun hS0 k
      rw [hsk0]
      symm
      refine sum_indicator_notMem ν _ fun i hωi ↦ ?_
      apply (Finset.mem_erase.mp (Finset.mem_filter.mp (e i).2).1).1
      ext j; exact (Set.mem_iInter.mp hωi j : s j ω = (e i).1 j).symm.trans (congrFun hS0 j)
    · have hSR : S ω ∈ R.erase 0 := Finset.mem_erase.mpr
        ⟨hS0, Fintype.mem_piFinset.mpr fun j ↦ SimpleFunc.mem_range_self _ _⟩
      have hωS : ω ∈ A (S ω) := Set.mem_iInter.mpr fun _ ↦ rfl
      have hposS : 0 < μ (A (S ω)) := by
        by_contra hle; rw [not_lt, nonpos_iff_eq_zero] at hle
        exact hnotZ (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hSR, hle⟩) hωS)
      let i₀ : Fin V.card := e.symm ⟨S ω, Finset.mem_filter.mpr ⟨hSR, hposS⟩⟩
      have hi₀_eq : (e i₀).1 = S ω := congrArg Subtype.val (e.apply_symm_apply _)
      have hωi₀ : ω ∈ ν.sets i₀ := by simpa [ν, hi₀_eq] using hωS
      rw [sum_indicator_mem ν (fun i ↦ (e i).1 k) hωi₀, hi₀_eq]
  rw [heq, partitionSubmodule_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Approximation of any finite tuple in `Lp 𝕜 p μ` by `Qν`: given `δ > 0`, there is `ν` with
`‖Qν 𝕜 p μ ν (ξ k) - ξ k‖ < δ` for all `k`. -/
theorem exists_partition_norm_Qν_sub_lt [SigmaFinite μ] {n : ℕ} (ξ : Fin n → Lp 𝕜 p μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : FiniteMeasPartition μ p, ∀ k : Fin n, ‖Qν 𝕜 p μ ν (ξ k) - ξ k‖ < δ := by
  have happrox : ∀ k : Fin n, ∃ η : LpSimple 𝕜 p μ, ‖(η : Lp 𝕜 p μ) - ξ k‖ < δ / 3 := by
    intro k
    have hd := (denseRange_lpSimple_subtype 𝕜 p μ).closure_range ▸ Set.mem_univ (ξ k)
    rcases Metric.mem_closure_iff.mp hd (δ / 3) (by linarith) with ⟨_, ⟨η, rfl⟩, hdist⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist; exact ⟨η, hdist⟩
  choose η hη using happrox
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented η
  refine ⟨ν, fun k ↦ ?_⟩
  have hη_mem : (η k : Lp 𝕜 p μ) ∈ partitionSubmodule 𝕜 p μ ν :=
    (mem_partitionSimpleSubmodule_iff 𝕜 p μ ν).mp (hν k)
  have hdecomp : Qν 𝕜 p μ ν (ξ k) - ξ k =
      Qν 𝕜 p μ ν (ξ k - (η k : Lp 𝕜 p μ)) - (ξ k - (η k : Lp 𝕜 p μ)) := by
    rw [map_sub, Qν_apply_of_mem ν hη_mem]; abel
  have hnorm_sub : ‖ξ k - (η k : Lp 𝕜 p μ)‖ < δ / 3 := by rw [norm_sub_rev]; exact hη k
  rw [hdecomp]
  calc ‖Qν 𝕜 p μ ν (ξ k - (η k : Lp 𝕜 p μ)) - (ξ k - (η k : Lp 𝕜 p μ))‖
      ≤ ‖Qν 𝕜 p μ ν (ξ k - (η k : Lp 𝕜 p μ))‖ + ‖ξ k - (η k : Lp 𝕜 p μ)‖ := norm_sub_le _ _
    _ ≤ 1 * ‖ξ k - (η k : Lp 𝕜 p μ)‖ + ‖ξ k - (η k : Lp 𝕜 p μ)‖ :=
        add_le_add ((Qν 𝕜 p μ ν).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (opNorm_Qν_le ν) (norm_nonneg _))) le_rfl
    _ < δ := by linarith

/-- Every finite-dimensional subspace `Z ≤ LpSimple 𝕜 p μ` is contained in some `L^ν`. -/
theorem exists_partition_le_of_finiteDimensional (Z : Submodule 𝕜 (LpSimple 𝕜 p μ))
    [FiniteDimensional 𝕜 Z] :
    ∃ ν : FiniteMeasPartition μ p, Z ≤ partitionSimpleSubmodule 𝕜 p μ ν := by
  let b := Module.finBasis 𝕜 Z
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented (fun i ↦ (b i : LpSimple 𝕜 p μ))
  refine ⟨ν, fun z hz ↦ ?_⟩
  have hz_val : z = ∑ i, b.repr ⟨z, hz⟩ i • (b i : LpSimple 𝕜 p μ) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr ⟨z, hz⟩).symm
  rw [hz_val]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hν i)

/-- Restricting a contractive projection `P` on `LpSimple 𝕜 p μ` whose range lies in `L^ν` to a
contractive projection on `L^ν` with isometrically equivalent range. -/
def restrict_contractive_proj_to_partition (ν : FiniteMeasPartition μ p)
    (P : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ)
    (hP_norm : ‖P‖ ≤ 1) (hP_idem : P.comp P = P)
    (hP_range : LinearMap.range P.toLinearMap ≤ partitionSimpleSubmodule 𝕜 p μ ν) :
    { Pν : partitionSimpleSubmodule 𝕜 p μ ν →L[𝕜] partitionSimpleSubmodule 𝕜 p μ ν //
      ‖Pν‖ ≤ 1 ∧ Pν.comp Pν = Pν ∧
        Nonempty (LinearMap.range P.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Pν.toLinearMap) } := by
  let Lν := partitionSimpleSubmodule 𝕜 p μ ν
  let Pν : Lν →L[𝕜] Lν :=
    (P.comp Lν.subtypeL).codRestrict Lν fun x ↦ hP_range ⟨x.1, rfl⟩
  have hPν_norm : ‖Pν‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (P.le_opNorm x.1).trans (mul_le_of_le_one_left (norm_nonneg _) hP_norm)
  have hPν_idem : Pν.comp Pν = Pν := by
    ext1 x; apply Subtype.ext
    exact congrArg (fun T : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ ↦ T x.1) hP_idem
  let e : LinearMap.range P.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Pν.toLinearMap :=
    { toFun := fun y ↦ ⟨⟨y.1, hP_range y.2⟩, ⟨⟨y.1, hP_range y.2⟩, Subtype.ext <| by
        obtain ⟨x, hxy⟩ := y.2; change P y.1 = y.1; rw [← hxy]
        exact congrArg (fun T : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ ↦ T x) hP_idem⟩⟩
      invFun := fun y ↦ ⟨y.1.1, by obtain ⟨x, hxy⟩ := y.2; exact ⟨x.1, congrArg Subtype.val hxy⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  exact ⟨Pν, hPν_norm, hPν_idem, ⟨e⟩⟩

/-- Every finite-dimensional subspace `Z ≤ LpSimple 𝕜 p μ` complemented by a contractive
projection embeds isometrically as a contractively complemented subspace of `PiLp p (Fin m)`. -/
theorem exists_partition_contractive_proj_of_finiteDimensional
    (Z : Submodule 𝕜 (LpSimple 𝕜 p μ)) [FiniteDimensional 𝕜 Z]
    (P : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ)
    (hP_norm : ‖P‖ ≤ 1) (hP_idem : P.comp P = P)
    (hP_range : LinearMap.range P.toLinearMap = Z) :
    ∃ (ν : FiniteMeasPartition μ p)
      (Pπ : PiLp p (fun _ : Fin ν.card ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin ν.card ↦ 𝕜)),
      ‖Pπ‖ ≤ 1 ∧ Pπ.comp Pπ = Pπ ∧
        Nonempty (Z ≃ₗᵢ[𝕜] LinearMap.range Pπ.toLinearMap) := by
  obtain ⟨ν, hZ⟩ := exists_partition_le_of_finiteDimensional Z
  obtain ⟨Pν, hPν_norm, hPν_idem, ⟨e₁⟩⟩ :=
    restrict_contractive_proj_to_partition ν P hP_norm hP_idem (hP_range ▸ hZ)
  let eL := partitionSimpleSubmodule_linearIsometryEquiv 𝕜 p μ ν
  let Pπ : PiLp p (fun _ : Fin ν.card ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin ν.card ↦ 𝕜) :=
    eL.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Pν.comp eL.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hPπ_apply : ∀ v, Pπ v = eL (Pν (eL.symm v)) := fun v ↦ rfl
  have hPπ_norm : ‖Pπ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, hPπ_apply, eL.norm_map]
    exact (Pν.le_opNorm (eL.symm v)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hPν_norm).trans_eq (eL.symm.norm_map v))
  have hPπ_idem : Pπ.comp Pπ = Pπ := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, hPπ_apply, hPπ_apply, eL.symm_apply_apply]
    exact congrArg eL (congrArg (fun T : _ →L[𝕜] _ ↦ T (eL.symm v)) hPν_idem)
  let eZ : Z ≃ₗᵢ[𝕜] LinearMap.range P.toLinearMap :=
    { toFun := fun z ↦ ⟨z.1, hP_range ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, hP_range ▸ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let e₂ : LinearMap.range Pν.toLinearMap ≃ₗᵢ[𝕜] LinearMap.range Pπ.toLinearMap :=
    { toFun := fun y ↦ ⟨eL y.1, by
        obtain ⟨x, hxy⟩ := y.2; refine ⟨eL x, ?_⟩
        change Pπ (eL x) = eL y.1
        rw [hPπ_apply, eL.symm_apply_apply]
        exact congrArg eL hxy⟩
      invFun := fun y ↦ ⟨eL.symm y.1, by
        obtain ⟨x, hxy⟩ := y.2; refine ⟨eL.symm x, eL.injective ?_⟩
        rw [eL.apply_symm_apply]; exact hxy⟩
      left_inv := fun _ ↦ by ext1; simp
      right_inv := fun _ ↦ by ext1; simp
      map_add' := fun _ _ ↦ by ext1; simp
      map_smul' := fun _ _ ↦ by ext1; simp
      norm_map' := fun y ↦ eL.norm_map y.1 }
  exact ⟨ν, Pπ, hPπ_norm, hPπ_idem, ⟨(eZ.trans e₁).trans e₂⟩⟩

end ContractiveProjections

end Papers.arxiv_2109_01786

end
