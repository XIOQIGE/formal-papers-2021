module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.Measurability
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weak-$*$ Differentiation of Absolutely Continuous Curves

Develops pointwise weak-$*$ derivatives `HasWeakStarDerivAt`, canonical selector
`weakStarDeriv`, a.e. weak-$*$ differentiability for absolutely continuous curves valued in the
dual of a separable Banach space, Gelfand integration by parts, and equality of `‖γ'(t)‖` with
metric derivative and arclength derivative.

## Main declarations

- `Papers.arxiv_2106_15449.HasWeakStarDerivAt`, `Papers.arxiv_2106_15449.weakStarDeriv`.
- `Papers.arxiv_2106_15449.ae_hasWeakStarDerivAt_weakStarDeriv`,
  `Papers.arxiv_2106_15449.isWeakStarMeasurableOn_weakStarDeriv`,
  `Papers.arxiv_2106_15449.exists_weakStarDeriv_of_absolutelyContinuousOnInterval`.
- `Papers.arxiv_2106_15449.gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn`,
  `Papers.arxiv_2106_15449.gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn_weakStarDeriv`.
- `Papers.arxiv_2106_15449.ae_norm_weakStarDeriv_eq_metricDerivative_and_deriv_length`.

## Source correspondence

Corresponds to Section 2.3 of `main.tex` (`arXiv:2106.15449v1`): Lemma 2.4,
Lemma 2.5, and Lemma 2.7.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Interval NNReal

namespace Papers.arxiv_2106_15449

/-! ### 3. Absolutely continuous curves in dual Banach spaces (Section 2.3) -/

section WeakStarDerivDefs

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A curve `γ : ℝ → StrongDual ℝ Y` is **weak-$*$ differentiable** at `t : ℝ` with weak-$*$
derivative `vStar : StrongDual ℝ Y` if `s ↦ γ s y` has derivative `vStar y` at `t` for every
`y : Y`. -/
@[expose] def HasWeakStarDerivAt (γ : ℝ → StrongDual ℝ Y) (vStar : StrongDual ℝ Y) (t : ℝ) : Prop :=
  ∀ y : Y, HasDerivAt (fun s ↦ γ s y) (vStar y) t

theorem hasWeakStarDerivAt_def (γ : ℝ → StrongDual ℝ Y) (vStar : StrongDual ℝ Y) (t : ℝ) :
    HasWeakStarDerivAt γ vStar t = (∀ y : Y, HasDerivAt (fun s ↦ γ s y) (vStar y) t) := rfl

@[simp, grind =]
theorem hasWeakStarDerivAt_iff {γ : ℝ → StrongDual ℝ Y} {vStar : StrongDual ℝ Y} {t : ℝ} :
    HasWeakStarDerivAt γ vStar t ↔ ∀ y : Y, HasDerivAt (fun s ↦ γ s y) (vStar y) t := Iff.rfl

/-- Uniqueness of weak-$*$ derivatives. -/
theorem HasWeakStarDerivAt.unique {γ : ℝ → StrongDual ℝ Y} {vStar₁ vStar₂ : StrongDual ℝ Y} {t : ℝ}
    (h₁ : HasWeakStarDerivAt γ vStar₁ t) (h₂ : HasWeakStarDerivAt γ vStar₂ t) :
    vStar₁ = vStar₂ :=
  ContinuousLinearMap.ext fun y ↦ (h₁ y).unique (h₂ y)

/-- Characterization of `HasWeakStarDerivAt` via scalar difference quotients as `h → 0`,
`h ≠ 0`. -/
theorem hasWeakStarDerivAt_iff_tendsto_slope {γ : ℝ → StrongDual ℝ Y} {vStar : StrongDual ℝ Y}
    {t : ℝ} :
    HasWeakStarDerivAt γ vStar t ↔
      ∀ y : Y, Tendsto (fun h : ℝ ↦ (h⁻¹ • (γ (t + h) - γ t)) y) (𝓝[≠] 0) (𝓝 (vStar y)) := by
  have hmap₁ : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.2
      ⟨Tendsto.mono_left (by simpa using ((continuous_const_add t).continuousAt (x := 0)).tendsto)
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun h hh ↦ by simpa using hh⟩
  have hmap₂ : Tendsto (fun s : ℝ ↦ s - t) (𝓝[≠] t) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨Tendsto.mono_left (by simpa using ((continuous_sub_right t).continuousAt (x := t)).tendsto)
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun s hs ↦ sub_ne_zero.2 hs⟩
  refine forall_congr' fun y ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope]
  refine ⟨fun h ↦ (h.comp hmap₁).congr fun h' ↦ ?_, fun h ↦ (h.comp hmap₂).congr' ?_⟩
  · simp [slope_def_field, div_eq_inv_mul]
  · filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, div_eq_inv_mul]

/-- Canonical weak-$*$ derivative of a curve `γ : ℝ → StrongDual ℝ Y` at `t`, choosing a
weak-$*$ derivative when one exists and `0` otherwise. -/
@[expose] noncomputable def weakStarDeriv (γ : ℝ → StrongDual ℝ Y) (t : ℝ) : StrongDual ℝ Y := by
  classical
  exact if h : ∃ vStar, HasWeakStarDerivAt γ vStar t then h.choose else 0

/-- If `γ` admits a weak-$*$ derivative at `t`, then `weakStarDeriv γ t` is a weak-$*$
derivative of `γ` at `t`. -/
theorem hasWeakStarDerivAt_weakStarDeriv {γ : ℝ → StrongDual ℝ Y} {t : ℝ}
    (h : ∃ vStar, HasWeakStarDerivAt γ vStar t) :
    HasWeakStarDerivAt γ (weakStarDeriv γ t) t := by
  classical
  simpa only [weakStarDeriv, h, ↓reduceDIte] using h.choose_spec

/-- Any weak-$*$ derivative of `γ` at `t` equals `weakStarDeriv γ t`. -/
theorem HasWeakStarDerivAt.weakStarDeriv_eq {γ : ℝ → StrongDual ℝ Y} {vStar : StrongDual ℝ Y}
    {t : ℝ} (h : HasWeakStarDerivAt γ vStar t) :
    weakStarDeriv γ t = vStar :=
  (hasWeakStarDerivAt_weakStarDeriv ⟨vStar, h⟩).unique h

end WeakStarDerivDefs

section WeakStarDerivAC

private lemma tendsto_norm_div_of_metricDerivative_lt_top {E : Type*} [PseudoMetricSpace E]
    {γ : ℝ → E} {t : ℝ} (hlim : Tendsto (fun s ↦ edist (γ s) (γ t) / edist s t) (𝓝[≠] t)
      (𝓝 (TauCeti.metricDerivative γ t))) (htop : TauCeti.metricDerivative γ t < ⊤) :
    Tendsto (fun h : ℝ ↦ dist (γ (t + h)) (γ t) / |h|) (𝓝[≠] 0)
      (𝓝 (TauCeti.metricDerivative γ t).toReal) := by
  have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.2
      ⟨Tendsto.mono_left (by simpa using ((continuous_const_add t).continuousAt (x := 0)).tendsto)
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun h hh ↦ by simpa using hh⟩
  refine (((ENNReal.continuousAt_toReal htop.ne).tendsto.comp hlim).comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [Function.comp_apply, ENNReal.toReal_div, ← dist_edist, Real.dist_eq,
    add_sub_cancel_left]

/-- **Almost-everywhere weak-$*$ differentiability** (canonical witness form). If `Y` is a
separable real normed space, `a ≤ b`, and `γ : ℝ → StrongDual ℝ Y` is absolutely continuous on
`[a, b]`, then `γ` is weak-$*$ differentiable at almost every `t ∈ [a, b]` with weak-$*$
derivative `weakStarDeriv γ t`. -/
theorem ae_hasWeakStarDerivAt_weakStarDeriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeparableSpace Y] {γ : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (weakStarDeriv γ t) t := by
  suffices hex : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∃ vStar, HasWeakStarDerivAt γ vStar t from
    hex.mono fun _ ht ↦ hasWeakStarDerivAt_weakStarDeriv ht
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  have hdiff_seq : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      DifferentiableAt ℝ (fun s ↦ γ s (d n)) t := fun n ↦ by
    have hfn_ac : AbsolutelyContinuousOnInterval (fun s ↦ γ s (d n)) a b :=
      (ContinuousLinearMap.apply ℝ ℝ (d n)).lipschitzWith.comp_absolutelyContinuousOnInterval hγ
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hfn_ac.ae_differentiableAt] with t ht htab
    exact ht (uIcc_of_le hab ▸ htab)
  have hmd_fin : ∀ᵐ t ∂volume.restrict (Set.Icc a b), TauCeti.metricDerivative γ t < ⊤ := by
    have hlt := ae_lt_top' hγ.aemeasurable_metricDerivative hγ.lintegral_metricDerivative_lt_top.ne
    rwa [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc] at hlt
  filter_upwards [ae_all_iff.2 hdiff_seq, hmd_fin] with t ht_seq ht_top
  let W : Submodule ℝ Y := Submodule.span ℝ (range d)
  have hW_dense : DenseRange (W.subtype : W →ₗ[ℝ] Y) := by
    rw [DenseRange, Submodule.coe_subtype, Subtype.range_coe]
    exact (TopologicalSpace.denseRange_denseSeq Y).mono Submodule.subset_span
  have hW_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun s ↦ γ s w) t := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact ht_seq n
    | zero => simp
    | add _ _ _ _ ihx ihy => simpa only [map_add] using ihx.fun_add ihy
    | smul c _ _ ihx => simpa only [map_smul, smul_eq_mul] using ihx.const_mul c
  let φ₀ : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ deriv (fun s ↦ γ s (w : Y)) t
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, map_add]
        exact deriv_add (hW_diff w₁.1 w₁.2) (hW_diff w₂.1 w₂.2)
      map_smul' := fun c w ↦ by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]
        exact deriv_const_mul c (hW_diff w.1 w.2) }
  let K : ℝ := (TauCeti.metricDerivative γ t).toReal + 1
  have hK_pos : 0 < K := by positivity
  have hmd_lt : TauCeti.metricDerivative γ t < ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal ht_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hK_pos).2 (lt_add_one _)
  have hslope_bdd : ∀ᶠ s in 𝓝[≠] t, ‖γ s - γ t‖ / |s - t| ≤ K := by
    rw [TauCeti.metricDerivative_def] at hmd_lt
    filter_upwards [eventually_lt_of_limsup_lt hmd_lt, self_mem_nhdsWithin] with s hs hst
    have hs' : edist (γ s) (γ t) ≤ ENNReal.ofReal K * edist s t :=
      (ENNReal.div_le_iff (edist_pos.2 hst).ne' (edist_ne_top s t)).1 hs.le
    rw [edist_dist, dist_eq_norm, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_mul hK_pos.le] at hs'
    have hle := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_pos.le (abs_nonneg _)) hs'
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hle
    exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst))).2 hle
  have hφ₀_bdd : ∀ w : W, ‖φ₀ w‖ ≤ K * ‖(w : Y)‖ := fun w ↦ by
    have hlim := hasDerivAt_iff_tendsto_slope.1 (hW_diff w.1 w.2).hasDerivAt
    have hbound : ∀ᶠ s in 𝓝[≠] t, ‖slope (fun r ↦ γ r (w : Y)) t s‖ ≤ K * ‖(w : Y)‖ := by
      filter_upwards [hslope_bdd, self_mem_nhdsWithin] with s hs _
      rw [slope_def_field, Real.norm_eq_abs, abs_div]
      calc |γ s (w : Y) - γ t (w : Y)| / |s - t|
          = |(γ s - γ t) (w : Y)| / |s - t| := by simp
        _ ≤ (‖γ s - γ t‖ * ‖(w : Y)‖) / |s - t| := by gcongr; exact (γ s - γ t).le_opNorm _
        _ = (‖γ s - γ t‖ / |s - t|) * ‖(w : Y)‖ := by ring
        _ ≤ K * ‖(w : Y)‖ := by gcongr
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) hbound
  let vStar : StrongDual ℝ Y := φ₀.extendOfNorm W.subtype
  have hvStar_eq : ∀ w : W, vStar (w : Y) = φ₀ w :=
    fun w ↦ φ₀.extendOfNorm_eq hW_dense ⟨K, hφ₀_bdd⟩ w
  have hvStar_bdd : ∀ y : Y, ‖vStar y‖ ≤ K * ‖y‖ :=
    φ₀.norm_extendOfNorm_apply_le hW_dense K hφ₀_bdd
  refine ⟨vStar, fun y ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hwz⟩ := Metric.mem_closure_iff.1 (hW_dense.closure_range ▸ mem_univ y)
    (ε / (3 * K)) (by positivity)
  have hslope_w := hasDerivAt_iff_tendsto_slope.1 (hW_diff w.1 w.2).hasDerivAt
  filter_upwards [hslope_bdd, Metric.tendsto_nhds.1 hslope_w (ε / 3) (by positivity),
    self_mem_nhdsWithin] with s hs_bdd hs_w _
  have hdiff_s : |slope (fun r ↦ γ r y) t s - slope (fun r ↦ γ r (w : Y)) t s| ≤ K * ‖y - w‖ := by
    rw [← Real.norm_eq_abs, slope_def_field, slope_def_field, ← sub_div, Real.norm_eq_abs, abs_div]
    calc |(γ s y - γ t y) - (γ s (w : Y) - γ t (w : Y))| / |s - t|
        = |(γ s - γ t) (y - w)| / |s - t| := by congr 2; simp only [sub_apply, map_sub]
      _ ≤ (‖γ s - γ t‖ * ‖y - w‖) / |s - t| := by gcongr; exact (γ s - γ t).le_opNorm _
      _ = (‖γ s - γ t‖ / |s - t|) * ‖y - w‖ := by ring
      _ ≤ K * ‖y - w‖ := by gcongr
  have hdiff_v : |vStar (w : Y) - vStar y| ≤ K * ‖y - w‖ := by
    rw [← map_sub, ← Real.norm_eq_abs, norm_sub_rev]
    simpa only [norm_sub_rev] using hvStar_bdd (w - y)
  have h1 : K * ‖y - w‖ < ε / 3 := by
    have : ‖y - w‖ < ε / (3 * K) := by simpa [dist_eq_norm] using hwz
    calc K * ‖y - w‖ < K * (ε / (3 * K)) := by gcongr
      _ = ε / 3 := by field_simp
  have h2 : |slope (fun r ↦ γ r (w : Y)) t s - vStar (w : Y)| < ε / 3 := by
    rw [← Real.dist_eq, hvStar_eq w]; exact hs_w
  have htri1 := abs_sub_le (slope (fun r ↦ γ r y) t s) (vStar (w : Y)) (vStar y)
  have htri2 := abs_sub_le (slope (fun r ↦ γ r y) t s) (slope (fun r ↦ γ r (w : Y)) t s)
    (vStar (w : Y))
  rw [Real.dist_eq]; linarith

/-- Weak-$*$ measurability on `[a, b]` of `weakStarDeriv γ` for an absolutely continuous curve
`γ : ℝ → StrongDual ℝ Y` into the dual of a separable real normed space. -/
theorem isWeakStarMeasurableOn_weakStarDeriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeparableSpace Y] {γ : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    IsWeakStarMeasurableOn (Set.Icc a b) volume (weakStarDeriv γ) := by
  intro y
  have hae : (fun t ↦ weakStarDeriv γ t y) =ᵐ[volume.restrict (Set.Icc a b)]
      deriv (fun s ↦ γ s y) :=
    (ae_hasWeakStarDerivAt_weakStarDeriv hab hγ).mono fun t ht ↦ (ht y).deriv.symm
  exact (measurable_deriv (fun s ↦ γ s y)).aemeasurable.nullMeasurable.congr hae.symm

/-- **Existence of a weak-$*$ measurable weak-$*$ derivative.** If `Y` is a separable real normed
space, `a ≤ b`, and `γ : ℝ → StrongDual ℝ Y` is absolutely continuous on `[a, b]`, then there
exists a weak-$*$ measurable map `γ' : ℝ → StrongDual ℝ Y` on `[a, b]` such that
`HasWeakStarDerivAt γ (γ' t) t` for almost every `t ∈ [a, b]`. -/
theorem exists_weakStarDeriv_of_absolutelyContinuousOnInterval {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [SeparableSpace Y] {γ : ℝ → StrongDual ℝ Y} {a b : ℝ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∃ γ' : ℝ → StrongDual ℝ Y,
      IsWeakStarMeasurableOn (Set.Icc a b) volume γ' ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t :=
  ⟨weakStarDeriv γ, isWeakStarMeasurableOn_weakStarDeriv hab hγ,
    ae_hasWeakStarDerivAt_weakStarDeriv hab hγ⟩

/-- If `γ : ℝ → StrongDual ℝ Y` is absolutely continuous on `[a, b]` (`a ≤ b`) and
`φ ∈ C_c^∞((a, b))`, then `t ↦ deriv φ t • γ t` is weak-$*$ scalarly integrable on `(a, b)`. -/
theorem isWeakStarScalarlyIntegrable_deriv_smul_of_absolutelyContinuousOnInterval {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (φ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    IsWeakStarScalarlyIntegrable
      (fun t ↦ StrongDual.toWeakDual (deriv (φ : ℝ → ℝ) t • γ t))
      (volume.restrict (Set.Ioo a b)) := by
  intro y
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hγc : ContinuousOn (fun t ↦ γ t y) (Set.Icc a b) :=
    (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp_continuousOn
      (uIcc_of_le hab ▸ hγ.continuousOn)
  exact ((hφ_cd.continuous_deriv le_rfl).continuousOn.mul hγc).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- If `γ : ℝ → StrongDual ℝ Y` is absolutely continuous on `[a, b]` (`a ≤ b`), `γ'` is a
weak-$*$ derivative a.e. on `[a, b]`, and `φ ∈ C_c^∞((a, b))`, then `t ↦ φ t • γ' t` is weak-$*$
scalarly integrable on `(a, b)`. -/
theorem isWeakStarScalarlyIntegrable_smul_of_ae_hasWeakStarDerivAt {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {γ γ' : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t)
    (φ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    IsWeakStarScalarlyIntegrable
      (fun t ↦ StrongDual.toWeakDual ((φ : ℝ → ℝ) t • γ' t))
      (volume.restrict (Set.Ioo a b)) := by
  intro y
  have hgy_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ t y) a b :=
    (ContinuousLinearMap.apply ℝ ℝ y).lipschitzWith.comp_absolutelyContinuousOnInterval hγ
  have hint_deriv : IntegrableOn (deriv (fun t ↦ γ t y)) (Set.Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hgy_ac.intervalIntegrable_deriv
  have hae_eq : deriv (fun t ↦ γ t y) =ᵐ[volume.restrict (Set.Ioo a b)] fun t ↦ γ' t y :=
    (hγ'.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))).mono
      fun t ht ↦ (ht y).deriv
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  simpa only [StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul] using
    (hint_deriv.congr_fun_ae hae_eq).bdd_mul (c := C) φ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hC t)

/-- **Gelfand integration by parts along an absolutely continuous curve.** If `Y` is a real Banach
space, `a ≤ b`, `γ : ℝ → StrongDual ℝ Y` is absolutely continuous on `[a, b]`, and `γ'` is a
weak-$*$ derivative of `γ` a.e. on `[a, b]`, then for every test function `φ ∈ C_c^∞((a, b))`, the
Gelfand integral of `deriv φ • γ` on `(a, b)` equals `-` the Gelfand integral of `φ • γ'`. -/
theorem gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {γ γ' : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t)
    (φ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    gelfandIntegralOn volume (Set.Ioo a b) (fun t ↦ deriv (φ : ℝ → ℝ) t • γ t) =
      -gelfandIntegralOn volume (Set.Ioo a b) (fun t ↦ (φ : ℝ → ℝ) t • γ' t) := by
  have hL_int := isWeakStarScalarlyIntegrable_deriv_smul_of_absolutelyContinuousOnInterval hab hγ φ
  have hR_int := isWeakStarScalarlyIntegrable_smul_of_ae_hasWeakStarDerivAt hab hγ hγ' φ
  ext y
  rw [neg_apply, gelfandIntegralOn_apply hL_int y, gelfandIntegralOn_apply hR_int y]
  simp only [smul_apply, smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_ac : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) a b :=
    hφ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hγy_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ t y) a b :=
    (ContinuousLinearMap.apply ℝ ℝ y).lipschitzWith.comp_absolutelyContinuousOnInterval hγ
  have hφ_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t :=
    Eventually.of_forall fun t _ ↦ (hφ_cd.differentiable one_ne_zero t).hasDerivAt
  have hγy_deriv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun s ↦ γ s y) (γ' t y) t := by
    have h1 : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt (fun s ↦ γ s y) (γ' t y) t :=
      hγ'.mono fun t ht ↦ ht y
    rw [ae_restrict_iff' measurableSet_Icc] at h1
    filter_upwards [h1] with t ht hmem
    exact ht (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hmem))
  have hibp := hφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hγy_ac hφ_deriv hγy_deriv
  have hφa : (φ : ℝ → ℝ) a = 0 := φ.zero_on_compl fun ha ↦ lt_irrefl a ha.1
  have hφb : (φ : ℝ → ℝ) b = 0 := φ.zero_on_compl fun hb ↦ lt_irrefl b hb.2
  rw [hφa, hφb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  linarith

/-- Gelfand integration by parts using the canonical `weakStarDeriv γ` when `Y` is a separable real
Banach space. -/
theorem gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn_weakStarDeriv {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    {γ : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (φ : 𝓓(⟨Set.Ioo a b, isOpen_Ioo⟩, ℝ)) :
    gelfandIntegralOn volume (Set.Ioo a b) (fun t ↦ deriv (φ : ℝ → ℝ) t • γ t) =
      -gelfandIntegralOn volume (Set.Ioo a b) (fun t ↦ (φ : ℝ → ℝ) t • weakStarDeriv γ t) :=
  gelfandIntegralOn_deriv_smul_eq_neg_gelfandIntegralOn hab hγ
    (ae_hasWeakStarDerivAt_weakStarDeriv hab hγ) φ

private lemma aemeasurable_enorm_weakStarDeriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeparableSpace Y] {γ γ' : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t) :
    AEMeasurable (fun t ↦ ‖γ' t‖ₑ) (volume.restrict (Ι a b)) := by
  classical
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  let q : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ if d n = 0 then 0 else ‖γ' t (d n)‖ₑ / ‖d n‖ₑ
  have hsup : (fun t ↦ ‖γ' t‖ₑ) = fun t ↦ ⨆ n : ℕ, q n t := by
    funext t
    refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · by_cases htop : (⨆ n : ℕ, q n t) = ∞
      · simp [htop]
      · have hle_toReal : ∀ n : ℕ, |γ' t (d n)| ≤ (⨆ m : ℕ, q m t).toReal * ‖d n‖ := by
          intro n
          by_cases hn0 : d n = 0
          · simp [hn0]
          have hqn' : ‖γ' t (d n)‖ₑ / ‖d n‖ₑ ≤ ENNReal.ofReal (⨆ m : ℕ, q m t).toReal := by
            simpa [q, hn0, ENNReal.ofReal_toReal htop] using le_iSup (fun m ↦ q m t) n
          have hmul : ‖γ' t (d n)‖ₑ ≤ ENNReal.ofReal ((⨆ m : ℕ, q m t).toReal * ‖d n‖) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm]
            exact (ENNReal.div_le_iff (eNorm_ne_zero.2 hn0) eNorm_lt_top.ne).1 hqn'
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_le_of_le_ofReal
            (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hmul
        have hnorm_le := (WeakDual.norm_toStrongDual_le_iff_forall_denseSeq
          (xStar := StrongDual.toWeakDual (γ' t)) ENNReal.toReal_nonneg).2 hle_toReal
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal hnorm_le
    · by_cases hn0 : d n = 0
      · simp [q, hn0]
      · simp only [q, hn0, ↓reduceIte]
        refine (ENNReal.div_le_iff (eNorm_ne_zero.2 hn0) eNorm_lt_top.ne).2 ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((γ' t).le_opNorm (d n))
  rw [hsup]
  refine AEMeasurable.iSup fun n ↦ ?_
  by_cases hn0 : d n = 0
  · simp [q, hn0]
  · have hsub : volume.restrict (Ι a b) ≤ volume.restrict (Set.Icc a b) :=
      Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).le) le_rfl
    have hae_n : (fun t ↦ γ' t (d n)) =ᵐ[volume.restrict (Ι a b)] deriv (fun s ↦ γ s (d n)) :=
      (hγ'.filter_mono (ae_mono hsub)).mono fun t ht ↦ (ht (d n)).deriv.symm
    have hmeas_n : Measurable (fun t ↦ ‖deriv (fun s ↦ γ s (d n)) t‖ₑ / ‖d n‖ₑ) :=
      (measurable_deriv (fun s ↦ γ s (d n))).eNorm.div_const _
    refine hmeas_n.aemeasurable.congr ?_
    filter_upwards [hae_n] with t ht
    simp [q, hn0, ht]

private lemma ae_metricDerivative_eq_deriv_variation {E : Type*} [PseudoMetricSpace E]
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      (TauCeti.metricDerivative γ t).toReal = deriv (variationOnFromTo γ (Set.Icc a b) a) t := by
  let V : ℝ → ℝ := variationOnFromTo γ (Set.Icc a b) a
  have hV_eq_uIcc : V = variationOnFromTo γ (uIcc a b) a := by simp only [V, uIcc_of_le hab]
  have hV_ac : AbsolutelyContinuousOnInterval V a b :=
    hV_eq_uIcc ▸ hγ.absolutelyContinuousOnInterval_variationOnFromTo
  have hV_mono : MonotoneOn V (uIcc a b) :=
    hV_eq_uIcc ▸ variationOnFromTo.monotoneOn
      hγ.boundedVariationOn'.locallyBoundedVariationOn left_mem_uIcc
  have hV_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 ≤ deriv V t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with t hta htb ht
    have ht' : t ∈ uIcc a b := uIcc_of_le hab ▸ Ioc_subset_Icc_self ht
    rw [← derivWithin_of_mem_nhds (TauCeti.uIcc_mem_nhds_of_ne ht' hta htb)]
    exact hV_mono.derivWithin_nonneg
  have hmd_le_dV : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      (TauCeti.metricDerivative γ t).toReal ≤ deriv V t := by
    have hBV_le := hγ.boundedVariationOn'.ae_metricDerivative_le_enorm_deriv_variationOnFromTo
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hBV_le, (ae_restrict_iff' measurableSet_Ioc).1 hV_nonneg] with t ht hnn hmem
    have hle' := ht (uIcc_of_le hab ▸ Ioc_subset_Icc_self hmem)
    rw [← hV_eq_uIcc] at hle'
    exact ENNReal.toReal_le_of_le_ofReal (hnn hmem)
      (by simpa [Real.eNorm_eq_ofReal (hnn hmem)] using hle')
  have hmd_int : IntegrableOn (fun t ↦ (TauCeti.metricDerivative γ t).toReal)
      (Set.Ioc a b) volume := by
    refine ⟨aestronglyMeasurable_iff_aemeasurable.2
      (by simpa [uIoc_of_le hab] using hγ.aemeasurable_metricDerivative.ennreal_toReal), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono fun _ ↦ ?_).trans_lt
      (by simpa [uIoc_of_le hab] using hγ.lintegral_metricDerivative_lt_top)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hdV_int : IntegrableOn (deriv V) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hV_ac.intervalIntegrable_deriv
  have h_int_eq : ∫ t in Set.Ioc a b, (TauCeti.metricDerivative γ t).toReal =
      ∫ t in Set.Ioc a b, deriv V t := by
    have hL1 : ENNReal.ofReal (∫ t in Set.Ioc a b, (TauCeti.metricDerivative γ t).toReal) =
        ∫⁻ t in Set.Ioc a b, TauCeti.metricDerivative γ t := by
      rw [ofReal_integral_eq_lintegral_ofReal hmd_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      have htop := ae_lt_top' hγ.aemeasurable_metricDerivative
        hγ.lintegral_metricDerivative_lt_top.ne
      rw [uIoc_of_le hab] at htop
      exact lintegral_congr_ae (htop.mono fun _ ht ↦ ENNReal.ofReal_toReal ht.ne)
    have hL2 : ∫⁻ t in Set.Ioc a b, TauCeti.metricDerivative γ t =
        eVariationOn γ (Set.Icc a b) := by
      simpa [uIoc_of_le hab, uIcc_of_le hab] using
        hγ.eVariationOn_eq_lintegral_metricDerivative.symm
    have hR1 : ∫ t in Set.Ioc a b, deriv V t = (eVariationOn γ (Set.Icc a b)).toReal := by
      rw [← intervalIntegral.integral_of_le hab, hV_ac.integral_deriv_eq_sub]
      simp only [V, variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab,
        inter_self]
    have hL_toReal := congrArg ENNReal.toReal (hL1.trans hL2)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at hL_toReal
    exact hL_toReal.trans hR1.symm
  have hzero : ∫ t in Set.Ioc a b, (deriv V t - (TauCeti.metricDerivative γ t).toReal) = 0 := by
    rw [integral_sub hdV_int hmd_int, h_int_eq, sub_self]
  have hae_Ioc := (integral_eq_zero_iff_of_nonneg_ae
    (hmd_le_dV.mono fun _ ht ↦ sub_nonneg.2 ht) (hdV_int.sub hmd_int)).1 hzero
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact hae_Ioc.mono fun _ ht ↦ (sub_eq_zero.1 ht).symm

/-- **Metric-speed and arclength characterization of weak-$*$ derivatives.** Let `Y` be a separable
real normed space, `a ≤ b`, `γ : ℝ → StrongDual ℝ Y` absolutely continuous on `[a, b]`, and `γ'` a
weak-$*$ derivative of `γ` a.e. on `[a, b]`. Then for almost every `t ∈ [a, b]`:
1. `‖γ (t + h) - γ t‖ / |h| → ‖γ' t‖` as `h → 0`, `h ≠ 0`, and
2. `‖γ' t‖ = deriv (variationOnFromTo γ (Icc a b) a) t`. -/
theorem ae_norm_weakStarDeriv_eq_metricDerivative_and_deriv_length {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeparableSpace Y]
    {γ γ' : ℝ → StrongDual ℝ Y} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasWeakStarDerivAt γ (γ' t) t) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      Tendsto (fun h : ℝ ↦ ‖γ (t + h) - γ t‖ / |h|) (𝓝[≠] 0) (𝓝 ‖γ' t‖) ∧
        ‖γ' t‖ = deriv (variationOnFromTo γ (Set.Icc a b) a) t := by
  have hmd_tend : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      Tendsto (fun h : ℝ ↦ ‖γ (t + h) - γ t‖ / |h|) (𝓝[≠] 0)
        (𝓝 (TauCeti.metricDerivative γ t).toReal) := by
    have htop := ae_lt_top' hγ.aemeasurable_metricDerivative hγ.lintegral_metricDerivative_lt_top.ne
    rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc] at htop
    rw [ae_restrict_iff' measurableSet_Icc] at htop ⊢
    filter_upwards [hγ.ae_tendsto_metricDerivative, htop] with t ht_lim ht_top htab
    simpa only [dist_eq_norm] using
      tendsto_norm_div_of_metricDerivative_lt_top (ht_lim (uIcc_of_le hab ▸ htab)) (ht_top htab)
  have hle_md : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ‖γ' t‖ ≤ (TauCeti.metricDerivative γ t).toReal := by
    filter_upwards [hγ', hmd_tend] with t ht_deriv ht_lim
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun y ↦ ?_
    by_cases hy0 : y = 0
    · simp [hy0]
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    let u : Y := ‖y‖⁻¹ • y
    have hun : ‖u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
    have hu_lim := (hasWeakStarDerivAt_iff_tendsto_slope.1 ht_deriv u).abs
    have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        |(h⁻¹ • (γ (t + h) - γ t)) u| ≤ ‖γ (t + h) - γ t‖ / |h| := by
      filter_upwards [self_mem_nhdsWithin] with h _
      rw [smul_apply, smul_eq_mul, abs_mul, abs_inv, ← div_eq_inv_mul]
      calc |(γ (t + h) - γ t) u| / |h|
          ≤ (‖γ (t + h) - γ t‖ * ‖u‖) / |h| := by gcongr; exact (γ (t + h) - γ t).le_opNorm u
        _ ≤ (‖γ (t + h) - γ t‖ * 1) / |h| := by gcongr
        _ = ‖γ (t + h) - γ t‖ / |h| := by rw [mul_one]
    have hle_u : |γ' t u| ≤ (TauCeti.metricDerivative γ t).toReal :=
      le_of_tendsto_of_tendsto hu_lim ht_lim hbound
    rw [Real.norm_eq_abs]
    have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hyn.ne']
    calc |γ' t y| = ‖y‖ * |γ' t u| := by
          conv_lhs => rw [hy_eq]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hyn.le]
      _ ≤ ‖y‖ * (TauCeti.metricDerivative γ t).toReal := by gcongr
      _ = (TauCeti.metricDerivative γ t).toReal * ‖y‖ := mul_comm _ _
  have hnorm_ae := aemeasurable_enorm_weakStarDeriv hab hγ'
  have hnorm_fin : ∫⁻ r in Ι a b, ‖γ' r‖ₑ ≠ ∞ := by
    have hsub : volume.restrict (Ι a b) ≤ volume.restrict (Set.Icc a b) :=
      Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).le) le_rfl
    have htop_i : ∀ᵐ t ∂volume.restrict (Ι a b), TauCeti.metricDerivative γ t < ⊤ :=
      ae_lt_top' hγ.aemeasurable_metricDerivative hγ.lintegral_metricDerivative_lt_top.ne
    refine ne_top_of_le_ne_top hγ.lintegral_metricDerivative_lt_top.ne (lintegral_mono_ae ?_)
    filter_upwards [hle_md.filter_mono (ae_mono hsub), htop_i] with t ht hlt
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal ht
  have hdist_le : ∀ s ∈ uIcc a b, ∀ u ∈ uIcc a b, edist (γ s) (γ u) ≤ ∫⁻ r in Ι s u, ‖γ' r‖ₑ := by
    intro s hs u hu
    wlog hsu : s ≤ u generalizing s u
    · rw [edist_comm, uIoc_comm]; exact this u hu s hs (le_of_not_ge hsu)
    have hnorm_ab_int : IntegrableOn (fun r ↦ ‖γ' r‖) (Ι a b) volume := by
      refine ⟨aestronglyMeasurable_iff_aemeasurable.2 hnorm_ae.ennreal_toReal, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simpa [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm] using hnorm_fin.lt_top
    have hnorm_su_int : IntegrableOn (fun r ↦ ‖γ' r‖) (Ι s u) volume :=
      hnorm_ab_int.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hs hu))
    have hnorm_bound : ‖γ u - γ s‖ ≤ ∫ r in Ι s u, ‖γ' r‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (integral_nonneg fun _ ↦ norm_nonneg _) fun y ↦ ?_
      have hγy_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ t y) s u :=
        ((ContinuousLinearMap.apply ℝ ℝ y).lipschitzWith.comp_absolutelyContinuousOnInterval
          hγ).mono (uIcc_subset_uIcc hs hu)
      have hftc : (γ u - γ s) y = ∫ r in Ι s u, deriv (fun t ↦ γ t y) r := by
        rw [sub_apply, ← hγy_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hsu,
          uIoc_of_le hsu]
      have hsub : volume.restrict (Ι s u) ≤ volume.restrict (Set.Icc a b) :=
        Measure.restrict_mono
          (uIoc_subset_uIcc.trans ((uIcc_subset_uIcc hs hu).trans (uIcc_of_le hab).le)) le_rfl
      have hae_su : deriv (fun t ↦ γ t y) =ᵐ[volume.restrict (Ι s u)] fun r ↦ γ' r y :=
        (hγ'.filter_mono (ae_mono hsub)).mono fun r hr ↦ (hr y).deriv
      have hγ'y_int : IntegrableOn (fun r ↦ γ' r y) (Ι s u) volume := by
        rw [uIoc_of_le hsu] at hae_su ⊢
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsu).1
          hγy_ac.intervalIntegrable_deriv).congr_fun_ae hae_su
      rw [Real.norm_eq_abs, hftc, integral_congr_ae hae_su, ← integral_mul_const]
      refine abs_integral_le_integral_abs.trans
        (integral_mono hγ'y_int.abs (hnorm_su_int.mul_const _) fun r ↦ ?_)
      simpa [Real.norm_eq_abs] using (γ' r).le_opNorm y
    have hlint_eq : ∫⁻ r in Ι s u, ‖γ' r‖ₑ = ENNReal.ofReal (∫ r in Ι s u, ‖γ' r‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hnorm_su_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp only [ofReal_norm]
    rw [edist_comm, eDist_eq_eNorm_sub, hlint_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_bound
  have hmd_le_norm : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      (TauCeti.metricDerivative γ t).toReal ≤ ‖γ' t‖ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [TauCeti.ae_metricDerivative_le hnorm_ae hnorm_fin hdist_le] with t ht htab
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
      (by simpa [ofReal_norm] using ht (uIcc_of_le hab ▸ htab))
  filter_upwards [hmd_tend, hle_md, hmd_le_norm,
    ae_metricDerivative_eq_deriv_variation hab hγ] with t ht_tend h₁ h₂ ht_dV
  have hnorm_eq : ‖γ' t‖ = (TauCeti.metricDerivative γ t).toReal := le_antisymm h₁ h₂
  exact ⟨hnorm_eq ▸ ht_tend, hnorm_eq.trans ht_dV⟩

end WeakStarDerivAC

end Papers.arxiv_2106_15449
