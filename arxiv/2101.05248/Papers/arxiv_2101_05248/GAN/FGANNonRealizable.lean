module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.GAN.FGAN

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Papers.arxiv_2101_05248.Background.ConvexMinimax

/-!
# Non-Realizable $f$-GAN Minimax Equilibrium and Squared Hellinger Witness

Formalization of Lemma 13 from Appendix D.1.2
(`appendix/gan_connections.tex`, lines 295–320) of Flokas, Vlatakis-Gkaragkounis, and
Piliouras (`arXiv:2101.05248v1`), together with the full-support saddle-point specialization
and a concrete non-realizable `Fin 2` witness for the squared Hellinger generator
$f(u) = (\sqrt{u} - 1)^2$, under standard Lean axioms.

## Main declarations

* `fganDivCoord`, `fganDiv`, `fganOptDiscExt`: boundary-guarded perspective $f$-divergence
  using the finite recession limit $c = \lim_{t \to 0^+} t f(1/t)$ at zero-support coordinates
  (`pG x = 0`), avoiding division-by-zero artifacts, and the boundary-extended optimal
  discriminator `D^*(x)`.
* `fganDiv_eq_fDiv_toReal_of_pos`, `fDiv_fganMeasure_eq_ofReal_fganDiv_of_pos`: exact bridges
  to `InformationTheory.fDiv` on positive-support simplex distributions.
* `lemma_f_non_realizable`: Kneser–Fan minimax equality, strict positivity of the minimax game
  value, unique optimal generator `pGStar ∈ 𝒢` minimizing `fganDiv`, boundary support property
  when `c ∉ fganConjDom f`, and discriminator/generator saddle inequalities.
* `lemma_f_non_realizable_full_support`, `lemma_f_non_realizable_full_support_fDiv`:
  full-support saddle-point characterizations `(pGStar, fganOptDisc f pData pGStar)`.
* `squaredHellinger_fin2_non_realizable_witness`: non-vacuity witness on `Fin 2` for
  $f(u) = (\sqrt{u} - 1)^2$ on a non-singleton compact convex sub-simplex excluding `pData`
  whose minimizer lies in the interior.

## Source correspondence

Anchored to `arXiv:2101.05248v1`, `appendix/gan_connections.tex`, lines 295–320
(Lemma 13).

## Formalization notes

In `arXiv:2101.05248v1`, `appendix/gan_connections.tex` (Lemma 13,
lines 295–320): line 306 cites Lemma 12 where Lemma 11
is used (proof cross-reference typo). Standing regularity $f \in C^1((0, \infty))$ (covering
generators such as $(\sqrt{u} - 1)^2$ whose derivative diverges at $0^+$) and full support
`pData > 0` are stated explicitly. When $p_{G^*}(x) = 0$, the expression
$f'(p_{\mathrm{data}}(x)/p_{G^*}(x))$ is interpreted via the recession limit
$c = \lim_{t \to 0^+} t f(1/t) = \lim_{u \to \infty} f'(u)$ (`fganOptDiscExt`); when
`c ∉ fganConjDom f` (for instance `c = 1` with `f*(1) = ∞` for squared Hellinger), `D^*`
lies on the closure boundary of `fganDiscDomain f 𝒩` rather than inside `fganDiscDomain f 𝒩`,
whereas under full support (`∀ x, 0 < pGStar x`) or `c ∈ fganConjDom f`, `(pGStar, D^*)` is
a genuine `IsSaddlePointOn` on `𝒢 × fganDiscDomain f 𝒩`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2101_05248

/-! ### 1. Boundary-Guarded $f$-Divergence, Extended Discriminator, and `fDiv` Bridge -/

section FGANNonRealizableDefs

/-- Boundary-guarded perspective coordinate `u * f (p / u)` for `u > 0`, extended by the
recession value `c * p` at `u ≤ 0`, where `c = lim_{t → 0^+} t * f (1 / t)`. -/
noncomputable def fganDivCoord (f : ℝ → ℝ) (c p u : ℝ) : ℝ :=
  if 0 < u then u * f (p / u) else c * p

/-- Unapplied definitional equality for `fganDivCoord`. -/
theorem fganDivCoord_def (f : ℝ → ℝ) (c : ℝ) :
    fganDivCoord f c = fun p u ↦ if 0 < u then u * f (p / u) else c * p := by
  unfold fganDivCoord; rfl

@[simp]
theorem fganDivCoord_apply (f : ℝ → ℝ) (c p u : ℝ) :
    fganDivCoord f c p u = if 0 < u then u * f (p / u) else c * p := by
  unfold fganDivCoord; rfl

theorem fganDivCoord_of_pos (f : ℝ → ℝ) (c p : ℝ) {u : ℝ} (hu : 0 < u) :
    fganDivCoord f c p u = u * f (p / u) := by
  rw [fganDivCoord_apply, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]

theorem fganDivCoord_zero (f : ℝ → ℝ) (c p : ℝ) :
    fganDivCoord f c p 0 = c * p := by
  simp

/-- Boundary-extended discrete $f$-divergence `∑ x, fganDivCoord f c (pData x) (pG x)` over
a finite space `𝒩`. -/
noncomputable def fganDiv {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) : ℝ :=
  ∑ x, fganDivCoord f c (pData x) (pG x)

/-- Unapplied definitional equality for `fganDiv`. -/
theorem fganDiv_def {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ) (c : ℝ) :
    fganDiv (𝒩 := 𝒩) f c = fun pData pG ↦ ∑ x, fganDivCoord f c (pData x) (pG x) := by
  unfold fganDiv; rfl

@[simp]
theorem fganDiv_apply {𝒩 : Type*} [Fintype 𝒩] (f : ℝ → ℝ) (c : ℝ) (pData pG : 𝒩 → ℝ) :
    fganDiv f c pData pG = ∑ x, fganDivCoord f c (pData x) (pG x) := by
  unfold fganDiv; rfl

/-- Boundary-extended optimal discriminator equal to `deriv f (pData x / pG x)` where
`0 < pG x` and to the recession limit `c` where `pG x ≤ 0`. -/
noncomputable def fganOptDiscExt {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) : 𝒩 → ℝ :=
  fun x ↦ if 0 < pG x then deriv f (pData x / pG x) else c

/-- Unapplied definitional equality for `fganOptDiscExt`. -/
theorem fganOptDiscExt_def {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ) :
    fganOptDiscExt (𝒩 := 𝒩) f c =
      fun pData pG x ↦ if 0 < pG x then deriv f (pData x / pG x) else c := by
  unfold fganOptDiscExt; rfl

@[simp]
theorem fganOptDiscExt_apply {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) (x : 𝒩) :
    fganOptDiscExt f c pData pG x = if 0 < pG x then deriv f (pData x / pG x) else c := by
  unfold fganOptDiscExt; rfl

theorem fganOptDiscExt_of_pos {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) {x : 𝒩} (hx : 0 < pG x) :
    fganOptDiscExt f c pData pG x = deriv f (pData x / pG x) := by
  rw [fganOptDiscExt_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

theorem fganOptDiscExt_of_nonpos {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) {x : 𝒩} (hx : pG x ≤ 0) :
    fganOptDiscExt f c pData pG x = c := by
  rw [fganOptDiscExt_apply, ite_eq_right_iff.mpr fun h ↦ (hx.not_gt h).elim]

theorem fganOptDiscExt_eq_fganOptDisc_of_pos {𝒩 : Type*} (f : ℝ → ℝ) (c : ℝ)
    (pData pG : 𝒩 → ℝ) (hpG_pos : ∀ x, 0 < pG x) :
    fganOptDiscExt f c pData pG = fganOptDisc f pData pG := by
  ext x
  rw [fganOptDiscExt_of_pos f c pData pG (hpG_pos x), fganOptDisc_apply]

/-- On positive-support simplex distributions, `fganDiv` agrees identically with the real
canonical Csiszár divergence
`(InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal`. -/
theorem fganDiv_eq_fDiv_toReal_of_pos {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] {f : ℝ → ℝ} (c : ℝ) (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0)
    {pData pG : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpG : pG ∈ fganSimplex 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    fganDiv f c pData pG =
      (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal := by
  rw [(fDiv_fganMeasure_eq_of_pos hf_conv hf_diff hf1 hpData hpG hpData_pos hpG_pos).2,
    fganDiv_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fganDivCoord_of_pos f c (pData x) (hpG_pos x)]

/-- On positive-support simplex distributions, `InformationTheory.fDiv` equals
`ENNReal.ofReal (fganDiv f c pData pG)`. -/
theorem fDiv_fganMeasure_eq_ofReal_fganDiv_of_pos {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] {f : ℝ → ℝ} (c : ℝ) (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0)
    {pData pG : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpG : pG ∈ fganSimplex 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) (hpG_pos : ∀ x, 0 < pG x) :
    InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG) =
      ENNReal.ofReal (fganDiv f c pData pG) := by
  rw [(fDiv_fganMeasure_eq_of_pos hf_conv hf_diff hf1 hpData hpG hpData_pos hpG_pos).1,
    fganDiv_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fganDivCoord_of_pos f c (pData x) (hpG_pos x)]

end FGANNonRealizableDefs

/-! ### 2. Convexity, Recession Limits, and Variational Helpers -/

section Helpers

private lemma hasGradientAt_real_of_hasDerivAt_nr {f : ℝ → ℝ} {f' u : ℝ}
    (h : HasDerivAt f f' u) : HasGradientAt f f' u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun t ↦ ?_
  simp [InnerProductSpace.toDual_apply_apply, mul_comm]

private lemma tangent_le_of_convexOn_Ioi_nr {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') :
    f u + deriv f u * (u' - u) ≤ f u' := by
  have hg : ∀ z ∈ Set.Ioi (0 : ℝ), HasGradientAt f (deriv f z) z := fun z hz ↦
    hasGradientAt_real_of_hasDerivAt_nr
      (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have h := (convexOn_iff_tangent_le (convex_Ioi (0 : ℝ)) hg).mp hf_conv u hu u' hu'
  simpa [real_inner_eq_re_inner, mul_comm] using h

private lemma tangent_lt_of_strictConvexOn_Ioi_nr {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {u u' : ℝ} (hu : 0 < u) (hu' : 0 < u') (hne : u ≠ u') :
    f u + deriv f u * (u' - u) < f u' := by
  have hg : ∀ z ∈ Set.Ioi (0 : ℝ), HasGradientAt f (deriv f z) z := fun z hz ↦
    hasGradientAt_real_of_hasDerivAt_nr
      (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hz)).hasDerivAt
  have h := (strictConvexOn_iff_tangent_lt (convex_Ioi (0 : ℝ)) hg).mp hf_sc u hu u' hu' hne
  simpa [real_inner_eq_re_inner, mul_comm] using h

private lemma monotoneOn_deriv_of_convexOn_Ioi {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    MonotoneOn (deriv f) (Set.Ioi 0) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have h1 := tangent_le_of_convexOn_Ioi_nr hf_conv hf_diff hu hv
    have h2 := tangent_le_of_convexOn_Ioi_nr hf_conv hf_diff hv hu
    have hmul : 0 ≤ (deriv f v - deriv f u) * (v - u) := by linarith
    have hnn : 0 ≤ deriv f v - deriv f u := nonneg_of_mul_nonneg_left hmul (sub_pos.mpr hlt)
    linarith

private lemma strictMonoOn_deriv_of_strictConvexOn_Ioi {f : ℝ → ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) :
    StrictMonoOn (deriv f) (Set.Ioi 0) := by
  intro u hu v hv hlt
  have h1 := tangent_lt_of_strictConvexOn_Ioi_nr hf_sc hf_diff hu hv hlt.ne
  have h2 := tangent_lt_of_strictConvexOn_Ioi_nr hf_sc hf_diff hv hu hlt.ne'
  have hmul : 0 < (deriv f v - deriv f u) * (v - u) := by linarith
  have hpos : 0 < deriv f v - deriv f u := pos_of_mul_pos_left hmul (sub_nonneg.mpr hlt.le)
  linarith

private lemma tendsto_div_sub_atTop {f : ℝ → ℝ} {c u : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun v : ℝ ↦ (f v - f u) / (v - u)) atTop (𝓝 c) := by
  have hinv : Tendsto (fun v : ℝ ↦ v⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have hfc : Tendsto (fun v : ℝ ↦ v⁻¹ * f v) atTop (𝓝 c) :=
    (htend.comp hinv).congr fun v ↦ by simp only [Function.comp_apply, inv_inv]
  have hrat : Tendsto (fun v : ℝ ↦ v / (v - u)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun v : ℝ ↦ u * v⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := u)).mul tendsto_inv_atTop_zero
    have hden : Tendsto (fun v : ℝ ↦ 1 - u * v⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hden
    have hq : Tendsto (fun v : ℝ ↦ (1 : ℝ) / (1 - u * v⁻¹)) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 u)] with v hv
    have hv0 : v ≠ 0 := (lt_of_le_of_lt (le_max_left 0 u) hv).ne'
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 u) hv).ne'
    field_simp [hv0, hvu]
  have htail : Tendsto (fun v : ℝ ↦ f u / (v - u)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun v : ℝ ↦ v - u) atTop atTop :=
      tendsto_atTop_add_const_right _ (-u) tendsto_id
    exact tendsto_const_nhds.div_atTop hsub
  have htot := (hrat.mul hfc).sub htail
  rw [one_mul, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 u)] with v hv
  have hv0 : v ≠ 0 := (lt_of_le_of_lt (le_max_left 0 u) hv).ne'
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 u) hv).ne'
  field_simp [hv0, hvu]

private lemma deriv_lt_of_tendsto_perspective {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) {u : ℝ} (hu : 0 < u) :
    deriv f u < c := by
  have hle_c : ∀ w > 0, deriv f w ≤ c := fun w hw ↦ by
    have hbound : ∀ᶠ v in atTop, deriv f w ≤ (f v - f w) / (v - w) := by
      filter_upwards [eventually_gt_atTop w] with v hv
      have htan := tangent_le_of_convexOn_Ioi_nr hf_sc.convexOn hf_diff hw (hw.trans hv)
      exact (le_div_iff₀ (sub_pos.mpr hv)).mpr (by linarith)
    exact ge_of_tendsto (tendsto_div_sub_atTop (u := w) htend) hbound
  have hsm := strictMonoOn_deriv_of_strictConvexOn_Ioi hf_sc hf_diff hu
    (by linarith : 0 < u + 1) (by linarith)
  exact hsm.trans_le (hle_c (u + 1) (by linarith))

private lemma tendsto_deriv_atTop_of_tendsto_perspective {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (deriv f) atTop (𝓝 c) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf_sc.convexOn.continuousOn_interior
  have hmono := monotoneOn_deriv_of_convexOn_Ioi hf_sc.convexOn hf_diff
  have hlow : ∀ᶠ v in atTop, (f v - f 1) / (v - 1) ≤ deriv f v := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with v hv
    have hcc : ContinuousOn f (Set.Icc 1 v) :=
      hf_cont.mono fun z hz ↦ zero_lt_one.trans_le hz.1
    have hda : ∀ z ∈ Set.Ioo 1 v, HasDerivAt f (deriv f z) z := fun z hz ↦
      (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds (zero_lt_one.trans hz.1))).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hv hcc hda
    rw [← hslope]
    exact hmono (zero_lt_one.trans hξ.1) (zero_lt_one.trans hv) hξ.2.le
  have hhigh : ∀ᶠ v in atTop, deriv f v ≤ c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    exact (deriv_lt_of_tendsto_perspective hf_sc hf_diff htend hv).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_div_sub_atTop htend)
    tendsto_const_nhds hlow hhigh

private lemma le_of_mem_fganConjDom {f : ℝ → ℝ} {c v : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    (hv : v ∈ fganConjDom f) : v ≤ c := by
  obtain ⟨B, hB⟩ := mem_fganConjDom_iff_exists_bound.mp hv
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  have hfu : Tendsto (fun u : ℝ ↦ u⁻¹ * f u) atTop (𝓝 c) :=
    (htend.comp hinv).congr fun u ↦ by simp only [Function.comp_apply, inv_inv]
  have hbu : Tendsto (fun u : ℝ ↦ B * u⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul tendsto_inv_atTop_zero
  have hle : ∀ᶠ u in atTop, v - u⁻¹ * f u ≤ B * u⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hmul := mul_le_mul_of_nonneg_left (hB u hu) (inv_nonneg.mpr hu.le)
    have h1 : u⁻¹ * (u * v - f u) = v - u⁻¹ * f u := by field_simp [hu.ne']
    linarith
  have hlim := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := v)).sub hfu) hbu hle
  linarith

private lemma strictMonoOn_mul_c_sub {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) :
    StrictMonoOn (fun s : ℝ ↦ s * c - f s) (Set.Ioi 0) := by
  intro s hs t ht hst
  have htan := tangent_lt_of_strictConvexOn_Ioi_nr hf_sc hf_diff ht hs hst.ne'
  have hc := deriv_lt_of_tendsto_perspective hf_sc hf_diff htend ht
  dsimp only
  nlinarith [sub_pos.mpr hst]

private lemma tendsto_mul_sub_f_of_mem_fganConjDom {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    (hc_dom : c ∈ fganConjDom f) :
    Tendsto (fun s : ℝ ↦ s * c - f s) atTop (𝓝 (fganConjReal f c)) := by
  have hmono := strictMonoOn_mul_c_sub hf_sc hf_diff htend
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B := fganConjReal f c
  have hcoe_lt : ((B - ε : ℝ) : EReal) < fganConj f c := by
    rw [← coe_fganConjReal_of_mem hc_dom]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [fganConj_apply, TauCeti.fenchelConjugate_apply, lt_iSup_iff] at hcoe_lt
  obtain ⟨s₀, hs₀⟩ := hcoe_lt
  have hs₀_pos : 0 < s₀ := by
    by_contra hnp
    push Not at hnp
    rw [fganExt_of_nonpos f hnp] at hs₀
    simp at hs₀
  rw [fganExt_of_pos f hs₀_pos] at hs₀
  have hsub_eq : ((LinearMap.mul ℝ ℝ s₀ c : ℝ) : EReal) - (f s₀ : EReal) =
      ((s₀ * c - f s₀ : ℝ) : EReal) := by
    simp [EReal.coe_sub]
  rw [hsub_eq, EReal.coe_lt_coe_iff] at hs₀
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := hs₀_pos.trans_le hs
  have hge : B - ε < s * c - f s := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact hs₀
    · exact hs₀.trans (hmono hs₀_pos hs_pos hlt)
  have hle0 := mul_sub_fganConjReal_le hc_dom hs_pos
  have hle : s * c - f s ≤ B := by dsimp [B]; linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_mul_sub_f_atTop_of_not_mem_fganConjDom {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    (hc_ndom : c ∉ fganConjDom f) :
    Tendsto (fun s : ℝ ↦ s * c - f s) atTop atTop := by
  have hmono := strictMonoOn_mul_c_sub hf_sc hf_diff htend
  rw [tendsto_atTop_atTop]
  intro B
  have hex : ∃ s₀ > 0, B < s₀ * c - f s₀ := by
    by_contra hno
    push Not at hno
    exact hc_ndom (mem_fganConjDom_iff_exists_bound.mpr ⟨B, hno⟩)
  obtain ⟨s₀, hs₀_pos, hs₀_gt⟩ := hex
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact hs₀_gt.le
  · exact (hs₀_gt.trans (hmono hs₀_pos (hs₀_pos.trans hlt) hlt)).le

private lemma continuousOn_fganDivCoord_Ici {f : ℝ → ℝ} {c p : ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) (hp : 0 < p) :
    ContinuousOn (fganDivCoord f c p) (Set.Ici 0) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf_conv.continuousOn_interior
  have hpos_cont : ContinuousOn (fganDivCoord f c p) (Set.Ioi 0) := by
    have hcomp : ContinuousOn (fun u : ℝ ↦ u * f (p / u)) (Set.Ioi 0) :=
      continuousOn_id.mul (hf_cont.comp (continuousOn_const.div continuousOn_id
        fun u hu ↦ (Set.mem_Ioi.mp hu).ne') fun u hu ↦ div_pos hp hu)
    exact hcomp.congr fun u hu ↦ fganDivCoord_of_pos f c p hu
  intro u hu
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu_pos
  · change Tendsto (fganDivCoord f c p) (𝓝[Set.Ici 0] 0) (𝓝 (fganDivCoord f c p 0))
    rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [fganDivCoord_zero]
    have hscale : Tendsto (fun u : ℝ ↦ u / p) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦
        div_pos hu hp⟩
      have hc : Continuous (fun u : ℝ ↦ u / p) := by fun_prop
      simpa [zero_div] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun u : ℝ ↦ p * ((u / p) * f (u / p)⁻¹)) (𝓝[>] 0) (𝓝 (c * p)) := by
      simpa [mul_comm] using tendsto_const_nhds.mul (htend.comp hscale)
    refine hprod.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    rw [fganDivCoord_of_pos f c p hu, inv_div]
    field_simp [hp.ne']
  · exact (hpos_cont.continuousAt (Ioi_mem_nhds hu_pos)).continuousWithinAt

private lemma continuousOn_fganDiv {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f)
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x) :
    ContinuousOn (fganDiv f c pData) {q : 𝒩 → ℝ | ∀ x, 0 ≤ q x} := by
  have hsum : ContinuousOn (fun q : 𝒩 → ℝ ↦ ∑ x, fganDivCoord f c (pData x) (q x))
      {q : 𝒩 → ℝ | ∀ x, 0 ≤ q x} :=
    continuousOn_finsetSum Finset.univ fun x _ ↦
      (continuousOn_fganDivCoord_Ici hf_conv htend (hpData_pos x)).comp
        (continuous_apply x).continuousOn fun _ hq ↦ hq x
  exact hsum.congr fun q _ ↦ fganDiv_apply f c pData q

private lemma strictConvexOn_fganDivCoord_Ici {f : ℝ → ℝ} {c p : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c)) (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ici 0) (fganDivCoord f c p) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf_sc.convexOn.continuousOn_interior
  have hhalf : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 < u₂ → u₁ ≠ u₂ →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        fganDivCoord f c p (a * u₁ + b * u₂) <
          a * fganDivCoord f c p u₁ + b * fganDivCoord f c p u₂ := by
    intro u₁ u₂ hu₁ hu₂ hne a b ha hb hab
    have hu_pos : 0 < a * u₁ + b * u₂ := add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le hu₁) (mul_pos hb hu₂)
    rw [fganDivCoord_of_pos f c p hu_pos, fganDivCoord_of_pos f c p hu₂]
    rcases eq_or_lt_of_le hu₁ with rfl | hu₁_pos
    · rw [fganDivCoord_zero, mul_zero, zero_add]
      let x₂ : ℝ := p / u₂
      have hx₂ : 0 < x₂ := div_pos hp hu₂
      have hxb : x₂ < x₂ / b := (lt_div_iff₀ hb).mpr (by nlinarith [hx₂])
      have hcc : ContinuousOn f (Set.Icc x₂ (x₂ / b)) :=
        hf_cont.mono fun z hz ↦ hx₂.trans_le hz.1
      have hda : ∀ z ∈ Set.Ioo x₂ (x₂ / b), HasDerivAt f (deriv f z) z := fun z hz ↦
        (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds (hx₂.trans hz.1))).hasDerivAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxb hcc hda
      have hξ_lt : deriv f ξ < c :=
        deriv_lt_of_tendsto_perspective hf_sc hf_diff htend (hx₂.trans hξ.1)
      have hdiv_eq : p / (b * u₂) = x₂ / b := by dsimp [x₂]; ring
      have hf_diff_eq : f (x₂ / b) - f x₂ = deriv f ξ * (x₂ / b - x₂) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hxb).ne']
      have hsub_pos : 0 < x₂ / b - x₂ := sub_pos.mpr hxb
      have hlt_sub : f (x₂ / b) - f x₂ < c * (x₂ / b - x₂) := by
        rw [hf_diff_eq]; exact mul_lt_mul_of_pos_right hξ_lt hsub_pos
      have hmul := mul_lt_mul_of_pos_left hlt_sub (mul_pos hb hu₂)
      have hid1 : b * u₂ * (c * (x₂ / b - x₂)) = a * (c * p) := by
        have hba : a = 1 - b := by linarith
        dsimp [x₂]
        rw [hba]
        field_simp [hb.ne', hu₂.ne']
      rw [hdiv_eq]
      linarith
    · rw [fganDivCoord_of_pos f c p hu₁_pos]
      let u := a * u₁ + b * u₂
      let lam₁ := a * u₁ / u
      let lam₂ := b * u₂ / u
      have hlam₁ : 0 < lam₁ := div_pos (mul_pos ha hu₁_pos) hu_pos
      have hlam₂ : 0 < lam₂ := div_pos (mul_pos hb hu₂) hu_pos
      have hlam_sum : lam₁ + lam₂ = 1 := by
        dsimp [lam₁, lam₂, u]; rw [← add_div, div_self hu_pos.ne']
      have hcomb : lam₁ • (p / u₁) + lam₂ • (p / u₂) = p / u := by
        simp only [smul_eq_mul, lam₁, lam₂]
        have hu0 : u ≠ 0 := hu_pos.ne'
        field_simp [hu0, hu₁_pos.ne', hu₂.ne']
        exact hab
      have hne_div : p / u₁ ≠ p / u₂ := fun heq ↦ hne (by
        field_simp [hp.ne', hu₁_pos.ne', hu₂.ne'] at heq
        linarith)
      have hsc := hf_sc.2 (div_pos hp hu₁_pos) (div_pos hp hu₂) hne_div hlam₁ hlam₂ hlam_sum
      rw [hcomb] at hsc
      simp only [smul_eq_mul] at hsc
      have hmul := mul_lt_mul_of_pos_left hsc hu_pos
      have hid : u * (lam₁ * f (p / u₁) + lam₂ * f (p / u₂)) =
          a * (u₁ * f (p / u₁)) + b * (u₂ * f (p / u₂)) := by
        dsimp [lam₁, lam₂]
        have hu0 : u ≠ 0 := hu_pos.ne'
        have h1 : u * (a * u₁ / u * f (p / u₁)) = a * (u₁ * f (p / u₁)) := by
          rw [← mul_assoc, mul_comm u _, div_mul_cancel₀ _ hu0]; ring
        have h2 : u * (b * u₂ / u * f (p / u₂)) = b * (u₂ * f (p / u₂)) := by
          rw [← mul_assoc, mul_comm u _, div_mul_cancel₀ _ hu0]; ring
        rw [mul_add, h1, h2]
      linarith
  refine ⟨convex_Ici 0, fun u₁ hu₁ u₂ hu₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu₂) with rfl | hu₂_pos
  · have hu₁_pos : 0 < u₁ := (Set.mem_Ici.mp hu₁).lt_of_ne' hne
    rw [add_comm (a * u₁), add_comm (a * fganDivCoord f c p u₁)]
    exact hhalf 0 u₁ le_rfl hu₁_pos hne.symm b a hb ha (by linarith)
  · exact hhalf u₁ u₂ hu₁ hu₂_pos hne a b ha hb hab

private lemma strictConvexOn_fganDiv {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x) :
    StrictConvexOn ℝ {q : 𝒩 → ℝ | ∀ x, 0 ≤ q x} (fganDiv f c pData) := by
  refine ⟨fun q₁ hq₁ q₂ hq₂ a b ha hb _ x ↦ add_nonneg (mul_nonneg ha (hq₁ x))
    (mul_nonneg hb (hq₂ x)), fun q₁ hq₁ q₂ hq₂ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ x₀ : 𝒩, q₁ x₀ ≠ q₂ x₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  simp only [fganDiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · exact (strictConvexOn_fganDivCoord_Ici hf_sc hf_diff htend (hpData_pos x)).convexOn.2
      (hq₁ x) (hq₂ x) ha.le hb.le hab
  · exact (strictConvexOn_fganDivCoord_Ici hf_sc hf_diff htend (hpData_pos x₀)).2
      (hq₁ x₀) (hq₂ x₀) hx₀ ha hb hab

private lemma fganDiv_nonneg_and_eq_zero_iff {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData q : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hq : q ∈ fganSimplex 𝒩)
    (hpData_pos : ∀ x, 0 < pData x) :
    0 ≤ fganDiv f c pData q ∧ (fganDiv f c pData q = 0 ↔ q = pData) := by
  obtain ⟨_, hpD_sum⟩ := mem_fganSimplex_iff.mp hpData
  obtain ⟨hq_nn, hq_sum⟩ := mem_fganSimplex_iff.mp hq
  let a := deriv f 1
  have ha_lt_c : a < c := deriv_lt_of_tendsto_perspective hf_sc hf_diff htend one_pos
  have hcoord : ∀ x : 𝒩, a * (pData x - q x) ≤ fganDivCoord f c (pData x) (q x) := fun x ↦ by
    rcases (hq_nn x).eq_or_lt with hx0 | hx_pos
    · rw [← hx0, fganDivCoord_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right ha_lt_c.le (hpData_pos x).le
    · rw [fganDivCoord_of_pos f c (pData x) hx_pos]
      have htan := tangent_le_of_convexOn_Ioi_nr hf_sc.convexOn hf_diff one_pos
        (div_pos (hpData_pos x) hx_pos)
      have hmul := mul_le_mul_of_nonneg_left (by dsimp only [a]; linarith :
        a * (pData x / q x - 1) ≤ f (pData x / q x)) (hq_nn x)
      have hident : q x * (a * (pData x / q x - 1)) = a * (pData x - q x) := by
        field_simp [hx_pos.ne']
      linarith
  have hsum0 : ∑ x, a * (pData x - q x) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hpD_sum, hq_sum, sub_self, mul_zero]
  have hnn : 0 ≤ fganDiv f c pData q := by
    rw [fganDiv_apply, ← hsum0]
    exact Finset.sum_le_sum fun x _ ↦ hcoord x
  refine ⟨hnn, ⟨fun heq0 ↦ ?_, ?_⟩⟩
  · by_contra hne
    have hex : ∃ x₀ : 𝒩, q x₀ ≠ pData x₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    have hstrict : a * (pData x₀ - q x₀) < fganDivCoord f c (pData x₀) (q x₀) := by
      rcases (hq_nn x₀).eq_or_lt with hx0 | hx_pos
      · rw [← hx0, fganDivCoord_zero, sub_zero]
        exact mul_lt_mul_of_pos_right ha_lt_c (hpData_pos x₀)
      · rw [fganDivCoord_of_pos f c (pData x₀) hx_pos]
        have hne_div : (1 : ℝ) ≠ pData x₀ / q x₀ := fun h1 ↦ hx₀ (by
          field_simp [hx_pos.ne'] at h1; linarith)
        have htan := tangent_lt_of_strictConvexOn_Ioi_nr hf_sc hf_diff one_pos
          (div_pos (hpData_pos x₀) hx_pos) hne_div
        have hmul := mul_lt_mul_of_pos_left (by dsimp only [a]; linarith :
          a * (pData x₀ / q x₀ - 1) < f (pData x₀ / q x₀)) hx_pos
        have hident : q x₀ * (a * (pData x₀ / q x₀ - 1)) = a * (pData x₀ - q x₀) := by
          field_simp [hx_pos.ne']
        linarith
    have hlt_sum := Finset.sum_lt_sum (fun x _ ↦ hcoord x) ⟨x₀, Finset.mem_univ x₀, hstrict⟩
    rw [fganDiv_apply] at heq0
    linarith
  · intro heq
    rw [heq, fganDiv_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [fganDivCoord_of_pos f c (pData x) (hpData_pos x), div_self (hpData_pos x).ne', hf1,
      mul_zero]

private lemma fganPayoff_le_fganDiv {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData q D : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x) (hq_nn : ∀ x, 0 ≤ q x)
    (hD : D ∈ fganDiscDomain f 𝒩) :
    fganPayoff f pData q D ≤ fganDiv f c pData q := by
  have hD_mem := mem_fganDiscDomain_iff.mp hD
  rw [fganPayoff_eq_sum_sub, fganDiv_apply]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases (hq_nn x).eq_or_lt with hx0 | hx_pos
  · rw [← hx0, fganDivCoord_zero, zero_mul, sub_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_mem_fganConjDom htend (hD_mem x)) (hpData_pos x).le
  · rw [fganDivCoord_of_pos f c (pData x) hx_pos]
    have hyf := mul_sub_fganConjReal_le (hD_mem x) (div_pos (hpData_pos x) hx_pos)
    have hmul := mul_le_mul_of_nonneg_left hyf (hq_nn x)
    have hident : q x * (pData x / q x * D x - fganConjReal f (D x)) =
        pData x * D x - q x * fganConjReal f (D x) := by
      field_simp [hx_pos.ne']
    linarith

private lemma fganDiv_eq_sSup_fganPayoff {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData q : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x) (hq_nn : ∀ x, 0 ≤ q x) :
    sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩) = fganDiv f c pData q := by
  classical
  have hf_conv := hf_sc.convexOn
  have hD0_mem : (fun _ : 𝒩 ↦ deriv f 1) ∈ fganDiscDomain f 𝒩 := mem_fganDiscDomain_iff.mpr fun _ ↦
    (deriv_mem_fganConjDom_and_eq hf_conv hf_diff one_pos).1
  have hbdd : BddAbove ((fganPayoff f pData q) '' fganDiscDomain f 𝒩) :=
    ⟨fganDiv f c pData q, fun _ ⟨D, hD, hEq⟩ ↦
      hEq ▸ fganPayoff_le_fganDiv htend hpData_pos hq_nn hD⟩
  refine le_antisymm (csSup_le ⟨_, _, hD0_mem, rfl⟩ fun _ ⟨D, hD, hEq⟩ ↦
    hEq ▸ fganPayoff_le_fganDiv htend hpData_pos hq_nn hD) ?_
  by_cases hfull : ∀ x : 𝒩, 0 < q x
  · have hmem := (lemma_f_opt_d hf_sc hf_diff hpData_pos hfull).1
    have hval := (lemma_f_opt_d hf_sc hf_diff hpData_pos hfull).2.1
    have heq : fganDiv f c pData q = ∑ x, q x * f (pData x / q x) :=
      Finset.sum_congr rfl fun x _ ↦ fganDivCoord_of_pos f c (pData x) (hfull x)
    rw [heq, ← hval]
    exact le_csSup hbdd ⟨_, hmem, rfl⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hS : 0 < ∑ x : 𝒩, pData x := by
      have : Nonempty 𝒩 := by
        by_contra hemp; rw [not_nonempty_iff] at hemp
        exact hfull fun x ↦ (IsEmpty.false x).elim
      exact Finset.sum_pos (fun x _ ↦ hpData_pos x) Finset.univ_nonempty
    let δ : ℝ := ε / ∑ x : 𝒩, pData x
    have hδ : 0 < δ := div_pos hε hS
    have ht_deriv := tendsto_deriv_atTop_of_tendsto_perspective hf_sc hf_diff htend
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_deriv δ hδ
    let u₀ : ℝ := max N₁ 1
    have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hu₀_close := hN₁ u₀ (le_max_left _ _)
    let v₀ : ℝ := deriv f u₀
    have hv₀_mem : v₀ ∈ fganConjDom f :=
      (deriv_mem_fganConjDom_and_eq hf_conv hf_diff hu₀_pos).1
    have hv₀_ge : c - δ ≤ v₀ := by
      have h := (abs_lt.mp (by simpa [Real.dist_eq] using hu₀_close)).1
      linarith
    let Dε : 𝒩 → ℝ := fun x ↦ if 0 < q x then deriv f (pData x / q x) else v₀
    have hDε_mem : Dε ∈ fganDiscDomain f 𝒩 := mem_fganDiscDomain_iff.mpr fun x ↦ by
      by_cases hx : 0 < q x
      · simp only [Dε, hx, ↓reduceIte]
        exact (deriv_mem_fganConjDom_and_eq hf_conv hf_diff (div_pos (hpData_pos x) hx)).1
      · simp only [Dε, hx, ↓reduceIte]
        exact hv₀_mem
    have hDε_lb : fganDiv f c pData q ≤ fganPayoff f pData q Dε + ε := by
      have hid : ∑ x : 𝒩, pData x * δ = ε := by
        rw [← Finset.sum_mul, show (∑ x : 𝒩, pData x) * δ = ε by dsimp [δ]; field_simp [hS.ne']]
      rw [fganDiv_apply, fganPayoff_eq_sum_sub, ← hid, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases (hq_nn x).eq_or_lt with hx0 | hx_pos
      · have hnot : ¬ (0 < q x) := by linarith
        simp only [Dε, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), ← hx0,
          fganDivCoord_zero, zero_mul, sub_zero]
        nlinarith [hpData_pos x, hv₀_ge]
      · simp only [Dε, hx_pos, ↓reduceIte, fganDivCoord_of_pos f c (pData x) hx_pos]
        have hLF := (deriv_mem_fganConjDom_and_eq hf_conv hf_diff
          (div_pos (hpData_pos x) hx_pos)).2
        rw [hLF]
        have heq : pData x * deriv f (pData x / q x) -
            q x * (pData x / q x * deriv f (pData x / q x) - f (pData x / q x)) =
            q x * f (pData x / q x) := by
          field_simp [hx_pos.ne']; ring
        nlinarith [mul_nonneg (hpData_pos x).le hδ.le]
    exact hDε_lb.trans (add_le_add (le_csSup hbdd ⟨Dε, hDε_mem, rfl⟩) le_rfl)

private lemma fgan_kneserFan_minimax {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩) (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_conv : Convex ℝ 𝒢) (h𝒢_comp : IsCompact 𝒢) :
    GameTheory.maximinValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) =
      GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) := by
  have hD_ne : (fganDiscDomain f 𝒩).Nonempty := ⟨fun _ ↦ deriv f 1,
    mem_fganDiscDomain_iff.mpr fun _ ↦
      (deriv_mem_fganConjDom_and_eq hf_sc.convexOn hf_diff one_pos).1⟩
  have hlsc : ∀ D ∈ fganDiscDomain f 𝒩,
      LowerSemicontinuousOn (fun pG ↦ fganPayoff f pData pG D) 𝒢 := fun D _ ↦
    (continuous_fganPayoff_left f pData D).continuousOn.lowerSemicontinuousOn
  have hconv : ∀ D ∈ fganDiscDomain f 𝒩,
      ConvexOn ℝ 𝒢 (fun pG ↦ fganPayoff f pData pG D) := fun D _ ↦
    convexOn_fganPayoff_left f pData D h𝒢_conv
  have hconc : ∀ pG ∈ 𝒢,
      ConcaveOn ℝ (fganDiscDomain f 𝒩) (fun D ↦ fganPayoff f pData pG D) := fun pG hpG ↦
    concaveOn_fganPayoff_right f pData pG (mem_fganSimplex_iff.mp (h𝒢_sub hpG)).1
  have hbdd_above : ∀ pG ∈ 𝒢,
      BddAbove ((fun D ↦ fganPayoff f pData pG D) '' fganDiscDomain f 𝒩) := fun pG hpG ↦
    ⟨fganDiv f c pData pG, by
      rintro _ ⟨D, hD, rfl⟩
      exact fganPayoff_le_fganDiv htend hpData_pos (mem_fganSimplex_iff.mp (h𝒢_sub hpG)).1 hD⟩
  exact kneserFan_minimax_real h𝒢_ne h𝒢_comp hD_ne (convex_fganDiscDomain f 𝒩) hlsc hconv hconc
    hbdd_above

private lemma hasDerivAt_fganDivCoord_of_pos {f : ℝ → ℝ} {c p u₀ : ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hp : 0 < p) (hu₀ : 0 < u₀) :
    HasDerivAt (fganDivCoord f c p) (-fganConjReal f (deriv f (p / u₀))) u₀ := by
  have hdiv_d : HasDerivAt (fun u : ℝ ↦ p / u) (-p / u₀ ^ 2) u₀ := by
    have hinv := hasDerivAt_inv hu₀.ne'
    simpa [div_eq_mul_inv, neg_div] using hinv.const_mul p
  have hf_d : HasDerivAt f (deriv f (p / u₀)) (p / u₀) :=
    (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds (div_pos hp hu₀))).hasDerivAt
  have hcomp := hf_d.comp u₀ hdiv_d
  have hmul := (hasDerivAt_id u₀).mul hcomp
  have hLF := (deriv_mem_fganConjDom_and_eq hf_conv hf_diff (div_pos hp hu₀)).2
  have hval : 1 * f (p / u₀) + u₀ * (deriv f (p / u₀) * (-p / u₀ ^ 2)) =
      -fganConjReal f (deriv f (p / u₀)) := by
    rw [hLF]
    field_simp [hu₀.ne']
    ring
  have hev : (fun u : ℝ ↦ u * f (p / u)) =ᶠ[𝓝 u₀] fganDivCoord f c p :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu₀) fun u hu ↦
      (fganDivCoord_of_pos f c p hu).symm
  exact (hmul.congr_deriv hval).congr_of_eventuallyEq hev.symm

private lemma fgan_full_support_gen_opt {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩) (h𝒢_conv : Convex ℝ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢)
    (hmin : ∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤ fganDiv f c pData pG)
    (hpGStar_pos : ∀ x, 0 < pGStar x) :
    ∀ pG ∈ 𝒢,
      fganPayoff f pData pGStar (fganOptDisc f pData pGStar) ≤
        fganPayoff f pData pG (fganOptDisc f pData pGStar) := by
  intro pG hpG
  obtain ⟨hpG_nn, _⟩ := mem_fganSimplex_iff.mp (h𝒢_sub hpG)
  set DStar := fganOptDisc f pData pGStar
  let hdir : ℝ → ℝ := fun t ↦ fganDiv f c pData ((1 - t) • pGStar + t • pG)
  have hcoord : ∀ x : 𝒩,
      HasDerivAt (fun t : ℝ ↦ fganDivCoord f c (pData x) ((1 - t) * pGStar x + t * pG x))
        (-(pG x - pGStar x) * fganConjReal f (DStar x)) 0 := fun x ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ (1 - t) * pGStar x + t * pG x) (pG x - pGStar x) 0 := by
      have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (pGStar x)
      exact (h1.add ((hasDerivAt_id (0 : ℝ)).mul_const (pG x))).congr_deriv (by ring)
    have h0_eq : (1 - (0 : ℝ)) * pGStar x + 0 * pG x = pGStar x := by ring
    have hd := hasDerivAt_fganDivCoord_of_pos (c := c) hf_conv hf_diff (hpData_pos x)
      (hpGStar_pos x)
    have hd' : HasDerivAt (fganDivCoord f c (pData x)) (-fganConjReal f (DStar x))
        ((1 - (0 : ℝ)) * pGStar x + 0 * pG x) := by
      rw [h0_eq]; dsimp [DStar]; rw [fganOptDisc_apply]; exact hd
    refine (hd'.comp 0 haff).congr_deriv ?_
    ring
  have hderiv_sum :
      HasDerivAt hdir (∑ x : 𝒩, -(pG x - pGStar x) * fganConjReal f (DStar x)) 0 := by
    simpa [hdir, fganDiv_apply] using HasDerivAt.fun_sum fun x _ ↦ hcoord x
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (hdir (0 + t) - hdir 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr ?_)
    have hmem : (1 - t) • pGStar + t • pG ∈ 𝒢 :=
      h𝒢_conv hpGStar hpG (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simpa [hdir] using hmin _ hmem
  have hL_nn : 0 ≤ ∑ x : 𝒩, -(pG x - pGStar x) * fganConjReal f (DStar x) :=
    ge_of_tendsto hderiv_sum.tendsto_slope_zero_right hslope_nn
  have hdiff : fganPayoff f pData pG DStar - fganPayoff f pData pGStar DStar =
      ∑ x : 𝒩, -(pG x - pGStar x) * fganConjReal f (DStar x) := by
    rw [fganPayoff_eq_sum_sub, fganPayoff_eq_sum_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma fgan_boundary_support_and_gen_opt {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩) (h𝒢_conv : Convex ℝ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar_mem : pGStar ∈ 𝒢)
    (hpGStar_min : ∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤ fganDiv f c pData pG) :
    (∀ x₀ : 𝒩, pGStar x₀ = 0 → ∀ pG ∈ 𝒢, c ∈ fganConjDom f ∨ pG x₀ = 0) ∧
    (∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤ ∑ x, (pData x * fganOptDiscExt f c pData pGStar x -
      if pG x = 0 then 0 else pG x * fganConjReal f (fganOptDiscExt f c pData pGStar x))) := by
  classical
  obtain ⟨hpGStar_nn, _⟩ := mem_fganSimplex_iff.mp (h𝒢_sub hpGStar_mem)
  have hsupp : ∀ x₀ : 𝒩, pGStar x₀ = 0 → ∀ pG ∈ 𝒢, c ∈ fganConjDom f ∨ pG x₀ = 0 := by
    intro x₀ hx₀ pG hpG
    by_contra hcon
    push Not at hcon
    obtain ⟨hc_ndom, hu₀_ne⟩ := hcon
    obtain ⟨hpG_nn, _⟩ := mem_fganSimplex_iff.mp (h𝒢_sub hpG)
    have hu₀ : 0 < pG x₀ := (hpG_nn x₀).lt_of_ne' hu₀_ne
    let M : ℝ := ∑ x ∈ Finset.univ.erase x₀,
      (fganDivCoord f c (pData x) (pG x) - fganDivCoord f c (pData x) (pGStar x))
    have hlim := tendsto_mul_sub_f_atTop_of_not_mem_fganConjDom hf_sc hf_diff htend hc_ndom
    have harg : Tendsto (fun t : ℝ ↦ pData x₀ / (t * pG x₀)) (𝓝[>] 0) atTop := by
      have hm : Tendsto (fun t : ℝ ↦ t * pG x₀) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦
          mul_pos ht hu₀⟩
        have hc : Continuous (fun t : ℝ ↦ t * pG x₀) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact Tendsto.const_mul_atTop (hpData_pos x₀) (tendsto_inv_nhdsGT_zero.comp hm)
    obtain ⟨t, ht_big, ht_pos, ht_lt1⟩ :=
      (((hlim.comp harg).eventually_gt_atTop ((|M| + 1) / pG x₀)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    let qt : 𝒩 → ℝ := (1 - t) • pGStar + t • pG
    have hqt_mem : qt ∈ 𝒢 := h𝒢_conv hpGStar_mem hpG (by linarith) ht_pos.le (by ring)
    have hmin_qt : 0 ≤ (fganDiv f c pData qt - fganDiv f c pData pGStar) / t :=
      div_nonneg (sub_nonneg.mpr (hpGStar_min qt hqt_mem)) ht_pos.le
    have hother : ∀ x ∈ Finset.univ.erase x₀,
        (fganDivCoord f c (pData x) (qt x) - fganDivCoord f c (pData x) (pGStar x)) / t ≤
          fganDivCoord f c (pData x) (pG x) - fganDivCoord f c (pData x) (pGStar x) := by
      intro x _
      have hcvx := (strictConvexOn_fganDivCoord_Ici hf_sc hf_diff htend
        (hpData_pos x)).convexOn.2 (hpGStar_nn x) (hpG_nn x) (by linarith : 0 ≤ 1 - t)
        ht_pos.le (by ring)
      simp only [smul_eq_mul] at hcvx
      rw [div_le_iff₀ ht_pos]
      change fganDivCoord f c (pData x) ((1 - t) * pGStar x + t * pG x) -
        fganDivCoord f c (pData x) (pGStar x) ≤ _
      linarith
    have hx₀_val : (fganDivCoord f c (pData x₀) (qt x₀) -
        fganDivCoord f c (pData x₀) (pGStar x₀)) / t ≤ -(|M| + 1) := by
      have hqt₀ : qt x₀ = t * pG x₀ := by simp [qt, hx₀]
      rw [hqt₀, hx₀, fganDivCoord_of_pos f c (pData x₀) (mul_pos ht_pos hu₀), fganDivCoord_zero]
      have hmul := mul_lt_mul_of_pos_left ht_big hu₀
      dsimp only [Function.comp_apply] at hmul
      have hdiv_r : pG x₀ * ((|M| + 1) / pG x₀) = |M| + 1 := by field_simp [hu₀.ne']
      rw [hdiv_r] at hmul
      have hid : (t * pG x₀ * f (pData x₀ / (t * pG x₀)) - c * pData x₀) / t =
          -(pG x₀ * (pData x₀ / (t * pG x₀) * c - f (pData x₀ / (t * pG x₀)))) := by
        field_simp [ht_pos.ne', hu₀.ne']; ring
      linarith
    have hsplit : (fganDiv f c pData qt - fganDiv f c pData pGStar) / t =
        (fganDivCoord f c (pData x₀) (qt x₀) - fganDivCoord f c (pData x₀) (pGStar x₀)) / t +
          ∑ x ∈ Finset.univ.erase x₀,
            (fganDivCoord f c (pData x) (qt x) - fganDivCoord f c (pData x) (pGStar x)) / t := by
      rw [fganDiv_apply, fganDiv_apply, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    linarith [hsplit ▸ add_le_add hx₀_val (Finset.sum_le_sum hother), le_abs_self M]
  refine ⟨hsupp, fun pG hpG ↦ ?_⟩
  obtain ⟨hpG_nn, _⟩ := mem_fganSimplex_iff.mp (h𝒢_sub hpG)
  set DStar := fganOptDiscExt f c pData pGStar
  let L : 𝒩 → ℝ := fun x ↦
    (pData x * DStar x - if pG x = 0 then 0 else pG x * fganConjReal f (DStar x)) -
      (pData x * DStar x - if pGStar x = 0 then 0 else pGStar x * fganConjReal f (DStar x))
  have htend_coord : ∀ x : 𝒩,
      Tendsto (fun t : ℝ ↦ (fganDivCoord f c (pData x) ((1 - t) * pGStar x + t * pG x) -
        fganDivCoord f c (pData x) (pGStar x)) / t) (𝓝[>] 0) (𝓝 (L x)) := fun x ↦ by
    rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
    · rcases (hpG_nn x).eq_or_lt with hg0 | hg_pos
      · have hL0 : L x = 0 := by simp [L, ← hx0, ← hg0]
        rw [hL0]
        have hconst : (fun t : ℝ ↦ (fganDivCoord f c (pData x) ((1 - t) * pGStar x + t * pG x) -
            fganDivCoord f c (pData x) (pGStar x)) / t) = fun _ ↦ 0 := by
          ext t; simp [← hx0, ← hg0]
        rw [hconst]
        exact tendsto_const_nhds
      · have hc_dom : c ∈ fganConjDom f :=
          (hsupp x hx0.symm pG hpG).resolve_right hg_pos.ne'
        have hL_eq : L x = -pG x * fganConjReal f c := by
          have hD : DStar x = c := fganOptDiscExt_of_nonpos f c pData pGStar hx0.symm.le
          simp [L, ← hx0, hg_pos.ne', hD]
        rw [hL_eq]
        have harg : Tendsto (fun t : ℝ ↦ pData x / (t * pG x)) (𝓝[>] 0) atTop := by
          have hm : Tendsto (fun t : ℝ ↦ t * pG x) (𝓝[>] 0) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦
              mul_pos ht hg_pos⟩
            have hc : Continuous (fun t : ℝ ↦ t * pG x) := by fun_prop
            simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          exact Tendsto.const_mul_atTop (hpData_pos x) (tendsto_inv_nhdsGT_zero.comp hm)
        have hlim := (tendsto_mul_sub_f_of_mem_fganConjDom hf_sc hf_diff htend hc_dom).comp harg
        have hneg := hlim.const_mul (-pG x)
        refine hneg.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have htu : 0 < (1 - t) * pGStar x + t * pG x := by
          rw [← hx0, mul_zero, zero_add]; exact mul_pos ht hg_pos
        dsimp only [Function.comp_apply]
        rw [fganDivCoord_of_pos f c (pData x) htu, ← hx0, fganDivCoord_zero]
        have hpos_t : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
        have hpos_g : pG x ≠ 0 := hg_pos.ne'
        simp only [mul_zero, zero_add]
        field_simp [hpos_t, hpos_g]
        ring
    · have haff : HasDerivAt (fun t : ℝ ↦ (1 - t) * pGStar x + t * pG x) (pG x - pGStar x) 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (pGStar x)
        exact (h1.add ((hasDerivAt_id (0 : ℝ)).mul_const (pG x))).congr_deriv (by ring)
      have hd := hasDerivAt_fganDivCoord_of_pos (c := c) hf_sc.convexOn hf_diff (hpData_pos x)
        hx_pos
      have h0_eq : (1 - (0 : ℝ)) * pGStar x + 0 * pG x = pGStar x := by ring
      have hD : DStar x = deriv f (pData x / pGStar x) := fganOptDiscExt_of_pos f c pData pGStar
        hx_pos
      have hd' : HasDerivAt (fganDivCoord f c (pData x)) (-fganConjReal f (DStar x))
          ((1 - (0 : ℝ)) * pGStar x + 0 * pG x) := by
        rw [h0_eq, hD]; exact hd
      have hcomp := (hd'.comp 0 haff).tendsto_slope_zero_right
      have hL_eq : -fganConjReal f (DStar x) * (pG x - pGStar x) = L x := by
        by_cases hg0 : pG x = 0 <;> simp [L, hx_pos.ne', hg0] <;> ring
      rw [hL_eq] at hcomp
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      simp only [Function.comp_apply, zero_add, h0_eq, smul_eq_mul, div_eq_inv_mul]
  have htend_sum :
      Tendsto (fun t : ℝ ↦ (fganDiv f c pData ((1 - t) • pGStar + t • pG) -
        fganDiv f c pData pGStar) / t) (𝓝[>] 0) (𝓝 (∑ x : 𝒩, L x)) := by
    have hs := tendsto_finsetSum Finset.univ fun x _ ↦ htend_coord x
    refine hs.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp only [fganDiv_apply, ← Finset.sum_sub_distrib, Finset.sum_div, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (fganDiv f c pData ((1 - t) • pGStar + t • pG) - fganDiv f c pData pGStar) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine div_nonneg (sub_nonneg.mpr (hpGStar_min _
      (h𝒢_conv hpGStar_mem hpG (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)))) ht.1.le
  have hL_sum_nn : 0 ≤ ∑ x : 𝒩, L x := ge_of_tendsto htend_sum hnonneg
  have hval_star : ∑ x : 𝒩, (pData x * DStar x -
      if pGStar x = 0 then 0 else pGStar x * fganConjReal f (DStar x)) =
      fganDiv f c pData pGStar := by
    rw [fganDiv_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
    · dsimp only [DStar]
      rw [← hx0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), sub_zero,
        fganOptDiscExt_of_nonpos f c pData pGStar hx0.symm.le, fganDivCoord_zero]
      ring
    · dsimp only [DStar]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx_pos.ne' h).elim),
        fganOptDiscExt_of_pos f c pData pGStar hx_pos, fganDivCoord_of_pos f c (pData x) hx_pos]
      have hLF := (deriv_mem_fganConjDom_and_eq hf_sc.convexOn hf_diff
        (div_pos (hpData_pos x) hx_pos)).2
      rw [hLF]
      field_simp [hx_pos.ne']
      ring
  have hsplit_L : ∑ x : 𝒩, L x =
      (∑ x, (pData x * DStar x -
        if pG x = 0 then 0 else pG x * fganConjReal f (DStar x))) - fganDiv f c pData pGStar := by
    dsimp only [L]
    rw [Finset.sum_sub_distrib, hval_star]
  linarith

end Helpers

/-! ### 3. Main Non-Realizable $f$-GAN Minimax Theorems (`\label{lemma:f-non-realizable}`) -/

section MainTheorems

/-- **Non-realizable $f$-GAN minimax & equilibrium characterization**
(Lemma 13, `appendix/gan_connections.tex:295-320`): for strictly convex
differentiable `f` on `(0, ∞)` with `f 1 = 0` and finite perspective limit `c` (`t * f t⁻¹ → c`
as `t → 0⁺`), full-support `pData ∈ fganSimplex 𝒩`, and nonempty convex compact
`𝒢 ⊆ fganSimplex 𝒩` with `pData ∉ 𝒢`:
1. Kneser–Fan minimax equality holds (`maximinValue = minimaxValue`) with strictly positive value.
2. There exists a unique `pGStar ∈ 𝒢` minimizing `fganDiv f c pData` over `𝒢`, attaining the
   minimax game value, and if `c ∉ fganConjDom f`, `pGStar x = 0` forces `pG x = 0` for all
   `pG ∈ 𝒢`.
3. Setting `DStar := fganOptDiscExt f c pData pGStar`, `fganPayoff f pData pGStar D ≤
   fganDiv f c pData pGStar` for all `D ∈ fganDiscDomain f 𝒩` (attained iff `pGStar > 0` or
   `c ∈ fganConjDom f`, and `D = DStar`), the support-guarded generator variational inequality
   holds for all `pG ∈ 𝒢`, and whenever `(∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f`,
   `(pGStar, DStar)` is a genuine `IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)`. -/
theorem lemma_f_non_realizable {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} {c : ℝ}
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf1 : f 1 = 0) (htend : Tendsto (fun t : ℝ ↦ t * f t⁻¹) (𝓝[>] 0) (𝓝 c))
    {pData : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩) (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_conv : Convex ℝ 𝒢) (h𝒢_comp : IsCompact 𝒢) (hp_not : pData ∉ 𝒢) :
    GameTheory.maximinValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) =
      GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) ∧
    0 < GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) ∧
    ∃! pGStar, pGStar ∈ 𝒢 ∧
      (∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤ fganDiv f c pData pG) ∧
      (∀ x : 𝒩, pGStar x = 0 → ∀ pG ∈ 𝒢, c ∈ fganConjDom f ∨ pG x = 0) ∧
      fganDiv f c pData pGStar =
        GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) ∧
      (∀ D ∈ fganDiscDomain f 𝒩,
        fganPayoff f pData pGStar D ≤ fganDiv f c pData pGStar) ∧
      (∀ D ∈ fganDiscDomain f 𝒩,
        fganPayoff f pData pGStar D = fganDiv f c pData pGStar ↔
          ((∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f) ∧
            D = fganOptDiscExt f c pData pGStar) ∧
      (∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤
        ∑ x, (pData x * fganOptDiscExt f c pData pGStar x -
          if pG x = 0 then 0 else pG x * fganConjReal f (fganOptDiscExt f c pData pGStar x))) ∧
      (((∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f) →
        fganOptDiscExt f c pData pGStar ∈ fganDiscDomain f 𝒩 ∧
          IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)
            pGStar (fganOptDiscExt f c pData pGStar)) := by
  have hf_conv := hf_sc.convexOn
  have h𝒢_nn : 𝒢 ⊆ {q : 𝒩 → ℝ | ∀ x, 0 ≤ q x} := fun q hq ↦
    (mem_fganSimplex_iff.mp (h𝒢_sub hq)).1
  have hcont_div : ContinuousOn (fganDiv f c pData) 𝒢 :=
    (continuousOn_fganDiv hf_conv htend hpData_pos).mono h𝒢_nn
  obtain ⟨pGStar, hpGStar_mem, hpGStar_min⟩ := h𝒢_comp.exists_isMinOn h𝒢_ne hcont_div
  have hpGStar_simp : pGStar ∈ fganSimplex 𝒩 := h𝒢_sub hpGStar_mem
  have hpGStar_nn : ∀ x, 0 ≤ pGStar x := (mem_fganSimplex_iff.mp hpGStar_simp).1
  have hsc_div := strictConvexOn_fganDiv hf_sc hf_diff htend hpData_pos
  have hpGStar_uniq : ∀ q ∈ 𝒢,
      (∀ r ∈ 𝒢, fganDiv f c pData q ≤ fganDiv f c pData r) → q = pGStar := by
    intro q hq hq_min
    by_contra hne
    have hmid_mem : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pGStar ∈ 𝒢 :=
      h𝒢_conv hq hpGStar_mem (by norm_num) (by norm_num) (by norm_num)
    have hlt := hsc_div.2 (h𝒢_nn hq) (h𝒢_nn hpGStar_mem) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h1 : fganDiv f c pData pGStar ≤ fganDiv f c pData q := hpGStar_min hq
    have h2 : fganDiv f c pData q ≤ fganDiv f c pData pGStar := hq_min pGStar hpGStar_mem
    have h3 : fganDiv f c pData pGStar ≤
        fganDiv f c pData ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pGStar) := hpGStar_min hmid_mem
    linarith
  have hminimax_val :
      GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) =
        fganDiv f c pData pGStar := by
    have himg : (fun q ↦ sSup ((fganPayoff f pData q) '' fganDiscDomain f 𝒩)) '' 𝒢 =
        (fganDiv f c pData) '' 𝒢 := image_congr fun q hq ↦
      fganDiv_eq_sSup_fganPayoff hf_sc hf_diff htend hpData_pos (h𝒢_nn hq)
    rw [GameTheory.minimaxValue_def, himg]
    exact le_antisymm
      (csInf_le (h𝒢_comp.image_of_continuousOn hcont_div).bddBelow ⟨pGStar, hpGStar_mem, rfl⟩)
      (le_csInf (h𝒢_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hpGStar_min hq))
  have hv_pos : 0 < GameTheory.minimaxValue 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData) := by
    rw [hminimax_val]
    obtain ⟨hnn, hzero_iff⟩ := fganDiv_nonneg_and_eq_zero_iff hf_sc hf_diff hf1 htend hpData
      hpGStar_simp hpData_pos
    exact hnn.lt_of_ne' fun heq0 ↦ hp_not ((hzero_iff.mp heq0) ▸ hpGStar_mem)
  obtain ⟨hsupp, hB_guard⟩ := fgan_boundary_support_and_gen_opt hf_sc hf_diff htend hpData_pos
    h𝒢_sub h𝒢_conv hpGStar_mem fun q hq ↦ hpGStar_min hq
  have hA_le : ∀ D ∈ fganDiscDomain f 𝒩,
      fganPayoff f pData pGStar D ≤ fganDiv f c pData pGStar := fun D hD ↦
    fganPayoff_le_fganDiv htend hpData_pos hpGStar_nn hD
  have hA_eq_iff : ∀ D ∈ fganDiscDomain f 𝒩,
      fganPayoff f pData pGStar D = fganDiv f c pData pGStar ↔
        ((∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f) ∧
          D = fganOptDiscExt f c pData pGStar := by
    intro D hD
    have hD_mem := mem_fganDiscDomain_iff.mp hD
    set DStar := fganOptDiscExt f c pData pGStar
    have hterm_le : ∀ x ∈ (Finset.univ : Finset 𝒩),
        pData x * D x - pGStar x * fganConjReal f (D x) ≤
          fganDivCoord f c (pData x) (pGStar x) := fun x _ ↦ by
      rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
      · rw [← hx0, fganDivCoord_zero, zero_mul, sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_mem_fganConjDom htend (hD_mem x)) (hpData_pos x).le
      · rw [fganDivCoord_of_pos f c (pData x) hx_pos]
        have hyf := mul_sub_fganConjReal_le (hD_mem x) (div_pos (hpData_pos x) hx_pos)
        have hmul := mul_le_mul_of_nonneg_left hyf hx_pos.le
        have hident : pGStar x * (pData x / pGStar x * D x - fganConjReal f (D x)) =
            pData x * D x - pGStar x * fganConjReal f (D x) := by
          field_simp [hx_pos.ne']
        linarith
    constructor
    · intro heq
      rw [fganPayoff_eq_sum_sub, fganDiv_apply] at heq
      have hall := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq
      have hcoord_eq : ∀ x : 𝒩, D x = DStar x ∧ (pGStar x = 0 → c ∈ fganConjDom f) := fun x ↦ by
        have hx := hall x (Finset.mem_univ x)
        rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
        · rw [← hx0, fganDivCoord_zero, zero_mul, sub_zero] at hx
          have hDx_c : D x = c := mul_left_cancel₀ (hpData_pos x).ne' (by linarith)
          have hDStar_x : DStar x = c := fganOptDiscExt_of_nonpos f c pData pGStar hx0.symm.le
          exact ⟨hDx_c.trans hDStar_x.symm, fun _ ↦ hDx_c ▸ hD_mem x⟩
        · rw [fganDivCoord_of_pos f c (pData x) hx_pos] at hx
          have hyf_eq : pData x / pGStar x * D x - fganConjReal f (D x) =
              f (pData x / pGStar x) := by
            apply mul_left_cancel₀ hx_pos.ne'
            have hident : pGStar x * (pData x / pGStar x * D x - fganConjReal f (D x)) =
                pData x * D x - pGStar x * fganConjReal f (D x) := by
              field_simp [hx_pos.ne']
            linarith
          have hDx_eq := (mul_sub_fganConjReal_eq_iff hf_conv hf_diff
            (div_pos (hpData_pos x) hx_pos) (hD_mem x)).mp hyf_eq
          have hDStar_x : DStar x = deriv f (pData x / pGStar x) :=
            fganOptDiscExt_of_pos f c pData pGStar hx_pos
          exact ⟨hDx_eq.trans hDStar_x.symm, fun h0 ↦ (hx_pos.ne' h0).elim⟩
      have hor : (∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f := by
        by_cases hfull : ∀ x, 0 < pGStar x
        · exact Or.inl hfull
        · push Not at hfull
          obtain ⟨x₀, hx₀_le⟩ := hfull
          exact Or.inr ((hcoord_eq x₀).2 (le_antisymm hx₀_le (hpGStar_nn x₀)))
      exact ⟨hor, funext fun x ↦ (hcoord_eq x).1⟩
    · rintro ⟨hor, rfl⟩
      rw [fganPayoff_eq_sum_sub, fganDiv_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
      · dsimp only [DStar]
        rw [← hx0, zero_mul, sub_zero, fganDivCoord_zero,
          fganOptDiscExt_of_nonpos f c pData pGStar hx0.symm.le, mul_comm]
      · dsimp only [DStar]
        rw [fganOptDiscExt_of_pos f c pData pGStar hx_pos,
          fganDivCoord_of_pos f c (pData x) hx_pos]
        have hLF := (deriv_mem_fganConjDom_and_eq hf_conv hf_diff
          (div_pos (hpData_pos x) hx_pos)).2
        rw [hLF]
        field_simp [hx_pos.ne']
        ring
  have hSaddle_of : ((∀ x, 0 < pGStar x) ∨ c ∈ fganConjDom f) →
      fganOptDiscExt f c pData pGStar ∈ fganDiscDomain f 𝒩 ∧
        IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)
          pGStar (fganOptDiscExt f c pData pGStar) := by
    intro hor
    have hDStar_mem : fganOptDiscExt f c pData pGStar ∈ fganDiscDomain f 𝒩 :=
      mem_fganDiscDomain_iff.mpr fun x ↦ by
        rcases (hpGStar_nn x).eq_or_lt with hx0 | hx_pos
        · rw [fganOptDiscExt_of_nonpos f c pData pGStar hx0.symm.le]
          rcases hor with hfull | hc_dom
          · exact ((hfull x).ne' hx0.symm).elim
          · exact hc_dom
        · rw [fganOptDiscExt_of_pos f c pData pGStar hx_pos]
          exact (deriv_mem_fganConjDom_and_eq hf_conv hf_diff (div_pos (hpData_pos x) hx_pos)).1
    have hval_star : fganPayoff f pData pGStar (fganOptDiscExt f c pData pGStar) =
        fganDiv f c pData pGStar := (hA_eq_iff _ hDStar_mem).mpr ⟨hor, rfl⟩
    refine ⟨hDStar_mem, fun pG hpG D hD ↦ ?_⟩
    have h1 : fganPayoff f pData pGStar D ≤
        fganPayoff f pData pGStar (fganOptDiscExt f c pData pGStar) :=
      hval_star ▸ hA_le D hD
    have h2 : fganPayoff f pData pGStar (fganOptDiscExt f c pData pGStar) ≤
        fganPayoff f pData pG (fganOptDiscExt f c pData pGStar) := by
      have hg := hB_guard pG hpG
      rw [← hval_star] at hg
      refine hg.trans_eq ?_
      rw [fganPayoff_eq_sum_sub]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h0 : pG x = 0 <;> simp [h0]
    exact h1.trans h2
  refine ⟨fgan_kneserFan_minimax hf_sc hf_diff htend hpData_pos h𝒢_sub h𝒢_ne h𝒢_conv h𝒢_comp,
    hv_pos, pGStar, ?_, fun q hq ↦ hpGStar_uniq q hq.1 hq.2.1⟩
  exact ⟨hpGStar_mem, fun q hq ↦ hpGStar_min hq, hsupp, hminimax_val.symm, hA_le, hA_eq_iff,
    hB_guard, hSaddle_of⟩

/-- **Full-support saddle-point specialization of `lemma_f_non_realizable`**: whenever the
minimizer `pGStar ∈ 𝒢` of `fganDiv f c pData` has full support (`∀ x, 0 < pGStar x`),
`fganOptDisc f pData pGStar ∈ fganDiscDomain f 𝒩` and `(pGStar, fganOptDisc f pData pGStar)` is a
genuine `IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)`. -/
theorem lemma_f_non_realizable_full_support {𝒩 : Type*} [Fintype 𝒩] {f : ℝ → ℝ} (c : ℝ)
    (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f) (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    {pData : 𝒩 → ℝ} (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩) (h𝒢_conv : Convex ℝ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢)
    (hmin : ∀ pG ∈ 𝒢, fganDiv f c pData pGStar ≤ fganDiv f c pData pG)
    (hpGStar_pos : ∀ x, 0 < pGStar x) :
    fganOptDisc f pData pGStar ∈ fganDiscDomain f 𝒩 ∧
      IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)
        pGStar (fganOptDisc f pData pGStar) := by
  have hd := lemma_f_opt_d hf_sc hf_diff hpData_pos hpGStar_pos
  have hB := fgan_full_support_gen_opt hf_sc.convexOn hf_diff hpData_pos h𝒢_sub h𝒢_conv hpGStar
    hmin hpGStar_pos
  exact ⟨hd.1, fun pG hpG D hD ↦ (hd.2.2.1 D hD).trans (hB pG hpG)⟩

/-- **Full-support `InformationTheory.fDiv` saddle-point specialization**: when every `q ∈ 𝒢`
has full support and `pGStar ∈ 𝒢` minimizes `(InformationTheory.fDiv f (fganMeasure pData)
(fganMeasure ·)).toReal` over `𝒢`, `(pGStar, fganOptDisc f pData pGStar)` is a saddle point on
`𝒢 × fganDiscDomain f 𝒩`. -/
theorem lemma_f_non_realizable_full_support_fDiv {𝒩 : Type*} [Fintype 𝒩] [MeasurableSpace 𝒩]
    [DiscreteMeasurableSpace 𝒩] {f : ℝ → ℝ} (hf_sc : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf1 : f 1 = 0)
    {pData : 𝒩 → ℝ} (hpData : pData ∈ fganSimplex 𝒩) (hpData_pos : ∀ x, 0 < pData x)
    {𝒢 : Set (𝒩 → ℝ)} (h𝒢 : ∀ q ∈ 𝒢, q ∈ fganSimplex 𝒩 ∧ ∀ x, 0 < q x) (h𝒢_conv : Convex ℝ 𝒢)
    {pGStar : 𝒩 → ℝ} (hpGStar : pGStar ∈ 𝒢)
    (hmin : ∀ pG ∈ 𝒢,
      (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pGStar)).toReal ≤
        (InformationTheory.fDiv f (fganMeasure pData) (fganMeasure pG)).toReal) :
    fganOptDisc f pData pGStar ∈ fganDiscDomain f 𝒩 ∧
      IsSaddlePointOn 𝒢 (fganDiscDomain f 𝒩) (fganPayoff f pData)
        pGStar (fganOptDisc f pData pGStar) := by
  have h𝒢_sub : 𝒢 ⊆ fganSimplex 𝒩 := fun q hq ↦ (h𝒢 q hq).1
  have hmin_div : ∀ pG ∈ 𝒢, fganDiv f 0 pData pGStar ≤ fganDiv f 0 pData pG := fun pG hpG ↦ by
    rw [fganDiv_eq_fDiv_toReal_of_pos 0 hf_sc.convexOn hf_diff hf1 hpData (h𝒢 pGStar hpGStar).1
        hpData_pos (h𝒢 pGStar hpGStar).2,
      fganDiv_eq_fDiv_toReal_of_pos 0 hf_sc.convexOn hf_diff hf1 hpData (h𝒢 pG hpG).1
        hpData_pos (h𝒢 pG hpG).2]
    exact hmin pG hpG
  exact lemma_f_non_realizable_full_support 0 hf_sc hf_diff hpData_pos h𝒢_sub h𝒢_conv hpGStar
    hmin_div (h𝒢 pGStar hpGStar).2

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` for Squared Hellinger -/

section HellingerWitness

private noncomputable def hellingerF : ℝ → ℝ :=
  fun u ↦ (√u - 1) ^ 2

private noncomputable def hellingerTargetFin2 : Fin 2 → ℝ :=
  ![1 / 5, 4 / 5]

private noncomputable def hellingerMidFin2 : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

private def hellingerHalfSetFin2 : Set (Fin 2 → ℝ) :=
  {q : Fin 2 → ℝ | q ∈ fganSimplex (Fin 2) ∧ 1 / 2 ≤ q 0}

private lemma strictConvexOn_hellingerF : StrictConvexOn ℝ (Set.Ioi 0) hellingerF := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := le_of_lt hx
  have hy0 : 0 ≤ y := le_of_lt hy
  have hsc := Real.strictConcaveOn_sqrt.2 hx0 hy0 hxy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  have hexp : ∀ z : ℝ, 0 ≤ z → hellingerF z = z - 2 * √z + 1 := fun z hz ↦ by
    dsimp [hellingerF]; rw [sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (a * x + b * y) (add_nonneg (mul_nonneg ha.le hx0) (mul_nonneg hb.le hy0)),
    hexp x hx0, hexp y hy0]
  linarith

private lemma hasDerivAt_hellingerF {u : ℝ} (hu : 0 < u) :
    HasDerivAt hellingerF (1 - (√u)⁻¹) u := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √u)) u := by
    simpa [one_div] using Real.hasDerivAt_sqrt hu.ne'
  have hsub := hsqrt.sub_const (1 : ℝ)
  have hsq := hsub.pow 2
  refine hsq.congr_deriv ?_
  have hsqrt_ne : √u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  field_simp [hsqrt_ne]
  ring

private lemma tendsto_hellingerF_perspective :
    Tendsto (fun t : ℝ ↦ t * hellingerF t⁻¹) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hc : Continuous (fun t : ℝ ↦ (1 - √t) ^ 2) := by fun_prop
  have h0 : (1 - √(0 : ℝ)) ^ 2 = 1 := by simp
  have ht : Tendsto (fun t : ℝ ↦ (1 - √t) ^ 2) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' (eventually_nhdsWithin_of_forall fun t ht_pos ↦ ?_)
  have ht_lt : 0 < t := ht_pos
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht_lt.le
  dsimp [hellingerF]
  have hsqrt_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht_lt).ne'
  calc (1 - √t) ^ 2
      = (√t * ((√t)⁻¹ - 1)) ^ 2 := by field_simp [hsqrt_ne]
    _ = √t ^ 2 * ((√t)⁻¹ - 1) ^ 2 := by ring
    _ = t * (√t⁻¹ - 1) ^ 2 := by rw [hsq, Real.sqrt_inv]

/-- **Concrete non-realizable squared Hellinger witness on `Fin 2`**: for
`f(u) = (√u - 1) ^ 2`, `pData = ![1 / 5, 4 / 5]`, and the non-singleton compact convex
sub-simplex `𝒢 = {q ∈ fganSimplex (Fin 2) | 1 / 2 ≤ q 0}` (excluding `pData`), the unique
minimizer is the interior distribution `pGStar = ![1 / 2, 1 / 2]`, exercising both
`lemma_f_non_realizable` and `lemma_f_non_realizable_full_support` non-vacuously. -/
theorem squaredHellinger_fin2_non_realizable_witness :
    let f : ℝ → ℝ := fun u ↦ (√u - 1) ^ 2
    ∃ (pData pGStar : Fin 2 → ℝ) (𝒢 : Set (Fin 2 → ℝ)),
      pData ∈ fganSimplex (Fin 2) ∧ (∀ x, 0 < pData x) ∧
      𝒢 ⊆ fganSimplex (Fin 2) ∧ 𝒢.Nonempty ∧
      (∃ q₁ ∈ 𝒢, ∃ q₂ ∈ 𝒢, q₁ ≠ q₂) ∧
      Convex ℝ 𝒢 ∧ IsCompact 𝒢 ∧ pData ∉ 𝒢 ∧
      pGStar ∈ 𝒢 ∧ (∀ x, 0 < pGStar x) ∧
      GameTheory.maximinValue 𝒢 (fganDiscDomain f (Fin 2)) (fganPayoff f pData) =
        GameTheory.minimaxValue 𝒢 (fganDiscDomain f (Fin 2)) (fganPayoff f pData) ∧
      0 < GameTheory.minimaxValue 𝒢 (fganDiscDomain f (Fin 2)) (fganPayoff f pData) ∧
      (∀ pG ∈ 𝒢, fganDiv f 1 pData pGStar ≤ fganDiv f 1 pData pG) ∧
      fganOptDisc f pData pGStar ∈ fganDiscDomain f (Fin 2) ∧
      IsSaddlePointOn 𝒢 (fganDiscDomain f (Fin 2)) (fganPayoff f pData)
        pGStar (fganOptDisc f pData pGStar) := by
  intro f
  have hf_eq : f = hellingerF := rfl
  rw [hf_eq]
  have hf_sc : StrictConvexOn ℝ (Set.Ioi 0) hellingerF := strictConvexOn_hellingerF
  have hf_diff : DifferentiableOn ℝ hellingerF (Set.Ioi 0) := fun u hu ↦
    (hasDerivAt_hellingerF hu).differentiableAt.differentiableWithinAt
  have hf1 : hellingerF 1 = 0 := by simp [hellingerF]
  have hpData : hellingerTargetFin2 ∈ fganSimplex (Fin 2) := by
    rw [mem_fganSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [hellingerTargetFin2]
    · simp [Fin.sum_univ_two, hellingerTargetFin2]; norm_num
  have hpData_pos : ∀ i : Fin 2, 0 < hellingerTargetFin2 i := fun i ↦ by
    fin_cases i <;> norm_num [hellingerTargetFin2]
  have h𝒢_sub : hellingerHalfSetFin2 ⊆ fganSimplex (Fin 2) := fun _ hq ↦ hq.1
  have hpGStar_mem : hellingerMidFin2 ∈ hellingerHalfSetFin2 := by
    refine ⟨mem_fganSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num [hellingerMidFin2]
    · simp [Fin.sum_univ_two, hellingerMidFin2]; norm_num
    · norm_num [hellingerMidFin2]
  have hpGStar_pos : ∀ i : Fin 2, 0 < hellingerMidFin2 i := fun i ↦ by
    fin_cases i <;> norm_num [hellingerMidFin2]
  have hq₂_mem : (![1, 0] : Fin 2 → ℝ) ∈ hellingerHalfSetFin2 := by
    refine ⟨mem_fganSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
    · norm_num
  have hq_ne : hellingerMidFin2 ≠ ![1, 0] := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [hellingerMidFin2] at h0
  have h𝒢_ne : hellingerHalfSetFin2.Nonempty := ⟨hellingerMidFin2, hpGStar_mem⟩
  have h𝒢_conv : Convex ℝ hellingerHalfSetFin2 := by
    rintro p₁ ⟨hp₁, h₁⟩ p₂ ⟨hp₂, h₂⟩ a b ha hb hab
    refine ⟨(convex_fganSimplex (Fin 2)) hp₁ hp₂ ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have h𝒢_comp : IsCompact hellingerHalfSetFin2 := by
    have hsimp_comp : IsCompact (fganSimplex (Fin 2)) :=
      isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous
    exact hsimp_comp.inter_right (isClosed_le continuous_const (continuous_apply 0))
  have hp_not : hellingerTargetFin2 ∉ hellingerHalfSetFin2 := by
    rintro ⟨_, hle⟩
    norm_num [hellingerTargetFin2] at hle
  have hnr := lemma_f_non_realizable hf_sc hf_diff hf1 tendsto_hellingerF_perspective hpData
    hpData_pos h𝒢_sub h𝒢_ne h𝒢_conv h𝒢_comp hp_not
  set DStar := fganOptDisc hellingerF hellingerTargetFin2 hellingerMidFin2
  have hDStar_mem : DStar ∈ fganDiscDomain hellingerF (Fin 2) :=
    (lemma_f_opt_d hf_sc hf_diff hpData_pos hpGStar_pos).1
  have hconj_le : fganConjReal hellingerF (DStar 0) ≤ fganConjReal hellingerF (DStar 1) := by
    have hLF0 := (deriv_mem_fganConjDom_and_eq hf_sc.convexOn hf_diff
      (div_pos (hpData_pos 0) (hpGStar_pos 0))).2
    have hLF1 := (deriv_mem_fganConjDom_and_eq hf_sc.convexOn hf_diff
      (div_pos (hpData_pos 1) (hpGStar_pos 1))).2
    have hrat0 : hellingerTargetFin2 0 / hellingerMidFin2 0 = 2 / 5 := by
      norm_num [hellingerTargetFin2, hellingerMidFin2]
    have hrat1 : hellingerTargetFin2 1 / hellingerMidFin2 1 = 8 / 5 := by
      norm_num [hellingerTargetFin2, hellingerMidFin2]
    have hd0 : deriv hellingerF (hellingerTargetFin2 0 / hellingerMidFin2 0) =
        1 - (√(2 / 5 : ℝ))⁻¹ := by
      rw [hrat0]; exact (hasDerivAt_hellingerF (by norm_num)).deriv
    have hd1 : deriv hellingerF (hellingerTargetFin2 1 / hellingerMidFin2 1) =
        1 - (√(8 / 5 : ℝ))⁻¹ := by
      rw [hrat1]; exact (hasDerivAt_hellingerF (by norm_num)).deriv
    have hval0 : fganConjReal hellingerF (DStar 0) = √(2 / 5 : ℝ) - 1 := by
      dsimp [DStar]
      rw [fganOptDisc_apply, hLF0, hd0, hrat0]
      dsimp [hellingerF]
      have hs0 : √(2 / 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq0 : √(2 / 5 : ℝ) * √(2 / 5 : ℝ) = 2 / 5 := Real.mul_self_sqrt (by norm_num)
      calc (2 / 5 : ℝ) * (1 - (√(2 / 5 : ℝ))⁻¹) - (√(2 / 5 : ℝ) - 1) ^ 2
          = (√(2 / 5 : ℝ) * √(2 / 5 : ℝ)) * (1 - (√(2 / 5 : ℝ))⁻¹) -
              (√(2 / 5 : ℝ) - 1) ^ 2 := by rw [hsq0]
        _ = √(2 / 5 : ℝ) - 1 := by field_simp [hs0]; ring
    have hval1 : fganConjReal hellingerF (DStar 1) = √(8 / 5 : ℝ) - 1 := by
      dsimp [DStar]
      rw [fganOptDisc_apply, hLF1, hd1, hrat1]
      dsimp [hellingerF]
      have hs1 : √(8 / 5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq1 : √(8 / 5 : ℝ) * √(8 / 5 : ℝ) = 8 / 5 := Real.mul_self_sqrt (by norm_num)
      calc (8 / 5 : ℝ) * (1 - (√(8 / 5 : ℝ))⁻¹) - (√(8 / 5 : ℝ) - 1) ^ 2
          = (√(8 / 5 : ℝ) * √(8 / 5 : ℝ)) * (1 - (√(8 / 5 : ℝ))⁻¹) -
              (√(8 / 5 : ℝ) - 1) ^ 2 := by rw [hsq1]
        _ = √(8 / 5 : ℝ) - 1 := by field_simp [hs1]; ring
    rw [hval0, hval1]
    have hsq_le : √(2 / 5 : ℝ) ≤ √(8 / 5 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hmin : ∀ pG ∈ hellingerHalfSetFin2,
      fganDiv hellingerF 1 hellingerTargetFin2 hellingerMidFin2 ≤
        fganDiv hellingerF 1 hellingerTargetFin2 pG := by
    intro pG hpG
    obtain ⟨hpG_simp, hpG0_ge⟩ := hpG
    obtain ⟨hpG_nn, hpG_sum⟩ := mem_fganSimplex_iff.mp hpG_simp
    have hdiv_star : fganDiv hellingerF 1 hellingerTargetFin2 hellingerMidFin2 =
        fganPayoff hellingerF hellingerTargetFin2 hellingerMidFin2 DStar := by
      rw [(lemma_f_opt_d hf_sc hf_diff hpData_pos hpGStar_pos).2.1, fganDiv_apply]
      exact Finset.sum_congr rfl fun x _ ↦
        fganDivCoord_of_pos hellingerF 1 (hellingerTargetFin2 x) (hpGStar_pos x)
    have hpay_le : fganPayoff hellingerF hellingerTargetFin2 hellingerMidFin2 DStar ≤
        fganPayoff hellingerF hellingerTargetFin2 pG DStar := by
      rw [fganPayoff_apply, fganPayoff_apply]
      simp_rw [Fin.sum_univ_two] at hpG_sum ⊢
      have hmid0 : hellingerMidFin2 0 = 1 / 2 := by norm_num [hellingerMidFin2]
      have hmid1 : hellingerMidFin2 1 = 1 / 2 := by norm_num [hellingerMidFin2]
      have hpG1 : pG 1 = 1 - pG 0 := by linarith
      have hprod : (pG 0 - 1 / 2) * (fganConjReal hellingerF (DStar 0) -
          fganConjReal hellingerF (DStar 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hconj_le)
      ring_nf at hprod
      rw [hmid0, hmid1, hpG1, sub_mul, one_mul]
      linarith
    have hle_div : fganPayoff hellingerF hellingerTargetFin2 pG DStar ≤
        fganDiv hellingerF 1 hellingerTargetFin2 pG :=
      fganPayoff_le_fganDiv tendsto_hellingerF_perspective hpData_pos hpG_nn hDStar_mem
    exact hdiv_star.le.trans (hpay_le.trans hle_div)
  obtain ⟨hdisc, hsaddle⟩ := lemma_f_non_realizable_full_support 1 hf_sc hf_diff hpData_pos
    h𝒢_sub h𝒢_conv hpGStar_mem hmin hpGStar_pos
  exact ⟨hellingerTargetFin2, hellingerMidFin2, hellingerHalfSetFin2, hpData, hpData_pos,
    h𝒢_sub, h𝒢_ne, ⟨hellingerMidFin2, hpGStar_mem, ![1, 0], hq₂_mem, hq_ne⟩, h𝒢_conv,
    h𝒢_comp, hp_not, hpGStar_mem, hpGStar_pos, hnr.1, hnr.2.1, hmin, hdisc, hsaddle⟩

end HellingerWitness

end Papers.arxiv_2101_05248
