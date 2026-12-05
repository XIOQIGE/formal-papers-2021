module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.StandardRiskStability
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.Probability.Quantile
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Stability of Symmetric Linear Unimodal Distributions and Atomless Risk Extensions

Formalization of two results from Section 4.1 of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms:

1. **Symmetric linear unimodal stability (`arxiv.tex:629`, citing Yu 2009 §2)**:
   - `IsSymmetricLinearUnimodal Q`: `IsSymmetricDist Q ∧ IsLinearUnimodal Q`.
   - Symmetry–unimodality alignment (`unimodal_centered_proj_of_isSymmetricLinearUnimodal`):
     every centered 1D linear projection `⟪w, ξ - E[ξ]⟫` of a symmetric linear unimodal law `Q`
     is symmetric around `0` and unimodal around `0` (`ConvexOn ℝ (Iic 0) (cdf _)` and
     `ConcaveOn ℝ (Ici 0) (cdf _)`).
   - 1D density decomposition and Wintner convolution stability: any 1D probability measure
     symmetric and unimodal around `0` decomposes as
     `a₀ • dirac 0 + volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|))` with `g` nonneg,
     measurable, and antitone on `(0, ∞)` (`exists_dirac_add_withDensity_of_symmetric_unimodal`);
     convolution of even antitone `ℝ≥0∞`-densities stays even and antitone on `[0, ∞)`
     (`lintegral_conv_even_antitone`); hence convolution preserves 1D symmetric unimodality
     (`conv_symmetric_unimodal_real`).
   - `isStructuralAmbiguitySet_symmetricLinearUnimodal` and
     `isStableAmbiguitySet_symmetricLinearUnimodal`: structural and stability closure of the set
     of symmetric linear unimodal distributions in `M2 n`.
2. **Construction of a law-invariant family from an atomless law (`remark:construction`,
   `arxiv.tex:591–594`)**:
   - `quantileExtensionPhi`, `quantileExtensionPsi`, `lawInvariantExtensionFromAtomless`:
     explicit Borel transport maps `φ_P : ℝ^n → ℝ` (`P ↦ volume.restrict (Icc 0 1)`) and
     `ψ_Q : ℝ → ℝ^n` (`volume.restrict (Icc 0 1) ↦ Q`) constructed from
     `MeasurableEmbedding.mod0MeasureIso` (`measurableEmbedding_embeddingReal`) and
     `Measure.realMod0MeasureIso` / `Measure.quantile`, yielding a law-invariant family extending
     any law-invariant risk measure on an atomless probability distribution `P`.

## Main declarations

- `IsSymmetricLinearUnimodal`, `unimodal_centered_proj_of_isSymmetricLinearUnimodal`
- `exists_dirac_add_withDensity_of_symmetric_unimodal`, `lintegral_conv_even_antitone`,
  `conv_symmetric_unimodal_real`
- `isStructuralAmbiguitySet_symmetricLinearUnimodal`,
  `isStableAmbiguitySet_symmetricLinearUnimodal`
- `quantileExtensionPhi`, `quantileExtensionPsi`, `lawInvariantExtensionFromAtomless`,
  `isLawInvariantFamily_lawInvariantExtensionFromAtomless`,
  `lawInvariantExtensionFromAtomless_self`

## Source correspondence

- `arxiv.tex:629` (Yu 2009 §2): `IsSymmetricLinearUnimodal`,
  `isStableAmbiguitySet_symmetricLinearUnimodal`.
- `remark:construction` (`arxiv.tex:591–594`): `quantileExtensionPhi`,
  `quantileExtensionPsi`, `lawInvariantExtensionFromAtomless`,
  `isLawInvariantFamily_lawInvariantExtensionFromAtomless`,
  `lawInvariantExtensionFromAtomless_self`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Symmetric Linear Unimodal Distributions (`arxiv.tex:629`) -/

section SymmetricLinearUnimodal

variable {n : ℕ}

/-- A distribution `Q ∈ M2 n` is symmetric linear unimodal if it is both centrally symmetric
(`IsSymmetricDist Q`) and linear unimodal (`IsLinearUnimodal Q`). -/
def IsSymmetricLinearUnimodal (Q : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSymmetricDist Q ∧ IsLinearUnimodal Q

/-- Definitional expansion of `IsSymmetricLinearUnimodal`. -/
lemma isSymmetricLinearUnimodal_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSymmetricLinearUnimodal Q = (IsSymmetricDist Q ∧ IsLinearUnimodal Q) := by
  unfold IsSymmetricLinearUnimodal
  rfl

/-- Characterization of `IsSymmetricLinearUnimodal`. -/
@[grind =]
lemma isSymmetricLinearUnimodal_iff {Q : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSymmetricLinearUnimodal Q ↔ IsSymmetricDist Q ∧ IsLinearUnimodal Q := by
  unfold IsSymmetricLinearUnimodal
  exact Iff.rfl

/-- Symmetry projection of `IsSymmetricLinearUnimodal`. -/
lemma IsSymmetricLinearUnimodal.isSymmetricDist
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : IsSymmetricLinearUnimodal Q) :
    IsSymmetricDist Q :=
  (isSymmetricLinearUnimodal_iff.mp hQ).1

/-- Linear unimodality projection of `IsSymmetricLinearUnimodal`. -/
lemma IsSymmetricLinearUnimodal.isLinearUnimodal
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : IsSymmetricLinearUnimodal Q) :
    IsLinearUnimodal Q :=
  (isSymmetricLinearUnimodal_iff.mp hQ).2

/-- Membership in `M2 n` for any symmetric linear unimodal distribution. -/
lemma IsSymmetricLinearUnimodal.mem_M2
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : IsSymmetricLinearUnimodal Q) :
    Q ∈ M2 n :=
  hQ.isSymmetricDist.1

private lemma isProb_map_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private lemma cdf_map_add_const_real (ν : Measure ℝ) [IsProbabilityMeasure ν] (c t : ℝ) :
    cdf (ν.map (fun y ↦ y + c)) t = cdf ν (t - c) := by
  have _ : IsProbabilityMeasure (ν.map (fun y ↦ y + c)) :=
    isProb_map_meas (by fun_prop : Continuous fun y : ℝ ↦ y + c).measurable
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2; ext y; simp [le_sub_iff_add_le]

private lemma convexOn_cdf_map_add_const {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℝ}
    (hconv : ConvexOn ℝ (Set.Iic m) (cdf ν)) (c : ℝ) :
    ConvexOn ℝ (Set.Iic (m + c)) (cdf (ν.map (fun y ↦ y + c))) := by
  refine ⟨convex_Iic _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp_rw [cdf_map_add_const_real]
  have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
    calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x - c) + b * (y - c) := by ring
  simp only [smul_eq_mul] at hconv ⊢; rw [hlin]
  exact hconv.2 (by simpa [sub_le_iff_le_add] using hx)
    (by simpa [sub_le_iff_le_add] using hy) ha hb hab

private lemma concaveOn_cdf_map_add_const {ν : Measure ℝ} [IsProbabilityMeasure ν] {m : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici m) (cdf ν)) (c : ℝ) :
    ConcaveOn ℝ (Set.Ici (m + c)) (cdf (ν.map (fun y ↦ y + c))) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp_rw [cdf_map_add_const_real]
  have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
    calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x - c) + b * (y - c) := by ring
  simp only [smul_eq_mul] at hconc ⊢; rw [hlin]
  exact hconc.2 (by simpa [le_sub_iff_add_le] using hx)
    (by simpa [le_sub_iff_add_le] using hy) ha hb hab

private lemma singleton_eq_zero_of_isNegInvariant {ν : Measure ℝ}
    (hsym : ν.map Neg.neg = ν) {x : ℝ} (hneg : ν {-x} = 0) : ν {x} = 0 := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {-x} = {x} := by ext y; simp
  rw [← hpre, ← Measure.map_apply measurable_neg (measurableSet_singleton _), hsym]
  exact hneg

private lemma cdf_neg_eq_one_sub_of_isNegInvariant {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) {t : ℝ} (ht : ν {t} = 0) :
    cdf ν (-t) = 1 - cdf ν t := by
  have _ : ν.IsNegInvariant := ⟨hsym⟩
  have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := ν) (x := -t) (by simpa using ht)
  rw [Measure.neg_def, hsym] at h; simpa using h

private lemma one_sub_cdf_neg_le_cdf_of_isNegInvariant {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) (t : ℝ) :
    1 - cdf ν (-t) ≤ cdf ν t := by
  have _ : ν.IsNegInvariant := ⟨hsym⟩
  have h := Measure.measureReal_Iio_neg ν (-t)
  rw [neg_neg] at h
  have hle : ν.real (Iio t) ≤ ν.real (Iic t) := measureReal_mono Iio_subset_Iic_self
  rw [← cdf_eq_real] at hle; linarith

private lemma convexOn_Iic_zero_of_concaveOn_Ici_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) :
    ConvexOn ℝ (Set.Iic 0) (cdf ν) := by
  have hcont : ContinuousOn (cdf ν) (Set.Ioi 0) := by
    simpa only [interior_Ici] using hconc.continuousOn_interior
  have hzero_pos : ∀ t : ℝ, 0 < t → ν {t} = 0 := fun t ht ↦
    (Measure.continuousAt_cdf_iff ν t).mp ((hcont t ht).continuousAt (Ioi_mem_nhds ht))
  refine ⟨convex_Iic 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  by_cases hxy0 : x = 0 ∧ y = 0
  · rcases hxy0 with ⟨rfl, rfl⟩
    simp only [smul_eq_mul, mul_zero, add_zero]
    linarith [show a * cdf ν 0 + b * cdf ν 0 = (a + b) * cdf ν 0 by ring,
      show (a + b) * cdf ν 0 = cdf ν 0 by rw [hab, one_mul]]
  have hz_lt : a * x + b * y < 0 := by
    rcases lt_or_eq_of_le (show x ≤ 0 from hx) with hx_lt | rfl
    · nlinarith [show y ≤ 0 from hy]
    · have hy_lt : y < 0 := lt_of_le_of_ne hy fun h ↦ hxy0 ⟨rfl, h⟩
      nlinarith
  have hcz : cdf ν (a * x + b * y) = 1 - cdf ν (-(a * x + b * y)) := by
    have h := cdf_neg_eq_one_sub_of_isNegInvariant hsym
      (hzero_pos (-(a * x + b * y)) (neg_pos.mpr hz_lt))
    rwa [neg_neg] at h
  have hj := hconc.2 (mem_Ici.mpr (neg_nonneg.mpr hx))
    (mem_Ici.mpr (neg_nonneg.mpr hy)) ha hb hab
  rw [show a • (-x) + b • (-y) = -(a * x + b * y) by simp only [smul_eq_mul]; ring] at hj
  have hxle := one_sub_cdf_neg_le_cdf_of_isNegInvariant hsym x
  have hyle := one_sub_cdf_neg_le_cdf_of_isNegInvariant hsym y
  simp only [smul_eq_mul] at hj ⊢; nlinarith

private lemma concaveOn_Ici_zero_of_isNegInvariant_of_nonneg_mode {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map Neg.neg = ν) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hconv : ConvexOn ℝ (Set.Iic m₀) (cdf ν)) (hconc : ConcaveOn ℝ (Set.Ici m₀) (cdf ν)) :
    ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
  rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
  · exact hconc
  have hcont_lt : ContinuousOn (cdf ν) (Set.Iio m₀) := by
    simpa only [interior_Iic] using hconv.continuousOn_interior
  have hcont_gt : ContinuousOn (cdf ν) (Set.Ioi m₀) := by
    simpa only [interior_Ici] using hconc.continuousOn_interior
  have hzero_lt : ∀ t : ℝ, t < m₀ → ν {t} = 0 := fun t ht ↦
    (Measure.continuousAt_cdf_iff ν t).mp ((hcont_lt t ht).continuousAt (Iio_mem_nhds ht))
  have hzero_gt : ∀ t : ℝ, m₀ < t → ν {t} = 0 := fun t ht ↦
    (Measure.continuousAt_cdf_iff ν t).mp ((hcont_gt t ht).continuousAt (Ioi_mem_nhds ht))
  have hzero_m₀ : ν {m₀} = 0 :=
    singleton_eq_zero_of_isNegInvariant hsym (hzero_lt (-m₀) (by linarith))
  have hsym_Ioo : ∀ t ∈ Ioo (-m₀) m₀, cdf ν (-t) = 1 - cdf ν t := fun t ht ↦
    cdf_neg_eq_one_sub_of_isNegInvariant hsym (hzero_lt t ht.2)
  have h0_mem : (0 : ℝ) ∈ Ioo (-m₀) m₀ := ⟨by linarith, hm₀_pos⟩
  have hc0 : cdf ν 0 = 1 / 2 := by
    have h := hsym_Ioo 0 h0_mem; rw [neg_zero] at h; linarith
  have hconv_Ioo : ConvexOn ℝ (Ioo (-m₀) m₀) (cdf ν) :=
    hconv.subset (fun _ h ↦ h.2.le) (convex_Ioo _ _)
  have hconc_Ioo : ConcaveOn ℝ (Ioo (-m₀) m₀) (cdf ν) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : -x ∈ Ioo (-m₀) m₀ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo (-m₀) m₀ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hxy' : a * x + b * y ∈ Ioo (-m₀) m₀ := (convex_Ioo (-m₀) m₀) hx hy ha hb hab
    have hj := hconv_Ioo.2 hx' hy' ha hb hab
    rw [show a • (-x) + b • (-y) = -(a * x + b * y) by simp only [smul_eq_mul]; ring,
      hsym_Ioo _ hxy', hsym_Ioo x hx, hsym_Ioo y hy] at hj
    simp only [smul_eq_mul] at hj ⊢; nlinarith
  let r := m₀ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_mem : r ∈ Ioo (-m₀) m₀ := ⟨by linarith, by dsimp [r]; linarith⟩
  let c := (cdf ν r - 1 / 2) / r
  have hlin_Ioo : ∀ x ∈ Ioo (-m₀) m₀, cdf ν x = 1 / 2 + c * x := by
    have hlin_nn : ∀ x : ℝ, 0 ≤ x → x < m₀ → cdf ν x = 1 / 2 + c * x := by
      intro x hx0 hxm
      rcases le_or_gt x r with hxr | hrx
      · have h1 := hconv_Ioo.2 h0_mem hr_mem (show 0 ≤ 1 - x / r by
          rw [sub_nonneg, div_le_one hr_pos]; exact hxr) (div_nonneg hx0 hr_pos.le) (by ring)
        have h2 := hconc_Ioo.2 h0_mem hr_mem (show 0 ≤ 1 - x / r by
          rw [sub_nonneg, div_le_one hr_pos]; exact hxr) (div_nonneg hx0 hr_pos.le) (by ring)
        have hpt : (1 - x / r) • (0 : ℝ) + (x / r) • r = x := by
          simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hr_pos.ne']
        rw [hpt, hc0] at h1 h2; simp only [smul_eq_mul] at h1 h2
        rw [le_antisymm h1 h2]; dsimp [c]; field_simp [hr_pos.ne']; ring
      · have hx_pos : 0 < x := hr_pos.trans hrx
        have h1 := hconv_Ioo.2 h0_mem ⟨by linarith, hxm⟩ (show 0 ≤ 1 - r / x by
          rw [sub_nonneg, div_le_one hx_pos]; exact hrx.le) (div_nonneg hr_pos.le hx_pos.le)
          (by ring)
        have h2 := hconc_Ioo.2 h0_mem ⟨by linarith, hxm⟩ (show 0 ≤ 1 - r / x by
          rw [sub_nonneg, div_le_one hx_pos]; exact hrx.le) (div_nonneg hr_pos.le hx_pos.le)
          (by ring)
        have hpt : (1 - r / x) • (0 : ℝ) + (r / x) • x = r := by
          simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hx_pos.ne']
        rw [hpt, hc0] at h1 h2; simp only [smul_eq_mul] at h1 h2
        have heq := le_antisymm h1 h2
        have hdiv : cdf ν x - 1 / 2 = (cdf ν r - 1 / 2) / (r / x) :=
          eq_div_of_mul_eq (div_pos hr_pos hx_pos).ne' (by linarith)
        rw [sub_eq_iff_eq_add.mp hdiv]; dsimp [c]; field_simp [hr_pos.ne', hx_pos.ne']; ring
    intro x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hlin_nn x hx0 hx.2
    · have hnx := hlin_nn (-x) (by linarith) (by linarith [hx.1])
      linarith [hsym_Ioo x hx]
  have hm₀_val : cdf ν m₀ = 1 / 2 + c * m₀ := by
    have ht1 : Tendsto (cdf ν) (𝓝[<] m₀) (𝓝 (cdf ν m₀)) :=
      ((Measure.continuousAt_cdf_iff ν m₀).mpr hzero_m₀).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ ↦ 1 / 2 + c * t) (𝓝[<] m₀) (𝓝 (1 / 2 + c * m₀)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto m₀).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] m₀, cdf ν t = 1 / 2 + c * t := by
      filter_upwards [Ioo_mem_nhdsLT (show -m₀ < m₀ by linarith)] with t ht
      exact hlin_Ioo t ht
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have hneg_m₀_val : cdf ν (-m₀) = 1 / 2 - c * m₀ := by
    linarith [cdf_neg_eq_one_sub_of_isNegInvariant hsym hzero_m₀]
  have hle_lin : ∀ t : ℝ, 0 ≤ t → cdf ν t ≤ 1 / 2 + c * t := by
    intro t _
    rcases lt_trichotomy t m₀ with hlt | rfl | hgt
    · exact (hlin_Ioo t ⟨by linarith, hlt⟩).le
    · exact hm₀_val.le
    · have ht_pos : 0 < t := hm₀_pos.trans hgt
      have hsym_t := cdf_neg_eq_one_sub_of_isNegInvariant hsym (hzero_gt t hgt)
      have hb_nn : 0 ≤ 1 - m₀ / t := by
        rw [sub_nonneg, div_le_one ht_pos]
        exact hgt.le
      have hj := hconv.2 (mem_Iic.mpr (by linarith : -t ≤ m₀)) (mem_Iic.mpr hm₀_pos.le)
        (div_nonneg hm₀_pos.le ht_pos.le) hb_nn (by ring)
      have hpt : (m₀ / t) • (-t) + (1 - m₀ / t) • (0 : ℝ) = -m₀ := by
        simp only [smul_eq_mul, mul_zero, add_zero]; field_simp [ht_pos.ne']
      rw [hpt, hneg_m₀_val, hsym_t, hc0] at hj; simp only [smul_eq_mul] at hj
      have hmul : (m₀ / t) * cdf ν t ≤ m₀ / (2 * t) + c * m₀ := by
        linarith [show m₀ / t * (1 / 2) = m₀ / (2 * t) by ring]
      have hmul' := mul_le_mul_of_nonneg_left hmul ht_pos.le
      rw [show t * ((m₀ / t) * cdf ν t) = m₀ * cdf ν t by field_simp [ht_pos.ne'],
        show t * (m₀ / (2 * t) + c * m₀) = m₀ * (1 / 2 + c * t) by
          field_simp [ht_pos.ne']] at hmul'
      exact le_of_mul_le_mul_left hmul' hm₀_pos
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · have := this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
    simp only [smul_eq_mul] at this ⊢
    rw [add_comm (a * x), add_comm (a * cdf ν x)]; exact this
  simp only [smul_eq_mul]
  set z := a * x + b * y
  rcases le_or_gt z m₀ with hz_le | hz_gt
  · have hz_eq : cdf ν z = 1 / 2 + c * z := by
      rcases lt_or_eq_of_le hz_le with hz_lt | rfl
      · exact hlin_Ioo z ⟨by nlinarith [show 0 ≤ x from hx, show 0 ≤ y from hy], hz_lt⟩
      · exact hm₀_val
    rw [hz_eq]; nlinarith [hle_lin x hx, hle_lin y hy]
  · rcases le_or_gt m₀ x with hmx | hxm
    · simpa only [smul_eq_mul] using hconc.2 hmx (hmx.trans hxy) ha hb hab
    · have hy_gt : m₀ < y := by nlinarith [show 0 ≤ x from hx]
      have hy_sub : 0 < y - m₀ := by linarith
      let θ₁ := (y - z) / (y - m₀)
      let θ₂ := (z - m₀) / (y - m₀)
      have hz_le_y : z ≤ y := by
        have h1 : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
        linarith [show a * y + b * y = y by linear_combination y * hab]
      have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (by linarith) hy_sub.le
      have hθ₂_nn : 0 ≤ θ₂ := div_nonneg (by linarith) hy_sub.le
      have hθ_sum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; field_simp [hy_sub.ne']; ring
      have hj := hconc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy_gt.le) hθ₁_nn hθ₂_nn hθ_sum
      have hθ_pt : θ₁ • m₀ + θ₂ • y = z := by
        simp only [θ₁, θ₂, smul_eq_mul]; field_simp [hy_sub.ne']; ring
      rw [hθ_pt] at hj; simp only [smul_eq_mul] at hj
      let δ := a * (m₀ - x) / (y - m₀)
      have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg ha (by linarith)) hy_sub.le
      have hθ₁_eq : θ₁ = a + δ := by
        dsimp [θ₁, δ, z]; field_simp [hy_sub.ne']
        nlinarith [show y = (a + b) * y by rw [hab, one_mul]]
      have hθ₂_eq : θ₂ = b - δ := by
        dsimp [θ₂, δ, z]; field_simp [hy_sub.ne']
        nlinarith [show m₀ = (a + b) * m₀ by rw [hab, one_mul]]
      have hcdf_x := hlin_Ioo x ⟨by linarith [show 0 ≤ x from hx], hxm⟩
      have hdiff_y : cdf ν y - cdf ν m₀ ≤ c * (y - m₀) := by linarith [hle_lin y hy]
      have hstep : δ * (cdf ν y - cdf ν m₀) ≤ a * (cdf ν m₀ - cdf ν x) := by
        have h1 := mul_le_mul_of_nonneg_left hdiff_y hδ_nn
        have h2 : δ * (c * (y - m₀)) = a * (c * (m₀ - x)) := by
          dsimp [δ]; field_simp [hy_sub.ne']
        have h3 : a * (c * (m₀ - x)) = a * (cdf ν m₀ - cdf ν x) := by
          rw [hm₀_val, hcdf_x]; ring
        linarith
      rw [hθ₁_eq, hθ₂_eq] at hj; linarith

/-- **Symmetry–unimodality alignment**: for every `Q` with `IsSymmetricLinearUnimodal Q`,
letting `μ := ∫ x, x ∂Q` be the mean (symmetric center), every centered 1D projection
`ν := Q.map (fun x ↦ ⟪w, x - μ⟫)` is symmetric (`ν.map Neg.neg = ν`) and unimodal around `0`
(`ConvexOn ℝ (Set.Iic 0) (cdf ν) ∧ ConcaveOn ℝ (Set.Ici 0) (cdf ν)`). -/
theorem unimodal_centered_proj_of_isSymmetricLinearUnimodal
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : IsSymmetricLinearUnimodal Q)
    (w : EuclideanSpace ℝ (Fin n)) :
    (Q.map (fun x ↦ ⟪w, x - ∫ y, y ∂Q⟫)).map Neg.neg = Q.map (fun x ↦ ⟪w, x - ∫ y, y ∂Q⟫) ∧
      ConvexOn ℝ (Set.Iic 0) (cdf (Q.map (fun x ↦ ⟪w, x - ∫ y, y ∂Q⟫))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (Q.map (fun x ↦ ⟪w, x - ∫ y, y ∂Q⟫))) := by
  set μ : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂Q
  set ν : Measure ℝ := Q.map (fun x ↦ ⟪w, x - μ⟫)
  have hQM2 : Q ∈ M2 n := hQ.mem_M2
  have _ : IsProbabilityMeasure Q := hQM2.1
  have hmean_sym := symmetricDist_map_sub_mean_eq hQ.isSymmetricDist
  have hsub_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x - μ) := by fun_prop
  have hsub2_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ μ - x) := by fun_prop
  have hw_m : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪w, z⟫) := by fun_prop
  have hproj_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x - μ⟫) := by fun_prop
  have _ : IsProbabilityMeasure ν := isProb_map_meas hproj_m
  have hν_sym : ν.map Neg.neg = ν := by
    dsimp [ν]; rw [Measure.map_map measurable_neg hproj_m]
    have hL : Q.map (fun x ↦ -⟪w, x - μ⟫) =
        (Q.map (fun x ↦ μ - x)).map (fun z ↦ ⟪w, z⟫) := by
      rw [Measure.map_map hw_m hsub2_m]; congr 1; ext x
      simp only [Function.comp_apply]; rw [show μ - x = -(x - μ) by abel, inner_neg_right]
    have hR : Q.map (fun x ↦ ⟪w, x - μ⟫) =
        (Q.map (fun x ↦ x - μ)).map (fun z ↦ ⟪w, z⟫) := (Measure.map_map hw_m hsub_m).symm
    change Q.map (fun x ↦ -⟪w, x - μ⟫) = Q.map (fun x ↦ ⟪w, x - μ⟫)
    rw [hL, ← hmean_sym, ← hR]
  rcases hQ.isLinearUnimodal with ⟨_, m, huni⟩
  have hmode : ∀ u : EuclideanSpace ℝ (Fin n),
      ConvexOn ℝ (Set.Iic ⟪u, m - μ⟫) (cdf (Q.map (fun x ↦ ⟪u, x - μ⟫))) ∧
        ConcaveOn ℝ (Set.Ici ⟪u, m - μ⟫) (cdf (Q.map (fun x ↦ ⟪u, x - μ⟫))) := fun u ↦ by
    have hu_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x⟫) := by fun_prop
    have _ : IsProbabilityMeasure (Q.map (fun x ↦ ⟪u, x⟫)) := isProb_map_meas hu_m
    have hmap_shift : Q.map (fun x ↦ ⟪u, x - μ⟫) =
        (Q.map (fun x ↦ ⟪u, x⟫)).map (fun y ↦ y + (-⟪u, μ⟫)) := by
      rw [Measure.map_map (by fun_prop) hu_m]; congr 1; ext x
      simp only [Function.comp_apply, inner_sub_right]; ring
    rw [hmap_shift, show ⟪u, m - μ⟫ = ⟪u, m⟫ + (-⟪u, μ⟫) by rw [inner_sub_right]; ring]
    exact ⟨convexOn_cdf_map_add_const (huni u).1 (-⟪u, μ⟫),
      concaveOn_cdf_map_add_const (huni u).2 (-⟪u, μ⟫)⟩
  have hconc0 : ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
    rcases le_or_gt 0 ⟪w, m - μ⟫ with hm₀ | hm₀
    · exact concaveOn_Ici_zero_of_isNegInvariant_of_nonneg_mode hν_sym hm₀
        (hmode w).1 (hmode w).2
    · have hν_neg_eq : Q.map (fun x ↦ ⟪-w, x - μ⟫) = ν := by
        have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪-w, x - μ⟫) =
            Neg.neg ∘ (fun x ↦ ⟪w, x - μ⟫) := by ext x; simp [inner_neg_left]
        rw [hfn, ← Measure.map_map measurable_neg hproj_m]; exact hν_sym
      obtain ⟨hc1, hc2⟩ := hmode (-w); rw [hν_neg_eq] at hc1 hc2
      exact concaveOn_Ici_zero_of_isNegInvariant_of_nonneg_mode hν_sym
        (by rw [inner_neg_left]; linarith) hc1 hc2
  exact ⟨hν_sym, convexOn_Iic_zero_of_concaveOn_Ici_zero hν_sym hconc0, hconc0⟩

private lemma exists_nat_div_lt {b x : ℝ} (hx : 0 < x) :
    ∃ k : ℕ, b / ((k : ℝ) + 2) < x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (b / x)
  refine ⟨k, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [(div_lt_iff₀ hx).mp hk]

private lemma lintegral_Ioc_antitone_density_of_concave {ν : Measure ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) :
    let g : ℝ → ℝ := fun x ↦ if 0 < x then derivWithin (cdf ν) (Ioi x) x else 0
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ AntitoneOn g (Ioi 0) ∧
      ∀ b : ℝ, 0 ≤ b →
        ∫⁻ x in Ioc 0 b, ENNReal.ofReal (g |x|) ∂volume =
          ENNReal.ofReal (cdf ν b - cdf ν 0) := by
  intro g
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ -(cdf ν t)) :=
    (hconc : ConcaveOn ℝ (Set.Ici 0) (fun t ↦ cdf ν t)).neg
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi (measurable_derivWithin_Ioi (cdf ν)) measurable_const
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp [g]; split_ifs with hx
    · have hdiff : DifferentiableWithinAt ℝ (cdf ν) (Ioi x) x := by
        simpa using (hconv.differentiableWithinAt_Ioi_of_mem_interior
          (by simpa [interior_Ici] using hx)).neg
      have hhas := hdiff.hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl x)] at hhas
      refine ge_of_tendsto hhas ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (monotone_cdf ν hy.le)) (sub_nonneg.mpr hy.le)
    · exact le_rfl
  have hg_anti : AntitoneOn g (Ioi 0) := fun x hx y hy hxy ↦ by
    dsimp [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hx) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.mp hy) h)]
    have hmono := hconv.monotoneOn_rightDeriv
      (by simpa [interior_Ici] using hx) (by simpa [interior_Ici] using hy) hxy
    have hdiff_x : DifferentiableWithinAt ℝ (cdf ν) (Ioi x) x := by
      simpa using (hconv.differentiableWithinAt_Ioi_of_mem_interior
        (by simpa [interior_Ici] using hx)).neg
    have hdiff_y : DifferentiableWithinAt ℝ (cdf ν) (Ioi y) y := by
      simpa using (hconv.differentiableWithinAt_Ioi_of_mem_interior
        (by simpa [interior_Ici] using hy)).neg
    have hneg_x := hdiff_x.hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Ioi x)
    have hneg_y := hdiff_y.hasDerivWithinAt.neg.derivWithin (uniqueDiffWithinAt_Ioi y)
    change derivWithin (fun t ↦ -(cdf ν t)) (Ioi x) x = _ at hneg_x
    change derivWithin (fun t ↦ -(cdf ν t)) (Ioi y) y = _ at hneg_y
    change derivWithin (fun t ↦ -(cdf ν t)) (Ioi x) x ≤
      derivWithin (fun t ↦ -(cdf ν t)) (Ioi y) y at hmono
    linarith
  have hftc : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫⁻ x in Ioc a b, ENNReal.ofReal (g |x|) ∂volume = ENNReal.ofReal (cdf ν b - cdf ν a) := by
    intro a b ha hab
    have hlips : LocallyLipschitzOn (Icc a b) (cdf ν) :=
      hconc.locallyLipschitzOn_interior.mono
        (by rw [interior_Ici]; exact fun x hx ↦ ha.trans_le hx.1)
    obtain ⟨K, hK⟩ := hlips.exists_lipschitzOnWith_of_compact isCompact_Icc
    rw [← uIcc_of_le hab] at hK
    have hac : AbsolutelyContinuousOnInterval (cdf ν) a b := hK.absolutelyContinuousOnInterval
    have hae_eq : ∀ᵐ x ∂volume.restrict (Ioc a b), g x = deriv (cdf ν) x := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hac.ae_differentiableAt] with x hx hx_mem
      have hxd := hx (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hx_mem)
      dsimp [g]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (ha.trans hx_mem.1) h)]
      exact hxd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
    have hint_g : IntegrableOn g (Ioc a b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        hac.intervalIntegrable_deriv).congr_fun_ae (hae_eq.mono fun _ h ↦ h.symm)
    have hint_eq : ∫ x in Ioc a b, g x = cdf ν b - cdf ν a := by
      rw [setIntegral_congr_ae measurableSet_Ioc
          ((ae_restrict_iff' measurableSet_Ioc).mp hae_eq),
        ← intervalIntegral.integral_of_le hab]
      exact hac.integral_deriv_eq_sub
    have hcongr_abs : ∫⁻ x in Ioc a b, ENNReal.ofReal (g |x|) ∂volume =
        ∫⁻ x in Ioc a b, ENNReal.ofReal (g x) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos (ha.trans hx.1)]
    rw [hcongr_abs, ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn), hint_eq]
  refine ⟨hg_meas, hg_nn, hg_anti, fun b hb ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  let ak : ℕ → ℝ := fun k ↦ b / ((k : ℝ) + 2)
  have hak_pos : ∀ k, 0 < ak k := fun k ↦ div_pos hb_pos (by positivity)
  have hak_le : ∀ k, ak k ≤ b := fun k ↦
    div_le_self hb_pos.le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  let s : ℕ → Set ℝ := fun k ↦ Ioc (ak k) b
  have hs_mono : Monotone s := fun i j hij x hx ↦
    ⟨(div_le_div_of_nonneg_left hb_pos.le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 2)).trans_lt hx.1, hx.2⟩
  have hs_union : (⋃ k, s k) = Ioc 0 b := by
    ext x; simp only [mem_iUnion, mem_Ioc, s]
    refine ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨(hak_pos k).trans hk1, hk2⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_div_lt hx1; exact ⟨k, hk, hx2⟩
  let ρ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|))
  have hlim_lhs : Tendsto (fun k ↦ ρ (s k)) atTop (𝓝 (ρ (Ioc 0 b))) := by
    rw [← hs_union]; exact tendsto_measure_iUnion_atTop hs_mono
  have hlim_ak : Tendsto ak atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))).const_div_atTop b)
      (.of_forall fun k ↦ (hak_pos k).le)
  have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal (cdf ν b - cdf ν (ak k))) atTop
      (𝓝 (ENNReal.ofReal (cdf ν b - cdf ν 0))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (((cdf ν).right_continuous 0).tendsto.comp hlim_ak))
  have heq_k : ∀ k, ρ (s k) = ENNReal.ofReal (cdf ν b - cdf ν (ak k)) := fun k ↦ by
    dsimp [ρ, s]; rw [withDensity_apply _ measurableSet_Ioc]
    exact hftc (ak k) b (hak_pos k) (hak_le k)
  have hρ_eq := tendsto_nhds_unique (by simpa only [heq_k] using hlim_lhs) hlim_rhs
  dsimp [ρ] at hρ_eq; rwa [withDensity_apply _ measurableSet_Ioc] at hρ_eq

/-- **1D unimodal density decomposition**: any 1D probability measure `ν` symmetric around `0`
with `ConcaveOn ℝ (Set.Ici 0) (cdf ν)` decomposes as `ENNReal.ofReal a₀ • Measure.dirac 0 +
volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|))`, where `a₀ = ν.real {0} ∈ [0, 1]` and
`g : ℝ → ℝ` is nonneg, measurable, and antitone on `(0, ∞)`. -/
theorem exists_dirac_add_withDensity_of_symmetric_unimodal {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hsym : ν.map Neg.neg = ν)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) :
    ∃ (a₀ : ℝ) (g : ℝ → ℝ),
      0 ≤ a₀ ∧ a₀ ≤ 1 ∧ (∀ x, 0 ≤ g x) ∧ AntitoneOn g (Set.Ioi 0) ∧ Measurable g ∧
        ν = ENNReal.ofReal a₀ • Measure.dirac 0 +
          volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|)) := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then derivWithin (cdf ν) (Ioi x) x else 0
  obtain ⟨hg_meas, hg_nn, hg_anti, hIoc_eq⟩ := lintegral_Ioc_antitone_density_of_concave hconc
  let a₀ : ℝ := ν.real {0}
  let f_dens : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g |x|)
  let ρ : Measure ℝ := volume.withDensity f_dens
  let μ : Measure ℝ := ENNReal.ofReal a₀ • Measure.dirac 0 + ρ
  have hρ_sym : ρ.map Neg.neg = ρ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (hs.preimage measurable_neg),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage measurable_neg) f_dens,
      ← lintegral_indicator hs f_dens, ← lintegral_neg_eq_self (s.indicator f_dens)]
    congr 1; ext x; by_cases hx : -x ∈ s <;> simp [hx, f_dens, abs_neg]
  have hμ_sym : μ.map Neg.neg = μ := by
    rw [Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, neg_zero, hρ_sym]
  have hρ_Ioi : ρ (Ioi 0) = ν (Ioi 0) := by
    have hU : (⋃ k : ℕ, Ioc (0 : ℝ) ((k : ℝ) + 1)) = Ioi 0 := by
      ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hx ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt x; exact ⟨k, hx, hk.le.trans (by linarith)⟩
    have hlim1 : Tendsto (fun k : ℕ ↦ ρ (Ioc (0 : ℝ) ((k : ℝ) + 1))) atTop (𝓝 (ρ (Ioi 0))) := by
      rw [← hU]; exact tendsto_measure_iUnion_atTop fun i j hij x hx ↦
        ⟨hx.1, hx.2.trans (add_le_add_left (Nat.cast_le.mpr hij) 1)⟩
    have heq_k : ∀ k : ℕ, ρ (Ioc (0 : ℝ) ((k : ℝ) + 1)) =
        ENNReal.ofReal (cdf ν ((k : ℝ) + 1) - cdf ν 0) := fun k ↦ by
      dsimp [ρ, f_dens]; rw [withDensity_apply _ measurableSet_Ioc]
      exact hIoc_eq ((k : ℝ) + 1) (by positivity)
    have hlim2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (cdf ν ((k : ℝ) + 1) - cdf ν 0)) atTop
        (𝓝 (ENNReal.ofReal (1 - cdf ν 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((tendsto_cdf_atTop ν).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub tendsto_const_nhds)
    have hlim_eq : ρ (Ioi 0) = ENNReal.ofReal (1 - cdf ν 0) :=
      tendsto_nhds_unique (by simpa only [heq_k] using hlim1) hlim2
    rw [hlim_eq, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
      ofReal_measureReal (measure_ne_top ν _)]
  have hρ_Iio : ρ (Iio 0) = ν (Iio 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi,
      ← Measure.map_apply measurable_neg measurableSet_Ioi, hρ_sym, hsym, hρ_Ioi]
  have hρ_sing : ∀ x : ℝ, ρ {x} = 0 := fun x ↦ by
    dsimp [ρ]; rw [withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero {x} f_dens (by simp)
  have hμ_Iio : μ (Iio 0) = ν (Iio 0) := by
    simp [μ, hρ_Iio]
  have hμ_sing0 : μ {0} = ν {0} := by
    simp [μ, hρ_sing 0, a₀, ofReal_measureReal (measure_ne_top ν _)]
  have hμ_Ioi : μ (Ioi 0) = ν (Ioi 0) := by
    simp [μ, hρ_Ioi]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have huniv : (univ : Set ℝ) = (Iio 0 ∪ {0}) ∪ Ioi 0 := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
    have hd1 : Disjoint (Iio (0 : ℝ)) {0} :=
      by rw [Set.disjoint_iff]; intro x hx; exact hx.1.ne hx.2
    have hd2 : Disjoint (Iio (0 : ℝ) ∪ {0}) (Ioi 0) := by
      rw [Set.disjoint_iff]; rintro x ⟨hx | hx, hx2⟩
      · exact (hx.trans hx2).ne rfl
      · rw [hx] at hx2; exact hx2.ne rfl
    rw [huniv, measure_union hd2 measurableSet_Ioi,
      measure_union hd1 (measurableSet_singleton 0), hμ_Iio, hμ_sing0, hμ_Ioi,
      ← measure_union hd1 (measurableSet_singleton 0), ← measure_union hd2 measurableSet_Ioi,
      ← huniv, measure_univ]
  have hcont_pos : ContinuousOn (cdf ν) (Set.Ioi 0) := by
    simpa only [interior_Ici] using hconc.continuousOn_interior
  have hν_zero_pos : ∀ t : ℝ, 0 < t → ν {t} = 0 := fun t ht ↦
    (Measure.continuousAt_cdf_iff ν t).mp ((hcont_pos t ht).continuousAt (Ioi_mem_nhds ht))
  have hμ_zero_ne : ∀ t : ℝ, t ≠ 0 → μ {t} = 0 := fun t ht ↦ by
    simp [μ, ht.symm, hρ_sing t]
  have hcdf_eq : cdf ν = cdf μ := by
    ext x
    have hnonneg : ∀ y : ℝ, 0 ≤ y → cdf ν y = cdf μ y := fun y hy ↦ by
      have hIic : Iic y = (Iio 0 ∪ {0}) ∪ Ioc 0 y := by
        ext t; simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff, mem_Ioc]; grind
      have hd1 : Disjoint (Iio (0 : ℝ)) {0} :=
        by rw [Set.disjoint_iff]; intro t ht; exact ht.1.ne ht.2
      have hd2 : Disjoint (Iio (0 : ℝ) ∪ {0}) (Ioc 0 y) := by
        rw [Set.disjoint_iff]; rintro t ⟨ht | ht, ht2⟩
        · exact (ht.trans ht2.1).ne rfl
        · rw [ht] at ht2; exact ht2.1.ne rfl
      have hμ_Ioc : μ (Ioc 0 y) = ENNReal.ofReal (cdf ν y - cdf ν 0) := by
        dsimp [μ]
        rw [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ioc,
          indicator_of_notMem (by simp), smul_zero, zero_add]
        dsimp [ρ, f_dens]; rw [withDensity_apply _ measurableSet_Ioc]; exact hIoc_eq y hy
      have hν_Ioc : ν (Ioc 0 y) = ENNReal.ofReal (cdf ν y - cdf ν 0) := by
        rw [← ofReal_measureReal (measure_ne_top ν _), Measure.measureReal_Ioc_eq_cdf_sub ν hy]
      have hmeas_eq : μ (Iic y) = ν (Iic y) := by
        rw [hIic, measure_union hd2 measurableSet_Ioc,
          measure_union hd1 (measurableSet_singleton 0), hμ_Iio, hμ_sing0, hμ_Ioc,
          measure_union hd2 measurableSet_Ioc,
          measure_union hd1 (measurableSet_singleton 0), hν_Ioc]
      rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real, hmeas_eq]
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · have h1 := cdf_neg_eq_one_sub_of_isNegInvariant hsym (hν_zero_pos (-x) (neg_pos.mpr hx))
      have h2 := cdf_neg_eq_one_sub_of_isNegInvariant hμ_sym (hμ_zero_ne (-x) (by linarith))
      rw [neg_neg] at h1 h2; rw [h1, h2, hnonneg (-x) (by linarith)]
  exact ⟨a₀, g, measureReal_nonneg, measureReal_le_one, hg_nn, hg_anti, hg_meas,
    (Measure.cdf_eq_iff ν μ).mp hcdf_eq⟩

private lemma ennreal_rearrange_mul_le {a b c d : ℝ≥0∞} (hba : b ≤ a) (hcd : c ≤ d) :
    a * c + b * d ≤ a * d + b * c := by
  rw [← add_tsub_cancel_of_le hba, ← add_tsub_cancel_of_le hcd]
  calc (b + (a - b)) * c + b * (c + (d - c))
      ≤ (b + (a - b)) * c + b * (c + (d - c)) + (a - b) * (d - c) := le_add_right le_rfl
    _ = (b + (a - b)) * (c + (d - c)) + b * c := by ring

/-- **Wintner convolution lemma in `ℝ≥0∞`**: for any two measurable, even, antitone-on-`[0, ∞)`
`ℝ≥0∞`-valued functions `G₁, G₂`, the convolution `H(z) := ∫⁻ y, G₁ y * G₂ (z - y) ∂volume`
is measurable, even, and antitone on `[0, ∞)`. -/
theorem lintegral_conv_even_antitone {G₁ G₂ : ℝ → ℝ≥0∞}
    (hG₁m : Measurable G₁) (hG₂m : Measurable G₂)
    (hG₁e : ∀ x, G₁ (-x) = G₁ x) (hG₂e : ∀ x, G₂ (-x) = G₂ x)
    (hG₁a : AntitoneOn G₁ (Set.Ici 0)) (hG₂a : AntitoneOn G₂ (Set.Ici 0)) :
    Measurable (fun z : ℝ ↦ ∫⁻ y, G₁ y * G₂ (z - y) ∂volume) ∧
      (∀ z : ℝ, ∫⁻ y, G₁ y * G₂ (-z - y) ∂volume = ∫⁻ y, G₁ y * G₂ (z - y) ∂volume) ∧
      AntitoneOn (fun z : ℝ ↦ ∫⁻ y, G₁ y * G₂ (z - y) ∂volume) (Set.Ici 0) := by
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ G₁ p.2 * G₂ (p.1 - p.2)) :=
    (hG₁m.comp measurable_snd).mul (hG₂m.comp (measurable_fst.sub measurable_snd))
  refine ⟨hmeas_prod.lintegral_prod_right', fun z ↦ ?_, fun z₁ hz₁ z₂ hz₂ hzz ↦ ?_⟩
  · rw [← lintegral_neg_eq_self (fun y ↦ G₁ y * G₂ (-z - y))]
    congr 1; ext y; rw [hG₁e y, show -z - -y = -(z - y) by ring, hG₂e]
  · set m := (z₁ + z₂) / 2
    have hsplit : ∀ z : ℝ, ∫⁻ y, G₁ y * G₂ (z - y) ∂volume =
        ∫⁻ y in Iio m, G₁ y * G₂ (z - y) ∂volume +
          ∫⁻ y in Iio m, G₁ (z₁ + z₂ - y) * G₂ (z - (z₁ + z₂ - y)) ∂volume := fun z ↦ by
      rw [← lintegral_add_compl (fun y ↦ G₁ y * G₂ (z - y)) measurableSet_Iio]; congr 1
      rw [compl_Iio, ← setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume) (a := m)),
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_left_eq_self _ (z₁ + z₂),
        ← lintegral_indicator measurableSet_Iio]
      congr 1; ext y
      by_cases hy : y ∈ Iio m
      · have hy' : z₁ + z₂ - y ∈ Ioi m := by simp only [mem_Ioi, mem_Iio, m] at hy ⊢; linarith
        simp [hy, hy']
      · have hy' : z₁ + z₂ - y ∉ Ioi m := by
          simp only [mem_Ioi, mem_Iio, not_lt, m] at hy ⊢; linarith
        simp [hy, hy']
    dsimp only; rw [hsplit z₁, hsplit z₂]
    have hm1 : Measurable (fun y : ℝ ↦ G₁ y * G₂ (z₂ - y)) :=
      hG₁m.mul (hG₂m.comp (measurable_const.sub measurable_id))
    have hn1 : Measurable (fun y : ℝ ↦ G₁ y * G₂ (z₁ - y)) :=
      hG₁m.mul (hG₂m.comp (measurable_const.sub measurable_id))
    rw [← lintegral_add_left hm1, ← lintegral_add_left hn1]
    refine setLIntegral_mono' measurableSet_Iio fun y hy ↦ ?_
    have hy_lt : y < m := hy
    rw [show G₂ (z₂ - (z₁ + z₂ - y)) = G₂ (z₁ - y) by
        rw [show z₂ - (z₁ + z₂ - y) = -(z₁ - y) by ring, hG₂e],
      show G₂ (z₁ - (z₁ + z₂ - y)) = G₂ (z₂ - y) by
        rw [show z₁ - (z₁ + z₂ - y) = -(z₂ - y) by ring, hG₂e]]
    have hG₁_abs : ∀ u : ℝ, G₁ u = G₁ |u| := fun u ↦ by
      rcases le_or_gt 0 u with hu | hu <;> simp [abs_of_nonneg, abs_of_neg, *]
    have hG₂_abs : ∀ u : ℝ, G₂ u = G₂ |u| := fun u ↦ by
      rcases le_or_gt 0 u with hu | hu <;> simp [abs_of_nonneg, abs_of_neg, *]
    have hba : G₁ (z₁ + z₂ - y) ≤ G₁ y := by
      have hy_abs : |y| ≤ z₁ + z₂ - y := by
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]; dsimp [m] at hy_lt; linarith
        · rw [abs_of_neg hy0]; have : 0 ≤ z₁ := hz₁; have : 0 ≤ z₂ := hz₂; linarith
      have hsub_nn : 0 ≤ z₁ + z₂ - y := (abs_nonneg y).trans hy_abs
      rw [hG₁_abs y, hG₁_abs (z₁ + z₂ - y), abs_of_nonneg hsub_nn]
      exact hG₁a (mem_Ici.mpr (abs_nonneg y)) (mem_Ici.mpr hsub_nn) hy_abs
    have hcd : G₂ (z₂ - y) ≤ G₂ (z₁ - y) := by
      have hsq : (z₁ - y) ^ 2 ≤ (z₂ - y) ^ 2 := by
        have hdiff : (z₂ - y) ^ 2 - (z₁ - y) ^ 2 = (z₂ - z₁) * (z₁ + z₂ - 2 * y) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hzz)
          (by dsimp [m] at hy_lt; linarith : 0 ≤ z₁ + z₂ - 2 * y)]
      have habs : |z₁ - y| ≤ |z₂ - y| := by
        nlinarith [sq_abs (z₁ - y), sq_abs (z₂ - y), abs_nonneg (z₁ - y), abs_nonneg (z₂ - y)]
      rw [hG₂_abs (z₂ - y), hG₂_abs (z₁ - y)]
      exact hG₂a (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) habs
    exact ennreal_rearrange_mul_le hba hcd

private lemma concaveOn_Ici_zero_cdf_of_dirac_add_withDensity_antitone {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {c₀ : ℝ≥0∞} {K : ℝ → ℝ≥0∞} (hKa : AntitoneOn K (Set.Ici 0))
    (hν : ν = c₀ • Measure.dirac 0 + volume.withDensity K) :
    ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
  have hK_int : ∫⁻ t, K t ∂volume ≤ 1 := by
    have h1 : (volume.withDensity K) univ ≤ ν univ := by rw [hν]; exact le_add_self
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
  have hK_lt_top : ∀ t : ℝ, 0 < t → K t ≠ ∞ := fun t ht htop ↦ by
    have hmono : ∫⁻ _ in Ioc 0 t, K t ∂volume ≤ ∫⁻ u in Ioc 0 t, K u ∂volume :=
      setLIntegral_mono' measurableSet_Ioc fun u hu ↦
        hKa (mem_Ici.mpr hu.1.le) (mem_Ici.mpr ht.le) hu.2
    have hconst : ∫⁻ u in Ioc 0 t, K t ∂volume = ENNReal.ofReal t * K t := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    have hle := hconst.symm.trans_le (hmono.trans ((setLIntegral_le_lintegral _ _).trans hK_int))
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hle
    exact not_lt_of_ge hle ENNReal.one_lt_top
  have hcdf_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      cdf ν b - cdf ν a = (∫⁻ t in Ioc a b, K t ∂volume).toReal := fun a b ha hab ↦ by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub ν hab, Measure.real, hν]
    simp [not_lt.mpr ha, withDensity_apply _ measurableSet_Ioc]
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  wlog hxy : x ≤ y generalizing x y a b
  · have := this y hy x hx b a hb ha (by linarith) (le_of_not_ge hxy)
    simp only [smul_eq_mul] at this ⊢
    rw [add_comm (a * x), add_comm (a * cdf ν x)]; exact this
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · rw [show a * x + b * x = x by linear_combination x * hab]
    linarith [show a * cdf ν x + b * cdf ν x = cdf ν x by
      linear_combination (cdf ν x) * hab]
  set z := a * x + b * y
  have hlt1 : a * x < a * y := mul_lt_mul_of_pos_left hxy_lt ha_pos
  have hlt2 : b * x < b * y := mul_lt_mul_of_pos_left hxy_lt hb_pos
  have hxz : x < z := by linarith [show a * x + b * x = x by linear_combination x * hab]
  have hzy : z < y := by linarith [show a * y + b * y = y by linear_combination y * hab]
  have hz_pos : 0 < z := (show 0 ≤ x from hx).trans_lt hxz
  have hIoc_xz_fin : ∫⁻ t in Ioc x z, K t ∂volume ≠ ∞ :=
    ((setLIntegral_le_lintegral _ _).trans hK_int |>.trans_lt ENNReal.one_lt_top).ne
  have hleft_le : ENNReal.ofReal (z - x) * K z ≤ ∫⁻ t in Ioc x z, K t ∂volume := by
    rw [show ENNReal.ofReal (z - x) * K z = ∫⁻ t in Ioc x z, K z ∂volume by
      rw [setLIntegral_const, Real.volume_Ioc, mul_comm]]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦
      hKa (mem_Ici.mpr ((show 0 ≤ x from hx).trans ht.1.le)) (mem_Ici.mpr hz_pos.le) ht.2
  have hright_le : ∫⁻ t in Ioc z y, K t ∂volume ≤ ENNReal.ofReal (y - z) * K z := by
    rw [show ENNReal.ofReal (y - z) * K z = ∫⁻ t in Ioc z y, K z ∂volume by
      rw [setLIntegral_const, Real.volume_Ioc, mul_comm]]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦
      hKa (mem_Ici.mpr hz_pos.le) (mem_Ici.mpr (hz_pos.le.trans ht.1.le)) ht.1.le
  have hleft_real : (z - x) * (K z).toReal ≤ cdf ν z - cdf ν x := by
    rw [hcdf_sub x z hx hxz.le]
    have h := ENNReal.toReal_mono hIoc_xz_fin hleft_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
  have hright_real : cdf ν y - cdf ν z ≤ (y - z) * (K z).toReal := by
    rw [hcdf_sub z y hz_pos.le hzy.le]
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK_lt_top z hz_pos)) hright_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
  have hbal : a * (z - x) = b * (y - z) := by
    dsimp [z]; nlinarith [show x = (a + b) * x by rw [hab, one_mul],
      show y = (a + b) * y by rw [hab, one_mul]]
  have h1 := mul_le_mul_of_nonneg_left hright_real hb
  have h2 := mul_le_mul_of_nonneg_left hleft_real ha
  have h3 : b * ((y - z) * (K z).toReal) = a * ((z - x) * (K z).toReal) := by
    calc b * ((y - z) * (K z).toReal) = (b * (y - z)) * (K z).toReal := by ring
      _ = (a * (z - x)) * (K z).toReal := by rw [hbal]
      _ = a * ((z - x) * (K z).toReal) := by ring
  nlinarith [show a * cdf ν x + b * cdf ν y = cdf ν z -
    (a * (cdf ν z - cdf ν x) - b * (cdf ν y - cdf ν z)) by
      linear_combination (cdf ν z) * hab]

private lemma map_add_dirac_zero_left (μ : Measure ℝ) [SFinite μ] :
    ((Measure.dirac (0 : ℝ)).prod μ).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = μ := by
  refine Measure.ext fun s hs ↦ ?_
  have hadd : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  rw [Measure.map_apply hadd hs, Measure.prod_apply (hs.preimage hadd),
    lintegral_dirac' _ (measurable_measure_prodMk_left (hs.preimage hadd))]
  congr 1; ext y; simp

private lemma map_add_dirac_zero_right (μ : Measure ℝ) [SFinite μ] :
    (μ.prod (Measure.dirac (0 : ℝ))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = μ := by
  refine Measure.ext fun s hs ↦ ?_
  have hadd : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  rw [Measure.map_apply hadd hs, Measure.prod_apply_symm (hs.preimage hadd),
    lintegral_dirac' _ (measurable_measure_prodMk_right (hs.preimage hadd))]
  congr 1; ext x; simp

private lemma map_add_withDensity_withDensity {G₁ G₂ : ℝ → ℝ≥0∞}
    (hG₁m : Measurable G₁) (hG₂m : Measurable G₂)
    (hfin₁ : IsFiniteMeasure (volume.withDensity G₁))
    (hfin₂ : IsFiniteMeasure (volume.withDensity G₂)) :
    ((volume.withDensity G₁).prod (volume.withDensity G₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun z ↦ ∫⁻ y, G₁ y * G₂ (z - y) ∂volume) := by
  have _ := hfin₁; have _ := hfin₂
  refine Measure.ext fun s hs ↦ ?_
  let addfn : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hadd : Measurable addfn := by fun_prop
  rw [Measure.map_apply hadd hs, Measure.prod_apply (hs.preimage hadd),
    withDensity_apply _ hs]
  have hinner : ∀ x : ℝ, (volume.withDensity G₂) (Prod.mk x ⁻¹' (addfn ⁻¹' s)) =
      ∫⁻ z, G₂ (z - x) * s.indicator 1 z ∂volume := fun x ↦ by
    have hpre_m : MeasurableSet (Prod.mk x ⁻¹' (addfn ⁻¹' s)) :=
      hs.preimage (hadd.comp measurable_prodMk_left)
    rw [withDensity_apply _ hpre_m, ← lintegral_indicator hpre_m]
    have hind : (Prod.mk x ⁻¹' (addfn ⁻¹' s)).indicator G₂ =
        fun y ↦ G₂ y * s.indicator 1 (x + y) := by
      ext y; by_cases hy : x + y ∈ s <;> simp [addfn, hy]
    rw [hind, ← lintegral_sub_right_eq_self (fun z ↦ G₂ z * s.indicator 1 (x + z)) x]
    congr 1; ext z; simp [add_sub_cancel]
  simp_rw [hinner]
  have houter_m : Measurable (fun x : ℝ ↦ ∫⁻ z, G₂ (z - x) * s.indicator 1 z ∂volume) :=
    ((hG₂m.comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.indicator hs).comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hG₁m houter_m]
  have hswap_m : Measurable (Function.uncurry fun x z : ℝ ↦
      G₁ x * (G₂ (z - x) * s.indicator 1 z)) :=
    (hG₁m.comp measurable_fst).mul ((hG₂m.comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_const.indicator hs).comp measurable_snd))
  have hmul_pull : (fun x : ℝ ↦ G₁ x * ∫⁻ z, G₂ (z - x) * s.indicator 1 z ∂volume) =
      fun x : ℝ ↦ ∫⁻ z, G₁ x * (G₂ (z - x) * s.indicator 1 z) ∂volume := by
    ext x
    exact (lintegral_const_mul (G₁ x)
      ((hG₂m.comp (measurable_id.sub measurable_const)).mul (measurable_const.indicator hs))).symm
  simp only [Pi.mul_apply]
  rw [hmul_pull, lintegral_lintegral_swap hswap_m.aemeasurable]
  have hmul_ind : (fun z : ℝ ↦ ∫⁻ x, G₁ x * (G₂ (z - x) * s.indicator 1 z) ∂volume) =
      fun z : ℝ ↦ s.indicator (fun t ↦ ∫⁻ x, G₁ x * G₂ (t - x) ∂volume) z := by
    ext z; by_cases hz : z ∈ s <;> simp [hz]
  rw [hmul_ind, lintegral_indicator hs]

private lemma ext_ennreal_density_props {g : ℝ → ℝ} (hgm : Measurable g)
    (hga : AntitoneOn g (Set.Ioi 0)) :
    let G : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then ⊤ else ENNReal.ofReal (g |x|)
    Measurable G ∧ (∀ x, G (-x) = G x) ∧ AntitoneOn G (Set.Ici 0) ∧
      volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|)) = volume.withDensity G := by
  intro G
  refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.continuous_ofReal.measurable.comp (hgm.comp continuous_abs.measurable)),
    fun x ↦ by dsimp [G]; simp only [neg_eq_zero, abs_neg], fun x hx y hy hxy ↦ ?_,
    withDensity_congr_ae ?_⟩
  · dsimp [G]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hy_pos : 0 < y := hx_pos.trans_le hxy
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hy_pos.ne'),
        abs_of_pos hx_pos, abs_of_pos hy_pos]
      exact ENNReal.ofReal_le_ofReal (hga hx_pos hy_pos hxy)
  · filter_upwards [compl_mem_ae_iff.mpr (by simp : (volume : Measure ℝ) {0} = 0)] with x hx
    exact (ite_eq_right_iff.mpr (fun h ↦ absurd h hx)).symm

/-- **1D Wintner convolution stability**: the Borel convolution `(ν₁.prod ν₂).map (fun p ↦
p.1 + p.2)` of two symmetric unimodal probability measures on `ℝ` is again symmetric and
unimodal around `0`. -/
theorem conv_symmetric_unimodal_real {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hsym₁ : ν₁.map Neg.neg = ν₁) (hsym₂ : ν₂.map Neg.neg = ν₂)
    (hconc₁ : ConcaveOn ℝ (Set.Ici 0) (cdf ν₁))
    (hconc₂ : ConcaveOn ℝ (Set.Ici 0) (cdf ν₂)) :
    ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).map Neg.neg =
        (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) ∧
      ConvexOn ℝ (Set.Iic 0) (cdf ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2))) := by
  obtain ⟨a₁, g₁, _, _, _, hg₁_anti, hg₁_meas, hν₁_eq⟩ :=
    exists_dirac_add_withDensity_of_symmetric_unimodal hsym₁ hconc₁
  obtain ⟨a₂, g₂, _, _, _, hg₂_anti, hg₂_meas, hν₂_eq⟩ :=
    exists_dirac_add_withDensity_of_symmetric_unimodal hsym₂ hconc₂
  let G₁ : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then ⊤ else ENNReal.ofReal (g₁ |x|)
  let G₂ : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then ⊤ else ENNReal.ofReal (g₂ |x|)
  obtain ⟨hG₁m, hG₁e, hG₁a, hρ₁_eq⟩ := ext_ennreal_density_props hg₁_meas hg₁_anti
  obtain ⟨hG₂m, hG₂e, hG₂a, hρ₂_eq⟩ := ext_ennreal_density_props hg₂_meas hg₂_anti
  let c₁ := ENNReal.ofReal a₁
  let c₂ := ENNReal.ofReal a₂
  let ρ₁ := volume.withDensity G₁
  let ρ₂ := volume.withDensity G₂
  have hν₁' : ν₁ = c₁ • Measure.dirac 0 + ρ₁ := by rw [hν₁_eq, hρ₁_eq]
  have hν₂' : ν₂ = c₂ • Measure.dirac 0 + ρ₂ := by rw [hν₂_eq, hρ₂_eq]
  have hfin₁ : IsFiniteMeasure ρ₁ :=
    ⟨(by rw [hν₁']; exact le_add_self : ρ₁ univ ≤ ν₁ univ).trans_lt
      (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  have hfin₂ : IsFiniteMeasure ρ₂ :=
    ⟨(by rw [hν₂']; exact le_add_self : ρ₂ univ ≤ ν₂ univ).trans_lt
      (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  let addfn : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hadd : Measurable addfn := by fun_prop
  let ν := (ν₁.prod ν₂).map addfn
  have _ : IsProbabilityMeasure ν := isProb_map_meas hadd
  have hν_sym : ν.map Neg.neg = ν := by
    have h1 : (ν₁.prod ν₂).map (Neg.neg ∘ addfn) =
        ((ν₁.map Neg.neg).prod (ν₂.map Neg.neg)).map addfn := by
      rw [Measure.map_prod_map ν₁ ν₂ measurable_neg measurable_neg,
        Measure.map_map hadd (measurable_neg.prodMap measurable_neg)]
      congr 1; ext p; simp [addfn]; ring
    dsimp [ν]; rw [Measure.map_map measurable_neg hadd, h1, hsym₁, hsym₂]
  let H : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y, G₁ y * G₂ (z - y) ∂volume
  obtain ⟨_, _, hHa⟩ := lintegral_conv_even_antitone hG₁m hG₂m hG₁e hG₂e hG₁a hG₂a
  let K : ℝ → ℝ≥0∞ := fun z ↦ c₁ * G₂ z + c₂ * G₁ z + H z
  have hKa : AntitoneOn K (Set.Ici 0) := fun x hx y hy hxy ↦
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hG₂a hx hy hxy) (zero_le : 0 ≤ c₁))
      (mul_le_mul_of_nonneg_left (hG₁a hx hy hxy) (zero_le : 0 ≤ c₂))) (hHa hx hy hxy)
  have hν_decomp : ν = (c₁ * c₂) • Measure.dirac 0 + volume.withDensity K := by
    have _ := hfin₁; have _ := hfin₂
    dsimp [ν]
    rw [hν₁', hν₂', Measure.add_prod, Measure.prod_add, Measure.prod_add,
      Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.prod_smul_right, Measure.map_add _ _ hadd, Measure.map_add _ _ hadd,
      Measure.map_add _ _ hadd, Measure.map_smul _ hadd.aemeasurable,
      Measure.map_smul _ hadd.aemeasurable, Measure.map_smul _ hadd.aemeasurable,
      Measure.map_smul _ hadd.aemeasurable, smul_smul,
      map_add_dirac_zero_left (Measure.dirac 0), map_add_dirac_zero_left ρ₂,
      map_add_dirac_zero_right ρ₁, map_add_withDensity_withDensity hG₁m hG₂m hfin₁ hfin₂]
    have hK_eq : volume.withDensity K = c₁ • ρ₂ + c₂ • ρ₁ + volume.withDensity H := by
      have hm12 : Measurable (fun z ↦ c₁ * G₂ z + c₂ * G₁ z) :=
        (measurable_const.mul hG₂m).add (measurable_const.mul hG₁m)
      have hm1 : Measurable (fun z ↦ c₁ * G₂ z) := measurable_const.mul hG₂m
      change volume.withDensity ((fun z ↦ c₁ * G₂ z + c₂ * G₁ z) + H) = _
      rw [withDensity_add_left hm12]
      change volume.withDensity ((fun z ↦ c₁ * G₂ z) + (fun z ↦ c₂ * G₁ z)) + _ = _
      rw [withDensity_add_left hm1]
      change volume.withDensity (c₁ • G₂) + volume.withDensity (c₂ • G₁) + _ = _
      rw [withDensity_smul c₁ hG₂m, withDensity_smul c₂ hG₁m]
    rw [hK_eq]; abel
  have hconc0 := concaveOn_Ici_zero_cdf_of_dirac_add_withDensity_antitone hKa hν_decomp
  exact ⟨hν_sym, convexOn_Iic_zero_of_concaveOn_Ici_zero hν_sym hconc0, hconc0⟩

private lemma isLinearUnimodal_map_affine {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsLinearUnimodal Q) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    IsLinearUnimodal (Q.map (fun x ↦ A.toEuclideanLin x + b)) := by
  rcases hQ with ⟨hQM2, μ, huni⟩
  have _ := hQM2.1
  refine ⟨affine_map_mem_M2 hQM2 A b, A.toEuclideanLin μ + b, fun w ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := Aᵀ.toEuclideanLin w
  let c : ℝ := ⟪w, b⟫
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪w, A.toEuclideanLin x + b⟫ = ⟪v, x⟫ + c := fun x ↦ by
    rw [inner_add_right]; congr 1; dsimp only [v]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hmap_eq : (Q.map (fun x ↦ A.toEuclideanLin x + b)).map (fun y ↦ ⟪w, y⟫) =
      (Q.map (fun x ↦ ⟪v, x⟫)).map (fun y ↦ y + c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (.of_forall hinner)
  have _ : IsProbabilityMeasure (Q.map (fun x ↦ ⟪v, x⟫)) :=
    isProb_map_meas
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫).measurable
  rw [hmap_eq, hinner μ]
  exact ⟨convexOn_cdf_map_add_const (huni v).1 c, concaveOn_cdf_map_add_const (huni v).2 c⟩

/-- The set of symmetric linear unimodal distributions in `M2 n` forms a structural ambiguity
set (`arxiv.tex:629`). -/
theorem isStructuralAmbiguitySet_symmetricLinearUnimodal (n : ℕ) :
    IsStructuralAmbiguitySet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} := by
  refine ⟨fun _ h ↦ h.mem_M2, fun Q hQ A b _ ↦ ?_⟩
  rw [mem_ofPred_eq, isSymmetricLinearUnimodal_iff]
  exact ⟨(isStableAmbiguitySet_symmetricDist n).map_affine hQ.isSymmetricDist A b,
    isLinearUnimodal_map_affine hQ.isLinearUnimodal A b⟩

/-- **Theorem (`arxiv.tex:629`, citing Yu 2009 §2)**: The set of symmetric linear unimodal
distributions in `M2 n` forms a stable structural ambiguity set. -/
theorem isStableAmbiguitySet_symmetricLinearUnimodal (n : ℕ) :
    IsStableAmbiguitySet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} := by
  refine IsStableAmbiguitySet.of_subset_M2 (fun _ h ↦ h.mem_M2) ?_ ?_
  · intro Q hQ A b
    rw [mem_ofPred_eq, isSymmetricLinearUnimodal_iff]
    exact ⟨(isStableAmbiguitySet_symmetricDist n).map_affine hQ.isSymmetricDist A b,
      isLinearUnimodal_map_affine hQ.isLinearUnimodal A b⟩
  · intro Q₁ h₁ Q₂ h₂
    rw [mem_ofPred_eq, isSymmetricLinearUnimodal_iff]
    have hsym_conv : IsSymmetricDist ((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)) :=
      (isStableAmbiguitySet_symmetricDist n).conv_mem h₁.isSymmetricDist h₂.isSymmetricDist
    refine ⟨hsym_conv, hsym_conv.1, ∫ x, x ∂Q₁ + ∫ y, y ∂Q₂, fun w ↦ ?_⟩
    set μ₁ := ∫ x, x ∂Q₁
    set μ₂ := ∫ y, y ∂Q₂
    have _ : IsProbabilityMeasure Q₁ := h₁.mem_M2.1
    have _ : IsProbabilityMeasure Q₂ := h₂.mem_M2.1
    let proj₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w, x - μ₁⟫
    let proj₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪w, y - μ₂⟫
    have hproj₁_m : Measurable proj₁ := by fun_prop
    have hproj₂_m : Measurable proj₂ := by fun_prop
    let ν₁ := Q₁.map proj₁
    let ν₂ := Q₂.map proj₂
    have _ : IsProbabilityMeasure ν₁ := isProb_map_meas hproj₁_m
    have _ : IsProbabilityMeasure ν₂ := isProb_map_meas hproj₂_m
    obtain ⟨hsym₁, _, hconc₁⟩ := unimodal_centered_proj_of_isSymmetricLinearUnimodal h₁ w
    obtain ⟨hsym₂, _, hconc₂⟩ := unimodal_centered_proj_of_isSymmetricLinearUnimodal h₂ w
    obtain ⟨_, hconv_ν, hconc_ν⟩ := conv_symmetric_unimodal_real hsym₁ hsym₂ hconc₁ hconc₂
    have hadd_m : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        p.1 + p.2) := by fun_prop
    have hw_m : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪w, z⟫) := by fun_prop
    have hadd_r : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
    have h_shift_eq : ((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)).map (fun x ↦ ⟪w, x⟫) =
        ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).map (fun t ↦ t + ⟪w, μ₁ + μ₂⟫) := by
      rw [Measure.map_map hw_m hadd_m,
        Measure.map_map (by fun_prop : Continuous fun t : ℝ ↦ t + ⟪w, μ₁ + μ₂⟫).measurable
          hadd_r]
      dsimp [ν₁, ν₂]
      rw [Measure.map_prod_map Q₁ Q₂ hproj₁_m hproj₂_m,
        Measure.map_map (by fun_prop) (hproj₁_m.prodMap hproj₂_m)]
      congr 1; ext p
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, proj₁, proj₂,
        inner_add_right, inner_sub_right]
      ring
    have _ : IsProbabilityMeasure ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
      isProb_map_meas hadd_r
    rw [h_shift_eq]
    exact ⟨by simpa only [zero_add] using convexOn_cdf_map_add_const hconv_ν ⟪w, μ₁ + μ₂⟫,
      by simpa only [zero_add] using concaveOn_cdf_map_add_const hconc_ν ⟪w, μ₁ + μ₂⟫⟩

end SymmetricLinearUnimodal

/-! ### 2. Law-Invariant Families from an Atomless Law (`remark:construction`) -/

section AtomlessExtension

variable {n : ℕ}

/-- Forward Borel map `φ_P : ℝ^n → ℝ` sending an atomless probability measure `P` to Lebesgue
measure restricted to `[0, 1]`, constructed via `embeddingReal` and the probability integral
transform `cdf (P.map (embeddingReal _))` (`remark:construction`, `arxiv.tex:591–594`). -/
def quantileExtensionPhi (P : Measure (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  cdf (P.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) ∘
    embeddingReal (EuclideanSpace ℝ (Fin n))

/-- Definitional expansion of `quantileExtensionPhi`. -/
lemma quantileExtensionPhi_def (P : Measure (EuclideanSpace ℝ (Fin n))) :
    quantileExtensionPhi P =
      cdf (P.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) ∘
        embeddingReal (EuclideanSpace ℝ (Fin n)) := by
  unfold quantileExtensionPhi; rfl

/-- Pointwise evaluation of `quantileExtensionPhi`. -/
@[grind =]
lemma quantileExtensionPhi_apply (P : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    quantileExtensionPhi P x =
      cdf (P.map (embeddingReal (EuclideanSpace ℝ (Fin n))))
        (embeddingReal (EuclideanSpace ℝ (Fin n)) x) := by
  unfold quantileExtensionPhi; rfl

/-- Inverse Borel map `ψ_Q : ℝ → ℝ^n` sending Lebesgue measure restricted to `[0, 1]` forward to
any probability measure `Q` on `ℝ^n`, constructed via `Measure.quantile` and the inverse of
`embeddingReal` (`remark:construction`, `arxiv.tex:591–594`). -/
def quantileExtensionPsi (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).invFun ∘
    (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))).quantile

/-- Definitional expansion of `quantileExtensionPsi`. -/
lemma quantileExtensionPsi_def (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    quantileExtensionPsi Q =
      (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).invFun ∘
        (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))).quantile := by
  unfold quantileExtensionPsi; rfl

/-- Pointwise evaluation of `quantileExtensionPsi`. -/
@[grind =]
lemma quantileExtensionPsi_apply (Q : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    quantileExtensionPsi Q t =
      (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).invFun
        ((Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))).quantile t) := by
  unfold quantileExtensionPsi; rfl

/-- **Remark 1 (`remark:construction`, `arxiv.tex:591–594`)**: given a single risk measure `rP`
associated with an atomless probability distribution `P` on `ℝ^n`, define the family `R Q ℓ :=
rP (ℓ ∘ ψ_Q ∘ φ_P)`. -/
def lawInvariantExtensionFromAtomless (P : Measure (EuclideanSpace ℝ (Fin n)))
    (rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  rP (ℓ ∘ quantileExtensionPsi Q ∘ quantileExtensionPhi P)

/-- Definitional expansion of `lawInvariantExtensionFromAtomless`. -/
lemma lawInvariantExtensionFromAtomless_def (P : Measure (EuclideanSpace ℝ (Fin n)))
    (rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    lawInvariantExtensionFromAtomless P rP Q ℓ =
      rP (ℓ ∘ quantileExtensionPsi Q ∘ quantileExtensionPhi P) := by
  unfold lawInvariantExtensionFromAtomless; rfl

/-- Pointwise evaluation of `lawInvariantExtensionFromAtomless`. -/
@[grind =]
lemma lawInvariantExtensionFromAtomless_apply (P : Measure (EuclideanSpace ℝ (Fin n)))
    (rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    lawInvariantExtensionFromAtomless P rP Q ℓ =
      rP (fun x ↦ ℓ (quantileExtensionPsi Q (quantileExtensionPhi P x))) := by
  unfold lawInvariantExtensionFromAtomless; rfl

/-- Borel measurability of `quantileExtensionPhi P`. -/
theorem measurable_quantileExtensionPhi (P : Measure (EuclideanSpace ℝ (Fin n))) :
    Measurable (quantileExtensionPhi P) := by
  rw [quantileExtensionPhi_def]
  exact (monotone_cdf _).measurable.comp (measurable_embeddingReal _)

/-- Borel measurability of `quantileExtensionPsi Q`. -/
theorem measurable_quantileExtensionPsi (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Measurable (quantileExtensionPsi Q) := by
  rw [quantileExtensionPsi_def]
  exact (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).measurable_invFun.comp
    (Measure.measurable_quantile _)

private lemma nullSingletonClass_map_embeddingReal
    {P : Measure (EuclideanSpace ℝ (Fin n))} [NullSingletonClass P] :
    NullSingletonClass (P.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨fun y ↦ ?_⟩
  have he := measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))
  rw [Measure.map_apply he.measurable (measurableSet_singleton y)]
  by_cases hy : ∃ x : EuclideanSpace ℝ (Fin n), embeddingReal (EuclideanSpace ℝ (Fin n)) x = y
  · rcases hy with ⟨x, rfl⟩
    have hpre : embeddingReal (EuclideanSpace ℝ (Fin n)) ⁻¹'
        {embeddingReal (EuclideanSpace ℝ (Fin n)) x} = {x} := by
      ext z; simp [he.injective.eq_iff]
    rw [hpre, measure_singleton]
  · have hpre : embeddingReal (EuclideanSpace ℝ (Fin n)) ⁻¹' {y} = ∅ := by
      ext z; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun hz ↦ hy ⟨z, hz⟩
    rw [hpre, measure_empty]

/-- For any probability measure `P` with `NullSingletonClass P`, `quantileExtensionPhi P` pushes
`P` forward onto `volume.restrict (Set.Icc 0 1)`. -/
theorem map_quantileExtensionPhi {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] [NullSingletonClass P] :
    P.map (quantileExtensionPhi P) = volume.restrict (Set.Icc 0 1) := by
  let e₁ := (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).mod0MeasureIso
    (rfl : P.map (embeddingReal (EuclideanSpace ℝ (Fin n))) = _)
  have _ : IsProbabilityMeasure (P.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) :=
    isProb_map_meas (measurable_embeddingReal _)
  have _ : NullSingletonClass (P.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) :=
    nullSingletonClass_map_embeddingReal
  let e₂ := Measure.realMod0MeasureIso (P.map (embeddingReal (EuclideanSpace ℝ (Fin n))))
  have hcomp : quantileExtensionPhi P = (e₁.trans e₂).toFun := by
    ext x
    simp only [quantileExtensionPhi_apply, TauCeti.Mod0MeasureIso.trans_toFun,
      Function.comp_apply, e₁, MeasurableEmbedding.mod0MeasureIso_toFun,
      e₂, Measure.realMod0MeasureIso_toFun]
  rw [hcomp]; exact (e₁.trans e₂).map_toFun

/-- Atomless variant of `map_quantileExtensionPhi` via `isAtomless_iff_nullSingletonClass`. -/
theorem map_quantileExtensionPhi_of_isAtomless {P : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] [MeasureTheory.IsAtomless P] :
    P.map (quantileExtensionPhi P) = volume.restrict (Set.Icc 0 1) :=
  map_quantileExtensionPhi

/-- For any probability measure `Q` on `ℝ^n`, `quantileExtensionPsi Q` pushes
`volume.restrict (Set.Icc 0 1)` forward onto `Q`. -/
theorem map_quantileExtensionPsi {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Q] :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (quantileExtensionPsi Q) = Q := by
  let f₁ := (measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))).mod0MeasureIso
    (rfl : Q.map (embeddingReal (EuclideanSpace ℝ (Fin n))) = _)
  have _ : IsProbabilityMeasure (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))) :=
    isProb_map_meas (measurable_embeddingReal _)
  have hq : (volume.restrict (Set.Icc (0 : ℝ) 1)).map
      (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))).quantile =
      Q.map (embeddingReal (EuclideanSpace ℝ (Fin n))) := by
    simpa only [MeasureTheory.restrict_Ioo_eq_restrict_Icc] using
      Measure.map_quantile_volume_Ioo (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n))))
  have hpsi : quantileExtensionPsi Q =
      f₁.invFun ∘ (Q.map (embeddingReal (EuclideanSpace ℝ (Fin n)))).quantile := by
    ext t
    simp only [quantileExtensionPsi_apply, Function.comp_apply,
      f₁, MeasurableEmbedding.mod0MeasureIso_invFun]
  rw [hpsi, ← Measure.map_map f₁.measurable_invFun (Measure.measurable_quantile _), hq]
  exact f₁.map_invFun

/-- For any atomless probability measure `P` and any probability measure `Q` on `ℝ^n`,
`quantileExtensionPsi Q ∘ quantileExtensionPhi P` pushes `P` forward onto `Q`. -/
theorem map_quantileExtensionPsi_comp_phi {P Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure P] [NullSingletonClass P] [IsProbabilityMeasure Q] :
    P.map (quantileExtensionPsi Q ∘ quantileExtensionPhi P) = Q := by
  rw [← Measure.map_map (measurable_quantileExtensionPsi Q) (measurable_quantileExtensionPhi P),
    map_quantileExtensionPhi, map_quantileExtensionPsi]

/-- **Remark 1 (`remark:construction`, `arxiv.tex:591–594`)**: if `rP` is law-invariant under
`P` (`[IsProbabilityMeasure P]`, `[NullSingletonClass P]`), then
`lawInvariantExtensionFromAtomless P rP` is a law-invariant family of risk measures on the set of
all probability distributions `{Q | IsProbabilityMeasure Q}`. -/
theorem isLawInvariantFamily_lawInvariantExtensionFromAtomless
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] [NullSingletonClass P]
    {rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hrP : ∀ ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable ℓ₁ → Measurable ℓ₂ → P.map ℓ₁ = P.map ℓ₂ → rP ℓ₁ = rP ℓ₂) :
    IsLawInvariantFamily {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsProbabilityMeasure Q}
      (lawInvariantExtensionFromAtomless P rP) := by
  intro Q₁ hQ₁ Q₂ hQ₂ ℓ₁ ℓ₂ hm₁ hm₂ hmap
  have _ : IsProbabilityMeasure Q₁ := hQ₁
  have _ : IsProbabilityMeasure Q₂ := hQ₂
  have hlaw₁ : P.map (ℓ₁ ∘ quantileExtensionPsi Q₁ ∘ quantileExtensionPhi P) = Q₁.map ℓ₁ := by
    rw [← Measure.map_map hm₁
      ((measurable_quantileExtensionPsi Q₁).comp (measurable_quantileExtensionPhi P)),
      map_quantileExtensionPsi_comp_phi]
  have hlaw₂ : P.map (ℓ₂ ∘ quantileExtensionPsi Q₂ ∘ quantileExtensionPhi P) = Q₂.map ℓ₂ := by
    rw [← Measure.map_map hm₂
      ((measurable_quantileExtensionPsi Q₂).comp (measurable_quantileExtensionPhi P)),
      map_quantileExtensionPsi_comp_phi]
  rw [lawInvariantExtensionFromAtomless_def, lawInvariantExtensionFromAtomless_def]
  exact hrP _ _
    (hm₁.comp ((measurable_quantileExtensionPsi Q₁).comp (measurable_quantileExtensionPhi P)))
    (hm₂.comp ((measurable_quantileExtensionPsi Q₂).comp (measurable_quantileExtensionPhi P)))
    (hlaw₁.trans (hmap.trans hlaw₂.symm))

/-- Specialization of `isLawInvariantFamily_lawInvariantExtensionFromAtomless` to any subset
`M_set ⊆ M2 n`. -/
theorem isLawInvariantFamily_lawInvariantExtensionFromAtomless_of_subset_M2
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] [NullSingletonClass P]
    {rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hrP : ∀ ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable ℓ₁ → Measurable ℓ₂ → P.map ℓ₁ = P.map ℓ₂ → rP ℓ₁ = rP ℓ₂)
    {M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hsub : M_set ⊆ M2 n) :
    IsLawInvariantFamily M_set (lawInvariantExtensionFromAtomless P rP) :=
  (isLawInvariantFamily_lawInvariantExtensionFromAtomless hrP).mono
    (hsub.trans fun _ hQ ↦ hQ.1)

/-- The extended family recovers `rP` at `Q = P` for every measurable loss function `ℓ`. -/
theorem lawInvariantExtensionFromAtomless_self
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P] [NullSingletonClass P]
    {rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hrP : ∀ ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable ℓ₁ → Measurable ℓ₂ → P.map ℓ₁ = P.map ℓ₂ → rP ℓ₁ = rP ℓ₂)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ) :
    lawInvariantExtensionFromAtomless P rP P ℓ = rP ℓ := by
  rw [lawInvariantExtensionFromAtomless_def]
  have hlaw : P.map (ℓ ∘ quantileExtensionPsi P ∘ quantileExtensionPhi P) = P.map ℓ := by
    rw [← Measure.map_map hℓ
      ((measurable_quantileExtensionPsi P).comp (measurable_quantileExtensionPhi P)),
      map_quantileExtensionPsi_comp_phi]
  exact hrP _ _
    (hℓ.comp ((measurable_quantileExtensionPsi P).comp (measurable_quantileExtensionPhi P)))
    hℓ hlaw

private lemma isAtomless_iff_nullSingletonClass_prob
    (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] :
    MeasureTheory.IsAtomless P ↔ NullSingletonClass P :=
  MeasureTheory.isAtomless_iff_nullSingletonClass

/-- Atomless-typeclass variant of `isLawInvariantFamily_lawInvariantExtensionFromAtomless`. -/
theorem isLawInvariantFamily_lawInvariantExtensionFromAtomless_of_isAtomless
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    [MeasureTheory.IsAtomless P] {rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hrP : ∀ ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable ℓ₁ → Measurable ℓ₂ → P.map ℓ₁ = P.map ℓ₂ → rP ℓ₁ = rP ℓ₂) :
    IsLawInvariantFamily {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsProbabilityMeasure Q}
      (lawInvariantExtensionFromAtomless P rP) :=
  isLawInvariantFamily_lawInvariantExtensionFromAtomless hrP

/-- Atomless-typeclass variant of `lawInvariantExtensionFromAtomless_self`. -/
theorem lawInvariantExtensionFromAtomless_self_of_isAtomless
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    [MeasureTheory.IsAtomless P] {rP : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hrP : ∀ ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      Measurable ℓ₁ → Measurable ℓ₂ → P.map ℓ₁ = P.map ℓ₂ → rP ℓ₁ = rP ℓ₂)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ) :
    lawInvariantExtensionFromAtomless P rP P ℓ = rP ℓ :=
  lawInvariantExtensionFromAtomless_self hrP hℓ

end AtomlessExtension

end Papers.arxiv_2112_09959

end
