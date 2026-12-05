module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Ducrot, Hao Kang, Pierre Magal, "A
   short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model",
   arXiv:2105.07478, https://arxiv.org/abs/2105.07478, DOI: https://doi.org/10.1090/proc/15892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07478.PeriodicSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.VectorMeasure.Prod

/-!
# Bounded Variation on the Half-Line, Stieltjes Integration by Parts, and Delay Smoothness

This module develops the bounded-variation and Borel Stieltjes measure theory on `[0, ∞)` cited
from Folland (Theorems 3.29 and 3.36), proves moment integrability and asymptotic vanishing of the
age-weighted fertility kernel `τ(a) = a χ(a)`, derives the half-line trigonometric Stieltjes
integration-by-parts identities used in Section 4, and establishes continuity and Fréchet
differentiability of the periodic delay-averaging map `G` (Lemma 4.2, `arXiv:2105.07478`,
under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2105.07478».pointwiseVariation_eq_eVariationOn_Icc`, `pointwiseVariation_mono`,
  `boundedVariationOn_halfLineConstExtend_iff`: bridge between `T_F(a)` and `eVariationOn`.
- `Papers.«arxiv-2105.07478».rightLim_halfLineConstExtend`,
  `leftLim_halfLineConstExtend_of_nonpos`, `leftLim_halfLineConstExtend_of_pos`,
  `halfLineStieltjesMeasure_Ioc`, `variation_halfLineStieltjesMeasure_Iic_zero`,
  `variation_halfLineStieltjesMeasure_Ioc`, `variation_halfLineStieltjesMeasure_Ioi_zero`,
  `variation_halfLineStieltjesMeasure_univ`, `eq_halfLineStieltjesMeasure_of_Ioc`: Folland
  Theorem 3.29 and uniqueness of `μ_F`.
- `Papers.«arxiv-2105.07478».integral_Ioc_halfLineStieltjesMeasure_ibp`,
  `integral_Ioo_halfLineStieltjesMeasure_ibp`: Folland Theorem 3.36 integration by parts `(3.1)`.
- `Papers.«arxiv-2105.07478».integrableOn_pow_mul_fertilityKernel`,
  `tendsto_ageWeightedKernel_atTop_zero`, `integral_cos_stieltjesMeasure_ageWeightedKernel`,
  `integral_sin_stieltjesMeasure_ageWeightedKernel`: Remark 3.3, `τ(a) → 0`, and trigonometric IBP.
- `Papers.«arxiv-2105.07478».continuous_stieltjesDelayMap`, `continuous_delayAvgMap`,
  `hasDerivAt_delayAvgMap_fst`, `hasFDerivAt_delayAvgMap`, `contDiffAt_delayAvgMap`,
  `continuousOn_delayAvgCLM`: continuity and `C¹` regularity of `G` on `ω ≠ 0`.

## Source correspondence

- Folland Theorem 3.29 (`main.tex:256-271`): `pointwiseVariation_eq_eVariationOn_Icc`,
  `pointwiseVariation_mono`, `boundedVariationOn_halfLineConstExtend_iff`,
  `halfLineStieltjesMeasure_Ioc`, `variation_halfLineStieltjesMeasure_Ioc`,
  `eq_halfLineStieltjesMeasure_of_Ioc`.
- Folland Theorem 3.36 `(3.1)` (`main.tex:273-276`): `integral_Ioc_halfLineStieltjesMeasure_ibp`,
  `integral_Ioo_halfLineStieltjesMeasure_ibp`.
- Remark 3.3 (`main.tex:289-294`): `integrableOn_pow_mul_fertilityKernel`.
- Lemma 4.2 (`main.tex:580-679`): `continuous_stieltjesDelayMap`, `continuous_delayAvgMap`,
  `hasDerivAt_delayAvgMap_fst`, `hasFDerivAt_delayAvgMap`, `contDiffAt_delayAvgMap`,
  `continuousOn_delayAvgCLM`.
- Half-line trigonometric Stieltjes IBP (`main.tex:848-861`):
  `tendsto_ageWeightedKernel_atTop_zero`, `integral_cos_stieltjesMeasure_ageWeightedKernel`,
  `integral_sin_stieltjesMeasure_ageWeightedKernel`.

## Formalization notes

- Lemma 4.2 (`main.tex:580-589, 624`): When integrating `-∫_0^∞ x'(t - ω l) τ(l) dl` by
  parts in `l` against `dμ_τ(l)` at `main.tex:624`, the chain rule gives
  `(d/dl)[x(t - ω l)] = -ω x'(t - ω l)`, introducing a missing factor `-ω⁻¹` for `ω ≠ 0`:
  `∂_ω G(ω, x) = -ω⁻¹ L_ω(x)`. Moreover, at `ω = 0`, `σ ↦ G(σ, x)` need not be differentiable for
  non-smooth `x ∈ C_{2π}(ℝ)` (for example `x(t) = |sin t|` with `χ(l) = e^{-l}` satisfies
  `G(ω, x)(0) = |ω| + O(|ω|³)` as `ω → 0`). Both `hasDerivAt_delayAvgMap_fst` and
  `contDiffAt_delayAvgMap` are proved on the natural domain `ω ≠ 0` (the bifurcation frequency in
  Section 4 satisfies `ω₀ > 0`).
-/

public section

namespace Papers.arxiv_2105_07478

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

local instance instFactTwoPiPosBV : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem disjoint_Iic_Ioi_zero : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
  disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.not_gt hx₂

private theorem iUnion_Ioc_zero_nat :
    Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1) := by
  ext x
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.le.trans (by linarith)⟩,
    fun ⟨_, hx, _⟩ ↦ hx⟩

private theorem mono_Ioc_zero_nat : Monotone (fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1)) :=
  fun _ _ hij ↦ Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)

/-! ### 1. Bounded variation on `[0, ∞)` and bridge to `eVariationOn` -/

private theorem sum_edist_le_pointwiseVariation (F : ℝ → ℝ) {a : ℝ} {m : ℕ} {v : ℕ → ℝ}
    (hv0 : v 0 = 0) (hvm : v m = a) (hv_mono : StrictMonoOn v (Iic m)) :
    (∑ i ∈ Finset.range m, edist (F (v (i + 1))) (F (v i))) ≤ pointwiseVariation F a := by
  let p : Fin (m + 1) → ℝ := fun j ↦ v j.1
  have hp_mono : StrictMono p := fun j₁ j₂ hj ↦
    hv_mono (Nat.le_of_lt_succ j₁.2) (Nat.le_of_lt_succ j₂.2) hj
  rw [pointwiseVariation_def]
  refine (le_of_eq ?_).trans (le_iSup₂ m ⟨p, hv0, hvm, hp_mono⟩)
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (F (v (i + 1))) (F (v i))) m]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [p, edist_dist, Real.dist_eq]

/-- Pointwise half-line variation `T_F(a)` over strictly increasing partitions `0 = a₀ < ⋯ < aₙ = a`
coincides with Mathlib's `eVariationOn F (Icc 0 a)`. -/
theorem pointwiseVariation_eq_eVariationOn_Icc (F : ℝ → ℝ) (a : ℝ) :
    pointwiseVariation F a = eVariationOn F (Icc 0 a) := by
  refine le_antisymm ?_ ?_
  · rw [pointwiseVariation_def]
    refine iSup₂_le fun n pts ↦ ?_
    let u : ℕ → ℝ := fun i ↦ pts.1 ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩
    have hu_mono : Monotone u := fun _ _ hij ↦
      pts.2.2.2.monotone (Fin.mk_le_mk.mpr (min_le_min_right n hij))
    have hu_mem : ∀ i, u i ∈ Icc 0 a := fun _ ↦
      ⟨pts.2.1 ▸ pts.2.2.2.monotone (Fin.zero_le _),
        pts.2.2.1 ▸ pts.2.2.2.monotone (Fin.le_last _)⟩
    refine (le_of_eq ?_).trans (eVariationOn.sum_le (f := F) hu_mono hu_mem (n := n))
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ edist (F (u (i + 1))) (F (u i))) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (⟨min (j.1 + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = j.succ :=
      Fin.ext (min_eq_left (Nat.succ_le_of_lt j.2))
    have hj0 : (⟨min j.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) = j.castSucc :=
      Fin.ext (min_eq_left j.2.le)
    simp only [u, hj1, hj0, edist_dist, Real.dist_eq]
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hstep1 : ∃ (m : ℕ) (v : ℕ → ℝ), v 0 = 0 ∧ v m ≤ a ∧ StrictMonoOn v (Iic m) ∧
        (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) ≤
          ∑ i ∈ Finset.range m, edist (F (v (i + 1))) (F (v i)) := by
      rcases (hu_mem 0 (mem_Iic.mpr (Nat.zero_le n))).1.eq_or_lt with h0 | h0
      · exact ⟨n, u, h0.symm, (hu_mem n (mem_Iic.mpr le_rfl)).2, hu_mono, le_rfl⟩
      · let v : ℕ → ℝ := fun i ↦ if i = 0 then 0 else u (i - 1)
        refine ⟨n + 1, v, rfl, by simp [v, (hu_mem n (mem_Iic.mpr le_rfl)).2],
          fun i hi j hj hij ↦ ?_, ?_⟩
        · rw [mem_Iic] at hi hj
          rcases eq_or_ne i 0 with rfl | hi0
          · simpa [v, hij.ne'] using h0.trans_le
              (hu_mono.monotoneOn (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr (by omega))
                (Nat.zero_le _))
          · simp only [v, hi0, show j ≠ 0 by omega, ↓reduceIte]
            exact hu_mono (mem_Iic.mpr (by omega)) (mem_Iic.mpr (by omega)) (by omega)
        · rw [Finset.sum_range_succ']
          exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by simp [v])).trans le_self_add
    rcases hstep1 with ⟨m, v, hv0, hvm, hv_mono, hv_sum⟩
    rcases hvm.eq_or_lt with hma | hma
    · exact hv_sum.trans (sum_edist_le_pointwiseVariation F hv0 hma hv_mono)
    · let w : ℕ → ℝ := fun i ↦ if i ≤ m then v i else a
      have hw_mono : StrictMonoOn w (Iic (m + 1)) := fun i hi j hj hij ↦ by
        rw [mem_Iic] at hi hj
        by_cases hjm : j ≤ m
        · simpa [w, hij.le.trans hjm, hjm] using
            hv_mono (mem_Iic.mpr (hij.le.trans hjm)) (mem_Iic.mpr hjm) hij
        · have him : i ≤ m := by omega
          simp only [w, him, hjm, ↓reduceIte]
          exact (hv_mono.monotoneOn (mem_Iic.mpr him) (mem_Iic.mpr le_rfl) him).trans_lt hma
      refine hv_sum.trans ((le_trans ?_
        (sum_edist_le_pointwiseVariation F (by simp [w, hv0]) (by simp [w]) hw_mono)))
      rw [Finset.sum_range_succ]
      refine (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)).trans le_self_add
      rw [Finset.mem_range] at hi; simp [w, hi, hi.le]

/-- Pointwise total variation `a ↦ T_F(a)` is monotone on `[0, ∞)` (and all of `ℝ`). -/
theorem pointwiseVariation_mono (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    pointwiseVariation F a ≤ pointwiseVariation F b := by
  rw [pointwiseVariation_eq_eVariationOn_Icc F a, pointwiseVariation_eq_eVariationOn_Icc F b]
  exact eVariationOn.mono F (Icc_subset_Icc_right hab)

private theorem eVariationOn_halfLineConstExtend_Iic_zero (F : ℝ → ℝ) :
    eVariationOn (halfLineConstExtend F) (Iic 0) = 0 := by
  have hval : ∀ x ≤ (0 : ℝ), halfLineConstExtend F x = F 0 := fun x hx ↦
    hx.lt_or_eq.elim (halfLineConstExtend_of_neg F)
      (fun h ↦ by subst h; exact halfLineConstExtend_of_nonneg F le_rfl)
  rw [eVariationOn.eq_zero_iff]; intro x hx y hy; simp [hval x hx, hval y hy]

private theorem eVariationOn_halfLineConstExtend_univ (F : ℝ → ℝ) :
    eVariationOn (halfLineConstExtend F) univ =
      ⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a := by
  rw [← Iic_union_Ici (a := (0 : ℝ)),
    eVariationOn.union (halfLineConstExtend F) isGreatest_Iic isLeast_Ici,
    eVariationOn_halfLineConstExtend_Iic_zero, zero_add,
    eVariationOn.eq_of_eqOn (f := halfLineConstExtend F) (f' := F)
      fun _ hx ↦ halfLineConstExtend_of_nonneg F hx]
  refine le_antisymm ?_ (iSup₂_le fun a _ ↦
    (pointwiseVariation_eq_eVariationOn_Icc F a).trans_le (eVariationOn.mono F Icc_subset_Ici_self))
  rw [eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hsum : (∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))) ≤
      pointwiseVariation F (max (u n) 1) := by
    rw [pointwiseVariation_eq_eVariationOn_Icc]
    exact eVariationOn.sum_le_of_monotoneOn_Iic (hu_mono.monotoneOn _) fun i hi ↦
      ⟨hu_mem i, (hu_mono hi).trans (le_max_left _ _)⟩
  exact hsum.trans (le_biSup (pointwiseVariation F) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

/-- Extension `halfLineConstExtend F` has bounded variation on `ℝ` if and only if `F` has bounded
variation on `[0, ∞)`. -/
theorem boundedVariationOn_halfLineConstExtend_iff {F : ℝ → ℝ} :
    BoundedVariationOn (halfLineConstExtend F) univ ↔ IsBoundedVariationHalfLine F := by
  rw [BoundedVariationOn, eVariationOn_halfLineConstExtend_univ, isBoundedVariationHalfLine_iff,
    lt_top_iff_ne_top]

/-! ### 2. Folland Theorem 3.29 and properties of the Stieltjes measure `μ_F` -/

private theorem continuousWithinAt_halfLineConstExtend_Ici {F : ℝ → ℝ}
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) (x : ℝ) :
    ContinuousWithinAt (halfLineConstExtend F) (Ici x) x := by
  by_cases hx : 0 ≤ x
  · exact (hF_rc x hx).congr (fun _ hy ↦ halfLineConstExtend_of_nonneg F (hx.trans hy))
      (halfLineConstExtend_of_nonneg F hx)
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_
      (halfLineConstExtend_of_neg F (not_le.mp hx))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.mp hx))] with _ hy
    exact halfLineConstExtend_of_neg F hy

/-- Right-continuity of `halfLineConstExtend F` on all of `ℝ`. -/
theorem rightLim_halfLineConstExtend {F : ℝ → ℝ}
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) (x : ℝ) :
    Function.rightLim (halfLineConstExtend F) x = halfLineConstExtend F x :=
  (continuousWithinAt_halfLineConstExtend_Ici hF_rc x).rightLim_eq

/-- Left limit of `halfLineConstExtend F` on `(-∞, 0]` equals `F 0`. -/
theorem leftLim_halfLineConstExtend_of_nonpos (F : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    Function.leftLim (halfLineConstExtend F) x = F 0 :=
  leftLim_eq_of_tendsto <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with _ hy
    exact (halfLineConstExtend_of_neg F (hy.trans_le hx)).symm

/-- Left limit of `halfLineConstExtend F` at any `x > 0` agrees with `Function.leftLim F x`. -/
theorem leftLim_halfLineConstExtend_of_pos {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F) {x : ℝ} (hx : 0 < x) :
    Function.leftLim (halfLineConstExtend F) x = Function.leftLim F x := by
  have hbv := boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv
  refine (leftLim_eq_of_tendsto <| (hbv.tendsto_leftLim x).congr' ?_).symm
  filter_upwards [Ioo_mem_nhdsLT hx] with _ hy
  exact halfLineConstExtend_of_nonneg F hy.1.le

/-- The Stieltjes measure `μ_F` assigns mass `F b - F a` to `(a, b]` for `0 ≤ a ≤ b`. -/
theorem halfLineStieltjesMeasure_Ioc {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    halfLineStieltjesMeasure F (Ioc a b) = F b - F a := by
  have hbv := boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv
  rw [halfLineStieltjesMeasure_of_bv hbv, hbv.vectorMeasure_Ioc hab,
    rightLim_halfLineConstExtend hF_rc b, rightLim_halfLineConstExtend hF_rc a,
    halfLineConstExtend_of_nonneg F (ha.trans hab), halfLineConstExtend_of_nonneg F ha]

private theorem halfLineStieltjesMeasure_singleton_of_pos {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) {b : ℝ} (hb : 0 < b) :
    halfLineStieltjesMeasure F {b} = F b - Function.leftLim F b := by
  have hbv := boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv
  rw [halfLineStieltjesMeasure_of_bv hbv, hbv.vectorMeasure_singleton,
    rightLim_halfLineConstExtend hF_rc b, halfLineConstExtend_of_nonneg F hb.le,
    leftLim_halfLineConstExtend_of_pos hF_bv hb]

/-- Total variation `|μ_F|` vanishes on `(-∞, 0]`, so `μ_F` is supported strictly on `(0, ∞)`. -/
theorem variation_halfLineStieltjesMeasure_Iic_zero {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) :
    (halfLineStieltjesMeasure F).variation (Iic 0) = 0 := by
  have hbv := boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv
  rw [halfLineStieltjesMeasure_of_bv hbv, ← nonpos_iff_eq_zero]
  refine (hbv.variation_vectorMeasure_Iic_le (a := 0)).trans ?_
  have hvar : eVariationOn (halfLineConstExtend F) (Iio 0) = 0 :=
    le_antisymm ((eVariationOn.mono _ Iio_subset_Iic_self).trans_eq
      (eVariationOn_halfLineConstExtend_Iic_zero F)) zero_le
  rw [hvar, rightLim_halfLineConstExtend hF_rc 0, halfLineConstExtend_of_nonneg F le_rfl,
    leftLim_halfLineConstExtend_of_nonpos F le_rfl, sub_self, eNorm_zero, add_zero]

/-- Total variation `|μ_F|` on `(0, a]` equals `T_F(a)` for every `a`. -/
theorem variation_halfLineStieltjesMeasure_Ioc {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) {a : ℝ} :
    (halfLineStieltjesMeasure F).variation (Ioc 0 a) = pointwiseVariation F a := by
  have hbv := boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv
  rw [halfLineStieltjesMeasure_of_bv hbv, hbv.variation_vectorMeasure_Ioc,
    funext (rightLim_halfLineConstExtend hF_rc),
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
      (continuousWithinAt_halfLineConstExtend_Ici hF_rc 0),
    eVariationOn.eq_of_eqOn (s := Icc 0 a) (fun _ hx ↦ halfLineConstExtend_of_nonneg F hx.1),
    pointwiseVariation_eq_eVariationOn_Icc F a]

/-- Total variation `|μ_F|` on `(0, ∞)` equals `sup_{a > 0} T_F(a)`. -/
theorem variation_halfLineStieltjesMeasure_Ioi_zero {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) :
    (halfLineStieltjesMeasure F).variation (Ioi 0) =
      ⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a := by
  refine le_antisymm ?_ (iSup₂_le fun a _ ↦
    (variation_halfLineStieltjesMeasure_Ioc hF_bv hF_rc (a := a)).symm.trans_le
      (measure_mono Ioc_subset_Ioi_self))
  nth_rw 1 [iUnion_Ioc_zero_nat]
  rw [mono_Ioc_zero_nat.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [variation_halfLineStieltjesMeasure_Ioc hF_bv hF_rc]
  exact le_biSup (pointwiseVariation F) (by positivity : (0 : ℝ) < (n : ℝ) + 1)

/-- Total variation `|μ_F|` on `ℝ` coincides with its value on `(0, ∞)` and equals
`sup_{a > 0} T_F(a)`. -/
theorem variation_halfLineStieltjesMeasure_univ {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a) :
    (halfLineStieltjesMeasure F).variation univ =
      ⨆ a ∈ Ioi (0 : ℝ), pointwiseVariation F a := by
  rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union disjoint_Iic_Ioi_zero measurableSet_Ioi,
    variation_halfLineStieltjesMeasure_Iic_zero hF_bv hF_rc, zero_add,
    variation_halfLineStieltjesMeasure_Ioi_zero hF_bv hF_rc]

private theorem signedMeasure_eq_zero_of_subset_variation_zero {ν : MeasureTheory.SignedMeasure ℝ}
    {s t : Set ℝ} (hs : ν.variation s = 0) (hts : t ⊆ s) : ν t = 0 := by
  rw [← eNorm_eq_zero, ← nonpos_iff_eq_zero]
  exact (ν.eNorm_measure_le_variation t).trans ((measure_mono hts).trans_eq hs)

/-- Uniqueness in Folland Theorem 3.29: `halfLineStieltjesMeasure F` is the unique Borel signed
measure on `ℝ` supported on `(0, ∞)` assigning `F b - F a` to `(a, b]` for all `0 ≤ a < b`. -/
theorem eq_halfLineStieltjesMeasure_of_Ioc {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a)
    {ν : MeasureTheory.SignedMeasure ℝ} (hν_zero : ν.variation (Iic 0) = 0)
    (hν_Ioc : ∀ a b, 0 ≤ a → a < b → ν (Ioc a b) = F b - F a) :
    ν = halfLineStieltjesMeasure F := by
  let μ := halfLineStieltjesMeasure F
  have hμ_zero : μ.variation (Iic 0) = 0 :=
    variation_halfLineStieltjesMeasure_Iic_zero hF_bv hF_rc
  have hIoc_all : ∀ l u : ℝ, l < u → ν (Ioc l u) = μ (Ioc l u) := fun l u hlu ↦ by
    by_cases hl : 0 ≤ l
    · rw [hν_Ioc l u hl hlu, halfLineStieltjesMeasure_Ioc hF_bv hF_rc hl hlu.le]
    · by_cases hu : u ≤ 0
      · rw [signedMeasure_eq_zero_of_subset_variation_zero hν_zero
            (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu)),
          signedMeasure_eq_zero_of_subset_variation_zero hμ_zero
            (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu))]
      · have hdisj : Disjoint (Ioc l 0) (Ioc 0 u) :=
          disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
        rw [← Ioc_union_Ioc_eq_Ioc (not_le.mp hl).le (not_le.mp hu).le,
          ν.of_union hdisj measurableSet_Ioc measurableSet_Ioc,
          μ.of_union hdisj measurableSet_Ioc measurableSet_Ioc,
          signedMeasure_eq_zero_of_subset_variation_zero hν_zero Ioc_subset_Iic_self,
          signedMeasure_eq_zero_of_subset_variation_zero hμ_zero Ioc_subset_Iic_self,
          zero_add, zero_add, hν_Ioc 0 u le_rfl (not_le.mp hu),
          halfLineStieltjesMeasure_Ioc hF_bv hF_rc le_rfl (not_le.mp hu).le]
  refine VectorMeasure.ext_of_generateFrom {S : Set ℝ | ∃ l u : ℝ, l < u ∧ Ioc l u = S}
    (by rintro _ ⟨l, u, hlu, rfl⟩; exact hIoc_all l u hlu)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)) (isPiSystem_Ioc id id) ?_
  have hIoi : ν (Ioi 0) = μ (Ioi 0) := by
    rw [iUnion_Ioc_zero_nat]
    refine tendsto_nhds_unique
      (ν.tendsto_vectorMeasure_iUnion_atTop_nat mono_Ioc_zero_nat fun _ ↦ measurableSet_Ioc) ?_
    rw [show (fun n : ℕ ↦ ν (Ioc 0 ((n : ℝ) + 1))) = fun n : ℕ ↦ μ (Ioc 0 ((n : ℝ) + 1)) from
      funext fun n ↦ hIoc_all 0 ((n : ℝ) + 1) (by positivity)]
    exact μ.tendsto_vectorMeasure_iUnion_atTop_nat mono_Ioc_zero_nat fun _ ↦ measurableSet_Ioc
  rw [← Iic_union_Ioi (a := (0 : ℝ)), ν.of_union disjoint_Iic_Ioi_zero measurableSet_Iic
      measurableSet_Ioi, μ.of_union disjoint_Iic_Ioi_zero measurableSet_Iic measurableSet_Ioi,
    signedMeasure_eq_zero_of_subset_variation_zero hν_zero Subset.rfl,
    signedMeasure_eq_zero_of_subset_variation_zero hμ_zero Subset.rfl, hIoi]

/-! ### 3. Folland Theorem 3.36: Stieltjes integration by parts `(3.1)` -/

private theorem measurable_halfLineConstExtend_of_bv {F : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F) : Measurable (halfLineConstExtend F) := by
  obtain ⟨p, q, hp, hq, heq⟩ :=
    (boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv).locallyBoundedVariationOn
      |>.exists_monotoneOn_sub_monotoneOn
  rw [heq]
  exact (monotoneOn_univ.mp hp).measurable.sub (monotoneOn_univ.mp hq).measurable

private theorem norm_halfLineConstExtend_le {F : ℝ → ℝ} (hF_bv : IsBoundedVariationHalfLine F)
    (x : ℝ) :
    ‖halfLineConstExtend F x‖ ≤
      |F 0| + (eVariationOn (halfLineConstExtend F) univ).toReal := by
  have hdist := (boundedVariationOn_halfLineConstExtend_iff.mpr hF_bv).dist_le
    (mem_univ x) (mem_univ (0 : ℝ))
  rw [Real.dist_eq, halfLineConstExtend_of_nonneg F le_rfl] at hdist
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (halfLineConstExtend F x) (F 0)]

private theorem lsmul_real_flip :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x

private theorem integrableOn_of_continuous_Ioc {F G : ℝ → ℝ} (hG : Continuous G) (a b : ℝ) :
    (halfLineStieltjesMeasure F).IntegrableOn G (Ioc a b) := by
  let μ₀ := halfLineStieltjesMeasure F
  have : IsFiniteMeasure μ₀.variation := isFiniteMeasure_variation_halfLineStieltjesMeasure F
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hG.continuousOn
  change Integrable G (μ₀.restrict (Ioc a b)).variation
  rw [μ₀.variation_restrict measurableSet_Ioc]
  refine Integrable.of_bound hG.aestronglyMeasurable (max C 0) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun s hs ↦
    (hC s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)

/-- Folland Theorem 3.36 on the half-open interval `(a, b]`: for right-continuous `F` of bounded
variation on `[0, ∞)` and `G ∈ C¹(ℝ)`, `0 ≤ a < b`,
`∫_{(a, b]} G(s) dμ_F(s) = G(b) F(b) - G(a) F(a) - ∫_a^b G'(s) F(s) ds`. -/
theorem integral_Ioc_halfLineStieltjesMeasure_ibp {F G : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a)
    (hG : ContDiff ℝ 1 G) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ᵛ s, Set.indicator (Ioc a b) G s ∂•(halfLineStieltjesMeasure F) =
      G b * F b - G a * F a - ∫ s in a..b, deriv G s * F s := by
  let μ₀ := halfLineStieltjesMeasure F
  have : IsFiniteMeasure μ₀.variation := isFiniteMeasure_variation_halfLineStieltjesMeasure F
  let μ := μ₀.restrict (Ioc a b)
  have hμ_var : μ.variation = μ₀.variation.restrict (Ioc a b) :=
    μ₀.variation_restrict measurableSet_Ioc
  have : IsFiniteMeasure μ.variation := by rw [hμ_var]; infer_instance
  let leb : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure leb :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let ν : MeasureTheory.SignedMeasure ℝ := leb.toSignedMeasure
  have hν_var : ν.variation = leb := Measure.variation_toSignedMeasure
  have : IsFiniteMeasure ν.variation := by rw [hν_var]; infer_instance
  let K : ℝ → ℝ → ℝ := fun s u ↦
    Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ∈ Ioc a b} (fun p ↦ deriv G p.2) (s, u)
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv le_rfl
  obtain ⟨M_G, hM_G⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hG'_cont.continuousOn
  have hK_int : Integrable (Function.uncurry K) (μ.variation.prod ν.variation) := by
    refine Integrable.of_bound (((hG'_cont.comp continuous_snd).stronglyMeasurable).indicator
      ((isClosed_le continuous_fst continuous_snd).measurableSet.inter
        (measurable_snd measurableSet_Ioc))).aestronglyMeasurable
      (max M_G 0) (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry, K, indicator]
    split_ifs with hp
    · exact (hM_G p.2 (Ioc_subset_Icc_self hp.2)).trans (le_max_left _ _)
    · simp
  have hfub := VectorMeasure.integral_integral_smul_swap (μ := μ) (ν := ν)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hK_int
  rw [lsmul_real_flip] at hfub
  have hν_int : ∀ g : ℝ → ℝ, ∫ᵛ u, g u ∂•ν = ∫ u in Ioc a b, g u := fun g ↦ by
    change ∫ᵛ u, g u ∂[ContinuousLinearMap.lsmul ℝ ℝ; leb.toSignedMeasure] = _
    rw [← lsmul_real_flip]; exact VectorMeasure.integral_toSignedMeasure
  have hlhs_inner : ∀ᵐ s ∂μ.variation, (∫ᵛ u, K s u ∂•ν) = G b - G s := by
    rw [hμ_var, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [hν_int, setIntegral_congr_fun measurableSet_Ioc
        (fun _ hu ↦ by simp [K, indicator, hu.1, hu.2] :
          EqOn (K s) (Set.indicator (Ici s) (deriv G)) (Ioc a b)),
      setIntegral_indicator measurableSet_Ici,
      show Ioc a b ∩ Ici s = Icc s b from ext fun _ ↦
        ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩⟩,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ ↦ (hG.differentiable one_ne_zero).differentiableAt)
        (hG'_cont.intervalIntegrable _ _)]
  have hlhs : (∫ᵛ s, (∫ᵛ u, K s u ∂•ν) ∂•μ) =
      G b * (F b - F a) - ∫ᵛ s, Set.indicator (Ioc a b) G s ∂•μ₀ := by
    rw [VectorMeasure.integral_congr_ae hlhs_inner,
      VectorMeasure.integral_fun_sub (integrable_const (G b))
        (integrableOn_of_continuous_Ioc hG.continuous a b),
      VectorMeasure.integral_const, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      μ₀.restrict_apply measurableSet_Ioc MeasurableSet.univ, univ_inter,
      halfLineStieltjesMeasure_Ioc hF_bv hF_rc ha hab.le,
      VectorMeasure.integral_indicator measurableSet_Ioc]
  have hrhs_inner : ∀ᵐ u ∂ν.variation, (∫ᵛ s, K s u ∂•μ) = deriv G u * (F u - F a) := by
    rw [hν_var, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [show (fun s ↦ K s u) = Set.indicator (Iic u) (fun _ ↦ deriv G u) from
        funext fun s ↦ by simp [K, indicator, hu.1, hu.2],
      VectorMeasure.integral_indicator_const _ measurableSet_Iic,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      μ₀.restrict_apply measurableSet_Ioc measurableSet_Iic,
      show Iic u ∩ Ioc a b = Ioc a u from ext fun _ ↦
        ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩,
      halfLineStieltjesMeasure_Ioc hF_bv hF_rc ha hu.1.le]
  have hGF_int : IntegrableOn (fun u ↦ deriv G u * F u) (Ioc a b) volume := by
    have hF_meas : AEStronglyMeasurable F leb :=
      (measurable_halfLineConstExtend_of_bv hF_bv).aestronglyMeasurable.congr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hu
        exact halfLineConstExtend_of_nonneg F (ha.trans hu.1.le)
    refine Integrable.of_bound (hG'_cont.aestronglyMeasurable.mul hF_meas)
      (max M_G 0 * (|F 0| + (eVariationOn (halfLineConstExtend F) univ).toReal)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, ← halfLineConstExtend_of_nonneg F (ha.trans hu.1.le)]
    exact mul_le_mul ((hM_G u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
      (norm_halfLineConstExtend_le hF_bv u) (abs_nonneg _) (le_max_right _ _)
  have hrhs : (∫ᵛ u, (∫ᵛ s, K s u ∂•μ) ∂•ν) =
      (∫ s in a..b, deriv G s * F s) - (G b - G a) * F a := by
    rw [VectorMeasure.integral_congr_ae hrhs_inner, hν_int,
      show (fun u ↦ deriv G u * (F u - F a)) = fun u ↦ deriv G u * F u - deriv G u * F a from
        funext fun _ ↦ mul_sub _ _ _,
      integral_sub hGF_int (hG'_cont.integrableOn_Ioc.mul_const (F a)),
      ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ ↦ (hG.differentiable one_ne_zero).differentiableAt)
        (hG'_cont.intervalIntegrable _ _)]
  rw [hlhs, hrhs] at hfub; linarith

/-- Folland Theorem 3.36 on the open interval `(a, b)` (`(3.1)`): for right-continuous `F` of
bounded variation on `[0, ∞)` and `G ∈ C¹(ℝ)`, `0 ≤ a < b`,
`∫_{(a, b)} G(s) dμ_F(s) = G(b) F(b-) - G(a) F(a) - ∫_a^b G'(s) F(s) ds`. -/
theorem integral_Ioo_halfLineStieltjesMeasure_ibp {F G : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a)
    (hG : ContDiff ℝ 1 G) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ᵛ s, Set.indicator (Ioo a b) G s ∂•(halfLineStieltjesMeasure F) =
      G b * Function.leftLim F b - G a * F a - ∫ s in a..b, deriv G s * F s := by
  have hG_on := integrableOn_of_continuous_Ioc (F := F) hG.continuous a b
  have hsplit : (∫ᵛ s, Set.indicator (Ioc a b) G s ∂•halfLineStieltjesMeasure F) =
      (∫ᵛ s, Set.indicator (Ioo a b) G s ∂•halfLineStieltjesMeasure F) +
        G b * (F b - Function.leftLim F b) := by
    rw [VectorMeasure.integral_indicator measurableSet_Ioc,
      VectorMeasure.integral_indicator measurableSet_Ioo, ← Ioo_union_right hab,
      VectorMeasure.setIntegral_union
        (disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl : Disjoint (Ioo a b) {b})
        measurableSet_Ioo (measurableSet_singleton b)
        (hG_on.mono measurableSet_Ioc Ioo_subset_Ioc_self)
        (hG_on.mono measurableSet_Ioc (singleton_subset_iff.mpr ⟨hab, le_rfl⟩)),
      VectorMeasure.integral_singleton, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      halfLineStieltjesMeasure_singleton_of_pos hF_bv hF_rc (ha.trans_lt hab)]
  linarith [integral_Ioc_halfLineStieltjesMeasure_ibp hF_bv hF_rc hG ha hab]

/-! ### 4. Remark 3.3, asymptotic vanishing of `τ`, and half-line trigonometric IBP -/

/-- Remark 3.3: when `m > 0` and `b ∈ L^∞(0, ∞)`, every algebraic moment `a ↦ aⁿ χ(a)` is
integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_fertilityKernel {m : ℝ} {b : ℝ → ℝ}
    (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure) (n : ℕ) :
    IntegrableOn (fun a ↦ a ^ n * fertilityKernel m b a) (Ioi 0) volume := by
  let c : ℝ := m / 2
  have hc : 0 < c := half_pos hm
  have htend : Tendsto (fun a : ℝ ↦ (c * a) ^ n * Real.exp (-(c * a))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hc)
  have hbigO : (fun a : ℝ ↦ a ^ n) =O[atTop] (fun a : ℝ ↦ Real.exp (c * a)) := by
    refine Asymptotics.IsBigO.of_bound ((c ^ n)⁻¹) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ), (tendsto_order.mp htend).2 1 zero_lt_one] with a ha hlt
    have hpow : c ^ n * a ^ n ≤ Real.exp (c * a) := by
      simpa [mul_pow, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (c * a)).ne'] using
        mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos (c * a)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha n),
      abs_of_pos (Real.exp_pos _)]
    exact (le_inv_mul_iff₀ (pow_pos hc n)).mpr hpow
  have hexp_int : IntegrableOn (fun a : ℝ ↦ Real.exp (-m * a) * a ^ n) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_of_isBigO_exp
      ((continuous_pow n).continuousOn.locallyIntegrableOn measurableSet_Ici) hbigO
      (by dsimp [c]; linarith)).mono_set Ioi_subset_Ici_self
  have hmul : Integrable (fun a ↦ b a * (Real.exp (-m * a) * a ^ n)) halfLineMeasure :=
    MemLp.integrable_mul hb (memLp_one_iff_integrable.mpr hexp_int)
  exact hmul.congr (Filter.Eventually.of_forall fun _ ↦ by simp only [fertilityKernel_apply]; ring)

/-- Under Assumption 3.2, the age-weighted kernel `τ(a) = a χ(a)` vanishes as `a → ∞`. -/
theorem tendsto_ageWeightedKernel_atTop_zero {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b) :
    Tendsto (ageWeightedKernel m b) atTop (𝓝 0) := by
  let τ := ageWeightedKernel m b
  let L : ℝ := limUnder atTop (halfLineConstExtend τ)
  have hlim : Tendsto τ atTop (𝓝 L) :=
    (boundedVariationOn_halfLineConstExtend_iff.mpr hreg.bv_ageWeighted).tendsto_atTop_limUnder
      |>.congr' <| by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with _ ha; exact halfLineConstExtend_of_nonneg τ ha
  suffices hL : L = 0 from hL ▸ hlim
  by_contra hL
  have hLpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim.abs).1 (|L| / 2) (half_lt_self (abs_pos.mpr hL)))
  let R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrpow_int : IntegrableOn (fun a : ℝ ↦ (|L| / 2) * a ^ (-1 : ℝ)) (Ioi R) volume := by
    refine (hreg.integrable_kernel.mono_set (Ioi_subset_Ioi hR.le)).norm.mono'
      (((continuousOn_id.rpow_const fun _ ha ↦ Or.inl (hR.trans ha).ne').const_smul
        (|L| / 2)).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun a ha ↦ ?_
    have ha_pos : 0 < a := hR.trans ha
    have hτa : |L| / 2 ≤ a * |fertilityKernel m b a| := by
      simpa [τ, ageWeightedKernel_def, abs_mul, abs_of_pos ha_pos] using
        (hM a ((le_max_left M 1).trans ha.le)).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one,
      abs_of_nonneg (mul_nonneg hLpos.le (inv_nonneg.mpr ha_pos.le))]
    exact (mul_inv_le_iff₀ ha_pos).mpr (by linarith)
  have hinv_int : IntegrableOn (fun a : ℝ ↦ a ^ (-1 : ℝ)) (Ioi R) volume :=
    (hrpow_int.const_mul (|L| / 2)⁻¹).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul])
  linarith [(integrableOn_Ioi_rpow_iff hR).mp hinv_int]

private theorem tendsto_integral_indicator_Ioc_halfLine {F f : ℝ → ℝ}
    (hF_bv : IsBoundedVariationHalfLine F)
    (hF_rc : ∀ a ≥ 0, ContinuousWithinAt F (Ici a) a)
    (hf_cont : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ l, ‖f l‖ ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ᵛ l, Set.indicator (Ioc 0 ((n : ℝ) + 1)) f l ∂•halfLineStieltjesMeasure F)
      atTop (𝓝 (∫ᵛ l, f l ∂•halfLineStieltjesMeasure F)) := by
  let μ := halfLineStieltjesMeasure F
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation_halfLineStieltjesMeasure F
  have hf_int : μ.Integrable f :=
    Integrable.of_bound hf_cont.aestronglyMeasurable C (Filter.Eventually.of_forall hf_bdd)
  have hIoi_eq : (∫ᵛ l, f l ∂•μ) = ∫ᵛ l, Set.indicator (Ioi 0) f l ∂•μ := by
    rw [← VectorMeasure.setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      VectorMeasure.setIntegral_union disjoint_Iic_Ioi_zero measurableSet_Iic measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn,
      VectorMeasure.setIntegral_of_variation_apply_eq_zero f
        (variation_halfLineStieltjesMeasure_Iic_zero hF_bv hF_rc),
      zero_add, ← VectorMeasure.integral_indicator measurableSet_Ioi]
  rw [hIoi_eq]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun _ ↦
      (hf_cont.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable)
    ⟨C, Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun l ↦ by
      simp only [indicator]; split_ifs; exacts [hf_bdd l, by rwa [norm_zero]]⟩
    (Filter.Eventually.of_forall fun l ↦ ?_)
  by_cases hl : 0 < l
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt l
    filter_upwards [Ici_mem_atTop N] with n hn
    have hmem : l ∈ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
      ⟨hl, hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)⟩
    simp [indicator, hl, hmem]
  · simp [indicator, hl]

private theorem integral_stieltjes_ageWeighted_eq_neg_integral {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b)
    (hτ_int : IntegrableOn (ageWeightedKernel m b) (Ioi 0) volume)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hG_bdd : ∀ x, |G x| ≤ 1) (hG'_bdd : ∀ x, |deriv G x| ≤ 1) :
    ∫ᵛ l, G l ∂•(halfLineStieltjesMeasure (ageWeightedKernel m b)) =
      -∫ l in Ioi (0 : ℝ), deriv G l * ageWeightedKernel m b l := by
  let τ := ageWeightedKernel m b
  have htend_lhs := tendsto_integral_indicator_Ioc_halfLine hreg.bv_ageWeighted
    hreg.rightContinuous_ageWeighted hG.continuous zero_le_one
    (fun l ↦ by simpa [Real.norm_eq_abs] using hG_bdd l)
  have hG'τ_int : IntegrableOn (fun l ↦ deriv G l * τ l) (Ioi 0) volume :=
    hτ_int.norm.mono'
      ((hG.continuous_deriv le_rfl).aestronglyMeasurable.mul hτ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun l ↦ by
        simpa only [Real.norm_eq_abs, abs_mul] using
          mul_le_of_le_one_left (abs_nonneg _) (hG'_bdd l))
  have htend_M : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_bdry : Tendsto (fun n : ℕ ↦ G ((n : ℝ) + 1) * τ ((n : ℝ) + 1)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ ↦ by
      simpa only [Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_left (abs_nonneg _) (hG_bdd _))
      (by simpa only [Function.comp_apply, Real.norm_eq_abs, norm_zero] using
        ((tendsto_ageWeightedKernel_atTop_zero hreg).comp htend_M).norm)
  have htend_rhs : Tendsto
      (fun n : ℕ ↦ ∫ᵛ l, Set.indicator (Ioc 0 ((n : ℝ) + 1)) G l ∂•halfLineStieltjesMeasure τ)
      atTop (𝓝 (-∫ l in Ioi (0 : ℝ), deriv G l * τ l)) := by
    have heq : (fun n : ℕ ↦
          ∫ᵛ l, Set.indicator (Ioc 0 ((n : ℝ) + 1)) G l ∂•halfLineStieltjesMeasure τ) =
        fun n : ℕ ↦ G ((n : ℝ) + 1) * τ ((n : ℝ) + 1) -
          ∫ l in (0 : ℝ)..((n : ℝ) + 1), deriv G l * τ l := funext fun n ↦ by
      rw [integral_Ioc_halfLineStieltjesMeasure_ibp hreg.bv_ageWeighted
        hreg.rightContinuous_ageWeighted hG le_rfl (by positivity)]
      simp [τ]
    rw [heq,
      show (-∫ l in Ioi (0 : ℝ), deriv G l * τ l) = 0 - ∫ l in Ioi (0 : ℝ), deriv G l * τ l by ring]
    exact htend_bdry.sub (intervalIntegral_tendsto_integral_Ioi 0 hG'τ_int htend_M)
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Half-line Stieltjes integration by parts for `cos`:
`∫_0^∞ cos l dμ_τ(l) = ∫_0^∞ τ(l) sin l dl`. -/
theorem integral_cos_stieltjesMeasure_ageWeightedKernel {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b)
    (hτ_int : IntegrableOn (ageWeightedKernel m b) (Ioi 0) volume) :
    ∫ᵛ l, Real.cos l ∂•(halfLineStieltjesMeasure (ageWeightedKernel m b)) =
      ∫ l in Ioi (0 : ℝ), ageWeightedKernel m b l * Real.sin l := by
  rw [integral_stieltjes_ageWeighted_eq_neg_integral hreg hτ_int
    Real.contDiff_cos Real.abs_cos_le_one
    (fun x ↦ by rw [Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one x)]
  simp only [Real.deriv_cos, neg_mul, integral_neg, neg_neg]
  congr 1 with l; ring

/-- Half-line Stieltjes integration by parts for `sin`:
`∫_0^∞ sin l dμ_τ(l) = -∫_0^∞ τ(l) cos l dl`. -/
theorem integral_sin_stieltjesMeasure_ageWeightedKernel {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b)
    (hτ_int : IntegrableOn (ageWeightedKernel m b) (Ioi 0) volume) :
    ∫ᵛ l, Real.sin l ∂•(halfLineStieltjesMeasure (ageWeightedKernel m b)) =
      -∫ l in Ioi (0 : ℝ), ageWeightedKernel m b l * Real.cos l := by
  rw [integral_stieltjes_ageWeighted_eq_neg_integral hreg hτ_int
    Real.contDiff_sin Real.abs_sin_le_one
    (fun x ↦ by rw [Real.deriv_sin]; exact Real.abs_cos_le_one x)]
  simp only [Real.deriv_sin]
  congr 2 with l; ring

/-! ### 5. Continuity and repaired Lemma 4.2 for `G` and `L_ω` -/

private theorem norm_stieltjesDelayCLM_le (m : ℝ) (b : ℝ → ℝ) (ω : ℝ) (x : PeriodicCont) :
    ‖stieltjesDelayCLM m b ω x‖ ≤
      (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        (halfLineStieltjesMeasure (ageWeightedKernel m b)).variation.real univ) * ‖x‖ := by
  let μ := halfLineStieltjesMeasure (ageWeightedKernel m b)
  have : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_variation_halfLineStieltjesMeasure (ageWeightedKernel m b)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro θ
  rw [stieltjesDelayCLM_apply]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      (f := fun l ↦ x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) (C := ‖x‖)
      (Filter.Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x _)

private theorem continuous_addCircle_mk :
    Continuous (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi))) :=
  QuotientAddGroup.continuous_mk

private theorem continuous_shift_eval :
    Continuous (fun p : ((ℝ × PeriodicCont) × AddCircle (2 * Real.pi)) × ℝ ↦
      p.1.1.2 (p.1.2 - ((p.1.1.1 * p.2 : ℝ) : AddCircle (2 * Real.pi)))) :=
  continuous_eval.comp <|
    (continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk <|
      (continuous_snd.comp continuous_fst).sub <|
        continuous_addCircle_mk.comp
          ((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul continuous_snd)

private theorem eventually_norm_le_add_one (ω₀ : ℝ) (x₀ : PeriodicCont)
    (θ₀ : AddCircle (2 * Real.pi)) :
    ∀ᶠ q : (ℝ × PeriodicCont) × AddCircle (2 * Real.pi) in 𝓝 ((ω₀, x₀), θ₀),
      ‖q.1.2‖ ≤ ‖x₀‖ + 1 := by
  have hball : {q : (ℝ × PeriodicCont) × AddCircle (2 * Real.pi) |
      ‖q.1.2 - x₀‖ < 1} ∈ 𝓝 ((ω₀, x₀), θ₀) :=
    (isOpen_lt ((continuous_snd.comp continuous_fst).sub continuous_const).norm
      continuous_const).mem_nhds (by simp)
  filter_upwards [hball] with q hq
  calc ‖q.1.2‖ = ‖(q.1.2 - x₀) + x₀‖ := by abel_nf
    _ ≤ ‖q.1.2 - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ ≤ ‖x₀‖ + 1 := by linarith [show ‖q.1.2 - x₀‖ < 1 from hq]

/-- Joint continuity of `(ω, x) ↦ L_ω(x) = ∫_0^∞ x(· - ω l) dμ_τ(l)` on `ℝ × C_{2π}(ℝ)`. -/
theorem continuous_stieltjesDelayMap (m : ℝ) (b : ℝ → ℝ) :
    Continuous (fun p : ℝ × PeriodicCont ↦ stieltjesDelayCLM m b p.1 p.2) := by
  let μ := halfLineStieltjesMeasure (ageWeightedKernel m b)
  have : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_variation_halfLineStieltjesMeasure (ageWeightedKernel m b)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heq : Function.uncurry (fun (p : ℝ × PeriodicCont) (θ : AddCircle (2 * Real.pi)) ↦
        stieltjesDelayCLM m b p.1 p.2 θ) =
      fun q : (ℝ × PeriodicCont) × AddCircle (2 * Real.pi) ↦
        ∫ᵛ l, q.1.2 (q.2 - ((q.1.1 * l : ℝ) : AddCircle (2 * Real.pi))) ∂•μ := by
    ext ⟨⟨ω, x⟩, θ⟩; exact stieltjesDelayCLM_apply m b ω x θ
  rw [heq, continuous_iff_continuousAt]
  rintro ⟨⟨ω₀, x₀⟩, θ₀⟩
  refine VectorMeasure.continuousAt_of_dominated (μ := μ) (bound := fun _ ↦ ‖x₀‖ + 1)
    (Filter.Eventually.of_forall fun q ↦
      (q.1.2.continuous.comp (continuous_const.sub
        (continuous_addCircle_mk.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    ((eventually_norm_le_add_one ω₀ x₀ θ₀).mono fun q hq ↦
      Filter.Eventually.of_forall fun _ ↦ (ContinuousMap.norm_coe_le_norm q.1.2 _).trans hq)
    (integrable_const _)
    (Filter.Eventually.of_forall fun _ ↦
      (continuous_shift_eval.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- Joint continuity of the delay-averaging map `G(ω, x)` on `ℝ × C_{2π}(ℝ)`. -/
theorem continuous_delayAvgMap {m : ℝ} {b : ℝ → ℝ} (hreg : IsFertilityRegular m b) :
    Continuous (delayAvgMap m b hreg.integrable_kernel) := by
  let χ := fertilityKernel m b
  have hχ := hreg.integrable_kernel
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heq : Function.uncurry (fun (p : ℝ × PeriodicCont) (θ : AddCircle (2 * Real.pi)) ↦
        delayAvgMap m b hχ p θ) =
      fun q : (ℝ × PeriodicCont) × AddCircle (2 * Real.pi) ↦
        ∫ l in Ioi (0 : ℝ), χ l * q.1.2 (q.2 - ((q.1.1 * l : ℝ) : AddCircle (2 * Real.pi))) := by
    ext ⟨⟨ω, x⟩, θ⟩; rw [Function.uncurry_apply_pair, delayAvgMap_def, delayAvgCLM_apply]
  rw [heq, continuous_iff_continuousAt]
  rintro ⟨⟨ω₀, x₀⟩, θ₀⟩
  refine MeasureTheory.continuousAt_of_dominated (bound := fun l ↦ |χ l| * (‖x₀‖ + 1))
    (Filter.Eventually.of_forall fun q ↦ hχ.aestronglyMeasurable.mul
      (q.1.2.continuous.comp (continuous_const.sub
        (continuous_addCircle_mk.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    ((eventually_norm_le_add_one ω₀ x₀ θ₀).mono fun q hq ↦
      Filter.Eventually.of_forall fun l ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((ContinuousMap.norm_coe_le_norm q.1.2 _).trans hq) (abs_nonneg _))
    (hχ.norm.mul_const _)
    (Filter.Eventually.of_forall fun _ ↦
      (continuous_const.mul
        (continuous_shift_eval.comp (continuous_id.prodMk continuous_const))).continuousAt)

private theorem delayAvgMap_sub_eq_intervalIntegral_c1 {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b) {ω₁ ω₂ : ℝ} (h0 : (0 : ℝ) ∉ uIcc ω₁ ω₂)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg_per : Function.Periodic g (2 * Real.pi)) :
    delayAvgMap m b hreg.integrable_kernel (ω₂, ofPeriodicFun g hg.continuous hg_per) -
      delayAvgMap m b hreg.integrable_kernel (ω₁, ofPeriodicFun g hg.continuous hg_per) =
        ∫ σ in ω₁..ω₂,
          (-σ⁻¹) • stieltjesDelayCLM m b σ (ofPeriodicFun g hg.continuous hg_per) := by
  let x : PeriodicCont := ofPeriodicFun g hg.continuous hg_per
  let χ := fertilityKernel m b; let τ := ageWeightedKernel m b
  let μ := halfLineStieltjesMeasure τ
  have : IsFiniteMeasure μ.variation := isFiniteMeasure_variation_halfLineStieltjesMeasure τ
  have hg_le : ∀ r : ℝ, ‖g r‖ ≤ ‖x‖ := fun r ↦ by
    simpa [x, ofPeriodicFun_coe] using
      ContinuousMap.norm_coe_le_norm x (r : AddCircle (2 * Real.pi))
  have hinv_cont : ContinuousOn (fun σ : ℝ ↦ σ⁻¹) (uIcc ω₁ ω₂) :=
    continuousOn_id.inv₀ fun σ hσ hσ0 ↦ h0 (hσ0 ▸ hσ)
  have hcont_integrand : ContinuousOn
      (fun σ : ℝ ↦ (-σ⁻¹) • stieltjesDelayCLM m b σ x) (uIcc ω₁ ω₂) :=
    ContinuousOn.smul (f := fun σ : ℝ ↦ -σ⁻¹) (g := fun σ : ℝ ↦ stieltjesDelayCLM m b σ x)
      hinv_cont.neg ((continuous_stieltjesDelayMap m b).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have heval := (ContinuousMap.evalCLM ℝ (t : AddCircle (2 * Real.pi))).intervalIntegral_comp_comm
    (hcont_integrand.intervalIntegrable (μ := volume))
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] at heval
  rw [ContinuousMap.sub_apply, ← heval]
  simp only [delayAvgMap_def, delayAvgCLM_coe, ofPeriodicFun_coe]
  obtain ⟨C_inv, hC_inv⟩ := isCompact_uIcc.exists_bound_of_continuousOn hinv_cont
  have hcont_indM : ∀ M : ℝ, Continuous
      (fun σ ↦ ∫ᵛ l, Set.indicator (Ioc 0 M) (fun l ↦ g (t - σ * l)) l ∂•μ) := fun M ↦
    VectorMeasure.continuous_of_dominated (bound := fun _ ↦ ‖x‖)
      (fun _ ↦ ((hg.continuous.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))
        |>.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        simp only [indicator]; split_ifs; exacts [hg_le _, by rw [norm_zero]; exact norm_nonneg x])
      (integrable_const ‖x‖)
      (Filter.Eventually.of_forall fun l ↦ by
        by_cases hl : l ∈ Ioc 0 M <;> simp only [indicator, hl, ↓reduceIte]
        · exact hg.continuous.comp (continuous_const.sub (continuous_id.mul continuous_const))
        · exact continuous_const)
  have hcutoff : ∀ M : ℝ, 0 < M →
      (∫ l in Ioc 0 M, χ l * (g (t - ω₂ * l) - g (t - ω₁ * l))) =
        (∫ σ in ω₁..ω₂, (-σ⁻¹) *
            (∫ᵛ l, Set.indicator (Ioc 0 M) (fun l ↦ g (t - σ * l)) l ∂•μ)) +
          τ M * ∫ σ in ω₁..ω₂, σ⁻¹ * g (t - σ * M) := fun M hM ↦ by
    have hftc : ∀ l : ℝ, χ l * (g (t - ω₂ * l) - g (t - ω₁ * l)) =
        ∫ σ in ω₁..ω₂, -deriv g (t - σ * l) * τ l := fun l ↦ by
      have hderiv : ∀ σ ∈ uIcc ω₁ ω₂,
          HasDerivAt (fun s ↦ g (t - s * l)) (deriv g (t - σ * l) * (-l)) σ := fun σ _ ↦
        ((hg.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp σ
          (by simpa using (hasDerivAt_const σ t).fun_sub ((hasDerivAt_id σ).mul_const l))
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((hg.continuous_deriv le_rfl).comp
            (continuous_const.sub (continuous_id.mul continuous_const))).mul
            continuous_const |>.intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [τ, χ, ageWeightedKernel_def]; ring
    simp_rw [hftc]
    have hg'_cont : Continuous (fun p : ℝ × ℝ ↦ -deriv g (t - p.1 * p.2)) :=
      ((hg.continuous_deriv le_rfl).comp
        (continuous_const.sub (continuous_fst.mul continuous_snd))).neg
    obtain ⟨B_g, hB_g⟩ := (isCompact_uIcc.prod (isCompact_Icc (a := 0) (b := M)))
      |>.exists_bound_of_continuousOn hg'_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (uIoc ω₁ ω₂)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Ioc 0 M)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hprod_int : Integrable (Function.uncurry fun σ l : ℝ ↦ -deriv g (t - σ * l) * τ l)
        ((volume.restrict (uIoc ω₁ ω₂)).prod (volume.restrict (Ioc 0 M))) := by
      have hτ_meas : AEStronglyMeasurable τ (volume.restrict (Ioc 0 M)) :=
        (measurable_halfLineConstExtend_of_bv hreg.bv_ageWeighted).aestronglyMeasurable.congr <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hl
          exact halfLineConstExtend_of_nonneg τ hl.1.le
      refine Integrable.of_bound (hg'_cont.aestronglyMeasurable.mul hτ_meas.comp_snd)
        (max B_g 0 * (|τ 0| + (eVariationOn (halfLineConstExtend τ) univ).toReal)) ?_
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_Ioc)]
      refine Filter.Eventually.of_forall fun p hp ↦ ?_
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      rw [← halfLineConstExtend_of_nonneg τ hp.2.1.le]
      exact mul_le_mul
        ((hB_g p ⟨uIoc_subset_uIcc hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _))
        (norm_halfLineConstExtend_le hreg.bv_ageWeighted p.2) (abs_nonneg _) (le_max_right _ _)
    rw [← intervalIntegral_integral_swap (μ := volume.restrict (Ioc 0 M)) hprod_int]
    have hstep_ibp : ∀ σ ∈ uIcc ω₁ ω₂,
        (∫ l in Ioc 0 M, -deriv g (t - σ * l) * τ l) =
          (-σ⁻¹) * (∫ᵛ l, Set.indicator (Ioc 0 M) (fun l ↦ g (t - σ * l)) l ∂•μ) +
            τ M * (σ⁻¹ * g (t - σ * M)) := fun σ hσ ↦ by
      have hσ_ne : σ ≠ 0 := fun h ↦ h0 (h ▸ hσ)
      have hG_σ : ContDiff ℝ 1 (fun l ↦ g (t - σ * l)) :=
        hg.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
      have hderiv_Gσ : ∀ l, deriv (fun l ↦ g (t - σ * l)) l = deriv g (t - σ * l) * (-σ) :=
        fun l ↦ (((hg.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp l
          (by simpa using (hasDerivAt_const l t).fun_sub ((hasDerivAt_id l).const_mul σ))).deriv
      have hibp := integral_Ioc_halfLineStieltjesMeasure_ibp hreg.bv_ageWeighted
        hreg.rightContinuous_ageWeighted hG_σ le_rfl hM
      have hτ0 : ageWeightedKernel m b 0 = 0 := by simp [ageWeightedKernel_apply]
      simp only [hderiv_Gσ, hτ0, mul_zero, sub_zero] at hibp
      change (∫ᵛ l, Set.indicator (Ioc 0 M) (fun l ↦ g (t - σ * l)) l ∂•μ) =
        g (t - σ * M) * τ M - ∫ l in (0 : ℝ)..M, deriv g (t - σ * l) * -σ * τ l at hibp
      rw [show (∫ l in (0 : ℝ)..M, deriv g (t - σ * l) * -σ * τ l) =
          σ * ∫ l in Ioc 0 M, -deriv g (t - σ * l) * τ l by
        rw [intervalIntegral.integral_of_le hM.le, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)] at hibp
      have hcancel : (-σ⁻¹) * σ = -1 := by field_simp [hσ_ne]
      linear_combination (norm := ring_nf) -congrArg (fun z ↦ (-σ⁻¹) * z) hibp +
        (∫ l in Ioc 0 M, -deriv g (t - σ * l) * τ l) * hcancel
    have hint1 : IntervalIntegrable
        (fun σ ↦ (-σ⁻¹) * ∫ᵛ l, Set.indicator (Ioc 0 M) (fun l ↦ g (t - σ * l)) l ∂•μ)
        volume ω₁ ω₂ := (hinv_cont.neg.mul (hcont_indM M).continuousOn).intervalIntegrable
    have hint2 : IntervalIntegrable (fun σ ↦ τ M * (σ⁻¹ * g (t - σ * M))) volume ω₁ ω₂ :=
      (continuousOn_const.mul (hinv_cont.mul (hg.continuous.comp
        (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn))
        |>.intervalIntegrable
    rw [intervalIntegral.integral_congr hstep_ibp, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul]
  have hχ_g_int : ∀ ω : ℝ, IntegrableOn (fun l ↦ χ l * g (t - ω * l)) (Ioi 0) volume := fun ω ↦
    (hreg.integrable_kernel.norm.mul_const ‖x‖).mono'
      (hreg.integrable_kernel.aestronglyMeasurable.mul
        (hg.continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun l ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hg_le (t - ω * l)) (abs_nonneg _))
  have htend_M : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_lhs : Tendsto
      (fun n : ℕ ↦ ∫ l in Ioc 0 ((n : ℝ) + 1), χ l * (g (t - ω₂ * l) - g (t - ω₁ * l)))
      atTop (𝓝 ((∫ l in Ioi (0 : ℝ), χ l * g (t - ω₂ * l)) -
        ∫ l in Ioi (0 : ℝ), χ l * g (t - ω₁ * l))) := by
    have hdiff_int : IntegrableOn (fun l ↦ χ l * (g (t - ω₂ * l) - g (t - ω₁ * l)))
        (Ioi 0) volume :=
      ((hχ_g_int ω₂).sub (hχ_g_int ω₁)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [mul_sub])
    rw [show (∫ l in Ioi (0 : ℝ), χ l * g (t - ω₂ * l)) -
        (∫ l in Ioi (0 : ℝ), χ l * g (t - ω₁ * l)) =
          ∫ l in Ioi (0 : ℝ), χ l * (g (t - ω₂ * l) - g (t - ω₁ * l)) by
      simpa [mul_sub] using (integral_sub (hχ_g_int ω₂) (hχ_g_int ω₁)).symm]
    exact (intervalIntegral_tendsto_integral_Ioi 0 hdiff_int htend_M).congr fun _ ↦
      intervalIntegral.integral_of_le (by positivity)
  have htend_rem : Tendsto (fun n : ℕ ↦ τ ((n : ℝ) + 1) *
      ∫ σ in ω₁..ω₂, σ⁻¹ * g (t - σ * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by
      simpa only [Function.comp_apply, norm_zero, zero_mul] using
        (((tendsto_ageWeightedKernel_atTop_zero hreg).comp htend_M).norm).mul_const
          (max C_inv 0 * ‖x‖ * |ω₂ - ω₁|))
    simp only [Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← mul_assoc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC_inv σ (uIoc_subset_uIcc hσ)).trans (le_max_left _ _))
      (by simpa [Real.norm_eq_abs] using hg_le (t - σ * ((n : ℝ) + 1)))
      (abs_nonneg _) (le_max_right _ _)
  have htend_main : Tendsto
      (fun n : ℕ ↦ ∫ σ in ω₁..ω₂, (-σ⁻¹) *
        (∫ᵛ l, Set.indicator (Ioc 0 ((n : ℝ) + 1)) (fun l ↦ g (t - σ * l)) l ∂•μ))
      atTop (𝓝 (∫ σ in ω₁..ω₂, (-σ⁻¹) *
        stieltjesDelayCLM m b σ x (t : AddCircle (2 * Real.pi)))) := by
    let B₀ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max C_inv 0 * (‖x‖ * ‖B₀‖ * μ.variation.real univ))
      (Filter.Eventually.of_forall fun n ↦
        ((hinv_cont.neg.mul (hcont_indM ((n : ℝ) + 1)).continuousOn).mono uIoc_subset_uIcc)
          |>.aestronglyMeasurable measurableSet_uIoc)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun σ hσ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        refine mul_le_mul ((hC_inv σ (uIoc_subset_uIcc hσ)).trans (le_max_left _ _)) ?_
          (abs_nonneg _) (le_max_right _ _)
        exact VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ) (B := B₀) (C := ‖x‖)
          (Filter.Eventually.of_forall fun _ ↦ by
            simp only [indicator]; split_ifs
            · exact hg_le _
            · rw [norm_zero]; exact norm_nonneg x))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun σ _ ↦ Tendsto.const_mul (-σ⁻¹) ?_)
    rw [stieltjesDelayCLM_coe,
      show (fun l ↦ x ((t - σ * l : ℝ) : AddCircle (2 * Real.pi))) = fun l ↦ g (t - σ * l) from
        funext fun _ ↦ ofPeriodicFun_coe g hg.continuous hg_per _]
    exact tendsto_integral_indicator_Ioc_halfLine hreg.bv_ageWeighted
      hreg.rightContinuous_ageWeighted
      (hg.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))
      (norm_nonneg x) fun _ ↦ hg_le _
  have htend_rhs := (htend_main.add htend_rem).congr fun n : ℕ ↦
    (hcutoff ((n : ℝ) + 1) (by positivity)).symm
  rw [add_zero] at htend_rhs; exact tendsto_nhds_unique htend_lhs htend_rhs

private theorem delayAvgMap_sub_eq_intervalIntegral {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b) {ω₁ ω₂ : ℝ} (h0 : (0 : ℝ) ∉ uIcc ω₁ ω₂)
    (x : PeriodicCont) :
    delayAvgMap m b hreg.integrable_kernel (ω₂, x) -
      delayAvgMap m b hreg.integrable_kernel (ω₁, x) =
        ∫ σ in ω₁..ω₂, (-σ⁻¹) • stieltjesDelayCLM m b σ x := by
  let lhsCLM : PeriodicCont →L[ℝ] PeriodicCont :=
    delayAvgCLM m b hreg.integrable_kernel ω₂ - delayAvgCLM m b hreg.integrable_kernel ω₁
  have hinv_cont : ContinuousOn (fun σ : ℝ ↦ σ⁻¹) (uIcc ω₁ ω₂) :=
    continuousOn_id.inv₀ fun σ hσ hσ0 ↦ h0 (hσ0 ▸ hσ)
  have hcont_int : ∀ y : PeriodicCont,
      ContinuousOn (fun σ : ℝ ↦ (-σ⁻¹) • stieltjesDelayCLM m b σ y) (uIcc ω₁ ω₂) := fun _ ↦
    ContinuousOn.smul (f := fun σ : ℝ ↦ -σ⁻¹) (g := fun σ : ℝ ↦ stieltjesDelayCLM m b σ _)
      hinv_cont.neg ((continuous_stieltjesDelayMap m b).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨C_inv, hC_inv⟩ := isCompact_uIcc.exists_bound_of_continuousOn hinv_cont
  let M_μ : ℝ := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
    (halfLineStieltjesMeasure (ageWeightedKernel m b)).variation.real univ
  let rhsCLM : PeriodicCont →L[ℝ] PeriodicCont :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ ∫ σ in ω₁..ω₂, (-σ⁻¹) • stieltjesDelayCLM m b σ y
        map_add' := fun y₁ y₂ ↦ by
          simp only [map_add, smul_add]
          exact intervalIntegral.integral_add (hcont_int y₁).intervalIntegrable
            (hcont_int y₂).intervalIntegrable
        map_smul' := fun c y ↦ by
          simp only [map_smul, RingHom.id_apply]
          rw [show (fun σ : ℝ ↦ (-σ⁻¹) • (c • stieltjesDelayCLM m b σ y)) =
              fun σ : ℝ ↦ c • ((-σ⁻¹) • stieltjesDelayCLM m b σ y) from
            funext fun _ ↦ smul_comm _ _ _, intervalIntegral.integral_smul] }
      (max C_inv 0 * M_μ * |ω₂ - ω₁|)
      (fun y ↦ by
        rw [mul_right_comm]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        calc |σ⁻¹| * ‖stieltjesDelayCLM m b σ y‖
            ≤ max C_inv 0 * (M_μ * ‖y‖) :=
              mul_le_mul ((hC_inv σ (uIoc_subset_uIcc hσ)).trans (le_max_left _ _))
                (norm_stieltjesDelayCLM_le m b σ y) (norm_nonneg _) (le_max_right _ _)
          _ = max C_inv 0 * M_μ * ‖y‖ := by ring)
  let S : Submodule ℝ PeriodicCont := LinearMap.ker (lhsCLM - rhsCLM).toLinearMap
  have hmem_of_c1 : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g (2 * Real.pi)),
      ofPeriodicFun g hg.continuous hp ∈ S := fun g hg hp ↦ by
    change (lhsCLM - rhsCLM) (ofPeriodicFun g hg.continuous hp) = 0
    rw [sub_apply, sub_eq_zero, show lhsCLM (ofPeriodicFun g hg.continuous hp) =
      delayAvgMap m b hreg.integrable_kernel (ω₂, ofPeriodicFun g hg.continuous hp) -
        delayAvgMap m b hreg.integrable_kernel (ω₁, ofPeriodicFun g hg.continuous hp) by
      simp [lhsCLM, delayAvgMap_def]]
    exact delayAvgMap_sub_eq_intervalIntegral_c1 hreg h0 hg hp
  let reCLM : C(AddCircle (2 * Real.pi), ℂ) →L[ℝ] PeriodicCont :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ ⟨fun θ ↦ (z θ).re, Complex.continuous_re.comp z.continuous⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      1 (fun z ↦ by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg z)]
        exact fun θ ↦ (Complex.abs_re_le_norm (z θ)).trans (ContinuousMap.norm_coe_le_norm z θ))
  have hspan : ∀ z ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))),
      reCLM z ∈ S ∧ reCLM (Complex.I • z) ∈ S := fun z hz ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by
      rw [smul_add, map_add, map_add]; exact ⟨S.add_mem hu.1 hv.1, S.add_mem hu.2 hv.2⟩) ?_ hz
    · rintro _ ⟨n, rfl⟩
      have hper_cos : Function.Periodic (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) (2 * Real.pi) :=
        fun _ ↦ by
          dsimp only
          rw [mul_add, show (n : ℝ) * (2 * Real.pi) = n • (2 * Real.pi) by simp [zsmul_eq_mul]]
          exact Real.cos_periodic.zsmul n _
      have hper_sin : Function.Periodic (fun t : ℝ ↦ -Real.sin ((n : ℝ) * t)) (2 * Real.pi) :=
        fun _ ↦ by
          dsimp only
          rw [mul_add, show (n : ℝ) * (2 * Real.pi) = n • (2 * Real.pi) by simp [zsmul_eq_mul],
            Real.sin_periodic.zsmul n _]
      have hc1_cos : ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos ((n : ℝ) * t)) :=
        Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
      have hc1_sin : ContDiff ℝ 1 (fun t : ℝ ↦ -Real.sin ((n : ℝ) * t)) :=
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
      have hexp : ∀ t : ℝ, 2 * ↑Real.pi * Complex.I * ↑n * ↑t / ↑(2 * Real.pi) =
          (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := fun t ↦ by
        push_cast
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
        field_simp [h2pi]
      have heq_cos : reCLM (@fourier (2 * Real.pi) n) =
          ofPeriodicFun _ hc1_cos.continuous hper_cos := by
        ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        change (@fourier (2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re = _
        rw [ofPeriodicFun_coe, fourier_coe_apply, hexp t, Complex.exp_mul_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
          Complex.ofReal_im, add_zero]
      have heq_sin : reCLM (Complex.I • @fourier (2 * Real.pi) n) =
          ofPeriodicFun _ hc1_sin.continuous hper_sin := by
        ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        change (Complex.I * @fourier (2 * Real.pi) n (t : AddCircle (2 * Real.pi))).re = _
        rw [ofPeriodicFun_coe, fourier_coe_apply, hexp t, Complex.exp_mul_I]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, mul_zero, mul_one, zero_sub, zero_add, add_zero,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨heq_cos ▸ hmem_of_c1 _ hc1_cos hper_cos, heq_sin ▸ hmem_of_c1 _ hc1_sin hper_sin⟩
    · intro c u _ hu
      have hre1 : reCLM (c • u) = c.re • reCLM u + c.im • reCLM (Complex.I • u) := by
        ext θ; change (c * u θ).re = c.re * (u θ).re + c.im * (Complex.I * u θ).re
        simp [Complex.mul_re]; ring
      have hre2 : reCLM (Complex.I • (c • u)) =
          (-c.im) • reCLM u + c.re • reCLM (Complex.I • u) := by
        ext θ; change (Complex.I * (c * u θ)).re = (-c.im) * (u θ).re + c.re * (Complex.I * u θ).re
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre1, hre2]
      exact ⟨S.add_mem (S.smul_mem _ hu.1) (S.smul_mem _ hu.2),
        S.add_mem (S.smul_mem _ hu.1) (S.smul_mem _ hu.2)⟩
  let xC : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun θ ↦ (x θ : ℂ), Complex.continuous_ofReal.comp x.continuous⟩
  have hx_mem : reCLM xC ∈ S :=
    closure_minimal (fun z hz ↦ (hspan z hz).1)
      ((lhsCLM - rhsCLM).isClosed_ker.preimage reCLM.continuous)
      (by change xC ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure
          rw [span_fourier_closure_eq_top]; trivial)
  rw [show reCLM xC = x from by ext; rfl] at hx_mem
  have hzero : (lhsCLM - rhsCLM) x = 0 := hx_mem
  rw [sub_apply, sub_eq_zero, show lhsCLM x = delayAvgMap m b hreg.integrable_kernel (ω₂, x) -
    delayAvgMap m b hreg.integrable_kernel (ω₁, x) by simp [lhsCLM, delayAvgMap_def]] at hzero
  exact hzero

private theorem abs_ge_half_on_uIcc {ω₀ ω : ℝ} (hω₀ : ω₀ ≠ 0) (hω_r : |ω - ω₀| ≤ |ω₀| / 2)
    {σ : ℝ} (hσ : σ ∈ uIcc ω₀ ω) : |ω₀| / 2 ≤ |σ| := by
  rw [mem_uIcc] at hσ
  rcases lt_or_gt_of_ne hω₀ with hneg | hpos
  · have h1 : ω ≤ -(|ω₀| / 2) := by
      have hle := (abs_le.mp hω_r).2; rw [abs_of_neg hneg] at hle ⊢; linarith
    have h2 : σ ≤ -(|ω₀| / 2) :=
      hσ.elim (fun h ↦ h.2.trans h1) (fun h ↦ by rw [abs_of_neg hneg]; linarith [h.2])
    rw [abs_of_nonpos (h2.trans (by linarith [abs_pos.mpr hω₀]))]; linarith
  · have h1 : |ω₀| / 2 ≤ ω := by
      have hle := (abs_le.mp hω_r).1; rw [abs_of_pos hpos] at hle ⊢; linarith
    have h2 : |ω₀| / 2 ≤ σ :=
      hσ.elim (fun h ↦ by rw [abs_of_pos hpos]; linarith [h.1]) (fun h ↦ h1.trans h.1)
    rwa [abs_of_pos (lt_of_lt_of_le (half_pos (abs_pos.mpr hω₀)) h2)]

private theorem zero_notMem_uIcc_of_abs_sub_le {ω₀ ω : ℝ} (hω₀ : ω₀ ≠ 0)
    (hω_r : |ω - ω₀| ≤ |ω₀| / 2) : (0 : ℝ) ∉ uIcc ω₀ ω := fun h0 ↦ by
  have h1 := abs_ge_half_on_uIcc hω₀ hω_r h0; simp only [abs_zero] at h1
  linarith [abs_pos.mpr hω₀]

/-- Partial derivative of `G(ω, x)` with respect to `ω` on `ω ≠ 0` (Lemma 4.2, repaired with
the chain-rule factor `-ω⁻¹`). -/
theorem hasDerivAt_delayAvgMap_fst {m : ℝ} {b : ℝ → ℝ} (hreg : IsFertilityRegular m b)
    {ω : ℝ} (hω : ω ≠ 0) (x : PeriodicCont) :
    HasDerivAt (fun σ ↦ delayAvgMap m b hreg.integrable_kernel (σ, x))
      (-ω⁻¹ • stieltjesDelayCLM m b ω x) ω := by
  let r : ℝ := |ω| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hω)
  let φ : ℝ → PeriodicCont := fun τ_σ ↦ (-τ_σ⁻¹) • stieltjesDelayCLM m b τ_σ x
  have hφ_cont : ContinuousOn φ (Metric.ball ω r) :=
    ContinuousOn.smul (f := fun σ : ℝ ↦ -σ⁻¹) (g := fun σ : ℝ ↦ stieltjesDelayCLM m b σ x)
      ((continuousOn_id.inv₀ fun σ hσ hσ0 ↦
        zero_notMem_uIcc_of_abs_sub_le hω (by rwa [Metric.mem_ball, Real.dist_eq] at hσ |> le_of_lt)
          (by rw [← hσ0]; exact right_mem_uIcc)).neg)
      ((continuous_stieltjesDelayMap m b).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  have hftc : HasDerivAt
      (fun σ ↦ delayAvgMap m b hreg.integrable_kernel (ω, x) + ∫ τ_σ in ω..σ, φ τ_σ)
      (φ ω) ω := by
    simpa using (intervalIntegral.integral_hasStrictDerivAt_right (f := φ) (a := ω) (b := ω)
      IntervalIntegrable.refl
      (hφ_cont.stronglyMeasurableAtFilter Metric.isOpen_ball ω (Metric.mem_ball_self hr))
      (hφ_cont.continuousAt (Metric.ball_mem_nhds ω hr))).hasDerivAt.const_add
        (delayAvgMap m b hreg.integrable_kernel (ω, x))
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds ω hr] with σ hσ
  rw [Metric.mem_ball, Real.dist_eq] at hσ
  rw [← delayAvgMap_sub_eq_intervalIntegral hreg (zero_notMem_uIcc_of_abs_sub_le hω hσ.le) x,
    add_sub_cancel]

private theorem continuousAt_delayAvgCLM_of_ne_zero {m : ℝ} {b : ℝ → ℝ}
    (hreg : IsFertilityRegular m b) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) :
    ContinuousAt (delayAvgCLM m b hreg.integrable_kernel) ω₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero (E := PeriodicCont →L[ℝ] PeriodicCont)]
  let r : ℝ := |ω₀| / 2; have hr : 0 < r := half_pos (abs_pos.mpr hω₀)
  let M_μ : ℝ := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
    (halfLineStieltjesMeasure (ageWeightedKernel m b)).variation.real univ
  have hdom : Tendsto (fun ω : ℝ ↦ r⁻¹ * M_μ * |ω - ω₀|) (𝓝 ω₀) (𝓝 0) := by
    have hc : Continuous (fun ω : ℝ ↦ |ω - ω₀|) := (continuous_id.sub continuous_const).abs
    simpa using (show Tendsto (fun ω : ℝ ↦ |ω - ω₀|) (𝓝 ω₀) (𝓝 0) by simpa using hc.tendsto ω₀)
      |>.const_mul (r⁻¹ * M_μ)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Metric.closedBall_mem_nhds ω₀ hr] with ω hω
  rw [Metric.mem_closedBall, Real.dist_eq] at hω
  rw [Real.norm_eq_abs, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [show (delayAvgCLM m b hreg.integrable_kernel ω -
      delayAvgCLM m b hreg.integrable_kernel ω₀) x =
      delayAvgMap m b hreg.integrable_kernel (ω, x) -
        delayAvgMap m b hreg.integrable_kernel (ω₀, x) by simp [delayAvgMap_def],
    delayAvgMap_sub_eq_intervalIntegral hreg (zero_notMem_uIcc_of_abs_sub_le hω₀ hω) x,
    mul_right_comm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv]
  calc |σ|⁻¹ * ‖stieltjesDelayCLM m b σ x‖
      ≤ r⁻¹ * (M_μ * ‖x‖) :=
        mul_le_mul (inv_anti₀ hr (abs_ge_half_on_uIcc hω₀ hω (uIoc_subset_uIcc hσ)))
          (norm_stieltjesDelayCLM_le m b σ x) (norm_nonneg _) (inv_nonneg.mpr hr.le)
    _ = r⁻¹ * M_μ * ‖x‖ := by ring

/-- Operator-norm continuity of `ω ↦ G(ω, ·)` on `(0, ∞)` into `PeriodicCont →L[ℝ] PeriodicCont`. -/
theorem continuousOn_delayAvgCLM {m : ℝ} {b : ℝ → ℝ} (hreg : IsFertilityRegular m b) :
    ContinuousOn (delayAvgCLM m b hreg.integrable_kernel) (Ioi 0) :=
  fun _ hω ↦ (continuousAt_delayAvgCLM_of_ne_zero hreg hω.ne').continuousWithinAt

/-- Joint Fréchet derivative of `G(ω, x)` at every `p = (ω, x)` with `ω ≠ 0`. -/
theorem hasFDerivAt_delayAvgMap {m : ℝ} {b : ℝ → ℝ} (hreg : IsFertilityRegular m b)
    {p : ℝ × PeriodicCont} (hp : p.1 ≠ 0) :
    HasFDerivAt (delayAvgMap m b hreg.integrable_kernel)
      (((ContinuousLinearMap.fst ℝ ℝ PeriodicCont).smulRight
          (-p.1⁻¹ • stieltjesDelayCLM m b p.1 p.2)) +
        ((delayAvgCLM m b hreg.integrable_kernel p.1).comp
          (ContinuousLinearMap.snd ℝ ℝ PeriodicCont))) p := by
  let hχ := hreg.integrable_kernel
  have h1 : HasFDerivAt (fun q : ℝ × PeriodicCont ↦ delayAvgMap m b hχ (q.1, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ PeriodicCont).smulRight
        (-p.1⁻¹ • stieltjesDelayCLM m b p.1 p.2)) p :=
    (hasDerivAt_delayAvgMap_fst hreg hp p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ PeriodicCont).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × PeriodicCont ↦ delayAvgCLM m b hχ p.1 (q.2 - p.2))
      ((delayAvgCLM m b hχ p.1).comp (ContinuousLinearMap.snd ℝ ℝ PeriodicCont)) p :=
    ((delayAvgCLM m b hχ p.1).hasFDerivAt).comp p
      ((ContinuousLinearMap.snd ℝ ℝ PeriodicCont).hasFDerivAt.sub_const p.2)
  have hrem : HasFDerivAt
      (fun q : ℝ × PeriodicCont ↦
        (delayAvgCLM m b hχ q.1 - delayAvgCLM m b hχ p.1) (q.2 - p.2))
      (0 : ℝ × PeriodicCont →L[ℝ] PeriodicCont) p := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    have hlim_op : Tendsto
        (fun h : ℝ × PeriodicCont ↦ ‖delayAvgCLM m b hχ (p.1 + h.1) - delayAvgCLM m b hχ p.1‖)
        (𝓝 0) (𝓝 0) :=
      ((tendsto_iff_norm_sub_tendsto_zero (E := PeriodicCont →L[ℝ] PeriodicCont)).mp
        (continuousAt_delayAvgCLM_of_ne_zero hreg hp).tendsto).comp
        (by simpa using (show Continuous (fun h : ℝ × PeriodicCont ↦ p.1 + h.1) from
          continuous_const.add continuous_fst).tendsto (0 : ℝ × PeriodicCont))
    intro c hc
    filter_upwards [(tendsto_order.mp hlim_op).2 c hc] with h hh
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, map_zero, sub_self,
      zero_apply, sub_zero]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hh.le (norm_snd_le h) (norm_nonneg _) hc.le)
  have hsum := (h1.add h2).add hrem
  simp only [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp only [Pi.add_apply, delayAvgMap_def, sub_apply, map_sub]; abel

/-- Joint `C¹` regularity of `G(ω, x)` at every `p = (ω, x)` with `ω ≠ 0`. -/
theorem contDiffAt_delayAvgMap {m : ℝ} {b : ℝ → ℝ} (hreg : IsFertilityRegular m b)
    {p : ℝ × PeriodicCont} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ 1 (delayAvgMap m b hreg.integrable_kernel) p := by
  have hcont_op : ContinuousOn (delayAvgCLM m b hreg.integrable_kernel) {s : ℝ | s ≠ 0} :=
    fun _ hω ↦ (continuousAt_delayAvgCLM_of_ne_zero hreg hω).continuousWithinAt
  refine contDiffAt_one_iff.mpr ⟨fun q ↦
      ((ContinuousLinearMap.fst ℝ ℝ PeriodicCont).smulRight
          (-q.1⁻¹ • stieltjesDelayCLM m b q.1 q.2)) +
        ((delayAvgCLM m b hreg.integrable_kernel q.1).comp
          (ContinuousLinearMap.snd ℝ ℝ PeriodicCont)),
    {q | q.1 ≠ 0}, (isOpen_ne.preimage continuous_fst).mem_nhds hp, ?_,
    fun _ hq ↦ hasFDerivAt_delayAvgMap hreg hq⟩
  refine ContinuousOn.add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × PeriodicCont) PeriodicCont
      (ContinuousLinearMap.fst ℝ ℝ PeriodicCont)).continuous.comp_continuousOn
      (ContinuousOn.smul (f := fun q : ℝ × PeriodicCont ↦ -q.1⁻¹)
        (g := fun q : ℝ × PeriodicCont ↦ stieltjesDelayCLM m b q.1 q.2)
        ((continuousOn_fst.inv₀ fun _ hq ↦ hq).neg)
        (continuous_stieltjesDelayMap m b).continuousOn))
    (((ContinuousLinearMap.compL ℝ (ℝ × PeriodicCont) PeriodicCont PeriodicCont).flip
      (ContinuousLinearMap.snd ℝ ℝ PeriodicCont)).continuous.comp_continuousOn
      (hcont_op.comp continuousOn_fst fun _ hq ↦ hq))

end Papers.arxiv_2105_07478
