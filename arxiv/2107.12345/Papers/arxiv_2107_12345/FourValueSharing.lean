module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12345.RationalTranscendental

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Meromorphic.WeierstrassFactorization
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rational Four-Value IM Uniqueness and Gundersen's Asymptotic Identities

Formalization of the four-value IM sharing key lemmas from Section 2 of `arXiv:2107.12345v1`:

1. **Rational four-value IM uniqueness (Lemma 2.12, Yang–Yi 2003)**: any two non-constant
   rational functions `f, g : ℂ → ℂ` sharing four distinct values `a : Fin 4 → WithTop ℂ` IM are
   codiscretely equal (`eventuallyEq_of_isRationalFunction_of_sharesIM_four`).
2. **Gundersen's four-value IM asymptotic identities (Lemma 2.13, Gundersen 1992)**: if two
   distinct non-constant meromorphic functions `f, g` share four distinct values
   `a : Fin 4 → WithTop ℂ` IM, then outside a measurable set `E ⊆ (1, ∞)` of finite linear measure,
   $T(r, f) - T(r, g) = O(\log(r T(r, f)))$ and
   $2 T(r, f) - \sum_{j=0}^3 \overline{N}(r, a_j; f) = O(\log(r T(r, f)))$
   (`exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four`).

## Main declarations

* `Papers.arxiv_2107_12345.eventuallyEq_of_isRationalFunction_of_sharesIM_four`
* `Papers.arxiv_2107_12345.exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Lemma 2.12 (`main.tex:230-233`):
    `eventuallyEq_of_isRationalFunction_of_sharesIM_four`
  - Lemma 2.13 (`main.tex:234-241`):
    `exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four`
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution
open scoped ENNReal Finset fwdDiff

/-! ### Section 1: Möbius Reduction of Four Values in `WithTop ℂ` to `ℂ` -/

private noncomputable def avoidFourPoint (a : Fin 4 → WithTop ℂ) : ℂ :=
  ((∑ j : Fin 4, match a j with | ⊤ => (0 : ℝ) | (w : ℂ) => ‖w‖) + 1 : ℝ)

private lemma avoidFourPoint_ne (a : Fin 4 → WithTop ℂ) (j : Fin 4) :
    a j ≠ (avoidFourPoint a : WithTop ℂ) := by
  let val : Fin 4 → ℝ := fun i ↦ match a i with | ⊤ => 0 | (w : ℂ) => ‖w‖
  have hval_nn : ∀ i, 0 ≤ val i := fun i ↦ by
    dsimp [val]; cases a i <;> [exact le_rfl; exact norm_nonneg _]
  cases haj : a j with
  | top => exact WithTop.top_ne_coe
  | coe w =>
    intro heq
    have hwc : w = avoidFourPoint a := WithTop.coe_inj.mp heq
    have hj_le : ‖w‖ ≤ ∑ i : Fin 4, val i := by
      have hvw : val j = ‖w‖ := by simp [val, haj]
      rw [← hvw]
      exact Finset.single_le_sum (fun i _ ↦ hval_nn i) (Finset.mem_univ j)
    have hsum_nn : 0 ≤ ∑ i : Fin 4, val i := Finset.sum_nonneg fun i _ ↦ hval_nn i
    have hnorm_c : ‖avoidFourPoint a‖ = (∑ i : Fin 4, val i) + 1 := by
      dsimp [avoidFourPoint, val]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnorm_eq : ‖w‖ = ‖avoidFourPoint a‖ := congrArg (‖·‖) hwc
    linarith

private noncomputable def mobiusTarget (c : ℂ) (v : WithTop ℂ) : ℂ :=
  match v with
  | ⊤ => 0
  | (w : ℂ) => (w - c)⁻¹

private lemma injective_mobiusTarget {a : Fin 4 → WithTop ℂ} (ha : Function.Injective a) :
    Function.Injective (fun j : Fin 4 ↦ mobiusTarget (avoidFourPoint a) (a j)) := by
  set c := avoidFourPoint a
  intro i j hij
  dsimp [mobiusTarget] at hij
  cases hi : a i with
  | top =>
    cases hj : a j with
    | top => exact ha (hi.trans hj.symm)
    | coe w =>
      rw [hi, hj] at hij
      have hwc : w ≠ c := fun h ↦ avoidFourPoint_ne a j (hj.trans (congrArg WithTop.some h))
      exact absurd hij.symm (inv_ne_zero (sub_ne_zero.mpr hwc))
  | coe w₁ =>
    cases hj : a j with
    | top =>
      rw [hi, hj] at hij
      have hw₁c : w₁ ≠ c := fun h ↦ avoidFourPoint_ne a i (hi.trans (congrArg WithTop.some h))
      exact absurd hij (inv_ne_zero (sub_ne_zero.mpr hw₁c))
    | coe w₂ =>
      rw [hi, hj] at hij
      have hw₁ : w₁ - c = w₂ - c := inv_injective hij
      have hw12 : w₁ = w₂ := sub_left_injective hw₁
      exact ha (hi.trans (hw12 ▸ hj.symm))

private lemma valueMultiplicity_inv_sub_pos_iff {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    (c : ℂ) {v : WithTop ℂ} (hvc : v ≠ (c : WithTop ℂ)) (z : ℂ) :
    0 < valueMultiplicity (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z ↔
      0 < valueMultiplicity f v z := by
  set F₁ : ℂ → ℂ := fun u ↦ (f u - c)⁻¹
  have hfc : IsNonConstantMeromorphic (fun u ↦ f u - c) := hf.sub_const c
  have hF₁ : IsNonConstantMeromorphic F₁ := hfc.inv
  have hpos_iff : ∀ (g : ℂ → ℂ) (hg : IsNonConstantMeromorphic g) (w : ℂ),
      0 < valueMultiplicity g w z ↔ 0 < meromorphicOrderAt (fun u ↦ g u - w) z := fun g hg w ↦ by
    have hgw := hg.sub_const w
    have hcast := natCast_valueMultiplicity g w z
    rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
      divisor_apply hgw.meromorphic.meromorphicOn (mem_univ z)] at hcast
    lift meromorphicOrderAt (fun u ↦ g u - w) z to ℤ using hgw.meromorphicOrderAt_ne_top z
      with d hd
    simp only [WithTop.untop₀_coe] at hcast
    constructor
    · intro hp
      have hp' : (0 : ℤ) < max d 0 := by
        rw [← hcast]; exact Nat.cast_pos.mpr hp
      have hd_pos : 0 < d := by omega
      exact_mod_cast hd_pos
    · intro hp
      have hd_pos : 0 < d := by exact_mod_cast hp
      have hp' : (0 : ℤ) < (valueMultiplicity g w z : ℤ) := by rw [hcast]; omega
      exact Nat.cast_pos.mp hp'
  cases hv : v with
  | top =>
    dsimp [mobiusTarget]
    have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
    rw [← h0_coe, hpos_iff F₁ hF₁ 0]
    have hsub0 : (fun u ↦ F₁ u - 0) = F₁ := by ext u; simp
    rw [hsub0]
    have hord_inv : meromorphicOrderAt F₁ z = -meromorphicOrderAt (fun u ↦ f u - c) z :=
      meromorphicOrderAt_inv
    have htop_iff : 0 < valueMultiplicity f ⊤ z ↔ meromorphicOrderAt f z < 0 := by
      have hcast := natCast_valueMultiplicity f ⊤ z
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply hf.meromorphic.meromorphicOn (mem_univ z)] at hcast
      lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with d hd
      simp only [WithTop.untop₀_coe] at hcast
      constructor
      · intro hp
        have : (0 : ℤ) < max (-d) 0 := by rw [← hcast]; exact Nat.cast_pos.mpr hp
        have : d < 0 := by omega
        exact_mod_cast this
      · intro hn
        have : d < 0 := by exact_mod_cast hn
        have : (0 : ℤ) < (valueMultiplicity f ⊤ z : ℤ) := by rw [hcast]; omega
        exact Nat.cast_pos.mp this
    rw [htop_iff]
    lift meromorphicOrderAt (fun u ↦ f u - c) z to ℤ using hfc.meromorphicOrderAt_ne_top z
      with d₁ hd₁
    lift meromorphicOrderAt f z to ℤ using hf.meromorphicOrderAt_ne_top z with d₀ hd₀
    have hneg_iff : d₁ < 0 ↔ d₀ < 0 := by
      constructor
      · intro hd₁_neg
        by_contra hnn
        push Not at hnn
        have hf_nn : 0 ≤ meromorphicOrderAt f z := by rw [← hd₀]; exact_mod_cast hnn
        have hfc_nn : 0 ≤ meromorphicOrderAt (fun u ↦ f u - c) z := by
          have hadd : (fun u ↦ f u - c) = f + fun _ ↦ -c := by ext u; simp [sub_eq_add_neg]
          rw [hadd]
          exact (le_min hf_nn analyticAt_const.meromorphicOrderAt_nonneg).trans
            (meromorphicOrderAt_add (hf.meromorphic z) analyticAt_const.meromorphicAt)
        rw [← hd₁] at hfc_nn
        have : 0 ≤ d₁ := by exact_mod_cast hfc_nn
        omega
      · intro hd₀_neg
        by_contra hnn
        push Not at hnn
        have hfc_nn : 0 ≤ meromorphicOrderAt (fun u ↦ f u - c) z := by
          rw [← hd₁]; exact_mod_cast hnn
        have hf_nn : 0 ≤ meromorphicOrderAt f z := by
          have hadd : f = (fun u ↦ f u - c) + fun _ ↦ c := by ext u; simp
          rw [hadd]
          exact (le_min hfc_nn analyticAt_const.meromorphicOrderAt_nonneg).trans
            (meromorphicOrderAt_add (hfc.meromorphic z) analyticAt_const.meromorphicAt)
        rw [← hd₀] at hf_nn
        have : 0 ≤ d₀ := by exact_mod_cast hf_nn
        omega
    have hinv_pos : 0 < meromorphicOrderAt F₁ z ↔ d₁ < 0 := by
      rw [hord_inv]
      change (0 : WithTop ℤ) < ((-d₁ : ℤ) : WithTop ℤ) ↔ d₁ < 0
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe]
      omega
    rw [hinv_pos, hneg_iff, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  | coe w =>
    dsimp [mobiusTarget]
    have hwc : w - c ≠ 0 := sub_ne_zero.mpr fun h ↦ hvc (hv ▸ congrArg WithTop.some h)
    rw [hpos_iff F₁ hF₁ (w - c)⁻¹, hpos_iff f hf w]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hf_neg | hf_nn
    · have hfc_neg : meromorphicOrderAt (fun u ↦ f u - c) z < 0 := by
        by_contra hnn; push Not at hnn
        have hf_nn' : 0 ≤ meromorphicOrderAt f z := by
          have hadd : f = (fun u ↦ f u - c) + fun _ ↦ c := by ext u; simp
          rw [hadd]
          exact (le_min hnn analyticAt_const.meromorphicOrderAt_nonneg).trans
            (meromorphicOrderAt_add (hfc.meromorphic z) analyticAt_const.meromorphicAt)
        exact not_lt_of_ge hf_nn' hf_neg
      have hfw_neg : meromorphicOrderAt (fun u ↦ f u - w) z < 0 := by
        by_contra hnn; push Not at hnn
        have hf_nn' : 0 ≤ meromorphicOrderAt f z := by
          have hadd : f = (fun u ↦ f u - w) + fun _ ↦ w := by ext u; simp
          rw [hadd]
          exact (le_min hnn analyticAt_const.meromorphicOrderAt_nonneg).trans
            (meromorphicOrderAt_add ((hf.sub_const w).meromorphic z) analyticAt_const.meromorphicAt)
        exact not_lt_of_ge hf_nn' hf_neg
      have hF₁_pos : 0 < meromorphicOrderAt F₁ z := by
        lift meromorphicOrderAt (fun u ↦ f u - c) z to ℤ using hfc.meromorphicOrderAt_ne_top z
          with d hd
        have hd_neg : d < 0 := by exact_mod_cast hfc_neg
        have hinv : meromorphicOrderAt F₁ z = ((-d : ℤ) : WithTop ℤ) := by
          change meromorphicOrderAt (fun u ↦ f u - c)⁻¹ z = _
          rw [meromorphicOrderAt_inv, ← hd]; rfl
        rw [hinv, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
      obtain ⟨G, hGa, hGeq⟩ := (hF₁.meromorphic z).meromorphicOrderAt_nonneg_iff.mp hF₁_pos.le
      have hGz0 : G z = 0 := by
        have hlim1 : Tendsto G (𝓝[≠] z) (𝓝 (G z)) :=
          hGa.continuousAt.continuousWithinAt.tendsto
        have hlim2 := ((tendsto_zero_iff_meromorphicOrderAt_pos (hF₁.meromorphic z)).mpr
          hF₁_pos).congr' hGeq
        exact tendsto_nhds_unique hlim1 hlim2
      have hord0 : meromorphicOrderAt (fun u ↦ F₁ u - (w - c)⁻¹) z = (0 : ℤ) := by
        have heq_sub : (fun u ↦ F₁ u - (w - c)⁻¹) =ᶠ[𝓝[≠] z] fun u ↦ G u - (w - c)⁻¹ := by
          filter_upwards [hGeq] with u hu; rw [hu]
        rw [meromorphicOrderAt_congr heq_sub,
          meromorphicOrderAt_eq_int_iff (hGa.fun_sub analyticAt_const).meromorphicAt]
        exact ⟨fun u ↦ G u - (w - c)⁻¹, hGa.fun_sub analyticAt_const,
          by simp [hGz0, inv_ne_zero hwc], Eventually.of_forall fun u ↦ by simp⟩
      rw [hord0]
      exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd (h.trans hfw_neg) (lt_irrefl 0)⟩
    · obtain ⟨G, hGa, hGeq⟩ := (hf.meromorphic z).meromorphicOrderAt_nonneg_iff.mp hf_nn
      by_cases hGzc : G z = c
      · have hfw_ord0 : meromorphicOrderAt (fun u ↦ f u - w) z = (0 : ℤ) := by
          have heq : (fun u ↦ f u - w) =ᶠ[𝓝[≠] z] fun u ↦ G u - w := by
            filter_upwards [hGeq] with u hu; rw [hu]
          rw [meromorphicOrderAt_congr heq,
            meromorphicOrderAt_eq_int_iff (hGa.fun_sub analyticAt_const).meromorphicAt]
          exact ⟨fun u ↦ G u - w, hGa.fun_sub analyticAt_const,
            by dsimp; rw [hGzc]; exact fun h ↦ hwc (by linear_combination -h),
            Eventually.of_forall fun u ↦ by simp⟩
        have hfc_pos : 0 < meromorphicOrderAt (fun u ↦ f u - c) z := by
          rw [← tendsto_zero_iff_meromorphicOrderAt_pos (hfc.meromorphic z)]
          have heq : (fun u ↦ f u - c) =ᶠ[𝓝[≠] z] fun u ↦ G u - c := by
            filter_upwards [hGeq] with u hu; rw [hu]
          have hval : G z - c = 0 := sub_eq_zero.mpr hGzc
          have hlim : Tendsto (fun u ↦ G u - c) (𝓝[≠] z) (𝓝 (G z - c)) :=
            (hGa.fun_sub analyticAt_const).continuousAt.continuousWithinAt.tendsto
          simp only [hval] at hlim
          exact hlim.congr' heq.symm
        have hF₁_neg : meromorphicOrderAt F₁ z < 0 := by
          lift meromorphicOrderAt (fun u ↦ f u - c) z to ℤ using hfc.meromorphicOrderAt_ne_top z
            with d hd
          have hd_pos : 0 < d := by exact_mod_cast hfc_pos
          have hinv : meromorphicOrderAt F₁ z = ((-d : ℤ) : WithTop ℤ) := by
            change meromorphicOrderAt (fun u ↦ f u - c)⁻¹ z = _
            rw [meromorphicOrderAt_inv, ← hd]; rfl
          rw [hinv, ← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
        have hsub_le0 : meromorphicOrderAt (fun u ↦ F₁ u - (w - c)⁻¹) z ≤ 0 := by
          by_contra hgt0; push Not at hgt0
          have hF₁_nn : 0 ≤ meromorphicOrderAt F₁ z := by
            have hadd : F₁ = (fun u ↦ F₁ u - (w - c)⁻¹) + fun _ ↦ (w - c)⁻¹ := by ext u; simp
            rw [hadd]
            exact (le_min hgt0.le analyticAt_const.meromorphicOrderAt_nonneg).trans
              (meromorphicOrderAt_add ((hF₁.sub_const (w - c)⁻¹).meromorphic z)
                analyticAt_const.meromorphicAt)
          exact not_lt_of_ge hF₁_nn hF₁_neg
        rw [hfw_ord0]
        exact ⟨fun h ↦ absurd (lt_of_lt_of_le h hsub_le0) (lt_irrefl 0),
          fun h ↦ absurd h (lt_irrefl 0)⟩
      · have hGc_ne : G z - c ≠ 0 := sub_ne_zero.mpr hGzc
        have hunit_an : AnalyticAt ℂ (fun u ↦ -((w - c)⁻¹ * (G u - c)⁻¹)) z := by
          fun_prop (disch := exact hGc_ne)
        have hunit_nz : -((w - c)⁻¹ * (G z - c)⁻¹) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hwc) (inv_ne_zero hGc_ne))
        have hunit_ord0 : meromorphicOrderAt (fun u ↦ -((w - c)⁻¹ * (G u - c)⁻¹)) z = (0 : ℤ) := by
          rw [meromorphicOrderAt_eq_int_iff hunit_an.meromorphicAt]
          exact ⟨_, hunit_an, hunit_nz, Eventually.of_forall fun u ↦ by simp⟩
        have hfac : (fun u ↦ F₁ u - (w - c)⁻¹) =ᶠ[𝓝[≠] z]
            (fun u ↦ f u - w) * fun u ↦ -((w - c)⁻¹ * (G u - c)⁻¹) := by
          filter_upwards [hGeq,
            ((hGa.fun_sub analyticAt_const).continuousAt.eventually_ne hGc_ne).filter_mono
              nhdsWithin_le_nhds] with u hu hGu_ne
          dsimp only [F₁, Pi.mul_apply]
          rw [hu]
          field_simp [hwc, hGu_ne]
          ring
        rw [meromorphicOrderAt_congr hfac,
          meromorphicOrderAt_mul ((hf.sub_const w).meromorphic z) hunit_an.meromorphicAt,
          hunit_ord0, WithTop.coe_zero, add_zero]

private lemma truncatedLogCounting_inv_sub_eq {f : ℂ → ℂ} (hf : IsNonConstantMeromorphic f)
    (c : ℂ) {v : WithTop ℂ} (hvc : v ≠ (c : WithTop ℂ)) (r : ℝ) :
    truncatedLogCounting (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) r =
      truncatedLogCounting f v r := by
  suffices hdiv_eq :
      (valueDivisor (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v)).truncate₁ =
        (valueDivisor f v).truncate₁ by
    rw [← logCounting_truncate_valueDivisor, ← logCounting_truncate_valueDivisor, hdiv_eq]
  ext z
  change min (valueDivisor (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z) 1 =
    min (valueDivisor f v z) 1
  rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity]
  have hiff := valueMultiplicity_inv_sub_pos_iff hf c hvc z
  by_cases hp : 0 < valueMultiplicity f v z
  · have hp' : 0 < valueMultiplicity (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z := hiff.mpr hp
    have h1 : min (valueMultiplicity (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z : ℤ) 1 = 1 := by
      have : (1 : ℤ) ≤ (valueMultiplicity (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z : ℤ) :=
        Nat.one_le_cast.mpr hp'
      omega
    have h2 : min (valueMultiplicity f v z : ℤ) 1 = 1 := by
      have : (1 : ℤ) ≤ (valueMultiplicity f v z : ℤ) := Nat.one_le_cast.mpr hp
      omega
    rw [h1, h2]
  · have hp0 : valueMultiplicity f v z = 0 := by omega
    have hp0' : valueMultiplicity (fun u ↦ (f u - c)⁻¹) (mobiusTarget c v) z = 0 := by
      by_contra hne; exact hp (hiff.mp (Nat.pos_of_ne_zero hne))
    simp [hp0, hp0']

/-- Sum of reduced counting functions at shared finite values is bounded by `N(r, 0; F₁ - G₁)`
hence by `T(r, F₁) + T(r, G₁) + O(1)` when `¬ (F₁ =ᶠ[codiscrete ℂ] G₁)`. -/
private lemma sum_truncated_le_characteristic_add_of_sharesIM_finite {F₁ G₁ : ℂ → ℂ}
    (hF₁ : IsNonConstantMeromorphic F₁) (hG₁ : IsNonConstantMeromorphic G₁)
    (hne : ¬ (F₁ =ᶠ[codiscrete ℂ] G₁)) {b : Fin 4 → ℂ} (hb : Function.Injective b)
    (hshare : ∀ j : Fin 4, SharesIM (b j) F₁ G₁) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      ∑ j : Fin 4, truncatedLogCounting F₁ (b j) r ≤
        characteristic F₁ ⊤ r + characteristic G₁ ⊤ r + C₀ := by
  set D : ℂ → ℂ := fun z ↦ F₁ z - G₁ z
  have hDm : Meromorphic D := hF₁.meromorphic.fun_sub hG₁.meromorphic
  have hD_nz : ¬ (D =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hne (h0.mono fun z hz ↦ sub_eq_zero.mp hz)
  have hD_ntop : ∀ z, meromorphicOrderAt D z ≠ ⊤ := fun z htop ↦
    hD_nz ((hDm.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  have hdiv_le : ∑ j : Fin 4, (valueDivisor F₁ (b j)).truncate₁ ≤ valueDivisor D 0 := by
    intro z
    have hsum_apply : (∑ j : Fin 4, (valueDivisor F₁ (b j)).truncate₁) z =
        ∑ j : Fin 4, (valueDivisor F₁ (b j)).truncate₁ z := by
      have hgen : ∀ s : Finset (Fin 4),
          (∑ j ∈ s, (valueDivisor F₁ (b j)).truncate₁) z =
            ∑ j ∈ s, (valueDivisor F₁ (b j)).truncate₁ z := fun s ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | insert j t hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact congrArg (_ + ·) ih
      exact hgen Finset.univ
    rw [hsum_apply]
    by_cases hex : ∃ j : Fin 4, 0 < valueMultiplicity F₁ (b j) z
    · obtain ⟨j₀, hj₀⟩ := hex
      have hj₀G : 0 < valueMultiplicity G₁ (b j₀) z :=
        ((sharesIM_iff.mp (hshare j₀)).2.2 z).mp hj₀
      have hpos_ord : ∀ (g : ℂ → ℂ) (hg : IsNonConstantMeromorphic g) (w : ℂ),
          0 < valueMultiplicity g w z → 0 < meromorphicOrderAt (fun u ↦ g u - w) z :=
        fun g hg w hp ↦ by
          have hgw := hg.sub_const w
          have hcast := natCast_valueMultiplicity g w z
          rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply hgw.meromorphic.meromorphicOn (mem_univ z)] at hcast
          lift meromorphicOrderAt (fun u ↦ g u - w) z to ℤ using hgw.meromorphicOrderAt_ne_top z
            with d hd
          simp only [WithTop.untop₀_coe] at hcast
          have hp' : (0 : ℤ) < max d 0 := by rw [← hcast]; exact Nat.cast_pos.mpr hp
          have hd_pos : 0 < d := by omega
          exact_mod_cast hd_pos
      have hordF₁ := hpos_ord F₁ hF₁ (b j₀) hj₀
      have hordG₁ := hpos_ord G₁ hG₁ (b j₀) hj₀G
      have hordD : (1 : WithTop ℤ) ≤ meromorphicOrderAt D z := by
        have hsub : D = (fun u ↦ F₁ u - b j₀) + fun u ↦ -(G₁ u - b j₀) := by
          ext u; dsimp [D]; ring
        have hordG₁_neg : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun u ↦ -(G₁ u - b j₀)) z := by
          change (1 : WithTop ℤ) ≤ meromorphicOrderAt (-(fun u ↦ G₁ u - b j₀)) z
          rw [← meromorphicOrderAt_neg]
          lift meromorphicOrderAt (fun u ↦ G₁ u - b j₀) z to ℤ
            using (hG₁.sub_const (b j₀)).meromorphicOrderAt_ne_top z with d hd
          have : 1 ≤ d := by
            have : 0 < d := by exact_mod_cast hordG₁
            omega
          exact_mod_cast this
        have hordF₁_ge1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt (fun u ↦ F₁ u - b j₀) z := by
          lift meromorphicOrderAt (fun u ↦ F₁ u - b j₀) z to ℤ
            using (hF₁.sub_const (b j₀)).meromorphicOrderAt_ne_top z with d hd
          have : 1 ≤ d := by
            have : 0 < d := by exact_mod_cast hordF₁
            omega
          exact_mod_cast this
        rw [hsub]
        exact (le_min hordF₁_ge1 hordG₁_neg).trans
          (meromorphicOrderAt_add ((hF₁.sub_const (b j₀)).meromorphic z)
            ((hG₁.sub_const (b j₀)).meromorphic z).neg)
      have hD_ge1 : 1 ≤ valueDivisor D 0 z := by
        rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_apply hDm.meromorphicOn (mem_univ z)]
        lift meromorphicOrderAt D z to ℤ using hD_ntop z with d hd
        have : 1 ≤ d := by exact_mod_cast hordD
        simp only [WithTop.untop₀_coe]; omega
      have hother0 : ∀ j : Fin 4, j ≠ j₀ → (valueDivisor F₁ (b j)).truncate₁ z = 0 :=
        fun j hjj₀ ↦ by
          by_contra hne0
          have hpos_j : 0 < valueMultiplicity F₁ (b j) z := by
            change min (valueDivisor F₁ (b j) z) 1 ≠ 0 at hne0
            rw [← natCast_valueMultiplicity] at hne0
            omega
          have hord_j := hpos_ord F₁ hF₁ (b j) hpos_j
          have hconst_pos : 0 < meromorphicOrderAt (fun _ : ℂ ↦ (b j - b j₀ : ℂ)) z := by
            have hdiff : (fun _ : ℂ ↦ b j - b j₀) =
                (fun u ↦ F₁ u - b j₀) + fun u ↦ -(F₁ u - b j) := by ext u; dsimp; ring
            have hneg_j : 0 < meromorphicOrderAt (fun u ↦ -(F₁ u - b j)) z := by
              change 0 < meromorphicOrderAt (-(fun u ↦ F₁ u - b j)) z
              rwa [← meromorphicOrderAt_neg]
            rw [hdiff]
            exact (lt_min hordF₁ hneg_j).trans_le
              (meromorphicOrderAt_add ((hF₁.sub_const (b j₀)).meromorphic z)
                ((hF₁.sub_const (b j)).meromorphic z).neg)
          have hbj_ne : b j - b j₀ ≠ 0 := sub_ne_zero.mpr (hb.ne hjj₀)
          have hord_c0 : meromorphicOrderAt (fun _ : ℂ ↦ (b j - b j₀ : ℂ)) z = (0 : ℤ) := by
            rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
            exact ⟨_, analyticAt_const, hbj_ne, Eventually.of_forall fun _ ↦ by simp⟩
          rw [hord_c0] at hconst_pos
          exact lt_irrefl 0 hconst_pos
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ hother0 j hne)
        (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)]
      have htr_le1 : (valueDivisor F₁ (b j₀)).truncate₁ z ≤ 1 := by
        change min _ 1 ≤ 1; omega
      exact htr_le1.trans hD_ge1
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by
        change min (valueDivisor F₁ (b j) z) 1 = 0
        rw [← natCast_valueMultiplicity]
        have : valueMultiplicity F₁ (b j) z = 0 := Nat.eq_zero_of_le_zero (hex j)
        simp [this]]
      exact valueDivisor_nonneg D 0 z
  set C_inv := max |Real.log ‖D 0‖| |Real.log ‖meromorphicTrailingCoeffAt D 0‖|
  refine ⟨C_inv + Real.log 2, by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
    fun r hr1 ↦ ?_⟩
  have hN_le := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  simp only [map_sum, Finset.sum_apply, logCounting_truncate_valueDivisor,
    logCounting_valueDivisor] at hN_le
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hDm (R := r))).1
  have hN0_le_T : logCounting D 0 r ≤ characteristic D⁻¹ ⊤ r := by
    have hp : 0 ≤ proximity D⁻¹ ⊤ r := proximity_nonneg r
    rw [← logCounting_inv]
    simp only [characteristic, Pi.add_apply]; linarith
  have hTD_le : characteristic D ⊤ r ≤
      characteristic F₁ ⊤ r + characteristic G₁ ⊤ r + Real.log 2 := by
    let g : Fin 2 → ℂ → ℂ := ![F₁, fun z ↦ -G₁ z]
    have hg_m : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Meromorphic (g i) := fun i _ ↦ by
      fin_cases i
      · exact hF₁.meromorphic
      · exact hG₁.meromorphic.fun_neg
    have hD_eq : D = ∑ i ∈ (Finset.univ : Finset (Fin 2)), g i := by
      ext z; simp [D, Fin.sum_univ_two, g, sub_eq_add_neg]
    have hprox_le := proximity_sum_top_le (Finset.univ : Finset (Fin 2)) g hg_m r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Pi.add_apply, g] at hprox_le
    have hprox_neg : proximity (fun z ↦ -G₁ z) ⊤ r = proximity G₁ ⊤ r := by
      rw [proximity_top, proximity_top]; congr 1; ext x; rw [norm_neg]
    have hpole_le : valueDivisor D ⊤ ≤ valueDivisor F₁ ⊤ + valueDivisor G₁ ⊤ := fun z ↦ by
      change valueDivisor D ⊤ z ≤ valueDivisor F₁ ⊤ z + valueDivisor G₁ ⊤ z
      rw [valueDivisor_top, valueDivisor_top,
        valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.negPart_apply, negPart_def, negPart_def, negPart_def,
        divisor_apply hDm.meromorphicOn (mem_univ z),
        divisor_apply hF₁.meromorphic.meromorphicOn (mem_univ z),
        divisor_apply hG₁.meromorphic.meromorphicOn (mem_univ z)]
      lift meromorphicOrderAt D z to ℤ using hD_ntop z with dD hdD
      lift meromorphicOrderAt F₁ z to ℤ using hF₁.meromorphicOrderAt_ne_top z with dF hdF
      lift meromorphicOrderAt G₁ z to ℤ using hG₁.meromorphicOrderAt_ne_top z with dG hdG
      have hmin : min ((dF : WithTop ℤ)) ((dG : WithTop ℤ)) ≤ (dD : WithTop ℤ) := by
        have hsub : D = F₁ + fun z ↦ -G₁ z := by ext u; simp [D, sub_eq_add_neg]
        have hord_neg : meromorphicOrderAt (fun u ↦ -G₁ u) z = (dG : WithTop ℤ) := by
          change meromorphicOrderAt (-G₁) z = _
          rw [← meromorphicOrderAt_neg, ← hdG]
        rw [hdD, hdF, ← hord_neg, hsub]
        exact meromorphicOrderAt_add (hF₁.meromorphic z) (hG₁.meromorphic z).neg
      have hmin_int : min dF dG ≤ dD := by exact_mod_cast hmin
      simp only [WithTop.untop₀_coe]
      omega
    have hN_top := Function.locallyFinsuppWithin.logCounting_le hpole_le hr1
    simp only [map_add, Pi.add_apply, logCounting_valueDivisor] at hN_top
    have h1 : characteristic D ⊤ r = proximity D ⊤ r + logCounting D ⊤ r := rfl
    have h2 : characteristic F₁ ⊤ r = proximity F₁ ⊤ r + logCounting F₁ ⊤ r := rfl
    have h3 : characteristic G₁ ⊤ r = proximity G₁ ⊤ r + logCounting G₁ ⊤ r := rfl
    have hD_add : D = F₁ + fun z ↦ -G₁ z := by ext z; simp [D, sub_eq_add_neg]
    have hsum_prox_eq : proximity D ⊤ r = proximity (F₁ + fun z ↦ -G₁ z) ⊤ r := by rw [hD_add]
    linarith
  dsimp only [C_inv]
  linarith

/-! ### Section 2: Rational Four-Value IM Uniqueness (`\label{lem3.12}`) -/

private lemma sharesIM_inv_sub {f g : ℂ → ℂ} {v : WithTop ℂ} (c : ℂ) (hvc : v ≠ (c : WithTop ℂ))
    (hshare : SharesIM v f g) :
    SharesIM (mobiusTarget c v) (fun u ↦ (f u - c)⁻¹) (fun u ↦ (g u - c)⁻¹) := by
  obtain ⟨hf, hg, hiff⟩ := sharesIM_iff.mp hshare
  refine sharesIM_iff.mpr ⟨(hf.sub_const c).inv, (hg.sub_const c).inv, fun z ↦ ?_⟩
  rw [valueMultiplicity_inv_sub_pos_iff hf c hvc z, valueMultiplicity_inv_sub_pos_iff hg c hvc z]
  exact hiff z

private lemma eventuallyEq_of_inv_sub_eventuallyEq {f g : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hg : IsNonConstantMeromorphic g) (c : ℂ)
    (heq : (fun u ↦ (f u - c)⁻¹) =ᶠ[codiscrete ℂ] fun u ↦ (g u - c)⁻¹) :
    f =ᶠ[codiscrete ℂ] g := by
  filter_upwards [heq,
    (hf.sub_const c).meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ (hf.sub_const c).meromorphicOrderAt_ne_top z,
    (hg.sub_const c).meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ (hg.sub_const c).meromorphicOrderAt_ne_top z] with z hz _ _
  have hsub : f z - c = g z - c := inv_injective hz
  exact sub_left_injective hsub

private lemma truncatedLogCounting_eq_of_sharesIM {F G : ℂ → ℂ} {v : WithTop ℂ}
    (hshare : SharesIM v F G) (r : ℝ) :
    truncatedLogCounting F v r = truncatedLogCounting G v r := by
  have hiff := (sharesIM_iff.mp hshare).2.2
  suffices hdiv_eq : (valueDivisor F v).truncate₁ = (valueDivisor G v).truncate₁ by
    rw [← logCounting_truncate_valueDivisor, ← logCounting_truncate_valueDivisor, hdiv_eq]
  ext z
  change min (valueDivisor F v z) 1 = min (valueDivisor G v z) 1
  rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity]
  by_cases hp : 0 < valueMultiplicity F v z
  · have hpG : 0 < valueMultiplicity G v z := (hiff z).mp hp
    have h1 : (1 : ℤ) ≤ (valueMultiplicity F v z : ℤ) := Nat.one_le_cast.mpr hp
    have h2 : (1 : ℤ) ≤ (valueMultiplicity G v z : ℤ) := Nat.one_le_cast.mpr hpG
    omega
  · have h0F : valueMultiplicity F v z = 0 := by omega
    have h0G : valueMultiplicity G v z = 0 := by
      by_contra hne; exact hp ((hiff z).mpr (Nat.pos_of_ne_zero hne))
    simp [h0F, h0G]

private lemma isRationalFunction_sub_const {h : ℂ → ℂ} (hh : IsRationalFunction h) (c : ℂ) :
    IsRationalFunction (fun z ↦ h z - c) := by
  obtain ⟨q, hq⟩ := (isRationalFunction_def h).mp hh
  rw [isRationalFunction_def]
  refine ⟨q - algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c), ?_⟩
  filter_upwards [hq, evalRatFunc_sub_eventuallyEq q
    (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c))] with z hqz hsz
  rw [hsz, evalRatFunc_algebraMap, Polynomial.eval_C, hqz]

private lemma isRationalFunction_inv {h : ℂ → ℂ} (hh : IsRationalFunction h) :
    IsRationalFunction (fun z ↦ (h z)⁻¹) := by
  obtain ⟨q, hq⟩ := (isRationalFunction_def h).mp hh
  rw [isRationalFunction_def]
  refine ⟨q⁻¹, ?_⟩
  filter_upwards [hq, evalRatFunc_inv_eventuallyEq q] with z hqz hiz
  rw [hiz, hqz]

/-- For any non-constant rational function `h` and `z₀ : ℂ`,
`proximity (fun z ↦ (z - z₀) * logDeriv h z) ⊤` is uniformly bounded at `+∞`. -/
private lemma isBigO_proximity_sub_mul_logDeriv_one_of_rational {h : ℂ → ℂ}
    (hh_nc : IsNonConstantMeromorphic h) (hh_rat : IsRationalFunction h) (z₀ : ℂ) :
    ∃ K ≥ (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ ⦃r : ℝ⦄, R₀ ≤ r →
      proximity (fun z ↦ (z - z₀) * logDeriv h z) ⊤ r ≤ K := by
  obtain ⟨q, hq⟩ := (isRationalFunction_def h).mp hh_rat
  have hq0 : q ≠ 0 := fun h0 ↦ by
    subst h0
    exact hh_nc.not_eventuallyEq_const ⟨0, hq.trans (Eventually.of_forall evalRatFunc_zero)⟩
  set p := q.num
  set d := q.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hq0
  have hd0 : d ≠ 0 := RatFunc.denom_ne_zero q
  let A : ℂ[X] :=
    (Polynomial.X - Polynomial.C z₀) * (Polynomial.derivative p * d - p * Polynomial.derivative d)
  let B : ℂ[X] := p * d
  have hB0 : B ≠ 0 := mul_ne_zero hp0 hd0
  have hdeg_le : A.degree ≤ B.degree := by
    by_cases hnum0 : Polynomial.derivative p * d - p * Polynomial.derivative d = 0
    · simp [A, hnum0]
    · have hsub_deg : (Polynomial.derivative p * d - p * Polynomial.derivative d).natDegree + 1 ≤
          p.natDegree + d.natDegree := by
        have hne_pd : p.natDegree + d.natDegree ≠ 0 := by
          by_contra h00
          have hp_deg0 : p.natDegree = 0 := by omega
          have hd_deg0 : d.natDegree = 0 := by omega
          have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero hp_deg0
          have hd_eq := Polynomial.eq_C_of_natDegree_eq_zero hd_deg0
          have hconst : h =ᶠ[codiscrete ℂ] fun _ ↦ p.coeff 0 / d.coeff 0 := by
            refine hq.trans (Eventually.of_forall fun z ↦ ?_)
            rw [evalRatFunc_def]
            change p.eval z / d.eval z = _
            rw [hp_eq, hd_eq]
            simp
          exact hh_nc.not_eventuallyEq_const ⟨_, hconst⟩
        have h1 : Polynomial.derivative p * d = 0 ∨
            (Polynomial.derivative p * d).natDegree + 1 ≤ p.natDegree + d.natDegree := by
          by_cases hdp0 : Polynomial.derivative p = 0
          · exact Or.inl (by simp [hdp0])
          · right
            have hlt : (Polynomial.derivative p).natDegree < p.natDegree :=
              Polynomial.natDegree_derivative_lt fun hp0' ↦ hdp0
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hp0']; simp)
            rw [Polynomial.natDegree_mul hdp0 hd0]; omega
        have h2 : p * Polynomial.derivative d = 0 ∨
            (p * Polynomial.derivative d).natDegree + 1 ≤ p.natDegree + d.natDegree := by
          by_cases hdd0 : Polynomial.derivative d = 0
          · exact Or.inl (by simp [hdd0])
          · right
            have hlt : (Polynomial.derivative d).natDegree < d.natDegree :=
              Polynomial.natDegree_derivative_lt fun hd0' ↦ hdd0
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0']; simp)
            rw [Polynomial.natDegree_mul hp0 hdd0]; omega
        have hmax := Polynomial.natDegree_sub_le (Polynomial.derivative p * d)
          (p * Polynomial.derivative d)
        rcases h1 with h10 | h1le <;> rcases h2 with h20 | h2le
        · exact absurd (by simp [h10, h20]) hnum0
        · rw [h10, zero_sub, Polynomial.natDegree_neg]; exact h2le
        · rw [h20, sub_zero]; exact h1le
        · omega
      have hA_ndeg : A.natDegree ≤ B.natDegree := by
        dsimp [A, B]
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hnum0,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hp0 hd0]
        omega
      exact (Polynomial.degree_le_of_natDegree_le hA_ndeg).trans_eq
        (Polynomial.degree_eq_natDegree hB0).symm
  let dB := B.natDegree
  let SA : ℝ := ∑ i ∈ Finset.range (dB + 1), ‖A.coeff i‖
  let SB : ℝ := ∑ i ∈ Finset.range dB, ‖B.coeff i‖
  let b_lead : ℝ := ‖B.leadingCoeff‖
  have hb_pos : 0 < b_lead := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hB0)
  have hndeg : A.natDegree ≤ dB := Polynomial.natDegree_le_natDegree hdeg_le
  set K_val := 2 * SA / b_lead
  set R₀ := max 1 (2 * SB / b_lead + 1)
  have hquot_bd : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖A.eval z / B.eval z‖ ≤ K_val := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz
    have hzB : 2 * SB / b_lead + 1 ≤ ‖z‖ := (le_max_right 1 _).trans hz
    have hA_le : ‖A.eval z‖ ≤ SA * ‖z‖ ^ dB := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hndeg) z]
      calc ‖∑ i ∈ Finset.range (dB + 1), A.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range (dB + 1), ‖A.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (dB + 1), ‖A.coeff i‖ * ‖z‖ ^ dB := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
              (norm_nonneg _)
        _ = SA * ‖z‖ ^ dB := (Finset.sum_mul _ _ _).symm
    have hB_ge : b_lead / 2 * ‖z‖ ^ dB ≤ ‖B.eval z‖ := by
      have hB_sum : B.eval z =
          ∑ i ∈ Finset.range dB, B.coeff i * z ^ i + B.leadingCoeff * z ^ dB := by
        simpa [dB, Polynomial.coeff_natDegree] using
          (B.eval_eq_sum_range z).trans (Finset.sum_range_succ _ B.natDegree)
      rw [hB_sum]
      rcases Nat.eq_zero_or_pos dB with hd0' | hd_pos
      · rw [hd0']
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
        change b_lead / 2 ≤ b_lead; linarith
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        have hrem : ‖∑ i ∈ Finset.range dB, B.coeff i * z ^ i‖ ≤ SB * ‖z‖ ^ m := by
          calc ‖∑ i ∈ Finset.range dB, B.coeff i * z ^ i‖
              ≤ ∑ i ∈ Finset.range dB, ‖B.coeff i * z ^ i‖ := norm_sum_le _ _
            _ ≤ ∑ i ∈ Finset.range dB, ‖B.coeff i‖ * ‖z‖ ^ m := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                rw [norm_mul, norm_pow]
                have hid : i ≤ m := by have := Finset.mem_range.mp hi; omega
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hid) (norm_nonneg _)
            _ = SB * ‖z‖ ^ m := (Finset.sum_mul _ _ _).symm
        have hSB_le : SB ≤ b_lead / 2 * ‖z‖ := by
          have := (div_le_iff₀ hb_pos).mp (by linarith : 2 * SB / b_lead ≤ ‖z‖)
          linarith
        have hrem2 : SB * ‖z‖ ^ m ≤ b_lead / 2 * ‖z‖ ^ dB := by
          rw [hm, pow_succ']
          calc SB * ‖z‖ ^ m ≤ (b_lead / 2 * ‖z‖) * ‖z‖ ^ m :=
                mul_le_mul_of_nonneg_right hSB_le (by positivity)
            _ = b_lead / 2 * (‖z‖ * ‖z‖ ^ m) := by ring
        have htri := norm_sub_norm_le (B.leadingCoeff * z ^ dB)
          (-(∑ i ∈ Finset.range dB, B.coeff i * z ^ i))
        simp only [sub_neg_eq_add, norm_neg] at htri
        rw [add_comm] at htri
        have hlead_norm : ‖B.leadingCoeff * z ^ dB‖ = b_lead * ‖z‖ ^ dB := by
          rw [norm_mul, norm_pow]
        linarith
    have hzd_pos : 0 < ‖z‖ ^ dB := pow_pos (zero_lt_one.trans_le hz1) dB
    have hB_pos : 0 < ‖B.eval z‖ := lt_of_lt_of_le (by positivity) hB_ge
    rw [norm_div, div_le_iff₀ hB_pos]
    have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖A.eval z‖ ≤ SA * ‖z‖ ^ dB := hA_le
      _ = K_val * (b_lead / 2 * ‖z‖ ^ dB) := by dsimp [K_val]; field_simp [hb_pos.ne']
      _ ≤ K_val * ‖B.eval z‖ := mul_le_mul_of_nonneg_left hB_ge (by dsimp [K_val]; positivity)
  have hcod_eq : (fun z ↦ (z - z₀) * logDeriv h z) =ᶠ[codiscrete ℂ]
      fun z ↦ A.eval z / B.eval z := by
    have hB_cod : ∀ᶠ z : ℂ in codiscrete ℂ, B.eval z ≠ 0 := by
      rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
      intro z
      have hfin : ({w : ℂ | B.eval w = 0} \ {z}).Finite :=
        (B.roots.toFinset.finite_toSet.subset fun w hw ↦ by
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB0]; exact hw).subset sdiff_subset
      exact mem_of_superset
        (inter_mem_nhdsWithin _ (hfin.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
        fun w ⟨hwz, hwc⟩ h0 ↦ hwc ⟨h0, hwz⟩
    have hqd : h =ᶠ[codiscrete ℂ] fun z ↦ p.eval z / d.eval z :=
      hq.trans (Eventually.of_forall (evalRatFunc_def q))
    filter_upwards [hqd, deriv_congr_codiscrete hqd, hB_cod] with z hhz hdhz hBz
    have hpd : p.eval z * d.eval z ≠ 0 := by simpa [B, Polynomial.eval_mul] using hBz
    have hpz : p.eval z ≠ 0 := left_ne_zero_of_mul hpd
    have hdz : d.eval z ≠ 0 := right_ne_zero_of_mul hpd
    have hd_quot : deriv (fun u ↦ p.eval u / d.eval u) z =
        ((Polynomial.derivative p).eval z * d.eval z -
          p.eval z * (Polynomial.derivative d).eval z) / (d.eval z) ^ 2 := by
      exact ((p.hasDerivAt z).fun_div (d.hasDerivAt z) hdz).deriv
    rw [logDeriv_apply, hhz, hdhz, hd_quot]
    simp only [A, B, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    field_simp [hpz, hdz]
  refine ⟨log⁺ K_val, posLog_nonneg, R₀, le_max_left 1 _, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left 1 _).trans hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rw [proximity_congr_codiscrete hcod_eq hr0, proximity_top]
  have hAB_m : Meromorphic (fun z ↦ A.eval z / B.eval z) :=
    Meromorphic.fun_div (fun z ↦ (A.differentiable.analyticAt z).meromorphicAt)
      (fun z ↦ (B.differentiable.analyticAt z).meromorphicAt)
  have hint := hAB_m.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
  have hmono := circleAverage_mono hint (circleIntegrable_const (log⁺ K_val) 0 r) fun z hz ↦ by
    have hzr : ‖z‖ = r := by simpa [abs_of_pos (zero_lt_one.trans_le hr1)] using hz
    exact posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
      (hquot_bd z (hr.trans_eq hzr.symm))
  rwa [circleAverage_const] at hmono

/-- Sharpened Second Main Theorem for a non-constant rational function `F₁` on `S : Finset ℂ`,
extracting the `+ Real.log r` term via `z ↦ (z - z₀) * deriv F₁ z` at a pole-free basepoint `z₀`:
`((#S : ℝ) - 1) * characteristic F₁ ⊤ r + Real.log r ≤ truncatedLogCounting F₁ ⊤ r +
∑ a ∈ S, truncatedLogCounting F₁ a r + C`. -/
private lemma rational_secondMainTheorem_add_log {F₁ : ℂ → ℂ}
    (hF₁ : IsNonConstantMeromorphic F₁) (hF₁_rat : IsRationalFunction F₁) (S : Finset ℂ) :
    ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ ⦃r : ℝ⦄, R₀ ≤ r →
      ((#S : ℝ) - 1) * characteristic F₁ ⊤ r + Real.log r ≤
        truncatedLogCounting F₁ ⊤ r + ∑ a ∈ S, truncatedLogCounting F₁ a r + C := by
  classical
  obtain ⟨q, hq⟩ := (isRationalFunction_def F₁).mp hF₁_rat
  let z₀ : ℂ := (((∑ w ∈ q.denom.roots.toFinset, ‖w‖) + 1 : ℝ) : ℂ)
  have hsum_nn : 0 ≤ ∑ w ∈ q.denom.roots.toFinset, ‖w‖ :=
    Finset.sum_nonneg fun w _ ↦ norm_nonneg w
  have hz₀_norm : ‖z₀‖ = (∑ w ∈ q.denom.roots.toFinset, ‖w‖) + 1 := by
    dsimp [z₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz₀_ge1 : 1 ≤ ‖z₀‖ := by linarith
  have hden_z₀ : q.denom.eval z₀ ≠ 0 := fun h0 ↦ by
    have hmem : z₀ ∈ q.denom.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots (RatFunc.denom_ne_zero q)).mpr h0)
    have hle : ‖z₀‖ ≤ ∑ w ∈ q.denom.roots.toFinset, ‖w‖ :=
      Finset.single_le_sum (fun w _ ↦ norm_nonneg w) hmem
    linarith
  have han_q : AnalyticAt ℂ (evalRatFunc q) z₀ := by
    rw [show evalRatFunc q = fun x ↦ q.num.eval x / q.denom.eval x from funext (evalRatFunc_def q)]
    exact (q.num.differentiable.analyticAt z₀).fun_div
      (q.denom.differentiable.analyticAt z₀) hden_z₀
  have hord_df_z₀ : 0 ≤ meromorphicOrderAt (deriv F₁) z₀ := by
    have hd_congr : deriv F₁ =ᶠ[𝓝[≠] z₀] deriv (evalRatFunc q) :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp (deriv_congr_codiscrete hq) z₀
    rw [meromorphicOrderAt_congr hd_congr]
    exact han_q.deriv.meromorphicOrderAt_nonneg
  have hFm := hF₁.meromorphic
  have hd_nz : ¬ (deriv F₁ =ᶠ[codiscrete ℂ] 0) := fun hd ↦
    hF₁.not_eventuallyEq_const
      (eventuallyEq_const_of_meromorphic_of_deriv_eventuallyEq_zero hFm hd)
  have hd_ntop : ∀ z, meromorphicOrderAt (deriv F₁) z ≠ ⊤ := fun z htop ↦
    hd_nz ((hFm.deriv.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  let linFactor : ℂ → ℂ := fun z ↦ z - z₀
  have hlin_an : ∀ z : ℂ, AnalyticAt ℂ linFactor z :=
    fun z ↦ (analyticAt_id (z := z)).sub analyticAt_const
  have hlin_m : Meromorphic linFactor := fun z ↦ (hlin_an z).meromorphicAt
  have hlin_ord_z₀ : meromorphicOrderAt linFactor z₀ = (1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (hlin_m z₀)]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
      Eventually.of_forall fun w ↦ by simp [linFactor]⟩
  have hlin_ord_ne : ∀ z ≠ z₀, meromorphicOrderAt linFactor z = (0 : ℤ) := fun z hz ↦ by
    rw [meromorphicOrderAt_eq_int_iff (hlin_m z)]
    exact ⟨linFactor, hlin_an z, sub_ne_zero.mpr hz, Eventually.of_forall fun w ↦ by simp⟩
  have hlin_ntop : ∀ z, meromorphicOrderAt linFactor z ≠ ⊤ := fun z ↦ by
    by_cases hz : z = z₀
    · subst hz; rw [hlin_ord_z₀]; exact WithTop.coe_ne_top
    · rw [hlin_ord_ne z hz]; exact WithTop.coe_ne_top
  set Hd : ℂ → ℂ := fun z ↦ (z - z₀) * deriv F₁ z
  have hHd_m : Meromorphic Hd := hlin_m.fun_mul hFm.deriv
  have hHd_ntop : ∀ z, meromorphicOrderAt Hd z ≠ ⊤ := fun z ↦ by
    have hmul : meromorphicOrderAt Hd z =
        meromorphicOrderAt linFactor z + meromorphicOrderAt (deriv F₁) z :=
      meromorphicOrderAt_mul (hlin_m z) (hFm.deriv z)
    rw [hmul]
    exact WithTop.add_ne_top.mpr ⟨hlin_ntop z, hd_ntop z⟩
  obtain ⟨K₀, hK₀, R₀, hR₀1, hbd₀⟩ :=
    isBigO_proximity_sub_mul_logDeriv_one_of_rational hF₁ hF₁_rat z₀
  have hex_a : ∀ a : ℂ, ∃ K ≥ (0 : ℝ), ∃ R ≥ (1 : ℝ), ∀ ⦃r : ℝ⦄, R ≤ r →
      proximity (fun z ↦ (z - z₀) * logDeriv (fun w ↦ F₁ w - a) z) ⊤ r ≤ K := fun a ↦
    isBigO_proximity_sub_mul_logDeriv_one_of_rational
      (hF₁.sub_const a) (isRationalFunction_sub_const hF₁_rat a) z₀
  choose Ka hKa0 Ra hRa1 hKa_bd using hex_a
  obtain ⟨C₁, hC₁⟩ := Real.exists_sum_posLog_inv_norm_sub_le (𝕜 := ℂ) S
  set C₁' := max C₁ 0
  set C_Hd := max |Real.log ‖Hd 0‖| |Real.log ‖meromorphicTrailingCoeffAt Hd 0‖|
  let C_shift (a : ℂ) : ℝ :=
    max |Real.log ‖F₁ 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ F₁ w - a) 0‖| +
      log⁺ ‖a‖ + Real.log 2
  have hC_shift_nn : ∀ a : ℂ, 0 ≤ C_shift a := fun a ↦ by
    dsimp [C_shift]
    positivity [abs_nonneg (Real.log ‖F₁ 0 - a‖), posLog_nonneg (x := ‖a‖),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hlog_z₀_nn : 0 ≤ Real.log ‖z₀‖ := Real.log_nonneg hz₀_ge1
  set C_tot := C₁' + C_Hd + K₀ + Real.log ‖z₀‖ + max (Real.log (#S : ℝ)) 0 +
    ∑ a ∈ S, (Ka a + C_shift a)
  have hC_tot_nn : 0 ≤ C_tot := by
    dsimp [C_tot, C₁', C_Hd]
    have hsum_nn' : 0 ≤ ∑ a ∈ S, (Ka a + C_shift a) :=
      Finset.sum_nonneg fun a _ ↦ add_nonneg (hKa0 a) (hC_shift_nn a)
    positivity [abs_nonneg (Real.log ‖Hd 0‖)]
  let R_all : ℝ := max (max R₀ ‖z₀‖) (∑ a ∈ S, Ra a + 1)
  have hR_all_R₀ : R₀ ≤ R_all := (le_max_left R₀ ‖z₀‖).trans (le_max_left _ _)
  have hR_all_z₀ : ‖z₀‖ ≤ R_all := (le_max_right R₀ ‖z₀‖).trans (le_max_left _ _)
  have hR_all_1 : 1 ≤ R_all := hR₀1.trans hR_all_R₀
  have hR_all_Ra : ∀ a ∈ S, Ra a ≤ R_all := fun a haS ↦ by
    have hle_sum : Ra a ≤ ∑ b ∈ S, Ra b :=
      Finset.single_le_sum (fun b _ ↦ zero_le_one.trans (hRa1 b)) haS
    exact (hle_sum.trans (by linarith)).trans (le_max_right _ _)
  refine ⟨C_tot, hC_tot_nn, R_all, hR_all_1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := hR_all_1.trans hr
  have hrz₀ : ‖z₀‖ ≤ r := hR_all_z₀.trans hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  let Φ : ℂ → ℂ := fun z ↦ ∑ a ∈ S, (F₁ z - a)⁻¹
  have hΦm : Meromorphic Φ := Meromorphic.fun_sum fun a _ ↦ (hFm.fun_sub (Meromorphic.const a)).inv
  have h_sum_prox : ∑ a ∈ S, proximity F₁ a r ≤ proximity Φ ⊤ r + C₁' := by
    have hint_a : ∀ a ∈ S, CircleIntegrable (fun z ↦ log⁺ ‖F₁ z - a‖⁻¹) 0 r := fun a _ ↦ by
      have hm := ((hFm.fun_sub (Meromorphic.const a)).fun_inv
        ).meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
      simpa only [norm_inv] using hm
    have hint_Φ : CircleIntegrable (fun z ↦ log⁺ ‖Φ z‖) 0 r :=
      hΦm.meromorphicOn.circleIntegrable_posLog_norm
    have hmono := circleAverage_mono (CircleIntegrable.sum S hint_a)
      (hint_Φ.add (circleIntegrable_const C₁' 0 r)) fun z _ ↦ by
      simpa only [Finset.sum_apply, Pi.add_apply] using
        (hC₁ (F₁ z)).trans (add_le_add_right (le_max_left C₁ 0) _)
    rw [circleAverage_sum hint_a, circleAverage_add hint_Φ (circleIntegrable_const C₁' 0 r),
      circleAverage_const] at hmono
    simpa only [proximity_coe, proximity_top] using hmono
  have hΦ_fac : Φ =ᶠ[codiscrete ℂ]
      Hd⁻¹ * ∑ a ∈ S, fun z ↦ (z - z₀) * logDeriv (fun w ↦ F₁ w - a) z := by
    filter_upwards [hHd_m.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hHd_ntop z] with z hHdz
    have hzz₀ : z - z₀ ≠ 0 := fun h ↦ hHdz (by simp [Hd, h])
    have hdfz : deriv F₁ z ≠ 0 := fun h ↦ hHdz (by simp [Hd, h])
    simp only [Φ, Hd, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, logDeriv_apply,
      deriv_sub_const]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp [hzz₀, hdfz]
  have hΦ_prox : proximity Φ ⊤ r ≤
      proximity Hd 0 r + ∑ a ∈ S, Ka a + max (Real.log (#S : ℝ)) 0 := by
    rw [proximity_congr_codiscrete hΦ_fac hr0]
    have hg_m : ∀ a ∈ S, Meromorphic (fun z ↦ (z - z₀) * logDeriv (fun w ↦ F₁ w - a) z) :=
      fun a _ ↦ hlin_m.fun_mul (hFm.fun_sub (Meromorphic.const a)).logDeriv
    have h1 := proximity_mul_top_le hHd_m.inv (Meromorphic.sum hg_m) r
    have h2 := proximity_sum_top_le S
      (fun a z ↦ (z - z₀) * logDeriv (fun w ↦ F₁ w - a) z) hg_m r
    rw [proximity_inv] at h1
    simp only [Pi.add_apply, Finset.sum_apply] at h1 h2
    have hsum_Ka : ∑ a ∈ S, proximity (fun z ↦ (z - z₀) * logDeriv (fun w ↦ F₁ w - a) z) ⊤ r ≤
        ∑ a ∈ S, Ka a :=
      Finset.sum_le_sum fun a haS ↦ hKa_bd a ((hR_all_Ra a haS).trans hr)
    have hlogS : Real.log (#S : ℝ) ≤ max (Real.log (#S : ℝ)) 0 := le_max_left _ _
    linarith
  have hHd_zero_ge : Real.log r - Real.log ‖z₀‖ + logCounting (deriv F₁) 0 r ≤
      logCounting Hd 0 r := by
    have hdiv : Function.locallyFinsuppWithin.single z₀ 1 + valueDivisor (deriv F₁) 0 ≤
        valueDivisor Hd 0 := fun z ↦ by
      change Function.locallyFinsuppWithin.single z₀ 1 z + valueDivisor (deriv F₁) 0 z ≤
        valueDivisor Hd 0 z
      rw [valueDivisor_zero, valueDivisor_zero,
        Function.locallyFinsuppWithin.posPart_apply,
        Function.locallyFinsuppWithin.posPart_apply, posPart_def, posPart_def,
        divisor_apply hFm.deriv.meromorphicOn (mem_univ z),
        divisor_apply hHd_m.meromorphicOn (mem_univ z)]
      have hmul : meromorphicOrderAt Hd z =
          meromorphicOrderAt linFactor z + meromorphicOrderAt (deriv F₁) z :=
        meromorphicOrderAt_mul (hlin_m z) (hFm.deriv z)
      lift meromorphicOrderAt (deriv F₁) z to ℤ using hd_ntop z with md hmd
      by_cases hz : z = z₀
      · subst hz
        have hmd_nn : 0 ≤ md := by
          rw [← hmd] at hord_df_z₀; exact_mod_cast hord_df_z₀
        have hHd_ord : meromorphicOrderAt Hd z₀ = ((1 + md : ℤ) : WithTop ℤ) := by
          rw [hmul, hlin_ord_z₀]; exact (WithTop.coe_add 1 md).symm
        rw [hHd_ord, Function.locallyFinsuppWithin.single_apply]
        simp only [↓reduceIte, WithTop.untop₀_coe]
        omega
      · have hHd_ord : meromorphicOrderAt Hd z = ((0 + md : ℤ) : WithTop ℤ) := by
          rw [hmul, hlin_ord_ne z hz]; exact (WithTop.coe_add 0 md).symm
        rw [hHd_ord, Function.locallyFinsuppWithin.single_apply, ite_eq_right_iff.mpr
          fun h ↦ absurd h hz]
        simp only [WithTop.untop₀_coe]
        omega
    have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
    simp only [map_add, Pi.add_apply, logCounting_valueDivisor,
      Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hrz₀,
      Int.cast_one, one_mul] at hle
    exact hle
  have hHd_top_le : logCounting Hd ⊤ r ≤ logCounting F₁ ⊤ r + truncatedLogCounting F₁ ⊤ r := by
    have hdiv_top : valueDivisor Hd ⊤ ≤ valueDivisor (deriv F₁) ⊤ := fun z ↦ by
      rw [valueDivisor_top, valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.negPart_apply, negPart_def, negPart_def,
        divisor_apply hHd_m.meromorphicOn (mem_univ z),
        divisor_apply hFm.deriv.meromorphicOn (mem_univ z)]
      have hmul : meromorphicOrderAt Hd z =
          meromorphicOrderAt linFactor z + meromorphicOrderAt (deriv F₁) z :=
        meromorphicOrderAt_mul (hlin_m z) (hFm.deriv z)
      lift meromorphicOrderAt linFactor z to ℤ using hlin_ntop z with ml hml
      lift meromorphicOrderAt (deriv F₁) z to ℤ using hd_ntop z with md hmd
      have hml_nn : 0 ≤ ml := by
        have hnn := (hlin_an z).meromorphicOrderAt_nonneg
        rw [← hml] at hnn; exact_mod_cast hnn
      have hHd_ord : meromorphicOrderAt Hd z = ((ml + md : ℤ) : WithTop ℤ) := by
        rw [hmul]; exact (WithTop.coe_add ml md).symm
      rw [hHd_ord]
      simp only [WithTop.untop₀_coe]
      omega
    have hle := Function.locallyFinsuppWithin.logCounting_le hdiv_top hr1
    simp only [logCounting_valueDivisor] at hle
    linarith [logCounting_deriv_top_eq hFm r]
  have hHd_prox_le : proximity Hd ⊤ r ≤ K₀ + proximity F₁ ⊤ r := by
    have hHd_fac : Hd =ᶠ[codiscrete ℂ] (fun z ↦ (z - z₀) * logDeriv F₁ z) * F₁ := by
      filter_upwards [hFm.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ hF₁.meromorphicOrderAt_ne_top z] with z hFz
      simp only [Hd, Pi.mul_apply, logDeriv_apply]
      field_simp [hFz]
    rw [proximity_congr_codiscrete hHd_fac hr0]
    have hmul_prox := proximity_mul_top_le (hlin_m.fun_mul hFm.logDeriv) hFm r
    simp only [Pi.add_apply] at hmul_prox
    linarith [hbd₀ (hR_all_R₀.trans hr)]
  have hfmt_Hd : proximity Hd 0 r + logCounting Hd 0 r ≤
      characteristic F₁ ⊤ r + truncatedLogCounting F₁ ⊤ r + K₀ + C_Hd := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hHd_m (R := r))).1
    have h0_inv : proximity Hd⁻¹ ⊤ r + logCounting Hd⁻¹ ⊤ r =
        proximity Hd 0 r + logCounting Hd 0 r := by
      rw [proximity_inv, logCounting_inv]
    have hT_Hd : characteristic Hd ⊤ r = proximity Hd ⊤ r + logCounting Hd ⊤ r := rfl
    have hT_F₁ : characteristic F₁ ⊤ r = proximity F₁ ⊤ r + logCounting F₁ ⊤ r := rfl
    have hT_Hd' : characteristic Hd⁻¹ ⊤ r = proximity Hd⁻¹ ⊤ r + logCounting Hd⁻¹ ⊤ r := rfl
    dsimp only [C_Hd]
    linarith
  have hram := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hFm S hr1
  have hram_eq : ∑ a ∈ S, (logCounting F₁ a r - truncatedLogCounting F₁ a r) =
      ∑ a ∈ S, logCounting F₁ a r - ∑ a ∈ S, truncatedLogCounting F₁ a r :=
    Finset.sum_sub_distrib _ _
  have hfmt_a : ∀ a ∈ S,
      characteristic F₁ ⊤ r ≤ proximity F₁ a r + logCounting F₁ a r + C_shift a := fun a _ ↦ by
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hFm (a₀ := a)
      (r := r))).2
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
      (hFm.fun_sub (Meromorphic.const a)) (R := r))).2
    have hchar_eq :
        characteristic (fun w ↦ F₁ w - a)⁻¹ ⊤ r = proximity F₁ a r + logCounting F₁ a r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    dsimp only [C_shift]
    linarith
  have hsum_char : (#S : ℝ) * characteristic F₁ ⊤ r ≤
      (∑ a ∈ S, proximity F₁ a r) + (∑ a ∈ S, logCounting F₁ a r) + ∑ a ∈ S, C_shift a := by
    have h1 := Finset.sum_le_sum hfmt_a
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
    linarith
  have hmul_sub : ((#S : ℝ) - 1) * characteristic F₁ ⊤ r =
      (#S : ℝ) * characteristic F₁ ⊤ r - characteristic F₁ ⊤ r := by ring
  rw [hram_eq] at hram
  dsimp only [C_tot]
  rw [Finset.sum_add_distrib]
  linarith

private lemma truncatedLogCounting_top_le_characteristic (F : ℂ → ℂ) {r : ℝ} (hr1 : 1 ≤ r) :
    truncatedLogCounting F ⊤ r ≤ characteristic F ⊤ r := by
  have hdiv : (valueDivisor F ⊤).truncate₁ ≤ valueDivisor F ⊤ := fun z ↦ min_le_left _ 1
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simp only [logCounting_truncate_valueDivisor, logCounting_valueDivisor] at hle
  have hp : 0 ≤ proximity F ⊤ r := proximity_nonneg r
  simp only [characteristic, Pi.add_apply]
  linarith

/-- **Rational four-value IM uniqueness (`\label{lem3.12}`, Yang–Yi 2003)**: if two non-constant
rational functions `f, g : ℂ → ℂ` share four distinct values `a : Fin 4 → WithTop ℂ` IM, then
`f =ᶠ[codiscrete ℂ] g`. -/
theorem eventuallyEq_of_isRationalFunction_of_sharesIM_four {f g : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hg : IsNonConstantMeromorphic g)
    (hf_rat : IsRationalFunction f) (hg_rat : IsRationalFunction g)
    {a : Fin 4 → WithTop ℂ} (ha : Function.Injective a)
    (hshare : ∀ j : Fin 4, SharesIM (a j) f g) :
    f =ᶠ[codiscrete ℂ] g := by
  classical
  by_contra hne
  set c := avoidFourPoint a
  set F₁ : ℂ → ℂ := fun z ↦ (f z - c)⁻¹
  set G₁ : ℂ → ℂ := fun z ↦ (g z - c)⁻¹
  have hF₁ : IsNonConstantMeromorphic F₁ := (hf.sub_const c).inv
  have hG₁ : IsNonConstantMeromorphic G₁ := (hg.sub_const c).inv
  have hF₁_rat : IsRationalFunction F₁ :=
    isRationalFunction_inv (isRationalFunction_sub_const hf_rat c)
  have hG₁_rat : IsRationalFunction G₁ :=
    isRationalFunction_inv (isRationalFunction_sub_const hg_rat c)
  have hne₁ : ¬ (F₁ =ᶠ[codiscrete ℂ] G₁) := fun heq ↦
    hne (eventuallyEq_of_inv_sub_eventuallyEq hf hg c heq)
  let b : Fin 4 → ℂ := fun j ↦ mobiusTarget c (a j)
  have hb : Function.Injective b := injective_mobiusTarget ha
  have hshare₁ : ∀ j : Fin 4, SharesIM (b j) F₁ G₁ := fun j ↦
    sharesIM_inv_sub c (avoidFourPoint_ne a j) (hshare j)
  let S : Finset ℂ := Finset.univ.image b
  have hcardS : (#S : ℝ) = 4 := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨C₀, _, hsum_le⟩ :=
    sum_truncated_le_characteristic_add_of_sharesIM_finite hF₁ hG₁ hne₁ hb hshare₁
  obtain ⟨C₁, _, R₁, hR₁1, hsmt₁⟩ := rational_secondMainTheorem_add_log hF₁ hF₁_rat S
  obtain ⟨C₂, _, R₂, _, hsmt₂⟩ := rational_secondMainTheorem_add_log hG₁ hG₁_rat S
  let R_max := max R₁ R₂
  let r_test := Real.exp (max R_max (C₀ + (C₁ + C₂) / 2 + 1))
  have hlog_test : Real.log r_test = max R_max (C₀ + (C₁ + C₂) / 2 + 1) := Real.log_exp _
  have hr_ge_max : R_max ≤ r_test := by
    have h1 : R_max ≤ max R_max (C₀ + (C₁ + C₂) / 2 + 1) := le_max_left _ _
    have h2 := Real.add_one_le_exp (max R_max (C₀ + (C₁ + C₂) / 2 + 1))
    dsimp [r_test]; linarith
  have hr_ge_R₁ : R₁ ≤ r_test := (le_max_left R₁ R₂).trans hr_ge_max
  have hr_ge_R₂ : R₂ ≤ r_test := (le_max_right R₁ R₂).trans hr_ge_max
  have hr1 : 1 ≤ r_test := hR₁1.trans hr_ge_R₁
  have h1 := hsmt₁ hr_ge_R₁
  have h2 := hsmt₂ hr_ge_R₂
  have h0 := hsum_le hr1
  rw [hcardS] at h1 h2
  have hsum_F₁ : ∑ x ∈ S, truncatedLogCounting F₁ x r_test =
      ∑ j : Fin 4, truncatedLogCounting F₁ (b j) r_test :=
    Finset.sum_image fun _ _ _ _ h ↦ hb h
  have hsum_G₁ : ∑ x ∈ S, truncatedLogCounting G₁ x r_test =
      ∑ j : Fin 4, truncatedLogCounting F₁ (b j) r_test := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hb h]
    exact Finset.sum_congr rfl fun j _ ↦
      (truncatedLogCounting_eq_of_sharesIM (hshare₁ j) r_test).symm
  rw [hsum_F₁] at h1
  rw [hsum_G₁] at h2
  have htop_F₁ : truncatedLogCounting F₁ ⊤ r_test ≤ characteristic F₁ ⊤ r_test :=
    truncatedLogCounting_top_le_characteristic F₁ hr1
  have htop_G₁ : truncatedLogCounting G₁ ⊤ r_test ≤ characteristic G₁ ⊤ r_test :=
    truncatedLogCounting_top_le_characteristic G₁ hr1
  have hbound_log : C₀ + (C₁ + C₂) / 2 + 1 ≤ Real.log r_test := by
    rw [hlog_test]; exact le_max_right _ _
  linarith

/-! ### Section 3: Gundersen's Four-Value IM Asymptotics (`\label{lem3.13}`) -/

private lemma mul_posLog_le_half_add (C : ℝ) (hC : 0 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    C * log⁺ x ≤ 1 / 2 * x + C * Real.log (2 * C + 1) := by
  set M := 2 * C + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  rcases le_or_gt x 1 with hx1 | hx1
  · have hpl0 : log⁺ x = 0 := (posLog_eq_zero_iff x).mpr (by rw [abs_of_nonneg hx]; exact hx1)
    rw [hpl0, mul_zero]
    exact add_nonneg (by positivity) (mul_nonneg hC (Real.log_nonneg hM1))
  · have hpl : log⁺ x = Real.log x := posLog_eq_log (by rw [abs_of_nonneg hx]; exact hx1.le)
    rw [hpl]
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hdiv_pos : 0 < x / M := div_pos hx0 hM0
    have hlog_le : Real.log (x / M) ≤ x / M := by linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hlog_split : Real.log x = Real.log M + Real.log (x / M) := by
      conv_lhs => rw [show x = M * (x / M) by field_simp [hM0.ne']]
      exact Real.log_mul hM0.ne' hdiv_pos.ne'
    have hCM_le : C * (x / M) ≤ 1 / 2 * x := by
      have hdiv_le : C / M ≤ 1 / 2 := (div_le_iff₀ hM0).mpr (by dsimp [M]; linarith)
      calc C * (x / M) = (C / M) * x := by ring
        _ ≤ 1 / 2 * x := mul_le_mul_of_nonneg_right hdiv_le hx
    rw [hlog_split, mul_add]
    linarith [mul_le_mul_of_nonneg_left hlog_le hC]

private lemma abs_characteristic_inv_sub_le {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    ∃ K ≥ (0 : ℝ), ∀ ⦃r : ℝ⦄, 1 ≤ r →
      |characteristic (fun z ↦ (f z - c)⁻¹) ⊤ r - characteristic f ⊤ r| ≤ K := by
  let K₁ := max |Real.log ‖f 0 - c‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - c) 0‖|
  let K₂ := log⁺ ‖c‖ + Real.log 2
  refine ⟨K₁ + K₂, add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
    (add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)), fun r _ ↦ ?_⟩
  have h1 := abs_le.mp (characteristic_sub_characteristic_inv_le
    (hf.fun_sub (Meromorphic.const c)) (R := r))
  have h2 := abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf (a₀ := c) (r := r))
  have hfun : (fun i ↦ f i - c)⁻¹ = fun z ↦ (f z - c)⁻¹ := rfl
  rw [hfun] at h1
  exact abs_le.mpr ⟨by dsimp [K₁, K₂]; linarith, by dsimp [K₁, K₂]; linarith⟩

/-- **Gundersen's four-value IM asymptotic identities (`\label{lem3.13}`, Gundersen 1992)**: if
`f` and `g` are two distinct non-constant meromorphic functions sharing four distinct values
`a : Fin 4 → WithTop ℂ` IM, then there exists a measurable set `E ⊆ Set.Ioi 1` of finite linear
measure (`volume E < ⊤`) outside which
$T(r, f) - T(r, g) = O(\log(r T(r, f)))$ and
$2 T(r, f) - \sum_{j=0}^3 \overline{N}(r, a_j; f) = O(\log(r T(r, f)))$ as $r \to \infty$. -/
theorem exists_volume_lt_top_characteristic_and_sum_truncated_of_sharesIM_four {f g : ℂ → ℂ}
    (hf : IsNonConstantMeromorphic f) (hg : IsNonConstantMeromorphic g)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] g)) {a : Fin 4 → WithTop ℂ} (ha : Function.Injective a)
    (hshare : ∀ j : Fin 4, SharesIM (a j) f g) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Ioi 1 ∧ volume E < ⊤ ∧
      (fun r ↦ characteristic f ⊤ r - characteristic g ⊤ r) =O[atTop ⊓ 𝓟 Eᶜ]
        (fun r ↦ Real.log (r * characteristic f ⊤ r)) ∧
      (fun r ↦ 2 * characteristic f ⊤ r - ∑ j : Fin 4, truncatedLogCounting f (a j) r)
        =O[atTop ⊓ 𝓟 Eᶜ] (fun r ↦ Real.log (r * characteristic f ⊤ r)) := by
  classical
  set c := avoidFourPoint a
  set F₁ : ℂ → ℂ := fun z ↦ (f z - c)⁻¹
  set G₁ : ℂ → ℂ := fun z ↦ (g z - c)⁻¹
  have hF₁ : IsNonConstantMeromorphic F₁ := (hf.sub_const c).inv
  have hG₁ : IsNonConstantMeromorphic G₁ := (hg.sub_const c).inv
  have hne₁ : ¬ (F₁ =ᶠ[codiscrete ℂ] G₁) := fun heq ↦
    hne (eventuallyEq_of_inv_sub_eventuallyEq hf hg c heq)
  let b : Fin 4 → ℂ := fun j ↦ mobiusTarget c (a j)
  have hb : Function.Injective b := injective_mobiusTarget ha
  have hshare₁ : ∀ j : Fin 4, SharesIM (b j) F₁ G₁ := fun j ↦
    sharesIM_inv_sub c (avoidFourPoint_ne a j) (hshare j)
  let S : Finset ℂ := Finset.univ.image b
  have hcardS : (#S : ℝ) = 4 := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
    norm_num
  obtain ⟨C₀, hC₀, hsum_le⟩ :=
    sum_truncated_le_characteristic_add_of_sharesIM_finite hF₁ hG₁ hne₁ hb hshare₁
  obtain ⟨E₁, hEm₁, hEt₁, C₁, hC₁, hsmt₁⟩ :=
    secondMainTheorem_volume_lt_top hF₁.meromorphic hF₁.not_eventuallyEq_const S
  obtain ⟨E₂, hEm₂, hEt₂, C₂, hC₂, hsmt₂⟩ :=
    secondMainTheorem_volume_lt_top hG₁.meromorphic hG₁.not_eventuallyEq_const S
  obtain ⟨Kf, hKf0, hKf⟩ := abs_characteristic_inv_sub_le hf.meromorphic c
  obtain ⟨Kg, hKg0, hKg⟩ := abs_characteristic_inv_sub_le hg.meromorphic c
  set E := (E₁ ∪ E₂) ∩ Set.Ioi 1
  have hEm : MeasurableSet E := (hEm₁.union hEm₂).inter measurableSet_Ioi
  have hE_sub : E ⊆ Set.Ioi 1 := Set.inter_subset_right
  have hEt : volume E < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (measure_union_lt_top hEt₁ hEt₂)
  have htend_f := tendsto_characteristic_top_atTop hf.meromorphic hf.not_eventuallyEq_const
  let K₃ := 2 * C₀ + 2 * C₂ * Real.log (2 * C₂ + 1) + 2 * C₂
  have hK₃0 : 0 ≤ K₃ := by
    dsimp [K₃]
    have : 1 ≤ 2 * C₂ + 1 := by linarith
    positivity [Real.log_nonneg this]
  let B_mult := 4 + 2 * K₃ + 1
  have hB1 : 1 ≤ B_mult := by dsimp [B_mult]; linarith
  let M_f := Real.log 2 + 2
  let M_g := Real.log B_mult + 3
  let M_diff := Kf + Kg + C₀ + C₁ * M_f + C₂ * M_g + 1
  let M_sum := 2 * Kf + 2 * C₀ + C₁ * M_f + C₂ * M_g + 1
  have hev_core : ∀ᶠ r in atTop ⊓ 𝓟 Eᶜ,
      ‖characteristic f ⊤ r - characteristic g ⊤ r‖ ≤
        M_diff * ‖Real.log (r * characteristic f ⊤ r)‖ ∧
      ‖2 * characteristic f ⊤ r - ∑ j : Fin 4, truncatedLogCounting f (a j) r‖ ≤
        M_sum * ‖Real.log (r * characteristic f ⊤ r)‖ := by
    refine Filter.mem_inf_of_inter
      ((eventually_ge_atTop (Real.exp 1)).and
        (htend_f.eventually_ge_atTop (max 1 (2 * Kf))))
      (Filter.mem_principal_self Eᶜ) ?_
    rintro r ⟨⟨hr_exp, hTf_ge⟩, hrE⟩
    have hr1 : 1 < r := by
      have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      linarith
    have hr1_le : 1 ≤ r := hr1.le
    have hrE₁ : r ∉ E₁ := fun h ↦ hrE ⟨Or.inl h, hr1⟩
    have hrE₂ : r ∉ E₂ := fun h ↦ hrE ⟨Or.inr h, hr1⟩
    have hlog_r1 : 1 ≤ Real.log r := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hr_exp
    have hTf1 : 1 ≤ characteristic f ⊤ r := (le_max_left 1 _).trans hTf_ge
    have hTf_Kf : 2 * Kf ≤ characteristic f ⊤ r := (le_max_right 1 _).trans hTf_ge
    have hF₁_diff := abs_le.mp (hKf hr1_le)
    have hG₁_diff := abs_le.mp (hKg hr1_le)
    change -Kf ≤ characteristic F₁ ⊤ r - characteristic f ⊤ r ∧
      characteristic F₁ ⊤ r - characteristic f ⊤ r ≤ Kf at hF₁_diff
    change -Kg ≤ characteristic G₁ ⊤ r - characteristic g ⊤ r ∧
      characteristic G₁ ⊤ r - characteristic g ⊤ r ≤ Kg at hG₁_diff
    have hTF₁_nn : 0 ≤ characteristic F₁ ⊤ r := characteristic_nonneg hr1_le
    have hTG₁_nn : 0 ≤ characteristic G₁ ⊤ r := characteristic_nonneg hr1_le
    have hTF₁_le : characteristic F₁ ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
    have hsum_F₁ : ∑ x ∈ S, truncatedLogCounting F₁ x r =
        ∑ j : Fin 4, truncatedLogCounting f (a j) r := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hb h]
      exact Finset.sum_congr rfl fun j _ ↦
        truncatedLogCounting_inv_sub_eq hf c (avoidFourPoint_ne a j) r
    have hsum_G₁ : ∑ x ∈ S, truncatedLogCounting G₁ x r =
        ∑ j : Fin 4, truncatedLogCounting f (a j) r := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hb h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← truncatedLogCounting_eq_of_sharesIM (hshare₁ j) r]
      exact truncatedLogCounting_inv_sub_eq hf c (avoidFourPoint_ne a j) r
    have hsum_f_F₁ : ∑ j : Fin 4, truncatedLogCounting F₁ (b j) r =
        ∑ j : Fin 4, truncatedLogCounting f (a j) r :=
      Finset.sum_congr rfl fun j _ ↦
        truncatedLogCounting_inv_sub_eq hf c (avoidFourPoint_ne a j) r
    have hs₁ := hsmt₁ hr1_le hrE₁
    have hs₂ := hsmt₂ hr1_le hrE₂
    have hs₀ := hsum_le hr1_le
    rw [hcardS, hsum_F₁] at hs₁
    rw [hcardS, hsum_G₁] at hs₂
    rw [hsum_f_F₁] at hs₀
    have htop_F₁ : truncatedLogCounting F₁ ⊤ r ≤ characteristic F₁ ⊤ r :=
      truncatedLogCounting_top_le_characteristic F₁ hr1_le
    have htop_G₁ : truncatedLogCounting G₁ ⊤ r ≤ characteristic G₁ ⊤ r :=
      truncatedLogCounting_top_le_characteristic G₁ hr1_le
    have h2F₁ : 2 * characteristic F₁ ⊤ r - ∑ j : Fin 4, truncatedLogCounting f (a j) r ≤
        C₁ * (log⁺ (characteristic F₁ ⊤ r) + Real.log r + 1) := by linarith
    have h2G₁ : 2 * characteristic G₁ ⊤ r - ∑ j : Fin 4, truncatedLogCounting f (a j) r ≤
        C₂ * (log⁺ (characteristic G₁ ⊤ r) + Real.log r + 1) := by linarith
    have hhalf_G₁ := mul_posLog_le_half_add C₂ hC₂ hTG₁_nn
    have hTG₁_coarse : characteristic G₁ ⊤ r ≤
        2 * characteristic F₁ ⊤ r + K₃ * (Real.log r + 1) := by
      have hstep : 1 / 2 * characteristic G₁ ⊤ r ≤
          characteristic F₁ ⊤ r + C₀ + C₂ * Real.log (2 * C₂ + 1) + C₂ * (Real.log r + 1) := by
        linarith
      have hc_nn : 0 ≤ 2 * C₀ + 2 * C₂ * Real.log (2 * C₂ + 1) := by
        have h2C : 1 ≤ 2 * C₂ + 1 := by linarith
        positivity [Real.log_nonneg h2C]
      have hmul_c := le_mul_of_one_le_right hc_nn (by linarith : 1 ≤ Real.log r + 1)
      have hexp : K₃ * (Real.log r + 1) =
          (2 * C₀ + 2 * C₂ * Real.log (2 * C₂ + 1)) * (Real.log r + 1) +
            2 * C₂ * (Real.log r + 1) := by dsimp [K₃]; ring
      linarith
    have hrTf_ge1 : 1 ≤ r * characteristic f ⊤ r := one_le_mul_of_one_le_of_one_le hr1_le hTf1
    have hrTf_pos : 0 < r * characteristic f ⊤ r := zero_lt_one.trans_le hrTf_ge1
    have hlog_rTf_eq : Real.log (r * characteristic f ⊤ r) =
        Real.log r + Real.log (characteristic f ⊤ r) :=
      Real.log_mul (zero_lt_one.trans hr1).ne' (zero_lt_one.trans_le hTf1).ne'
    have hlog_Tf_nn : 0 ≤ Real.log (characteristic f ⊤ r) := Real.log_nonneg hTf1
    have hlog_rTf_ge1 : 1 ≤ Real.log (r * characteristic f ⊤ r) := by linarith
    have hpl_F₁ : log⁺ (characteristic F₁ ⊤ r) + Real.log r + 1 ≤
        M_f * Real.log (r * characteristic f ⊤ r) := by
      have h1 : log⁺ (characteristic F₁ ⊤ r) ≤ log⁺ (2 * characteristic f ⊤ r) :=
        posLog_le_posLog (neg_one_lt_zero.le.trans hTF₁_nn) hTF₁_le
      have h2 : log⁺ (2 * characteristic f ⊤ r) = Real.log 2 + Real.log (characteristic f ⊤ r) := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; linarith),
          Real.log_mul two_ne_zero (zero_lt_one.trans_le hTf1).ne']
      have hmul2 := le_mul_of_one_le_right (Real.log_nonneg one_le_two) hlog_rTf_ge1
      have hexp : M_f * Real.log (r * characteristic f ⊤ r) =
          Real.log 2 * Real.log (r * characteristic f ⊤ r) +
            2 * (Real.log r + Real.log (characteristic f ⊤ r)) := by
        dsimp [M_f]; rw [hlog_rTf_eq]; ring
      linarith
    have hTG₁_le_prod : characteristic G₁ ⊤ r ≤ B_mult * (r * characteristic f ⊤ r) := by
      have hlog_le_r : Real.log r ≤ r := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hr1)]
      have hTf_le_prod : characteristic f ⊤ r ≤ r * characteristic f ⊤ r :=
        le_mul_of_one_le_left (zero_le_one.trans hTf1) hr1_le
      have hr_le_prod : r ≤ r * characteristic f ⊤ r :=
        le_mul_of_one_le_right (zero_le_one.trans hr1_le) hTf1
      have hlog1_le : Real.log r + 1 ≤ 2 * (r * characteristic f ⊤ r) := by linarith
      have hK_mul : K₃ * (Real.log r + 1) ≤ 2 * K₃ * (r * characteristic f ⊤ r) := by
        calc K₃ * (Real.log r + 1) ≤ K₃ * (2 * (r * characteristic f ⊤ r)) :=
              mul_le_mul_of_nonneg_left hlog1_le hK₃0
          _ = 2 * K₃ * (r * characteristic f ⊤ r) := by ring
      have hexp : B_mult * (r * characteristic f ⊤ r) =
          4 * (r * characteristic f ⊤ r) + 2 * K₃ * (r * characteristic f ⊤ r) +
            (r * characteristic f ⊤ r) := by dsimp [B_mult]; ring
      linarith
    have hpl_G₁ : log⁺ (characteristic G₁ ⊤ r) + Real.log r + 1 ≤
        M_g * Real.log (r * characteristic f ⊤ r) := by
      have h1 : log⁺ (characteristic G₁ ⊤ r) ≤ log⁺ (B_mult * (r * characteristic f ⊤ r)) :=
        posLog_le_posLog (neg_one_lt_zero.le.trans hTG₁_nn) hTG₁_le_prod
      have hB_prod_ge1 : 1 ≤ B_mult * (r * characteristic f ⊤ r) :=
        one_le_mul_of_one_le_of_one_le hB1 hrTf_ge1
      have h2 : log⁺ (B_mult * (r * characteristic f ⊤ r)) =
          Real.log B_mult + Real.log (r * characteristic f ⊤ r) := by
        rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hB_prod_ge1),
          Real.log_mul (zero_lt_one.trans_le hB1).ne' hrTf_pos.ne']
      have hmulB := le_mul_of_one_le_right (Real.log_nonneg hB1) hlog_rTf_ge1
      have hexp : M_g * Real.log (r * characteristic f ⊤ r) =
          Real.log B_mult * Real.log (r * characteristic f ⊤ r) +
            3 * Real.log (r * characteristic f ⊤ r) := by dsimp [M_g]; ring
      linarith
    have herr₁ : C₁ * (log⁺ (characteristic F₁ ⊤ r) + Real.log r + 1) ≤
        C₁ * M_f * Real.log (r * characteristic f ⊤ r) := by
      calc C₁ * (log⁺ (characteristic F₁ ⊤ r) + Real.log r + 1)
          ≤ C₁ * (M_f * Real.log (r * characteristic f ⊤ r)) :=
            mul_le_mul_of_nonneg_left hpl_F₁ hC₁
        _ = C₁ * M_f * Real.log (r * characteristic f ⊤ r) := by ring
    have herr₂ : C₂ * (log⁺ (characteristic G₁ ⊤ r) + Real.log r + 1) ≤
        C₂ * M_g * Real.log (r * characteristic f ⊤ r) := by
      calc C₂ * (log⁺ (characteristic G₁ ⊤ r) + Real.log r + 1)
          ≤ C₂ * (M_g * Real.log (r * characteristic f ⊤ r)) :=
            mul_le_mul_of_nonneg_left hpl_G₁ hC₂
        _ = C₂ * M_g * Real.log (r * characteristic f ⊤ r) := by ring
    have hF₁_sub_G₁ : characteristic F₁ ⊤ r - characteristic G₁ ⊤ r ≤
        C₀ + C₁ * M_f * Real.log (r * characteristic f ⊤ r) := by linarith
    have hG₁_sub_F₁ : characteristic G₁ ⊤ r - characteristic F₁ ⊤ r ≤
        C₀ + C₂ * M_g * Real.log (r * characteristic f ⊤ r) := by linarith
    change ‖characteristic f ⊤ r - characteristic g ⊤ r‖ ≤
        M_diff * ‖Real.log (r * characteristic f ⊤ r)‖ ∧
      ‖2 * characteristic f ⊤ r - ∑ j : Fin 4, truncatedLogCounting f (a j) r‖ ≤
        M_sum * ‖Real.log (r * characteristic f ⊤ r)‖
    simp only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hlog_rTf_ge1)]
    have hconst_diff_nn : 0 ≤ Kf + Kg + C₀ := by positivity
    have hconst_sum_nn : 0 ≤ 2 * Kf + 2 * C₀ := by positivity
    have h1_mul := le_mul_of_one_le_right hconst_diff_nn hlog_rTf_ge1
    have h2_mul := le_mul_of_one_le_right hconst_sum_nn hlog_rTf_ge1
    have hMf_nn : 0 ≤ C₁ * M_f * Real.log (r * characteristic f ⊤ r) := by
      have : 0 ≤ M_f := by dsimp [M_f]; positivity [Real.log_nonneg one_le_two]
      positivity
    have hMg_nn : 0 ≤ C₂ * M_g * Real.log (r * characteristic f ⊤ r) := by
      have : 0 ≤ M_g := by dsimp [M_g]; positivity [Real.log_nonneg hB1]
      positivity
    have hexp_diff : M_diff * Real.log (r * characteristic f ⊤ r) =
        (Kf + Kg + C₀) * Real.log (r * characteristic f ⊤ r) +
          C₁ * M_f * Real.log (r * characteristic f ⊤ r) +
          C₂ * M_g * Real.log (r * characteristic f ⊤ r) +
          Real.log (r * characteristic f ⊤ r) := by dsimp [M_diff]; ring
    have hexp_sum : M_sum * Real.log (r * characteristic f ⊤ r) =
        (2 * Kf + 2 * C₀) * Real.log (r * characteristic f ⊤ r) +
          C₁ * M_f * Real.log (r * characteristic f ⊤ r) +
          C₂ * M_g * Real.log (r * characteristic f ⊤ r) +
          Real.log (r * characteristic f ⊤ r) := by dsimp [M_sum]; ring
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨E, hEm, hE_sub, hEt,
    IsBigO.of_bound M_diff (hev_core.mono fun _ h ↦ h.1),
    IsBigO.of_bound M_sum (hev_core.mono fun _ h ↦ h.2)⟩


end Papers.arxiv_2107_12345
