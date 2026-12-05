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

public import Papers.arxiv_2107_12345.KeyLemmas
public import Papers.arxiv_2107_12345.LahiriAux

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

/-!
# General Power-Sharing Dichotomy for Meromorphic and Entire Functions

General two-function Nevanlinna power-sharing dichotomy underlying Section 3 (Equations (3.1)–(3.6))
of `arXiv:2107.12345v1`: for non-constant meromorphic functions `g₁, g₂ : ℂ → ℂ`
whose `n`-th powers `F = g₁^n` and `G = g₂^n` share `(1, l)` and `(∞, m)` under any of the four
meromorphic `(l, m, n)` configurations of Theorem 1.6, Corollary 1.1, Theorem 1.11 or the
two entire `(l, n)` configurations of Theorem 1.7, either
`F =ᶠ[codiscrete ℂ] G` or `(fun z ↦ F z * G z) =ᶠ[codiscrete ℂ] fun _ ↦ 1`.

## Main declarations

* `Papers.arxiv_2107_12345.isNonConstantMeromorphic_of_pow`
* `Papers.arxiv_2107_12345.PowerSharingBranch`
* `Papers.arxiv_2107_12345.pow_eventuallyEq_or_mul_eventuallyEq_one_of_mobius`
* `Papers.arxiv_2107_12345.pow_eventuallyEq_or_mul_eventuallyEq_one`
* `Papers.arxiv_2107_12345.pow_eventuallyEq_or_mul_eventuallyEq_one_entire`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - Section 3, Case 1 (`main.tex:245-269`, Equations (3.1)–(3.5)):
    `pow_eventuallyEq_or_mul_eventuallyEq_one`,
    `pow_eventuallyEq_or_mul_eventuallyEq_one_entire`
  - Section 3, Case 2 (`main.tex:270-284`, Equation (3.6)):
    `pow_eventuallyEq_or_mul_eventuallyEq_one_of_mobius`
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution
open scoped ENNReal Finset

/-! ### Section 1: Non-Constancy, Characteristic, and Counting Identities for `g ^ n` -/

/-- If `g : ℂ → ℂ` is meromorphic and `z ↦ g z ^ n` is non-constant meromorphic, then `g` is
non-constant meromorphic. -/
theorem isNonConstantMeromorphic_of_pow {g : ℂ → ℂ} (hg : Meromorphic g) {n : ℕ}
    (hgn : IsNonConstantMeromorphic (fun z ↦ g z ^ n)) : IsNonConstantMeromorphic g :=
  isNonConstantMeromorphic_iff.mpr ⟨hg, fun ⟨c, hc⟩ ↦
    hgn.not_eventuallyEq_const ⟨c ^ n, hc.mono fun _ hz ↦ congrArg (· ^ n) hz⟩⟩

private lemma meromorphicOrderAt_pow_int {g : ℂ → ℂ} (hg : Meromorphic g) {z : ℂ} {d : ℤ}
    (hd : meromorphicOrderAt g z = (d : ℤ)) :
    ∀ n : ℕ, meromorphicOrderAt (fun w ↦ g w ^ n) z = (((n : ℤ) * d : ℤ) : WithTop ℤ)
  | 0 => by
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun _ ↦ by simp⟩
  | n + 1 => by
    have heq : (fun w ↦ g w ^ (n + 1)) = (fun w ↦ g w ^ n) * g := by ext w; rw [pow_succ]; rfl
    rw [heq, meromorphicOrderAt_mul ((hg z).fun_pow n) (hg z),
      meromorphicOrderAt_pow_int hg hd n, hd]
    exact (WithTop.coe_add ((n : ℤ) * d) d).symm.trans (by congr 1; push_cast; ring)

private lemma divisor_pow_eq {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g) (n : ℕ) :
    divisor (fun z ↦ g z ^ n) univ = n • divisor g univ := by
  ext z
  have hgm := hg.meromorphic
  have hpow_m : Meromorphic (fun w ↦ g w ^ n) := hgm.fun_pow
  lift meromorphicOrderAt g z to ℤ using hg.meromorphicOrderAt_ne_top z with d hd
  have hord_pow := meromorphicOrderAt_pow_int hgm hd.symm n
  rw [divisor_apply hpow_m.meromorphicOn (mem_univ z), hord_pow,
    Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    divisor_apply hgm.meromorphicOn (mem_univ z), ← hd]
  simp

private lemma valueDivisor_pow_zero {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g) (n : ℕ) :
    valueDivisor (fun z ↦ g z ^ n) 0 = n • valueDivisor g 0 := by
  ext z
  rw [valueDivisor_zero, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, valueDivisor_zero,
    Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.posPart_apply,
    posPart_def, posPart_def, divisor_pow_eq hg n, Function.locallyFinsuppWithin.coe_nsmul,
    Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rcases le_or_gt 0 (divisor g univ z) with h0 | hneg
  · rw [max_eq_left h0, max_eq_left (mul_nonneg (Nat.cast_nonneg n) h0)]
  · rw [max_eq_right hneg.le, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hneg.le)]

private lemma valueDivisor_pow_top {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g) (n : ℕ) :
    valueDivisor (fun z ↦ g z ^ n) ⊤ = n • valueDivisor g ⊤ := by
  ext z
  rw [valueDivisor_top, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, valueDivisor_top,
    Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.negPart_apply,
    negPart_def, negPart_def, divisor_pow_eq hg n, Function.locallyFinsuppWithin.coe_nsmul,
    Pi.smul_apply]
  simp only [nsmul_eq_mul]
  rcases le_or_gt (divisor g univ z) 0 with hle | hpos
  · have hnn : 0 ≤ -divisor g univ z := neg_nonneg.mpr hle
    have hmul : -((n : ℤ) * divisor g univ z) = (n : ℤ) * (-divisor g univ z) := by ring
    rw [hmul, max_eq_left hnn, max_eq_left (mul_nonneg (Nat.cast_nonneg n) hnn)]
  · have hnp : -((n : ℤ) * divisor g univ z) ≤ 0 := by
      have : 0 ≤ (n : ℤ) * divisor g univ z := mul_nonneg (Nat.cast_nonneg n) hpos.le
      linarith
    rw [max_eq_right hnp, max_eq_right (neg_nonpos.mpr hpos.le), mul_zero]

private lemma valueMultiplicity_pow_zero {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    (n : ℕ) (z : ℂ) :
    valueMultiplicity (fun w ↦ g w ^ n) 0 z = n * valueMultiplicity g 0 z := by
  have hc := natCast_valueMultiplicity (fun w ↦ g w ^ n) 0 z
  rw [valueDivisor_pow_zero hg n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul, ← natCast_valueMultiplicity g 0 z] at hc
  exact_mod_cast hc

private lemma truncatedLogCounting_pow_zero {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    truncatedLogCounting (fun z ↦ g z ^ n) 0 r = truncatedLogCounting g 0 r := by
  rw [← logCounting_truncate_valueDivisor, ← logCounting_truncate_valueDivisor]
  have hdiv : (valueDivisor (fun z ↦ g z ^ n) 0).truncate₁ = (valueDivisor g 0).truncate₁ := by
    ext z
    change min (valueDivisor (fun w ↦ g w ^ n) 0 z) 1 = min (valueDivisor g 0 z) 1
    rw [valueDivisor_pow_zero hg n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
      nsmul_eq_mul, ← natCast_valueMultiplicity g 0 z]
    rcases Nat.eq_zero_or_pos (valueMultiplicity g 0 z) with h0 | hpos
    · simp [h0]
    · have hge1 : (1 : ℤ) ≤ (n : ℤ) * (valueMultiplicity g 0 z : ℤ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hpos)
      rw [min_eq_right hge1, min_eq_right (by exact_mod_cast hpos)]
  rw [hdiv]

private lemma truncatedLogCounting_pow_top {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    truncatedLogCounting (fun z ↦ g z ^ n) ⊤ r = truncatedLogCounting g ⊤ r := by
  rw [← logCounting_truncate_valueDivisor, ← logCounting_truncate_valueDivisor]
  have hdiv : (valueDivisor (fun z ↦ g z ^ n) ⊤).truncate₁ = (valueDivisor g ⊤).truncate₁ := by
    ext z
    change min (valueDivisor (fun w ↦ g w ^ n) ⊤ z) 1 = min (valueDivisor g ⊤ z) 1
    rw [valueDivisor_pow_top hg n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
      nsmul_eq_mul, ← natCast_valueMultiplicity g ⊤ z]
    rcases Nat.eq_zero_or_pos (valueMultiplicity g ⊤ z) with h0 | hpos
    · simp [h0]
    · have hge1 : (1 : ℤ) ≤ (n : ℤ) * (valueMultiplicity g ⊤ z : ℤ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hpos)
      rw [min_eq_right hge1, min_eq_right (by exact_mod_cast hpos)]
  rw [hdiv]

private lemma reducedGeValueCounting_pow_zero_two {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    reducedGeValueCounting (fun z ↦ g z ^ n) 0 2 r = truncatedLogCounting g 0 r := by
  rw [reducedGeValueCounting_def, reducedRestrictedValueCounting_def,
    ← logCounting_truncate_valueDivisor]
  have hdiv : reducedRestrictedValueDivisor (fun z ↦ g z ^ n) 0 (· ≥ 2) =
      (valueDivisor g 0).truncate₁ := by
    ext z
    change reducedRestrictedValueDivisor (fun w ↦ g w ^ n) 0 (· ≥ 2) z = min (valueDivisor g 0 z) 1
    rw [reducedRestrictedValueDivisor_apply, valueMultiplicity_pow_zero hg n z,
      ← natCast_valueMultiplicity g 0 z]
    rcases Nat.eq_zero_or_pos (valueMultiplicity g 0 z) with h0 | hpos
    · simp [h0]
    · have hprod : 2 ≤ n * valueMultiplicity g 0 z := by
        calc 2 = 2 * 1 := by ring
          _ ≤ n * valueMultiplicity g 0 z := Nat.mul_le_mul hn hpos
      rw [ite_eq_left ⟨by omega, hprod⟩, min_eq_right (by exact_mod_cast hpos)]
  rw [hdiv]

private lemma n2Counting_pow_zero {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    n2Counting (fun z ↦ g z ^ n) 0 r = 2 * truncatedLogCounting g 0 r := by
  rw [n2Counting_apply, truncatedLogCounting_pow_zero hg (by omega) r,
    reducedGeValueCounting_pow_zero_two hg hn r]
  ring

private lemma characteristic_pow_top_eq {g : ℂ → ℂ} (hg : Meromorphic g) (n : ℕ) (r : ℝ) :
    characteristic (fun z ↦ g z ^ n) ⊤ r = (n : ℝ) * characteristic g ⊤ r := by
  have hfun : (fun z ↦ g z ^ n) = g ^ n := rfl
  rw [hfun, characteristic_pow_top hg, Pi.smul_apply, nsmul_eq_mul]

private lemma isNonConstantMeromorphic_pow {g : ℂ → ℂ} (hg : IsNonConstantMeromorphic g)
    {n : ℕ} (hn : 1 ≤ n) : IsNonConstantMeromorphic (fun z ↦ g z ^ n) := by
  refine isNonConstantMeromorphic_iff.mpr ⟨hg.meromorphic.fun_pow, fun ⟨c, hc⟩ ↦ ?_⟩
  have htend := tendsto_characteristic_top_atTop hg.meromorphic hg.not_eventuallyEq_const
  obtain ⟨r, hr1, hTr⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually_gt_atTop (log⁺ ‖c‖))).exists
  have hcongr := characteristic_congr_codiscrete (a := ⊤) hc (zero_lt_one.trans_le hr1).ne'
  rw [characteristic_pow_top_eq hg.meromorphic n r, characteristic_const] at hcongr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : characteristic g ⊤ r ≤ (n : ℝ) * characteristic g ⊤ r :=
    le_mul_of_one_le_left (characteristic_nonneg hr1) hn1
  linarith

/-! ### Section 2: Small-Error Contradiction Helpers and Divisor Inequalities -/

private lemma false_of_mul_characteristic_le_isSmallError {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {c : ℝ} (hc : 0 < c) {S₁ S₂ : ℝ → ℝ}
    (hS₁ : IsSmallError g₁ S₁) (hS₂ : IsSmallError g₂ S₂)
    (hle : ∀ᶠ r in atTop,
      c * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) ≤ S₁ r + S₂ r) :
    False := by
  obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def g₁ S₁).mp hS₁
  obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def g₂ S₂).mp hS₂
  have ht₁ := tendsto_characteristic_top_atTop hg₁.meromorphic hg₁.not_eventuallyEq_const
  have ht₂ := tendsto_characteristic_top_atTop hg₂.meromorphic hg₂.not_eventuallyEq_const
  have hε : 0 < c / 4 := by linarith
  have hev := hle.and ((ht₁.eventually_ge_atTop 1).and
    ((ht₂.eventually_ge_atTop 1).and ((hbd₁ (c / 4) hε).and (hbd₂ (c / 4) hε))))
  obtain ⟨r, hrE, hr_le, hT₁, hT₂, hr₁, hr₂⟩ :=
    ((hasZeroUpperDensity_union hE₁ hE₂).frequently_notMem.and_eventually hev).exists
  have h1 : S₁ r ≤ c / 4 * characteristic g₁ ⊤ r :=
    (le_abs_self _).trans (hr₁ fun h ↦ hrE (Or.inl h))
  have h2 : S₂ r ≤ c / 4 * characteristic g₂ ⊤ r :=
    (le_abs_self _).trans (hr₂ fun h ↦ hrE (Or.inr h))
  have hsum_pos : 0 < characteristic g₁ ⊤ r + characteristic g₂ ⊤ r := by linarith
  have hgt : c / 4 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) <
      c * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) :=
    mul_lt_mul_of_pos_right (by linarith) hsum_pos
  linarith

private lemma false_of_mul_characteristic_le_isSmallError_single {g : ℂ → ℂ}
    (hg : IsNonConstantMeromorphic g) {c : ℝ} (hc : 0 < c) {S : ℝ → ℝ}
    (hS : IsSmallError g S) (hle : ∀ᶠ r in atTop, c * characteristic g ⊤ r ≤ S r) :
    False :=
  false_of_mul_characteristic_le_isSmallError hg hg (half_pos hc) hS (IsSmallError.zero g)
    (hle.mono fun _ hr ↦ by linarith)

private lemma truncatedLogCounting_le_characteristic (g : ℂ → ℂ) (a : WithTop ℂ) :
    ∃ K ≥ (0 : ℝ), ∀ ⦃r : ℝ⦄, 1 ≤ r → truncatedLogCounting g a r ≤ characteristic g ⊤ r + K := by
  cases a with
  | top =>
    refine ⟨0, le_rfl, fun r hr1 ↦ ?_⟩
    have hle : truncatedLogCounting g ⊤ r ≤ logCounting g ⊤ r := by
      rw [← logCounting_truncate_valueDivisor, ← logCounting_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_le
        (fun z ↦ min_le_left (valueDivisor g ⊤ z) 1) hr1
    have hp : 0 ≤ proximity g ⊤ r := proximity_nonneg r
    simp only [characteristic, Pi.add_apply, add_zero]
    linarith
  | coe c =>
    by_cases hgm : Meromorphic g
    · by_cases hgc : g =ᶠ[codiscrete ℂ] fun _ ↦ c
      · refine ⟨0, le_rfl, fun r hr1 ↦ ?_⟩
        have hdiv0 : valueDivisor g (c : WithTop ℂ) = 0 := by
          rw [valueDivisor_congr hgc (c : WithTop ℂ), valueDivisor_coe]
          have hsub0 : (fun x : ℂ ↦ c - c) = fun _ ↦ (0 : ℂ) := by ext; simp
          rw [hsub0, divisor_const 0, posPart_zero]
        have h0 : truncatedLogCounting g (c : WithTop ℂ) r = 0 := by
          rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
        rw [h0, add_zero]
        exact characteristic_nonneg hr1
      · let gc : ℂ → ℂ := fun z ↦ g z - c
        have hgc_m : Meromorphic gc := hgm.fun_sub (Meromorphic.const c)
        let K := max |Real.log ‖gc 0‖| |Real.log ‖meromorphicTrailingCoeffAt gc 0‖| +
          log⁺ ‖c‖ + Real.log 2
        have hK0 : 0 ≤ K :=
          add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) posLog_nonneg)
            (Real.log_nonneg one_le_two)
        refine ⟨K, hK0, fun r hr1 ↦ ?_⟩
        have htr : truncatedLogCounting g (c : WithTop ℂ) r ≤ logCounting g (c : WithTop ℂ) r := by
          rw [← logCounting_truncate_valueDivisor, ← logCounting_valueDivisor]
          exact Function.locallyFinsuppWithin.logCounting_le
            (fun z ↦ min_le_left (valueDivisor g (c : WithTop ℂ) z) 1) hr1
        have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
          hgm (a₀ := c) (r := r))).1
        change -(log⁺ ‖c‖ + Real.log 2) ≤ characteristic g ⊤ r - characteristic gc ⊤ r at hshift
        have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hgc_m (R := r))).1
        have hN_le : logCounting g (c : WithTop ℂ) r ≤ characteristic gc⁻¹ ⊤ r := by
          have hp : 0 ≤ proximity gc⁻¹ ⊤ r := proximity_nonneg r
          rw [logCounting_coe_eq_logCounting_sub_const_zero]
          change logCounting gc 0 r ≤ _
          rw [← logCounting_inv]
          simp only [characteristic, Pi.add_apply]; linarith
        dsimp only [K]
        linarith
    · refine ⟨0, le_rfl, fun r hr1 ↦ ?_⟩
      have hsub_nm : ¬ MeromorphicOn (fun z ↦ g z - c) univ := fun hm ↦ hgm (by
        have heq : g = fun z ↦ (g z - c) + c := by ext z; ring
        rw [heq]; exact (meromorphicOn_univ.mp hm).fun_add (Meromorphic.const c))
      have hdiv0 : valueDivisor g (c : WithTop ℂ) = 0 := by
        ext z
        rw [valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_eq_zero_of_not_meromorphicOn hsub_nm]
        rfl
      have h0 : truncatedLogCounting g (c : WithTop ℂ) r = 0 := by
        rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
      rw [h0, add_zero]
      exact characteristic_nonneg hr1

private lemma reducedExtraDerivZeroCounting_le_extraDerivZeroCounting (F : ℂ → ℂ)
    {r : ℝ} (hr1 : 1 ≤ r) :
    reducedExtraDerivZeroCounting F r ≤ extraDerivZeroCounting F r := by
  rw [reducedExtraDerivZeroCounting_def, extraDerivZeroCounting_def]
  exact Function.locallyFinsuppWithin.logCounting_le
    (fun z ↦ min_le_left (extraDerivZeroDivisor F z) 1) hr1

private lemma truncatedLogCounting_eq_of_sharesIM_local {F G : ℂ → ℂ} {a : WithTop ℂ}
    (h : SharesIM a F G) (r : ℝ) :
    truncatedLogCounting F a r = truncatedLogCounting G a r := by
  rw [← logCounting_truncate_valueDivisor, ← logCounting_truncate_valueDivisor]
  have hdiv : (valueDivisor F a).truncate₁ = (valueDivisor G a).truncate₁ := by
    ext z
    change min (valueDivisor F a z) 1 = min (valueDivisor G a z) 1
    rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity]
    have hiff := (sharesIM_iff.mp h).2.2 z
    by_cases hF : 0 < valueMultiplicity F a z
    · rw [min_eq_right (by exact_mod_cast hF), min_eq_right (by exact_mod_cast hiff.mp hF)]
    · have hG : ¬ 0 < valueMultiplicity G a z := fun hp ↦ hF (hiff.mpr hp)
      have hF0 : valueMultiplicity F a z = 0 := by omega
      have hG0 : valueMultiplicity G a z = 0 := by omega
      simp [hF0, hG0]
  rw [hdiv]

private lemma diffMultCounting_top_le_truncated {F G : ℂ → ℂ} {r : ℝ} (hr1 : 1 ≤ r) :
    diffMultCounting ⊤ F G r ≤ truncatedLogCounting G ⊤ r := by
  rw [diffMultCounting_def, ← logCounting_truncate_valueDivisor]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr1
  change diffMultDivisor ⊤ F G z ≤ min (valueDivisor G ⊤ z) 1
  rw [diffMultDivisor_apply, ← natCast_valueMultiplicity]
  split_ifs with h
  · have hG1 : (1 : ℤ) ≤ (valueMultiplicity G ⊤ z : ℤ) := by exact_mod_cast h.2.1
    rw [min_eq_right hG1]
  · have hnn : 0 ≤ (valueMultiplicity G ⊤ z : ℤ) := Nat.cast_nonneg _
    exact le_min hnn zero_le_one

private lemma diffMultCounting_top_eq_zero_of_sharesCM {F G : ℂ → ℂ}
    (h : SharesCM ⊤ F G) (r : ℝ) : diffMultCounting ⊤ F G r = 0 := by
  have hdiv0 : diffMultDivisor ⊤ F G = 0 := by
    ext z
    rw [diffMultDivisor_apply]
    have heq := (sharesCM_iff.mp h).2.2 z
    simp [heq]
  rw [diffMultCounting_def, hdiv0, map_zero]; rfl

private lemma truncatedLogCounting_one_le_partition {F G : ℂ → ℂ}
    (h1 : SharesIM 1 F G) {r : ℝ} (hr1 : 1 ≤ r) :
    truncatedLogCounting F 1 r ≤
        commonSimpleOneCounting F G r + largerMultOneCounting F G r +
          largerMultOneCounting G F r + commonMultGeTwoOneCounting F G r ∧
      diffMultCounting 1 F G r = largerMultOneCounting F G r + largerMultOneCounting G F r := by
  have hiff := (sharesIM_iff.mp h1).2.2
  have hdiv_eq : diffMultDivisor 1 F G = largerMultOneDivisor F G + largerMultOneDivisor G F := by
    ext z
    change diffMultDivisor 1 F G z = largerMultOneDivisor F G z + largerMultOneDivisor G F z
    rw [diffMultDivisor_apply, largerMultOneDivisor_apply, largerMultOneDivisor_apply]
    split_ifs <;> omega
  refine ⟨?_, ?_⟩
  · rw [← logCounting_truncate_valueDivisor, commonSimpleOneCounting_def,
      largerMultOneCounting_def, largerMultOneCounting_def, commonMultGeTwoOneCounting_def]
    have hle : (valueDivisor F 1).truncate₁ ≤
        commonSimpleOneDivisor F G + largerMultOneDivisor F G +
          largerMultOneDivisor G F + commonMultGeTwoOneDivisor F G := fun z ↦ by
      change min (valueDivisor F 1 z) 1 ≤
        commonSimpleOneDivisor F G z + largerMultOneDivisor F G z +
          largerMultOneDivisor G F z + commonMultGeTwoOneDivisor F G z
      rw [← natCast_valueMultiplicity F 1 z, commonSimpleOneDivisor_apply,
        largerMultOneDivisor_apply, largerMultOneDivisor_apply, commonMultGeTwoOneDivisor_apply]
      by_cases hpF : 0 < valueMultiplicity F 1 z
      · have hpG : 0 < valueMultiplicity G 1 z := (hiff z).mp hpF
        split_ifs <;> omega
      · have hF0 : valueMultiplicity F 1 z = 0 := by omega
        simp [hF0]
    simpa only [map_add, Pi.add_apply] using Function.locallyFinsuppWithin.logCounting_le hle hr1
  · rw [diffMultCounting_def, hdiv_eq, map_add, Pi.add_apply, ← largerMultOneCounting_def,
      ← largerMultOneCounting_def]

private lemma sub_truncated_one_add_reducedExtra_le_derivZeroOffBase {G : ℂ → ℂ}
    (hG : IsNonConstantMeromorphic G) {r : ℝ} (hr1 : 1 ≤ r) :
    (logCounting G 1 r - truncatedLogCounting G 1 r) + reducedExtraDerivZeroCounting G r ≤
      derivZeroOffBaseCounting 1 G r := by
  have hdiv : (valueDivisor G 1 - (valueDivisor G 1).truncate₁) +
      (extraDerivZeroDivisor G).truncate₁ ≤ derivZeroOffBaseDivisor 1 G := fun z ↦ by
    change (valueDivisor G 1 z - min (valueDivisor G 1 z) 1) +
        min (extraDerivZeroDivisor G z) 1 ≤ derivZeroOffBaseDivisor 1 G z
    have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
    have hiter1 : iteratedDeriv 1 G = deriv G := iteratedDeriv_one
    by_cases hm1 : 0 < valueMultiplicity G 1 z
    · set m := valueMultiplicity G 1 z
      have hm_posZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm1
      have hex0 : extraDerivZeroDivisor G z = 0 := by
        rw [extraDerivZeroDivisor_apply, ite_eq_right fun h ↦ hm1.ne' h.2]
      have hG1_m : Meromorphic (fun w ↦ G w - 1) := (hG.sub_const 1).meromorphic
      have hord_G1 : meromorphicOrderAt (fun w ↦ G w - 1) z = ((m : ℤ) : WithTop ℤ) := by
        have hc : (m : ℤ) = valueDivisor G 1 z := natCast_valueMultiplicity G 1 z
        have hvd : valueDivisor G 1 z =
            max ((meromorphicOrderAt (fun w ↦ G w - 1) z).untop₀) 0 := by
          rw [h1_coe, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply hG1_m.meromorphicOn (mem_univ z)]
        rw [hvd] at hc
        lift meromorphicOrderAt (fun w ↦ G w - 1) z to ℤ
          using (hG.sub_const 1).meromorphicOrderAt_ne_top z with d hd
        simp only [WithTop.untop₀_coe] at hc
        have hd_eq : d = (m : ℤ) := by omega
        exact_mod_cast hd_eq
      have hvm0 : valueMultiplicity G 0 z = 0 := by
        by_contra hne0
        have hp0 : 0 < valueMultiplicity G 0 z := Nat.pos_of_ne_zero hne0
        have hord_G_pos : 0 < meromorphicOrderAt G z := by
          have hc0 := natCast_valueMultiplicity G 0 z
          rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply hG.meromorphic.meromorphicOn (mem_univ z)] at hc0
          lift meromorphicOrderAt G z to ℤ using hG.meromorphicOrderAt_ne_top z with d₀ hd₀
          simp only [WithTop.untop₀_coe] at hc0
          have hd₀_pos : 0 < d₀ := by omega
          exact_mod_cast hd₀_pos
        have hlimG := (tendsto_zero_iff_meromorphicOrderAt_pos (hG.meromorphic z)).mpr hord_G_pos
        have hlimG1 := (tendsto_zero_iff_meromorphicOrderAt_pos (hG1_m z)).mpr
          (by rw [hord_G1]; exact_mod_cast hm1)
        have hlim1 : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (𝓝[≠] z) (𝓝 0) := by
          simpa using hlimG.sub hlimG1
        exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)
      rw [← natCast_valueMultiplicity G 1 z, hex0, derivZeroOffBaseDivisor_apply,
        ite_eq_left hvm0, hiter1]
      change ((m : ℤ) - min (m : ℤ) 1) + min (0 : ℤ) 1 ≤ (valueMultiplicity (deriv G) 0 z : ℤ)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with hm_eq1 | hm_ge2
      · rw [← hm_eq1]; simp
      · have hd_eq : deriv (fun w ↦ G w - 1) = deriv G := funext fun _ ↦ deriv_sub_const 1
        have hord_dG : meromorphicOrderAt (deriv G) z = (((m : ℤ) - 1 : ℤ) : WithTop ℤ) := by
          rw [← hd_eq]
          exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
            (Int.cast_ne_zero.mpr (by omega)) hord_G1
        have hc_dG := natCast_valueMultiplicity (deriv G) 0 z
        rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_apply hG.meromorphic.deriv.meromorphicOn (mem_univ z), hord_dG] at hc_dG
        simp only [WithTop.untop₀_coe] at hc_dG
        omega
    · have hm1_0 : valueMultiplicity G 1 z = 0 := by omega
      have hvd0 : valueDivisor G 1 z = 0 := by rw [← natCast_valueMultiplicity, hm1_0]; rfl
      rw [hvd0, extraDerivZeroDivisor_apply, derivZeroOffBaseDivisor_apply, hiter1]
      split_ifs <;> omega
  have hle := Function.locallyFinsuppWithin.logCounting_le hdiv hr1
  simpa only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, logCounting_valueDivisor,
    logCounting_truncate_valueDivisor, ← reducedExtraDerivZeroCounting_def,
    ← derivZeroOffBaseCounting_def] using hle

private lemma derivZeroOffBaseCounting_one_le {G : ℂ → ℂ} (hG : IsNonConstantMeromorphic G) :
    ∃ S : ℝ → ℝ, IsSmallError G S ∧ ∀ᶠ r in atTop,
      derivZeroOffBaseCounting 1 G r ≤
        truncatedLogCounting G ⊤ r + truncatedLogCounting G 0 r + S r := by
  obtain ⟨S, hS, hbd⟩ := derivZeroOffBaseCounting_le hG 1
  have hlt0 : ∀ r : ℝ, ltValueCounting G 0 1 r = 0 := fun r ↦ by
    have hdiv0 : restrictedValueDivisor G 0 (· < 1) = 0 := by
      ext z
      rw [restrictedValueDivisor_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    rw [ltValueCounting_def, restrictedValueCounting_def, hdiv0, map_zero]; rfl
  have hge1 : ∀ r : ℝ, reducedGeValueCounting G 0 1 r = truncatedLogCounting G 0 r := fun r ↦ by
    rw [reducedGeValueCounting_def, reducedRestrictedValueCounting_def,
      ← logCounting_truncate_valueDivisor]
    have hdiv : reducedRestrictedValueDivisor G 0 (· ≥ 1) = (valueDivisor G 0).truncate₁ := by
      ext z
      change reducedRestrictedValueDivisor G 0 (· ≥ 1) z = min (valueDivisor G 0 z) 1
      rw [reducedRestrictedValueDivisor_apply, ← natCast_valueMultiplicity]
      split_ifs <;> omega
    rw [hdiv]
  refine ⟨S, hS, hbd.mono fun r hr ↦ ?_⟩
  rw [Nat.cast_one, one_mul, one_mul, hlt0 r, hge1 r, add_zero] at hr
  exact hr

/-! ### Section 3: Case 2 (`lahiriAux F G =ᶠ[codiscrete ℂ] 0`) Möbius Analysis -/

/-- **Möbius dichotomy (`\label{e4.6}`, Case 2 of Theorem `\label{t1}`)**: if `g₁, g₂ : ℂ → ℂ` are
non-constant meromorphic functions, `5 ≤ n`, `F = g₁^n` and `G = g₂^n` share `1` IM and `⊤` IM, and
`lahiriAux F G =ᶠ[codiscrete ℂ] 0`, then either `F =ᶠ[codiscrete ℂ] G` or
`(fun z ↦ F z * G z) =ᶠ[codiscrete ℂ] fun _ ↦ 1`. -/
theorem pow_eventuallyEq_or_mul_eventuallyEq_one_of_mobius {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {n : ℕ} (hn : 5 ≤ n)
    (h1 : SharesIM 1 (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n))
    (htop : SharesIM ⊤ (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n))
    (hH0 : lahiriAux (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n) =ᶠ[codiscrete ℂ] 0) :
    (fun z ↦ g₁ z ^ n) =ᶠ[codiscrete ℂ] (fun z ↦ g₂ z ^ n) ∨
      (fun z ↦ g₁ z ^ n * g₂ z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
  classical
  set F : ℂ → ℂ := fun z ↦ g₁ z ^ n
  set G : ℂ → ℂ := fun z ↦ g₂ z ^ n
  have hF : IsNonConstantMeromorphic F := (sharesIM_iff.mp h1).1
  have hG : IsNonConstantMeromorphic G := (sharesIM_iff.mp h1).2.1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨A, B, C, D, hdet, hmob⟩ := exists_mobius_of_lahiriAux_eventuallyEq_zero hF hG hH0
  obtain ⟨Kg₁_0, _, hKg₁_0⟩ := truncatedLogCounting_le_characteristic g₁ 0
  obtain ⟨Kg₁_top, _, hKg₁_top⟩ := truncatedLogCounting_le_characteristic g₁ ⊤
  obtain ⟨Kg₂_0, _, hKg₂_0⟩ := truncatedLogCounting_le_characteristic g₂ 0
  by_cases hC0 : C = 0
  · -- Subcase 2.2.1: `C = 0`, so `A ≠ 0`, `D ≠ 0`, and `F =ᶠ α * G + β` with `α = A / D ≠ 0`
    have hAD : A * D ≠ 0 := by simpa [hC0] using hdet
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAD
    have hD0 : D ≠ 0 := right_ne_zero_of_mul hAD
    set α : ℂ := A / D
    set β : ℂ := B / D
    have hα0 : α ≠ 0 := div_ne_zero hA0 hD0
    have hF_aff : F =ᶠ[codiscrete ℂ] fun z ↦ α * G z + β := by
      refine hmob.mono fun z hz ↦ ?_
      dsimp only at hz ⊢
      rw [hz, hC0, zero_mul, zero_add, add_div]
      dsimp [α, β]; ring
    by_cases hex1 : ∃ z₀ : ℂ, 0 < valueMultiplicity F 1 z₀
    · obtain ⟨z₀, hz₀⟩ := hex1
      have hz₀_G : 0 < valueMultiplicity G 1 z₀ := ((sharesIM_iff.mp h1).2.2 z₀).mp hz₀
      have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
      have hordF1 : 0 < meromorphicOrderAt (fun w ↦ F w - 1) z₀ := by
        have hz₀Z : (0 : ℤ) < (valueMultiplicity F 1 z₀ : ℤ) := Nat.cast_pos.mpr hz₀
        have hc := natCast_valueMultiplicity F 1 z₀
        have hvd : valueDivisor F 1 z₀ =
            max ((meromorphicOrderAt (fun w ↦ F w - 1) z₀).untop₀) 0 := by
          rw [h1_coe, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply (hF.sub_const 1).meromorphic.meromorphicOn (mem_univ z₀)]
        rw [hvd] at hc
        lift meromorphicOrderAt (fun w ↦ F w - 1) z₀ to ℤ
          using (hF.sub_const 1).meromorphicOrderAt_ne_top z₀ with d hd
        simp only [WithTop.untop₀_coe] at hc
        exact_mod_cast (show 0 < d by omega)
      have hordG1 : 0 < meromorphicOrderAt (fun w ↦ G w - 1) z₀ := by
        have hz₀GZ : (0 : ℤ) < (valueMultiplicity G 1 z₀ : ℤ) := Nat.cast_pos.mpr hz₀_G
        have hc := natCast_valueMultiplicity G 1 z₀
        have hvd : valueDivisor G 1 z₀ =
            max ((meromorphicOrderAt (fun w ↦ G w - 1) z₀).untop₀) 0 := by
          rw [h1_coe, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply (hG.sub_const 1).meromorphic.meromorphicOn (mem_univ z₀)]
        rw [hvd] at hc
        lift meromorphicOrderAt (fun w ↦ G w - 1) z₀ to ℤ
          using (hG.sub_const 1).meromorphicOrderAt_ne_top z₀ with d hd
        simp only [WithTop.untop₀_coe] at hc
        exact_mod_cast (show 0 < d by omega)
      have hlimF : Tendsto F (𝓝[≠] z₀) (𝓝 1) := by
        have hl := (tendsto_zero_iff_meromorphicOrderAt_pos ((hF.sub_const 1).meromorphic z₀)).mpr
          hordF1
        simpa using hl.add (tendsto_const_nhds (x := (1 : ℂ)))
      have hlimG : Tendsto G (𝓝[≠] z₀) (𝓝 1) := by
        have hl := (tendsto_zero_iff_meromorphicOrderAt_pos ((hG.sub_const 1).meromorphic z₀)).mpr
          hordG1
        simpa using hl.add (tendsto_const_nhds (x := (1 : ℂ)))
      have hnhds : F =ᶠ[𝓝[≠] z₀] fun z ↦ α * G z + β :=
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hF_aff z₀
      have hlim_rhs : Tendsto (fun z ↦ α * G z + β) (𝓝[≠] z₀) (𝓝 (α * 1 + β)) :=
        (hlimG.const_mul α).add tendsto_const_nhds
      have hαβ : α + β = 1 := by
        have h := tendsto_nhds_unique hlimF (hlim_rhs.congr' hnhds.symm)
        linear_combination -h
      by_cases hβ0 : β = 0
      · left
        have hα1 : α = 1 := by linear_combination hαβ - hβ0
        exact hF_aff.trans (Eventually.of_forall fun z ↦ by
          dsimp only; rw [hα1, hβ0, one_mul, add_zero])
      · exfalso
        -- `F - β =ᶠ α * G`, so `N̄(β; F) = N̄(0; g₂)` and `T(g₂) ≤ T(g₁) + O(1)`
        have hsub_β : (fun z ↦ F z - β) =ᶠ[codiscrete ℂ] fun z ↦ α * G z :=
          hF_aff.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]; ring
        have hNβ_eq : ∀ r : ℝ,
            truncatedLogCounting F (β : WithTop ℂ) r = truncatedLogCounting g₂ 0 r := fun r ↦ by
          have hdiv_eq : valueDivisor F (β : WithTop ℂ) = valueDivisor G 0 := by
            rw [valueDivisor_coe, divisor_congr_codiscreteWithin hsub_β isOpen_univ]
            ext z
            rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
              Function.locallyFinsuppWithin.posPart_apply, posPart_def, posPart_def]
            have hαG_m : Meromorphic (fun w ↦ α * G w) :=
              (Meromorphic.const α).fun_mul hG.meromorphic
            rw [divisor_apply hαG_m.meromorphicOn (mem_univ z),
              divisor_apply hG.meromorphic.meromorphicOn (mem_univ z)]
            change max ((meromorphicOrderAt ((fun _ ↦ α) * G) z).untop₀) 0 = _
            have hord_α : meromorphicOrderAt (fun _ : ℂ ↦ α) z = (0 : ℤ) := by
              rw [meromorphicOrderAt_eq_int_iff analyticAt_const.meromorphicAt]
              exact ⟨fun _ ↦ α, analyticAt_const, hα0, Eventually.of_forall fun _ ↦ by simp⟩
            rw [meromorphicOrderAt_mul (Meromorphic.const α z) (hG.meromorphic z), hord_α,
              WithTop.coe_zero, zero_add]
          rw [← logCounting_truncate_valueDivisor, ← truncatedLogCounting_pow_zero hg₂ hn1 r,
            ← logCounting_truncate_valueDivisor, hdiv_eq]
        have hTG_le : ∃ K_aff ≥ (0 : ℝ), ∀ᶠ r in atTop,
            characteristic g₂ ⊤ r ≤ characteristic g₁ ⊤ r + K_aff := by
          obtain ⟨C_sm, hC_sm⟩ :=
            (isBigO_characteristic_sub_characteristic_const_mul hG.meromorphic hα0).bound
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          refine ⟨max C_sm 0 + log⁺ ‖β‖ + Real.log 2,
            add_nonneg (add_nonneg (le_max_right _ _) posLog_nonneg) hlog2_nn, ?_⟩
          filter_upwards [eventually_ge_atTop (1 : ℝ), hC_sm] with r hr1 hr_sm
          have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
          have hcongr := characteristic_congr_codiscrete (a := ⊤) hF_aff hr0
          have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
            ((Meromorphic.const α).fun_mul hG.meromorphic) (a₀ := -β) (r := r))).2
          have hadd_eq : (fun x ↦ α * G x - -β) = fun z ↦ α * G z + β := by ext z; ring
          rw [hadd_eq, norm_neg] at hshift
          have hsmul_eq : (α • G) = fun x ↦ α * G x := rfl
          rw [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs, norm_one, mul_one, hsmul_eq] at hr_sm
          have hr_sm' : characteristic G ⊤ r - characteristic (fun x ↦ α * G x) ⊤ r ≤ max C_sm 0 :=
            (le_abs_self _).trans (hr_sm.trans (le_max_left _ _))
          have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
          have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
          change characteristic F ⊤ r = _ at hTF
          change characteristic G ⊤ r = _ at hTG
          have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have h1 : (n : ℝ) * characteristic g₂ ⊤ r ≤
              (n : ℝ) * characteristic g₁ ⊤ r + (max C_sm 0 + log⁺ ‖β‖ + Real.log 2) := by linarith
          have h2 : (n : ℝ) * (characteristic g₂ ⊤ r - characteristic g₁ ⊤ r) ≤
              (n : ℝ) * (max C_sm 0 + log⁺ ‖β‖ + Real.log 2) := by
            calc (n : ℝ) * (characteristic g₂ ⊤ r - characteristic g₁ ⊤ r)
                = (n : ℝ) * characteristic g₂ ⊤ r - (n : ℝ) * characteristic g₁ ⊤ r := by ring
              _ ≤ max C_sm 0 + log⁺ ‖β‖ + Real.log 2 := by linarith
              _ ≤ (n : ℝ) * (max C_sm 0 + log⁺ ‖β‖ + Real.log 2) :=
                  le_mul_of_one_le_left
                    (add_nonneg (add_nonneg (le_max_right _ _) posLog_nonneg) hlog2_nn) hn_pos
          have h3 := le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < (n : ℝ))
          linarith
        obtain ⟨K_aff, _, hTG_ev⟩ := hTG_le
        let S_set : Finset ℂ := {0, β}
        have hcard : (#S_set : ℝ) - 1 = 1 := by rw [Finset.card_pair (Ne.symm hβ0)]; norm_num
        obtain ⟨R_F, hRF, hsmt⟩ := hF.secondMainTheorem_ramification S_set
        have hRF_g₁ : IsSmallError g₁ R_F := hg₁.isSmallError_of_pow hn1 hRF
        refine false_of_mul_characteristic_le_isSmallError_single hg₁
          (c := (n : ℝ) - 3) (by
            have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith)
          (hRF_g₁.add (hg₁.isSmallError_const (Kg₁_top + Kg₁_0 + Kg₂_0 + K_aff))) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt, hTG_ev] with r hr1 hr_smt hr_TG
        rw [hcard, one_mul, Finset.sum_pair (Ne.symm hβ0)] at hr_smt
        have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
        rw [h0_coe, truncatedLogCounting_pow_top hg₁ hn1 r,
          truncatedLogCounting_pow_zero hg₁ hn1 r, hNβ_eq r] at hr_smt
        have hram := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero
          hF.meromorphic S_set hr1
        have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
        change characteristic F ⊤ r = _ at hTF
        have hb1 := hKg₁_top hr1
        have hb2 := hKg₁_0 hr1
        have hb3 := hKg₂_0 hr1
        have hn_ring : ((n : ℝ) - 3) * characteristic g₁ ⊤ r =
            (n : ℝ) * characteristic g₁ ⊤ r - 3 * characteristic g₁ ⊤ r := by ring
        linarith
    · exfalso
      push Not at hex1
      have hN1_zero : ∀ r : ℝ, truncatedLogCounting F 1 r = 0 := fun r ↦ by
        have hdiv0 : valueDivisor F 1 = 0 := by
          ext z; rw [← natCast_valueMultiplicity, Nat.eq_zero_of_le_zero (hex1 z)]; rfl
        rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
      obtain ⟨R_F, hRF, hsmt⟩ := hF.secondMainTheorem_zero_one_top_extraDeriv
      have hRF_g₁ : IsSmallError g₁ R_F := hg₁.isSmallError_of_pow hn1 hRF
      refine false_of_mul_characteristic_le_isSmallError_single hg₁
        (c := (n : ℝ) - 2) (by
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
        (hRF_g₁.add (hg₁.isSmallError_const (Kg₁_top + Kg₁_0))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr_smt
      have hex_nn : 0 ≤ extraDerivZeroCounting F r := by
        rw [extraDerivZeroCounting_def]
        refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
        rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
      rw [hN1_zero r, truncatedLogCounting_pow_top hg₁ hn1 r,
        truncatedLogCounting_pow_zero hg₁ hn1 r,
        characteristic_pow_top_eq hg₁.meromorphic n r] at hr_smt
      have hb1 := hKg₁_top hr1
      have hb2 := hKg₁_0 hr1
      have hn_ring : ((n : ℝ) - 2) * characteristic g₁ ⊤ r =
          (n : ℝ) * characteristic g₁ ⊤ r - 2 * characteristic g₁ ⊤ r := by ring
      linarith
  · -- `C ≠ 0` (covers Subcases 2.1 and 2.2.2): first show `G` and `F` have no poles!
    have hG_nopole : ∀ z₀ : ℂ, valueMultiplicity G ⊤ z₀ = 0 := fun z₀ ↦ by
      by_contra hne0
      have hpG : 0 < valueMultiplicity G ⊤ z₀ := Nat.pos_of_ne_zero hne0
      set m := valueMultiplicity G ⊤ z₀
      have hordG : meromorphicOrderAt G z₀ = (((-(m : ℤ)) : ℤ) : WithTop ℤ) := by
        have hpGZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hpG
        have hc : (m : ℤ) = valueDivisor G ⊤ z₀ := natCast_valueMultiplicity G ⊤ z₀
        rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
          divisor_apply hG.meromorphic.meromorphicOn (mem_univ z₀)] at hc
        lift meromorphicOrderAt G z₀ to ℤ using hG.meromorphicOrderAt_ne_top z₀ with d hd
        simp only [WithTop.untop₀_coe] at hc
        have hd_eq : d = -(m : ℤ) := by omega
        exact_mod_cast hd_eq
      obtain ⟨h, hha, hhz, hG_loc⟩ := (meromorphicOrderAt_eq_int_iff (hG.meromorphic z₀)).mp hordG
      let N_loc : ℂ → ℂ := fun z ↦ A * h z + B * (z - z₀) ^ m
      let D_loc : ℂ → ℂ := fun z ↦ C * h z + D * (z - z₀) ^ m
      have hN_an : AnalyticAt ℂ N_loc z₀ :=
        (analyticAt_const.fun_mul hha).fun_add
          (analyticAt_const.fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow m))
      have hD_an : AnalyticAt ℂ D_loc z₀ :=
        (analyticAt_const.fun_mul hha).fun_add
          (analyticAt_const.fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow m))
      have hDz₀ : D_loc z₀ ≠ 0 := by
        dsimp [D_loc]
        rw [sub_self, zero_pow (Nat.pos_iff_ne_zero.mp hpG), mul_zero, add_zero]
        exact mul_ne_zero hC0 hhz
      have hquot_an : AnalyticAt ℂ (fun z ↦ N_loc z / D_loc z) z₀ := hN_an.fun_div hD_an hDz₀
      have hF_nhds : F =ᶠ[𝓝[≠] z₀] fun z ↦ N_loc z / D_loc z := by
        filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hmob z₀, hG_loc,
          eventually_mem_nhdsWithin] with z hFz hGz hz_ne
        have hzm : (z - z₀) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hz_ne)
        rw [hFz, hGz]
        simp only [N_loc, D_loc, smul_eq_mul, zpow_neg, zpow_natCast]
        field_simp [hzm]
      have hordF_nn : 0 ≤ meromorphicOrderAt F z₀ := by
        rw [meromorphicOrderAt_congr hF_nhds]
        exact hquot_an.meromorphicOrderAt_nonneg
      have hpF : 0 < valueMultiplicity F ⊤ z₀ := ((sharesIM_iff.mp htop).2.2 z₀).mpr hpG
      have hcF := natCast_valueMultiplicity F ⊤ z₀
      rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply hF.meromorphic.meromorphicOn (mem_univ z₀)] at hcF
      lift meromorphicOrderAt F z₀ to ℤ using hF.meromorphicOrderAt_ne_top z₀ with df hdf
      have hdf_nn : 0 ≤ df := by exact_mod_cast hordF_nn
      simp only [WithTop.untop₀_coe] at hcF
      omega
    have hF_nopole : ∀ z₀ : ℂ, valueMultiplicity F ⊤ z₀ = 0 := fun z₀ ↦ by
      by_contra hne0
      have hpG := ((sharesIM_iff.mp htop).2.2 z₀).mp (Nat.pos_of_ne_zero hne0)
      rw [hG_nopole z₀] at hpG
      omega
    have hNtopF_zero : ∀ r : ℝ, truncatedLogCounting F ⊤ r = 0 := fun r ↦ by
      have hdiv0 : valueDivisor F ⊤ = 0 := by
        ext z; rw [← natCast_valueMultiplicity, hF_nopole z]; rfl
      rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
    have hNtopG_zero : ∀ r : ℝ, truncatedLogCounting G ⊤ r = 0 := fun r ↦ by
      have hdiv0 : valueDivisor G ⊤ = 0 := by
        ext z; rw [← natCast_valueMultiplicity, hG_nopole z]; rfl
      rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
    -- Normal forms `F₀`, `G₀` are entire on `ℂ`!
    set F₀ := toMeromorphicNFOn F univ
    set G₀ := toMeromorphicNFOn G univ
    have hF₀_cod : F =ᶠ[codiscrete ℂ] F₀ :=
      toMeromorphicNFOn_eqOn_codiscrete hF.meromorphic.meromorphicOn
    have hG₀_cod : G =ᶠ[codiscrete ℂ] G₀ :=
      toMeromorphicNFOn_eqOn_codiscrete hG.meromorphic.meromorphicOn
    have hF₀_an : ∀ z, AnalyticAt ℂ F₀ z := fun z ↦ by
      refine ((meromorphicNFOn_toMeromorphicNFOn F univ (mem_univ z)
        ).meromorphicOrderAt_nonneg_iff_analyticAt).mp ?_
      rw [meromorphicOrderAt_toMeromorphicNFOn hF.meromorphic.meromorphicOn (mem_univ z)]
      lift meromorphicOrderAt F z to ℤ using hF.meromorphicOrderAt_ne_top z with df hdf
      have hcF := natCast_valueMultiplicity F ⊤ z
      rw [hF_nopole z, Nat.cast_zero, valueDivisor_top,
        Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply hF.meromorphic.meromorphicOn (mem_univ z), ← hdf] at hcF
      simp only [WithTop.untop₀_coe] at hcF
      have : 0 ≤ df := by omega
      exact_mod_cast this
    have hG₀_an : ∀ z, AnalyticAt ℂ G₀ z := fun z ↦ by
      refine ((meromorphicNFOn_toMeromorphicNFOn G univ (mem_univ z)
        ).meromorphicOrderAt_nonneg_iff_analyticAt).mp ?_
      rw [meromorphicOrderAt_toMeromorphicNFOn hG.meromorphic.meromorphicOn (mem_univ z)]
      lift meromorphicOrderAt G z to ℤ using hG.meromorphicOrderAt_ne_top z with dg hdg
      have hcG := natCast_valueMultiplicity G ⊤ z
      rw [hG_nopole z, Nat.cast_zero, valueDivisor_top,
        Function.locallyFinsuppWithin.negPart_apply, negPart_def,
        divisor_apply hG.meromorphic.meromorphicOn (mem_univ z), ← hdg] at hcG
      simp only [WithTop.untop₀_coe] at hcG
      have : 0 ≤ dg := by omega
      exact_mod_cast this
    have hF₀_diff : Differentiable ℂ F₀ := fun z ↦ (hF₀_an z).differentiableAt
    have hG₀_diff : Differentiable ℂ G₀ := fun z ↦ (hG₀_an z).differentiableAt
    have hCGD_nc : IsNonConstantMeromorphic (fun z ↦ C * G₀ z + D) := by
      refine isNonConstantMeromorphic_iff.mpr
        ⟨(Meromorphic.const C).fun_mul (fun z ↦ (hG₀_an z).meromorphicAt) |>.fun_add
          (Meromorphic.const D), fun ⟨w, hw⟩ ↦ hG.not_eventuallyEq_const ⟨(w - D) / C, ?_⟩⟩
      filter_upwards [hG₀_cod, hw] with z hGz hwz
      rw [hGz, eq_div_iff hC0]
      linear_combination hwz
    have hrel_all : ∀ z : ℂ, (C * G₀ z + D) * F₀ z = A * G₀ z + B := by
      refine eq_of_continuous_of_eventuallyEq_codiscrete
        (((continuous_const.mul hG₀_diff.continuous).add continuous_const).mul hF₀_diff.continuous)
        ((continuous_const.mul hG₀_diff.continuous).add continuous_const) ?_
      filter_upwards [hF₀_cod.symm, hG₀_cod.symm, hmob,
        hCGD_nc.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun z _ ↦ hCGD_nc.meromorphicOrderAt_ne_top z] with z hFz hGz hmobz hden_nz
      have hdenG : C * G z + D ≠ 0 := by rwa [← hGz]
      rw [hFz, hGz, hmobz, mul_div_cancel₀ _ hdenG]
    have hCGD_nz : ∀ z : ℂ, C * G₀ z + D ≠ 0 := fun z h0 ↦ by
      have hr := hrel_all z
      rw [h0, zero_mul] at hr
      have hGzC : C * G₀ z = -D := by linear_combination h0
      have hrC : A * (C * G₀ z) + B * C = 0 := by linear_combination -C * hr
      rw [hGzC] at hrC
      exact hdet (by linear_combination -hrC)
    by_cases hA0 : A = 0
    · -- Subcase 2.2.2: `A = 0` and `C ≠ 0`, so `(γ * G₀ z + δ) * F₀ z = 1` everywhere!
      have hB0 : B ≠ 0 := by
        intro hb; apply hdet; simp [hA0, hb]
      set γ : ℂ := C / B
      set δ : ℂ := D / B
      have hγ0 : γ ≠ 0 := div_ne_zero hC0 hB0
      have hprod_one : ∀ z : ℂ, (γ * G₀ z + δ) * F₀ z = 1 := fun z ↦ by
        have hr := hrel_all z
        rw [hA0, zero_mul, zero_add] at hr
        dsimp [γ, δ]
        field_simp [hB0]
        linear_combination hr
      have hF₀_nz : ∀ z : ℂ, F₀ z ≠ 0 := fun z hz0 ↦ by
        have hp := hprod_one z; rw [hz0, mul_zero] at hp; exact zero_ne_one hp
      have hNF0_zero : ∀ r : ℝ, truncatedLogCounting F 0 r = 0 := fun r ↦ by
        have hdiv0 : valueDivisor F 0 = 0 := by
          rw [valueDivisor_congr hF₀_cod 0]
          ext z
          have hord0 : meromorphicOrderAt F₀ z = (0 : ℤ) := by
            rw [meromorphicOrderAt_eq_int_iff (hF₀_an z).meromorphicAt]
            exact ⟨F₀, hF₀_an z, hF₀_nz z, Eventually.of_forall fun _ ↦ by simp⟩
          rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply (fun w _ ↦ (hF₀_an w).meromorphicAt) (mem_univ z), hord0]
          rfl
        rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
      by_cases hex1 : ∃ z₀ : ℂ, 0 < valueMultiplicity F 1 z₀
      · obtain ⟨z₀, hz₀⟩ := hex1
        have hz₀_G : 0 < valueMultiplicity G 1 z₀ := ((sharesIM_iff.mp h1).2.2 z₀).mp hz₀
        have heval_one : ∀ {H H₀ : ℂ → ℂ}, IsNonConstantMeromorphic H →
            (∀ w, AnalyticAt ℂ H₀ w) → H =ᶠ[codiscrete ℂ] H₀ →
            0 < valueMultiplicity H 1 z₀ → H₀ z₀ = 1 :=
          fun {H H₀} hH_nc hH₀_an hH₀_cod hz_pos ↦ by
            have hzZ : (0 : ℤ) < (valueMultiplicity H 1 z₀ : ℤ) := Nat.cast_pos.mpr hz_pos
            have hc := natCast_valueMultiplicity H 1 z₀
            have hvd : valueDivisor H 1 z₀ =
                max ((meromorphicOrderAt (fun w ↦ H₀ w - 1) z₀).untop₀) 0 := by
              have h1c : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
              rw [h1c, valueDivisor_congr hH₀_cod ((1 : ℂ) : WithTop ℂ), valueDivisor_coe,
                Function.locallyFinsuppWithin.posPart_apply, posPart_def,
                divisor_apply (fun w _ ↦ ((hH₀_an w).fun_sub analyticAt_const).meromorphicAt)
                  (mem_univ z₀)]
            rw [hvd] at hc
            have hH₀_nc : IsNonConstantMeromorphic H₀ :=
              isNonConstantMeromorphic_iff.mpr ⟨fun w ↦ (hH₀_an w).meromorphicAt,
                fun ⟨w, hw⟩ ↦ hH_nc.not_eventuallyEq_const ⟨w, hH₀_cod.trans hw⟩⟩
            lift meromorphicOrderAt (fun w ↦ H₀ w - 1) z₀ to ℤ
              using (hH₀_nc.sub_const 1).meromorphicOrderAt_ne_top z₀ with d hd
            simp only [WithTop.untop₀_coe] at hc
            have hd_pos : 0 < meromorphicOrderAt (fun w ↦ H₀ w - 1) z₀ := by
              rw [← hd]; exact_mod_cast (show 0 < d by omega)
            exact sub_eq_zero.mp (tendsto_nhds_unique
              (((hH₀_an z₀).fun_sub analyticAt_const).continuousAt.continuousWithinAt
                (s := {z₀}ᶜ)).tendsto
              ((tendsto_zero_iff_meromorphicOrderAt_pos
                ((hH₀_an z₀).fun_sub analyticAt_const).meromorphicAt).mpr hd_pos))
        have hF₀_z₀ : F₀ z₀ = 1 := heval_one hF hF₀_an hF₀_cod hz₀
        have hG₀_z₀ : G₀ z₀ = 1 := heval_one hG hG₀_an hG₀_cod hz₀_G
        have hγδ : γ + δ = 1 := by
          have hp := hprod_one z₀
          rw [hF₀_z₀, hG₀_z₀, mul_one, mul_one] at hp
          exact hp
        by_cases hδ0 : δ = 0
        · right
          have hγ1 : γ = 1 := by linear_combination hγδ - hδ0
          filter_upwards [hF₀_cod, hG₀_cod] with z hFz hGz
          change F z * G z = 1
          rw [hFz, hGz, mul_comm]
          have hp := hprod_one z
          rwa [hγ1, hδ0, one_mul, add_zero] at hp
        · exfalso
          -- `G₀` omits `-δ / γ ≠ 0` and `∞`
          set w₀ : ℂ := -δ / γ
          have hw₀_ne : w₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hδ0) hγ0
          have hG₀_omit : ∀ z : ℂ, G₀ z - w₀ ≠ 0 := fun z hz0 ↦ by
            have hp := hprod_one z
            have hGz : G₀ z = -δ / γ := sub_eq_zero.mp hz0
            rw [hGz, mul_div_cancel₀ _ hγ0, neg_add_cancel, zero_mul] at hp
            exact zero_ne_one hp
          have hNw₀_zero : ∀ r : ℝ, truncatedLogCounting G (w₀ : WithTop ℂ) r = 0 := fun r ↦ by
            have hdiv0 : valueDivisor G (w₀ : WithTop ℂ) = 0 := by
              rw [valueDivisor_congr hG₀_cod (w₀ : WithTop ℂ), valueDivisor_coe]
              ext z
              have han : AnalyticAt ℂ (fun w ↦ G₀ w - w₀) z :=
                (hG₀_an z).fun_sub analyticAt_const
              have hord0 : meromorphicOrderAt (fun w ↦ G₀ w - w₀) z = (0 : ℤ) := by
                rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
                exact ⟨_, han, hG₀_omit z, Eventually.of_forall fun _ ↦ by simp⟩
              rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def,
                divisor_apply (fun w _ ↦ ((hG₀_an w).fun_sub analyticAt_const).meromorphicAt)
                  (mem_univ z), hord0]
              rfl
            rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
          let S_set : Finset ℂ := {0, w₀}
          have hcard : (#S_set : ℝ) - 1 = 1 := by rw [Finset.card_pair hw₀_ne.symm]; norm_num
          obtain ⟨R_G, hRG, hsmt⟩ := hG.secondMainTheorem_ramification S_set
          have hRG_g₂ : IsSmallError g₂ R_G := hg₂.isSmallError_of_pow hn1 hRG
          refine false_of_mul_characteristic_le_isSmallError_single hg₂
            (c := (n : ℝ) - 1) (by
              have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith)
            (hRG_g₂.add (hg₂.isSmallError_const Kg₂_0)) ?_
          filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr_smt
          rw [hcard, one_mul, Finset.sum_pair hw₀_ne.symm] at hr_smt
          have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
          rw [h0_coe, hNtopG_zero r, hNw₀_zero r, truncatedLogCounting_pow_zero hg₂ hn1 r,
            characteristic_pow_top_eq hg₂.meromorphic n r] at hr_smt
          have hram := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero
            hG.meromorphic S_set hr1
          have hb := hKg₂_0 hr1
          have hn_ring : ((n : ℝ) - 1) * characteristic g₂ ⊤ r =
              (n : ℝ) * characteristic g₂ ⊤ r - characteristic g₂ ⊤ r := by ring
          linarith
      · exfalso
        push Not at hex1
        have hN1_zero : ∀ r : ℝ, truncatedLogCounting F 1 r = 0 := fun r ↦ by
          have hdiv0 : valueDivisor F 1 = 0 := by
            ext z; rw [← natCast_valueMultiplicity, Nat.eq_zero_of_le_zero (hex1 z)]; rfl
          rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
        obtain ⟨R_F, hRF, hsmt⟩ := hF.secondMainTheorem_zero_one_top_extraDeriv
        have hRF_g₁ : IsSmallError g₁ R_F := hg₁.isSmallError_of_pow hn1 hRF
        refine false_of_mul_characteristic_le_isSmallError_single hg₁
          (c := (n : ℝ)) (by positivity) hRF_g₁ ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr_smt
        have hex_nn : 0 ≤ extraDerivZeroCounting F r := by
          rw [extraDerivZeroCounting_def]
          refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
          rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
        rw [hNtopF_zero r, hNF0_zero r, hN1_zero r,
          characteristic_pow_top_eq hg₁.meromorphic n r] at hr_smt
        linarith
    · -- Subcase 2.1: `A ≠ 0` and `C ≠ 0`, so `F₀` omits `A / C ≠ 0` and `∞`!
      exfalso
      set w₀ : ℂ := A / C
      have hw₀_ne : w₀ ≠ 0 := div_ne_zero hA0 hC0
      have hF₀_omit : ∀ z : ℂ, F₀ z - w₀ ≠ 0 := fun z hz0 ↦ by
        have hr := hrel_all z
        have hFz : F₀ z = A / C := sub_eq_zero.mp hz0
        rw [hFz] at hr
        field_simp [hC0] at hr
        exact hdet (by linear_combination hr)
      have hNw₀_zero : ∀ r : ℝ, truncatedLogCounting F (w₀ : WithTop ℂ) r = 0 := fun r ↦ by
        have hdiv0 : valueDivisor F (w₀ : WithTop ℂ) = 0 := by
          rw [valueDivisor_congr hF₀_cod (w₀ : WithTop ℂ), valueDivisor_coe]
          ext z
          have han : AnalyticAt ℂ (fun w ↦ F₀ w - w₀) z :=
            (hF₀_an z).fun_sub analyticAt_const
          have hord0 : meromorphicOrderAt (fun w ↦ F₀ w - w₀) z = (0 : ℤ) := by
            rw [meromorphicOrderAt_eq_int_iff han.meromorphicAt]
            exact ⟨_, han, hF₀_omit z, Eventually.of_forall fun _ ↦ by simp⟩
          rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def,
            divisor_apply (fun w _ ↦ ((hF₀_an w).fun_sub analyticAt_const).meromorphicAt)
              (mem_univ z), hord0]
          rfl
        rw [← logCounting_truncate_valueDivisor, hdiv0]; simp
      let S_set : Finset ℂ := {0, w₀}
      have hcard : (#S_set : ℝ) - 1 = 1 := by rw [Finset.card_pair hw₀_ne.symm]; norm_num
      obtain ⟨R_F, hRF, hsmt⟩ := hF.secondMainTheorem_ramification S_set
      have hRF_g₁ : IsSmallError g₁ R_F := hg₁.isSmallError_of_pow hn1 hRF
      refine false_of_mul_characteristic_le_isSmallError_single hg₁
        (c := (n : ℝ) - 1) (by
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
        (hRF_g₁.add (hg₁.isSmallError_const Kg₁_0)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmt] with r hr1 hr_smt
      rw [hcard, one_mul, Finset.sum_pair hw₀_ne.symm] at hr_smt
      have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
      rw [h0_coe, hNtopF_zero r, hNw₀_zero r, truncatedLogCounting_pow_zero hg₁ hn1 r,
        characteristic_pow_top_eq hg₁.meromorphic n r] at hr_smt
      have hram := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero
        hF.meromorphic S_set hr1
      have hb := hKg₁_0 hr1
      have hn_ring : ((n : ℝ) - 1) * characteristic g₁ ⊤ r =
          (n : ℝ) * characteristic g₁ ⊤ r - characteristic g₁ ⊤ r := by ring
      linarith

/-! ### Section 4: Case 1 (`¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)`) and Full Dichotomies -/

/-- The four `(l, m, n)` parameter branches of Theorems `\label{t1}`, `\label{c1}`, and
`\label{t2}`. -/
def PowerSharingBranch (l : ℕ) (m : WithTop ℕ) (n : ℕ) : Prop :=
  (2 ≤ l ∧ m = 0 ∧ 8 ≤ n) ∨
  (2 ≤ l ∧ m = ⊤ ∧ 7 ≤ n) ∨
  (l = 1 ∧ m = 0 ∧ 9 ≤ n) ∨
  (l = 0 ∧ m = 0 ∧ 12 ≤ n)

/-- Unfolding characterization of `PowerSharingBranch`. -/
theorem powerSharingBranch_iff (l : ℕ) (m : WithTop ℕ) (n : ℕ) :
    PowerSharingBranch l m n ↔
      (2 ≤ l ∧ m = 0 ∧ 8 ≤ n) ∨
      (2 ≤ l ∧ m = ⊤ ∧ 7 ≤ n) ∨
      (l = 1 ∧ m = 0 ∧ 9 ≤ n) ∨
      (l = 0 ∧ m = 0 ∧ 12 ≤ n) := by
  rfl

private lemma truncatedLogCounting_one_le_branch_l_eq_one {F G : ℂ → ℂ}
    (h1 : SharesWithWeight 1 1 F G) (htop : SharesWithWeight ⊤ 0 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      truncatedLogCounting F 1 r ≤
        reducedGeValueCounting F 0 2 r + n2Counting G 0 r +
          diffMultCounting ⊤ F G r + truncatedLogCounting G ⊤ r +
          1 / 2 * truncatedLogCounting F 0 r + 1 / 2 * truncatedLogCounting F ⊤ r +
          reducedExtraDerivZeroCounting F r + S₁ r + S₂ r := by
  have h1_0 : SharesWithWeight 1 0 F G := h1.mono (by decide : (0 : WithTop ℕ) ≤ 1)
  have hG : IsNonConstantMeromorphic G := (sharesIM_iff.mp h1.sharesIM).2.1
  obtain ⟨S_c1, S_c2, hSc1, hSc2, h_cso⟩ := commonSimpleOneCounting_le_logCounting_lahiriAux h1_0 hH
  obtain ⟨S_ex, hSex, h_ex2⟩ := exceedMultOneCounting_two_le h1
  obtain ⟨S_off, hSoff, h_off⟩ := derivZeroOffBaseCounting_one_le hG
  refine ⟨S_c1 + S_ex, S_c2 + S_off, hSc1.add hSex, hSc2.add hSoff, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_cso, h_ex2, h_off]
    with r hr1 hr_cso hr_ex2 hr_off
  obtain ⟨hpart, hdm1⟩ := truncatedLogCounting_one_le_partition h1.sharesIM hr1
  have hH_pole := logCounting_lahiriAux_le_reducedGe h1_0 htop hr1
  have hlem27 := two_mul_largerMultOneCounting_le_sub h1 hr1
  have hdiv_off := sub_truncated_one_add_reducedExtra_le_derivZeroOffBase hG hr1
  have hexF_nn : 0 ≤ extraDerivZeroCounting F r := by
    rw [extraDerivZeroCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
    rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
  have hn2G : n2Counting G 0 r = truncatedLogCounting G 0 r + reducedGeValueCounting G 0 2 r :=
    n2Counting_apply G 0 r
  simp only [Pi.add_apply]
  linarith

private lemma truncatedLogCounting_one_le_branch_l_eq_zero {F G : ℂ → ℂ}
    (h1 : SharesWithWeight 1 0 F G) (htop : SharesWithWeight ⊤ 0 F G)
    (hH : ¬ (lahiriAux F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      truncatedLogCounting F 1 r ≤
        n2Counting F 0 r + n2Counting G 0 r +
          truncatedLogCounting F 0 r + truncatedLogCounting G 0 r +
          2 * truncatedLogCounting F ⊤ r + 2 * truncatedLogCounting G ⊤ r +
          diffMultCounting ⊤ F G r + reducedExtraDerivZeroCounting F r +
          S₁ r + S₂ r := by
  have hG : IsNonConstantMeromorphic G := (sharesIM_iff.mp h1.sharesIM).2.1
  obtain ⟨S_c1, S_c2, hSc1, hSc2, h_cso⟩ := commonSimpleOneCounting_le_logCounting_lahiriAux h1 hH
  obtain ⟨S_LF, hSLF, h_LF⟩ := largerMultOneCounting_le h1
  obtain ⟨S_exF, hSexF, h_exF⟩ := exceedMultOneCounting_one_le h1
  obtain ⟨S_exG, hSexG, h_exG⟩ := exceedMultOneCounting_one_symm_le h1
  obtain ⟨S_off, hSoff, h_off⟩ := derivZeroOffBaseCounting_one_le hG
  refine ⟨S_c1 + S_LF + S_exF, S_c2 + S_exG + S_off,
    (hSc1.add hSLF).add hSexF, (hSc2.add hSexG).add hSoff, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h_cso, h_LF, h_exF, h_exG, h_off]
    with r hr1 hr_cso hr_LF hr_exF hr_exG hr_off
  obtain ⟨hpart, hdm1⟩ := truncatedLogCounting_one_le_partition h1.sharesIM hr1
  have hH_pole := logCounting_lahiriAux_le_reducedGe h1 htop hr1
  have hlem29 := largerMultOneCounting_add_two_mul_le_sub h1 hr1
  have hdiv_off := sub_truncated_one_add_reducedExtra_le_derivZeroOffBase hG hr1
  have hexF_nn : 0 ≤ extraDerivZeroCounting F r := by
    rw [extraDerivZeroCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
    rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
  have hexG_nn : 0 ≤ extraDerivZeroCounting G r := by
    rw [extraDerivZeroCounting_def]
    refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
    rw [extraDerivZeroDivisor_apply]; split_ifs <;> positivity
  have hn2F : n2Counting F 0 r = truncatedLogCounting F 0 r + reducedGeValueCounting F 0 2 r :=
    n2Counting_apply F 0 r
  have hn2G : n2Counting G 0 r = truncatedLogCounting G 0 r + reducedGeValueCounting G 0 2 r :=
    n2Counting_apply G 0 r
  simp only [Pi.add_apply]
  linarith

/-- **General meromorphic power-sharing dichotomy (`\label{e4.1}`–`\label{e4.6}`)**: let
`g₁, g₂ : ℂ → ℂ` be non-constant meromorphic functions such that `F = g₁^n` and `G = g₂^n` share
`(1, l)` and `(∞, m)` under `PowerSharingBranch l m n`, and in the `(l = 0, m = 0, 12 ≤ n)` branch
assume `2 * truncatedLogCounting g₂ ⊤ r ≤ characteristic g₂ ⊤ r` for `1 ≤ r` (which holds whenever
every pole of `g₂` has multiplicity `≥ 2`, e.g. `g₂ = iteratedDeriv k f` with `1 ≤ k`). Then
`F =ᶠ[codiscrete ℂ] G` or `(fun z ↦ F z * G z) =ᶠ[codiscrete ℂ] fun _ ↦ 1`. -/
theorem pow_eventuallyEq_or_mul_eventuallyEq_one {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {l : ℕ} {m : WithTop ℕ} {n : ℕ}
    (hbranch : PowerSharingBranch l m n)
    (h1 : SharesWithWeight 1 l (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n))
    (htop : SharesWithWeight ⊤ m (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n))
    (hmult_pole : l = 0 → m = 0 →
      ∀ ⦃r : ℝ⦄, 1 ≤ r → 2 * truncatedLogCounting g₂ ⊤ r ≤ characteristic g₂ ⊤ r) :
    (fun z ↦ g₁ z ^ n) =ᶠ[codiscrete ℂ] (fun z ↦ g₂ z ^ n) ∨
      (fun z ↦ g₁ z ^ n * g₂ z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
  have hn5 : 5 ≤ n := by
    rcases (powerSharingBranch_iff l m n).mp hbranch with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set F : ℂ → ℂ := fun z ↦ g₁ z ^ n
  set G : ℂ → ℂ := fun z ↦ g₂ z ^ n
  by_cases hH0 : lahiriAux F G =ᶠ[codiscrete ℂ] 0
  · exact pow_eventuallyEq_or_mul_eventuallyEq_one_of_mobius hg₁ hg₂ hn5
      h1.sharesIM htop.sharesIM hH0
  · exfalso
    have hF : IsNonConstantMeromorphic F := (sharesIM_iff.mp h1.sharesIM).1
    have hG : IsNonConstantMeromorphic G := (sharesIM_iff.mp h1.sharesIM).2.1
    have h1_0 : SharesWithWeight 1 0 F G := h1.mono bot_le
    have htop_0 : SharesWithWeight ⊤ 0 F G := htop.mono bot_le
    obtain ⟨RF, hRF, hsmtF⟩ := hF.secondMainTheorem_zero_one_top_extraDeriv
    obtain ⟨RG, hRG, hsmtG⟩ := hG.secondMainTheorem_zero_one_top_extraDeriv
    have hRF_g₁ : IsSmallError g₁ RF := hg₁.isSmallError_of_pow hn1 hRF
    have hRG_g₂ : IsSmallError g₂ RG := hg₂.isSmallError_of_pow hn1 hRG
    obtain ⟨Kg₁_0, _, hKg₁_0⟩ := truncatedLogCounting_le_characteristic g₁ 0
    obtain ⟨Kg₂_0, _, hKg₂_0⟩ := truncatedLogCounting_le_characteristic g₂ 0
    obtain ⟨Kg₁_top, _, hKg₁_top⟩ := truncatedLogCounting_le_characteristic g₁ ⊤
    obtain ⟨Kg₂_top, _, hKg₂_top⟩ := truncatedLogCounting_le_characteristic g₂ ⊤
    have hlog1_le : ∀ {H : ℂ → ℂ}, IsNonConstantMeromorphic H → ∀ r : ℝ,
        logCounting H 1 r ≤ characteristic H ⊤ r +
          (max |Real.log ‖H 0 - 1‖|
            |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ H w - 1) 0‖| +
            log⁺ ‖(1 : ℂ)‖ + Real.log 2) := fun {H} hH_nc r ↦ by
      have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
        hH_nc.meromorphic (a₀ := (1 : ℂ)) (r := r))).1
      have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
        (hH_nc.sub_const 1).meromorphic (R := r))).1
      have hp : 0 ≤ proximity (fun w ↦ H w - 1)⁻¹ ⊤ r := proximity_nonneg r
      have h1c : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
      rw [h1c, logCounting_coe_eq_logCounting_sub_const_zero]
      change logCounting (fun w ↦ H w - 1) 0 r ≤ _
      rw [← logCounting_inv]
      simp only [characteristic, Pi.add_apply] at hsh hinv ⊢
      linarith
    rcases (powerSharingBranch_iff l m n).mp hbranch with
      ⟨hl2, hm0, hn8⟩ | ⟨hl2, hmtop, hn7⟩ | ⟨hl1, hm0, hn9⟩ | ⟨hl0, hm0, hn12⟩
    · -- Branch (i): `2 ≤ l`, `m = 0`, `8 ≤ n`
      obtain ⟨Sc1, Sc2, hSc1, hSc2, h_cso⟩ :=
        commonSimpleOneCounting_le_logCounting_lahiriAux h1_0 hH0
      have hSc1_g₁ := hg₁.isSmallError_of_pow hn1 hSc1
      have hSc2_g₂ := hg₂.isSmallError_of_pow hn1 hSc2
      let CF1 := max |Real.log ‖F 0 - 1‖|
        |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ F w - 1) 0‖| + log⁺ ‖(1 : ℂ)‖ + Real.log 2
      let CG1 := max |Real.log ‖G 0 - 1‖|
        |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ G w - 1) 0‖| + log⁺ ‖(1 : ℂ)‖ + Real.log 2
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := ((n : ℝ) - 7) / 2) (by
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          linarith)
        ((hRF_g₁.add hSc1_g₁).add
          (hg₁.isSmallError_const (1 / 2 * CF1 + 2 * Kg₁_0 + 3 / 2 * Kg₁_top)))
        ((hRG_g₂.add hSc2_g₂).add
          (hg₂.isSmallError_const (1 / 2 * CG1 + 2 * Kg₂_0 + 3 / 2 * Kg₂_top))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, h_cso]
        with r hr1 hr_smtF hr_smtG hr_cso
      have hlem22 := truncatedLogCounting_one_add_le_half_logCounting h1 hr1
      have hH_pole := logCounting_lahiriAux_le_reducedGe h1_0 htop_0 hr1
      have hN1F : logCounting F 1 r ≤ characteristic F ⊤ r + CF1 := hlog1_le hF r
      have hN1G : logCounting G 1 r ≤ characteristic G ⊤ r + CG1 := hlog1_le hG r
      have hdm1_nn : 0 ≤ diffMultCounting 1 F G r := by
        rw [diffMultCounting_def]
        refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
        rw [diffMultDivisor_apply]; split_ifs <;> positivity
      have hl2R : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have hl_ge : 0 ≤ ((l : ℝ) - 3 / 2) * diffMultCounting 1 F G r :=
        mul_nonneg (by linarith) hdm1_nn
      have hl_ring : ((l : ℝ) - 1 / 2) * diffMultCounting 1 F G r - diffMultCounting 1 F G r =
          ((l : ℝ) - 3 / 2) * diffMultCounting 1 F G r := by ring
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hdm_top := diffMultCounting_top_le_truncated (F := F) (G := G) hr1
      have htop_eq := truncatedLogCounting_eq_of_sharesIM_local htop_0.sharesIM r
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hrF := reducedGeValueCounting_pow_zero_two hg₁ hn2 r
      have hrG := reducedGeValueCounting_pow_zero_two hg₂ hn2 r
      have htF := truncatedLogCounting_pow_top hg₁ hn1 r
      have htG := truncatedLogCounting_pow_top hg₂ hn1 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change reducedGeValueCounting F 0 2 r = _ at hrF
      change reducedGeValueCounting G 0 2 r = _ at hrG
      change truncatedLogCounting F ⊤ r = _ at htF
      change truncatedLogCounting G ⊤ r = _ at htG
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1
      have hb3 := hKg₁_top hr1; have hb4 := hKg₂_top hr1
      have hn_ring : ((n : ℝ) - 7) / 2 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          1 / 2 * ((n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r) -
            7 / 2 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith
    · -- Branch (ii): `2 ≤ l`, `m = ⊤`, `7 ≤ n`
      have htop_CM : SharesCM ⊤ F G := by
        rw [sharesCM_iff_sharesWithWeight_top]; rwa [hmtop] at htop
      obtain ⟨Sc1, Sc2, hSc1, hSc2, h_cso⟩ :=
        commonSimpleOneCounting_le_logCounting_lahiriAux h1_0 hH0
      have hSc1_g₁ := hg₁.isSmallError_of_pow hn1 hSc1
      have hSc2_g₂ := hg₂.isSmallError_of_pow hn1 hSc2
      let CF1 := max |Real.log ‖F 0 - 1‖|
        |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ F w - 1) 0‖| + log⁺ ‖(1 : ℂ)‖ + Real.log 2
      let CG1 := max |Real.log ‖G 0 - 1‖|
        |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ G w - 1) 0‖| + log⁺ ‖(1 : ℂ)‖ + Real.log 2
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := ((n : ℝ) - 6) / 2) (by
          have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
          linarith)
        ((hRF_g₁.add hSc1_g₁).add
          (hg₁.isSmallError_const (1 / 2 * CF1 + 2 * Kg₁_0 + Kg₁_top)))
        ((hRG_g₂.add hSc2_g₂).add
          (hg₂.isSmallError_const (1 / 2 * CG1 + 2 * Kg₂_0 + Kg₂_top))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, h_cso]
        with r hr1 hr_smtF hr_smtG hr_cso
      have hlem22 := truncatedLogCounting_one_add_le_half_logCounting h1 hr1
      have hH_pole := logCounting_lahiriAux_le_reducedGe h1_0 htop_0 hr1
      rw [diffMultCounting_top_eq_zero_of_sharesCM htop_CM r] at hH_pole
      have hN1F : logCounting F 1 r ≤ characteristic F ⊤ r + CF1 := hlog1_le hF r
      have hN1G : logCounting G 1 r ≤ characteristic G ⊤ r + CG1 := hlog1_le hG r
      have hdm1_nn : 0 ≤ diffMultCounting 1 F G r := by
        rw [diffMultCounting_def]
        refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z ↦ ?_) hr1
        rw [diffMultDivisor_apply]; split_ifs <;> positivity
      have hl2R : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have hl_ge : 0 ≤ ((l : ℝ) - 3 / 2) * diffMultCounting 1 F G r :=
        mul_nonneg (by linarith) hdm1_nn
      have hl_ring : ((l : ℝ) - 1 / 2) * diffMultCounting 1 F G r - diffMultCounting 1 F G r =
          ((l : ℝ) - 3 / 2) * diffMultCounting 1 F G r := by ring
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hrF := reducedGeValueCounting_pow_zero_two hg₁ hn2 r
      have hrG := reducedGeValueCounting_pow_zero_two hg₂ hn2 r
      have htF := truncatedLogCounting_pow_top hg₁ hn1 r
      have htG := truncatedLogCounting_pow_top hg₂ hn1 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change reducedGeValueCounting F 0 2 r = _ at hrF
      change reducedGeValueCounting G 0 2 r = _ at hrG
      change truncatedLogCounting F ⊤ r = _ at htF
      change truncatedLogCounting G ⊤ r = _ at htG
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1
      have hb3 := hKg₁_top hr1; have hb4 := hKg₂_top hr1
      have hn_ring : ((n : ℝ) - 6) / 2 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          1 / 2 * ((n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r) -
            3 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith
    · -- Branch (iii): `l = 1`, `m = 0`, `9 ≤ n`
      have h1_1 : SharesWithWeight 1 1 F G := by simpa [hl1] using h1
      have hH_symm : ¬ (lahiriAux G F =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hH0 (by
        filter_upwards [h0] with z hz
        simp only [lahiriAux_apply, Pi.zero_apply] at hz ⊢
        linear_combination -hz)
      obtain ⟨SF1, SG1, hSF1, hSG1, he42⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_one h1_1 htop_0 hH0
      obtain ⟨SG2, SF2, hSG2, hSF2, he43⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_one h1_1.symm htop_0.symm hH_symm
      have hS1 := hg₁.isSmallError_of_pow hn1 ((hSF1.add hSF2))
      have hS2 := hg₂.isSmallError_of_pow hn1 ((hSG1.add hSG2))
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := (n : ℝ) - 8) (by
          have : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
          linarith)
        ((hRF_g₁.add hS1).add (hg₁.isSmallError_const (9 / 2 * Kg₁_0 + 7 / 2 * Kg₁_top)))
        ((hRG_g₂.add hS2).add (hg₂.isSmallError_const (9 / 2 * Kg₂_0 + 7 / 2 * Kg₂_top))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, he42, he43]
        with r hr1 hr_smtF hr_smtG hr42 hr43
      rw [diffMultCounting_comm ⊤ G F] at hr43
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hdm_top := diffMultCounting_top_le_truncated (F := F) (G := G) hr1
      have htop_eq := truncatedLogCounting_eq_of_sharesIM_local htop_0.sharesIM r
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hrF := reducedGeValueCounting_pow_zero_two hg₁ hn2 r
      have hrG := reducedGeValueCounting_pow_zero_two hg₂ hn2 r
      have hn2F := n2Counting_pow_zero hg₁ hn2 r
      have hn2G := n2Counting_pow_zero hg₂ hn2 r
      have htF := truncatedLogCounting_pow_top hg₁ hn1 r
      have htG := truncatedLogCounting_pow_top hg₂ hn1 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change reducedGeValueCounting F 0 2 r = _ at hrF
      change reducedGeValueCounting G 0 2 r = _ at hrG
      change n2Counting F 0 r = _ at hn2F
      change n2Counting G 0 r = _ at hn2G
      change truncatedLogCounting F ⊤ r = _ at htF
      change truncatedLogCounting G ⊤ r = _ at htG
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1
      have hb3 := hKg₁_top hr1; have hb4 := hKg₂_top hr1
      have hn_ring : ((n : ℝ) - 8) * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          (n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r -
            8 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith
    · -- Branch (iv): `l = 0`, `m = 0`, `12 ≤ n`, with `2 * N̄(∞; g₂) ≤ T(g₂)`
      have hH_symm : ¬ (lahiriAux G F =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hH0 (by
        filter_upwards [h0] with z hz
        simp only [lahiriAux_apply, Pi.zero_apply] at hz ⊢
        linear_combination -hz)
      obtain ⟨SF1, SG1, hSF1, hSG1, he44⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_zero h1_0 htop_0 hH0
      obtain ⟨SG2, SF2, hSG2, hSF2, he45⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_zero h1_0.symm htop_0.symm hH_symm
      have hS1 := hg₁.isSmallError_of_pow hn1 (hSF1.add hSF2)
      have hS2 := hg₂.isSmallError_of_pow hn1 (hSG1.add hSG2)
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := (n : ℝ) - 11) (by
          have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
          linarith)
        ((hRF_g₁.add hS1).add (hg₁.isSmallError_const (7 * Kg₁_0 + 4 * Kg₁_top)))
        ((hRG_g₂.add hS2).add (hg₂.isSmallError_const (7 * Kg₂_0))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, he44, he45]
        with r hr1 hr_smtF hr_smtG hr44 hr45
      rw [diffMultCounting_comm ⊤ G F] at hr45
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hdm_top := diffMultCounting_top_le_truncated (F := F) (G := G) hr1
      have htop_eq := truncatedLogCounting_eq_of_sharesIM_local htop_0.sharesIM r
      have hpole_g₂ := hmult_pole hl0 hm0 hr1
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hn2F := n2Counting_pow_zero hg₁ hn2 r
      have hn2G := n2Counting_pow_zero hg₂ hn2 r
      have htF := truncatedLogCounting_pow_top hg₁ hn1 r
      have htG := truncatedLogCounting_pow_top hg₂ hn1 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change n2Counting F 0 r = _ at hn2F
      change n2Counting G 0 r = _ at hn2G
      change truncatedLogCounting F ⊤ r = _ at htF
      change truncatedLogCounting G ⊤ r = _ at htG
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1; have hb3 := hKg₁_top hr1
      have hn_ring : ((n : ℝ) - 11) * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          (n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r -
            11 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith

/-- **Entire power-sharing dichotomy (Theorem `\label{t3}`)**: if `g₁, g₂ : ℂ → ℂ` are entire
non-constant functions such that `F = g₁^n` and `G = g₂^n` share `(1, l)` under
`(1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n)`, then either `F =ᶠ[codiscrete ℂ] G` or
`(fun z ↦ F z * G z) =ᶠ[codiscrete ℂ] fun _ ↦ 1`. -/
theorem pow_eventuallyEq_or_mul_eventuallyEq_one_entire {g₁ g₂ : ℂ → ℂ}
    (hg₁_diff : Differentiable ℂ g₁) (hg₂_diff : Differentiable ℂ g₂)
    (hg₁ : IsNonConstantMeromorphic g₁) (hg₂ : IsNonConstantMeromorphic g₂)
    {l n : ℕ} (hbranch : (1 ≤ l ∧ 5 ≤ n) ∨ (l = 0 ∧ 8 ≤ n))
    (h1 : SharesWithWeight 1 l (fun z ↦ g₁ z ^ n) (fun z ↦ g₂ z ^ n)) :
    (fun z ↦ g₁ z ^ n) =ᶠ[codiscrete ℂ] (fun z ↦ g₂ z ^ n) ∨
      (fun z ↦ g₁ z ^ n * g₂ z ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) := by
  have hn5 : 5 ≤ n := by rcases hbranch with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set F : ℂ → ℂ := fun z ↦ g₁ z ^ n
  set G : ℂ → ℂ := fun z ↦ g₂ z ^ n
  have hF : IsNonConstantMeromorphic F := (sharesIM_iff.mp h1.sharesIM).1
  have hG : IsNonConstantMeromorphic G := (sharesIM_iff.mp h1.sharesIM).2.1
  have hnopole₁ : ∀ z, valueMultiplicity g₁ ⊤ z = 0 := fun z ↦ by
    have hc := natCast_valueMultiplicity g₁ ⊤ z
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hg₁.meromorphic.meromorphicOn (mem_univ z)] at hc
    lift meromorphicOrderAt g₁ z to ℤ using hg₁.meromorphicOrderAt_ne_top z with d hd
    have hnn := (hg₁_diff.analyticAt z).meromorphicOrderAt_nonneg
    rw [← hd] at hnn
    have hd_nn : 0 ≤ d := by exact_mod_cast hnn
    simp only [WithTop.untop₀_coe] at hc
    omega
  have hnopole₂ : ∀ z, valueMultiplicity g₂ ⊤ z = 0 := fun z ↦ by
    have hc := natCast_valueMultiplicity g₂ ⊤ z
    rw [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply, negPart_def,
      divisor_apply hg₂.meromorphic.meromorphicOn (mem_univ z)] at hc
    lift meromorphicOrderAt g₂ z to ℤ using hg₂.meromorphicOrderAt_ne_top z with d hd
    have hnn := (hg₂_diff.analyticAt z).meromorphicOrderAt_nonneg
    rw [← hd] at hnn
    have hd_nn : 0 ≤ d := by exact_mod_cast hnn
    simp only [WithTop.untop₀_coe] at hc
    omega
  have htop_CM : SharesCM ⊤ F G := by
    refine sharesCM_iff.mpr ⟨hF, hG, fun z ↦ ?_⟩
    have hcF := natCast_valueMultiplicity F ⊤ z
    have hcG := natCast_valueMultiplicity G ⊤ z
    dsimp [F, G] at hcF hcG ⊢
    rw [valueDivisor_pow_top hg₁ n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
      nsmul_eq_mul, ← natCast_valueMultiplicity g₁ ⊤ z, hnopole₁ z, Nat.cast_zero, mul_zero] at hcF
    rw [valueDivisor_pow_top hg₂ n, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
      nsmul_eq_mul, ← natCast_valueMultiplicity g₂ ⊤ z, hnopole₂ z, Nat.cast_zero, mul_zero] at hcG
    exact_mod_cast hcF.trans hcG.symm
  have htop_0 : SharesWithWeight ⊤ 0 F G := htop_CM.sharesWithWeight 0
  have hNtopF0 : ∀ r : ℝ, truncatedLogCounting F ⊤ r = 0 := fun r ↦ by
    have hdiv0 : valueDivisor g₁ ⊤ = 0 := by
      ext z; rw [← natCast_valueMultiplicity, hnopole₁ z]; rfl
    rw [truncatedLogCounting_pow_top hg₁ hn1 r, ← logCounting_truncate_valueDivisor, hdiv0]; simp
  have hNtopG0 : ∀ r : ℝ, truncatedLogCounting G ⊤ r = 0 := fun r ↦ by
    have hdiv0 : valueDivisor g₂ ⊤ = 0 := by
      ext z; rw [← natCast_valueMultiplicity, hnopole₂ z]; rfl
    rw [truncatedLogCounting_pow_top hg₂ hn1 r, ← logCounting_truncate_valueDivisor, hdiv0]; simp
  by_cases hH0 : lahiriAux F G =ᶠ[codiscrete ℂ] 0
  · exact pow_eventuallyEq_or_mul_eventuallyEq_one_of_mobius hg₁ hg₂ hn5
      h1.sharesIM htop_0.sharesIM hH0
  · exfalso
    have h1_0 : SharesWithWeight 1 0 F G := h1.mono bot_le
    obtain ⟨RF, hRF, hsmtF⟩ := hF.secondMainTheorem_zero_one_top_extraDeriv
    obtain ⟨RG, hRG, hsmtG⟩ := hG.secondMainTheorem_zero_one_top_extraDeriv
    have hRF_g₁ : IsSmallError g₁ RF := hg₁.isSmallError_of_pow hn1 hRF
    have hRG_g₂ : IsSmallError g₂ RG := hg₂.isSmallError_of_pow hn1 hRG
    obtain ⟨Kg₁_0, _, hKg₁_0⟩ := truncatedLogCounting_le_characteristic g₁ 0
    obtain ⟨Kg₂_0, _, hKg₂_0⟩ := truncatedLogCounting_le_characteristic g₂ 0
    have hH_symm : ¬ (lahiriAux G F =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ hH0 (by
      filter_upwards [h0] with z hz
      simp only [lahiriAux_apply, Pi.zero_apply] at hz ⊢
      linear_combination -hz)
    rcases hbranch with ⟨hl1, _⟩ | ⟨_, hn8⟩
    · -- Entire branch (i): `1 ≤ l`, `5 ≤ n` (`n - 9/2 ≥ 1/2`)
      have h1_1 : SharesWithWeight 1 1 F G :=
        h1.mono (WithTop.coe_le_coe.mpr hl1)
      obtain ⟨SF1, SG1, hSF1, hSG1, he42⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_one h1_1 htop_0 hH0
      obtain ⟨SG2, SF2, hSG2, hSF2, he43⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_one h1_1.symm htop_0.symm hH_symm
      have hS1 := hg₁.isSmallError_of_pow hn1 (hSF1.add hSF2)
      have hS2 := hg₂.isSmallError_of_pow hn1 (hSG1.add hSG2)
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := (n : ℝ) - 9 / 2) (by
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
          linarith)
        ((hRF_g₁.add hS1).add (hg₁.isSmallError_const (9 / 2 * Kg₁_0)))
        ((hRG_g₂.add hS2).add (hg₂.isSmallError_const (9 / 2 * Kg₂_0))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, he42, he43]
        with r hr1 hr_smtF hr_smtG hr42 hr43
      rw [diffMultCounting_comm ⊤ G F] at hr43
      rw [diffMultCounting_top_eq_zero_of_sharesCM htop_CM r, hNtopF0 r, hNtopG0 r] at hr42 hr43
      rw [hNtopF0 r] at hr_smtF
      rw [hNtopG0 r] at hr_smtG
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hrF := reducedGeValueCounting_pow_zero_two hg₁ hn2 r
      have hrG := reducedGeValueCounting_pow_zero_two hg₂ hn2 r
      have hn2F := n2Counting_pow_zero hg₁ hn2 r
      have hn2G := n2Counting_pow_zero hg₂ hn2 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change reducedGeValueCounting F 0 2 r = _ at hrF
      change reducedGeValueCounting G 0 2 r = _ at hrG
      change n2Counting F 0 r = _ at hn2F
      change n2Counting G 0 r = _ at hn2G
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1
      have hn_ring : ((n : ℝ) - 9 / 2) * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          (n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r -
            9 / 2 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith
    · -- Entire branch (ii): `l = 0`, `8 ≤ n` (`n - 7 ≥ 1`)
      obtain ⟨SF1, SG1, hSF1, hSG1, he44⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_zero h1_0 htop_0 hH0
      obtain ⟨SG2, SF2, hSG2, hSF2, he45⟩ :=
        truncatedLogCounting_one_le_branch_l_eq_zero h1_0.symm htop_0.symm hH_symm
      have hS1 := hg₁.isSmallError_of_pow hn1 (hSF1.add hSF2)
      have hS2 := hg₂.isSmallError_of_pow hn1 (hSG1.add hSG2)
      refine false_of_mul_characteristic_le_isSmallError hg₁ hg₂
        (c := (n : ℝ) - 7) (by
          have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          linarith)
        ((hRF_g₁.add hS1).add (hg₁.isSmallError_const (7 * Kg₁_0)))
        ((hRG_g₂.add hS2).add (hg₂.isSmallError_const (7 * Kg₂_0))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hsmtF, hsmtG, he44, he45]
        with r hr1 hr_smtF hr_smtG hr44 hr45
      rw [diffMultCounting_comm ⊤ G F] at hr45
      rw [diffMultCounting_top_eq_zero_of_sharesCM htop_CM r, hNtopF0 r, hNtopG0 r] at hr44 hr45
      rw [hNtopF0 r] at hr_smtF
      rw [hNtopG0 r] at hr_smtG
      have hexF := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting F hr1
      have hexG := reducedExtraDerivZeroCounting_le_extraDerivZeroCounting G hr1
      have hTF := characteristic_pow_top_eq hg₁.meromorphic n r
      have hTG := characteristic_pow_top_eq hg₂.meromorphic n r
      change characteristic F ⊤ r = _ at hTF
      change characteristic G ⊤ r = _ at hTG
      have h0F := truncatedLogCounting_pow_zero hg₁ hn1 r
      have h0G := truncatedLogCounting_pow_zero hg₂ hn1 r
      have hn2F := n2Counting_pow_zero hg₁ hn2 r
      have hn2G := n2Counting_pow_zero hg₂ hn2 r
      change truncatedLogCounting F 0 r = _ at h0F
      change truncatedLogCounting G 0 r = _ at h0G
      change n2Counting F 0 r = _ at hn2F
      change n2Counting G 0 r = _ at hn2G
      have hb1 := hKg₁_0 hr1; have hb2 := hKg₂_0 hr1
      have hn_ring : ((n : ℝ) - 7) * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) =
          (n : ℝ) * characteristic g₁ ⊤ r + (n : ℝ) * characteristic g₂ ⊤ r -
            7 * (characteristic g₁ ⊤ r + characteristic g₂ ⊤ r) := by ring
      linarith

end Papers.arxiv_2107_12345
