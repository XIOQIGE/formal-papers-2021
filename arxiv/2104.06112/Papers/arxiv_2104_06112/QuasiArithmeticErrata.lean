module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2104_06112.QuasiArithmeticLDP

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Benchmark Quasi-Arithmetic LDPs and Theorem 2.2 Errata Counterexamples

This module completes Section 2 (`arXiv:2104.06112v2`, lines 169–176) under standard Lean axioms
by establishing unconditional large deviation principles for all benchmark quasi-arithmetic
generator families from Section 1.1 and providing self-contained counterexamples to the two
inaccuracies in the printed statement of Theorem 2.2:

* **Unconditional interior benchmark LDPs on `ℍ`**: Boundary-infinite-rate verification,
  `IsGoodRateFunction`, `HasLDP` on `ℍ`, and almost-sure `ℍ`-membership for `cayleyGen β`
  (`β : ℍ`), `shiftedInvGen γ` (`γ : ℍ`), and `shiftedLogGen γ` (`γ : ℍ`).
* **Boundary-strip LDP on `closedUHPSlit (-γ)`**: For `shiftedLogGen γ` with `γ ∈ ℝ`
  (`γ.im = 0`), `IsGoodRateFunction` and `HasLDP` on the punctured closed upper half-plane
  `closedUHPSlit (-γ)` via the strip homeomorphism onto `{ζ : ℂ | ζ.im ∈ [0, π]}`.
* **Erratum 1a (`printedQuasiArithRateLiteral`, line 173)**: Literal formalization of the printed
  rate formula on line 173 (where `f(z)` appears inside the expectation instead of `f(X₁)`),
  proof that it vanishes identically on `ℍ`, and refutation of `HasLDP` on `ℍ` (both universally
  and concretely on `(ℕ → ℝ, Measure.infinitePi)`).
* **Erratum 1b (`uhpLog`, line 175)**: For the admissible boundary generator `f = uhpLog`
  (`γ = 0 ∈ closedUHP`, lines 140, 144–146) under `θ = i`, proof that
  `P(Im(Y_{n+1}) = 0) ≥ 2^{-(n+1)} > 0` for every `n` and refutation of `IsGoodRateFunction`
  on `ℍ` via sequences approaching `1 ∈ ℝ \ ℍ` inside the `log 4`-sublevel set.

## Main declarations

* `Papers.«arxiv-2104.06112».hasLDP_quasiArithEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».hasLDP_quasiArithEstimator_shiftedInvGen`
* `Papers.«arxiv-2104.06112».hasLDP_quasiArithEstimator_shiftedLogGen_uhp`
* `Papers.«arxiv-2104.06112».hasLDP_quasiArithEstimator_shiftedLogGen_slit`
* `Papers.«arxiv-2104.06112».printedQuasiArithRateLiteral`
* `Papers.«arxiv-2104.06112».printedQuasiArithRateLiteral_eq_zero`
* `Papers.«arxiv-2104.06112».not_hasLDP_printedQuasiArithRateLiteral_cayleyGen`
* `Papers.«arxiv-2104.06112».not_hasLDP_printedQuasiArithRateLiteral_infinitePi`
* `Papers.«arxiv-2104.06112».prob_quasiArithEstimator_uhpLog_im_eq_zero_ge`
* `Papers.«arxiv-2104.06112».not_isGoodRateFunction_quasiArithRate_uhpLog`

## Source correspondence

* Section 1.1 (`2-LDP-GM-revision.tex`, lines 139–150) & Section 2 (lines 169–176):
  benchmark specializations of Theorem 2.2 (`cayleyGen`, `shiftedInvGen`, `shiftedLogGen`).

## Formalization notes

* Formalizes Errata 1a and 1b for Theorem 2.2 (lines 173 and 175 of `arXiv:2104.06112v2`); see
  `README.md#formalization-notes` for mathematical details.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open TauCeti.Probability
open scoped ENNReal NNReal Real

/-! ### 1. Unconditional interior benchmark LDPs on `ℍ` (`cayleyGen`, `shiftedInvGen`) -/

/-- Outside `openUnitDisc = cayleyGen β '' ℍ`, the sample Cramér rate of `cayleyGen β` is `∞`. -/
theorem quasiArithSampleRate_cayleyGen_eq_top_of_not_mem (β θ : ℍ) {w : ℂ}
    (hw : w ∉ cayleyGen β '' Set.range (UpperHalfPlane.coe : ℍ → ℂ)) :
    quasiArithSampleRate θ (cayleyGen β) w = ∞ := by
  rw [range_upperHalfPlane_coe, image_cayleyGen_upperHalfPlane, mem_openUnitDisc_iff, not_lt]
    at hw
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le one_pos hw
  have hf_gen := isQuasiArithmeticGenerator_cayleyGen β
  have hint_all : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x : ℝ ↦ Real.exp ((t * w.re) * (cayleyGen β (x : ℂ)).re +
        (t * w.im) * (cayleyGen β (x : ℂ)).im)) (cauchyUHP θ) :=
    fun t _ ↦ integrable_exp_linear_of_norm_le hf_gen θ
      (fun x ↦ (by rw [cayleyGen_apply, norm_cayleyKernel_ofReal] : ‖cayleyGen β (x : ℂ)‖ ≤ 1))
      (t * w.re) (t * w.im)
  let x_tan : ℝ := (mobiusFromDisc β (w / (‖w‖ : ℂ))).re
  refine quasiArithSampleRate_eq_top_of_supporting_halfspace hf_gen ?_ hint_all
  have hsingle : ∀ᵐ x : ℝ ∂cauchyUHP θ, x ≠ x_tan := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ x_tan} = {x_tan} by ext; simp]
    exact cauchyUHP_singleton θ x_tan
  filter_upwards [hsingle] with x hx
  have hnorm1 : ‖cayleyGen β (x : ℂ)‖ = 1 := by
    rw [cayleyGen_apply, norm_cayleyKernel_ofReal]
  have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hcs_lt : w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im < ‖w‖ := by
    have hsq : (w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im) ^ 2 +
        (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re) ^ 2 =
        ‖w‖ ^ 2 := by
      have h2 : (cayleyGen β (x : ℂ)).re ^ 2 + (cayleyGen β (x : ℂ)).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm1, one_pow]
      calc (w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im) ^ 2 +
            (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re) ^ 2
        _ = (w.re ^ 2 + w.im ^ 2) *
              ((cayleyGen β (x : ℂ)).re ^ 2 + (cayleyGen β (x : ℂ)).im ^ 2) := by ring
        _ = ‖w‖ ^ 2 := by rw [hw2, h2, mul_one]
    have hle : w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im ≤ ‖w‖ := by
      nlinarith [sq_nonneg (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re)]
    refine lt_of_le_of_ne hle fun heq_prod ↦ hx ?_
    have hcross_zero : w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re = 0 := by
      nlinarith [sq_nonneg (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re)]
    have hre_id : (w.re ^ 2 + w.im ^ 2) * (cayleyGen β (x : ℂ)).re =
        w.re * (w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im) -
          w.im * (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re) := by ring
    have him_id : (w.re ^ 2 + w.im ^ 2) * (cayleyGen β (x : ℂ)).im =
        w.im * (w.re * (cayleyGen β (x : ℂ)).re + w.im * (cayleyGen β (x : ℂ)).im) +
          w.re * (w.re * (cayleyGen β (x : ℂ)).im - w.im * (cayleyGen β (x : ℂ)).re) := by ring
    rw [hw2, heq_prod, hcross_zero, mul_zero, sub_zero] at hre_id
    rw [hw2, heq_prod, hcross_zero, mul_zero, add_zero] at him_id
    have hunit_eq : cayleyGen β (x : ℂ) = w / (‖w‖ : ℂ) := by
      apply Complex.ext
      · rw [div_ofReal_re]
        exact (eq_div_iff hw_pos.ne').mpr
          (mul_left_cancel₀ hw_pos.ne' (by linear_combination hre_id))
      · rw [div_ofReal_im]
        exact (eq_div_iff hw_pos.ne').mpr
          (mul_left_cancel₀ hw_pos.ne' (by linear_combination him_id))
    have hx_eq : (x : ℂ) = mobiusFromDisc β (w / (‖w‖ : ℂ)) := by
      rw [← hunit_eq, mobiusFromDisc_cayleyGen (by simp; linarith [β.im_pos])]
    simpa [x_tan] using congrArg Complex.re hx_eq
  have hw_sq : ‖w‖ ≤ w.re * w.re + w.im * w.im := by
    rw [← sq, ← sq, hw2]
    nlinarith
  exact lt_of_lt_of_le hcs_lt hw_sq

/-- Unconditional good-rate-function property on `ℍ` for `cayleyGen β`. -/
theorem isGoodRateFunction_quasiArithRate_cayleyGen (β θ : ℍ) :
    IsGoodRateFunction (fun z : ℍ ↦ quasiArithRate θ (cayleyGen β) (z : ℂ)) :=
  isGoodRateFunction_quasiArithRate_uhp (isQuasiArithmeticGenerator_cayleyGen β)
    (hasExpMoment_cayleyGen β θ)
    (fun _ hw ↦ quasiArithSampleRate_cayleyGen_eq_top_of_not_mem β θ hw)

/-- Unconditional Theorem 2.2 LDP on `ℍ` for `cayleyGen β`. -/
theorem hasLDP_quasiArithEstimator_cayleyGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        UpperHalfPlane.ofComplex
          (quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X (n + 2) ω)))
      (fun z : ℍ ↦ quasiArithRate θ (cayleyGen β) (z : ℂ)) :=
  hasLDP_quasiArithEstimator_uhp (isQuasiArithmeticGenerator_cayleyGen β)
    (hasExpMoment_cayleyGen β θ)
    (fun _ hw ↦ quasiArithSampleRate_cayleyGen_eq_top_of_not_mem β θ hw)
    hind hlaw

/-- For `n ≥ 2`, `quasiArithEstimator` with `cayleyGen β` almost surely lies in `ℍ`. -/
theorem ae_quasiArithEstimator_cayleyGen_mem_uhp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (β θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, 0 < (quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im}
      (cayleyGen β) X n ω).im := by
  filter_upwards [ae_first_two_ne_of_indep_cauchyUHP hind hlaw] with ω hne01
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hgen := isQuasiArithmeticGenerator_cayleyGen β
  have hx_ne : ∀ j : Fin n, (X j ω : ℂ) ≠ -(β.im / 2 : ℝ) * Complex.I := fun _ hEq ↦ by
    have him : (0 : ℝ) = -(β.im / 2) := by simpa using congrArg Complex.im hEq
    linarith [β.im_pos]
  obtain ⟨hq_mem, hfq⟩ := quasiArithTuple_mem_closedUHPSlit hgen hn_pos
    (x := fun j : Fin n ↦ X j ω) hx_ne
  have hY_eq : quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n ω =
      quasiArithTuple {z : ℂ | -(3 * β.im / 4) < z.im}
        (cayleyGen β) (fun j : Fin n ↦ X j ω) := by
    rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply]
  rw [hY_eq]
  have hq_im_gt : -β.im < (quasiArithTuple {z : ℂ | -(3 * β.im / 4) < z.im}
      (cayleyGen β) (fun j : Fin n ↦ X j ω)).im := by
    linarith [(mem_closedUHPSlit_iff.mp hq_mem).1, β.im_pos]
  rw [← cayleyGen_mem_openUnitDisc_iff hq_im_gt, hfq, mem_openUnitDisc_iff, sampleGenMean_apply,
    norm_mul, norm_inv, Complex.norm_natCast]
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rw [inv_mul_lt_iff₀ hn_pos_r, mul_one]
  have hf_ne : cayleyGen β (X i₀ ω : ℂ) ≠ cayleyGen β (X i₁ ω : ℂ) := fun hEq ↦
    hne01 (Complex.ofReal_injective (hgen.injOn
      (by simp only [mem_ofPred_eq]; simp; linarith [β.im_pos])
      (by simp only [mem_ofPred_eq]; simp; linarith [β.im_pos]) hEq))
  have hnorm_pair_lt : ‖cayleyGen β (X i₀ ω : ℂ) + cayleyGen β (X i₁ ω : ℂ)‖ < 2 := by
    let u : ℂ := cayleyGen β (X i₀ ω : ℂ)
    let v : ℂ := cayleyGen β (X i₁ ω : ℂ)
    have hu : ‖u‖ = 1 := by dsimp only [u]; rw [cayleyGen_apply, norm_cayleyKernel_ofReal]
    have hv : ‖v‖ = 1 := by dsimp only [v]; rw [cayleyGen_apply, norm_cayleyKernel_ofReal]
    have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im]
      have hu2 : u.re * u.re + u.im * u.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
      have hv2 : v.re * v.re + v.im * v.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
      linarith
    have hdiff_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hf_ne))
    nlinarith [norm_nonneg (u + v)]
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let S_rest : Finset (Fin n) := (Finset.univ.erase i₁).erase i₀
  have hsum_split : ∑ j : Fin n, cayleyGen β (X j ω : ℂ) =
      (cayleyGen β (X i₀ ω : ℂ) + cayleyGen β (X i₁ ω : ℂ)) +
        ∑ j ∈ S_rest, cayleyGen β (X j ω : ℂ) := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ cayleyGen β (X j ω : ℂ))
      (Finset.mem_univ i₁)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i₁)
      (fun j : Fin n ↦ cayleyGen β (X j ω : ℂ))
      (Finset.mem_erase.mpr ⟨hi₀_ne_i₁, Finset.mem_univ _⟩)
    rw [← h1, ← h2]; ring
  have hcard_rest : S_rest.card = n - 2 := by
    dsimp only [S_rest]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne_i₁, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hnorm_rest : ‖∑ j ∈ S_rest, cayleyGen β (X j ω : ℂ)‖ ≤ (n - 2 : ℕ) := by
    calc ‖∑ j ∈ S_rest, cayleyGen β (X j ω : ℂ)‖
      _ ≤ ∑ j ∈ S_rest, ‖cayleyGen β (X j ω : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ S_rest, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [cayleyGen_apply, norm_cayleyKernel_ofReal]
      _ = (n - 2 : ℕ) := by rw [Finset.sum_const, hcard_rest, nsmul_eq_mul, mul_one]
  calc ‖∑ j : Fin n, cayleyGen β (X j ω : ℂ)‖
    _ ≤ ‖cayleyGen β (X i₀ ω : ℂ) + cayleyGen β (X i₁ ω : ℂ)‖ +
          ‖∑ j ∈ S_rest, cayleyGen β (X j ω : ℂ)‖ := by rw [hsum_split]; exact norm_add_le _ _
    _ < 2 + ((n - 2 : ℕ) : ℝ) := add_lt_add_of_lt_of_le hnorm_pair_lt hnorm_rest
    _ = (n : ℝ) := by rw [Nat.cast_sub hn]; push_cast; ring

private theorem norm_shiftedInvGen_ofReal_le (γ : ℍ) (x : ℝ) :
    ‖shiftedInvGen γ (x : ℂ)‖ ≤ γ.im⁻¹ := by
  rw [shiftedInvGen_apply, norm_inv]
  have him : γ.im ≤ ((x : ℂ) + (γ : ℂ)).im := by simp
  exact inv_anti₀ γ.im_pos ((him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _))

private theorem affine_cayley_image_uhp_shiftedInvGen (γ : ℍ) :
    shiftedInvGen γ '' Set.range (UpperHalfPlane.coe : ℍ → ℂ) =
      (fun u : ℂ ↦ (-Complex.I / (2 * (γ.im : ℂ))) * (1 - u)) '' openUnitDisc := by
  rw [range_upperHalfPlane_coe, ← image_cayleyGen_upperHalfPlane (negConjUHP γ),
    ← Set.image_comp]
  refine Set.image_congr fun z hz ↦ shiftedInvGen_eq_affine_cayleyGen γ fun h0 ↦ ?_
  have him : z.im + γ.im = 0 := by simpa using congrArg Complex.im h0
  have hz' : 0 < z.im := hz
  linarith [γ.im_pos]

/-- Outside `shiftedInvGen γ '' ℍ`, the sample Cramér rate of `shiftedInvGen γ` is `∞`. -/
theorem quasiArithSampleRate_shiftedInvGen_eq_top_of_not_mem (γ θ : ℍ) {w : ℂ}
    (hw : w ∉ shiftedInvGen γ '' Set.range (UpperHalfPlane.coe : ℍ → ℂ)) :
    quasiArithSampleRate θ (shiftedInvGen γ) w = ∞ := by
  let β : ℍ := negConjUHP γ
  let c : ℂ := -Complex.I / (2 * (γ.im : ℂ))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr γ.im_pos.ne'))
  let u : ℂ := 1 - w / c
  have hw_eq : w = c * (1 - u) := by
    dsimp only [u]; field_simp [hc_ne]; ring
  have hu_not : u ∉ cayleyGen β '' Set.range (UpperHalfPlane.coe : ℍ → ℂ) := by
    intro hu_mem
    rw [range_upperHalfPlane_coe, image_cayleyGen_upperHalfPlane] at hu_mem
    apply hw
    rw [affine_cayley_image_uhp_shiftedInvGen, hw_eq]
    exact ⟨u, hu_mem, rfl⟩
  have hu_top := quasiArithSampleRate_cayleyGen_eq_top_of_not_mem β θ hu_not
  have hgen_inv := isQuasiArithmeticGenerator_shiftedInvGen γ
  have hgen_cay := isQuasiArithmeticGenerator_cayleyGen β
  rw [quasiArithSampleRate_eq_iSup_univ hgen_inv θ
      (integrable_exp_linear_of_norm_le hgen_inv θ (norm_shiftedInvGen_ofReal_le γ))]
  rw [quasiArithSampleRate_eq_iSup_univ hgen_cay θ
      (integrable_exp_linear_of_norm_le hgen_cay θ
        (fun x ↦ by rw [cayleyGen_apply, norm_cayleyKernel_ofReal]))] at hu_top
  refine top_unique (hu_top ▸ iSup_le fun a ↦ iSup_le fun b ↦ ?_)
  let a' : ℝ := -(2 * γ.im * b)
  let b' : ℝ := 2 * γ.im * a
  have hc_eq : c = (-(1 / (2 * γ.im)) : ℝ) * Complex.I := by
    dsimp only [c]
    have him_ne : (2 * (γ.im : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr γ.im_pos.ne')
    push_cast
    field_simp [him_ne]
  have hlin_id : ∀ z : ℂ, a' * (c * (1 - z)).re + b' * (c * (1 - z)).im =
      (a * z.re + b * z.im) - a := fun z ↦ by
    have hc_re : c.re = 0 := by rw [hc_eq]; simp
    have hc_im : c.im = -(1 / (2 * γ.im)) := by rw [hc_eq]; simp
    simp only [Complex.mul_re, Complex.mul_im, hc_re, hc_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_mul, zero_add]
    dsimp only [a', b']
    field_simp [γ.im_pos.ne']; ring
  have hint_cay := integrable_exp_linear_of_norm_le hgen_cay θ
    (fun x ↦ by rw [cayleyGen_apply, norm_cayleyKernel_ofReal]) a b
  have hint_eq : (∫ x : ℝ,
        Real.exp (a' * (shiftedInvGen γ (x : ℂ)).re + b' * (shiftedInvGen γ (x : ℂ)).im)
          ∂cauchyUHP θ) =
      Real.exp (-a) * ∫ x : ℝ,
        Real.exp (a * (cayleyGen β (x : ℂ)).re + b * (cayleyGen β (x : ℂ)).im)
          ∂cauchyUHP θ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hne : (x : ℂ) + (γ : ℂ) ≠ 0 := fun h0 ↦ by
      have him : γ.im = 0 := by simpa using congrArg Complex.im h0
      linarith [γ.im_pos]
    rw [shiftedInvGen_eq_affine_cayleyGen γ hne, hlin_id, ← Real.exp_add]
    congr 1; ring
  have hI_pos : 0 < ∫ x : ℝ,
      Real.exp (a * (cayleyGen β (x : ℂ)).re + b * (cayleyGen β (x : ℂ)).im) ∂cauchyUHP θ :=
    integral_exp_pos hint_cay
  refine le_iSup_of_le a' (le_iSup_of_le b' ?_)
  rw [hw_eq, hlin_id u, hint_eq, Real.log_mul (Real.exp_pos _).ne' hI_pos.ne', Real.log_exp]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Unconditional good-rate-function property on `ℍ` for `shiftedInvGen γ`. -/
theorem isGoodRateFunction_quasiArithRate_shiftedInvGen (γ θ : ℍ) :
    IsGoodRateFunction (fun z : ℍ ↦ quasiArithRate θ (shiftedInvGen γ) (z : ℂ)) :=
  isGoodRateFunction_quasiArithRate_uhp (isQuasiArithmeticGenerator_shiftedInvGen γ)
    (hasExpMoment_shiftedInvGen γ θ)
    (fun _ hw ↦ quasiArithSampleRate_shiftedInvGen_eq_top_of_not_mem γ θ hw)

/-- Unconditional Theorem 2.2 LDP on `ℍ` for `shiftedInvGen γ`. -/
theorem hasLDP_quasiArithEstimator_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        UpperHalfPlane.ofComplex
          (quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X (n + 2) ω)))
      (fun z : ℍ ↦ quasiArithRate θ (shiftedInvGen γ) (z : ℂ)) :=
  hasLDP_quasiArithEstimator_uhp (isQuasiArithmeticGenerator_shiftedInvGen γ)
    (hasExpMoment_shiftedInvGen γ θ)
    (fun _ hw ↦ quasiArithSampleRate_shiftedInvGen_eq_top_of_not_mem γ θ hw)
    hind hlaw

/-- For `n ≥ 2`, `quasiArithEstimator` with `shiftedInvGen γ` almost surely lies in `ℍ`. -/
theorem ae_quasiArithEstimator_shiftedInvGen_mem_uhp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, 0 < (quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im}
      (shiftedInvGen γ) X n ω).im := by
  filter_upwards [ae_quasiArithEstimator_cayleyGen_mem_uhp (negConjUHP γ) θ hind hlaw hn]
    with ω hω
  rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply,
    quasiArithTuple_shiftedInvGen_eq_cayleyGen γ (by omega : 0 < n),
    quasiArithTuple_apply, sampleGenMean_apply, ← quasiArithEstimator_apply]
  exact hω

/-! ### 2. Unconditional interior and boundary-strip LDPs for `shiftedLogGen` -/

private theorem log_sin_lt_add_cot_mul {v v₀ : ℝ} (hv : v ∈ Ioo 0 Real.pi)
    (hv₀ : v₀ ∈ Ioo 0 Real.pi) (hne : v ≠ v₀) :
    Real.log (Real.sin v) <
      Real.log (Real.sin v₀) + (Real.cos v₀ / Real.sin v₀) * (v - v₀) := by
  have hsin_v : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hsin_v₀ : 0 < Real.sin v₀ := Real.sin_pos_of_pos_of_lt_pi hv₀.1 hv₀.2
  have hsin_lt : Real.sin v < Real.sin v₀ + Real.cos v₀ * (v - v₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := strictConcaveOn_sin_Icc.lt_slope_of_hasDerivAt
        ⟨hv.1.le, hv.2.le⟩ ⟨hv₀.1.le, hv₀.2.le⟩ hlt (Real.hasDerivAt_sin v₀)
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
      linarith
    · have hs := strictConcaveOn_sin_Icc.slope_lt_of_hasDerivAt
        ⟨hv₀.1.le, hv₀.2.le⟩ ⟨hv.1.le, hv.2.le⟩ hgt (Real.hasDerivAt_sin v₀)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hs
      linarith
  have hlin_pos : 0 < Real.sin v₀ + Real.cos v₀ * (v - v₀) := hsin_v.trans hsin_lt
  have hlog_step1 : Real.log (Real.sin v) < Real.log (Real.sin v₀ + Real.cos v₀ * (v - v₀)) :=
    Real.log_lt_log hsin_v hsin_lt
  by_cases hcos0 : Real.cos v₀ = 0
  · rw [hcos0, zero_mul, add_zero] at hlog_step1
    rw [hcos0, zero_div, zero_mul, add_zero]
    exact hlog_step1
  · set y : ℝ := Real.sin v₀ + Real.cos v₀ * (v - v₀)
    have hy_ne : y ≠ Real.sin v₀ := fun hEq ↦ by
      have : Real.cos v₀ * (v - v₀) = 0 := by dsimp only [y] at hEq; linarith
      exact (mul_eq_zero.mp this).elim hcos0 fun hv_eq ↦ hne (sub_eq_zero.mp hv_eq)
    have hlog_step2 :
        Real.log y < Real.log (Real.sin v₀) + (Real.sin v₀)⁻¹ * (y - Real.sin v₀) := by
      rcases lt_or_gt_of_ne hy_ne with hlt_y | hgt_y
      · have hs := strictConcaveOn_log_Ioi.lt_slope_of_hasDerivAt
          hlin_pos hsin_v₀ hlt_y (Real.hasDerivAt_log hsin_v₀.ne')
        rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt_y)] at hs
        linarith
      · have hs := strictConcaveOn_log_Ioi.slope_lt_of_hasDerivAt
          hsin_v₀ hlin_pos hgt_y (Real.hasDerivAt_log hsin_v₀.ne')
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt_y)] at hs
        linarith
    calc Real.log (Real.sin v)
      _ < Real.log y := hlog_step1
      _ < Real.log (Real.sin v₀) + (Real.sin v₀)⁻¹ * (y - Real.sin v₀) := hlog_step2
      _ = Real.log (Real.sin v₀) + (Real.cos v₀ / Real.sin v₀) * (v - v₀) := by
          dsimp only [y]; rw [div_eq_mul_inv]; ring

private theorem shiftedLogGen_boundary_ofReal (γ : ℍ) (x : ℝ) :
    (shiftedLogGen (γ : ℂ) (x : ℂ)).im ∈ Ioo 0 Real.pi ∧
      (shiftedLogGen (γ : ℂ) (x : ℂ)).re =
        Real.log γ.im - Real.log (Real.sin (shiftedLogGen (γ : ℂ) (x : ℂ)).im) := by
  have hpos : 0 < ((x : ℂ) + (γ : ℂ)).im := by simp [γ.im_pos]
  have hstrip : (uhpLog ((x : ℂ) + (γ : ℂ))).im ∈ Ioo 0 Real.pi := by
    have hm : uhpLog ((x : ℂ) + (γ : ℂ)) ∈ uhpLog '' {w : ℂ | 0 < w.im} :=
      ⟨(x : ℂ) + (γ : ℂ), hpos, rfl⟩
    rwa [image_uhpLog_upperHalfPlane] at hm
  have hexp : Complex.exp (uhpLog ((x : ℂ) + (γ : ℂ))) = (x : ℂ) + (γ : ℂ) :=
    exp_uhpLog (closedUHPSlit_zero_subset_uhpLogDomain
      (mem_closedUHPSlit_iff.mpr ⟨hpos.le, fun h0 ↦ by simp [h0] at hpos⟩))
  have him : Real.exp (uhpLog ((x : ℂ) + (γ : ℂ))).re *
      Real.sin (uhpLog ((x : ℂ) + (γ : ℂ))).im = γ.im := by
    simpa [Complex.exp_im] using congrArg Complex.im hexp
  have hsin : 0 < Real.sin (uhpLog ((x : ℂ) + (γ : ℂ))).im :=
    Real.sin_pos_of_pos_of_lt_pi hstrip.1 hstrip.2
  have hEq_exp : Real.exp (uhpLog ((x : ℂ) + (γ : ℂ))).re =
      γ.im / Real.sin (uhpLog ((x : ℂ) + (γ : ℂ))).im :=
    (eq_div_iff hsin.ne').mpr him
  have hlog := congrArg Real.log hEq_exp
  rw [Real.log_exp, Real.log_div γ.im_pos.ne' hsin.ne'] at hlog
  rw [shiftedLogGen_apply]
  exact ⟨hstrip, hlog⟩

private theorem integrable_exp_nonpos_re_shiftedLogGen_uhp (γ θ : ℍ) {a b : ℝ} (ha : a ≤ 0) :
    Integrable (fun x : ℝ ↦
      Real.exp (a * (shiftedLogGen (γ : ℂ) (x : ℂ)).re +
        b * (shiftedLogGen (γ : ℂ) (x : ℂ)).im))
      (cauchyUHP θ) := by
  have hγ_mem : (γ : ℂ) ∈ closedUHP := mem_closedUHP_iff.mpr γ.im_pos.le
  have hf_meas := (isQuasiArithmeticGenerator_shiftedLogGen hγ_mem).measurable_ofReal
  refine (integrable_const (Real.exp (a * Real.log γ.im + |b| * Real.pi))).mono'
    (Real.continuous_exp.measurable.comp
      (((Complex.continuous_re.measurable.comp hf_meas).const_mul a).add
        ((Complex.continuous_im.measurable.comp hf_meas).const_mul b))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  change ‖Real.exp (a * (shiftedLogGen (γ : ℂ) (x : ℂ)).re +
      b * (shiftedLogGen (γ : ℂ) (x : ℂ)).im)‖ ≤
    Real.exp (a * Real.log γ.im + |b| * Real.pi)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  obtain ⟨hstrip, _⟩ := shiftedLogGen_boundary_ofReal γ x
  have hre_ge : Real.log γ.im ≤ (shiftedLogGen (γ : ℂ) (x : ℂ)).re := by
    rw [shiftedLogGen_apply, re_uhpLog]
    have him : γ.im ≤ ((x : ℂ) + (γ : ℂ)).im := by simp
    exact Real.log_le_log γ.im_pos
      ((him.trans (le_abs_self _)).trans (Complex.abs_im_le_norm _))
  have ha_le : a * (shiftedLogGen (γ : ℂ) (x : ℂ)).re ≤ a * Real.log γ.im :=
    mul_le_mul_of_nonpos_left hre_ge ha
  have hb_le : b * (shiftedLogGen (γ : ℂ) (x : ℂ)).im ≤ |b| * Real.pi := by
    have habs : |(shiftedLogGen (γ : ℂ) (x : ℂ)).im| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hstrip.1, Real.pi_pos], hstrip.2.le⟩
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left habs (abs_nonneg b)))
  linarith

/-- Outside `shiftedLogGen (γ : ℂ) '' ℍ` (`γ : ℍ`), the sample Cramér rate is `∞`. -/
theorem quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem (γ θ : ℍ) {w : ℂ}
    (hw : w ∉ shiftedLogGen (γ : ℂ) '' Set.range (UpperHalfPlane.coe : ℍ → ℂ)) :
    quasiArithSampleRate θ (shiftedLogGen (γ : ℂ)) w = ∞ := by
  have hγ_mem : (γ : ℂ) ∈ closedUHP := mem_closedUHP_iff.mpr γ.im_pos.le
  have hgen := isQuasiArithmeticGenerator_shiftedLogGen hγ_mem
  rw [range_upperHalfPlane_coe, image_shiftedLogGen_upperHalfPlane_of_im_pos γ.im_pos,
    mem_ofPred_eq, not_and_or] at hw
  rcases hw with hnot_strip | hnot_re
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot_strip
    rcases hnot_strip with hle0 | hge_pi
    · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := -1) hgen
        (ae_of_all _ fun x ↦ ?_) fun t _ ↦ ?_
      · obtain ⟨hstrip, _⟩ := shiftedLogGen_boundary_ofReal γ x
        linarith [hstrip.1]
      · simpa only [mul_zero] using integrable_exp_nonpos_re_shiftedLogGen_uhp γ θ le_rfl
    · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := 1) hgen
        (ae_of_all _ fun x ↦ ?_) fun t _ ↦ ?_
      · obtain ⟨hstrip, _⟩ := shiftedLogGen_boundary_ofReal γ x
        linarith [hstrip.2]
      · simpa only [mul_zero] using integrable_exp_nonpos_re_shiftedLogGen_uhp γ θ le_rfl
  · by_cases hstrip_w : w.im ∈ Ioo 0 Real.pi
    · push Not at hnot_re
      rw [UpperHalfPlane.coe_im] at hnot_re
      let v₀ : ℝ := w.im
      let m : ℝ := Real.cos v₀ / Real.sin v₀
      let w_tan : ℂ := ((Real.log γ.im - Real.log (Real.sin v₀) : ℝ) : ℂ) +
        (v₀ : ℂ) * Complex.I
      let x_tan : ℝ := (Complex.exp w_tan - (γ : ℂ)).re
      have hsingle : ∀ᵐ x : ℝ ∂cauchyUHP θ, x ≠ x_tan := by
        rw [ae_iff, show {x : ℝ | ¬ x ≠ x_tan} = {x_tan} by ext; simp]
        exact cauchyUHP_singleton θ x_tan
      refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := -1) (u₁ := -m) hgen
        ?_ fun t ht ↦ integrable_exp_nonpos_re_shiftedLogGen_uhp γ θ (by linarith)
      filter_upwards [hsingle] with x hx
      obtain ⟨hstrip_x, hre_x⟩ := shiftedLogGen_boundary_ofReal γ x
      have hv_ne : (shiftedLogGen (γ : ℂ) (x : ℂ)).im ≠ v₀ := fun hv_eq ↦ hx <| by
        have hfx_eq : shiftedLogGen (γ : ℂ) (x : ℂ) = w_tan := by
          apply Complex.ext
          · rw [hre_x, hv_eq]; simp [w_tan]
          · rw [hv_eq]; simp [w_tan]
        have hexp_eq : (x : ℂ) + (γ : ℂ) = Complex.exp w_tan := by
          rw [← hfx_eq, shiftedLogGen_apply,
            exp_uhpLog (closedUHPSlit_zero_subset_uhpLogDomain
              (mem_closedUHPSlit_iff.mpr ⟨by simp [γ.im_pos.le],
                fun h0 ↦ by have him : γ.im = 0 := by simpa using congrArg Complex.im h0
                            linarith [γ.im_pos]⟩))]
        have hsub_eq : (x : ℂ) = Complex.exp w_tan - (γ : ℂ) := eq_sub_of_add_eq hexp_eq
        simpa [x_tan] using congrArg Complex.re hsub_eq
      have hcot := log_sin_lt_add_cot_mul hstrip_x hstrip_w hv_ne
      change -1 * (shiftedLogGen (γ : ℂ) (x : ℂ)).re + -m * (shiftedLogGen (γ : ℂ) (x : ℂ)).im <
        -1 * w.re + -m * w.im
      rw [hre_x]
      dsimp only [m, v₀] at hcot ⊢
      linarith
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hstrip_w
      rcases hstrip_w with hle0 | hge_pi
      · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := -1) hgen
          (ae_of_all _ fun x ↦ ?_) fun t _ ↦ ?_
        · obtain ⟨hstrip, _⟩ := shiftedLogGen_boundary_ofReal γ x
          linarith [hstrip.1]
        · simpa only [mul_zero] using integrable_exp_nonpos_re_shiftedLogGen_uhp γ θ le_rfl
      · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := 1) hgen
          (ae_of_all _ fun x ↦ ?_) fun t _ ↦ ?_
        · obtain ⟨hstrip, _⟩ := shiftedLogGen_boundary_ofReal γ x
          linarith [hstrip.2]
        · simpa only [mul_zero] using integrable_exp_nonpos_re_shiftedLogGen_uhp γ θ le_rfl

/-- Unconditional good-rate-function property on `ℍ` for `shiftedLogGen γ` (`γ : ℍ`). -/
theorem isGoodRateFunction_quasiArithRate_shiftedLogGen_uhp (γ θ : ℍ) :
    IsGoodRateFunction (fun z : ℍ ↦ quasiArithRate θ (shiftedLogGen (γ : ℂ)) (z : ℂ)) :=
  isGoodRateFunction_quasiArithRate_uhp
    (isQuasiArithmeticGenerator_shiftedLogGen (mem_closedUHP_iff.mpr γ.im_pos.le))
    (hasExpMoment_shiftedLogGen (mem_closedUHP_iff.mpr γ.im_pos.le) θ)
    (fun _ hw ↦ quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem γ θ hw)

/-- Unconditional Theorem 2.2 LDP on `ℍ` for `shiftedLogGen γ` (`γ : ℍ`). -/
theorem hasLDP_quasiArithEstimator_shiftedLogGen_uhp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        UpperHalfPlane.ofComplex
          (quasiArithEstimator (shiftedLogDomain (γ : ℂ))
            (shiftedLogGen (γ : ℂ)) X (n + 2) ω)))
      (fun z : ℍ ↦ quasiArithRate θ (shiftedLogGen (γ : ℂ)) (z : ℂ)) :=
  hasLDP_quasiArithEstimator_uhp
    (isQuasiArithmeticGenerator_shiftedLogGen (mem_closedUHP_iff.mpr γ.im_pos.le))
    (hasExpMoment_shiftedLogGen (mem_closedUHP_iff.mpr γ.im_pos.le) θ)
    (fun _ hw ↦ quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem γ θ hw)
    hind hlaw

/-- For `n ≥ 2`, `quasiArithEstimator` with `shiftedLogGen (γ : ℂ)` (`γ : ℍ`) almost surely lies
in `ℍ`. -/
theorem ae_quasiArithEstimator_shiftedLogGen_mem_uhp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (γ θ : ℍ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ ω ∂P, 0 < (quasiArithEstimator (shiftedLogDomain (γ : ℂ))
      (shiftedLogGen (γ : ℂ)) X n ω).im := by
  filter_upwards [ae_first_two_ne_of_indep_cauchyUHP hind hlaw] with ω hne01
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hγ_mem : (γ : ℂ) ∈ closedUHP := mem_closedUHP_iff.mpr γ.im_pos.le
  have hgen := isQuasiArithmeticGenerator_shiftedLogGen hγ_mem
  have hx_ne : ∀ j : Fin n, (X j ω : ℂ) ≠ -(γ : ℂ) := fun _ hEq ↦ by
    have him : (0 : ℝ) = -γ.im := by simpa using congrArg Complex.im hEq
    linarith [γ.im_pos]
  obtain ⟨_, hfq⟩ := quasiArithTuple_mem_closedUHPSlit hgen hn_pos
    (x := fun j : Fin n ↦ X j ω) hx_ne
  have hY_eq : quasiArithEstimator (shiftedLogDomain (γ : ℂ))
        (shiftedLogGen (γ : ℂ)) X n ω =
      quasiArithTuple (shiftedLogDomain (γ : ℂ))
        (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω) := by
    rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply]
  rw [hY_eq]
  suffices hmem_img : sampleGenMean (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω) ∈
      shiftedLogGen (γ : ℂ) '' {z : ℂ | 0 < z.im} by
    rcases hmem_img with ⟨z, hz_pos, hfz_eq⟩
    rw [mem_ofPred_eq] at hz_pos
    have hq_mem_dom : quasiArithTuple (shiftedLogDomain (γ : ℂ))
        (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω) ∈ shiftedLogDomain (γ : ℂ) :=
      hgen.subset_domain (quasiArithTuple_mem_closedUHPSlit hgen hn_pos hx_ne).1
    have hz_mem_dom : z ∈ shiftedLogDomain (γ : ℂ) :=
      hgen.subset_domain (mem_closedUHPSlit_iff.mpr ⟨hz_pos.le, fun hEq ↦ by
        have him : z.im = -γ.im := by simpa using congrArg Complex.im hEq
        linarith [γ.im_pos]⟩)
    have hEq_z := hgen.injOn hq_mem_dom hz_mem_dom (hfq.trans hfz_eq.symm)
    rwa [hEq_z]
  rw [image_shiftedLogGen_upperHalfPlane_of_im_pos γ.im_pos, mem_ofPred_eq]
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have him_mean : (sampleGenMean (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω)).im =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im := by
    rw [sampleGenMean_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  have hre_mean : (sampleGenMean (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω)).re =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).re := by
    rw [sampleGenMean_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hstrip_all : ∀ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im ∈ Ioo 0 Real.pi :=
    fun j ↦ (shiftedLogGen_boundary_ofReal γ (X j ω)).1
  have him_mem : (sampleGenMean (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω)).im ∈
      Ioo 0 Real.pi := by
    rw [him_mean, Set.mem_Ioo]
    have hsum_gt : 0 < ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im :=
      Finset.sum_pos (fun j _ ↦ (hstrip_all j).1) ⟨i₀, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im < (n : ℝ) * Real.pi := by
      calc ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im
        _ < ∑ _j : Fin n, Real.pi :=
            Finset.sum_lt_sum (fun j _ ↦ (hstrip_all j).2.le)
              ⟨i₀, Finset.mem_univ _, (hstrip_all i₀).2⟩
        _ = (n : ℝ) * Real.pi := by simp [Finset.sum_const, nsmul_eq_mul]
    exact ⟨mul_pos (inv_pos.mpr hn_pos_r) hsum_gt,
      (inv_mul_lt_iff₀ hn_pos_r).mpr hsum_lt⟩
  refine ⟨him_mem, ?_⟩
  have hv_ne : (shiftedLogGen (γ : ℂ) (X i₀ ω : ℂ)).im ≠
      (shiftedLogGen (γ : ℂ) (X i₁ ω : ℂ)).im := fun hv_eq ↦ hne01 <| by
    have hre_eq : (shiftedLogGen (γ : ℂ) (X i₀ ω : ℂ)).re =
        (shiftedLogGen (γ : ℂ) (X i₁ ω : ℂ)).re := by
      rw [(shiftedLogGen_boundary_ofReal γ (X i₀ ω)).2,
        (shiftedLogGen_boundary_ofReal γ (X i₁ ω)).2, hv_eq]
    have hf_eq : shiftedLogGen (γ : ℂ) (X i₀ ω : ℂ) = shiftedLogGen (γ : ℂ) (X i₁ ω : ℂ) :=
      Complex.ext hre_eq hv_eq
    exact Complex.ofReal_injective (hgen.injOn
      (hgen.subset_domain (mem_closedUHPSlit_iff.mpr ⟨by simp, hx_ne i₀⟩))
      (hgen.subset_domain (mem_closedUHPSlit_iff.mpr ⟨by simp, hx_ne i₁⟩)) hf_eq)
  let v_bar : ℝ := (sampleGenMean (shiftedLogGen (γ : ℂ)) (fun j : Fin n ↦ X j ω)).im
  have hv_ne_bar : (shiftedLogGen (γ : ℂ) (X i₀ ω : ℂ)).im ≠ v_bar ∨
      (shiftedLogGen (γ : ℂ) (X i₁ ω : ℂ)).im ≠ v_bar := by
    by_contra hboth; push Not at hboth; exact hv_ne (hboth.1.trans hboth.2.symm)
  let m : ℝ := Real.cos v_bar / Real.sin v_bar
  have hterm_le : ∀ j : Fin n, Real.log (Real.sin (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im) ≤
      Real.log (Real.sin v_bar) + m * ((shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im - v_bar) := by
    intro j
    by_cases hj : (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im = v_bar
    · rw [hj, sub_self, mul_zero, add_zero]
    · exact (log_sin_lt_add_cot_mul (hstrip_all j) him_mem hj).le
  have hsum_strict : ∑ j : Fin n, Real.log (Real.sin (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im) <
      ∑ j : Fin n, (Real.log (Real.sin v_bar) +
        m * ((shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im - v_bar)) := by
    rcases hv_ne_bar with h0 | h1
    · exact Finset.sum_lt_sum (fun j _ ↦ hterm_le j)
        ⟨i₀, Finset.mem_univ _, log_sin_lt_add_cot_mul (hstrip_all i₀) him_mem h0⟩
    · exact Finset.sum_lt_sum (fun j _ ↦ hterm_le j)
        ⟨i₁, Finset.mem_univ _, log_sin_lt_add_cot_mul (hstrip_all i₁) him_mem h1⟩
  have hsum_rhs : ∑ j : Fin n, (Real.log (Real.sin v_bar) +
        m * ((shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im - v_bar)) =
      (n : ℝ) * Real.log (Real.sin v_bar) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hv_sum : ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im = (n : ℝ) * v_bar := by
      dsimp only [v_bar]; rw [him_mean]; field_simp [hn_pos_r.ne']
    rw [hv_sum, sub_self, mul_zero, add_zero]
  rw [hsum_rhs] at hsum_strict
  have hre_sum : ∑ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).re =
      (n : ℝ) * Real.log γ.im -
        ∑ j : Fin n, Real.log (Real.sin (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im) := by
    have h1 : ∀ j : Fin n, (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).re =
        Real.log γ.im - Real.log (Real.sin (shiftedLogGen (γ : ℂ) (X j ω : ℂ)).im) :=
      fun j ↦ (shiftedLogGen_boundary_ofReal γ (X j ω)).2
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [UpperHalfPlane.coe_im, hre_mean, hre_sum, lt_inv_mul_iff₀ hn_pos_r]
  dsimp only [v_bar] at hsum_strict
  linarith

private theorem closedUHPSlit_default_mem (α : ℂ) :
    (UpperHalfPlane.I : ℂ) + (‖α‖ : ℂ) ∈ closedUHPSlit α := by
  rw [mem_closedUHPSlit_iff]
  refine ⟨by simp, fun hEq ↦ ?_⟩
  have him : (1 : ℝ) = α.im := by simpa using congrArg Complex.im hEq
  have hre : ‖α‖ = α.re := by simpa using congrArg Complex.re hEq
  have hsq : α.re ^ 2 + α.im ^ 2 = ‖α‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  rw [← hre, ← him] at hsq
  linarith

/-- Lift `ℂ → closedUHPSlit α` sending `z ∈ closedUHPSlit α` to `⟨z, hz⟩` and defaulting to
`(UpperHalfPlane.I : ℂ) + ‖α‖` outside `closedUHPSlit α`. -/
noncomputable def closedUHPSlitLift (α : ℂ) (z : ℂ) : closedUHPSlit α := by
  classical
  exact if hz : z ∈ closedUHPSlit α then ⟨z, hz⟩
  else ⟨(UpperHalfPlane.I : ℂ) + (‖α‖ : ℂ), closedUHPSlit_default_mem α⟩

@[simp]
theorem coe_closedUHPSlitLift_of_mem {α z : ℂ} (hz : z ∈ closedUHPSlit α) :
    ((closedUHPSlitLift α z : closedUHPSlit α) : ℂ) = z := by
  unfold closedUHPSlitLift
  split_ifs
  rfl

/-- Outside the closed strip `{ζ | ζ.im ∈ [0, π]}`, `quasiArithSampleRate θ (shiftedLogGen γ)`
equals `∞` when `γ.im = 0`. -/
theorem quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem_strip {γ : ℂ} (hγ : γ.im = 0)
    (θ : ℍ) {w : ℂ} (hw : w ∉ {ζ : ℂ | ζ.im ∈ Icc 0 Real.pi}) :
    quasiArithSampleRate θ (shiftedLogGen γ) w = ∞ := by
  have hγ_mem : γ ∈ closedUHP := mem_closedUHP_iff.mpr hγ.ge
  have hgen := isQuasiArithmeticGenerator_shiftedLogGen hγ_mem
  have hf_meas := hgen.measurable_ofReal
  have hint_im : ∀ b : ℝ,
      Integrable (fun x : ℝ ↦ Real.exp (0 * (shiftedLogGen γ (x : ℂ)).re +
        b * (shiftedLogGen γ (x : ℂ)).im)) (cauchyUHP θ) := fun b ↦ by
    refine (integrable_const (Real.exp (|b| * Real.pi))).mono'
      (Real.continuous_exp.measurable.comp
        (((Complex.continuous_re.measurable.comp hf_meas).const_mul 0).add
          ((Complex.continuous_im.measurable.comp hf_meas).const_mul b))).aestronglyMeasurable ?_
    have hne : ∀ᵐ x : ℝ ∂cauchyUHP θ, (x : ℂ) ≠ -γ := by
      rw [ae_iff]; simpa using cauchyUHP_ofReal_eq θ (-γ)
    filter_upwards [hne] with x hx
    change ‖Real.exp (0 * (shiftedLogGen γ (x : ℂ)).re +
      b * (shiftedLogGen γ (x : ℂ)).im)‖ ≤ Real.exp (|b| * Real.pi)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, zero_mul, zero_add]
    apply Real.exp_le_exp.mpr
    have hmem_strip : shiftedLogGen γ (x : ℂ) ∈ {ζ : ℂ | ζ.im ∈ Icc 0 Real.pi} := by
      rw [← image_shiftedLogGen_closedUHPSlit_of_im_eq_zero hγ]
      exact ⟨(x : ℂ), mem_closedUHPSlit_iff.mpr ⟨by simp, hx⟩, rfl⟩
    have habs : |(shiftedLogGen γ (x : ℂ)).im| ≤ Real.pi :=
      abs_le.mpr ⟨by linarith [hmem_strip.1, Real.pi_pos], hmem_strip.2⟩
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left habs (abs_nonneg b)))
  have hae_strip : ∀ᵐ x : ℝ ∂cauchyUHP θ,
      (shiftedLogGen γ (x : ℂ)).im ∈ Icc 0 Real.pi := by
    have hne : ∀ᵐ x : ℝ ∂cauchyUHP θ, (x : ℂ) ≠ -γ := by
      rw [ae_iff]; simpa using cauchyUHP_ofReal_eq θ (-γ)
    filter_upwards [hne] with x hx
    have hm : shiftedLogGen γ (x : ℂ) ∈ shiftedLogGen γ '' closedUHPSlit (-γ) :=
      ⟨(x : ℂ), mem_closedUHPSlit_iff.mpr ⟨by simp, hx⟩, rfl⟩
    rwa [image_shiftedLogGen_closedUHPSlit_of_im_eq_zero hγ] at hm
  rw [mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with hlt0 | hgt_pi
  · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := -1) hgen
      (hae_strip.mono fun x hx ↦ by linarith [hx.1]) fun t _ ↦ by
        simpa only [mul_zero] using hint_im (t * -1)
  · refine quasiArithSampleRate_eq_top_of_supporting_halfspace (u₀ := 0) (u₁ := 1) hgen
      (hae_strip.mono fun x hx ↦ by linarith [hx.2]) fun t _ ↦ by
        simpa only [mul_zero] using hint_im (t * 1)

private noncomputable def shiftedLogSlitHomeomorph {γ : ℂ} (hγ : γ.im = 0) :
    closedUHPSlit (-γ) ≃ₜ {ζ : ℂ | ζ.im ∈ Icc 0 Real.pi} where
  toFun z := ⟨shiftedLogGen γ (z : ℂ), by
    rw [← image_shiftedLogGen_closedUHPSlit_of_im_eq_zero hγ]
    exact ⟨(z : ℂ), z.2, rfl⟩⟩
  invFun ζ := ⟨Complex.exp (ζ : ℂ) - γ, by
    rw [mem_closedUHPSlit_iff]
    refine ⟨?_, fun hEq ↦ Complex.exp_ne_zero (ζ : ℂ) (by linear_combination hEq)⟩
    simp only [Complex.sub_im, Complex.exp_im, hγ, sub_zero]
    exact mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_mem_Icc ζ.2)⟩
  left_inv z := by
    ext; dsimp only
    have hdom : (z : ℂ) + γ ∈ uhpLogDomain :=
      mem_shiftedLogDomain_iff.mp
        ((isQuasiArithmeticGenerator_shiftedLogGen
          (mem_closedUHP_iff.mpr hγ.ge)).subset_domain z.2)
    rw [shiftedLogGen_apply, exp_uhpLog hdom, add_sub_cancel_right]
  right_inv ζ := by
    ext; dsimp only
    rw [shiftedLogGen_apply, sub_add_cancel]
    exact uhpLog_exp ⟨by linarith [ζ.2.1, Real.pi_pos], by linarith [ζ.2.2, Real.pi_pos]⟩
  continuous_toFun :=
    ((isQuasiArithmeticGenerator_shiftedLogGen
      (mem_closedUHP_iff.mpr hγ.ge)).continuousOn_closedUHPSlit.comp_continuous
      continuous_subtype_val fun z ↦ z.2).subtype_mk _
  continuous_invFun :=
    ((Complex.continuous_exp.comp continuous_subtype_val).sub continuous_const).subtype_mk _

/-- Good-rate-function property on `closedUHPSlit (-γ)` for `shiftedLogGen γ` when `γ.im = 0`. -/
theorem isGoodRateFunction_quasiArithRate_shiftedLogGen_slit {γ : ℂ} (hγ : γ.im = 0) (θ : ℍ) :
    IsGoodRateFunction
      (fun z : closedUHPSlit (-γ) ↦ quasiArithRate θ (shiftedLogGen γ) (z : ℂ)) := by
  have hγ_mem : γ ∈ closedUHP := mem_closedUHP_iff.mpr hγ.ge
  have hgen := isQuasiArithmeticGenerator_shiftedLogGen hγ_mem
  have hgood_C := isGoodRateFunction_quasiArithSampleRate hgen
    (hasExpMoment_shiftedLogGen hγ_mem θ)
  let e := shiftedLogSlitHomeomorph hγ
  have hf_cont : Continuous (fun z : closedUHPSlit (-γ) ↦ shiftedLogGen γ (z : ℂ)) :=
    continuous_subtype_val.comp e.continuous
  have hlsc : LowerSemicontinuous
      (fun z : closedUHPSlit (-γ) ↦ quasiArithRate θ (shiftedLogGen γ) (z : ℂ)) := by
    simp_rw [quasiArithRate_apply]
    exact hgood_C.lowerSemicontinuous.comp hf_cont
  refine ⟨hlsc, fun r hr ↦ ?_⟩
  have hK_C : IsCompact {w : ℂ | quasiArithSampleRate θ (shiftedLogGen γ) w ≤ r} :=
    hgood_C.isCompact_sublevel r hr
  let S : Set ℂ := {ζ : ℂ | ζ.im ∈ Icc 0 Real.pi}
  have hsub_S : {w : ℂ | quasiArithSampleRate θ (shiftedLogGen γ) w ≤ r} ⊆ S := fun w hw ↦ by
    by_contra hnot
    exact hr (top_unique
      (quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem_strip hγ θ hnot ▸ hw))
  have hK_S : IsCompact {ζ : S | quasiArithSampleRate θ (shiftedLogGen γ) (ζ : ℂ) ≤ r} := by
    rw [Subtype.isCompact_iff]
    convert hK_C using 1
    ext w; simp only [mem_image, Subtype.exists, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hw, hEq⟩ ↦ hEq ▸ hw, fun hw ↦ ⟨w, hsub_S hw, hw, rfl⟩⟩
  have himg : {z : closedUHPSlit (-γ) | quasiArithRate θ (shiftedLogGen γ) (z : ℂ) ≤ r} =
      e.symm '' {ζ : S | quasiArithSampleRate θ (shiftedLogGen γ) (ζ : ℂ) ≤ r} := by
    ext z; simp only [mem_ofPred_eq, quasiArithRate_apply, mem_image, Subtype.exists]
    constructor
    · intro hz
      exact ⟨(e z : ℂ), (e z).2, hz, e.symm_apply_apply z⟩
    · rintro ⟨w, hwS, hwr, rfl⟩
      have hew : shiftedLogGen γ ((e.symm ⟨w, hwS⟩ : closedUHPSlit (-γ)) : ℂ) = w :=
        congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)
      rw [hew]
      exact hwr
  rw [himg]
  exact hK_S.image e.symm.continuous

/-- Boundary-strip large deviation principle on `closedUHPSlit (-γ)` for `shiftedLogGen γ` when
`γ.im = 0`. -/
theorem hasLDP_quasiArithEstimator_shiftedLogGen_slit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℂ} (hγ : γ.im = 0) (θ : ℍ)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        closedUHPSlitLift (-γ)
          (quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X (n + 1) ω)))
      (fun z : closedUHPSlit (-γ) ↦ quasiArithRate θ (shiftedLogGen γ) (z : ℂ)) := by
  have hγ_mem : γ ∈ closedUHP := mem_closedUHP_iff.mpr hγ.ge
  have hgen := isQuasiArithmeticGenerator_shiftedLogGen hγ_mem
  have hexp := hasExpMoment_shiftedLogGen hγ_mem θ
  have hldp_S := hasLDP_sampleGenMean hgen hexp hind hlaw
  let S : Set ℂ := {ζ : ℂ | ζ.im ∈ Icc 0 Real.pi}
  let e := shiftedLogSlitHomeomorph hγ
  let clampS : ℂ → S := fun w ↦
    ⟨(w.re : ℂ) + ((max 0 (min Real.pi w.im) : ℝ) : ℂ) * Complex.I, by
      simp only [S, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
        Set.mem_Icc]
      exact ⟨le_max_left _ _, max_le Real.pi_pos.le (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clampS := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_const.min Complex.continuous_im))).mul continuous_const)
  have hclamp_id : ∀ w ∈ S, (clampS w : ℂ) = w := fun w hw ↦ by
    apply Complex.ext
    · simp [clampS]
    · simp only [clampS, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [min_eq_right hw.2, max_eq_right hw.1]
  let φ : ℂ → closedUHPSlit (-γ) := e.symm ∘ clampS
  have hφ_cont : Continuous φ := e.symm.continuous.comp hclamp_cont
  have hcontract := hldp_S.map (isGoodRateFunction_quasiArithSampleRate hgen hexp) hφ_cont
  have hrate_eq : contractedRate φ (quasiArithSampleRate θ (shiftedLogGen γ)) =
      fun z : closedUHPSlit (-γ) ↦ quasiArithRate θ (shiftedLogGen γ) (z : ℂ) := by
    ext z
    rw [contractedRate_apply, quasiArithRate_apply]
    refine le_antisymm ?_ (le_iInf₂ fun w hw ↦ ?_)
    · refine iInf₂_le (shiftedLogGen γ (z : ℂ)) ?_
      change e.symm (clampS (shiftedLogGen γ (z : ℂ))) = z
      have hmem_S : shiftedLogGen γ (z : ℂ) ∈ S := (e z).2
      have hcl : clampS (shiftedLogGen γ (z : ℂ)) = e z :=
        Subtype.ext (hclamp_id _ hmem_S)
      rw [hcl, e.symm_apply_apply]
    · by_cases hwS : w ∈ S
      · have hcl : clampS w = ⟨w, hwS⟩ := Subtype.ext (hclamp_id w hwS)
        have heq_z : e.symm ⟨w, hwS⟩ = z := by simpa [φ, hcl] using hw
        have hw_eq : w = shiftedLogGen γ (z : ℂ) := by
          rw [← heq_z]
          exact (congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)).symm
        rw [hw_eq]
      · rw [quasiArithSampleRate_shiftedLogGen_eq_top_of_not_mem_strip hγ θ hwS]
        exact le_top
  rw [hrate_eq] at hcontract
  have hmap_eq : ∀ n : ℕ,
      (P.map (fun ω ↦ sampleGenMean (shiftedLogGen γ) (fun j : Fin (n + 1) ↦ X j ω))).map φ =
        P.map (fun ω ↦ closedUHPSlitLift (-γ)
          (quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X (n + 1) ω)) := by
    intro n
    have hae_S := aemeasurable_sampleGenMean hgen (fun j ↦ (hlaw j).aemeasurable) (n + 1)
    rw [AEMeasurable.map_map_of_aemeasurable hφ_cont.measurable.aemeasurable hae_S]
    refine Measure.map_congr ?_
    filter_upwards [ae_forall_ofReal_ne_of_hasLaw (fun j : Fin (n + 1) ↦ hlaw j) (-γ)] with ω hne
    dsimp only [Function.comp_apply, φ]
    obtain ⟨hq_mem, hfq⟩ := quasiArithTuple_mem_closedUHPSlit hgen (Nat.succ_pos n)
      (x := fun j : Fin (n + 1) ↦ X j ω) hne
    have hY_eq : quasiArithEstimator (shiftedLogDomain γ) (shiftedLogGen γ) X (n + 1) ω =
        quasiArithTuple (shiftedLogDomain γ) (shiftedLogGen γ)
          (fun j : Fin (n + 1) ↦ X j ω) := by
      rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply]
    rw [hY_eq, ← hfq]
    let q : closedUHPSlit (-γ) := ⟨quasiArithTuple (shiftedLogDomain γ) (shiftedLogGen γ)
      (fun j : Fin (n + 1) ↦ X j ω), hq_mem⟩
    have hcl : clampS (shiftedLogGen γ (q : ℂ)) = e q :=
      Subtype.ext (hclamp_id _ (e q).2)
    change e.symm (clampS (shiftedLogGen γ (q : ℂ))) = closedUHPSlitLift (-γ) (q : ℂ)
    rw [hcl, e.symm_apply_apply]
    exact Subtype.ext (coe_closedUHPSlitLift_of_mem hq_mem).symm
  simpa only [hmap_eq] using hcontract

/-! ### 3. Erratum 1a Counterexample: Printed Literal Rate on Line 173 -/

/-- Literal formalization of the rate display printed on line 173 of `2-LDP-GM-revision.tex`,
where `f(z)` appears inside the expectation instead of `f(X₁)`. -/
noncomputable def printedQuasiArithRateLiteral (θ : ℍ) (f : ℂ → ℂ) (z : ℍ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (b : ℝ),
    ENNReal.ofReal (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im -
      Real.log (∫ _x : ℝ, Real.exp (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im) ∂cauchyUHP θ))

theorem printedQuasiArithRateLiteral_def (θ : ℍ) (f : ℂ → ℂ) :
    printedQuasiArithRateLiteral θ f = fun z : ℍ ↦
      ⨆ (a : ℝ) (b : ℝ),
        ENNReal.ofReal (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im -
          Real.log (∫ _x : ℝ, Real.exp (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im)
            ∂cauchyUHP θ)) := by rfl

theorem printedQuasiArithRateLiteral_apply (θ : ℍ) (f : ℂ → ℂ) (z : ℍ) :
    printedQuasiArithRateLiteral θ f z =
      ⨆ (a : ℝ) (b : ℝ),
        ENNReal.ofReal (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im -
          Real.log (∫ _x : ℝ, Real.exp (a * (f (z : ℂ)).re + b * (f (z : ℂ)).im)
            ∂cauchyUHP θ)) := by rfl

/-- Because the printed integrand on line 173 does not depend on the integration variable,
`printedQuasiArithRateLiteral θ f` vanishes identically on `ℍ`. -/
@[simp]
theorem printedQuasiArithRateLiteral_eq_zero (θ : ℍ) (f : ℂ → ℂ) (z : ℍ) :
    printedQuasiArithRateLiteral θ f z = 0 := by
  rw [printedQuasiArithRateLiteral_apply]
  simp [integral_const, probReal_univ]

/-- **Erratum 1a counterexample (line 173)**: for `θ = β = i` (`UpperHalfPlane.I`), the
`ℍ`-lifted quasi-arithmetic mean estimators with `cayleyGen i` do NOT satisfy an LDP with rate
`printedQuasiArithRateLiteral i (cayleyGen i)`. -/
theorem not_hasLDP_printedQuasiArithRateLiteral_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP UpperHalfPlane.I) P) :
    ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        UpperHalfPlane.ofComplex
          (quasiArithEstimator {z : ℂ | -(3 * UpperHalfPlane.I.im / 4) < z.im}
            (cayleyGen UpperHalfPlane.I) X (n + 1) ω)))
      (printedQuasiArithRateLiteral UpperHalfPlane.I (cayleyGen UpperHalfPlane.I)) := by
  intro hldp
  let U_I : Set ℂ := {z : ℂ | -(3 * UpperHalfPlane.I.im / 4) < z.im}
  let G : Set ℍ := {z : ℍ | ‖(z : ℂ) - 2 * Complex.I‖ < 1 / 2}
  have hG_open : IsOpen G :=
    isOpen_lt (continuous_norm.comp (UpperHalfPlane.continuous_coe.sub continuous_const))
      continuous_const
  let z₀ : ℍ := ⟨2 * Complex.I, by simp⟩
  have hz₀_G : z₀ ∈ G := by
    simp [G, z₀]
  have hinf_zero : (⨅ z ∈ G,
      printedQuasiArithRateLiteral UpperHalfPlane.I (cayleyGen UpperHalfPlane.I) z) = 0 := by
    refine le_antisymm (iInf₂_le_of_le z₀ hz₀_G ?_) (by simp)
    rw [printedQuasiArithRateLiteral_eq_zero]
  have hlow := hldp.lower_bound G hG_open
  rw [hinf_zero, EReal.coe_ennreal_zero, neg_zero] at hlow
  obtain ⟨c₁, hc₁, c₂, hc₂, htail⟩ := quasiArithEstimator_subgaussian_tail
    (isQuasiArithmeticGenerator_cayleyGen UpperHalfPlane.I)
    (hasExpMoment_cayleyGen UpperHalfPlane.I UpperHalfPlane.I) hind hlaw
  have hε_mem : (1 / 2 : ℝ) ∈ Ioo 0 UpperHalfPlane.I.im := by
    rw [UpperHalfPlane.I_im]
    norm_num
  have hae_meas_Y : ∀ m : ℕ,
      AEMeasurable (fun ω ↦ UpperHalfPlane.ofComplex
        (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X m ω)) P :=
    fun m ↦ measurable_upperHalfPlane_ofComplex.comp_aemeasurable
      (aemeasurable_quasiArithEstimator (isQuasiArithmeticGenerator_cayleyGen UpperHalfPlane.I)
        (fun j ↦ (hlaw j).aemeasurable) m)
  have hterm_le : ∀ᶠ n : ℕ in atTop,
      ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ UpperHalfPlane.ofComplex
          (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω))) G) ≤
        ((-c₂ / 8 : ℝ) : EReal) := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ Real.log c₁ / (N + 1 : ℝ) ≤ c₂ / 8 := by
      have htend : Tendsto (fun n : ℕ ↦ Real.log c₁ / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      rcases (htend.eventually (ge_mem_nhds (by positivity : 0 < c₂ / 8))).and
          (Filter.eventually_ge_atTop 1) |>.exists with ⟨N, hle, hge⟩
      exact ⟨N, hge, hle⟩
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hn2 : 2 ≤ n + 1 := by omega
    have hae_uhp := ae_quasiArithEstimator_cayleyGen_mem_uhp UpperHalfPlane.I UpperHalfPlane.I
      hind hlaw hn2
    have hnull_uhp : P {ω | ¬ 0 < (quasiArithEstimator U_I
        (cayleyGen UpperHalfPlane.I) X (n + 1) ω).im} = 0 := by rwa [ae_iff] at hae_uhp
    have hmeas_G := Measure.map_apply_of_aemeasurable (hae_meas_Y (n + 1)) hG_open.measurableSet
    rw [hmeas_G]
    let E_tail : Set Ω :=
      {ω | (1 / 2 : ℝ) < ‖quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω -
        (UpperHalfPlane.I : ℂ)‖}
    have hP_le_tail : P ((fun ω ↦ UpperHalfPlane.ofComplex
        (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω)) ⁻¹' G) ≤
        ENNReal.ofReal (c₁ * Real.exp (-c₂ * (n + 1 : ℕ) * (1 / 2 : ℝ) ^ 2)) := by
      have hsub : (fun ω ↦ UpperHalfPlane.ofComplex
          (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω)) ⁻¹' G ⊆
          E_tail ∪ {ω | ¬ 0 < (quasiArithEstimator U_I
            (cayleyGen UpperHalfPlane.I) X (n + 1) ω).im} := by
        intro ω hω
        by_cases him_pos : 0 < (quasiArithEstimator U_I
            (cayleyGen UpperHalfPlane.I) X (n + 1) ω).im
        · left
          rw [mem_preimage] at hω
          have hlt_2I : ‖quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω -
              2 * Complex.I‖ < 1 / 2 := by
            have hmem : UpperHalfPlane.ofComplex
                (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω) ∈ G := hω
            dsimp only [G] at hmem
            rw [mem_ofPred_eq,
              congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos him_pos)]
              at hmem
            exact hmem
          change (1 / 2 : ℝ) < ‖quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω -
            (UpperHalfPlane.I : ℂ)‖
          have h2I_sub_I : ‖(2 * Complex.I - (UpperHalfPlane.I : ℂ) : ℂ)‖ = 1 := by
            rw [UpperHalfPlane.coe_I, show (2 : ℂ) * Complex.I - Complex.I = Complex.I by ring,
              norm_I]
          have htri' := norm_add_le
            (2 * Complex.I - quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω)
            (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω -
              (UpperHalfPlane.I : ℂ))
          rw [sub_add_sub_cancel, h2I_sub_I, norm_sub_rev (2 * Complex.I)] at htri'
          linarith
        · exact Or.inr him_pos
      calc P ((fun ω ↦ UpperHalfPlane.ofComplex
            (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω)) ⁻¹' G)
        _ ≤ P E_tail + P {ω | ¬ 0 < (quasiArithEstimator U_I
              (cayleyGen UpperHalfPlane.I) X (n + 1) ω).im} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = P E_tail := by rw [hnull_uhp, add_zero]
        _ = ENNReal.ofReal (P.real E_tail) := (MeasureTheory.ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal (c₁ * Real.exp (-c₂ * (n + 1 : ℕ) * (1 / 2 : ℝ) ^ 2)) :=
            ENNReal.ofReal_le_ofReal (htail (n + 1) hn2 (1 / 2) hε_mem)
    have hspeed_pos : (0 : ℝ) < (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by positivity
    have hrhs_pos : 0 < c₁ * Real.exp (-c₂ * (n + 1 : ℕ) * (1 / 2 : ℝ) ^ 2) :=
      mul_pos hc₁ (Real.exp_pos _)
    have hlog_mono := ENNReal.log_monotone hP_le_tail
    rw [ENNReal.log_ofReal_of_pos hrhs_pos] at hlog_mono
    refine (mul_le_mul_of_nonneg_left hlog_mono (EReal.coe_nonneg.mpr hspeed_pos.le)).trans ?_
    rw [← EReal.coe_mul]
    apply EReal.coe_le_coe_iff.mpr
    rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hspeed_eq : ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (n + 1 : ℝ)⁻¹ := by
      push_cast; rfl
    rw [hspeed_eq]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hlog_c₁_le : Real.log c₁ / (n + 1 : ℝ) ≤ c₂ / 8 := by
      by_cases hlog_nonneg : 0 ≤ Real.log c₁
      · have hN_le : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (div_le_div_of_nonneg_left hlog_nonneg (by positivity) hN_le).trans hN.2
      · push Not at hlog_nonneg
        exact (div_neg_of_neg_of_pos hlog_nonneg hn1_pos).le.trans (by positivity)
    have hcalc : (n + 1 : ℝ)⁻¹ * (Real.log c₁ + -c₂ * ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2) =
        Real.log c₁ / (n + 1 : ℝ) - c₂ / 4 := by
      push_cast; field_simp [hn1_pos.ne']; ring
    linarith
  have hliminf_le : liminf (fun n : ℕ ↦
      ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ UpperHalfPlane.ofComplex
          (quasiArithEstimator U_I (cayleyGen UpperHalfPlane.I) X (n + 1) ω))) G)) atTop ≤
      ((-c₂ / 8 : ℝ) : EReal) :=
    (liminf_le_liminf hterm_le).trans (by simp [liminf_const])
  have hcontra := hlow.trans hliminf_le
  have hneg : ((-c₂ / 8 : ℝ) : EReal) < 0 := EReal.coe_neg'.mpr (by linarith)
  exact not_lt_of_ge hcontra hneg

/-- Concrete non-vacuous specialization of `not_hasLDP_printedQuasiArithRateLiteral_cayleyGen` on
the canonical product probability space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ cauchyUHP i))`. -/
theorem not_hasLDP_printedQuasiArithRateLiteral_infinitePi :
    let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ cauchyUHP UpperHalfPlane.I)
    ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P₀.map (fun ω ↦
        UpperHalfPlane.ofComplex
          (quasiArithEstimator {z : ℂ | -(3 * UpperHalfPlane.I.im / 4) < z.im}
            (cayleyGen UpperHalfPlane.I) (fun j ω' ↦ ω' j) (n + 1) ω)))
      (printedQuasiArithRateLiteral UpperHalfPlane.I (cayleyGen UpperHalfPlane.I)) := by
  dsimp only
  have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j)
      (Measure.infinitePi (fun _ : ℕ ↦ cauchyUHP UpperHalfPlane.I)) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω j) (cauchyUHP UpperHalfPlane.I)
      (Measure.infinitePi (fun _ : ℕ ↦ cauchyUHP UpperHalfPlane.I)) :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ cauchyUHP UpperHalfPlane.I) j⟩
  exact not_hasLDP_printedQuasiArithRateLiteral_cayleyGen hind hlaw

/-! ### 4. Erratum 1b Counterexample: Boundary Generator `uhpLog` on Line 175 -/

private theorem cauchyUHP_I_real_Iic (x : ℝ) :
    (cauchyUHP UpperHalfPlane.I).real (Iic x) = 1 / 2 + Real.arctan x / Real.pi := by
  rw [← ProbabilityTheory.cdf_eq_real, cauchyUHP_def,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero _
      (cauchyScale_ne_zero UpperHalfPlane.I)]
  simp

/-- Standard Cauchy distribution `cauchyUHP i` assigns probability `1 / 2` to `(0, ∞)`. -/
theorem cauchyUHP_I_Ioi_zero : cauchyUHP UpperHalfPlane.I (Ioi 0) = 1 / 2 := by
  have hreal : (cauchyUHP UpperHalfPlane.I).real (Ioi 0) = 1 / 2 := by
    have hcompl : Ioi (0 : ℝ) = (Iic 0)ᶜ := by ext x; simp
    rw [hcompl, measureReal_compl measurableSet_Iic, probReal_univ, cauchyUHP_I_real_Iic 0,
      Real.arctan_zero, zero_div, add_zero]
    norm_num
  rw [← MeasureTheory.ofReal_measureReal, hreal, one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat, one_div]

/-- **Erratum 1b part 1 (line 175)**: for the admissible boundary generator `uhpLog`
(`γ = 0 ∈ closedUHP`, lines 140, 144–146) under `θ = i`, the estimator `Y_{n+1}` lands on the real
boundary `Im(Y_{n+1}) = 0` (`Y_{n+1} ∉ ℍ`) with strictly positive probability `≥ 2^{-(n+1)}`. -/
theorem prob_quasiArithEstimator_uhpLog_im_eq_zero_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP UpperHalfPlane.I) P) (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) ≤
      P.real {ω | (quasiArithEstimator uhpLogDomain uhpLog X (n + 1) ω).im = 0} := by
  let E_pos : Set Ω := {ω | ∀ j : Fin (n + 1), X j ω ∈ Ioi (0 : ℝ)}
  have hsub : E_pos ⊆ {ω | (quasiArithEstimator uhpLogDomain uhpLog X (n + 1) ω).im = 0} := by
    intro ω hω
    let r : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), Real.log (X j ω)
    have hmean_real : sampleGenMean uhpLog (fun j : Fin (n + 1) ↦ X j ω) = (r : ℂ) := by
      rw [sampleGenMean_apply]
      have hterm : ∀ j : Fin (n + 1), uhpLog (X j ω : ℂ) = (Real.log (X j ω) : ℂ) :=
        fun j ↦ uhpLog_ofReal_of_pos (hω j)
      simp_rw [hterm]
      dsimp only [r]
      push_cast; rfl
    have hexp_mem : (Real.exp r : ℂ) ∈ uhpLogDomain := by
      rw [Complex.ofReal_exp]
      exact exp_mem_uhpLogDomain
        ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
    have hlog_exp : uhpLog (Real.exp r : ℂ) = (r : ℂ) := by
      rw [Complex.ofReal_exp]
      exact uhpLog_exp ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
    rw [mem_ofPred_eq, quasiArithEstimator_apply, ← sampleGenMean_apply, hmean_real,
      ← hlog_exp, genInv_apply_image injOn_uhpLog hexp_mem, Complex.ofReal_im]
  have hpi : HasLaw (fun ω (j : Fin (n + 1)) ↦ X j ω)
      (Measure.pi fun _ : Fin (n + 1) ↦ cauchyUHP UpperHalfPlane.I) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi (fun j : Fin (n + 1) ↦ hlaw j)
  have hrect_meas : MeasurableSet (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hP_E_pos : P E_pos = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    have hpre : E_pos = (fun ω (j : Fin (n + 1)) ↦ X j ω) ⁻¹'
        (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)) := by
      ext ω; simp [E_pos]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hrect_meas, hpi.map_eq,
      Measure.pi_pi]
    simp [cauchyUHP_I_Ioi_zero]
  have hreal_E_pos : P.real E_pos = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [Measure.real, hP_E_pos, ENNReal.toReal_pow]
    norm_num
  exact hreal_E_pos ▸ measureReal_mono hsub

private theorem cauchyUHP_I_quadrant_measures :
    (cauchyUHP UpperHalfPlane.I).real (Ioi 1) = 1 / 4 ∧
      (cauchyUHP UpperHalfPlane.I).real (Ioo 0 1) = 1 / 4 ∧
      (cauchyUHP UpperHalfPlane.I).real (Iio (-1)) = 1 / 4 ∧
      (cauchyUHP UpperHalfPlane.I).real (Ioo (-1) 0) = 1 / 4 := by
  have hc1 : (cauchyUHP UpperHalfPlane.I).real (Iic 1) = 3 / 4 := by
    rw [cauchyUHP_I_real_Iic 1, Real.arctan_one]
    field_simp [Real.pi_pos.ne']; ring
  have hc0 : (cauchyUHP UpperHalfPlane.I).real (Iic 0) = 1 / 2 := by
    rw [cauchyUHP_I_real_Iic 0, Real.arctan_zero, zero_div, add_zero]
  have hcm1 : (cauchyUHP UpperHalfPlane.I).real (Iic (-1)) = 1 / 4 := by
    rw [cauchyUHP_I_real_Iic (-1), Real.arctan_neg, Real.arctan_one]
    field_simp [Real.pi_pos.ne']; ring
  have hsingle : ∀ a : ℝ, (cauchyUHP UpperHalfPlane.I).real {a} = 0 := fun a ↦ by
    rw [Measure.real, cauchyUHP_singleton, ENNReal.toReal_zero]
  have hIoi1 : (cauchyUHP UpperHalfPlane.I).real (Ioi 1) = 1 / 4 := by
    rw [show Ioi (1 : ℝ) = (Iic 1)ᶜ by ext; simp, measureReal_compl measurableSet_Iic,
      probReal_univ, hc1]
    norm_num
  have hIio_m1 : (cauchyUHP UpperHalfPlane.I).real (Iio (-1)) = 1 / 4 := by
    have hunion : Iic (-1 : ℝ) = Iio (-1) ∪ {-1} := by
      ext x; simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
      exact le_iff_lt_or_eq
    have hdisj : Disjoint (Iio (-1 : ℝ)) {-1} := by simp
    have hadd := measureReal_union hdisj (measurableSet_singleton (-1))
      (μ := cauchyUHP UpperHalfPlane.I)
    rw [← hunion] at hadd
    linarith [hcm1, hsingle (-1)]
  have hIoo01 : (cauchyUHP UpperHalfPlane.I).real (Ioo 0 1) = 1 / 4 := by
    have hunion1 : Iic (1 : ℝ) = Iic 0 ∪ Ioo 0 1 ∪ {1} := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro hx
        rcases le_or_gt x 0 with h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_or_eq_of_le hx with h2 | rfl
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr rfl
      · intro h
        rcases h with (h | ⟨_, h2⟩) | rfl <;> linarith
    have hdisj1 : Disjoint (Iic (0 : ℝ)) (Ioo 0 1) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hdisj2 : Disjoint (Iic (0 : ℝ) ∪ Ioo 0 1) {1} := by
      simp only [disjoint_singleton_right, mem_union, mem_Iic, mem_Ioo, not_or]
      exact ⟨by norm_num, fun h ↦ lt_irrefl 1 h.2⟩
    have hadd1 := measureReal_union hdisj2 (measurableSet_singleton 1)
      (μ := cauchyUHP UpperHalfPlane.I)
    have hadd2 := measureReal_union hdisj1 measurableSet_Ioo
      (μ := cauchyUHP UpperHalfPlane.I)
    rw [← hunion1] at hadd1
    linarith [hc1, hc0, hsingle 1]
  have hIoom10 : (cauchyUHP UpperHalfPlane.I).real (Ioo (-1) 0) = 1 / 4 := by
    have hunion1 : Iic (0 : ℝ) = Iic (-1) ∪ Ioo (-1) 0 ∪ {0} := by
      ext x; simp only [mem_Iic, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · intro hx
        rcases le_or_gt x (-1) with h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_or_eq_of_le hx with h2 | rfl
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr rfl
      · intro h
        rcases h with (h | ⟨_, h2⟩) | rfl <;> linarith
    have hdisj1 : Disjoint (Iic (-1 : ℝ)) (Ioo (-1) 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hdisj2 : Disjoint (Iic (-1 : ℝ) ∪ Ioo (-1) 0) {0} := by
      simp only [disjoint_singleton_right, mem_union, mem_Iic, mem_Ioo, not_or]
      exact ⟨by norm_num, fun h ↦ lt_irrefl 0 h.2⟩
    have hadd1 := measureReal_union hdisj2 (measurableSet_singleton 0)
      (μ := cauchyUHP UpperHalfPlane.I)
    have hadd2 := measureReal_union hdisj1 measurableSet_Ioo
      (μ := cauchyUHP UpperHalfPlane.I)
    rw [← hunion1] at hadd1
    linarith [hc0, hcm1, hsingle 0]
  exact ⟨hIoi1, hIoo01, hIio_m1, hIoom10⟩

private theorem quasiArithRate_uhpLog_unitCircle_le {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) :
    quasiArithRate UpperHalfPlane.I uhpLog (Complex.exp (Complex.I * (v : ℂ))) ≤
      ENNReal.ofReal (Real.log 4) := by
  have h0_mem : (0 : ℂ) ∈ closedUHP := mem_closedUHP_iff.mpr (by simp)
  have hgen0 := isQuasiArithmeticGenerator_shiftedLogGen h0_mem
  have hdom0 : shiftedLogDomain 0 = uhpLogDomain := by
    ext z; simp [mem_shiftedLogDomain_iff]
  have hfun0 : shiftedLogGen 0 = uhpLog := by
    ext z; simp [shiftedLogGen_apply]
  have hgen : IsQuasiArithmeticGenerator 0 uhpLogDomain uhpLog := by
    rwa [neg_zero, hdom0, hfun0] at hgen0
  have hlog_exp : uhpLog (Complex.exp (Complex.I * (v : ℂ))) = Complex.I * (v : ℂ) :=
    uhpLog_exp ⟨by simp; linarith [hv.1, Real.pi_pos], by simp; linarith [hv.2, Real.pi_pos]⟩
  rw [quasiArithRate_apply, hlog_exp, quasiArithSampleRate_eq_iSup hgen UpperHalfPlane.I]
  refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hint ↦ ?_
  obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := cauchyUHP_I_quadrant_measures
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im) :=
    fun _ ↦ (Real.exp_pos _).le
  have hre_iv : (Complex.I * (v : ℂ)).re = 0 := by simp
  have him_iv : (Complex.I * (v : ℂ)).im = v := by simp
  rw [hre_iv, mul_zero, zero_add, him_iv]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt b 0 with hb_nonpos | hb_pos
  · have hint_ge : (1 / 4 : ℝ) ≤
        ∫ x : ℝ, Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
          ∂cauchyUHP UpperHalfPlane.I := by
      rcases le_or_gt 0 a with ha_nonneg | ha_neg
      · have hset := setIntegral_le_integral hint (ae_of_all _ hnonneg) (s := Ioi 1)
        have hconst_eq : ∫ _x in Ioi (1 : ℝ), (1 : ℝ) ∂cauchyUHP UpperHalfPlane.I =
            (cauchyUHP UpperHalfPlane.I).real (Ioi 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        have h1_le : (cauchyUHP UpperHalfPlane.I).real (Ioi 1) ≤
            ∫ x in Ioi 1, Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
              ∂cauchyUHP UpperHalfPlane.I := by
          rw [← hconst_eq]
          refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
            hint.integrableOn measurableSet_Ioi fun x hx ↦ ?_
          rw [uhpLog_ofReal_of_pos (lt_trans zero_lt_one hx), Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, add_zero]
          exact Real.one_le_exp (mul_nonneg ha_nonneg (Real.log_nonneg (le_of_lt hx)))
        linarith
      · have hset := setIntegral_le_integral hint (ae_of_all _ hnonneg) (s := Ioo 0 1)
        have hconst_eq : ∫ _x in Ioo (0 : ℝ) 1, (1 : ℝ) ∂cauchyUHP UpperHalfPlane.I =
            (cauchyUHP UpperHalfPlane.I).real (Ioo 0 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
        have h1_le : (cauchyUHP UpperHalfPlane.I).real (Ioo 0 1) ≤
            ∫ x in Ioo 0 1, Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
              ∂cauchyUHP UpperHalfPlane.I := by
          rw [← hconst_eq]
          refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
            hint.integrableOn measurableSet_Ioo fun x hx ↦ ?_
          rw [uhpLog_ofReal_of_pos hx.1, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, add_zero]
          have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
          exact Real.one_le_exp (by nlinarith)
        linarith
    have hlog_ge : -Real.log 4 ≤ Real.log (∫ x : ℝ,
        Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
          ∂cauchyUHP UpperHalfPlane.I) := by
      have h14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
        rw [one_div, Real.log_inv]
      rw [← h14]
      exact Real.log_le_log (by norm_num) hint_ge
    have hbv : b * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb_nonpos hv.1.le
    linarith
  · have hint_ge : (1 / 4 : ℝ) * Real.exp (b * Real.pi) ≤
        ∫ x : ℝ, Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
          ∂cauchyUHP UpperHalfPlane.I := by
      rcases le_or_gt 0 a with ha_nonneg | ha_neg
      · have hset := setIntegral_le_integral hint (ae_of_all _ hnonneg) (s := Iio (-1))
        have hconst_eq : ∫ _x in Iio (-1 : ℝ), Real.exp (b * Real.pi)
            ∂cauchyUHP UpperHalfPlane.I =
            (cauchyUHP UpperHalfPlane.I).real (Iio (-1)) * Real.exp (b * Real.pi) := by
          rw [setIntegral_const, smul_eq_mul]
        have h1_le : (cauchyUHP UpperHalfPlane.I).real (Iio (-1)) * Real.exp (b * Real.pi) ≤
            ∫ x in Iio (-1), Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
              ∂cauchyUHP UpperHalfPlane.I := by
          rw [← hconst_eq]
          refine setIntegral_mono_on (integrable_const (Real.exp (b * Real.pi))).integrableOn
            hint.integrableOn measurableSet_Iio fun x hx ↦ ?_
          have hx_neg : x < 0 := lt_trans hx (by norm_num)
          rw [uhpLog_ofReal_of_neg hx_neg]
          have hre_x : ((Real.log (-x) : ℂ) + Complex.I * (Real.pi : ℂ)).re = Real.log (-x) := by
            simp
          have him_x : ((Real.log (-x) : ℂ) + Complex.I * (Real.pi : ℂ)).im = Real.pi := by
            simp
          rw [hre_x, him_x]
          have hlog_nn : 0 ≤ Real.log (-x) := Real.log_nonneg (by linarith [mem_Iio.mp hx])
          exact Real.exp_le_exp.mpr (by nlinarith)
        linarith [hQ3 ▸ h1_le]
      · have hset := setIntegral_le_integral hint (ae_of_all _ hnonneg) (s := Ioo (-1) 0)
        have hconst_eq : ∫ _x in Ioo (-1 : ℝ) 0, Real.exp (b * Real.pi)
            ∂cauchyUHP UpperHalfPlane.I =
            (cauchyUHP UpperHalfPlane.I).real (Ioo (-1) 0) * Real.exp (b * Real.pi) := by
          rw [setIntegral_const, smul_eq_mul]
        have h1_le : (cauchyUHP UpperHalfPlane.I).real (Ioo (-1) 0) * Real.exp (b * Real.pi) ≤
            ∫ x in Ioo (-1) 0, Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
              ∂cauchyUHP UpperHalfPlane.I := by
          rw [← hconst_eq]
          refine setIntegral_mono_on (integrable_const (Real.exp (b * Real.pi))).integrableOn
            hint.integrableOn measurableSet_Ioo fun x hx ↦ ?_
          rw [uhpLog_ofReal_of_neg hx.2]
          have hre_x : ((Real.log (-x) : ℂ) + Complex.I * (Real.pi : ℂ)).re = Real.log (-x) := by
            simp
          have him_x : ((Real.log (-x) : ℂ) + Complex.I * (Real.pi : ℂ)).im = Real.pi := by
            simp
          rw [hre_x, him_x]
          have hlog_np : Real.log (-x) ≤ 0 :=
            Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1])
          exact Real.exp_le_exp.mpr (by nlinarith)
        linarith [hQ4 ▸ h1_le]
    have hlog_ge : b * Real.pi - Real.log 4 ≤ Real.log (∫ x : ℝ,
        Real.exp (a * (uhpLog (x : ℂ)).re + b * (uhpLog (x : ℂ)).im)
          ∂cauchyUHP UpperHalfPlane.I) := by
      have hlhs : Real.log ((1 / 4 : ℝ) * Real.exp (b * Real.pi)) = b * Real.pi - Real.log 4 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
        ring
      rw [← hlhs]
      exact Real.log_le_log (by positivity) hint_ge
    have hbv : b * v < b * Real.pi := mul_lt_mul_of_pos_left hv.2 hb_pos
    linarith

/-- **Erratum 1b part 2 (line 175)**: for the admissible boundary generator `uhpLog` under
`θ = i`, `z ↦ quasiArithRate i uhpLog (z : ℂ)` is NOT a good rate function on `ℍ` (its
`log 4`-sublevel set accumulates at `1 ∈ ℝ \ ℍ`). -/
theorem not_isGoodRateFunction_quasiArithRate_uhpLog :
    ¬ IsGoodRateFunction (fun z : ℍ ↦ quasiArithRate UpperHalfPlane.I uhpLog (z : ℂ)) := by
  intro hgood
  have hK : IsCompact {z : ℍ | quasiArithRate UpperHalfPlane.I uhpLog (z : ℂ) ≤
      ENNReal.ofReal (Real.log 4)} :=
    hgood.isCompact_sublevel (ENNReal.ofReal (Real.log 4)) ENNReal.ofReal_ne_top
  have hK_closed : IsClosed (UpperHalfPlane.coe '' {z : ℍ |
      quasiArithRate UpperHalfPlane.I uhpLog (z : ℂ) ≤ ENNReal.ofReal (Real.log 4)}) :=
    (hK.image UpperHalfPlane.continuous_coe).isClosed
  let v : ℕ → ℝ := fun k ↦ Real.pi / (k + 2 : ℝ)
  have hv_mem : ∀ k : ℕ, v k ∈ Ioo 0 Real.pi := fun k ↦ by
    dsimp only [v]
    refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk : (1 : ℝ) < (k + 2 : ℝ) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    nlinarith [Real.pi_pos]
  let z_seq : ℕ → ℍ := fun k ↦
    ⟨Complex.exp (Complex.I * (v k : ℂ)), by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      exact Real.sin_pos_of_pos_of_lt_pi (hv_mem k).1 (hv_mem k).2⟩
  have hz_mem : ∀ k : ℕ, (z_seq k : ℂ) ∈ UpperHalfPlane.coe '' {z : ℍ |
      quasiArithRate UpperHalfPlane.I uhpLog (z : ℂ) ≤ ENNReal.ofReal (Real.log 4)} :=
    fun k ↦ ⟨z_seq k, quasiArithRate_uhpLog_unitCircle_le (hv_mem k), rfl⟩
  have hv_tend : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hz_tend : Tendsto (fun k : ℕ ↦ (z_seq k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have ht0 := hcont.continuousAt (x := 0).tendsto
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at ht0
    exact ht0.comp hv_tend
  have h1_mem := hK_closed.mem_of_tendsto hz_tend (Eventually.of_forall hz_mem)
  rcases h1_mem with ⟨z_lim, _, hz_eq1⟩
  have him0 : z_lim.im = 0 := by simpa using congrArg Complex.im hz_eq1
  exact z_lim.im_pos.ne' him0

end Papers.arxiv_2104_06112
