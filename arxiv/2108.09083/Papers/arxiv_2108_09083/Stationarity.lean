module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha S. Kulkarni, "A Theoretical Analysis
   of the Stationarity of an Unrestricted Autoregression Process", arXiv:2108.09083,
   https://arxiv.org/abs/2108.09083. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09083.Defs
public import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stationarity Bounds for the Geometrically Discounted Unrestricted AR(k) Process

This module establishes root-location and parameter-region stationarity results for the
geometrically discounted unrestricted autoregressive process of order `k` studied in
Varsha S. Kulkarni, *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression
Process* (`arXiv:2108.09083`, Sections 2–3):

- **Eneström–Kakeya root enclosure (`arCharPoly_norm_le_one`)**: for `2 ≤ k` and
  `0 < β, δ < 1`, every complex root `z` of `arCharPoly k β δ` satisfies `‖z‖ ≤ 1`.
- **Unit-circle zero-freeness (`arCharPoly_aeval_ne_zero_of_norm_eq_one`)**: no complex root of
  `arCharPoly k β δ` lies on the unit circle `‖z‖ = 1` when `2 ≤ k` and `0 < β, δ < 1`, yielding
  strict Schur stability (`arCharPoly_isSchurStable_of_lt_one`).
- **Sufficiency of the perturbation radius bound (`theorem_stationarity_sufficient`)**: for
  `1 < k`, `0 < δ < 1`, and `0 < β < 1 / (perturbationRadius k δ + 1)`, the process is
  Schur-stationary.
- **Coefficient-sum and discount lower bounds (`corollary1_coeff_sum_lt_one`,
  `corollary2_delta_lower_bound`, `corollary2_delta_lower_bound_of_radius`)**: conditional on
  the valid geometric regime `κ_k(δ) + 1 ≥ (2 - δ - δ^(k-1)) / (1 - δ)` (Corollary 1) and the
  lower bound `κ_k(δ) ≥ √2 (1 - δ^(k-2))` (Corollary 2).

## Main declarations

- `Papers.arxiv_2108_09083.arCharPoly_norm_le_one`
- `Papers.arxiv_2108_09083.arCharPoly_aeval_ne_zero_of_norm_eq_one`
- `Papers.arxiv_2108_09083.arCharPoly_isSchurStable_of_lt_one`
- `Papers.arxiv_2108_09083.theorem_stationarity_sufficient`
- `Papers.arxiv_2108_09083.corollary1_coeff_sum_lt_one`
- `Papers.arxiv_2108_09083.corollary2_delta_lower_bound`
- `Papers.arxiv_2108_09083.corollary2_delta_lower_bound_of_radius`

## Source correspondence

- `paper.tex`, Section 2 (Eqs. 3–4) and Section 3 (Theorem,
  Corollary 1, and Corollary 2). See `README.md#formalization-notes` for the
  counterexamples to the unconditional necessity/bound claims.
-/

namespace Papers.arxiv_2108_09083

open Polynomial

public section

private lemma charPolyCoeff_pos {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (j : ℕ) :
    0 < charPolyCoeff β δ j := by
  rcases Nat.lt_trichotomy j 2 with hj | rfl | hj
  · interval_cases j <;> simp [hβ]
  · simp [hβ]
  · rw [charPolyCoeff_of_three_le β δ (by omega)]
    positivity

private lemma arCharPoly_coeff_pos {k : ℕ} {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {r : ℕ}
    (hr : r ≤ k) : 0 < (arCharPoly k β δ).coeff r := by
  rw [arCharPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
  exact charPolyCoeff_pos hβ hδ (k - r)

private lemma arCharPoly_coeff_div_le_one {k : ℕ} {β δ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {r : ℕ} (hr : r < k) :
    (arCharPoly k β δ).coeff r / (arCharPoly k β δ).coeff (r + 1) ≤ 1 := by
  rw [arCharPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hr.le h),
    arCharPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd (show r + 1 ≤ k by omega) h)]
  have h1 : 1 ≤ k - r := by omega
  rcases eq_or_lt_of_le h1 with hd1 | hd1
  · have hd0 : k - (r + 1) = 0 := by omega
    rw [← hd1, hd0, charPolyCoeff_one, charPolyCoeff_zero, div_one]
    exact hβ1.le
  · have h2 : 2 ≤ k - r := by omega
    rcases eq_or_lt_of_le h2 with hd2 | hd2
    · have hd1' : k - (r + 1) = 1 := by omega
      rw [← hd2, hd1', charPolyCoeff_two, charPolyCoeff_one, div_self hβ0.ne']
    · have h3 : 3 ≤ k - r := by omega
      rcases eq_or_lt_of_le h3 with hd3 | hd3
      · have hd2' : k - (r + 1) = 2 := by omega
        rw [← hd3, hd2', charPolyCoeff_of_three_le β δ (by omega), charPolyCoeff_two]
        simp only [Nat.reduceSub, pow_one]
        rw [mul_div_cancel_left₀ _ hβ0.ne']
        exact hδ1.le
      · have hd3' : 3 ≤ k - (r + 1) := by omega
        rw [charPolyCoeff_of_three_le β δ h3, charPolyCoeff_of_three_le β δ hd3']
        have hsub : k - r - 2 = (k - (r + 1) - 2) + 1 := by omega
        rw [hsub, pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
        exact hδ1.le

/-- **Eneström–Kakeya root enclosure for the AR(`k`) characteristic polynomial**: when `2 ≤ k`,
`0 < β < 1`, and `0 < δ < 1`, all consecutive coefficient ratios `c_{j+1} / c_j` are bounded above
by `1`, so every complex root `z` satisfies `‖z‖ ≤ 1`. -/
theorem arCharPoly_norm_le_one {k : ℕ} {β δ : ℝ} (hk : 2 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : aeval z (arCharPoly k β δ) = 0) : ‖z‖ ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  have hdeg : ∀ r > k, (arCharPoly k β δ).coeff r = 0 := fun r hr ↦ by
    rw [arCharPoly_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_gt hr))]
  have hpos : ∀ r ≤ k, 0 < (arCharPoly k β δ).coeff r := fun r hr ↦
    arCharPoly_coeff_pos hβ0 hδ0 hr
  have hup : enestromUpper k (arCharPoly k β δ) ≤ 1 :=
    (enestromUpper_le_iff hk1).mpr fun r hr ↦ arCharPoly_coeff_div_le_one hβ0 hβ1 hδ0 hδ1 hr
  exact (norm_le_enestromUpper hk1 hdeg hpos hz).trans hup

private lemma eq_one_of_norm_mul_add_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {w : ℂ} (hw : ‖w‖ = 1) (h : ‖(a : ℂ) * w + (b : ℂ)‖ = a + b) : w = 1 := by
  have hnsq_w : Complex.normSq w = 1 := by
    rw [← Complex.sq_norm, hw, one_pow]
  have hw_re_im : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hnsq_w
  have hnsq_sum : Complex.normSq ((a : ℂ) * w + (b : ℂ)) = (a + b) ^ 2 := by
    rw [← Complex.sq_norm, h]
  have hab : 0 < 2 * a * b := by positivity
  have hre : w.re = 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero] at hnsq_sum
    have hid : a ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * a * b * w.re + b ^ 2 = (a + b) ^ 2 := by
      linear_combination hnsq_sum
    rw [hw_re_im] at hid
    nlinarith
  have him : w.im = 0 := by nlinarith
  exact Complex.ext hre him

private lemma aeval_arCharPoly_eq {k : ℕ} (hk : 2 ≤ k) (β δ : ℝ) (z : ℂ) :
    aeval z (arCharPoly k β δ) =
      z ^ k + (β : ℂ) * z ^ (k - 1) + (β : ℂ) * z ^ (k - 2) +
        ∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 2) : ℝ) : ℂ) * z ^ (k - j) := by
  rw [arCharPoly_def, map_sum, ← Finset.sum_range_reflect]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      aeval z (monomial (k + 1 - 1 - j) (charPolyCoeff β δ (k - (k + 1 - 1 - j)))) =
        (charPolyCoeff β δ j : ℂ) * z ^ (k - j) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : k + 1 - 1 - j = k - j := by omega
    have hsub2 : k - (k - j) = j := by omega
    rw [hsub1, hsub2, aeval_monomial]
    rfl
  rw [Finset.sum_congr rfl hterm]
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 k))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ insert 1 (insert 2 (Finset.Icc 3 k)) := by simp
  have hnot1 : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 k) := by simp
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 k := by simp
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  simp only [charPolyCoeff_zero, Complex.ofReal_one, Nat.sub_zero, one_mul, charPolyCoeff_one,
    charPolyCoeff_two]
  have htail : ∑ j ∈ Finset.Icc 3 k, (charPolyCoeff β δ j : ℂ) * z ^ (k - j) =
      ∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 2) : ℝ) : ℂ) * z ^ (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [charPolyCoeff_of_three_le β δ (Finset.mem_Icc.mp hj).1]
  rw [htail]
  ring

private lemma aeval_arCharPoly_succ {k : ℕ} (hk : 2 ≤ k) (β δ : ℝ) (z : ℂ) :
    aeval z (arCharPoly (k + 1) β δ) =
      z * aeval z (arCharPoly k β δ) + ((β * δ ^ (k - 1) : ℝ) : ℂ) := by
  rw [aeval_arCharPoly_eq hk β δ z, aeval_arCharPoly_eq (by omega) β δ z]
  have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 3 k := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  have hshift : ∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 2) : ℝ) : ℂ) * z ^ (k + 1 - j) =
      z * ∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 2) : ℝ) : ℂ) * z ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := (Finset.mem_Icc.mp hj).2
    have hpow : k + 1 - j = (k - j) + 1 := by omega
    rw [hpow, pow_succ']
    ring
  rw [hshift]
  have hsub1 : k + 1 - 1 = k := by omega
  have hsub2 : k + 1 - 2 = k - 1 := by omega
  have hsub4 : k + 1 - (k + 1) = 0 := by omega
  rw [hsub1, hsub2, hsub4, pow_zero, mul_one]
  have hpowk : z ^ (k + 1) = z * z ^ k := pow_succ' z k
  have hpowk1 : z ^ k = z * z ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpowk2 : z ^ (k - 1) = z * z ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  rw [hpowk]
  conv_lhs =>
    lhs; lhs; rhs
    rw [hpowk1]
  conv_lhs =>
    lhs; rhs
    rw [hpowk2]
  ring

private lemma sub_one_mul_aeval_arCharPoly {k : ℕ} (hk : 2 ≤ k) (β δ : ℝ) (z : ℂ) :
    (z - 1) * aeval z (arCharPoly k β δ) =
      z ^ (k + 1) -
        (((1 - β : ℝ) : ℂ) * z ^ k +
          (∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)) +
          ((β * δ ^ (k - 2) : ℝ) : ℂ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [aeval_arCharPoly_eq le_rfl β δ z]
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, show Finset.Icc 3 2 = ∅ by decide,
      Finset.sum_empty, add_zero]
    push_cast
    ring
  | succ m hm ih =>
    rw [aeval_arCharPoly_succ hm β δ z]
    have hmul : (z - 1) * (z * aeval z (arCharPoly m β δ) + ((β * δ ^ (m - 1) : ℝ) : ℂ)) =
        z * ((z - 1) * aeval z (arCharPoly m β δ)) + (z - 1) * ((β * δ ^ (m - 1) : ℝ) : ℂ) := by
      ring
    rw [hmul, ih]
    have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 3 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hshift :
        ∑ j ∈ Finset.Icc 3 m, ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (m + 1 + 1 - j) =
          z * ∑ j ∈ Finset.Icc 3 m, ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (m + 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := (Finset.mem_Icc.mp hj).2
      have hpow : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
      rw [hpow, pow_succ']
      ring
    rw [hshift]
    have hsub1 : m + 1 - 3 = m - 2 := by omega
    have hsub2 : m + 1 + 1 - (m + 1) = 1 := by omega
    have hsub3 : m + 1 - 2 = m - 1 := by omega
    have hpowd : δ ^ (m - 1) = δ ^ (m - 2) * δ := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    rw [hsub1, hsub2, hsub3, pow_one, hpowd]
    push_cast
    ring

private lemma one_sub_add_sum_Icc_add_eq_one {k : ℕ} (hk : 2 ≤ k) (β δ : ℝ) :
    (1 - β) + (∑ j ∈ Finset.Icc 3 k, β * δ ^ (j - 3) * (1 - δ)) + β * δ ^ (k - 2) = 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 3 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hsub1 : m + 1 - 3 = m - 2 := by omega
    have hsub2 : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    linarith

/-- **Unit-circle zero-freeness for the AR(`k`) characteristic polynomial**: when `2 ≤ k`,
`0 < β < 1`, and `0 < δ < 1`, `arCharPoly k β δ` has no roots on the unit circle `‖z‖ = 1`. -/
theorem arCharPoly_aeval_ne_zero_of_norm_eq_one {k : ℕ} {β δ : ℝ} (hk : 2 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hroot : aeval z (arCharPoly k β δ) = 0) : False := by
  let S : ℂ := ∑ j ∈ Finset.Icc 3 k, ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)
  let R : ℝ := ∑ j ∈ Finset.Icc 3 k, β * δ ^ (j - 3) * (1 - δ)
  have hS_norm : ‖S‖ ≤ R := by
    calc ‖S‖ ≤ ∑ j ∈ Finset.Icc 3 k, ‖((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)‖ :=
          norm_sum_le _ _
      _ = R := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnonneg : 0 ≤ β * δ ^ (j - 3) * (1 - δ) := by
            have : 0 < 1 - δ := sub_pos.mpr hδ1
            positivity
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, norm_pow, hz, one_pow,
            mul_one]
  have htel : z ^ (k + 1) =
      ((1 - β : ℝ) : ℂ) * z ^ k + S + ((β * δ ^ (k - 2) : ℝ) : ℂ) := by
    have hmul := sub_one_mul_aeval_arCharPoly hk β δ z
    rw [hroot, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hβδk : 0 < β * δ ^ (k - 2) := by positivity
  have hsum1 : (1 - β) + R + β * δ ^ (k - 2) = 1 :=
    one_sub_add_sum_Icc_add_eq_one hk β δ
  have hchain : 1 ≤ ‖((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ + ‖S‖ := by
    calc 1 = ‖z ^ (k + 1)‖ := by rw [norm_pow, hz, one_pow]
      _ = ‖(((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)) + S‖ := by
          rw [htel]; ring_nf
      _ ≤ ‖((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ + ‖S‖ := norm_add_le _ _
  have hpair_le : ‖((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ ≤
      (1 - β) + β * δ ^ (k - 2) := by
    calc ‖((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖
        ≤ ‖((1 - β : ℝ) : ℂ) * z ^ k‖ + ‖((β * δ ^ (k - 2) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = (1 - β) + β * δ ^ (k - 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1β.le, norm_pow, hz, one_pow,
            mul_one, Complex.norm_real, Real.norm_of_nonneg hβδk.le]
  have hpair_eq : ‖((1 - β : ℝ) : ℂ) * z ^ k + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ =
      (1 - β) + β * δ ^ (k - 2) := by
    linarith
  have hzk : z ^ k = 1 :=
    eq_one_of_norm_mul_add_eq h1β hβδk (by rw [norm_pow, hz, one_pow]) hpair_eq
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hquad : z ^ 2 + (β : ℂ) * z + (β : ℂ) = 0 := by
      simpa [aeval_arCharPoly_eq le_rfl β δ z, show Finset.Icc 3 2 = ∅ by decide] using hroot
    rcases sq_eq_one_iff.mp hzk with rfl | rfl
    · have hre := congrArg Complex.re hquad
      simp at hre
      linarith
    · have hre := congrArg Complex.re hquad
      simp at hre
  · have h3mem : 3 ∈ Finset.Icc 3 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    let S' : ℂ := ∑ j ∈ (Finset.Icc 3 k).erase 3,
      ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)
    let R' : ℝ := ∑ j ∈ (Finset.Icc 3 k).erase 3, β * δ ^ (j - 3) * (1 - δ)
    have hS_split : S = ((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + S' := by
      have h := Finset.add_sum_erase (Finset.Icc 3 k)
        (fun j ↦ ((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)) h3mem
      dsimp [S, S']
      rw [← h]
      simp [show k + 1 - 3 = k - 2 by omega]
    have hR_split : R = β * (1 - δ) + R' := by
      have h := Finset.add_sum_erase (Finset.Icc 3 k)
        (fun j ↦ β * δ ^ (j - 3) * (1 - δ)) h3mem
      dsimp [R, R']
      rw [← h]
      simp
    have hS'_norm : ‖S'‖ ≤ R' := by
      calc ‖S'‖ ≤ ∑ j ∈ (Finset.Icc 3 k).erase 3,
            ‖((β * δ ^ (j - 3) * (1 - δ) : ℝ) : ℂ) * z ^ (k + 1 - j)‖ := norm_sum_le _ _
        _ = R' := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnonneg : 0 ≤ β * δ ^ (j - 3) * (1 - δ) := by positivity
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg, norm_pow, hz, one_pow,
              mul_one]
    have hβ1δ : 0 < β * (1 - δ) := mul_pos hβ0 h1δ
    have hchain3 : 1 ≤ (1 - β) + ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) +
        ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ + ‖S'‖ := by
      calc 1 = ‖z ^ (k + 1)‖ := by rw [norm_pow, hz, one_pow]
        _ = ‖((1 - β : ℝ) : ℂ) +
              (((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ)) + S'‖ := by
            rw [htel, hzk, mul_one, hS_split]; ring_nf
        _ ≤ ‖((1 - β : ℝ) : ℂ) +
              (((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ))‖ + ‖S'‖ :=
            norm_add_le _ _
        _ ≤ ‖((1 - β : ℝ) : ℂ)‖ +
              ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ + ‖S'‖ := by
            gcongr; exact norm_add_le _ _
        _ = (1 - β) + ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) +
              ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ + ‖S'‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg h1β.le]
    have hpair3_le : ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ ≤
        β * (1 - δ) + β * δ ^ (k - 2) := by
      calc ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖
          ≤ ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2)‖ + ‖((β * δ ^ (k - 2) : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ = β * (1 - δ) + β * δ ^ (k - 2) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ1δ.le, norm_pow, hz, one_pow,
              mul_one, Complex.norm_real, Real.norm_of_nonneg hβδk.le]
    have hpair3_eq : ‖((β * (1 - δ) : ℝ) : ℂ) * z ^ (k - 2) + ((β * δ ^ (k - 2) : ℝ) : ℂ)‖ =
        β * (1 - δ) + β * δ ^ (k - 2) := by
      linarith
    have hzk2 : z ^ (k - 2) = 1 :=
      eq_one_of_norm_mul_add_eq hβ1δ hβδk (by rw [norm_pow, hz, one_pow]) hpair3_eq
    have hzsq : z ^ 2 = 1 := by
      have hk_split : k = (k - 2) + 2 := by omega
      have h1 : z ^ ((k - 2) + 2) = 1 := hk_split ▸ hzk
      rw [pow_add, hzk2, one_mul] at h1
      exact h1
    rcases sq_eq_one_iff.mp hzsq with rfl | rfl
    · have hsum_pos : 0 < ∑ r ∈ Finset.range (k + 1), charPolyCoeff β δ (k - r) :=
        Finset.sum_pos (fun r _ ↦ charPolyCoeff_pos hβ0 hδ0 (k - r)) Finset.nonempty_range_add_one
      have heval1 : (aeval (1 : ℂ) (arCharPoly k β δ)).re =
          ∑ r ∈ Finset.range (k + 1), charPolyCoeff β δ (k - r) := by
        simp [arCharPoly_def]
      rw [hroot, Complex.zero_re] at heval1
      linarith
    · have hre_lhs : ((-1 : ℂ) ^ (k + 1)).re = -1 := by
        rw [pow_succ, hzk]
        norm_num
      have hS_re : -R ≤ S.re := by
        have h1 : -‖S‖ ≤ S.re := neg_le_of_abs_le (Complex.abs_re_le_norm S)
        linarith
      have hre_rhs : (((1 - β : ℝ) : ℂ) * (-1 : ℂ) ^ k + S + ((β * δ ^ (k - 2) : ℝ) : ℂ)).re =
          (1 - β) + S.re + β * δ ^ (k - 2) := by
        rw [hzk]
        simp [-Complex.ofReal_pow]
      have hre_eq := congrArg Complex.re htel
      rw [hre_lhs, hre_rhs] at hre_eq
      linarith

/-- **Schur stability on the open unit parameter square**: for `2 ≤ k`, `0 < β < 1`, and
`0 < δ < 1`, the characteristic polynomial `arCharPoly k β δ` has all roots strictly inside the
open unit disk, so `IsARStationary k β δ` holds. -/
theorem arCharPoly_isSchurStable_of_lt_one {k : ℕ} {β δ : ℝ} (hk : 2 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsARStationary k β δ := by
  rw [isARStationary_iff]
  intro z hroot
  have hle : ‖z‖ ≤ 1 := arCharPoly_norm_le_one hk hβ0 hβ1 hδ0 hδ1 hroot
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact arCharPoly_aeval_ne_zero_of_norm_eq_one hk hβ0 hβ1 hδ0 hδ1 heq hroot

/-- **Theorem (Sufficiency direction, `paper.tex:346-352`)**: for `1 < k`, `0 < δ < 1`, and
`0 < β < 1 / (perturbationRadius k δ + 1)`, the unrestricted AR(`k`) process is stationary. -/
theorem theorem_stationarity_sufficient {k : ℕ} {β δ : ℝ} (hk : 1 < k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β)
    (hβ : β < 1 / (perturbationRadius k δ + 1)) :
    IsARStationary k β δ := by
  have hκ : 0 ≤ perturbationRadius k δ := perturbationRadius_nonneg k δ
  have hden : 1 ≤ perturbationRadius k δ + 1 := by linarith
  have hdiv : 1 / (perturbationRadius k δ + 1) ≤ 1 := div_le_one_of_le₀ hden (by linarith)
  exact arCharPoly_isSchurStable_of_lt_one (by omega) hβ0 (lt_of_lt_of_le hβ hdiv) hδ0 hδ1

private lemma sum_abs_arCoeff_Icc_eq {k : ℕ} {β δ : ℝ} (hk : 1 < k) (hβ0 : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ i ∈ Finset.Icc 1 k, |arCoeff β δ i| = β * ((2 - δ - δ ^ (k - 1)) / (1 - δ)) := by
  have hsplit : Finset.Icc 1 k = insert 1 (insert 2 (Finset.Icc 3 k)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot1 : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 k) := by simp
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 k := by simp
  rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, arCoeff_one, arCoeff_two,
    abs_neg, abs_of_pos hβ0]
  have htail : ∑ i ∈ Finset.Icc 3 k, |arCoeff β δ i| =
      β * ∑ m ∈ Finset.Ico 1 (k - 1), δ ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi3, hik⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_Icc.mp hi₁).1
      have h2 := (Finset.mem_Icc.mp hi₂).1
      omega
    · intro m hm
      obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.mp hm
      refine ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi3 := (Finset.mem_Icc.mp hi).1
      rw [arCoeff_of_three_le β δ hi3, neg_mul, abs_neg, abs_of_pos (by positivity)]
  rw [htail]
  have hgeom : 1 + ∑ m ∈ Finset.Ico 1 (k - 1), δ ^ m = (1 - δ ^ (k - 1)) / (1 - δ) := by
    have hr : Finset.range (k - 1) = insert 0 (Finset.Ico 1 (k - 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 (k - 1) := by simp
    have hs := geom_sum_eq hδ1.ne (k - 1)
    rw [hr, Finset.sum_insert h0not, pow_zero] at hs
    have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
    have hδ1' : δ - 1 ≠ 0 := sub_ne_zero.mpr hδ1.ne
    rw [hs]
    field_simp
    ring
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
  calc β + (β + β * ∑ m ∈ Finset.Ico 1 (k - 1), δ ^ m)
      = β + β * (1 + ∑ m ∈ Finset.Ico 1 (k - 1), δ ^ m) := by ring
    _ = β + β * ((1 - δ ^ (k - 1)) / (1 - δ)) := by rw [hgeom]
    _ = β * ((2 - δ - δ ^ (k - 1)) / (1 - δ)) := by
        field_simp
        ring

/-- **Corollary 1 (Valid geometric regime, `paper.tex:395-411`)**: when `1 < k`, `0 < δ < 1`,
`0 < β < 1 / (perturbationRadius k δ + 1)`, and
`(2 - δ - δ ^ (k - 1)) / (1 - δ) ≤ perturbationRadius k δ + 1`, the sum of absolute AR(`k`)
lag coefficients `∑_{i=1}^k |b_i|` is strictly less than `1`. -/
theorem corollary1_coeff_sum_lt_one {k : ℕ} {β δ : ℝ} (hk : 1 < k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β)
    (hβ : β < 1 / (perturbationRadius k δ + 1))
    (hreg : (2 - δ - δ ^ (k - 1)) / (1 - δ) ≤ perturbationRadius k δ + 1) :
    ∑ i ∈ Finset.Icc 1 k, |arCoeff β δ i| < 1 := by
  rw [sum_abs_arCoeff_Icc_eq hk hβ0 hδ0 hδ1]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpow : δ ^ (k - 1) < 1 := pow_lt_one₀ hδ0.le hδ1 (by omega)
  have hnum : 0 < 2 - δ - δ ^ (k - 1) := by linarith
  have hfac : 0 < (2 - δ - δ ^ (k - 1)) / (1 - δ) := div_pos hnum h1δ
  have hκ : 0 < perturbationRadius k δ + 1 := by linarith [perturbationRadius_nonneg k δ]
  calc β * ((2 - δ - δ ^ (k - 1)) / (1 - δ))
      < (1 / (perturbationRadius k δ + 1)) * ((2 - δ - δ ^ (k - 1)) / (1 - δ)) :=
        mul_lt_mul_of_pos_right hβ hfac
    _ ≤ (1 / (perturbationRadius k δ + 1)) * (perturbationRadius k δ + 1) :=
        mul_le_mul_of_nonneg_left hreg (by positivity)
    _ = 1 := one_div_mul_cancel hκ.ne'

/-- **Corollary 2 (`paper.tex:413-422`)**: for `2 < k`, `0 < β < 1`, and `0 < δ < 1`, the
condition `Real.sqrt 2 * (1 - δ ^ (k - 2)) + 1 < 1 / β` implies
`1 + (1 / Real.sqrt 2) * ((β - 1) / β) < δ ^ (k - 2)`, and when the lower bound is nonnegative,
taking the `(k - 2)`-th root yields
`(1 + (1 / Real.sqrt 2) * ((β - 1) / β)) ^ ((1 : ℝ) / ((k : ℝ) - 2)) < δ`. -/
theorem corollary2_delta_lower_bound {k : ℕ} {β δ : ℝ} (hk : 2 < k)
    (hβ0 : 0 < β) (_hβ1 : β < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (h : Real.sqrt 2 * (1 - δ ^ (k - 2)) + 1 < 1 / β) :
    1 + (1 / Real.sqrt 2) * ((β - 1) / β) < δ ^ (k - 2) ∧
      (0 ≤ 1 + (1 / Real.sqrt 2) * ((β - 1) / β) →
        (1 + (1 / Real.sqrt 2) * ((β - 1) / β)) ^ ((1 : ℝ) / ((k : ℝ) - 2)) < δ) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsub : Real.sqrt 2 * (1 - δ ^ (k - 2)) < 1 / β - 1 := by linarith
  have hdiv : 1 - δ ^ (k - 2) < (1 / β - 1) / Real.sqrt 2 :=
    (lt_div_iff₀' hsqrt).mpr hsub
  have halg : 1 - (1 / β - 1) / Real.sqrt 2 = 1 + (1 / Real.sqrt 2) * ((β - 1) / β) := by
    have hβne : β ≠ 0 := hβ0.ne'
    have hsne : Real.sqrt 2 ≠ 0 := hsqrt.ne'
    field_simp
    ring
  have hpow_lt : 1 + (1 / Real.sqrt 2) * ((β - 1) / β) < δ ^ (k - 2) := by linarith
  refine ⟨hpow_lt, fun hnonneg ↦ ?_⟩
  let m : ℕ := k - 2
  have hm_pos : 0 < m := by omega
  have hm_cast : (k : ℝ) - 2 = (m : ℝ) := by
    have h := Nat.cast_sub (R := ℝ) (show 2 ≤ k by omega)
    simpa [m] using h.symm
  rw [hm_cast]
  have hexp_pos : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  calc (1 + (1 / Real.sqrt 2) * ((β - 1) / β)) ^ ((1 : ℝ) / (m : ℝ))
      < (δ ^ m) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_lt_rpow hnonneg hpow_lt hexp_pos
    _ = (δ ^ (m : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by rw [← Real.rpow_natCast]
    _ = δ ^ ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := by rw [← Real.rpow_mul hδ0.le]
    _ = δ ^ (1 : ℝ) := by rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hm_pos.ne')]
    _ = δ := Real.rpow_one δ

/-- Radius form of **Corollary 2**: combining `β < 1 / (perturbationRadius k δ + 1)` with the
lower bound `Real.sqrt 2 * (1 - δ ^ (k - 2)) ≤ perturbationRadius k δ` gives the same lower
bounds on `δ ^ (k - 2)` and `δ`. -/
theorem corollary2_delta_lower_bound_of_radius {k : ℕ} {β δ : ℝ} (hk : 2 < k)
    (hβ0 : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hβ : β < 1 / (perturbationRadius k δ + 1))
    (hr : Real.sqrt 2 * (1 - δ ^ (k - 2)) ≤ perturbationRadius k δ) :
    1 + (1 / Real.sqrt 2) * ((β - 1) / β) < δ ^ (k - 2) ∧
      (0 ≤ 1 + (1 / Real.sqrt 2) * ((β - 1) / β) →
        (1 + (1 / Real.sqrt 2) * ((β - 1) / β)) ^ ((1 : ℝ) / ((k : ℝ) - 2)) < δ) := by
  have hκ : 0 ≤ perturbationRadius k δ := perturbationRadius_nonneg k δ
  have hden : 1 ≤ perturbationRadius k δ + 1 := by linarith
  have hβ1 : β < 1 := lt_of_lt_of_le hβ (div_le_one_of_le₀ hden (by linarith))
  have hinv : perturbationRadius k δ + 1 < 1 / β := by
    rw [lt_div_iff₀ hβ0]
    have hmul := (lt_div_iff₀ (by linarith : 0 < perturbationRadius k δ + 1)).mp hβ
    linarith
  exact corollary2_delta_lower_bound hk hβ0 hβ1 hδ0 hδ1 (by linarith)

end

end Papers.arxiv_2108_09083
