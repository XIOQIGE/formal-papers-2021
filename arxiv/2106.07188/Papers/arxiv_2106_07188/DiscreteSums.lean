module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_07188.MixedSequenceSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Algebraic, Logarithmic, and Exponential Convolution Bounds

This module formalizes Lemmas 1 and 2 (together with the continuous-threshold convolution bounds
needed for mixed-norm hyperbolic-cross estimates) from Section 1 of Gabdolla Akishev,
*"On exact estimates of the order of approximation of functions of several variables in the
anisotropic Lorentz-Zygmund space"*, `arXiv:2106.07188v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07188.lemma_one_part_one`,
  `Papers.arxiv_2106_07188.lemma_one_part_two`,
  `Papers.arxiv_2106_07188.not_lemma_one_part_three_literal`,
  `Papers.arxiv_2106_07188.lemma_one_part_three_repaired`:
  order-sharp two-sided convolution bounds for algebraic and logarithmic discrete sums, together
  with the counterexample to the literal exponent typo in part 3 and both repaired forms.
* `Papers.arxiv_2106_07188.lemma_two_decay`, `Papers.arxiv_2106_07188.lemma_two_growth`:
  order-sharp bounds for exponentially weighted polynomial discrete convolutions.
* `Papers.arxiv_2106_07188.sum_lt_real_decay`,
  `Papers.arxiv_2106_07188.sum_lt_real_growth`,
  `Papers.arxiv_2106_07188.sum_lt_real_equal`:
  continuous-threshold generalizations over `s * γ' < t` used in the hyperbolic-cross bounds.

## Source correspondence

* Section 1, Lemma 1 (pp. 4–5, lines 237–321): `lemma_one_part_one`, `lemma_one_part_two`,
  `lemma_one_part_three_repaired`.
* Section 1, Lemma 2, relations `(8)`–`(9)` (pp. 5–6, lines 323–402): `lemma_two_decay`,
  `lemma_two_growth`.

## Formalization notes

* In Section 1, Lemma 1, part 3 (`arXiv:2106.07188v2`, line 252), the displayed sum writes
  `(l - s)^{-1}` instead of `(l - s)^{-\beta}` (used in the proof at line 312); see
  `not_lemma_one_part_three_literal` and `lemma_one_part_three_repaired`.
-/

public section

namespace Papers.arxiv_2106_07188

/-! ### Algebraic and Logarithmic Discrete Convolutions -/

/-- Two-sided power bounds on a positive closed interval `[a, b]`. -/
theorem rpow_bounds_of_Icc {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (p : ℝ) :
    min (a ^ p) (b ^ p) ≤ x ^ p ∧ x ^ p ≤ max (a ^ p) (b ^ p) := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hax hp),
      (Real.rpow_le_rpow hx.le hxb hp).trans (le_max_right _ _)⟩
  · have hnp : 0 ≤ -p := by linarith
    have h1 : b ^ p ≤ x ^ p := by
      rw [← neg_neg p, Real.rpow_neg hb.le, Real.rpow_neg hx.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxb hnp)
    have h2 : x ^ p ≤ a ^ p := by
      rw [← neg_neg p, Real.rpow_neg hx.le, Real.rpow_neg ha.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hax hnp)
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

private theorem sum_range_inv_bounds (N : ℕ) :
    Real.log (1 + (N : ℝ)) ≤ ∑ s ∈ Finset.range N, ((s : ℝ) + 1)⁻¹ ∧
      (∑ s ∈ Finset.range N, ((s : ℝ) + 1)⁻¹) ≤ 2 * Real.log (1 + (N : ℝ)) := by
  have htele : ∑ s ∈ Finset.range N, (Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1)) =
      Real.log (1 + (N : ℝ)) := by
    have h := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) N
    simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero, Nat.cast_add, Nat.cast_one] at h
    convert h using 2
    · ring_nf
    · ring_nf
  constructor
  · rw [← htele]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs2 hs1)
    rw [Real.log_div hs2.ne' hs1.ne'] at hlog
    have hsub : ((s : ℝ) + 2) / ((s : ℝ) + 1) - 1 = ((s : ℝ) + 1)⁻¹ := by
      rw [← one_div]
      field_simp
      ring
    linarith
  · have hhalf : ∀ s : ℕ, (1 / 2 : ℝ) * ((s : ℝ) + 1)⁻¹ ≤
        Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) := fun s ↦ by
      have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hs1 hs2)
      rw [Real.log_div hs1.ne' hs2.ne'] at hlog
      have hsub : ((s : ℝ) + 1) / ((s : ℝ) + 2) - 1 = -((s : ℝ) + 2)⁻¹ := by
        field_simp
        ring
      have hstep : ((s : ℝ) + 2)⁻¹ ≤ Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) := by
        linarith
      have h2 : (1 / 2 : ℝ) * ((s : ℝ) + 1)⁻¹ ≤ ((s : ℝ) + 2)⁻¹ := by
        rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) hs2]
        linarith
      exact h2.trans hstep
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.range N) ↦ hhalf s
    rw [← Finset.mul_sum, htele] at hsum
    linarith

private theorem sum_range_rpow_bounds {q : ℝ} (hq : 0 < q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ N : ℕ, 1 ≤ N →
      c₁ * ((N : ℝ) + 1) ^ q ≤ ∑ s ∈ Finset.range N, ((s : ℝ) + 1) ^ (q - 1) ∧
      (∑ s ∈ Finset.range N, ((s : ℝ) + 1) ^ (q - 1)) ≤ c₂ * ((N : ℝ) + 1) ^ q := by
  let p := q - 1
  let m₁ := min (1 : ℝ) ((2 : ℝ) ^ p)
  let m₂ := max (1 : ℝ) ((2 : ℝ) ^ p)
  have hm₁ : 0 < m₁ := lt_min zero_lt_one (by positivity)
  have hm₂ : 0 < m₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨((1 - (2 : ℝ) ^ (-q)) / q) / m₂, ?_, (1 / q) / m₁, by positivity, fun N hN ↦ ?_⟩
  · have h2q : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hnum : 0 < 1 - (2 : ℝ) ^ (-q) := sub_pos.mpr h2q
    positivity
  · have htele : ∑ s ∈ Finset.range N, ((((s : ℝ) + 2) ^ q - ((s : ℝ) + 1) ^ q) / q) =
        (((N : ℝ) + 1) ^ q - 1) / q := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      congr 1
      have h := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ q) N
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_add, Nat.cast_one] at h
      convert h using 2; ring_nf
    have hbd_each : ∀ s : ℕ,
        m₁ * ((s : ℝ) + 1) ^ p ≤ (((s : ℝ) + 2) ^ q - ((s : ℝ) + 1) ^ q) / q ∧
        (((s : ℝ) + 2) ^ q - ((s : ℝ) + 1) ^ q) / q ≤ m₂ * ((s : ℝ) + 1) ^ p := fun s ↦ by
      let f : ℝ → ℝ := fun x ↦ x ^ q / q
      let f' : ℝ → ℝ := fun x ↦ x ^ p
      have hab : (s : ℝ) + 1 < (s : ℝ) + 2 := by linarith
      have hderiv : ∀ x ∈ Set.Icc ((s : ℝ) + 1) ((s : ℝ) + 2), HasDerivAt f (f' x) x := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
        have hd := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hx0.ne')).div_const q
        convert hd using 1
        dsimp [f']
        rw [mul_div_cancel_left₀ _ hq.ne']
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
      have hslope' : ξ ^ p = (((s : ℝ) + 2) ^ q - ((s : ℝ) + 1) ^ q) / q := by
        have hsub1 : ((s : ℝ) + 2) - ((s : ℝ) + 1) = 1 := by ring
        dsimp [f, f'] at hslope
        rw [hsub1, div_one, ← sub_div] at hslope
        exact hslope
      have hs1 : 0 < (s : ℝ) + 1 := by positivity
      have hξ_hi : ξ ≤ 2 * ((s : ℝ) + 1) := by linarith [hξ.2]
      have hbds := rpow_bounds_of_Icc hs1 hξ.1.le hξ_hi p
      rw [Real.mul_rpow two_pos.le hs1.le] at hbds
      have hmin_eq : min (((s : ℝ) + 1) ^ p) ((2 : ℝ) ^ p * ((s : ℝ) + 1) ^ p) =
          m₁ * ((s : ℝ) + 1) ^ p := by
        have h1 : ((s : ℝ) + 1) ^ p = 1 * ((s : ℝ) + 1) ^ p := (one_mul _).symm
        nth_rw 1 [h1]
        rw [← min_mul_of_nonneg _ _ (by positivity)]
      have hmax_eq : max (((s : ℝ) + 1) ^ p) ((2 : ℝ) ^ p * ((s : ℝ) + 1) ^ p) =
          m₂ * ((s : ℝ) + 1) ^ p := by
        have h1 : ((s : ℝ) + 1) ^ p = 1 * ((s : ℝ) + 1) ^ p := (one_mul _).symm
        nth_rw 1 [h1]
        rw [← max_mul_of_nonneg _ _ (by positivity)]
      rw [hmin_eq, hmax_eq, hslope'] at hbds
      exact hbds
    constructor
    · have hsum_lo := Finset.sum_le_sum fun s (_ : s ∈ Finset.range N) ↦ (hbd_each s).2
      rw [htele, ← Finset.mul_sum] at hsum_lo
      have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hN
      have hhalf : (1 : ℝ) ≤ ((N : ℝ) + 1) / 2 := by linarith
      have hpow1 : (1 : ℝ) ≤ (((N : ℝ) + 1) / 2) ^ q := Real.one_le_rpow hhalf hq.le
      rw [Real.div_rpow (by positivity) two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le] at hpow1
      have hnum_lo : (1 - (2 : ℝ) ^ (-q)) * ((N : ℝ) + 1) ^ q ≤ ((N : ℝ) + 1) ^ q - 1 := by
        linarith
      have hdiv_lo : ((1 - (2 : ℝ) ^ (-q)) / q) * ((N : ℝ) + 1) ^ q ≤
          (((N : ℝ) + 1) ^ q - 1) / q := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hnum_lo hq.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hm₂, mul_comm _ m₂]
      calc (1 - (2 : ℝ) ^ (-q)) / q * ((N : ℝ) + 1) ^ q
          ≤ (((N : ℝ) + 1) ^ q - 1) / q := hdiv_lo
        _ ≤ m₂ * ∑ s ∈ Finset.range N, ((s : ℝ) + 1) ^ p := hsum_lo
    · have hsum_hi := Finset.sum_le_sum fun s (_ : s ∈ Finset.range N) ↦ (hbd_each s).1
      rw [htele, ← Finset.mul_sum] at hsum_hi
      have hdiv_hi : (((N : ℝ) + 1) ^ q - 1) / q ≤ (1 / q) * ((N : ℝ) + 1) ^ q := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hm₁, mul_comm _ m₁]
      exact hsum_hi.trans hdiv_hi

/-- Order-sharp two-sided estimate for the discrete algebraic convolution
$\sum_{0 \le s < l} (s + 1)^{-\alpha} (l - s)^{-\beta}$ when $1 - \alpha > 0$ and
$1 - \beta > 0$. -/
theorem lemma_one_part_one {α β : ℝ} (hα : 1 - α > 0) (hβ : 1 - β > 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ, 1 ≤ l →
      c₁ * ((l : ℝ) + 1) ^ (1 - (α + β)) ≤
        (∑ s ∈ Finset.range l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β)) ∧
      (∑ s ∈ Finset.range l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β)) ≤
        c₂ * ((l : ℝ) + 1) ^ (1 - (α + β)) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, hsumα⟩ := sum_range_rpow_bounds hα
  obtain ⟨b₁, hb₁, b₂, hb₂, hsumβ⟩ := sum_range_rpow_bounds hβ
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  let kβ_lo := min ((1 / 4 : ℝ) ^ (-β)) (1 ^ (-β))
  let kβ_hi := max ((1 / 4 : ℝ) ^ (-β)) (1 ^ (-β))
  let kα_hi := max ((1 / 4 : ℝ) ^ (-α)) (1 ^ (-α))
  have hkβ_lo : 0 < kβ_lo := lt_min (by positivity) (by positivity)
  have hkβ_hi : 0 < kβ_hi := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hkα_hi : 0 < kα_hi := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2α : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 - α) := by positivity
  refine ⟨kβ_lo * a₁ * (1 / 2 : ℝ) ^ (1 - α), by positivity,
    kβ_hi * a₂ + kα_hi * b₂, by positivity, fun l hl ↦ ?_⟩
  let m := (l + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hml : m ≤ l := by omega
  have hexp_α : 1 - α - 1 = -α := by ring
  have hexp_β : 1 - β - 1 = -β := by ring
  have hexp_tot : -β + (1 - α) = 1 - (α + β) := by ring
  have hfirst_term : ∀ s ∈ Finset.range m,
      kβ_lo * ((l : ℝ) + 1) ^ (-β) ≤ ((l : ℝ) - s) ^ (-β) ∧
      ((l : ℝ) - s) ^ (-β) ≤ kβ_hi * ((l : ℝ) + 1) ^ (-β) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have h2s : 2 * s ≤ l := by omega
    have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have hlo : (1 / 4 : ℝ) * ((l : ℝ) + 1) ≤ (l : ℝ) - s := by
      have hcast : 2 * (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast h2s
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have hhi : (l : ℝ) - s ≤ 1 * ((l : ℝ) + 1) := by linarith
    have hbds := rpow_bounds_of_Icc (by positivity) hlo hhi (-β)
    rw [Real.mul_rpow (by positivity) hl_pos.le, Real.mul_rpow zero_le_one hl_pos.le,
       ← min_mul_of_nonneg _ _ (by positivity), ← max_mul_of_nonneg _ _ (by positivity)] at hbds
    exact hbds
  constructor
  · have hsub : ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) ≤
        ∑ s ∈ Finset.range l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hml) fun i _ _ ↦ by
        have hi : i < l := by grind
        have hli : 0 ≤ (l : ℝ) - i := by
          have : (i : ℝ) ≤ (l : ℝ) := by exact_mod_cast hi.le
          linarith
        positivity
    have hlo_m : kβ_lo * ((l : ℝ) + 1) ^ (-β) *
          (∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α)) ≤
        ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have h1 := (hfirst_term s hs).1
      calc kβ_lo * ((l : ℝ) + 1) ^ (-β) * ((s : ℝ) + 1) ^ (-α)
          = ((s : ℝ) + 1) ^ (-α) * (kβ_lo * ((l : ℝ) + 1) ^ (-β)) := by ring
        _ ≤ ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) := by gcongr
    have hm_sum := (hsumα m hm1).1
    rw [hexp_α] at hm_sum
    have hm_ge : (1 / 2 : ℝ) * ((l : ℝ) + 1) ≤ (m : ℝ) + 1 := by
      have h2m : l ≤ 2 * m := by omega
      have hcast : (l : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
      linarith
    have hm_pow : (1 / 2 : ℝ) ^ (1 - α) * ((l : ℝ) + 1) ^ (1 - α) ≤ ((m : ℝ) + 1) ^ (1 - α) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hm_ge hα.le
    calc kβ_lo * a₁ * (1 / 2 : ℝ) ^ (1 - α) * ((l : ℝ) + 1) ^ (1 - (α + β))
        = kβ_lo * ((l : ℝ) + 1) ^ (-β) *
            (a₁ * ((1 / 2 : ℝ) ^ (1 - α) * ((l : ℝ) + 1) ^ (1 - α))) := by
          rw [← hexp_tot, Real.rpow_add (by positivity)]
          ring
      _ ≤ kβ_lo * ((l : ℝ) + 1) ^ (-β) * (a₁ * ((m : ℝ) + 1) ^ (1 - α)) := by gcongr
      _ ≤ kβ_lo * ((l : ℝ) + 1) ^ (-β) * ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) := by gcongr
      _ ≤ ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) := hlo_m
      _ ≤ ∑ s ∈ Finset.range l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) := hsub
  · rw [← Finset.sum_range_add_sum_Ico _ hml]
    have hhi_1 : ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) ≤
        kβ_hi * a₂ * ((l : ℝ) + 1) ^ (1 - (α + β)) := by
      have h1 : ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) ≤
          kβ_hi * ((l : ℝ) + 1) ^ (-β) * ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        calc ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β)
            ≤ ((s : ℝ) + 1) ^ (-α) * (kβ_hi * ((l : ℝ) + 1) ^ (-β)) := by
              gcongr; exact (hfirst_term s hs).2
          _ = kβ_hi * ((l : ℝ) + 1) ^ (-β) * ((s : ℝ) + 1) ^ (-α) := by ring
      have hm_sum := (hsumα m hm1).2
      rw [hexp_α] at hm_sum
      have hm_le : ((m : ℝ) + 1) ^ (1 - α) ≤ ((l : ℝ) + 1) ^ (1 - α) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hα.le
        exact_mod_cast Nat.succ_le_succ hml
      calc ∑ s ∈ Finset.range m, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β)
          ≤ kβ_hi * ((l : ℝ) + 1) ^ (-β) * (a₂ * ((m : ℝ) + 1) ^ (1 - α)) :=
            h1.trans (by gcongr)
        _ ≤ kβ_hi * ((l : ℝ) + 1) ^ (-β) * (a₂ * ((l : ℝ) + 1) ^ (1 - α)) := by gcongr
        _ = kβ_hi * a₂ * ((l : ℝ) + 1) ^ (1 - (α + β)) := by
            rw [← hexp_tot, Real.rpow_add (by positivity)]
            ring
    have hhi_2 : ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) ≤
        kα_hi * b₂ * ((l : ℝ) + 1) ^ (1 - (α + β)) := by
      rcases eq_or_lt_of_le hml with hmeq | hmlt
      · rw [hmeq, Finset.Ico_self, Finset.sum_empty]
        positivity
      · have hlm1 : 1 ≤ l - m := Nat.sub_pos_of_lt hmlt
        have hsecond_term : ∀ s ∈ Finset.Ico m l,
            ((s : ℝ) + 1) ^ (-α) ≤ kα_hi * ((l : ℝ) + 1) ^ (-α) := by
          intro s hs
          rw [Finset.mem_Ico] at hs
          have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
          have hlo : (1 / 4 : ℝ) * ((l : ℝ) + 1) ≤ (s : ℝ) + 1 := by
            have h2m : l ≤ 2 * m := by omega
            have hcast1 : (l : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
            have hcast2 : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
            linarith
          have hhi : (s : ℝ) + 1 ≤ 1 * ((l : ℝ) + 1) := by
            have hcast : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs.2.le
            linarith
          have hbds := (rpow_bounds_of_Icc (by positivity) hlo hhi (-α)).2
          rw [Real.mul_rpow (by positivity) hl_pos.le, Real.mul_rpow zero_le_one hl_pos.le,
            ← max_mul_of_nonneg _ _ (by positivity)] at hbds
          exact hbds
        have h1 : ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β) ≤
            kα_hi * ((l : ℝ) + 1) ^ (-α) * ∑ s ∈ Finset.Ico m l, ((l : ℝ) - s) ^ (-β) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs
          have hls : 0 ≤ (l : ℝ) - s := by
            have : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs.2.le
            linarith
          exact mul_le_mul_of_nonneg_right (hsecond_term s (Finset.mem_Ico.mpr hs)) (by positivity)
        have hreflect : ∑ s ∈ Finset.Ico m l, ((l : ℝ) - s) ^ (-β) =
            ∑ k ∈ Finset.range (l - m), ((k : ℝ) + 1) ^ (-β) := by
          have hbij : ∀ s ∈ Finset.Ico m l, l - 1 - s ∈ Finset.range (l - m) := by
            intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
          refine Finset.sum_bij (fun s _ ↦ l - 1 - s) hbij ?_ ?_ ?_
          · intro s₁ hs₁ s₂ hs₂ heq
            rw [Finset.mem_Ico] at hs₁ hs₂
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨l - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs
            rw [Finset.mem_Ico] at hs
            have hle1 : s ≤ l - 1 := by omega
            have hle2 : 1 ≤ l := by omega
            rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
            congr 1
            ring
        have hlm_sum := (hsumβ (l - m) hlm1).2
        rw [hexp_β] at hlm_sum
        have hlm_le : (((l - m : ℕ) : ℝ) + 1) ^ (1 - β) ≤ ((l : ℝ) + 1) ^ (1 - β) := by
          refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
          exact_mod_cast Nat.succ_le_succ (Nat.sub_le l m)
        have hexp_tot' : -α + (1 - β) = 1 - (α + β) := by ring
        calc ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1) ^ (-α) * ((l : ℝ) - s) ^ (-β)
            ≤ kα_hi * ((l : ℝ) + 1) ^ (-α) * (b₂ * (((l - m : ℕ) : ℝ) + 1) ^ (1 - β)) := by
              rw [hreflect] at h1
              exact h1.trans (by gcongr)
          _ ≤ kα_hi * ((l : ℝ) + 1) ^ (-α) * (b₂ * ((l : ℝ) + 1) ^ (1 - β)) := by gcongr
          _ = kα_hi * b₂ * ((l : ℝ) + 1) ^ (1 - (α + β)) := by
              rw [← hexp_tot', Real.rpow_add (by positivity)]
              ring
    linarith

/-- Order-sharp two-sided estimate for the critical discrete convolution
$\sum_{0 \le s < l} (s + 1)^{-1} (l - s)^{-1} \asymp l^{-1} \log(1 + l)$. -/
theorem lemma_one_part_two :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ, 1 ≤ l →
      c₁ * ((l : ℝ)⁻¹ * Real.log (1 + l)) ≤
        (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s)⁻¹) ∧
      (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s)⁻¹) ≤
        c₂ * ((l : ℝ)⁻¹ * Real.log (1 + l)) := by
  refine ⟨1, zero_lt_one, 4, by positivity, fun l hl ↦ ?_⟩
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hpf : ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s)⁻¹ =
      2 * ((l : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ := by
    have hterm : ∀ s ∈ Finset.range l,
        ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s)⁻¹ =
          ((l : ℝ) + 1)⁻¹ * (((s : ℝ) + 1)⁻¹ + ((l : ℝ) - s)⁻¹) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
      have hls : (l : ℝ) - s ≠ 0 := by
        have : (s : ℝ) < (l : ℝ) := by exact_mod_cast hs
        linarith
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hrefl : ∑ s ∈ Finset.range l, ((l : ℝ) - s)⁻¹ =
        ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hle1 : s ≤ l - 1 := by omega
      rw [Nat.cast_sub hle1, Nat.cast_sub hl]
      ring_nf
    rw [hrefl]
    ring
  rw [hpf]
  have hharm := sum_range_inv_bounds l
  have hlog_nonneg : 0 ≤ Real.log (1 + (l : ℝ)) := Real.log_nonneg (by linarith)
  constructor
  · have hl_inv : (1 / 2 : ℝ) * (l : ℝ)⁻¹ ≤ ((l : ℝ) + 1)⁻¹ := by
      have hl1 : (l : ℝ) + 1 ≤ 2 * (l : ℝ) := by
        have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        linarith
      rw [one_div, ← mul_inv]
      exact inv_anti₀ hl1_pos hl1
    calc 1 * ((l : ℝ)⁻¹ * Real.log (1 + (l : ℝ)))
        = 2 * ((1 / 2 : ℝ) * (l : ℝ)⁻¹) * Real.log (1 + (l : ℝ)) := by ring
      _ ≤ 2 * ((l : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ := by
          gcongr
          exact hharm.1
  · have hl_inv : ((l : ℝ) + 1)⁻¹ ≤ (l : ℝ)⁻¹ := inv_anti₀ hl_pos (by linarith)
    calc 2 * ((l : ℝ) + 1)⁻¹ * ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹
        ≤ 2 * (l : ℝ)⁻¹ * (2 * Real.log (1 + (l : ℝ))) := by
          gcongr
          exact hharm.2
      _ = 4 * ((l : ℝ)⁻¹ * Real.log (1 + (l : ℝ))) := by ring

/-- Counterexample to the literal display $\sum_{0 < s < l} s^{-1}(l - s)^{-1} \asymp
l^{-\beta}\log(1 + l)$ for $0 < \beta < 1$: the literal left-hand side is $O(l^{-1}\log(1 + l))$
and cannot be bounded below by any positive multiple of $l^{-\beta}\log(1 + l)$. -/
theorem not_lemma_one_part_three_literal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ∃ c₁ > 0, ∀ l : ℕ, 2 ≤ l →
      c₁ * ((l : ℝ) ^ (-β) * Real.log (1 + l)) ≤
        ∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ * ((l : ℝ) - s)⁻¹ := by
  rintro ⟨c₁, hc₁, hlow⟩
  have hup : ∀ l : ℕ, 2 ≤ l →
      ∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ * ((l : ℝ) - s)⁻¹ ≤
        4 * (l : ℝ)⁻¹ * Real.log (1 + l) := by
    intro l hl
    have hl_pos : (0 : ℝ) < l := by positivity
    have hpf : ∀ s ∈ Finset.Ioo 0 l,
        (s : ℝ)⁻¹ * ((l : ℝ) - s)⁻¹ = (l : ℝ)⁻¹ * ((s : ℝ)⁻¹ + ((l : ℝ) - s)⁻¹) := by
      intro s hs
      rw [Finset.mem_Ioo] at hs
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
      have hls : (l : ℝ) - s ≠ 0 := by
        have : (s : ℝ) < (l : ℝ) := by exact_mod_cast hs.2
        linarith
      field_simp
      ring
    rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ =
        ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹ := by
      refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ioo] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ioo] at hs₁ hs₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Ioo] at hs
        rw [Nat.cast_sub hs.1, Nat.cast_one, sub_add_cancel]
    have h2 : ∑ s ∈ Finset.Ioo 0 l, ((l : ℝ) - s)⁻¹ =
        ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹ := by
      refine Finset.sum_bij (fun s _ ↦ l - 1 - s) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_Ioo] at hs; rw [Finset.mem_range]; omega
      · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ioo] at hs₁ hs₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨l - 1 - k, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s hs; rw [Finset.mem_Ioo] at hs
        have hle1 : s ≤ l - 1 := by omega
        have hle2 : 1 ≤ l := by omega
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
        ring_nf
    rw [h1, h2]
    have hharm := (sum_range_inv_bounds (l - 1)).2
    have hl_sub : 1 + ((l - 1 : ℕ) : ℝ) = (l : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one, add_sub_cancel]
    rw [hl_sub] at hharm
    have hlog_mono : Real.log (l : ℝ) ≤ Real.log (1 + (l : ℝ)) :=
      Real.log_le_log hl_pos (by linarith)
    calc (l : ℝ)⁻¹ * ((∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹) +
            ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹)
        ≤ (l : ℝ)⁻¹ * (2 * Real.log (l : ℝ) + 2 * Real.log (l : ℝ)) := by gcongr
      _ ≤ (l : ℝ)⁻¹ * (2 * Real.log (1 + (l : ℝ)) + 2 * Real.log (1 + (l : ℝ))) := by gcongr
      _ = 4 * (l : ℝ)⁻¹ * Real.log (1 + (l : ℝ)) := by ring
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let L : ℕ := max 2 ⌈(5 / c₁) ^ (1 / (1 - β))⌉₊
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (1 + (L : ℝ)) := Real.log_pos (by linarith)
  have hineq := (hlow L hL2).trans (hup L hL2)
  have hcancel : c₁ * (L : ℝ) ^ (-β) ≤ 4 * (L : ℝ)⁻¹ := by
    nlinarith
  have hmul : c₁ * (L : ℝ) ^ (1 - β) ≤ 4 := by
    have hprod : (L : ℝ) ^ (-β) * (L : ℝ) = (L : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add_one hL_pos.ne']
      ring_nf
    calc c₁ * (L : ℝ) ^ (1 - β)
        = (c₁ * (L : ℝ) ^ (-β)) * (L : ℝ) := by rw [← hprod]; ring
      _ ≤ (4 * (L : ℝ)⁻¹) * (L : ℝ) := by gcongr
      _ = 4 := by field_simp
  have hL_ge : (5 / c₁) ^ (1 / (1 - β)) ≤ (L : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have h5 : 5 / c₁ ≤ (L : ℝ) ^ (1 - β) := by
    calc 5 / c₁ = ((5 / c₁) ^ (1 / (1 - β))) ^ (1 - β) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1β.ne', Real.rpow_one]
      _ ≤ (L : ℝ) ^ (1 - β) := Real.rpow_le_rpow (by positivity) hL_ge h1β.le
  have h5' : 5 ≤ c₁ * (L : ℝ) ^ (1 - β) := by
    rwa [div_le_iff₀' hc₁] at h5
  linarith [hmul, h5', hβ0]

private theorem lemma_one_part_three_range_aux {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ, 1 ≤ l →
      c₁ * ((l : ℝ) ^ (-β) * Real.log (1 + l)) ≤
        (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)) ∧
      (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)) ≤
        c₂ * ((l : ℝ) ^ (-β) * Real.log (1 + l)) := by
  have h1β : 1 - β > 0 := sub_pos.mpr hβ1
  obtain ⟨_, _, b₂, hb₂, hsumβ⟩ := sum_range_rpow_bounds h1β
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1, zero_lt_one,
    (2 : ℝ) ^ (β + 1) + 2 * b₂ * (2 : ℝ) ^ (1 - β) / Real.log 2, by positivity, fun l hl ↦ ?_⟩
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hlog_ge2 : Real.log 2 ≤ Real.log (1 + (l : ℝ)) := by
    refine Real.log_le_log two_pos ?_
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + (l : ℝ)) := hlog2.le.trans hlog_ge2
  constructor
  · have hlo : ∀ s ∈ Finset.range l,
        ((s : ℝ) + 1)⁻¹ * (l : ℝ) ^ (-β) ≤ ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hls : 0 < (l : ℝ) - s := by
        have : (s : ℝ) < (l : ℝ) := by exact_mod_cast hs
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hls (by linarith : (l : ℝ) - s ≤ l) (by linarith : -β ≤ 0))
        (by positivity)
    calc 1 * ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ)))
        ≤ (l : ℝ) ^ (-β) * ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ := by
          rw [one_mul]
          gcongr
          exact (sum_range_inv_bounds l).1
      _ = ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * (l : ℝ) ^ (-β) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) :=
          Finset.sum_le_sum hlo
  · let m := (l + 1) / 2
    have hml : m ≤ l := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hml]
    have hpart1 : ∑ s ∈ Finset.range m, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) ≤
        (2 : ℝ) ^ (β + 1) * ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ))) := by
      have hterm : ∀ s ∈ Finset.range m,
          ((l : ℝ) - s) ^ (-β) ≤ (2 : ℝ) ^ β * (l : ℝ) ^ (-β) := by
        intro s hs
        rw [Finset.mem_range] at hs
        have h2s : 2 * s ≤ l := by omega
        have hcast : (l : ℝ) / 2 ≤ (l : ℝ) - s := by
          have : 2 * (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast h2s
          linarith
        calc ((l : ℝ) - s) ^ (-β)
            ≤ ((l : ℝ) / 2) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hcast (by linarith : -β ≤ 0)
          _ = (2 : ℝ) ^ β * (l : ℝ) ^ (-β) := by
              rw [Real.div_rpow hl_pos.le two_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg two_pos.le, neg_neg, mul_comm]
      have h1 : ∑ s ∈ Finset.range m, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) ≤
          ((2 : ℝ) ^ β * (l : ℝ) ^ (-β)) * ∑ s ∈ Finset.range m, ((s : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        calc ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)
            ≤ ((s : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ β * (l : ℝ) ^ (-β)) := by
              gcongr; exact hterm s hs
          _ = ((2 : ℝ) ^ β * (l : ℝ) ^ (-β)) * ((s : ℝ) + 1)⁻¹ := by ring
      have hm_log : ∑ s ∈ Finset.range m, ((s : ℝ) + 1)⁻¹ ≤ 2 * Real.log (1 + (l : ℝ)) := by
        refine (sum_range_inv_bounds m).2.trans ?_
        gcongr
      calc ∑ s ∈ Finset.range m, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)
          ≤ ((2 : ℝ) ^ β * (l : ℝ) ^ (-β)) * (2 * Real.log (1 + (l : ℝ))) :=
            h1.trans (by gcongr)
        _ = (2 : ℝ) ^ (β + 1) * ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ))) := by
            rw [Real.rpow_add_one two_pos.ne']
            ring_nf
    have hpart2 : ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) ≤
        (2 * b₂ * (2 : ℝ) ^ (1 - β) / Real.log 2) *
          ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ))) := by
      rcases eq_or_lt_of_le hml with hmeq | hmlt
      · rw [hmeq, Finset.Ico_self, Finset.sum_empty]
        positivity
      · have hlm1 : 1 ≤ l - m := Nat.sub_pos_of_lt hmlt
        have hs_inv : ∀ s ∈ Finset.Ico m l, ((s : ℝ) + 1)⁻¹ ≤ 2 * (l : ℝ)⁻¹ := by
          intro s hs
          rw [Finset.mem_Ico] at hs
          have h2m : l ≤ 2 * m := by omega
          have hcast : (l : ℝ) / 2 ≤ (s : ℝ) + 1 := by
            have h1 : (l : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
            have h2 : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
            linarith
          calc ((s : ℝ) + 1)⁻¹ ≤ ((l : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hcast
            _ = 2 * (l : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        have h1 : ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β) ≤
            (2 * (l : ℝ)⁻¹) * ∑ s ∈ Finset.Ico m l, ((l : ℝ) - s) ^ (-β) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs' := Finset.mem_Ico.mp hs
          have hls : 0 ≤ (l : ℝ) - s := by
            have : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs'.2.le
            linarith
          exact mul_le_mul_of_nonneg_right (hs_inv s hs) (by positivity)
        have hreflect : ∑ s ∈ Finset.Ico m l, ((l : ℝ) - s) ^ (-β) =
            ∑ k ∈ Finset.range (l - m), ((k : ℝ) + 1) ^ (1 - β - 1) := by
          refine Finset.sum_bij (fun s _ ↦ l - 1 - s) ?_ ?_ ?_ ?_
          · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
          · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨l - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs; rw [Finset.mem_Ico] at hs
            have hle1 : s ≤ l - 1 := by omega
            rw [Nat.cast_sub hle1, Nat.cast_sub hl]
            congr 1 <;> ring
        have hlm_sum := (hsumβ (l - m) hlm1).2
        have hlm_le : (((l - m : ℕ) : ℝ) + 1) ^ (1 - β) ≤ (2 * (l : ℝ)) ^ (1 - β) := by
          refine Real.rpow_le_rpow (by positivity) ?_ h1β.le
          have hsub_le : ((l - m : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l m
          have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
          linarith
        have hpow_comb : (l : ℝ)⁻¹ * (2 * (l : ℝ)) ^ (1 - β) =
            (2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (-β) := by
          rw [Real.mul_rpow two_pos.le hl_pos.le, mul_left_comm, ← Real.rpow_neg_one,
            ← Real.rpow_add hl_pos]
          ring_nf
        have hlog_ge : 1 ≤ Real.log (1 + (l : ℝ)) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge2
        calc ∑ s ∈ Finset.Ico m l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)
            ≤ (2 * (l : ℝ)⁻¹) * (b₂ * (((l - m : ℕ) : ℝ) + 1) ^ (1 - β)) := by
              rw [hreflect] at h1
              exact h1.trans (by gcongr)
          _ ≤ (2 * (l : ℝ)⁻¹) * (b₂ * (2 * (l : ℝ)) ^ (1 - β)) := by gcongr
          _ = 2 * b₂ * (2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (-β) * 1 := by
              calc (2 * (l : ℝ)⁻¹) * (b₂ * (2 * (l : ℝ)) ^ (1 - β))
                  = 2 * b₂ * ((l : ℝ)⁻¹ * (2 * (l : ℝ)) ^ (1 - β)) := by ring
                _ = 2 * b₂ * ((2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (-β)) := by rw [hpow_comb]
                _ = 2 * b₂ * (2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (-β) * 1 := by ring
          _ ≤ 2 * b₂ * (2 : ℝ) ^ (1 - β) * (l : ℝ) ^ (-β) *
                (Real.log (1 + (l : ℝ)) / Real.log 2) := by gcongr
          _ = (2 * b₂ * (2 : ℝ) ^ (1 - β) / Real.log 2) *
                ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ))) := by ring
    linarith

/-- Both repaired forms of the logarithmic-algebraic discrete convolution for $0 < \beta < 1$:
over `0 < s < l` for `2 ≤ l` and over `0 ≤ s < l` with `(s + 1)⁻¹` for `1 ≤ l`. -/
theorem lemma_one_part_three_repaired {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ, 2 ≤ l →
      c₁ * ((l : ℝ) ^ (-β) * Real.log (1 + l)) ≤
        (∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ * ((l : ℝ) - s) ^ (-β)) ∧
      (∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ * ((l : ℝ) - s) ^ (-β)) ≤
        c₂ * ((l : ℝ) ^ (-β) * Real.log (1 + l))) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ, 1 ≤ l →
      c₁ * ((l : ℝ) ^ (-β) * Real.log (1 + l)) ≤
        (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)) ∧
      (∑ s ∈ Finset.range l, ((s : ℝ) + 1)⁻¹ * ((l : ℝ) - s) ^ (-β)) ≤
        c₂ * ((l : ℝ) ^ (-β) * Real.log (1 + l))) := by
  refine ⟨?_, lemma_one_part_three_range_aux hβ0 hβ1⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hrng⟩ := lemma_one_part_three_range_aux hβ0 hβ1
  refine ⟨c₁ / 2, by positivity, c₂ * (2 : ℝ) ^ β, by positivity, fun l hl ↦ ?_⟩
  have hm1 : 1 ≤ l - 1 := by omega
  have hshift : ∑ s ∈ Finset.Ioo 0 l, (s : ℝ)⁻¹ * ((l : ℝ) - s) ^ (-β) =
      ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹ * (((l - 1 : ℕ) : ℝ) - k) ^ (-β) := by
    refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ioo] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ioo] at hs₁ hs₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; rw [Finset.mem_Ioo] at hs
      rw [Nat.cast_sub hs.1, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      congr 2 <;> ring
  rw [hshift]
  have hbds := hrng (l - 1) hm1
  have hm_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hm_le_l : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
  constructor
  · have hpow_lo : (l : ℝ) ^ (-β) ≤ ((l - 1 : ℕ) : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le_l (by linarith)
    have hlog_lo : (1 / 2 : ℝ) * Real.log (1 + (l : ℝ)) ≤
        Real.log (1 + ((l - 1 : ℕ) : ℝ)) := by
      have hsq : 1 + (l : ℝ) ≤ (1 + ((l - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith
      have hlog_sq := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
      linarith
    have hlog_l_nonneg : 0 ≤ Real.log (1 + (l : ℝ)) := Real.log_nonneg (by linarith)
    calc c₁ / 2 * ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ)))
        = c₁ * ((l : ℝ) ^ (-β) * ((1 / 2 : ℝ) * Real.log (1 + (l : ℝ)))) := by ring
      _ ≤ c₁ * (((l - 1 : ℕ) : ℝ) ^ (-β) * Real.log (1 + ((l - 1 : ℕ) : ℝ))) := by gcongr
      _ ≤ ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹ * (((l - 1 : ℕ) : ℝ) - k) ^ (-β) :=
          hbds.1
  · have hpow_hi : ((l - 1 : ℕ) : ℝ) ^ (-β) ≤ (2 : ℝ) ^ β * (l : ℝ) ^ (-β) := by
      have h1 : ((l : ℝ) / 2) ≤ ((l - 1 : ℕ) : ℝ) := by
        have : l ≤ 2 * (l - 1) := by omega
        have hcast : (l : ℝ) ≤ 2 * ((l - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc ((l - 1 : ℕ) : ℝ) ^ (-β)
          ≤ ((l : ℝ) / 2) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        _ = (2 : ℝ) ^ β * (l : ℝ) ^ (-β) := by
            rw [Real.div_rpow hl_pos.le two_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg two_pos.le, neg_neg, mul_comm]
    have hlog_hi : Real.log (1 + ((l - 1 : ℕ) : ℝ)) ≤ Real.log (1 + (l : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nonneg : 0 ≤ Real.log (1 + ((l - 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith)
    calc ∑ k ∈ Finset.range (l - 1), ((k : ℝ) + 1)⁻¹ * (((l - 1 : ℕ) : ℝ) - k) ^ (-β)
        ≤ c₂ * (((l - 1 : ℕ) : ℝ) ^ (-β) * Real.log (1 + ((l - 1 : ℕ) : ℝ))) := hbds.2
      _ ≤ c₂ * (((2 : ℝ) ^ β * (l : ℝ) ^ (-β)) * Real.log (1 + (l : ℝ))) := by gcongr
      _ = c₂ * (2 : ℝ) ^ β * ((l : ℝ) ^ (-β) * Real.log (1 + (l : ℝ))) := by ring

/-! ### Exponentially Weighted Polynomial Discrete Convolutions -/

private theorem sub_add_one_rpow_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (p : ℝ) :
    (x - y + 1) ^ p ≤ (x + 1) ^ p * (y + 1) ^ |p| := by
  have hxy : 0 < x - y + 1 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 1 ≤ y + 1 := by linarith
  rcases le_or_gt 0 p with hp | hp
  · calc (x - y + 1) ^ p
        ≤ (x + 1) ^ p * 1 := by
          rw [mul_one]
          exact Real.rpow_le_rpow hxy.le (by linarith) hp
      _ ≤ (x + 1) ^ p * (y + 1) ^ |p| := by
          gcongr
          exact Real.one_le_rpow hy1 (abs_nonneg p)
  · have habs : |p| = -p := abs_of_neg hp
    have hprod : x + 1 ≤ (x - y + 1) * (y + 1) := by nlinarith
    have hinv : (x - y + 1)⁻¹ ≤ (x + 1)⁻¹ * (y + 1) := by
      have hdiv : 1 ≤ (x - y + 1) * ((y + 1) / (x + 1)) := by
        rw [← mul_div_assoc, one_le_div hx1]
        exact hprod
      rw [inv_le_iff_one_le_mul₀ hxy]
      calc 1 ≤ (x - y + 1) * ((y + 1) / (x + 1)) := hdiv
        _ = (x + 1)⁻¹ * (y + 1) * (x - y + 1) := by ring
    have hpow := Real.rpow_le_rpow (by positivity) hinv (abs_nonneg p)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    rw [← neg_neg p, Real.rpow_neg hxy.le, ← Real.inv_rpow hxy.le,
      Real.rpow_neg hx1.le, ← Real.inv_rpow hx1.le, ← habs, habs]
    simpa [← habs] using hpow

/-- Summability of exponentially decaying polynomial sequences `2^{-s δ} (s + 1)^q` for `δ > 0`. -/
theorem summable_two_rpow_neg_mul_rpow {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    Summable (fun s : ℕ ↦ (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q) := by
  let N : ℕ := ⌈max q 0⌉₊
  let c : ℝ := δ * Real.log 2 / 2
  have hc : 0 < c := by
    have := Real.log_pos one_lt_two
    positivity
  let r : ℝ := (2 : ℝ) ^ (-(δ / 2))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom : Summable (fun s : ℕ ↦ ((N.factorial : ℝ) / c ^ N * Real.exp c) * r ^ s) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) hgeom
  have hs1 : 1 ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hqN : q ≤ (N : ℝ) := (le_max_left q 0).trans (Nat.le_ceil _)
  have hpowN : ((s : ℝ) + 1) ^ q ≤ ((s : ℝ) + 1) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs1 hqN
  have hexp_bound := Real.pow_div_factorial_le_exp (x := c * ((s : ℝ) + 1)) (by positivity) N
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)] at hexp_bound
  have hsN : ((s : ℝ) + 1) ^ N ≤
      ((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ ((s : ℝ) * (δ / 2)) := by
    have h1 : ((s : ℝ) + 1) ^ N ≤ Real.exp (c * ((s : ℝ) + 1)) * (N.factorial : ℝ) / c ^ N := by
      rwa [le_div_iff₀' (by positivity : 0 < c ^ N)]
    have hexp_split : Real.exp (c * ((s : ℝ) + 1)) =
        Real.exp c * (2 : ℝ) ^ ((s : ℝ) * (δ / 2)) := by
      have hcs : c * (s : ℝ) = Real.log 2 * ((s : ℝ) * (δ / 2)) := by
        dsimp [c]; ring
      rw [mul_add, mul_one, add_comm (c * (s : ℝ)) c, Real.exp_add, hcs,
        Real.rpow_def_of_pos two_pos]
    rw [hexp_split] at h1
    calc ((s : ℝ) + 1) ^ N
        ≤ Real.exp c * (2 : ℝ) ^ ((s : ℝ) * (δ / 2)) * (N.factorial : ℝ) / c ^ N := h1
      _ = ((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ ((s : ℝ) * (δ / 2)) := by ring
  have hrs : (2 : ℝ) ^ (-(s : ℝ) * δ) * (2 : ℝ) ^ ((s : ℝ) * (δ / 2)) = r ^ s := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast r s, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  calc (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q
      ≤ (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ N := by gcongr
    _ ≤ (2 : ℝ) ^ (-(s : ℝ) * δ) *
          (((N.factorial : ℝ) / c ^ N * Real.exp c) * (2 : ℝ) ^ ((s : ℝ) * (δ / 2))) := by gcongr
    _ = ((N.factorial : ℝ) / c ^ N * Real.exp c) *
          ((2 : ℝ) ^ (-(s : ℝ) * δ) * (2 : ℝ) ^ ((s : ℝ) * (δ / 2))) := by ring
    _ = ((N.factorial : ℝ) / c ^ N * Real.exp c) * r ^ s := by rw [hrs]

/-- Order-sharp two-sided estimate for the decaying exponentially weighted polynomial convolution
$\sum_{s=0}^n 2^{-s\beta\theta}(s + 1)^{\lambda_2\theta}(n - s + 1)^{\lambda_1\theta} \asymp
(n + 1)^{\lambda_1\theta}$. -/
theorem lemma_two_decay {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (lam₁ lam₂ : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (lam₁ * θ) ≤
        (∑ s ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
            ((n : ℝ) - s + 1) ^ (lam₁ * θ)) ∧
      (∑ s ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
          ((n : ℝ) - s + 1) ^ (lam₁ * θ)) ≤
        c₂ * ((n : ℝ) + 1) ^ (lam₁ * θ) := by
  have hβθ : 0 < β * θ := mul_pos hβ hθ
  have hsum := summable_two_rpow_neg_mul_rpow hβθ (lam₂ * θ + |lam₁ * θ|)
  let S := ∑' s : ℕ, (2 : ℝ) ^ (-(s : ℝ) * (β * θ)) * ((s : ℝ) + 1) ^ (lam₂ * θ + |lam₁ * θ|)
  have hS_pos : 0 < S := by
    have h0 := hsum.le_tsum 0 fun k _ ↦ by positivity
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, zero_add, Real.one_rpow,
      mul_one] at h0
    linarith
  refine ⟨1, zero_lt_one, S, hS_pos, fun n ↦ ?_⟩
  constructor
  · have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    have h0 := Finset.single_le_sum (f := fun s : ℕ ↦
      (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) * ((n : ℝ) - s + 1) ^ (lam₁ * θ))
      (fun s hs ↦ by
        rw [Finset.mem_range] at hs
        have hns : 0 < (n : ℝ) - s + 1 := by
          have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hs
          linarith
        positivity) hmem
    simpa using h0
  · have hterm : ∀ s ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
          ((n : ℝ) - s + 1) ^ (lam₁ * θ) ≤
        ((2 : ℝ) ^ (-(s : ℝ) * (β * θ)) * ((s : ℝ) + 1) ^ (lam₂ * θ + |lam₁ * θ|)) *
          ((n : ℝ) + 1) ^ (lam₁ * θ) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hs
      have hrp := sub_add_one_rpow_le (Nat.cast_nonneg s) hsn (lam₁ * θ)
      calc (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
              ((n : ℝ) - s + 1) ^ (lam₁ * θ)
          ≤ (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
              (((n : ℝ) + 1) ^ (lam₁ * θ) * ((s : ℝ) + 1) ^ |lam₁ * θ|) := by gcongr
        _ = ((2 : ℝ) ^ (-(s : ℝ) * (β * θ)) *
              (((s : ℝ) + 1) ^ (lam₂ * θ) * ((s : ℝ) + 1) ^ |lam₁ * θ|)) *
              ((n : ℝ) + 1) ^ (lam₁ * θ) := by
            rw [show -(s : ℝ) * β * θ = -(s : ℝ) * (β * θ) by ring]
            ring
        _ = ((2 : ℝ) ^ (-(s : ℝ) * (β * θ)) * ((s : ℝ) + 1) ^ (lam₂ * θ + |lam₁ * θ|)) *
              ((n : ℝ) + 1) ^ (lam₁ * θ) := by
            rw [← Real.rpow_add (by positivity)]
    calc ∑ s ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
            ((n : ℝ) - s + 1) ^ (lam₁ * θ)
        ≤ (∑ s ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (-(s : ℝ) * (β * θ)) * ((s : ℝ) + 1) ^ (lam₂ * θ + |lam₁ * θ|)) *
            ((n : ℝ) + 1) ^ (lam₁ * θ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum hterm
      _ ≤ S * ((n : ℝ) + 1) ^ (lam₁ * θ) := by
          gcongr
          exact hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity

/-- Order-sharp two-sided estimate for the growing exponentially weighted polynomial convolution
$\sum_{s=0}^n 2^{s\beta\theta}(s + 1)^{\lambda_2\theta}(n - s + 1)^{\lambda_1\theta} \asymp
2^{n\beta\theta}(n + 1)^{\lambda_2\theta}$. -/
theorem lemma_two_growth {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (lam₁ lam₂ : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ,
      c₁ * ((2 : ℝ) ^ ((n : ℝ) * β * θ) * ((n : ℝ) + 1) ^ (lam₂ * θ)) ≤
        (∑ s ∈ Finset.range (n + 1),
          (2 : ℝ) ^ ((s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
            ((n : ℝ) - s + 1) ^ (lam₁ * θ)) ∧
      (∑ s ∈ Finset.range (n + 1),
        (2 : ℝ) ^ ((s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
          ((n : ℝ) - s + 1) ^ (lam₁ * θ)) ≤
        c₂ * ((2 : ℝ) ^ ((n : ℝ) * β * θ) * ((n : ℝ) + 1) ^ (lam₂ * θ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hdec⟩ := lemma_two_decay hθ hβ lam₂ lam₁
  refine ⟨c₁, hc₁, c₂, hc₂, fun n ↦ ?_⟩
  have hrefl : ∑ s ∈ Finset.range (n + 1),
        (2 : ℝ) ^ ((s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₂ * θ) *
          ((n : ℝ) - s + 1) ^ (lam₁ * θ) =
      (2 : ℝ) ^ ((n : ℝ) * β * θ) * ∑ s ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₁ * θ) *
          ((n : ℝ) - s + 1) ^ (lam₂ * θ) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hsn : s ≤ n := Nat.le_of_lt_succ hs
    have hsub : ((n + 1 - 1 - s : ℕ) : ℝ) = (n : ℝ) - s := by
      rw [Nat.add_sub_cancel, Nat.cast_sub hsn]
    rw [hsub]
    have hpow : (2 : ℝ) ^ (((n : ℝ) - s) * β * θ) =
        (2 : ℝ) ^ ((n : ℝ) * β * θ) * (2 : ℝ) ^ (-(s : ℝ) * β * θ) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    rw [hpow, show (n : ℝ) - ((n : ℝ) - s) + 1 = (s : ℝ) + 1 by ring]
    ring
  rw [hrefl]
  have hb := hdec n
  constructor
  · calc c₁ * ((2 : ℝ) ^ ((n : ℝ) * β * θ) * ((n : ℝ) + 1) ^ (lam₂ * θ))
        = (2 : ℝ) ^ ((n : ℝ) * β * θ) * (c₁ * ((n : ℝ) + 1) ^ (lam₂ * θ)) := by ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * β * θ) * ∑ s ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₁ * θ) *
              ((n : ℝ) - s + 1) ^ (lam₂ * θ) := by gcongr; exact hb.1
  · calc (2 : ℝ) ^ ((n : ℝ) * β * θ) * ∑ s ∈ Finset.range (n + 1),
          (2 : ℝ) ^ (-(s : ℝ) * β * θ) * ((s : ℝ) + 1) ^ (lam₁ * θ) *
            ((n : ℝ) - s + 1) ^ (lam₂ * θ)
        ≤ (2 : ℝ) ^ ((n : ℝ) * β * θ) * (c₂ * ((n : ℝ) + 1) ^ (lam₂ * θ)) := by
          gcongr; exact hb.2
      _ = c₂ * ((2 : ℝ) ^ ((n : ℝ) * β * θ) * ((n : ℝ) + 1) ^ (lam₂ * θ)) := by ring

/-- Continuous-threshold upper bound for decaying exponentially weighted polynomial sums over
`(s : ℝ) * γ' < t` (`0 ≤ t`). -/
theorem sum_lt_real_decay {γ' δ : ℝ} (hγ' : 0 < γ') (hδ : 0 < δ) (p q : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑ s ∈ Finset.range ⌈t / γ'⌉₊,
        (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p) ≤
      C * (t + 1) ^ p := by
  have hsum := summable_two_rpow_neg_mul_rpow hδ (q + |p|)
  let S := ∑' s : ℕ, (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ (q + |p|)
  have hS_pos : 0 < S := by
    have h0 := hsum.le_tsum 0 fun k _ ↦ by positivity
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, zero_add, Real.one_rpow,
      mul_one] at h0
    linarith
  let M : ℝ := max γ' 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨S * M ^ |p|, by positivity, fun t ht ↦ ?_⟩
  have hterm : ∀ s ∈ Finset.range ⌈t / γ'⌉₊,
      (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p ≤
      ((2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ (q + |p|)) * (M ^ |p| * (t + 1) ^ p) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hγ'] at hs
    have hrp := sub_add_one_rpow_le (by positivity : 0 ≤ (s : ℝ) * γ') hs.le p
    have hsM : (s : ℝ) * γ' + 1 ≤ M * ((s : ℝ) + 1) := by
      have h1 : γ' ≤ M := le_max_left _ _
      have h2 : 1 ≤ M := le_max_right _ _
      nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have hsM_pow : ((s : ℝ) * γ' + 1) ^ |p| ≤ M ^ |p| * ((s : ℝ) + 1) ^ |p| := by
      rw [← Real.mul_rpow hM.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hsM (abs_nonneg p)
    calc (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p
        ≤ (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q *
            ((t + 1) ^ p * (M ^ |p| * ((s : ℝ) + 1) ^ |p|)) := by
          gcongr
          exact hrp.trans (by gcongr)
      _ = ((2 : ℝ) ^ (-(s : ℝ) * δ) * (((s : ℝ) + 1) ^ q * ((s : ℝ) + 1) ^ |p|)) *
            (M ^ |p| * (t + 1) ^ p) := by ring
      _ = ((2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ (q + |p|)) *
            (M ^ |p| * (t + 1) ^ p) := by rw [← Real.rpow_add (by positivity)]
  calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊,
        (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p
      ≤ (∑ s ∈ Finset.range ⌈t / γ'⌉₊,
          (2 : ℝ) ^ (-(s : ℝ) * δ) * ((s : ℝ) + 1) ^ (q + |p|)) * (M ^ |p| * (t + 1) ^ p) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hterm
    _ ≤ S * (M ^ |p| * (t + 1) ^ p) := by
        gcongr
        exact hsum.sum_le_tsum (Finset.range ⌈t / γ'⌉₊) fun _ _ ↦ by positivity
    _ = S * M ^ |p| * (t + 1) ^ p := by ring

private theorem ceil_sub_rpow_le {γ' t : ℝ} (hγ' : 0 < γ') {s : ℕ}
    (hs : s ∈ Finset.range ⌈t / γ'⌉₊) (p : ℝ) :
    (t - (s : ℝ) * γ' + 1) ^ p ≤
      max ((min (1 : ℝ) (γ' / 2)) ^ p) ((γ' + 1) ^ p) * ((⌈t / γ'⌉₊ : ℝ) - s) ^ p := by
  let L := ⌈t / γ'⌉₊
  rw [Finset.mem_range] at hs
  have hLs_pos : 0 < (L : ℝ) - s := by
    have : (s : ℝ) < (L : ℝ) := by exact_mod_cast hs
    linarith
  have hLm1_lt : ((L - 1 : ℕ) : ℝ) * γ' < t := by
    have hlt : L - 1 < ⌈t / γ'⌉₊ := by omega
    rwa [Nat.lt_ceil, lt_div_iff₀ hγ'] at hlt
  have ht_le : t ≤ (L : ℝ) * γ' := (div_le_iff₀ hγ').mp (Nat.le_ceil _)
  have hlo : min (1 : ℝ) (γ' / 2) * ((L : ℝ) - s) ≤ t - (s : ℝ) * γ' + 1 := by
    by_cases hs1 : s = L - 1
    · subst hs1
      have hsub1 : (L : ℝ) - ((L - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; ring
      rw [hsub1, mul_one]
      exact (min_le_left _ _).trans (by linarith)
    · have h2 : 2 ≤ L - s := by omega
      have hcast : 2 ≤ (L : ℝ) - s := by
        have hle : s ≤ L := hs.le
        rw [← Nat.cast_sub hle]
        exact_mod_cast h2
      have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      rw [hLm1] at hLm1_lt
      calc min (1 : ℝ) (γ' / 2) * ((L : ℝ) - s)
          ≤ (γ' / 2) * ((L : ℝ) - s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hLs_pos.le
        _ ≤ ((L : ℝ) - 1 - s) * γ' + 1 := by nlinarith
        _ ≤ t - (s : ℝ) * γ' + 1 := by linarith
  have hhi : t - (s : ℝ) * γ' + 1 ≤ (γ' + 1) * ((L : ℝ) - s) := by
    have h1 : 1 ≤ (L : ℝ) - s := by
      have : s + 1 ≤ L := hs
      have hcast : (s : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  have hbds := (rpow_bounds_of_Icc (by positivity) hlo hhi p).2
  rw [Real.mul_rpow (by positivity) hLs_pos.le, Real.mul_rpow (by positivity) hLs_pos.le,
    ← max_mul_of_nonneg _ _ (by positivity)] at hbds
  exact hbds

/-- Continuous-threshold upper bound for growing exponentially weighted polynomial sums over
`(s : ℝ) * γ' < t` (`0 ≤ t`). -/
theorem sum_lt_real_growth {γ' β : ℝ} (hγ' : 0 < γ') (hβ : 0 < β) (p q : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑ s ∈ Finset.range ⌈t / γ'⌉₊,
        (2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p) ≤
      C * (2 : ℝ) ^ (t * β) * (t + 1) ^ q := by
  have hγ'β : 0 < γ' * β := mul_pos hγ' hβ
  obtain ⟨_, _, c₂, hc₂, hgrow_nat⟩ := lemma_two_growth zero_lt_one hγ'β p q
  let k_p := max ((min (1 : ℝ) (γ' / 2)) ^ p) ((γ' + 1) ^ p)
  let a₀ := min (1 / (2 * γ')) (1 / 2 : ℝ)
  let b₀ := max (1 / γ') (1 : ℝ)
  let m_q := max (a₀ ^ q) (b₀ ^ q)
  have hkp : 0 < k_p := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ha₀ : 0 < a₀ := lt_min (by positivity) (by positivity)
  have hmq : 0 < m_q := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₂ * k_p * m_q, by positivity, fun t ht ↦ ?_⟩
  let L := ⌈t / γ'⌉₊
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · have hrng : Finset.range ⌈t / γ'⌉₊ = ∅ := by simp [L, hL0]
    rw [hrng, Finset.sum_empty]
    positivity
  · let n := L - 1
    have hL_eq : L = n + 1 := by omega
    have hL_cast : (L : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hL_eq
    have hn_lt : (n : ℝ) * γ' < t := by
      have : n < ⌈t / γ'⌉₊ := by omega
      rwa [Nat.lt_ceil, lt_div_iff₀ hγ'] at this
    have hsum_step : ∑ s ∈ Finset.range L,
          (2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p ≤
        k_p * ∑ s ∈ Finset.range (n + 1),
          (2 : ℝ) ^ ((s : ℝ) * (γ' * β) * 1) * ((s : ℝ) + 1) ^ (q * 1) *
            ((n : ℝ) - s + 1) ^ (p * 1) := by
      rw [Finset.mul_sum]
      conv_lhs => rw [hL_eq]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs' : s ∈ Finset.range ⌈t / γ'⌉₊ := by simpa [L, hL_eq] using hs
      have hbd := ceil_sub_rpow_le hγ' hs' p
      have hsub_eq : (⌈t / γ'⌉₊ : ℝ) - s = (n : ℝ) - s + 1 := by
        change (L : ℝ) - s = (n : ℝ) - s + 1
        rw [hL_cast]
        ring
      rw [hsub_eq] at hbd
      simp only [mul_one]
      calc (2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p
          ≤ (2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q *
              (k_p * ((n : ℝ) - s + 1) ^ p) := by gcongr
        _ = k_p * ((2 : ℝ) ^ ((s : ℝ) * (γ' * β)) * ((s : ℝ) + 1) ^ q *
              ((n : ℝ) - s + 1) ^ p) := by
            rw [mul_assoc (s : ℝ) γ' β]
            ring
    have hnat_hi := (hgrow_nat n).2
    simp only [mul_one] at hsum_step hnat_hi
    have h2_le : (2 : ℝ) ^ ((n : ℝ) * (γ' * β)) ≤ (2 : ℝ) ^ (t * β) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    have hn1_lo : a₀ * (t + 1) ≤ (n : ℝ) + 1 := by
      have h1 : a₀ ≤ 1 / (2 * γ') := min_le_left _ _
      have h2 : a₀ ≤ 1 / 2 := min_le_right _ _
      have hmul : a₀ * t ≤ (t / γ') / 2 := by
        calc a₀ * t ≤ (1 / (2 * γ')) * t := mul_le_mul_of_nonneg_right h1 ht
          _ = (t / γ') / 2 := by ring
      have ht_le : t / γ' ≤ (n : ℝ) + 1 := by rw [← hL_cast]; exact Nat.le_ceil _
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn1_hi : (n : ℝ) + 1 ≤ b₀ * (t + 1) := by
      have hn_div : (n : ℝ) < t / γ' := (lt_div_iff₀ hγ').mpr hn_lt
      have h1 : 1 / γ' ≤ b₀ := le_max_left _ _
      have h2 : 1 ≤ b₀ := le_max_right _ _
      have hmul : t / γ' ≤ b₀ * t := by
        rw [div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right h1 ht
      linarith
    have hq_bd := (rpow_bounds_of_Icc (by positivity) hn1_lo hn1_hi q).2
    rw [Real.mul_rpow ha₀.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← max_mul_of_nonneg _ _ (by positivity)] at hq_bd
    calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊,
          (2 : ℝ) ^ ((s : ℝ) * γ' * β) * ((s : ℝ) + 1) ^ q * (t - (s : ℝ) * γ' + 1) ^ p
        ≤ k_p * (c₂ * ((2 : ℝ) ^ ((n : ℝ) * (γ' * β)) * ((n : ℝ) + 1) ^ q)) :=
          hsum_step.trans (by gcongr)
      _ ≤ k_p * (c₂ * ((2 : ℝ) ^ (t * β) * (m_q * (t + 1) ^ q))) := by gcongr
      _ = c₂ * k_p * m_q * (2 : ℝ) ^ (t * β) * (t + 1) ^ q := by ring

/-- Continuous-threshold upper bound for algebraic discrete sums over `(s : ℝ) * γ' < t`
(`0 ≤ t`). -/
theorem sum_lt_real_equal {γ' a b : ℝ} (hγ' : 0 < γ') (ha : -1 < a) (hb : -1 < b) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (∑ s ∈ Finset.range ⌈t / γ'⌉₊, ((s : ℝ) + 1) ^ a * (t - (s : ℝ) * γ' + 1) ^ b) ≤
      C * (t + 1) ^ (1 + a + b) := by
  have ha' : 1 - (-a) > 0 := by linarith
  have hb' : 1 - (-b) > 0 := by linarith
  obtain ⟨_, _, c₂, hc₂, hconv⟩ := lemma_one_part_one ha' hb'
  let k_b := max ((min (1 : ℝ) (γ' / 2)) ^ b) ((γ' + 1) ^ b)
  let b₀ := max (1 / γ') (2 : ℝ)
  have hkb : 0 < k_b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hb₀ : 0 < b₀ := lt_of_lt_of_le two_pos (le_max_right _ _)
  let a₀ := min (1 / (2 * γ')) (1 / 2 : ℝ)
  let m_q := max (a₀ ^ (1 + a + b)) (b₀ ^ (1 + a + b))
  have ha₀ : 0 < a₀ := lt_min (by positivity) (by positivity)
  have hmq : 0 < m_q := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₂ * k_b * m_q, by positivity, fun t ht ↦ ?_⟩
  let L := ⌈t / γ'⌉₊
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · have hrng : Finset.range ⌈t / γ'⌉₊ = ∅ := by simp [L, hL0]
    rw [hrng, Finset.sum_empty]
    positivity
  · have hsum_step : ∑ s ∈ Finset.range L, ((s : ℝ) + 1) ^ a * (t - (s : ℝ) * γ' + 1) ^ b ≤
        k_b * ∑ s ∈ Finset.range L, ((s : ℝ) + 1) ^ (-(-a)) * ((L : ℝ) - s) ^ (-(-b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hbd := ceil_sub_rpow_le hγ' hs b
      simp only [neg_neg]
      calc ((s : ℝ) + 1) ^ a * (t - (s : ℝ) * γ' + 1) ^ b
          ≤ ((s : ℝ) + 1) ^ a * (k_b * ((L : ℝ) - s) ^ b) := by gcongr
        _ = k_b * (((s : ℝ) + 1) ^ a * ((L : ℝ) - s) ^ b) := by ring
    have hL_hi := (hconv L hLpos).2
    have hexp_eq : 1 - (-a + -b) = 1 + a + b := by ring
    rw [hexp_eq] at hL_hi
    have hL1_lo : a₀ * (t + 1) ≤ (L : ℝ) + 1 := by
      have h1 : a₀ ≤ 1 / (2 * γ') := min_le_left _ _
      have h2 : a₀ ≤ 1 / 2 := min_le_right _ _
      have hmul : a₀ * t ≤ t / γ' := by
        calc a₀ * t ≤ (1 / (2 * γ')) * t := mul_le_mul_of_nonneg_right h1 ht
          _ = (t / γ') / 2 := by ring
          _ ≤ t / γ' := half_le_self (div_nonneg ht hγ'.le)
      have ht_le : t / γ' ≤ (L : ℝ) := Nat.le_ceil _
      linarith
    have hL1_le : (L : ℝ) + 1 ≤ b₀ * (t + 1) := by
      have hlt : (L : ℝ) < t / γ' + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : 1 / γ' ≤ b₀ := le_max_left _ _
      have h2 : 2 ≤ b₀ := le_max_right _ _
      have hmul : t / γ' ≤ b₀ * t := by
        rw [div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right h1 ht
      linarith
    have hpow_le := (rpow_bounds_of_Icc (by positivity) hL1_lo hL1_le (1 + a + b)).2
    rw [Real.mul_rpow ha₀.le (by positivity), Real.mul_rpow hb₀.le (by positivity),
      ← max_mul_of_nonneg _ _ (by positivity)] at hpow_le
    calc ∑ s ∈ Finset.range ⌈t / γ'⌉₊, ((s : ℝ) + 1) ^ a * (t - (s : ℝ) * γ' + 1) ^ b
        ≤ k_b * (c₂ * ((L : ℝ) + 1) ^ (1 + a + b)) := hsum_step.trans (by gcongr)
      _ ≤ k_b * (c₂ * (m_q * (t + 1) ^ (1 + a + b))) := by gcongr
      _ = c₂ * k_b * m_q * (t + 1) ^ (1 + a + b) := by ring

end Papers.arxiv_2106_07188
