module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Dieter Jungnickel,
   "Partitioned difference families: the storm has not yet passed", arXiv:2103.00646,
   https://arxiv.org/abs/2103.00646. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Divisible
public import PaperLib.Combinatorics.DifferenceSet.SingerHyperplaneExt

import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Refutation of Result 3, Theorem 3.1, and Result 3*

This module formalizes Subsection 2.3 and Section 3 of Buratti and Jungnickel (2021),
*Partitioned difference families: the storm has not yet passed*:

1. **Proportional difference-set parameters**: `proportional_counting_eq_trivial_or_one_rat`,
   `proportional_counting_eq_trivial_or_one`, `proportional_differenceSet_trivial_or_one`, and
   `proportional_differenceSet_eq_triple_or_one`.
2. **Refutation of Result 3** (`not_exists_result3_differenceSet`,
   `not_exists_result3_differenceSet_zmodProd`, `not_result3_paper_statement`), together with
   validity in the Singer case `(e, h) = (q - 1, 1)` (`exists_result3_singer_case`).
3. **Analysis of Example 3.10 of [AMC]**: `not_exists_isDifferenceSet_170_42_10`,
   `example_170_dds_involution_count`, and `exists_dds_zmod_170`.
4. **Theorem 3.1 (``)** and its surjective-homomorphism pullback generalization:
   `isDivisibleDifferenceSet_preimage_of_surjective`, `isDivisibleDifferenceSet_prod_univ`,
   `exists_dds_prod_of_ds`.
5. **Result 3\***: `result3_star` and `result3_star_paper`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_00646

open Finset

section ProportionalDifferenceSets

/-- Rational counting identity for proportional symmetric-design or difference-set parameters:
if `l * (v - 1) = k * (k - 1)` and `(l * μ) * (v * μ - 1) = (k * μ) * (k * μ - 1)` with `k ≠ 0`
and `0 < μ`, then `v = k ∨ μ = 1`. -/
theorem proportional_counting_eq_trivial_or_one_rat {v k l μ : ℚ}
    (hk : k ≠ 0) (hμ : 0 < μ) (h1 : l * (v - 1) = k * (k - 1))
    (h2 : (l * μ) * (v * μ - 1) = (k * μ) * (k * μ - 1)) :
    v = k ∨ μ = 1 := by
  have h2' : l * (v * μ - 1) = k * (k * μ - 1) := by
    apply mul_right_cancel₀ hμ.ne'
    calc
      l * (v * μ - 1) * μ = (l * μ) * (v * μ - 1) := by ring
      _ = (k * μ) * (k * μ - 1) := h2
      _ = k * (k * μ - 1) * μ := by ring
  have hprod : k * ((v - k) * (μ - 1)) = 0 := by
    calc
      k * ((v - k) * (μ - 1))
          = (v - 1) * (k * (k * μ - 1)) - (k * (k - 1)) * (v * μ - 1) := by ring
      _ = (v - 1) * (l * (v * μ - 1)) - (l * (v - 1)) * (v * μ - 1) := by rw [← h1, ← h2']
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hk0 | hrest
  · exact absurd hk0 hk
  · rcases mul_eq_zero.mp hrest with hvk | hμ1
    · exact Or.inl (sub_eq_zero.mp hvk)
    · exact Or.inr (sub_eq_zero.mp hμ1)

/-- Natural-number counting identity for proportional difference-set parameters: if `0 < k`,
`0 < μ`, `l * (v - 1) = k * (k - 1)`, and `(l * μ) * (v * μ - 1) = (k * μ) * (k * μ - 1)`, then
`v = k ∨ μ = 1`. -/
theorem proportional_counting_eq_trivial_or_one {v k l μ : ℕ}
    (hk : 0 < k) (hμ : 0 < μ) (h1 : l * (v - 1) = k * (k - 1))
    (h2 : (l * μ) * (v * μ - 1) = (k * μ) * (k * μ - 1)) :
    v = k ∨ μ = 1 := by
  by_cases hv : v = 0
  · subst hv
    simp only [zero_mul, Nat.zero_sub, mul_zero] at h1 h2
    rcases Nat.mul_eq_zero.mp h1.symm with hk0 | hk1
    · omega
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rcases Nat.mul_eq_zero.mp h2.symm with hμ0 | hμ1 <;> [omega; exact Or.inr (by omega)]
  · have hv1 : 1 ≤ v := Nat.pos_of_ne_zero hv
    have hvμ1 : 1 ≤ v * μ := Nat.mul_pos hv1 hμ
    have hkμ1 : 1 ≤ k * μ := Nat.mul_pos hk hμ
    have h1z : (l : ℤ) * ((v : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) := by
      simpa [Nat.cast_sub hv1, Nat.cast_sub hk] using congrArg (Nat.cast (R := ℤ)) h1
    have h2z : ((l : ℤ) * μ) * ((v : ℤ) * μ - 1) = ((k : ℤ) * μ) * ((k : ℤ) * μ - 1) := by
      simpa [Nat.cast_sub hvμ1, Nat.cast_sub hkμ1] using congrArg (Nat.cast (R := ℤ)) h2
    have h2z' : (l : ℤ) * ((v : ℤ) * μ - 1) = (k : ℤ) * ((k : ℤ) * μ - 1) := by
      apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hμ.ne')
      linear_combination h2z
    have hprod : (k : ℤ) * (((v : ℤ) - k) * ((μ : ℤ) - 1)) = 0 := by
      calc
        (k : ℤ) * (((v : ℤ) - k) * ((μ : ℤ) - 1))
            = ((v : ℤ) - 1) * ((k : ℤ) * ((k : ℤ) * μ - 1)) -
              ((k : ℤ) * ((k : ℤ) - 1)) * ((v : ℤ) * μ - 1) := by ring
        _ = ((v : ℤ) - 1) * ((l : ℤ) * ((v : ℤ) * μ - 1)) -
              ((l : ℤ) * ((v : ℤ) - 1)) * ((v : ℤ) * μ - 1) := by rw [← h1z, ← h2z']
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with hk0 | hrest
    · exact absurd hk0 (Int.natCast_ne_zero.mpr hk.ne')
    · rcases mul_eq_zero.mp hrest with hvk | hμ1
      · exact Or.inl (Int.ofNat.inj (sub_eq_zero.mp hvk))
      · exact Or.inr (Int.ofNat.inj (sub_eq_zero.mp hμ1))

/-- If there exist a `(v, k, l)`-difference set (`0 < k`) and a `(v * μ, k * μ, l * μ)`-difference
set (`0 < μ`), then `v = k ∨ μ = 1`. -/
theorem proportional_differenceSet_trivial_or_one {G G' : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [AddGroup G'] [Fintype G'] [DecidableEq G']
    {v k l μ : ℕ} {D : Finset G} {D' : Finset G'} (hk : 0 < k) (hμ : 0 < μ)
    (hD : D.IsDifferenceSet v k l) (hD' : D'.IsDifferenceSet (v * μ) (k * μ) (l * μ)) :
    v = k ∨ μ = 1 :=
  proportional_counting_eq_trivial_or_one hk hμ hD.mul_sub_one_eq.symm hD'.mul_sub_one_eq.symm

/-- Strong parameter form of `proportional_differenceSet_trivial_or_one`: either
`(v, k, l) = (k, k, k)` or `μ = 1`. -/
theorem proportional_differenceSet_eq_triple_or_one {G G' : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [AddGroup G'] [Fintype G'] [DecidableEq G']
    {v k l μ : ℕ} {D : Finset G} {D' : Finset G'} (hk : 0 < k) (hμ : 0 < μ)
    (hD : D.IsDifferenceSet v k l) (hD' : D'.IsDifferenceSet (v * μ) (k * μ) (l * μ)) :
    (v = k ∧ l = k) ∨ μ = 1 := by
  by_cases hμ1 : μ = 1
  · exact Or.inr hμ1
  · rcases proportional_differenceSet_trivial_or_one hk hμ hD hD' with hvk | rfl
    · refine Or.inl ⟨hvk, ?_⟩
      by_cases hv1 : v = 1
      · have hk1 : k = 1 := hvk.symm.trans hv1
        subst hv1 hk1
        have hc := hD'.mul_sub_one_eq
        simp only [one_mul] at hc
        have hmul : l * (μ * (μ - 1)) = 1 * (μ * (μ - 1)) := by
          calc
            l * (μ * (μ - 1)) = l * μ * (μ - 1) := by ring
            _ = μ * (μ - 1) := hc.symm
            _ = 1 * (μ * (μ - 1)) := (one_mul _).symm
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hμ (by omega)) hmul
      · have hv0 : 0 < v := hD.card_group ▸ Fintype.card_pos
        have hc := hD.mul_sub_one_eq
        rw [hvk] at hc
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) hc.symm
    · exact absurd rfl hμ1

end ProportionalDifferenceSets

section Result3Refutation

private lemma dvd_sub_one_of_modEq {q e : ℕ} (hq : 1 ≤ q) (hm : q ≡ 1 [MOD e]) : e ∣ q - 1 :=
  (Nat.modEq_iff_dvd' hq).mp hm.symm

private lemma mul_div_eq_singer_mul_scale {q e h r : ℕ} (hq : 1 < q) (he : 0 < e)
    (hm : q ≡ 1 [MOD e]) :
    ((q ^ r - 1) * h) / e = ((q ^ r - 1) / (q - 1)) * ((h * (q - 1)) / e) := by
  have hdvd_qr : q - 1 ∣ q ^ r - 1 := by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 r
  have hdvd_e : e ∣ q - 1 := dvd_sub_one_of_modEq hq.le hm
  apply Nat.eq_of_mul_eq_mul_left he
  calc
    e * (((q ^ r - 1) * h) / e)
        = (q ^ r - 1) * h := Nat.mul_div_cancel' (dvd_mul_of_dvd_left (hdvd_e.trans hdvd_qr) h)
    _ = ((q - 1) * ((q ^ r - 1) / (q - 1))) * h := by rw [Nat.mul_div_cancel' hdvd_qr]
    _ = ((q ^ r - 1) / (q - 1)) * (h * (q - 1)) := by ring
    _ = ((q ^ r - 1) / (q - 1)) * (e * ((h * (q - 1)) / e)) := by
      rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd_e h)]
    _ = e * (((q ^ r - 1) / (q - 1)) * ((h * (q - 1)) / e)) := by ring

private lemma mul_div_left_eq_singer_mul_scale {q e h r : ℕ} (hq : 1 < q) (he : 0 < e)
    (hm : q ≡ 1 [MOD e]) :
    (h * (q ^ r - 1)) / e = ((q ^ r - 1) / (q - 1)) * ((h * (q - 1)) / e) := by
  rw [Nat.mul_comm h (q ^ r - 1)]
  exact mul_div_eq_singer_mul_scale hq he hm

/-- The reduced group order `(q ^ m - 1) / e` is nonzero whenever `q` is a prime power,
`q ≡ 1 [MOD e]`, and `2 ≤ m`. -/
theorem neZero_div_pow_sub_one {q e m : ℕ} (hq : IsPrimePow q) (hm : q ≡ 1 [MOD e])
    (hm2 : 2 ≤ m) :
    NeZero ((q ^ m - 1) / e) := by
  refine ⟨fun h0 ↦ ?_⟩
  have hq1 : 1 < q := hq.one_lt
  have hdvd : e ∣ q ^ m - 1 :=
    (dvd_sub_one_of_modEq hq1.le hm).trans (by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m)
  have hmul : e * ((q ^ m - 1) / e) = q ^ m - 1 := Nat.mul_div_cancel' hdvd
  rw [h0, mul_zero] at hmul
  have hqm : 1 < q ^ m := one_lt_pow₀ hq1 (by omega)
  omega

/-- Refutation of Result 3 for all `(e, h) ≠ (q - 1, 1)` over arbitrary finite additive
groups: no `(((q^m - 1)*h)/e, ((q^(m-1) - 1)*h)/e, ((q^(m-2) - 1)*h)/e)`-difference set exists. -/
theorem not_exists_result3_differenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {q e m h : ℕ} (hq : IsPrimePow q) (he : 0 < e) (hqm : q ≡ 1 [MOD e]) (hm : 3 ≤ m)
    (hh : 0 < h) (hne : (e, h) ≠ (q - 1, 1)) :
    ¬ ∃ D : Finset G, D.IsDifferenceSet
      (((q ^ m - 1) * h) / e) (((q ^ (m - 1) - 1) * h) / e) (((q ^ (m - 2) - 1) * h) / e) := by
  rintro ⟨D, hD⟩
  have hq1 : 1 < q := hq.one_lt
  let v₀ := (q ^ m - 1) / (q - 1)
  let k₀ := (q ^ (m - 1) - 1) / (q - 1)
  let l₀ := (q ^ (m - 2) - 1) / (q - 1)
  let μ := (h * (q - 1)) / e
  have : NeZero v₀ := neZero_singerHyperplaneOrder hq (by omega)
  rcases exists_isDifferenceSet_singerHyperplane hq (by omega : 2 ≤ m) with ⟨S, hS⟩
  have hD' : D.IsDifferenceSet (v₀ * μ) (k₀ * μ) (l₀ * μ) := by
    rwa [← mul_div_eq_singer_mul_scale hq1 he hqm, ← mul_div_eq_singer_mul_scale hq1 he hqm,
      ← mul_div_eq_singer_mul_scale hq1 he hqm]
  have hdvd_e : e ∣ q - 1 := dvd_sub_one_of_modEq hq1.le hqm
  have hc_pos : 0 < (q - 1) / e := by
    have hmul : e * ((q - 1) / e) = q - 1 := Nat.mul_div_cancel' hdvd_e
    rcases Nat.eq_zero_or_pos ((q - 1) / e) with h0 | hpos
    · rw [h0, mul_zero] at hmul; omega
    · exact hpos
  have hμ_eq : μ = h * ((q - 1) / e) := Nat.mul_div_assoc h hdvd_e
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact Nat.mul_pos hh hc_pos
  have hdvd_k : q - 1 ∣ q ^ (m - 1) - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 (m - 1)
  have hk₀_pos : 0 < k₀ := by
    have hmul : (q - 1) * k₀ = q ^ (m - 1) - 1 := Nat.mul_div_cancel' hdvd_k
    have hpow : 1 < q ^ (m - 1) := one_lt_pow₀ hq1 (by omega)
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · rw [h0, mul_zero] at hmul; omega
    · exact hpos
  rcases proportional_differenceSet_trivial_or_one hk₀_pos hμ_pos hS hD' with hvk | hμ1
  · have hdvd_v : q - 1 ∣ q ^ m - 1 := by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m
    have hv_eq : (q - 1) * v₀ = q ^ m - 1 := Nat.mul_div_cancel' hdvd_v
    have hk_eq : (q - 1) * k₀ = q ^ (m - 1) - 1 := Nat.mul_div_cancel' hdvd_k
    rw [show v₀ = k₀ from hvk, hk_eq] at hv_eq
    have hpow_lt : q ^ (m - 1) < q ^ m := by
      have : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [this]; exact lt_mul_of_one_lt_right (pow_pos (by omega) _) hq1
    have hpow1 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · rw [hμ_eq] at hμ1
    have hh1 : h = 1 := by nlinarith
    have hc1 : (q - 1) / e = 1 := by nlinarith
    have he_eq : e = q - 1 := by
      have hmul : e * ((q - 1) / e) = q - 1 := Nat.mul_div_cancel' hdvd_e
      rwa [hc1, mul_one] at hmul
    exact hne (Prod.ext he_eq hh1)

/-- Specialization of `not_exists_result3_differenceSet` to `ZMod ((q ^ m - 1) / e) × ZMod h`. -/
theorem not_exists_result3_differenceSet_zmodProd
    {q e m h : ℕ} (hq : IsPrimePow q) (he : 0 < e) (hqm : q ≡ 1 [MOD e])
    (hm : 3 ≤ m) (hh : 0 < h) (hne : (e, h) ≠ (q - 1, 1)) :
    have : NeZero ((q ^ m - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
    have : NeZero h := ⟨hh.ne'⟩
    ¬ ∃ D : Finset (ZMod ((q ^ m - 1) / e) × ZMod h), D.IsDifferenceSet
      (((q ^ m - 1) * h) / e) (((q ^ (m - 1) - 1) * h) / e) (((q ^ (m - 2) - 1) * h) / e) := by
  have : NeZero ((q ^ m - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
  have : NeZero h := ⟨hh.ne'⟩
  exact not_exists_result3_differenceSet hq he hqm hm hh hne

/-- Literal refutation of Result 3 as stated in `[AMC]` (including the superfluous coprimality and
`1 ≤ h ≤ e` conditions). -/
theorem not_result3_paper_statement :
    ¬ (∀ (q e m h : ℕ) (hq : IsPrimePow q) (_he : 0 < e) (hqm : q ≡ 1 [MOD e]) (hm : 3 ≤ m)
        (_hcop : Nat.Coprime m e) (hh₁ : 1 ≤ h) (_hh₂ : h ≤ e),
        have : NeZero ((q ^ m - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
        have : NeZero h := ⟨by omega⟩
        ∃ D : Finset (ZMod ((q ^ m - 1) / e) × ZMod h), D.IsDifferenceSet
          (((q ^ m - 1) * h) / e) (((q ^ (m - 1) - 1) * h) / e)
          (((q ^ (m - 2) - 1) * h) / e)) := by
  intro H
  have hq4 : IsPrimePow 4 := by
    simpa using (Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
  have hex := H 4 3 4 2 hq4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact not_exists_result3_differenceSet_zmodProd
    hq4 (by decide) (by decide) (by decide) (by decide) (by decide) hex

/-- Validity of Result 3 in the Singer case `(e, h) = (q - 1, 1)`: a difference set with
parameters `((q^m - 1)/(q - 1), (q^(m-1) - 1)/(q - 1), (q^(m-2) - 1)/(q - 1))` exists in
`ZMod ((q ^ m - 1) / (q - 1)) × ZMod 1`. -/
theorem exists_result3_singer_case {q m : ℕ} (hq : IsPrimePow q) (hm : 3 ≤ m) :
    have : NeZero ((q ^ m - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq (by omega)
    ∃ D : Finset (ZMod ((q ^ m - 1) / (q - 1)) × ZMod 1), D.IsDifferenceSet
      ((q ^ m - 1) / (q - 1)) ((q ^ (m - 1) - 1) / (q - 1)) ((q ^ (m - 2) - 1) / (q - 1)) := by
  have : NeZero ((q ^ m - 1) / (q - 1)) := neZero_singerHyperplaneOrder hq (by omega)
  let e : ZMod ((q ^ m - 1) / (q - 1)) ≃+ ZMod ((q ^ m - 1) / (q - 1)) × ZMod 1 :=
    (AddEquiv.prodUnique :
      ZMod ((q ^ m - 1) / (q - 1)) × ZMod 1 ≃+ ZMod ((q ^ m - 1) / (q - 1))).symm
  refine ⟨(singerHyperplaneDiffSet q m).map e.toEmbedding, ?_⟩
  rw [AddEquiv.isDifferenceSet_map_iff]
  exact isDifferenceSet_singerHyperplaneDiffSet hq (by omega)

end Result3Refutation

section Example170

/-- The parameter triple `(170, 42, 10)` (from Example 3.10 of `[AMC]`) is inadmissible for any
difference set in any finite additive group (`10 * 169 = 1690 ≠ 1722 = 42 * 41`). -/
theorem not_exists_isDifferenceSet_170_42_10 {G : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] :
    ¬ ∃ D : Finset G, D.IsDifferenceSet 170 42 10 := by
  rintro ⟨D, hD⟩
  have hc := hD.mul_sub_one_eq
  omega

end Example170

section Theorem31AndPullback

private lemma card_fiber_eq_card_ker {G' G : Type*} [AddGroup G'] [Fintype G']
    [AddGroup G] [DecidableEq G] {φ : G' →+ G} (hφ : Function.Surjective φ) (b : G) :
    #((univ : Finset G').filter fun y ↦ φ y = b) = Nat.card φ.ker := by
  classical
  rcases hφ b with ⟨y₀, rfl⟩
  rw [Nat.card_eq_fintype_card, ← card_univ (α := φ.ker)]
  refine (card_bij (fun (z : φ.ker) _ ↦ y₀ + z.1) ?_ ?_ ?_).symm
  · intro z _; exact mem_filter.mpr ⟨mem_univ _, by rw [map_add, z.2, add_zero]⟩
  · exact fun _ _ _ _ heq ↦ Subtype.ext (add_left_cancel heq)
  · intro y hy
    have hmem : -y₀ + y ∈ φ.ker := by
      change φ (-y₀ + y) = 0; rw [map_add, map_neg, (mem_filter.mp hy).2, neg_add_cancel]
    exact ⟨⟨-y₀ + y, hmem⟩, mem_univ _, by simp⟩

private lemma addDiffCount_eq_card_filter_add_mem {G : Type*} [AddGroup G] [DecidableEq G]
    (D : Finset G) (g : G) : addDiffCount D D g = #(D.filter fun y ↦ g + y ∈ D) := by
  rw [addDiffCount_def]
  refine (card_bij (fun y _ ↦ (g + y, y)) ?_ ?_ ?_).symm
  · intro y hy; rw [mem_filter] at hy ⊢
    exact ⟨mem_product.mpr ⟨hy.2, hy.1⟩, by dsimp; rw [add_assoc, add_neg_cancel, add_zero]⟩
  · exact fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2
  · rintro ⟨x, y⟩ hxy; rw [mem_filter, mem_product] at hxy
    have hx : g + y = x := (sub_eq_iff_eq_add.mp (by simpa [sub_eq_add_neg] using hxy.2)).symm
    exact ⟨y, mem_filter.mpr ⟨hxy.1.2, hx.symm ▸ hxy.1.1⟩, Prod.ext hx rfl⟩

/-- Pullback of an `(m, k, l)`-difference set along a surjective group homomorphism `φ : G' →+ G`
yields an `(m, n, k * n, k * n, l * n)`-divisible difference set in `G'` relative to `φ.ker`,
where `n = Nat.card φ.ker` (valid for arbitrary, possibly non-abelian, finite groups). -/
theorem isDivisibleDifferenceSet_preimage_of_surjective {G' G : Type*}
    [AddGroup G'] [Fintype G'] [DecidableEq G'] [AddGroup G] [Fintype G] [DecidableEq G]
    {φ : G' →+ G} (hφ : Function.Surjective φ) {m k l : ℕ} {S : Finset G}
    (hS : S.IsDifferenceSet m k l) :
    ((univ : Finset G').filter fun x ↦ φ x ∈ S).IsDivisibleDifferenceSet
      m (Nat.card φ.ker) (k * Nat.card φ.ker) (k * Nat.card φ.ker) (l * Nat.card φ.ker)
      φ.ker := by
  let D : Finset G' := univ.filter fun x ↦ φ x ∈ S
  have hG' : Fintype.card G' = m * Nat.card φ.ker := by
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ
    have hidx : φ.ker.index = m := by
      rw [AddSubgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
        hS.card_group]
    have hmul := φ.ker.card_mul_index
    rw [hidx, Nat.card_eq_fintype_card (α := G')] at hmul; rw [← hmul, mul_comm]
  have hDcard : #D = k * Nat.card φ.ker := by
    have hpart := card_eq_sum_card_fiberwise (f := φ) (s := D) (t := S)
      (fun x hx ↦ (mem_filter.mp (mem_coe.mp hx)).2)
    have hcongr : ∀ b ∈ S, #(D.filter fun x ↦ φ x = b) = Nat.card φ.ker := by
      intro b hb
      have hfeq : (D.filter fun x ↦ φ x = b) = univ.filter fun x ↦ φ x = b := by
        ext x; simp only [D, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hb, h⟩⟩
      rw [hfeq]; exact card_fiber_eq_card_ker hφ b
    rw [sum_congr rfl hcongr, sum_const, hS.card, smul_eq_mul] at hpart; exact hpart
  have hdiff : ∀ g : G', addDiffCount D D g = addDiffCount S S (φ g) * Nat.card φ.ker := by
    intro g
    rw [addDiffCount_eq_card_filter_add_mem, addDiffCount_eq_card_filter_add_mem]
    let T : Finset G' := D.filter fun y ↦ g + y ∈ D
    let U : Finset G := S.filter fun b ↦ φ g + b ∈ S
    have hpart := card_eq_sum_card_fiberwise (f := φ) (s := T) (t := U) (by
      intro y hy; rw [mem_coe, mem_filter, mem_filter, mem_filter] at hy
      exact mem_coe.mpr (mem_filter.mpr ⟨hy.1.2, by simpa [map_add] using hy.2.2⟩))
    have hcongr : ∀ b ∈ U, #(T.filter fun y ↦ φ y = b) = Nat.card φ.ker := by
      intro b hb; rw [mem_filter] at hb
      have hfeq : (T.filter fun y ↦ φ y = b) = univ.filter fun y ↦ φ y = b := by
        ext y; simp only [T, D, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hb.1, by rw [map_add, h]; exact hb.2⟩, h⟩⟩
      rw [hfeq]; exact card_fiber_eq_card_ker hφ b
    rw [sum_congr rfl hcongr, sum_const, smul_eq_mul] at hpart; exact hpart
  rw [isDivisibleDifferenceSet_iff]
  refine ⟨inferInstance, hG', rfl, hDcard, fun g _ ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
  · rw [hdiff g, AddMonoidHom.mem_ker.mp hgN, addDiffCount_self_zero, hS.card]
  · have hφg : φ g ≠ 0 := fun h0 ↦ hgN (AddMonoidHom.mem_ker.mpr h0)
    rw [hdiff g, (isDifferenceSet_iff_addDiffCount.mp hS).2.2 (φ g) hφg]

/-- **Theorem 3.1 (``)**: If `S` is an `(m, k, l)`-difference set in `G` and `H` is any
(possibly non-abelian) finite additive group of order `h`, then `S ×ˢ Finset.univ` is an
`(m, h, k * h, k * h, l * h)`-divisible difference set in `G × H` relative to
`AddMonoidHom.ker (AddMonoidHom.fst G H)`. -/
theorem isDivisibleDifferenceSet_prod_univ {G H : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H]
    {m k l h : ℕ} {S : Finset G} (hS : S.IsDifferenceSet m k l) (hH : Fintype.card H = h) :
    (S ×ˢ (univ : Finset H)).IsDivisibleDifferenceSet
      m h (k * h) (k * h) (l * h) (AddMonoidHom.ker (AddMonoidHom.fst G H)) := by
  have hsurj : Function.Surjective (AddMonoidHom.fst G H) := fun x ↦ ⟨(x, 0), rfl⟩
  have hpre : (univ : Finset (G × H)).filter (fun p ↦ AddMonoidHom.fst G H p ∈ S) =
      S ×ˢ (univ : Finset H) := by
    ext ⟨a, b⟩; simp only [mem_filter, mem_univ, true_and, mem_product, and_true]; rfl
  have hker : Nat.card (AddMonoidHom.fst G H).ker = h := by
    let e : H ≃+ (AddMonoidHom.fst G H).ker :=
      { toFun := fun y ↦ ⟨(0, y), rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := by rintro ⟨⟨a, b⟩, hab⟩; cases hab; rfl
        map_add' := fun _ _ ↦ by ext <;> simp }
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, hH]
  have hres := isDivisibleDifferenceSet_preimage_of_surjective hsurj hS
  rwa [hpre, hker] at hres

/-- Existential formulation of Theorem 3.1: an `(m, k, l)`-difference set in `G` and a finite
additive group `H` of order `h` yield an `(m, h, k * h, k * h, l * h)`-DDS in `G × H`. -/
theorem exists_dds_prod_of_ds {G H : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H]
    {m k l h : ℕ} (hS : ∃ S : Finset G, S.IsDifferenceSet m k l) (hH : Fintype.card H = h) :
    ∃ (D : Finset (G × H)) (N : AddSubgroup (G × H)),
      D.IsDivisibleDifferenceSet m h (k * h) (k * h) (l * h) N := by
  rcases hS with ⟨S, hS⟩
  exact ⟨S ×ˢ univ, _, isDivisibleDifferenceSet_prod_univ hS hH⟩

end Theorem31AndPullback

section Example170DDS

private lemma castHom_85_eq_zero_iff (y : ZMod 170) :
    ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85) y = 0 ↔ y = 0 ∨ y = 85 := by
  rw [ZMod.castHom_apply]
  constructor
  · intro hy
    have h85 : 85 ∣ y.val := by
      rw [← ZMod.natCast_zmod_val y, ZMod.cast_natCast (by decide : 85 ∣ 170),
        ZMod.natCast_eq_zero_iff] at hy
      exact hy
    rcases h85 with ⟨k, hk⟩
    have hlt : 85 * k < 170 := hk ▸ y.val_lt
    have hk2 : k < 2 := by omega
    interval_cases k
    · exact Or.inl (ZMod.val_injective 170 (by rw [hk]; decide))
    · exact Or.inr (ZMod.val_injective 170 (by rw [hk]; decide))
  · rintro (rfl | rfl) <;> decide

private lemma zmultiples_85_eq_ker :
    AddSubgroup.zmultiples (85 : ZMod 170) =
      (ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85)).toAddMonoidHom.ker := by
  ext x
  rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    castHom_85_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : (2 : ℤ) • (85 : ZMod 170) = 0 := by decide
    have heq : k • (85 : ZMod 170) = (k % 2) • (85 : ZMod 170) := by
      conv_lhs => rw [← Int.ediv_mul_add_emod k 2]
      rw [add_smul, mul_smul, h2, smul_zero, zero_add]
    rw [heq]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1 <;> [exact Or.inl (by simp [h0]);
      exact Or.inr (by simp [h1])]
  · rintro (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- Analysis of Example 3.10 of `[AMC]`: for any `21`-element lift `A ⊆ ZMod 170` of an
`(85, 21, 5)`-difference set `S ⊆ ZMod 85` under the natural projection `ZMod 170 →+ ZMod 85`,
`D = A ∪ A.image (· + 85)` is an `(85, 2, 42, 42, 10)`-divisible difference set relative to
`AddSubgroup.zmultiples (85 : ZMod 170)` (`{0, 85}`), so `85` occurs `42` times as a difference
while every element outside `{0, 85}` occurs `10` times. -/
theorem example_170_dds_involution_count
    {S : Finset (ZMod 85)} (hS : S.IsDifferenceSet 85 21 5)
    {A : Finset (ZMod 170)} (hA_card : #A = 21)
    (hA_img : A.image (ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85)) = S) :
    let D : Finset (ZMod 170) := A ∪ A.image (· + 85)
    Disjoint A (A.image (· + 85)) ∧
      D.IsDivisibleDifferenceSet 85 2 42 42 10 (AddSubgroup.zmultiples (85 : ZMod 170)) ∧
      addDiffCount D D 85 = 42 ∧
      ∀ g : ZMod 170, g ≠ 0 → g ≠ 85 → addDiffCount D D g = 10 := by
  intro D
  let π : ZMod 170 →+ ZMod 85 := (ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85)).toAddMonoidHom
  have hπ_inj : Set.InjOn π A := by
    refine Finset.card_image_iff.mp ?_
    change #(A.image (ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85))) = #A
    rw [hA_img, hS.card, hA_card]
  have hdisj : Disjoint A (A.image (· + 85)) := by
    rw [Finset.disjoint_left]
    intro x hxA hximg
    rcases mem_image.mp hximg with ⟨a, ha, rfl⟩
    have hπ85 : π 85 = 0 := by decide
    have hπeq : π (a + 85) = π a := by rw [map_add, hπ85, add_zero]
    have haeq : a + 85 = a := hπ_inj hxA ha hπeq
    have h85_0 : (85 : ZMod 170) = 0 := add_left_cancel (haeq.trans (add_zero a).symm)
    exact absurd h85_0 (by decide)
  have hπ_surj : Function.Surjective π := ZMod.castHom_surjective (by decide : 85 ∣ 170)
  have hker_eq : π.ker = AddSubgroup.zmultiples (85 : ZMod 170) := zmultiples_85_eq_ker.symm
  have hker_card : Nat.card π.ker = 2 := by
    rw [hker_eq, Nat.card_zmultiples, addOrderOf_eq_iff (by decide)]; decide
  have hD_pre : D = univ.filter fun x : ZMod 170 ↦ π x ∈ S := by
    ext x; simp only [D, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (hx | ⟨a, ha, rfl⟩)
      · exact hA_img ▸ mem_image_of_mem _ hx
      · have hπ85 : π 85 = 0 := by decide
        rw [map_add, hπ85, add_zero, ← hA_img]; exact mem_image_of_mem _ ha
    · intro hx
      rw [← hA_img, mem_image] at hx
      rcases hx with ⟨a, ha, hax⟩
      change π a = π x at hax
      have hdiff : x - a ∈ π.ker := by rw [AddMonoidHom.mem_ker, map_sub, hax, sub_self]
      change ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85) (x - a) = 0 at hdiff
      rcases (castHom_85_eq_zero_iff (x - a)).mp hdiff with h0 | h85
      · exact Or.inl ((sub_eq_zero.mp h0).symm ▸ ha)
      · exact Or.inr ⟨a, ha, by rw [← h85, add_sub_cancel]⟩
  have hdds :
      D.IsDivisibleDifferenceSet 85 2 42 42 10 (AddSubgroup.zmultiples (85 : ZMod 170)) := by
    have hpre := isDivisibleDifferenceSet_preimage_of_surjective hπ_surj hS
    rw [← hD_pre, hker_card, hker_eq] at hpre
    simpa using hpre
  refine ⟨hdisj, hdds, hdds.addDiffCount_eq_of_mem (by decide) (AddSubgroup.mem_zmultiples 85),
    fun g hg0 hg85 ↦ hdds.addDiffCount_eq_of_notMem fun hg ↦ ?_⟩
  rw [zmultiples_85_eq_ker, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, castHom_85_eq_zero_iff] at hg
  exact hg.elim hg0 hg85

/-- Explicit witness of an `(85, 2, 42, 42, 10)`-DDS in `ZMod 170` obtained by lifting the Singer
hyperplane `(85, 21, 5)`-difference set in `ZMod 85`. -/
theorem exists_dds_zmod_170 :
    ∃ D : Finset (ZMod 170),
      D.IsDivisibleDifferenceSet 85 2 42 42 10 (AddSubgroup.zmultiples (85 : ZMod 170)) := by
  let S : Finset (ZMod 85) := singerHyperplaneDiffSet 4 4
  have hq4 : IsPrimePow 4 := by
    simpa using (Nat.prime_two.isPrimePow.pow (by decide : 2 ≠ 0))
  have hS : S.IsDifferenceSet 85 21 5 := by
    convert isDifferenceSet_singerHyperplaneDiffSet hq4 (d := 4) (by decide)
  let ι : ZMod 85 → ZMod 170 := fun i ↦ (i.val : ZMod 170)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    have ha : a.val < 170 := lt_trans a.val_lt (by decide)
    have hb : b.val < 170 := lt_trans b.val_lt (by decide)
    dsimp [ι] at hval
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact ZMod.val_injective 85 hval
  let A : Finset (ZMod 170) := S.image ι
  have hA_card : #A = 21 := by rw [card_image_of_injective S hι_inj, hS.card]
  have hA_img : A.image (ZMod.castHom (by decide : 85 ∣ 170) (ZMod 85)) = S := by
    ext x; simp only [A, mem_image]
    exact ⟨by rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩; simpa [ι] using hy,
      fun hx ↦ ⟨ι x, ⟨x, hx, rfl⟩, by simp [ι]⟩⟩
  exact ⟨A ∪ A.image (· + 85), (example_170_dds_involution_count hS hA_card hA_img).2.1⟩

end Example170DDS

section Result3Star

/-- **Result 3\*** (generalized without superfluous coprimality or `h ≤ e` hypotheses):
for every prime power `q`, `e > 0` dividing `q - 1`, `d ≥ 3`, and `h > 0`, there exists a
divisible difference set in `ZMod ((q ^ d - 1) / e) × ZMod h` with parameters
`m = (q ^ d - 1) / (q - 1)`, `n = (h * (q - 1)) / e`,
`k = λ₁ = (h * (q ^ (d - 1) - 1)) / e`, and `λ₂ = (h * (q ^ (d - 2) - 1)) / e`. -/
theorem result3_star {q e d h : ℕ} (hq : IsPrimePow q) (he : 0 < e)
    (hqm : q ≡ 1 [MOD e]) (hd : 3 ≤ d) (hh : 0 < h) :
    have : NeZero ((q ^ d - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
    have : NeZero h := ⟨hh.ne'⟩
    ∃ (D : Finset (ZMod ((q ^ d - 1) / e) × ZMod h))
      (N : AddSubgroup (ZMod ((q ^ d - 1) / e) × ZMod h)),
      D.IsDivisibleDifferenceSet
        ((q ^ d - 1) / (q - 1)) ((h * (q - 1)) / e)
        ((h * (q ^ (d - 1) - 1)) / e) ((h * (q ^ (d - 1) - 1)) / e)
        ((h * (q ^ (d - 2) - 1)) / e) N := by
  have : NeZero ((q ^ d - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
  have : NeZero h := ⟨hh.ne'⟩
  have hq1 : 1 < q := hq.one_lt
  let m := (q ^ d - 1) / (q - 1)
  have : NeZero m := neZero_singerHyperplaneOrder hq (by omega)
  have hm_pos : 0 < m := NeZero.pos m
  have hdvd_e : e ∣ q - 1 := dvd_sub_one_of_modEq hq1.le hqm
  have hdvd_qd : q - 1 ∣ q ^ d - 1 := by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 d
  have hm_dvd : m ∣ (q ^ d - 1) / e := by
    refine ⟨(q - 1) / e, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left he
    calc
      e * ((q ^ d - 1) / e) = q ^ d - 1 := Nat.mul_div_cancel' (hdvd_e.trans hdvd_qd)
      _ = (q - 1) * m := (Nat.mul_div_cancel' hdvd_qd).symm
      _ = (e * ((q - 1) / e)) * m := by rw [Nat.mul_div_cancel' hdvd_e]
      _ = e * (m * ((q - 1) / e)) := by ring
  let φ : ZMod ((q ^ d - 1) / e) × ZMod h →+ ZMod m :=
    (ZMod.castHom hm_dvd (ZMod m)).toAddMonoidHom.comp
      (AddMonoidHom.fst (ZMod ((q ^ d - 1) / e)) (ZMod h))
  have hφ_surj : Function.Surjective φ := by
    intro y; rcases ZMod.castHom_surjective hm_dvd y with ⟨x, rfl⟩; exact ⟨(x, 0), rfl⟩
  have hker_card : Nat.card φ.ker = (h * (q - 1)) / e := by
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
    have hidx : φ.ker.index = m := by
      rw [AddSubgroup.index_eq_card, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card,
        ZMod.card m]
    have hmul := φ.ker.card_mul_index
    rw [hidx, Nat.card_eq_fintype_card (α := ZMod ((q ^ d - 1) / e) × ZMod h),
      Fintype.card_prod, ZMod.card, ZMod.card] at hmul
    have hprod_eq : m * ((h * (q - 1)) / e) = ((q ^ d - 1) / e) * h := by
      rw [← mul_div_left_eq_singer_mul_scale hq1 he hqm, mul_comm h (q ^ d - 1)]
      apply Nat.eq_of_mul_eq_mul_left he
      rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_left (hdvd_e.trans hdvd_qd) h), ← mul_assoc,
        Nat.mul_div_cancel' (hdvd_e.trans hdvd_qd)]
    rw [← hprod_eq, mul_comm (Nat.card φ.ker) m] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm_pos hmul
  have hres := isDivisibleDifferenceSet_preimage_of_surjective hφ_surj
    (isDifferenceSet_singerHyperplaneDiffSet hq (d := d) (by omega))
  rw [hker_card, ← mul_div_left_eq_singer_mul_scale hq1 he hqm,
    ← mul_div_left_eq_singer_mul_scale hq1 he hqm] at hres
  exact ⟨_, φ.ker, hres⟩

/-- **Result 3\*** in the exact formulation of Section 3 of Buratti and Jungnickel (`[AMC]`
parameters with `Nat.Coprime d e` and `1 ≤ h ≤ e`). -/
theorem result3_star_paper {q e d h : ℕ} (hq : IsPrimePow q) (he : 0 < e)
    (hqm : q ≡ 1 [MOD e]) (hd : 3 ≤ d) (_hcop : Nat.Coprime d e)
    (hh₁ : 1 ≤ h) (_hh₂ : h ≤ e) :
    have : NeZero ((q ^ d - 1) / e) := neZero_div_pow_sub_one hq hqm (by omega)
    have : NeZero h := ⟨by omega⟩
    ∃ (D : Finset (ZMod ((q ^ d - 1) / e) × ZMod h))
      (N : AddSubgroup (ZMod ((q ^ d - 1) / e) × ZMod h)),
      D.IsDivisibleDifferenceSet
        ((q ^ d - 1) / (q - 1)) ((h * (q - 1)) / e)
        ((h * (q ^ (d - 1) - 1)) / e) ((h * (q ^ (d - 1) - 1)) / e)
        ((h * (q ^ (d - 2) - 1)) / e) N :=
  result3_star hq he hqm hd (by omega)

end Result3Star

end Papers.arxiv_2103_00646
