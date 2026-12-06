module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11535.Preliminaries
public import Papers.arxiv_2101_11535.VitalCubic

/-!
# Quadratic Binomial-Type Relative Trace APN Functions, Family F3, and Corollary 1

Formalization of the quadratic-binomial relative trace construction (`arXiv:2101.11535v1`,
Section 3.2): Remark on Family F3 (line 577), Remark on `Γ` and Open Problems 2–3 (lines 614–638),
and Corollary 1 (lines 652–730), together with non-vacuity and formalization-note
witnesses over `GaloisField 2 2` and `GaloisField 2 6`.

## Main declarations

- **Family F3 (`binomialTypeF3_*`)**: `binomialTypeF3_coeff_notMem_subFieldHalf`,
  `binomialTypeF3_coeff_surjective`, `binomialTypeF3_mul_inv_eq`,
  `binomialTypeF3_pow_mul_inv_eq`, `binomialTypeF3_mul_pow_inv_eq`,
  `binomialTypeF3_isEAEquiv`, `not_binomialTypeF3_eq_literal_galoisField_two_two`,
  `not_binomialTypeF3_mul_inv_eq_literal_galoisField_two_two`.
- **Set `Γ` and Open Problems 2–3**: `gammaSetOne` (`_def`, `mem_gammaSetOne`),
  `gammaSetTwo` (`_def`, `mem_gammaSetTwo`), `gammaSet` (`_def`, `mem_gammaSet`),
  `f3_cubic_no_roots_of_mem_gammaSetOne`, `f3_cubic_no_roots_of_mem_gammaSetTwo`,
  `f3_cubic_no_roots_of_mem_gammaSet`, `f3_cubic_no_roots_normOne_of_mem_gammaSet`,
  `OpenProblemTwo` (`_def`, `_iff`), `OpenProblemTwoFromFive` (`_def`, `_iff`),
  `IsRootFreeProjectivePoly` (`_def`, `_iff`, `isRootFreeProjectivePoly_vitalOne`,
  `isRootFreeProjectivePoly_vitalTwo`), `gammaSet_empty_one`, `gammaSet_empty_three`,
  `not_openProblemTwo`.
- **Corollary 1 APN families**: `binomialType_isAPN_1`, `binomialType_isAPN_2`,
  `binomialType_isAPN`, `exists_binomialType_isAPN_galoisField_two_two`.

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.2, Remark on family F3 (line 577): `binomialTypeF3_*`,
    `not_binomialTypeF3_eq_literal_galoisField_two_two`.
  - Section 3.2, Remark on `Γ` and Open Problems 2–3 (lines 614–638): `gammaSet*`,
    `f3_cubic_no_roots_*`, `OpenProblemTwo`, `OpenProblemTwoFromFive`,
    `IsRootFreeProjectivePoly`, `isRootFreeProjectivePoly_vital*`, `not_openProblemTwo`.
  - Section 3.2, Corollary 1 (lines 652–730): `binomialType_isAPN*`.

## Formalization notes

1. Remark F3 (`main.tex`, line 577): states that setting `i = m, c = 0, g = 1` makes
   `binomialPairFn m a m s b 0 1 e x` equal `a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m)) * x ^ (2 ^ m + 1)
   + ...`; raw equality fails (`not_binomialTypeF3_eq_literal_galoisField_two_two`), as does
   scaling by `a⁻¹` (`not_binomialTypeF3_mul_inv_eq_literal_galoisField_two_two`), whereas applying
   the `𝔽₂`-linear automorphism `y ↦ a⁻¹ * y ^ (2 ^ m)` yields the exact F3 polynomial and
   `Function.IsEAEquiv` (`binomialTypeF3_pow_mul_inv_eq`, `binomialTypeF3_isEAEquiv`).
2. Remark / Open Problem 2 (`main.tex`, lines 628–630): line 628 writes "empty" for "nonempty",
   and Open Problem 2 fails at `m = 1` and `m = 3` (`gammaSet_empty_one`, `gammaSet_empty_three`,
   `not_openProblemTwo`), requiring `m ≥ 5` (`OpenProblemTwoFromFive`).
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

section BinomialHelpers

private lemma pos_of_card_two_pow_two_mul' {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) : 0 < m := by
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hlt : 1 < Nat.card E := Finite.one_lt_card; rw [hE] at hlt
  by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, mul_zero, pow_zero] at hlt; omega

private lemma pow_two_pow_sq_eq_self' {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, pow_two_pow_mul_two_eq_self hE]

private lemma add_pow_two_pow' {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma pow_two_pow_add_mul_eq {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (k : ℕ) (x : E) :
    (x ^ (k * 2 ^ m)) ^ (2 ^ m) = x ^ k := by
  rw [← pow_mul, mul_assoc, ← pow_add, ← two_mul, mul_comm k, pow_mul,
    pow_two_pow_mul_two_eq_self hE]

private lemma pow_two_pow_sub_one_mul {E : Type*} [Field E] {m : ℕ} (x : E) :
    x ^ (2 ^ m - 1) * x = x ^ (2 ^ m) := by
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow m 2 (by decide))]

private lemma pow_two_mul_two_pow_sub_one_eq_of_mem {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} {k : E} (hk : k ∈ subFieldHalf E m) (hk0 : k ≠ 0) :
    k ^ (2 * 2 ^ m - 1) = k := by
  have hpos : 1 ≤ 2 * 2 ^ m := by have := Nat.one_le_pow m 2 (by decide); omega
  apply mul_right_cancel₀ hk0
  rw [← pow_succ, Nat.sub_add_cancel hpos, two_mul, pow_add, mem_subFieldHalf.mp hk]

private lemma inv_pow_two_pow_of_norm_one {E : Type*} [Field E] {m : ℕ} {v : E}
    (hv : v ^ (2 ^ m + 1) = 1) : v ^ (2 ^ m) = v⁻¹ := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hv; exact zero_ne_one hv
  apply mul_right_cancel₀ hv0; rw [← pow_succ, hv, inv_mul_cancel₀ hv0]

private lemma pow_two_mul_two_pow_sub_one_eq_inv_cube {E : Type*} [Field E] {m : ℕ} {v : E}
    (hv : v ^ (2 ^ m + 1) = 1) : v ^ (2 * 2 ^ m - 1) = v⁻¹ ^ 3 := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hv; exact zero_ne_one hv
  have hpos : 1 ≤ 2 * 2 ^ m := by have := Nat.one_le_pow m 2 (by decide); omega
  apply mul_right_cancel₀ hv0
  rw [← pow_succ, Nat.sub_add_cancel hpos, two_mul, pow_add, inv_pow_two_pow_of_norm_one hv,
    inv_pow]; field_simp [hv0]

private lemma inv_cube_pow_two_pow {E : Type*} [Field E] {m : ℕ} {v : E}
    (hv : v ^ (2 ^ m + 1) = 1) : (v⁻¹ ^ 3) ^ (2 ^ m) = v ^ 3 := by
  rw [inv_pow, inv_pow, pow_right_comm, inv_pow_two_pow_of_norm_one hv, inv_pow, inv_inv]

private lemma add_sq_ne_zero_of_ne' {E : Type*} [Field E] [CharP E 2] {x : E}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x + x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : x * (x + 1) = 0) with rfl | h1
  · exact hx0 rfl
  · exact hx1 (CharTwo.add_eq_zero.mp h1)

private lemma polar_decomp_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {u : E} (hu : u ≠ 0) :
    ∃ k v : E, k ∈ subFieldHalf E m ∧ k ≠ 0 ∧ v ^ (2 ^ m + 1) = 1 ∧ u = k * v := by
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hfinK : Finite (subFieldHalf E m) := Subtype.finite
  have hquad : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  obtain ⟨k, v, hk0, hv_norm, huv⟩ := exists_mul_relNorm_one_of_ne_zero (subFieldHalf E m) hu
  rw [natCard_subFieldHalf hE] at hv_norm
  exact ⟨(k : E), v, k.2, Subtype.coe_ne_coe.mpr hk0, hv_norm, huv⟩

private lemma galoisField_two_two_witness :
    ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ∉ subFieldHalf (GaloisField 2 2) 1 ∧
      ¬ IsCube ω ∧ ω + ω ^ 2 = 1 := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, hω0, hω_card, _⟩ := FiniteField.Williams.exists_roots_card_eq_one_galoisField_two_two
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hfc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hcard]; decide
  have hnot_sub : ω ∉ subFieldHalf (GaloisField 2 2) 1 := by
    intro hm; rcases mem_bot_of_mem_subFieldHalf_one.mp hm with rfl | rfl
    · exact hω0 rfl
    · rw [map_one, FiniteField.Williams.roots_X_pow_three_add_X_add_one_galoisField_two_two,
        Multiset.card_zero] at hω_card; omega
  have hnc : ¬ IsCube ω := by
    intro hc; obtain ⟨u, hu⟩ := isCube_iff.mp hc
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hω0 hu.symm
    have hu3 : u ^ 3 = 1 := by simpa [hfc] using FiniteField.pow_card_sub_one_eq_one u hu0
    exact hnot_sub ((hu.symm.trans hu3) ▸ (subFieldHalf (GaloisField 2 2) 1).one_mem)
  have htr : ω + ω ^ 2 = 1 := by
    have h4 : ω ^ 4 = ω := by simpa [hfc] using FiniteField.pow_card ω
    rcases mul_eq_zero.mp (by grind : (ω + ω ^ 2) * (ω + ω ^ 2 + 1) = 0) with h0 | h1
    · exfalso; apply hnot_sub; rw [mem_subFieldHalf, pow_one]
      exact (CharTwo.add_eq_zero.mp h0).symm
    · exact CharTwo.add_eq_zero.mp h1
  exact ⟨ω, hω0, hnot_sub, hnc, htr⟩

end BinomialHelpers

section FamilyF3

/-- When `Nat.card E = 2 ^ (2 * m)` and `a, b ∉ subFieldHalf E m`, the F3 coefficient
`a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))` lies outside `subFieldHalf E m`. -/
theorem binomialTypeF3_coeff_notMem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) {a b : E}
    (ha : a ∉ subFieldHalf E m) (hb : b ∉ subFieldHalf E m) :
    a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m)) ∉ subFieldHalf E m := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ (subFieldHalf E m).zero_mem)
  have htr0 : b + b ^ (2 ^ m) ≠ 0 := by
    rw [← relTraceHalf_apply]; exact relTraceHalf_eq_zero_iff_mem_subFieldHalf.not.mpr hb
  have htr_mem : b + b ^ (2 ^ m) ∈ subFieldHalf E m := by
    rw [← relTraceHalf_apply]; exact relTraceHalf_mem_subFieldHalf hE b
  have haq_not : a ^ (2 ^ m - 1) ∉ subFieldHalf E m := by
    intro hmem
    have hq : (a ^ (2 ^ m - 1)) ^ (2 ^ m) = a ^ (2 ^ m - 1) := mem_subFieldHalf.mp hmem
    have ha_ne1 : a ^ (2 ^ m - 1) ≠ 1 := fun h1 ↦
      ha (by rw [mem_subFieldHalf, ← pow_two_pow_sub_one_mul a, h1, one_mul])
    have hsq : (a ^ (2 ^ m - 1)) ^ 2 = 1 := by
      have hmul : ((a ^ (2 ^ m - 1)) ^ (2 ^ m) * a ^ (2 ^ m - 1)) * (a ^ (2 ^ m) * a) =
          1 * (a ^ (2 ^ m) * a) := by
        calc ((a ^ (2 ^ m - 1)) ^ (2 ^ m) * a ^ (2 ^ m - 1)) * (a ^ (2 ^ m) * a)
            = (a ^ (2 ^ m - 1) * a) ^ (2 ^ m) * (a ^ (2 ^ m - 1) * a) := by rw [mul_pow]; ring
          _ = (a ^ (2 ^ m)) ^ (2 ^ m) * a ^ (2 ^ m) := by rw [pow_two_pow_sub_one_mul]
          _ = 1 * (a ^ (2 ^ m) * a) := by rw [pow_two_pow_sq_eq_self' hE, one_mul, mul_comm]
      have h1 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ ha0) ha0) hmul
      rwa [hq, ← pow_two] at h1
    exact ha_ne1 (CharTwo.sq_inj.mp (by simpa only [one_pow] using hsq))
  intro hprod
  exact haq_not (by simpa only [mul_div_cancel_right₀ _ htr0] using
    (subFieldHalf E m).div_mem hprod htr_mem)

/-- Every element `d ∉ subFieldHalf E m` can be written as `a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))`
for some `a ∉ subFieldHalf E m` and `b ∉ subFieldHalf E m`. -/
theorem binomialTypeF3_coeff_surjective {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {d : E} (hd : d ∉ subFieldHalf E m) :
    ∃ a b : E, a ∉ subFieldHalf E m ∧ b ∉ subFieldHalf E m ∧
      a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m)) = d := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hm : 0 < m := pos_of_card_two_pow_two_mul' hE
  have hfin : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ (subFieldHalf E m).zero_mem)
  let t : E := (d * d ^ (2 ^ m)) ^ (2 ^ (m - 1))
  have ht_mem : t ∈ subFieldHalf E m := by
    rw [mem_subFieldHalf]; dsimp only [t]
    rw [← pow_mul, mul_comm (2 ^ (m - 1)), pow_mul, mul_pow, pow_two_pow_sq_eq_self' hE, mul_comm]
  have ht_sq : t ^ 2 = d * d ^ (2 ^ m) := by
    dsimp only [t]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, mul_pow,
      pow_two_pow_sq_eq_self' hE, mul_comm (d ^ (2 ^ m))]
  have ht0 : t ≠ 0 := fun ht ↦ by
    rw [ht, zero_pow two_ne_zero] at ht_sq; exact mul_ne_zero hd0 (pow_ne_zero _ hd0) ht_sq.symm
  let u : E := d / t; have hu0 : u ≠ 0 := div_ne_zero hd0 ht0
  have hu_norm : u ^ (2 ^ m + 1) = 1 := by
    dsimp only [u]; rw [div_pow, pow_succ, pow_succ, mem_subFieldHalf.mp ht_mem, ← pow_two,
      ht_sq, mul_comm (d ^ (2 ^ m))]; exact div_self (mul_ne_zero hd0 (pow_ne_zero _ hd0))
  have hu_ne1 : u ≠ 1 := fun hu1 ↦ hd ((div_eq_one_iff_eq ht0).mp hu1 ▸ ht_mem)
  have hu1_ne0 : 1 + u ≠ 0 := fun h0 ↦ hu_ne1 (CharTwo.add_eq_zero.mp h0).symm
  let a : E := (1 + u)⁻¹; have ha0 : a ≠ 0 := inv_ne_zero hu1_ne0
  have haq : a ^ (2 ^ m) = u * a := by
    dsimp only [a]; rw [inv_pow, add_pow_two_pow', one_pow, inv_pow_two_pow_of_norm_one hu_norm]
    field_simp [hu0, hu1_ne0]; grind
  have ha_pow : a ^ (2 ^ m - 1) = u :=
    mul_right_cancel₀ ha0 (by rw [pow_two_pow_sub_one_mul, haq])
  have ha_not : a ∉ subFieldHalf E m := fun ham ↦
    hu_ne1 (mul_right_cancel₀ ha0 (by rw [← haq, mem_subFieldHalf.mp ham, one_mul]))
  have hfinK : Finite (subFieldHalf E m) := Subtype.finite
  have hquad : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  obtain ⟨b, hb⟩ := FiniteField.trace_surjective (K := subFieldHalf E m) (L := E) ⟨t, ht_mem⟩
  have htr_b : b + b ^ (2 ^ m) = t := by
    rw [← relTraceHalf_apply, relTraceHalf_eq_algebraTrace hE, hb]
  have hb_not : b ∉ subFieldHalf E m := by
    rw [← relTraceHalf_eq_zero_iff_mem_subFieldHalf, relTraceHalf_apply, htr_b]; exact ht0
  exact ⟨a, b, ha_not, hb_not, by rw [ha_pow, htr_b, div_mul_cancel₀ d ht0]⟩

private lemma binomialPairFn_f3_expand {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (a : E) (s : ℕ) (b e x : E) :
    binomialPairFn m a m s b 0 1 e x =
      a * (b + b ^ (2 ^ m)) * x ^ (2 ^ m + 1) +
        a ^ (2 ^ m) * (x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) +
          e * x ^ (2 ^ s * 2 ^ m + 1) + e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m)) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [binomialPairFn_apply, relativeTracePairFn_apply, relTraceHalf_apply, relTraceHalf_apply]
  have hxpow1 : (x ^ (2 ^ m + 1)) ^ (2 ^ m) = x ^ (2 ^ m + 1) := by
    rw [pow_succ, mul_pow, pow_two_pow_sq_eq_self' hE, mul_comm]
  have hxpow2 : (x ^ (2 ^ (s + m) + 1)) ^ (2 ^ m) = x ^ (2 ^ s + 2 ^ m) := by
    rw [pow_succ, pow_add, mul_pow, pow_two_pow_add_mul_eq hE, ← pow_add]
  rw [zero_mul, add_zero, one_mul, mul_pow, hxpow1, add_pow_two_pow', mul_pow, ← pow_mul,
    hxpow2, show 2 ^ (s + m) + 1 = 2 ^ s * 2 ^ m + 1 by rw [pow_add]]; ring

/-- Direct scaling of `binomialPairFn m a m s b 0 1 e x` by `a⁻¹` places `a ^ (2 ^ m - 1)` on the
second relative-trace term. -/
theorem binomialTypeF3_mul_inv_eq {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ≠ 0) (s : ℕ) (b e x : E) :
    a⁻¹ * binomialPairFn m a m s b 0 1 e x =
      (b + b ^ (2 ^ m)) * x ^ (2 ^ m + 1) +
        a ^ (2 ^ m - 1) * (x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) +
          e * x ^ (2 ^ s * 2 ^ m + 1) + e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m)) := by
  rw [binomialPairFn_f3_expand hE, mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha, one_mul,
    ← mul_assoc, ← pow_two_pow_sub_one_mul a, mul_comm (a ^ (2 ^ m - 1)) a, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul]

/-- Applying `y ↦ a⁻¹ * y ^ (2 ^ m)` to `binomialPairFn m a m s b 0 1 e x` recovers the exact
family F3 polynomial with coefficient `a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))`. -/
theorem binomialTypeF3_pow_mul_inv_eq {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ≠ 0) (s : ℕ) (b e x : E) :
    a⁻¹ * (binomialPairFn m a m s b 0 1 e x) ^ (2 ^ m) =
      (a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))) * x ^ (2 ^ m + 1) +
        x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) +
        e * x ^ (2 ^ s * 2 ^ m + 1) + e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [binomialPairFn_f3_expand hE, add_pow_two_pow', mul_pow, mul_pow, mul_pow,
    pow_two_pow_sq_eq_self' hE]
  have htr1 : (b + b ^ (2 ^ m)) ^ (2 ^ m) = b + b ^ (2 ^ m) := by
    rw [add_pow_two_pow', pow_two_pow_sq_eq_self' hE, add_comm]
  have htr2 : (x ^ (2 ^ m + 1)) ^ (2 ^ m) = x ^ (2 ^ m + 1) := by
    rw [pow_succ, mul_pow, pow_two_pow_sq_eq_self' hE, mul_comm]
  have htr3 : (x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) + e * x ^ (2 ^ s * 2 ^ m + 1) +
      e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m)) ^ (2 ^ m) =
      x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) + e * x ^ (2 ^ s * 2 ^ m + 1) +
        e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m) := by
    rw [add_pow_two_pow', add_pow_two_pow', add_pow_two_pow', mul_pow, mul_pow,
      pow_two_pow_add_mul_eq hE, pow_two_pow_sq_eq_self' hE,
      show (x ^ (2 ^ s * 2 ^ m + 1)) ^ (2 ^ m) = x ^ (2 ^ s + 2 ^ m) by
        rw [pow_succ, mul_pow, pow_two_pow_add_mul_eq hE, ← pow_add],
      show (x ^ (2 ^ s + 2 ^ m)) ^ (2 ^ m) = x ^ (2 ^ s * 2 ^ m + 1) by
        rw [pow_add, mul_pow, ← pow_mul, pow_two_pow_sq_eq_self' hE, pow_succ]]; ring
  rw [htr1, htr2, htr3, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← pow_two_pow_sub_one_mul a, mul_comm (a ^ (2 ^ m - 1)) a, ← mul_assoc, inv_mul_cancel₀ ha,
    one_mul, one_mul]; ring

/-- Scaling `binomialPairFn m a m s b 0 1 e x` by `(a ^ (2 ^ m))⁻¹` yields the family F3
polynomial with coefficient `(a ^ (2 ^ m)) ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))`. -/
theorem binomialTypeF3_mul_pow_inv_eq {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ≠ 0) (s : ℕ) (b e x : E) :
    (a ^ (2 ^ m))⁻¹ * binomialPairFn m a m s b 0 1 e x =
      ((a ^ (2 ^ m)) ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))) * x ^ (2 ^ m + 1) +
        x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) +
        e * x ^ (2 ^ s * 2 ^ m + 1) + e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m) := by
  have haq0 : a ^ (2 ^ m) ≠ 0 := pow_ne_zero _ ha
  rw [binomialPairFn_f3_expand hE, mul_add]
  have ha_eq : (a ^ (2 ^ m))⁻¹ * a = (a ^ (2 ^ m)) ^ (2 ^ m - 1) := by
    nth_rw 2 [← pow_two_pow_sq_eq_self' hE a]
    rw [← pow_two_pow_sub_one_mul (a ^ (2 ^ m)), mul_comm ((a ^ (2 ^ m)) ^ (2 ^ m - 1)),
      ← mul_assoc, inv_mul_cancel₀ haq0, one_mul]
  rw [show (a ^ (2 ^ m))⁻¹ * (a * (b + b ^ (2 ^ m)) * x ^ (2 ^ m + 1)) =
      ((a ^ (2 ^ m))⁻¹ * a) * (b + b ^ (2 ^ m)) * x ^ (2 ^ m + 1) by ring, ha_eq,
    inv_mul_cancel_left₀ haq0]; ring

/-- `binomialPairFn m a m s b 0 1 e` is EA-equivalent over `ZMod 2` to the family F3
polynomial with leading coefficient `a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))`. -/
theorem binomialTypeF3_isEAEquiv {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {a : E} (ha : a ≠ 0) (s : ℕ) (b e : E) :
    Function.IsEAEquiv (binomialPairFn m a m s b 0 1 e) fun x : E ↦
      (a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))) * x ^ (2 ^ m + 1) +
        x ^ (2 ^ s + 1) + x ^ ((2 ^ s + 1) * 2 ^ m) +
        e * x ^ (2 ^ s * 2 ^ m + 1) + e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  let L₂lin : E ≃ₗ[ZMod 2] E :=
    { toFun := fun y ↦ (a * y) ^ (2 ^ m), invFun := fun y ↦ a⁻¹ * y ^ (2 ^ m)
      left_inv := fun y ↦ by
        dsimp only; rw [mul_pow, mul_pow, pow_two_pow_sq_eq_self' hE, pow_two_pow_sq_eq_self' hE,
          inv_mul_cancel_left₀ ha]
      right_inv := fun y ↦ by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, pow_two_pow_sq_eq_self' hE]
      map_add' := fun y₁ y₂ ↦ by rw [mul_add, add_pow_two_pow']
      map_smul' := fun c y ↦ by
        fin_cases c
        · change (a * (0 : ZMod 2) • y) ^ (2 ^ m) = (0 : ZMod 2) • (a * y) ^ (2 ^ m)
          simp [zero_pow (pow_ne_zero m two_ne_zero)]
        · change (a * (1 : ZMod 2) • y) ^ (2 ^ m) = (1 : ZMod 2) • (a * y) ^ (2 ^ m); simp }
  refine ⟨AffineEquiv.refl (ZMod 2) E, L₂lin.toAffineEquiv, 0, fun x ↦ ?_⟩
  simp only [AffineEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv, FunLike.coe_zero,
    Pi.zero_apply, add_zero]
  change binomialPairFn m a m s b 0 1 e x =
    (a * ((a ^ (2 ^ m - 1) * (b + b ^ (2 ^ m))) * x ^ (2 ^ m + 1) + x ^ (2 ^ s + 1) +
      x ^ ((2 ^ s + 1) * 2 ^ m) + e * x ^ (2 ^ s * 2 ^ m + 1) +
      e ^ (2 ^ m) * x ^ (2 ^ s + 2 ^ m))) ^ (2 ^ m)
  rw [← binomialTypeF3_pow_mul_inv_eq hE ha s b e x, mul_inv_cancel_left₀ ha,
    pow_two_pow_sq_eq_self' hE]

/-- Over `GaloisField 2 2`, with `a, b ∉ subFieldHalf (GaloisField 2 2) 1`, unscaled
`binomialPairFn 1 a 1 1 b 0 1 e 1` does not equal
`(a ^ (2 ^ 1 - 1) * (b + b ^ 2)) * 1 ^ 3 + ...` without applying the linear output automorphism
`y ↦ a⁻¹ * y ^ (2 ^ m)`. -/
theorem not_binomialTypeF3_eq_literal_galoisField_two_two :
    ∃ a b e : GaloisField 2 2,
      a ∉ subFieldHalf (GaloisField 2 2) 1 ∧ b ∉ subFieldHalf (GaloisField 2 2) 1 ∧
      binomialPairFn 1 a 1 1 b 0 1 e 1 ≠
        (a ^ (2 ^ 1 - 1) * (b + b ^ (2 ^ 1))) * (1 : GaloisField 2 2) ^ (2 ^ 1 + 1) +
          (1 : GaloisField 2 2) ^ (2 ^ 1 + 1) + (1 : GaloisField 2 2) ^ ((2 ^ 1 + 1) * 2 ^ 1) +
          e * (1 : GaloisField 2 2) ^ (2 ^ 1 * 2 ^ 1 + 1) +
          e ^ (2 ^ 1) * (1 : GaloisField 2 2) ^ (2 ^ 1 + 2 ^ 1) := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, hω0, hω_not, _, htr⟩ := galoisField_two_two_witness
  refine ⟨ω, ω, ω, hω_not, hω_not, ?_⟩
  rw [binomialPairFn_f3_expand hcard ω 1 ω ω 1]
  simp only [pow_one, one_pow, mul_one, CharTwo.add_self_eq_zero, zero_add, htr]
  intro heq
  exact hω0 (by grind)

/-- Over `GaloisField 2 2`, direct inverse scaling `a⁻¹ * binomialPairFn 1 a 1 1 b 0 1 0 1` need
not equal `(a ^ 1 * (b + b ^ 2)) * 1 ^ 3 + ...` without the additional Frobenius twist. -/
theorem not_binomialTypeF3_mul_inv_eq_literal_galoisField_two_two :
    ∃ a b : GaloisField 2 2, a ≠ 0 ∧
      a⁻¹ * binomialPairFn 1 a 1 1 b 0 1 0 1 ≠
        (a ^ (2 ^ 1 - 1) * (b + b ^ (2 ^ 1))) * (1 : GaloisField 2 2) ^ (2 ^ 1 + 1) +
          (1 : GaloisField 2 2) ^ (2 ^ 1 + 1) + (1 : GaloisField 2 2) ^ ((2 ^ 1 + 1) * 2 ^ 1) +
          0 * (1 : GaloisField 2 2) ^ (2 ^ 1 * 2 ^ 1 + 1) +
          (0 : GaloisField 2 2) ^ (2 ^ 1) * (1 : GaloisField 2 2) ^ (2 ^ 1 + 2 ^ 1) := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, hω0, hω_not, _, htr⟩ := galoisField_two_two_witness
  refine ⟨ω, ω, hω0, ?_⟩
  rw [binomialTypeF3_mul_inv_eq hcard hω0 1 ω 0 1]
  simp only [pow_one, one_pow, add_zero, mul_one, zero_pow two_ne_zero, htr]
  intro heq; have h1ω : ω = 1 := by grind
  exact hω_not (h1ω ▸ (subFieldHalf (GaloisField 2 2) 1).one_mem)

end FamilyF3

section GammaAndOpenProblems

/-- First component of `Γ`: nonzero `A ∈ subFieldHalf E m` arising as `vitalAOne m x`. -/
@[expose]
def gammaSetOne (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) : Set E :=
  {A : E | A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
    ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalAOne m x}
/-- Set-level unfolding of `gammaSetOne`. -/
theorem gammaSetOne_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) :
    gammaSetOne E m = {A : E | A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
      ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalAOne m x} := rfl
/-- Membership characterization for `gammaSetOne`. -/
@[simp, grind =] theorem mem_gammaSetOne {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} {A : E} : A ∈ gammaSetOne E m ↔ A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
      ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalAOne m x := Iff.rfl

/-- Second component of `Γ`: nonzero `A ∈ subFieldHalf E m` arising as `vitalATwo m x`. -/
@[expose]
def gammaSetTwo (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) : Set E :=
  {A : E | A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
    ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalATwo m x}
/-- Set-level unfolding of `gammaSetTwo`. -/
theorem gammaSetTwo_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) :
    gammaSetTwo E m = {A : E | A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
      ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalATwo m x} := rfl
/-- Membership characterization for `gammaSetTwo`. -/
@[simp, grind =] theorem mem_gammaSetTwo {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} {A : E} : A ∈ gammaSetTwo E m ↔ A ∈ subFieldHalf E m ∧ A ≠ 0 ∧
      ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalATwo m x := Iff.rfl

/-- The set `Γ = gammaSetOne E m ∪ gammaSetTwo E m` producing root-free normalized cubics. -/
@[expose]
def gammaSet (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) : Set E :=
  gammaSetOne E m ∪ gammaSetTwo E m
/-- Set-level unfolding of `gammaSet`. -/
theorem gammaSet_def (E : Type*) [Field E] [Algebra (ZMod 2) E] (m : ℕ) :
    gammaSet E m = gammaSetOne E m ∪ gammaSetTwo E m := rfl
/-- Membership characterization for `gammaSet`. -/
@[simp, grind =] theorem mem_gammaSet {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ} {A : E} :
    A ∈ gammaSet E m ↔ A ∈ gammaSetOne E m ∨ A ∈ gammaSetTwo E m := Iff.rfl

private lemma f3_cubic_no_roots_of_vital {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    {A B : E} (hAmem : A ∈ subFieldHalf E m) (hA0 : A ≠ 0)
    (hvital : ∀ y : E, A * y ^ 3 + B * y ^ 2 + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0) :
    ∀ y : E, y ^ 3 + (B / A) * y ^ 2 + (B / A) ^ (2 ^ m) * y + 1 ≠ 0 := by
  have hAq : A ^ (2 ^ m) = A := mem_subFieldHalf.mp hAmem
  intro y hy; apply hvital y
  calc A * y ^ 3 + B * y ^ 2 + B ^ (2 ^ m) * y + A ^ (2 ^ m)
      = A * (y ^ 3 + (B / A) * y ^ 2 + (B / A) ^ (2 ^ m) * y + 1) := by
        rw [div_pow, hAq]; field_simp [hA0]
    _ = 0 := by rw [hy, mul_zero]

/-- Any `A ∈ gammaSetOne E m` produces `x` with `d = vitalBOne x / A` and root-free F3 cubic. -/
theorem f3_cubic_no_roots_of_mem_gammaSetOne {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {A : E} (hA : A ∈ gammaSetOne E m) :
    ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalAOne m x ∧
      ∀ y : E, y ^ 3 + (vitalBOne x / A) * y ^ 2 + (vitalBOne x / A) ^ (2 ^ m) * y + 1 ≠ 0 := by
  obtain ⟨hAmem, hA0, x, hx_not, hc, rfl⟩ := mem_gammaSetOne.mp hA
  exact ⟨x, hx_not, hc, rfl, f3_cubic_no_roots_of_vital hAmem hA0
    (vital_no_roots_1 hodd hE (fun h ↦ hx_not (h ▸ (subFieldHalf E m).zero_mem))
      (fun h ↦ hx_not (h ▸ (subFieldHalf E m).one_mem)) hc)⟩

/-- Any `A ∈ gammaSetTwo E m` produces `x` with `d = vitalBTwo x / A` and root-free F3 cubic. -/
theorem f3_cubic_no_roots_of_mem_gammaSetTwo {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {A : E} (hA : A ∈ gammaSetTwo E m) :
    ∃ x : E, x ∉ subFieldHalf E m ∧ ¬ IsCube (x + x ^ 2) ∧ A = vitalATwo m x ∧
      ∀ y : E, y ^ 3 + (vitalBTwo x / A) * y ^ 2 + (vitalBTwo x / A) ^ (2 ^ m) * y + 1 ≠ 0 := by
  obtain ⟨hAmem, hA0, x, hx_not, hc, rfl⟩ := mem_gammaSetTwo.mp hA
  exact ⟨x, hx_not, hc, rfl, f3_cubic_no_roots_of_vital hAmem hA0
    (vital_no_roots_2 hodd hE (fun h ↦ hx_not (h ▸ (subFieldHalf E m).zero_mem))
      (fun h ↦ hx_not (h ▸ (subFieldHalf E m).one_mem)) hc)⟩

/-- Any `A ∈ gammaSet E m` yields `d : E` with `y ^ 3 + d * y ^ 2 + d ^ (2 ^ m) * y + 1 ≠ 0`. -/
theorem f3_cubic_no_roots_of_mem_gammaSet {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {A : E} (hA : A ∈ gammaSet E m) :
    ∃ d : E, ∀ y : E, y ^ 3 + d * y ^ 2 + d ^ (2 ^ m) * y + 1 ≠ 0 := by
  rcases mem_gammaSet.mp hA with h1 | h2
  · obtain ⟨x, _, _, _, hy⟩ := f3_cubic_no_roots_of_mem_gammaSetOne hodd hE h1; exact ⟨_, hy⟩
  · obtain ⟨x, _, _, _, hy⟩ := f3_cubic_no_roots_of_mem_gammaSetTwo hodd hE h2; exact ⟨_, hy⟩

/-- Any `A ∈ gammaSet E m` yields `d : E` whose F3 cubic has no norm-one roots. -/
theorem f3_cubic_no_roots_normOne_of_mem_gammaSet {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {A : E} (hA : A ∈ gammaSet E m) :
    ∃ d : E, ∀ y : E, y ^ (2 ^ m + 1) = 1 →
      y ^ 3 + d * y ^ 2 + d ^ (2 ^ m) * y + 1 ≠ 0 := by
  obtain ⟨d, hd⟩ := f3_cubic_no_roots_of_mem_gammaSet hodd hE hA; exact ⟨d, fun y _ ↦ hd y⟩

/-- Nonemptiness of `gammaSet (GaloisField 2 (2 * m)) m` for all positive odd `m` (refuted at
`m = 1` and `m = 3` by `not_openProblemTwo`; see `OpenProblemTwoFromFive`). -/
@[expose]
def OpenProblemTwo : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty
/-- Unfolding of `OpenProblemTwo`. -/
theorem openProblemTwo_def :
    OpenProblemTwo =
      (∀ m : ℕ, 0 < m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty) := rfl
/-- Equivalence characterization of `OpenProblemTwo`. -/
@[simp, grind =]
theorem openProblemTwo_iff :
    OpenProblemTwo ↔
      ∀ m : ℕ, 0 < m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty := Iff.rfl

/-- Nonemptiness of `gammaSet (GaloisField 2 (2 * m)) m` for all odd `m ≥ 5`. -/
@[expose]
def OpenProblemTwoFromFive : Prop :=
  ∀ m : ℕ, 5 ≤ m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty
/-- Unfolding of `OpenProblemTwoFromFive`. -/
theorem openProblemTwoFromFive_def :
    OpenProblemTwoFromFive =
      (∀ m : ℕ, 5 ≤ m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty) := rfl
/-- Equivalence characterization of `OpenProblemTwoFromFive`. -/
@[simp, grind =]
theorem openProblemTwoFromFive_iff :
    OpenProblemTwoFromFive ↔
      ∀ m : ℕ, 5 ≤ m → Odd m → (gammaSet (GaloisField 2 (2 * m)) m).Nonempty := Iff.rfl

/-- Root-free projective polynomial predicate:
`A * y ^ (2 ^ i + 1) + B * y ^ (2 ^ i) + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0` for all `y : E`. -/
@[expose]
def IsRootFreeProjectivePoly {E : Type*} [Field E] (m i : ℕ) (A B : E) : Prop :=
  ∀ y : E, A * y ^ (2 ^ i + 1) + B * y ^ (2 ^ i) + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0
/-- Unfolding of `IsRootFreeProjectivePoly`. -/
theorem isRootFreeProjectivePoly_def {E : Type*} [Field E] (m i : ℕ) (A B : E) :
    IsRootFreeProjectivePoly m i A B =
      (∀ y : E, A * y ^ (2 ^ i + 1) + B * y ^ (2 ^ i) + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0) := rfl
/-- Equivalence characterization of `IsRootFreeProjectivePoly`. -/
@[simp, grind =]
theorem isRootFreeProjectivePoly_iff {E : Type*} [Field E] (m i : ℕ) (A B : E) :
    IsRootFreeProjectivePoly m i A B ↔
      ∀ y : E, A * y ^ (2 ^ i + 1) + B * y ^ (2 ^ i) + B ^ (2 ^ m) * y + A ^ (2 ^ m) ≠ 0 :=
  Iff.rfl

/-- Explicit `i = 1` solution `(vitalAOne m x, vitalBOne x)` to `IsRootFreeProjectivePoly m 1`
when `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and `¬ IsCube (x + x ^ 2)`. -/
theorem isRootFreeProjectivePoly_vitalOne {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hc : ¬ IsCube (x + x ^ 2)) :
    IsRootFreeProjectivePoly m 1 (vitalAOne m x) (vitalBOne x) := by
  rw [isRootFreeProjectivePoly_iff]
  intro y
  simpa [pow_one] using vital_no_roots_1 hodd hE hx0 hx1 hc y

/-- Explicit `i = 1` solution `(vitalATwo m x, vitalBTwo x)` to `IsRootFreeProjectivePoly m 1`
when `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `x ≠ 0, 1`, and `¬ IsCube (x + x ^ 2)`. -/
theorem isRootFreeProjectivePoly_vitalTwo {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hc : ¬ IsCube (x + x ^ 2)) :
    IsRootFreeProjectivePoly m 1 (vitalATwo m x) (vitalBTwo x) := by
  rw [isRootFreeProjectivePoly_iff]
  intro y
  simpa [pow_one] using vital_no_roots_2 hodd hE hx0 hx1 hc y

/-- At `m = 1` (`|E| = 4`), `gammaSet E 1 = ∅`. -/
theorem gammaSet_empty_one {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 1)) : gammaSet E 1 = ∅ := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [Set.eq_empty_iff_forall_notMem]
  have hno_x : ∀ x : E, x ∉ subFieldHalf E 1 → IsCube (x + x ^ 2) := fun x hx ↦ by
    have h4 : x ^ 4 = x := by simpa using pow_two_pow_mul_two_eq_self hE x
    rcases mul_eq_zero.mp (by grind : (x ^ 2 + x) * (x ^ 2 + x + 1) = 0) with h0 | h1
    · exfalso; apply hx; rw [mem_subFieldHalf, pow_one]; exact CharTwo.add_eq_zero.mp h0
    · have hc1 : x + x ^ 2 = 1 := by grind
      rw [hc1]; exact IsCube.one
  intro A hA
  rcases mem_gammaSet.mp hA with h1 | h2
  · obtain ⟨_, _, x, hx, hc, _⟩ := mem_gammaSetOne.mp h1; exact hc (hno_x x hx)
  · obtain ⟨_, _, x, hx, hc, _⟩ := mem_gammaSetTwo.mp h2; exact hc (hno_x x hx)

/-- At `m = 3` (`|E| = 64`), `gammaSet E 3 = ∅`. -/
theorem gammaSet_empty_three {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 3)) : gammaSet E 3 = ∅ := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hodd : Odd 3 := ⟨1, rfl⟩
  rw [Set.eq_empty_iff_forall_notMem]; intro A hA
  have hc_pow4 : ∀ x : E, (x + x ^ (2 ^ 3)) + (x + x ^ 2) + (x + x ^ 2) ^ 2 =
      (x + x ^ 2) ^ 4 := fun x ↦ by
    rw [CharTwo.add_sq, show ((x + x ^ 2) ^ 4) = ((x + x ^ 2) ^ 2) ^ 2 by ring,
      CharTwo.add_sq, CharTwo.add_sq]; grind
  have hcube_of_pow7 : ∀ {x : E}, (x + x ^ 2) ^ 7 = 1 → IsCube (x + x ^ 2) := fun {x} hc7 ↦ by
    have hc8 : (x + x ^ 2) ^ 8 = x + x ^ 2 := by
      rw [show (x + x ^ 2) ^ 8 = (x + x ^ 2) ^ 7 * (x + x ^ 2) by ring, hc7, one_mul]
    exact isCube_of_mem_subFieldHalf hodd hE (mem_subFieldHalf.mpr (by simpa using hc8))
  have hc63_of : ∀ {x : E}, x ∉ subFieldHalf E 3 → (x + x ^ 2) ≠ 0 ∧ (x + x ^ 2) ^ 63 = 1 := by
    intro x hx
    have hc0 := add_sq_ne_zero_of_ne' (fun h : x = 0 ↦ hx (h ▸ (subFieldHalf E 3).zero_mem))
      (fun h : x = 1 ↦ hx (h ▸ (subFieldHalf E 3).one_mem))
    refine ⟨hc0, mul_right_cancel₀ hc0 ?_⟩
    rw [← pow_succ, one_mul]; simpa using pow_two_pow_mul_two_eq_self hE (x + x ^ 2)
  rcases mem_gammaSet.mp hA with h1 | h2
  · obtain ⟨hAmem, hA0, x, hx_not, hc, rfl⟩ := mem_gammaSetOne.mp h1
    obtain ⟨hc0, hc63⟩ := hc63_of hx_not; set c := x + x ^ 2
    have hA7 : (vitalAOne 3 x) ^ 7 = 1 :=
      mul_right_cancel₀ hA0 (by rw [← pow_succ, one_mul]; exact mem_subFieldHalf.mp hAmem)
    rw [vitalAOne_apply, hc_pow4, show c ^ 2 / c ^ (2 * 2 ^ 3) * c ^ 4 = c ^ 6 / c ^ 16 by ring,
      div_pow, div_eq_one_iff_eq (pow_ne_zero 7 (pow_ne_zero 16 hc0)), ← pow_mul, ← pow_mul] at hA7
    have hc49 : c ^ 49 = c ^ 42 := by
      calc c ^ 49 = c ^ 63 * c ^ 49 := by rw [hc63, one_mul]
        _ = c ^ (16 * 7) := by ring
        _ = c ^ (6 * 7) := hA7.symm
        _ = c ^ 42 := by ring
    exact hc (hcube_of_pow7 (by
      calc c ^ 7 = c ^ 63 * c ^ 7 := by rw [hc63, one_mul]
        _ = c ^ 21 * c ^ 49 := by ring
        _ = c ^ 21 * c ^ 42 := by rw [hc49]
        _ = c ^ 63 := by ring
        _ = 1 := hc63))
  · obtain ⟨hAmem, hA0, x, hx_not, hc, rfl⟩ := mem_gammaSetTwo.mp h2
    obtain ⟨hc0, hc63⟩ := hc63_of hx_not; set c := x + x ^ 2
    have hA7 : (vitalATwo 3 x) ^ 7 = 1 :=
      mul_right_cancel₀ hA0 (by rw [← pow_succ, one_mul]; exact mem_subFieldHalf.mp hAmem)
    rw [vitalATwo_apply, hc_pow4, show (c ^ 4 / c ^ (2 ^ 3)) = c ^ 4 / c ^ 8 by rfl,
      div_pow, div_eq_one_iff_eq (pow_ne_zero 7 (pow_ne_zero 8 hc0)), ← pow_mul, ← pow_mul] at hA7
    have hc28 : c ^ 28 = 1 := mul_left_cancel₀ (show c ^ 63 ≠ 0 by rw [hc63]; exact one_ne_zero)
      (by calc c ^ 63 * c ^ 28 = c ^ 35 * c ^ (8 * 7) := by ring
            _ = c ^ 35 * c ^ (4 * 7) := by rw [hA7]
            _ = c ^ 63 * 1 := by ring)
    exact hc (hcube_of_pow7 (by
      calc c ^ 7 = c ^ 7 * (c ^ 28) ^ 2 := by rw [hc28, one_pow, mul_one]
        _ = c ^ 63 := by ring
        _ = 1 := hc63))

/-- Disproof of `OpenProblemTwo`: the unrestricted conjecture fails at `m = 1` (and `m = 3`). -/
theorem not_openProblemTwo : ¬ OpenProblemTwo := fun h ↦
  Set.not_nonempty_empty (gammaSet_empty_one (GaloisField.card 2 2 two_ne_zero) ▸
    h 1 Nat.zero_lt_one ⟨0, rfl⟩)

end GammaAndOpenProblems

section CorollaryOne

private lemma pow_two_pow_sub_one_eq_div {E : Type*} [Field E] {m : ℕ}
    {x : E} (hx : x ≠ 0) : x ^ (2 * 2 ^ m - 2) = x ^ (2 * 2 ^ m) / x ^ 2 := by
  have hge : 2 ≤ 2 * 2 ^ m := by have := Nat.one_le_pow m 2 (by decide); omega
  rw [eq_div_iff (pow_ne_zero 2 hx), ← pow_add, Nat.sub_add_cancel hge]

private lemma isCube_of_alpha_div {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {α b d x : E}
    (hα_mem : α ∈ subFieldHalf E m) (hb_eq : b = α / (d ^ 3 * (x + x ^ 2)))
    (hc : IsCube (x + x ^ 2)) : IsCube b := by
  rw [hb_eq]
  exact (isCube_of_mem_subFieldHalf hodd hE hα_mem).div ((isCube_iff.mpr ⟨d, rfl⟩).mul hc)

private lemma polar_relTrace_eq_zero {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {u A B : E} (hu0 : u ≠ 0)
    (hmem : u * A + u ^ (2 * 2 ^ m - 1) * B ∈ subFieldHalf E m) :
    ∃ v : E, v ≠ 0 ∧ v ^ (2 ^ m + 1) = 1 ∧
      (v * A + v ^ (2 * 2 ^ m - 1) * B) + (v * A + v ^ (2 * 2 ^ m - 1) * B) ^ (2 ^ m) = 0 := by
  obtain ⟨k, v, hk_mem, hk0, hv_norm, huv⟩ := polar_decomp_subFieldHalf hE hu0
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hv_norm; exact zero_ne_one hv_norm
  rw [huv, mul_pow, pow_two_mul_two_pow_sub_one_eq_of_mem hk_mem hk0] at hmem
  have hfac : k * (v * A + v ^ (2 * 2 ^ m - 1) * B) ∈ subFieldHalf E m := by
    simpa only [mul_add, mul_assoc] using hmem
  have hv_mem : v * A + v ^ (2 * 2 ^ m - 1) * B ∈ subFieldHalf E m := by
    simpa only [mul_div_cancel_left₀ _ hk0] using (subFieldHalf E m).div_mem hfac hk_mem
  refine ⟨v, hv0, hv_norm, ?_⟩
  rw [← relTraceHalf_apply, relTraceHalf_eq_zero_iff_mem_subFieldHalf]; exact hv_mem

private lemma corollary_x_pow_helpers {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    x ^ (4 * 2 ^ m) = (x ^ (2 ^ m)) ^ 4 ∧
      (x + x ^ 4) ^ (2 ^ m) = x ^ (2 ^ m) + (x ^ (2 ^ m)) ^ 4 ∧
      (x + x ^ (4 * 2 ^ m)) ^ (2 ^ m) = x ^ (2 ^ m) + x ^ 4 ∧
      (x + x ^ 2) ^ (2 ^ m) = x ^ (2 ^ m) + (x ^ (2 ^ m)) ^ 2 :=
  ⟨by rw [mul_comm 4 (2 ^ m), pow_mul],
   by rw [add_pow_two_pow', ← pow_mul, mul_comm 4 (2 ^ m), pow_mul],
   by rw [add_pow_two_pow', mul_comm 4 (2 ^ m), pow_mul, pow_right_comm,
        pow_two_pow_sq_eq_self' hE],
   by rw [add_pow_two_pow', ← pow_mul, mul_comm 2 (2 ^ m), pow_mul]⟩

/-- When `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `a ∉ subFieldHalf E m`, and `¬ IsCube b`, the
cubic-binomial relative trace pair `cubicBinomialPairFn m a b 1 (1 / b ^ (2 * 2 ^ m - 2)) 2` is
APN over `E`. -/
theorem binomialType_isAPN_1 {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b : E}
    (ha : a ∉ subFieldHalf E m) (hb : ¬ IsCube b) :
    Function.IsAPN (cubicBinomialPairFn m a b 1 (1 / b ^ (2 * 2 ^ m - 2)) 2) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ IsCube.zero)
  rw [isAPN_cubicBinomialPairFn_iff hE ha b 1 (1 / b ^ (2 * 2 ^ m - 2)) 2]
  intro d hd x hF hG
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hx0, hx1⟩
  set q := 2 ^ m; let c : E := x + x ^ 2; have hc0 : c ≠ 0 := add_sq_ne_zero_of_ne' hx0 hx1
  let α : E := b * d ^ 3 * c
  have hα0 : α ≠ 0 := mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 3 hd)) hc0
  have hb_eq : b = α / (d ^ 3 * c) := by dsimp only [α]; field_simp [hd, hc0]
  have hα_pow : α ^ (2 * q - 2) = 1 := by
    rw [pow_two_pow_sub_one_eq_div hα0, two_mul, pow_add, mem_subFieldHalf.mp hF, ← pow_two]
    exact div_self (pow_ne_zero 2 hα0)
  have he_eq : 1 / b ^ (2 * q - 2) = (d ^ 3 * c) ^ (2 * q - 2) := by
    rw [hb_eq, div_pow, hα_pow, one_div_one_div]
  let u : E := d ^ 5
  have hu_pow : d ^ (2 ^ (2 + m) + 1) * (d ^ 3) ^ (2 * q - 2) = u ^ (2 * q - 1) := by
    have hq1 : 1 ≤ q := Nat.one_le_pow m 2 (by decide)
    rw [← pow_mul, ← pow_add, pow_add 2 2 m, show 2 ^ 2 = 4 by rfl, show 2 ^ m = q from rfl]
    change d ^ (4 * q + 1 + 3 * (2 * q - 2)) = (d ^ 5) ^ (2 * q - 1)
    rw [← pow_mul]; congr 1; zify [show 2 ≤ 2 * q by omega, show 1 ≤ 2 * q by omega]; ring
  have hG' : u * (x + x ^ 4) + u ^ (2 * q - 1) * (c ^ (2 * q - 2) * (x + x ^ (4 * q))) ∈
      subFieldHalf E m := by
    rw [one_mul, show (2 ^ 2 : ℕ) = 4 by rfl, he_eq, mul_pow,
      show 2 ^ (2 + m) = 4 * q by rw [pow_add]; rfl] at hG
    rwa [show u * (x + x ^ 4) + u ^ (2 * q - 1) * (c ^ (2 * q - 2) * (x + x ^ (4 * q))) =
        d ^ (4 + 1) * (x + x ^ 4) +
          (d ^ 3) ^ (2 * q - 2) * c ^ (2 * q - 2) * d ^ (4 * q + 1) * (x + x ^ (4 * q)) by
      rw [← hu_pow]; dsimp only [u]; ring]
  obtain ⟨v, hv0, hv_norm, hT_eq0⟩ := polar_relTrace_eq_zero hE (pow_ne_zero 5 hd) hG'
  have hv_cubic : vitalAOne m x * (v ^ 2) ^ 3 + vitalBOne x * (v ^ 2) ^ 2 +
      (vitalBOne x) ^ q * v ^ 2 + (vitalAOne m x) ^ q = 0 := by
    obtain ⟨hxq4, hnum1, hnum2, hcq_eq⟩ := corollary_x_pow_helpers hE x
    have hc2q : c ^ (2 * q) = (c ^ q) ^ 2 := by rw [mul_comm 2 q, pow_mul]
    have hc2q_q : (c ^ (2 * q)) ^ q = c ^ 2 := by
      rw [two_mul, pow_add, mul_pow, pow_two_pow_sq_eq_self' hE, pow_two]
    have hmul := congrArg (fun t : E ↦ v ^ 3 * t) hT_eq0
    rw [mul_zero, pow_two_mul_two_pow_sub_one_eq_inv_cube hv_norm,
      pow_two_pow_sub_one_eq_div hc0, add_pow_two_pow', mul_pow, mul_pow, mul_pow, div_pow,
      inv_pow_two_pow_of_norm_one hv_norm, inv_cube_pow_two_pow hv_norm, hnum1, hnum2, hxq4, hc2q_q,
      show (c ^ 2) ^ q = (c ^ q) ^ 2 by rw [← pow_mul, mul_comm 2 q, pow_mul], hc2q] at hmul
    have hB1q : (vitalBOne x) ^ q = c ^ q + (c ^ q) ^ 2 := by
      rw [vitalBOne_apply, add_pow_two_pow']
      have hcdef : x + x ^ 2 = c := rfl; rw [hcdef, ← pow_mul, mul_comm 2 q, pow_mul]
    have hA1_eq : vitalAOne m x = c ^ 2 / (c ^ q) ^ 2 * (x ^ q + x ^ 4) := by
      rw [vitalAOne_apply, CharTwo.add_sq, mul_comm 2 q, pow_mul]; grind
    have hA1q_eq : (vitalAOne m x) ^ q = (c ^ q) ^ 2 / c ^ 2 * (x + (x ^ q) ^ 4) := by
      rw [hA1_eq, mul_pow, div_pow,
        show (c ^ 2) ^ q = (c ^ q) ^ 2 by rw [← pow_mul, mul_comm 2 q, pow_mul],
        show ((c ^ q) ^ 2) ^ q = c ^ 2 by
          rw [← pow_mul, mul_comm 2 q, pow_mul, pow_two_pow_sq_eq_self' hE],
        show (x ^ q + x ^ 4) ^ q = x + (x ^ q) ^ 4 by
          rw [add_pow_two_pow', pow_two_pow_sq_eq_self' hE, ← pow_mul, mul_comm 4 q, pow_mul]]
    rw [hA1q_eq, hA1_eq, hB1q, vitalBOne_apply]
    have hcdef : x + x ^ 2 = c := rfl
    rw [show (2 ^ m : ℕ) = q from rfl] at hmul
    rw [hcdef, ← hmul]; field_simp [hc0, hv0, pow_ne_zero q hc0]; rw [hcq_eq]; dsimp only [c]; grind
  have hcube_c : IsCube c := by
    by_contra hnc; exact vital_no_roots_1 hodd hE hx0 hx1 hnc (v ^ 2) hv_cubic
  exact hb (isCube_of_alpha_div hodd hE hF hb_eq hcube_c)

/-- When `Odd m`, `Nat.card E = 2 ^ (2 * m)`, `a ∉ subFieldHalf E m`, and `¬ IsCube b`, the
cubic-binomial relative trace pair `cubicBinomialPairFn m a b b b 2` is APN over `E`. -/
theorem binomialType_isAPN_2 {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b : E}
    (ha : a ∉ subFieldHalf E m) (hb : ¬ IsCube b) :
    Function.IsAPN (cubicBinomialPairFn m a b b b 2) := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ IsCube.zero)
  rw [isAPN_cubicBinomialPairFn_iff hE ha b b b 2]
  intro d hd x hF hG
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hx0, hx1⟩
  set q := 2 ^ m; let c : E := x + x ^ 2; have hc0 : c ≠ 0 := add_sq_ne_zero_of_ne' hx0 hx1
  let α : E := b * d ^ 3 * c; have hα_mem : α ∈ subFieldHalf E m := hF
  have hα0 : α ≠ 0 := mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 3 hd)) hc0
  have hb_eq : b = α / (d ^ 3 * c) := by dsimp only [α]; field_simp [hd, hc0]
  let μ : E := d ^ 2
  have hμ_pow : μ ^ (2 * q - 1) = d ^ (4 * q + 1) / d ^ 3 := by
    have hq1 : 1 ≤ q := Nat.one_le_pow m 2 (by decide)
    rw [eq_div_iff (pow_ne_zero 3 hd)]; dsimp only [μ]; rw [← pow_mul, ← pow_add]
    congr 1; zify [show 1 ≤ 2 * q by omega]; ring
  have hdivα : μ * ((x + x ^ 4) / c) + μ ^ (2 * q - 1) * ((x + x ^ (4 * q)) / c) ∈
      subFieldHalf E m := by
    rw [show (2 ^ 2 : ℕ) = 4 by rfl, show 2 ^ (2 + m) = 4 * q by rw [pow_add]; rfl, hb_eq] at hG
    have hG' : α * (μ * ((x + x ^ 4) / c) + μ ^ (2 * q - 1) * ((x + x ^ (4 * q)) / c)) ∈
        subFieldHalf E m := by
      rwa [show α * (μ * ((x + x ^ 4) / c) + μ ^ (2 * q - 1) * ((x + x ^ (4 * q)) / c)) =
          α / (d ^ 3 * c) * d ^ (4 + 1) * (x + x ^ 4) +
            α / (d ^ 3 * c) * d ^ (4 * q + 1) * (x + x ^ (4 * q)) by
        rw [hμ_pow]; dsimp only [μ]; field_simp [hd, hc0]; ring]
    simpa only [mul_div_cancel_left₀ _ hα0] using (subFieldHalf E m).div_mem hG' hα_mem
  obtain ⟨ν, hν0, hν_norm, hT_eq0⟩ := polar_relTrace_eq_zero hE (pow_ne_zero 2 hd) hdivα
  have hν_cubic : vitalATwo m x * (ν ^ 2) ^ 3 + vitalBTwo x * (ν ^ 2) ^ 2 +
      (vitalBTwo x) ^ q * ν ^ 2 + (vitalATwo m x) ^ q = 0 := by
    obtain ⟨hxq4, hnum1, hnum2, hcq_eq⟩ := corollary_x_pow_helpers hE x
    have hmul := congrArg (fun t : E ↦ ν ^ 3 * t) hT_eq0
    rw [mul_zero, pow_two_mul_two_pow_sub_one_eq_inv_cube hν_norm, add_pow_two_pow', mul_pow,
      mul_pow, div_pow, div_pow, inv_pow_two_pow_of_norm_one hν_norm, inv_cube_pow_two_pow hν_norm,
      hnum1, hnum2, hxq4] at hmul
    have hB2q : (vitalBTwo x) ^ q = 1 + c ^ q := by rw [vitalBTwo_apply, add_pow_two_pow', one_pow]
    have hA2_eq : vitalATwo m x = (x ^ q + x ^ 4) / c ^ q := by
      rw [vitalATwo_apply, CharTwo.add_sq]; grind
    have hA2q_eq : (vitalATwo m x) ^ q = (x + (x ^ q) ^ 4) / c := by
      rw [hA2_eq, div_pow, add_pow_two_pow', pow_two_pow_sq_eq_self' hE,
        pow_two_pow_sq_eq_self' hE,
        show (x ^ 4) ^ q = (x ^ q) ^ 4 by rw [← pow_mul, mul_comm 4 q, pow_mul]]
    rw [hA2q_eq, hA2_eq, hB2q, vitalBTwo_apply]
    have hcdef : x + x ^ 2 = c := rfl
    rw [show (2 ^ m : ℕ) = q from rfl] at hmul
    rw [hcdef, ← hmul]; field_simp [hc0, hν0, pow_ne_zero q hc0]; rw [hcq_eq]; dsimp only [c]; grind
  have hcube_c : IsCube c := by
    by_contra hnc; exact vital_no_roots_2 hodd hE hx0 hx1 hnc (ν ^ 2) hν_cubic
  exact hb (isCube_of_alpha_div hodd hE hF hb_eq hcube_c)

/-- Bundled APN theorem covering both infinite families of cubic-binomial relative trace pairs
`cubicBinomialPairFn m a b g e s` when `Odd m`, `Nat.card E = 2 ^ (2 * m)`, and
`a ∉ subFieldHalf E m`. -/
theorem binomialType_isAPN {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hodd : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b g e : E}
    (ha : a ∉ subFieldHalf E m)
    (hcond : (s = 2 ∧ ¬ IsCube b ∧ g = 1 ∧ e = 1 / b ^ (2 * 2 ^ m - 2)) ∨
      (s = 2 ∧ ¬ IsCube b ∧ g = b ∧ e = b)) :
    Function.IsAPN (cubicBinomialPairFn m a b g e s) := by
  rcases hcond with ⟨rfl, hb, rfl, rfl⟩ | ⟨rfl, hb, rfl, rfl⟩
  · exact binomialType_isAPN_1 hodd hE ha hb
  · exact binomialType_isAPN_2 hodd hE ha hb

/-- Joint non-vacuity witness on `GaloisField 2 2`: both cubic-binomial APN families are
simultaneously inhabited over `𝔽₄`. -/
theorem exists_binomialType_isAPN_galoisField_two_two :
    ∃ a b : GaloisField 2 2, a ∉ subFieldHalf (GaloisField 2 2) 1 ∧ ¬ IsCube b ∧
      Function.IsAPN (cubicBinomialPairFn 1 a b 1 (1 / b ^ (2 * 2 ^ 1 - 2)) 2) ∧
      Function.IsAPN (cubicBinomialPairFn 1 a b b b 2) := by
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ (2 * 1) := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, _, hω_not, hω_nc, _⟩ := galoisField_two_two_witness
  exact ⟨ω, ω, hω_not, hω_nc,
    binomialType_isAPN_1 ⟨0, rfl⟩ hcard hω_not hω_nc,
    binomialType_isAPN_2 ⟨0, rfl⟩ hcard hω_not hω_nc⟩

end CorollaryOne

end Papers.arxiv_2101_11535
