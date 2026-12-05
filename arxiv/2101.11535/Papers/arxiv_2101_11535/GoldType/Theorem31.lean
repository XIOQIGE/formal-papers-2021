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

public import Papers.arxiv_2101_11535.GoldType.CaseTwo

/-!
# Theorem 3.3 and Family F15 of APN Quadrinomials

Formalization of Theorem 3.3, Remark 3.8 (line 566) on the vacuity of item
`(iv)`, and Family F15 (`arXiv:2101.11535v1`):

1. **Theorem 3.3 cases `(i)`–`(vii)` and bundled form**: `goldType_isAPN_i`,
   `goldType_isAPN_iii`, erratum-repaired `goldType_isAPN_iv`, `goldType_isAPN_v`,
   `goldType_isAPN_vi`, `goldType_isAPN_vii`, and bundled `goldType_isAPN` (combining with
   `goldType_isAPN_ii`).
2. **Vacuity of item `(iv)`**: `not_exists_goldType_iv_params` (Remark 3.8, line 566).
3. **Family F15**: `goldType_f15_isAPN`, `not_isCube_of_isPrimitiveRoot`, and
   `goldType_f15_isAPN_of_isPrimitiveRoot`.

## Main declarations

- `goldType_isAPN_i`, `goldType_isAPN_iii`, `goldType_isAPN_iv`, `goldType_isAPN_v`,
  `goldType_isAPN_vi`, `goldType_isAPN_vii`, `goldType_isAPN`
- `not_exists_goldType_iv_params`
- `goldType_f15_isAPN`, `not_isCube_of_isPrimitiveRoot`, `goldType_f15_isAPN_of_isPrimitiveRoot`

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.1, Theorem 3.3 (lines 394–533): `goldType_isAPN_i`,
    `goldType_isAPN_iii`, `goldType_isAPN_iv`, `goldType_isAPN_v`, `goldType_isAPN_vi`,
    `goldType_isAPN_vii`, `goldType_isAPN`, `goldType_f15_isAPN`.
  - Section 3.1, Remark 3.8 (line 566): `not_exists_goldType_iv_params`.

## Formalization notes

- `main.tex`, line 403 (Theorem 3.3(iv)): prints
  `\frac{c}{b^{2^{2s}-2^s+1}} \in \mathbb{F}_{2^m}`, which fails for `m = 7, s = 5` over
  `𝔽_{2^{14}}`; lines 464, 474, 476, and 480 use the intended condition
  `\frac{c^{2^{2s}-2^s+1}}{b} \in \mathbb{F}_{2^m}^\ast` (`goldType_isAPN_iv`; vacuity in
  `not_exists_goldType_iv_params`, Remark 3.8, line 566).
-/

public section

namespace Papers.arxiv_2101_11535

open FiniteField

section Theorem31Helpers

private lemma pos_of_natCard_eq {E : Type*} [Field E] {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) :
    0 < m := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hlt : 1 < Nat.card E := Finite.one_lt_card
  rw [hE] at hlt; by_contra hm0
  rw [Nat.eq_zero_of_not_pos hm0, mul_zero, pow_zero] at hlt; omega

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma pow_two_pow_mul_eq_self {M : Type*} [Monoid M] {x : M} {d : ℕ}
    (hx : x ^ (2 ^ d) = x) (u : ℕ) : x ^ (2 ^ (d * u)) = x := by
  induction u with
  | zero => simp
  | succ u ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hx]

private lemma pow_two_pow_eq_of_modEq {E : Type*} [Field E] {m a b : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (hab : a ≡ b [MOD 2 * m]) (y : E) :
    y ^ (2 ^ a) = y ^ (2 ^ b) := by
  have hred : ∀ k : ℕ, y ^ (2 ^ k) = y ^ (2 ^ (k % (2 * m))) := fun k ↦ by
    have hmul := pow_two_pow_mul_eq_self (pow_two_pow_mul_two_eq_self hE y) (k / (2 * m))
    conv_lhs => rw [← Nat.div_add_mod k (2 * m), pow_add, pow_mul, hmul]
  rw [hred a, hred b, hab]

private lemma pow_two_pow_add_one_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hE : Nat.card E = 2 ^ (2 * m)) (x : E) :
    x ^ (2 ^ m + 1) ∈ subFieldHalf E m := by
  rw [mem_subFieldHalf, pow_succ, mul_pow, ← pow_mul, ← pow_add 2 m m, ← two_mul,
    pow_two_pow_mul_two_eq_self hE, mul_comm]

private lemma two_pow_odd_mod_three {k : ℕ} : 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [mul_add, mul_one, add_right_comm, pow_add, pow_two]; omega

private lemma two_pow_even_mod_three {k : ℕ} : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_two]; omega

private lemma three_dvd_two_pow_add_one_of_odd {s : ℕ} (hs : Odd s) : 3 ∣ 2 ^ s + 1 := by
  rcases hs with ⟨k, rfl⟩; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_odd_mod_three]

private lemma three_dvd_two_pow_two_mul_sub_two_pow_add_one {s : ℕ} (hs : Odd s) :
    3 ∣ 2 ^ (2 * s) - 2 ^ s + 1 := by
  rcases hs with ⟨k, rfl⟩; set a := 2 ^ (2 * (2 * k + 1)); set b := 2 ^ (2 * k + 1)
  have ha : a % 3 = 1 := two_pow_even_mod_three; have hb : b % 3 = 2 := two_pow_odd_mod_three
  have hle : b ≤ a := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero]; omega

private lemma three_dvd_two_pow_two_mul_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  set a := 2 ^ (2 * m); have ha : a % 3 = 1 := two_pow_even_mod_three
  have h1 : 1 ≤ a := Nat.one_le_pow _ 2 (by decide); rw [Nat.dvd_iff_mod_eq_zero]; omega

private lemma add_sq_ne_zero_of_ne_zero_of_ne_one {E : Type*} [Field E] [CharP E 2]
    {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x + x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : x * (x + 1) = 0) with rfl | h1
  · exact hx0 rfl
  · exact hx1 (CharTwo.add_eq_zero.mp h1)

private lemma isCube_of_prod_eq_one_of_isCube {E : Type*} [Field E] {d b c : E}
    (hprod : d ^ 3 * b * c = 1) (hc : IsCube c) : IsCube b := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hprod
  have hc0 : c ≠ 0 := by rintro rfl; simp at hprod
  have hb_eq : b = (d ^ 3 * c)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hc0)
    rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd0) hc0)]; linear_combination hprod
  rw [hb_eq]; exact (IsCube.mul ⟨d, rfl⟩ hc).inv

private lemma coprime_of_three_mul_modEq {m s : ℕ} (hs : 3 * s ≡ 1 [MOD 2 * m]) :
    Nat.Coprime s (2 * m) := by
  refine Nat.coprime_of_dvd fun p hp hps hpm ↦ ?_
  have h1 : 1 ≡ 0 [MOD p] :=
    (hs.of_dvd hpm).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hps 3))
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h1)

private lemma isCube_add_sq_of_div_mem_subFieldHalf {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hmem : (x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2) ∈ subFieldHalf E m) :
    IsCube (x + x ^ 2) := by
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have : Finite (subFieldHalf E m) := Subtype.finite
  have : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  refine bhk_isCube_add_sq_of_div_mem (subFieldHalf E m) (natCard_subFieldHalf hE) hm hx0 hx1 ?_
  rw [natCard_subFieldHalf hE]
  exact ⟨⟨_, hmem⟩, rfl⟩

private lemma div_pow_four_of_system {E : Type*} [Field E] [CharP E 2] {m s : ℕ}
    (hsm : s + 2 = m) {d x β b c : E} (hd0 : d ≠ 0) (hb0 : b ≠ 0) (hxx0 : x + x ^ 2 ≠ 0)
    (heq1 : d ^ 3 * b * (x ^ 2 + x) = 1) (heq2 : d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β) :
    (c ^ 4 / b) * ((x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2)) = β ^ 4 / d ^ (2 ^ m + 1) := by
  have hpow4 : (x ^ (2 ^ s) + x) ^ 4 = x ^ (2 ^ m) + x ^ 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_two_pow, ← pow_mul, ← pow_add, hsm]
  have hd_pow4 : (d ^ (2 ^ s + 1)) ^ 4 = d ^ (2 ^ m + 1) * d ^ 3 := by
    rw [← pow_mul, show (2 ^ s + 1) * 4 = (2 ^ m + 1) + 3 by rw [← hsm, pow_add]; ring, pow_add]
  have heq2_4 := congrArg (fun z : E ↦ z ^ 4) heq2
  rw [mul_pow, mul_pow, hd_pow4, hpow4] at heq2_4
  have hsub1 : d ^ 3 = (b * (x + x ^ 2))⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero hb0 hxx0)
    rw [inv_mul_cancel₀ (mul_ne_zero hb0 hxx0)]; linear_combination heq1
  rw [← heq2_4, hsub1]; field_simp [hb0, hd0, hxx0]

end Theorem31Helpers

section Theorem31

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`, `c ≠ 0`,
`Odd s`, `s = m - 2`, `¬ IsCube b`, and `c ^ 4 / b ∈ subFieldHalf E m`, the Gold-type pair
`goldPairFn m a b c s` is APN over `E`. -/
theorem goldType_isAPN_i {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs_odd : Odd s)
    (hs : s = m - 2) (hb_nc : ¬ IsCube b) (hcb : c ^ 4 / b ∈ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, hd0, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs_odd; exact Nat.not_odd_zero hs_odd
  have hxx0 : x + x ^ 2 ≠ 0 := add_sq_ne_zero_of_ne_zero_of_ne_one hx0 hx1
  have hdiv := div_pow_four_of_system (by omega : s + 2 = m) hd0 hb0 hxx0 heq1 heq2
  have hcb0 : c ^ 4 / b ≠ 0 := div_ne_zero (pow_ne_zero 4 hc0) hb0
  have hmem : (x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2) ∈ subFieldHalf E m := by
    rw [show (x ^ (2 ^ m) + x ^ 4) / (x + x ^ 2) =
      (β ^ 4 / d ^ (2 ^ m + 1)) / (c ^ 4 / b) by rw [← hdiv, mul_div_cancel_left₀ _ hcb0]]
    exact div_mem (div_mem (pow_mem hβ_mem 4) (pow_two_pow_add_one_mem_subFieldHalf hE d)) hcb
  have hcube_xx := isCube_add_sq_of_div_mem_subFieldHalf hm hE hx0 hx1 hmem
  rw [add_comm] at hcube_xx
  exact hb_nc (isCube_of_prod_eq_one_of_isCube heq1 hcube_xx)

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`, `c ≠ 0`,
`s = 3`, `¬ IsCube b`, and `c / b ^ 3 ∈ subFieldHalf E m`, `goldPairFn m a b c s` is APN. -/
theorem goldType_isAPN_iii {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs : s = 3)
    (hb_nc : ¬ IsCube b) (hcb : c / b ^ 3 ∈ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  subst s
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, _, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  let e : E := x + x ^ 2
  have he0 : e ≠ 0 := add_sq_ne_zero_of_ne_zero_of_ne_one hx0 hx1
  have hx8 : x ^ 8 + x = e + e ^ 2 + e ^ 4 := by
    dsimp only [e]
    have h4 : (x + x ^ 2) ^ 4 = x ^ 4 + x ^ 8 := by
      calc (x + x ^ 2) ^ 4 = ((x + x ^ 2) ^ 2) ^ 2 := by ring
        _ = (x ^ 2 + x ^ 4) ^ 2 := by rw [CharTwo.add_sq]; ring
        _ = x ^ 4 + x ^ 8 := by rw [CharTwo.add_sq]; ring
    rw [CharTwo.add_sq, h4]
    ring_nf; simp only [CharTwo.two_eq_zero (R := E), mul_zero, add_zero]
  have heq2' : (c / b ^ 3) * ((e + e ^ 2 + e ^ 4) / e ^ 3) = β := by
    have heq1_3 := congrArg (fun z : E ↦ z ^ 3) heq1
    rw [one_pow, mul_pow, mul_pow, ← pow_mul] at heq1_3
    have hd9 : d ^ 9 = (b ^ 3 * e ^ 3)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hb0) (pow_ne_zero 3 he0))
      rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 3 hb0) (pow_ne_zero 3 he0))]
      dsimp only [e]; linear_combination heq1_3
    rw [show 2 ^ 3 + 1 = 9 by norm_num, hd9, show x ^ (2 ^ 3) = x ^ 8 by norm_num, hx8] at heq2
    calc (c / b ^ 3) * ((e + e ^ 2 + e ^ 4) / e ^ 3)
        = (b ^ 3 * e ^ 3)⁻¹ * c * (e + e ^ 2 + e ^ 4) := by field_simp [hb0, he0]
      _ = β := heq2
  have hcb0 : c / b ^ 3 ≠ 0 := div_ne_zero hc0 (pow_ne_zero 3 hb0)
  have hdiv_mem : (e + e ^ 2 + e ^ 4) / e ^ 3 ∈ subFieldHalf E m := by
    rw [show (e + e ^ 2 + e ^ 4) / e ^ 3 = β / (c / b ^ 3)
      by rw [← heq2', mul_div_cancel_left₀ _ hcb0]]
    exact div_mem hβ_mem hcb
  have hmem_lemma : e ^ 3 * (e + e ^ 2 + e ^ 4) ^ (2 ^ m) ∈ subFieldHalf E m := by
    have hq_eq : ((e + e ^ 2 + e ^ 4) / e ^ 3) ^ (2 ^ m) = (e + e ^ 2 + e ^ 4) / e ^ 3 :=
      mem_subFieldHalf.mp hdiv_mem
    rw [div_pow, ← pow_mul, mul_comm 3 (2 ^ m), pow_mul] at hq_eq
    have heq : e ^ 3 * (e + e ^ 2 + e ^ 4) ^ (2 ^ m) =
        (e ^ (2 ^ m + 1)) ^ 3 * ((e + e ^ 2 + e ^ 4) / e ^ 3) := by
      have he3_pow : (e ^ (2 ^ m + 1)) ^ 3 = e ^ 3 * (e ^ (2 ^ m)) ^ 3 := by
        rw [show e ^ (2 ^ m + 1) = e * e ^ (2 ^ m) from pow_succ' e (2 ^ m), mul_pow]
      rw [← hq_eq, he3_pow]; field_simp [he0, pow_ne_zero (2 ^ m) he0]
    rw [heq]; exact mul_mem (pow_mem (pow_two_pow_add_one_mem_subFieldHalf hE e) 3) hdiv_mem
  have hcube_e := isCube_of_pow_three_mul_pow_natCard_mem hm hE hmem_lemma
  dsimp only [e] at hcube_e; rw [add_comm] at hcube_e
  exact hb_nc (isCube_of_prod_eq_one_of_isCube heq1 hcube_e)

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `Nat.Coprime 3 m`, `a ∉ subFieldHalf E m`,
`b ≠ 0`, `c ≠ 0`, `Odd s`, `3 * s ≡ 1 [MOD 2 * m]`, `¬ IsCube b`, and
`c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ∈ subFieldHalf E m`, `goldPairFn m a b c s` is APN. (See
`not_exists_goldType_iv_params` showing these hypotheses are unsatisfiable.) -/
theorem goldType_isAPN_iv {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hm3 : Nat.Coprime 3 m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs_odd : Odd s)
    (hs : 3 * s ≡ 1 [MOD 2 * m]) (hb_nc : ¬ IsCube b)
    (hcb : c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ∈ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, hd0, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hc_nc : ¬ IsCube c := fun hcc ↦ by
    have hu0 : c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ≠ 0 := div_ne_zero (pow_ne_zero _ hc0) hb0
    have hb_eq : b = c ^ (2 ^ (2 * s) - 2 ^ s + 1) / (c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b) := by
      field_simp [hb0, hu0]
    exact hb_nc (hb_eq ▸ (hcc.pow _).div (isCube_of_mem_subFieldHalf hm hE hcb))
  have hcop : Nat.Coprime s (2 * m) := coprime_of_three_mul_modEq hs
  have hxs0 : x + x ^ (2 ^ s) ≠ 0 := by
    intro h
    rcases pow_two_pow_eq_self_of_coprime_mem_subFieldHalf hE hcop
        (CharTwo.add_eq_zero.mp h).symm with rfl | rfl
    · exact hx0 rfl
    · exact hx1 rfl
  have hβ0 : β ≠ 0 := by
    rw [← heq2, add_comm (x ^ (2 ^ s)) x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd0) hc0) hxs0
  let k : ℕ := 2 ^ (2 * s) - 2 ^ s + 1
  have h2s_le : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk_mul : (2 ^ s + 1) * k = 2 ^ (3 * s) + 1 := by
    dsimp only [k]
    have hsq : 2 ^ (2 * s) = (2 ^ s) ^ 2 := by rw [two_mul, pow_add, sq]
    have hcu : 2 ^ (3 * s) = (2 ^ s) ^ 3 := by
      rw [show 3 * s = s + s + s by ring, pow_add, pow_add]; ring
    have hle2 : (2 ^ s) ^ 2 ≤ (2 ^ s) ^ 3 := hsq ▸ hcu ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hle1 : 2 ^ s ≤ (2 ^ s) ^ 2 := hsq ▸ h2s_le
    rw [hsq, hcu]; zify [hle1, hle2]; ring
  have hd3s : d ^ (2 ^ (3 * s) + 1) = d ^ 3 := by
    rw [pow_succ', pow_two_pow_eq_of_modEq hE hs d, pow_one, ← pow_succ', show 1 + 2 = 3 by rfl]
  have hd_sub : d ^ (2 ^ s + 1) = β / (c * (x + x ^ (2 ^ s))) := by
    apply mul_right_cancel₀ (mul_ne_zero hc0 hxs0)
    rw [div_mul_cancel₀ _ (mul_ne_zero hc0 hxs0)]; linear_combination heq2
  have heq1_sub := heq1
  rw [← hd3s, ← hk_mul, pow_mul, hd_sub, add_comm (x ^ 2) x] at heq1_sub
  have hmem_lemma : (x + x ^ 2) / (x + x ^ (2 ^ s)) ^ k ∈ subFieldHalf E m := by
    have heq_rat : (x + x ^ 2) / (x + x ^ (2 ^ s)) ^ k = (c ^ k / b) / β ^ k := by
      have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h).symm
      rw [div_pow, mul_pow] at heq1_sub
      field_simp [hb0, hc0, hβ0, hxs0, hx0, hx1'] at heq1_sub ⊢
      linear_combination heq1_sub
    rw [heq_rat]; exact div_mem hcb (pow_mem hβ_mem k)
  have hxs_cube := isCube_add_pow_two_pow_of_div_mem hm hm3 hE hs_odd.pos hs hx0 hx1 hmem_lemma
  have hd_cube : IsCube (d ^ (2 ^ s + 1)) := by
    obtain ⟨t, ht⟩ := three_dvd_two_pow_add_one_of_odd hs_odd
    exact ⟨d ^ t, by rw [← pow_mul, mul_comm t 3, ← ht]⟩
  have hc_eq : c = β / (d ^ (2 ^ s + 1) * (x + x ^ (2 ^ s))) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd0) hxs0)
    rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hd0) hxs0)]; linear_combination heq2
  exact hc_nc (hc_eq ▸ (isCube_of_mem_subFieldHalf hm hE hβ_mem).div (hd_cube.mul hxs_cube))

/-- For any field `E` of order `2 ^ (2 * m)` with `Odd m`, there do not exist `s, b, c` with
`Odd s`, `b ≠ 0`, `c ≠ 0`, `¬ IsCube b`, and `c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ∈ subFieldHalf E m`,
because `3 ∣ 2 ^ (2 * s) - 2 ^ s + 1`. -/
theorem not_exists_goldType_iv_params {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) :
    ¬ ∃ (s : ℕ) (b c : E), Odd s ∧ b ≠ 0 ∧ c ≠ 0 ∧ ¬ IsCube b ∧
      c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ∈ subFieldHalf E m := by
  rintro ⟨s, b, c, hs_odd, hb0, hc0, hb_nc, hmem⟩
  have hu0 : c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ≠ 0 := div_ne_zero (pow_ne_zero _ hc0) hb0
  obtain ⟨t, ht⟩ := three_dvd_two_pow_two_mul_sub_two_pow_add_one hs_odd
  have hnum_cube : IsCube (c ^ (2 ^ (2 * s) - 2 ^ s + 1)) :=
    ⟨c ^ t, by rw [← pow_mul, mul_comm t 3, ← ht]⟩
  have hb_eq : b = c ^ (2 ^ (2 * s) - 2 ^ s + 1) / (c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b) := by
    field_simp [hb0, hu0]
  exact hb_nc (hb_eq ▸ hnum_cube.div (isCube_of_mem_subFieldHalf hm hE hmem))

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`, `s = m`,
`¬ IsCube b`, and `c ∉ subFieldHalf E m`, `goldPairFn m a b c s` is APN over `E`. -/
theorem goldType_isAPN_v {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hs : s = m)
    (hb_nc : ¬ IsCube b) (hc_not : c ∉ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  subst s
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, hd0, _, _, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hx_mem : x ∈ subFieldHalf E m := by
    by_contra hx_not
    have hxq0 : x ^ (2 ^ m) + x ≠ 0 :=
      fun h ↦ hx_not (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h))
    have hc_eq : c = β / (d ^ (2 ^ m + 1) * (x ^ (2 ^ m) + x)) := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd0) hxq0)
      rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hd0) hxq0)]; linear_combination heq2
    have hxq_mem : x ^ (2 ^ m) + x ∈ subFieldHalf E m := by
      rw [add_comm]; exact relTraceHalf_mem_subFieldHalf hE x
    exact hc_not (hc_eq ▸ div_mem hβ_mem
      (mul_mem (pow_two_pow_add_one_mem_subFieldHalf hE d) hxq_mem))
  exact hb_nc (isCube_of_prod_eq_one_of_isCube heq1
    (isCube_of_mem_subFieldHalf hm hE (add_mem (pow_mem hx_mem 2) hx_mem)))

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`, `c ≠ 0`,
`s = m + 2`, `¬ IsCube b`, and `b * c ∈ subFieldHalf E m`, `goldPairFn m a b c s` is APN. -/
theorem goldType_isAPN_vi {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs : s = m + 2)
    (hb_nc : ¬ IsCube b) (hbc_mem : b * c ∈ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  subst s
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, hd0, hx0, hx1, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hmul_eq : (d ^ (2 ^ m + 1)) ^ 4 * (b * c) * ((x + x ^ 2) * (x + x ^ (2 ^ (m + 2)))) = β := by
    have hd_exp : d ^ (2 ^ (m + 2) + 1) * d ^ 3 = (d ^ (2 ^ m + 1)) ^ 4 := by
      rw [← pow_add, ← pow_mul, show 2 ^ (m + 2) + 1 + 3 = (2 ^ m + 1) * 4 by
        rw [pow_add]; ring]
    calc (d ^ (2 ^ m + 1)) ^ 4 * (b * c) * ((x + x ^ 2) * (x + x ^ (2 ^ (m + 2))))
        = (d ^ 3 * b * (x ^ 2 + x)) * (d ^ (2 ^ (m + 2) + 1) * c * (x ^ (2 ^ (m + 2)) + x)) := by
            rw [← hd_exp]; ring
      _ = β := by rw [heq1, heq2, one_mul]
  have hprod_mem : (x + x ^ 2) * (x + x ^ (2 ^ (m + 2))) ∈ subFieldHalf E m := by
    have hden0 : (d ^ (2 ^ m + 1)) ^ 4 * (b * c) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 (pow_ne_zero _ hd0)) (mul_ne_zero hb0 hc0)
    have heq : (x + x ^ 2) * (x + x ^ (2 ^ (m + 2))) = β / ((d ^ (2 ^ m + 1)) ^ 4 * (b * c)) := by
      apply mul_left_cancel₀ hden0; rw [mul_div_cancel₀ _ hden0]; exact hmul_eq
    rw [heq]
    exact div_mem hβ_mem (mul_mem (pow_mem (pow_two_pow_add_one_mem_subFieldHalf hE d) 4) hbc_mem)
  have hq_pow : ((x + x ^ 2) * (x + x ^ (2 ^ (m + 2)))) ^ (2 ^ m) =
      (x + x ^ 2) ^ (2 ^ m) * (x ^ (2 ^ m) + x ^ 4) := by
    have hx4 : (x ^ (2 ^ (m + 2))) ^ (2 ^ m) = x ^ 4 := by
      rw [← pow_mul, ← pow_add, show (m + 2) + m = 2 * m + 2 by ring, pow_add, pow_mul,
        pow_two_pow_mul_two_eq_self hE]; norm_num
    rw [mul_pow, add_pow_two_pow (a := m) x (x ^ (2 ^ (m + 2))), hx4]
  set xx : E := x + x ^ 2
  have hxx_ne : xx ≠ 0 := add_sq_ne_zero_of_ne_zero_of_ne_one hx0 hx1
  have hmem : (x ^ (2 ^ m) + x ^ 4) / xx ∈ subFieldHalf E m := by
    have hxx_pow : xx ^ (2 ^ m + 1) = xx * xx ^ (2 ^ m) := pow_succ' xx (2 ^ m)
    have heq : (x ^ (2 ^ m) + x ^ 4) / xx =
        (xx * (x + x ^ (2 ^ (m + 2)))) ^ (2 ^ m) / xx ^ (2 ^ m + 1) := by
      rw [hq_pow, hxx_pow]; field_simp [hxx_ne, pow_ne_zero (2 ^ m) hxx_ne]
    rw [heq, mem_subFieldHalf.mp hprod_mem]
    exact div_mem hprod_mem (pow_two_pow_add_one_mem_subFieldHalf hE xx)
  have hcube_xx := isCube_add_sq_of_div_mem_subFieldHalf hm hE hx0 hx1 hmem
  rw [add_comm] at hcube_xx
  exact hb_nc (isCube_of_prod_eq_one_of_isCube heq1 hcube_xx)

/-- Over `E` of order `2 ^ (2 * m)` with `Odd m`, `a ∉ subFieldHalf E m`, `s = 2 * m - 1`, and
`c ^ 2 / b ∉ subFieldHalf E m`, `goldPairFn m a b c s` is APN over `E`. -/
theorem goldType_isAPN_vii {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hs : s = 2 * m - 1)
    (hcb_not : c ^ 2 / b ∉ subFieldHalf E m) :
    Function.IsAPN (goldPairFn m a b c s) := by
  subst s
  have hb0 : b ≠ 0 := fun h ↦ hcb_not (by rw [h, div_zero]; exact zero_mem _)
  by_contra hnot
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  obtain ⟨d, x, β, _, _, _, hβ_mem, heq1, heq2⟩ :=
    goldType_contra_system hm hE ha hb0 hnot
  have hm_pos : 0 < m := hm.pos
  have hs1 : 2 * m - 1 + 1 = 2 * m := by omega
  have hpow2 : ∀ z : E, (z ^ (2 ^ (2 * m - 1))) ^ 2 = z := fun z ↦ by
    rw [← pow_mul, mul_comm, ← pow_succ', hs1, pow_two_pow_mul_two_eq_self hE]
  have heq2_sq := congrArg (fun z : E ↦ z ^ 2) heq2
  rw [mul_pow, mul_pow, CharTwo.add_sq, hpow2 x, ← pow_mul,
    show (2 ^ (2 * m - 1) + 1) * 2 = 2 ^ (2 * m) + 2 by
      rw [add_mul, one_mul, ← pow_succ, hs1],
    pow_add, pow_two_pow_mul_two_eq_self hE, ← pow_succ'] at heq2_sq
  have hratio : c ^ 2 / b = β ^ 2 := by
    have hd_xx : d ^ 3 * (x ^ 2 + x) = b⁻¹ := by
      apply mul_right_cancel₀ hb0; rw [inv_mul_cancel₀ hb0]; linear_combination heq1
    rw [add_comm x (x ^ 2), mul_comm (d ^ 3) (c ^ 2), mul_assoc, hd_xx] at heq2_sq
    rw [div_eq_mul_inv]; exact heq2_sq
  exact hcb_not (hratio ▸ pow_mem hβ_mem 2)

/-- Over a finite field `E` of order `2 ^ (2 * m)` with `Odd m`, if `a ∉ subFieldHalf E m`,
`b ≠ 0`, `c ≠ 0`, `Odd s`, and `(s, b, c)` satisfies any of the seven relative-trace conditions,
then `goldPairFn m a b c s` is APN over `E`. -/
theorem goldType_isAPN {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hs_odd : Odd s)
    (hcond :
      (s = m - 2 ∧ ¬ IsCube b ∧ c ^ 4 / b ∈ subFieldHalf E m) ∨
      ((s : ZMod (2 * m)) * ((m : ZMod (2 * m)) - 2) = 1 ∧ ¬ IsCube b ∧
        c ^ (2 ^ s - 1) / b ^ (2 ^ (2 * s)) ∈ subFieldHalf E m) ∨
      (s = 3 ∧ ¬ IsCube b ∧ c / b ^ 3 ∈ subFieldHalf E m) ∨
      (Nat.Coprime 3 m ∧ 3 * s ≡ 1 [MOD 2 * m] ∧ ¬ IsCube b ∧
        c ^ (2 ^ (2 * s) - 2 ^ s + 1) / b ∈ subFieldHalf E m) ∨
      (s = m ∧ ¬ IsCube b ∧ c ∉ subFieldHalf E m) ∨
      (s = m + 2 ∧ ¬ IsCube b ∧ b * c ∈ subFieldHalf E m) ∨
      (s = 2 * m - 1 ∧ c ^ 2 / b ∉ subFieldHalf E m)) :
    Function.IsAPN (goldPairFn m a b c s) := by
  rcases hcond with ⟨hs, hb_nc, hcb⟩ | ⟨hs_inv, hb_nc, hcb⟩ | ⟨hs, hb_nc, hcb⟩ |
      ⟨hm3, hs, hb_nc, hcb⟩ | ⟨hs, hb_nc, hc_not⟩ | ⟨hs, hb_nc, hbc⟩ | ⟨hs, hcb_not⟩
  · exact goldType_isAPN_i hm hE ha hb0 hc0 hs_odd hs hb_nc hcb
  · exact goldType_isAPN_ii hm hE ha hb0 hc0 hs_odd hs_inv hb_nc hcb
  · exact goldType_isAPN_iii hm hE ha hb0 hc0 hs hb_nc hcb
  · exact goldType_isAPN_iv hm hm3 hE ha hb0 hc0 hs_odd hs hb_nc hcb
  · exact goldType_isAPN_v hm hE ha hb0 hs hb_nc hc_not
  · exact goldType_isAPN_vi hm hE ha hb0 hc0 hs hb_nc hbc
  · exact goldType_isAPN_vii hm hE ha hs hcb_not

/-- **Family F15**: over a finite field `E` of order `2 ^ (2 * m)` with `Odd m`, if
`a ∉ subFieldHalf E m` and `¬ IsCube b`, then `goldPairFn m a b (b ^ 3) 3` is APN. -/
theorem goldType_f15_isAPN {E : Type*} [Field E] [Algebra (ZMod 2) E] {m : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b : E}
    (ha : a ∉ subFieldHalf E m) (hb_nc : ¬ IsCube b) :
    Function.IsAPN (goldPairFn m a b (b ^ 3) 3) := by
  have hb0 : b ≠ 0 := fun h ↦ hb_nc (h ▸ IsCube.zero)
  exact goldType_isAPN_iii hm hE ha hb0 (pow_ne_zero 3 hb0) rfl hb_nc
    (by rw [div_self (pow_ne_zero 3 hb0)]; exact one_mem _)

/-- In a finite field `E` of order `2 ^ (2 * m)`, any primitive `(2 ^ (2 * m) - 1)`-st root of
unity is a non-cube. -/
theorem not_isCube_of_isPrimitiveRoot {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) {z : E} (hz : IsPrimitiveRoot z (2 ^ (2 * m) - 1)) :
    ¬ IsCube z := by
  have hm_pos : 0 < m := pos_of_natCard_eq hE
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  let _ := Fintype.ofFinite E
  have hfc : Fintype.card E = 2 ^ (2 * m) := Nat.card_eq_fintype_card.symm.trans hE
  have h4 : 4 ≤ 2 ^ (2 * m) :=
    (by decide : 4 = 2 ^ (2 * 1)) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hdvd : 3 ∣ 2 ^ (2 * m) - 1 := three_dvd_two_pow_two_mul_sub_one m
  rintro ⟨y, hy⟩
  have hz0 : z ≠ 0 := fun h ↦ by
    have hpow := hz.pow_eq_one; rw [h, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  have hy0 : y ≠ 0 := fun h ↦ hz0 (by rw [← hy, h, zero_pow (by decide)])
  have hy_pow : y ^ (2 ^ (2 * m) - 1) = 1 := by
    simpa [hfc] using FiniteField.pow_card_sub_one_eq_one y hy0
  have hz_pow : z ^ ((2 ^ (2 * m) - 1) / 3) = 1 := by
    rw [← hy, ← pow_mul, Nat.mul_div_cancel' hdvd, hy_pow]
  have hdvd_ord := hz.dvd_of_pow_eq_one ((2 ^ (2 * m) - 1) / 3) hz_pow
  exact absurd (Nat.le_of_dvd (Nat.div_pos (by omega) (by decide)) hdvd_ord)
    (not_le_of_gt (Nat.div_lt_self (by omega) (by decide)))

/-- **Family F15 with a primitive element**: if `z : E` is a primitive `(2 ^ (2 * m) - 1)`-st root
of unity, `Odd m`, `Nat.card E = 2 ^ (2 * m)`, and `a ∉ subFieldHalf E m`, then
`goldPairFn m a z (z ^ 3) 3` is APN. -/
theorem goldType_f15_isAPN_of_isPrimitiveRoot {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a z : E}
    (ha : a ∉ subFieldHalf E m) (hz : IsPrimitiveRoot z (2 ^ (2 * m) - 1)) :
    Function.IsAPN (goldPairFn m a z (z ^ 3) 3) :=
  goldType_f15_isAPN hm hE ha (not_isCube_of_isPrimitiveRoot hE hz)

end Theorem31

end Papers.arxiv_2101_11535
