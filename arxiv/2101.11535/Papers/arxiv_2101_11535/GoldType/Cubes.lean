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

/-!
# Cube Criteria and Contradiction Reduction for Gold-Type Relative Trace Pairs

Formalization of the two auxiliary cube criteria (Lemmas 3.1 and 3.2) and the
normalized contradiction system (Theorem 3.3, equation `(8)`) for Gold-type relative trace
pair functions over finite fields `E` of order `2 ^ (2 * m)` with `Odd m` (`arXiv:2101.11535v1`):

1. **`isCube_of_pow_three_mul_pow_natCard_mem`** (Lemma 3.1): if `Odd m` and
   `c ^ 3 * (c + c ^ 2 + c ^ 4) ^ (2 ^ m) ∈ subFieldHalf E m`, then `c` is a cube in `E`
   (via polar decomposition and `FiniteField.kimMesnager_isCube_of_inv_add_self`).
2. **`isCube_add_pow_two_pow_of_div_mem`** (Lemma 3.2): if `Odd m`, `Nat.Coprime 3 m`,
   `0 < s`, `3 * s ≡ 1 [MOD 2 * m]`, `x ≠ 0`, `x ≠ 1`, and
   `(x + x ^ 2) / (x + x ^ (2 ^ s)) ^ (2 ^ (2 * s) - 2 ^ s + 1) ∈ subFieldHalf E m`, then
   `x + x ^ (2 ^ s)` is a cube in `E`.
3. **`goldType_contra_system`** (Theorem 3.3, `(8)`): reduces
   `¬ Function.IsAPN (goldPairFn m a b c s)` (for `Odd m`, `a ∉ subFieldHalf E m`, `b ≠ 0`) to a
   solution `(d, x, β)` with `d ≠ 0`, `x ≠ 0`, `x ≠ 1`, `β ∈ subFieldHalf E m`,
   `d ^ 3 * b * (x ^ 2 + x) = 1`, and `d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β`.

## Main declarations

- `isCube_of_pow_three_mul_pow_natCard_mem`
- `isCube_add_pow_two_pow_of_div_mem`
- `goldType_contra_system`

## Source correspondence

- `main.tex` (`arXiv:2101.11535v1`):
  - Section 3.1, Lemma 3.1 (lines 353–360): `isCube_of_pow_three_mul_pow_natCard_mem`.
  - Section 3.1, Lemma 3.2 (lines 365–382): `isCube_add_pow_two_pow_of_div_mem`.
  - Section 3.1, Theorem 3.3 (lines 423–438): `goldType_contra_system`.
-/

public section

namespace Papers.arxiv_2101_11535

open FiniteField

section Helpers

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ (2 ^ a) = x ^ (2 ^ a) + y ^ (2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma pow_two_pow_pow_two_pow {E : Type*} [Field E] {m : ℕ}
    (hE : Nat.card E = 2 ^ (2 * m)) (x : E) : (x ^ (2 ^ m)) ^ (2 ^ m) = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, pow_two_pow_mul_two_eq_self hE]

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
  rw [mem_subFieldHalf, pow_succ, mul_pow, pow_two_pow_pow_two_pow hE, mul_comm]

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

private lemma coprime_three_two_pow_sub_one_of_odd {s : ℕ} (hs : Odd s) :
    Nat.Coprime 3 (2 ^ s - 1) := by
  rcases hs with ⟨k, rfl⟩; set a := 2 ^ (2 * k + 1)
  have hmod : a % 3 = 2 := two_pow_odd_mod_three; have hge : 2 ≤ a := Nat.le_self_pow (by omega) 2
  refine Nat.prime_three.coprime_iff_not_dvd.mpr ?_; rw [Nat.dvd_iff_mod_eq_zero]; omega

private lemma isCube_of_isCube_pow {E : Type*} [Field E] {k : ℕ} (hk : Nat.Coprime 3 k)
    {d : E} (hdk : IsCube (d ^ k)) : IsCube d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact IsCube.zero
  · obtain ⟨y, hy⟩ := isCube_iff.mp hdk
    have hy0 : y ≠ 0 := fun h ↦ pow_ne_zero k hd0 (by rw [← hy, h, zero_pow (by decide)])
    let du : Eˣ := Units.mk0 d hd0; let yu : Eˣ := Units.mk0 y hy0
    have hyu : yu ^ 3 = du ^ k := Units.ext (by simpa [du, yu] using hy)
    set a : ℤ := Nat.gcdA 3 k; set b : ℤ := Nat.gcdB 3 k
    have hbez : (1 : ℤ) = 3 * a + k * b := by simpa [hk.gcd_eq_one] using Nat.gcd_eq_gcd_ab 3 k
    refine ⟨((du ^ a * yu ^ b : Eˣ) : E), ?_⟩
    have hunit : (du ^ a * yu ^ b) ^ 3 = du := by
      have ha3 : (du ^ a) ^ 3 = du ^ ((3 : ℤ) * a) := by
        rw [← zpow_natCast (du ^ a) 3, ← zpow_mul, mul_comm a ((3 : ℕ) : ℤ)]; rfl
      have hb3 : (yu ^ b) ^ 3 = (yu ^ 3) ^ b := by
        rw [← zpow_natCast (yu ^ b) 3, ← zpow_mul, mul_comm b ((3 : ℕ) : ℤ), zpow_mul, zpow_natCast]
      rw [mul_pow, ha3, hb3, hyu, ← zpow_natCast du k, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
    simpa [du] using congrArg Units.val hunit

private lemma add_sq_ne_zero_of_ne_zero_of_ne_one {E : Type*} [Field E] [CharP E 2]
    {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x + x ^ 2 ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp (by linear_combination h : x * (x + 1) = 0) with rfl | h1
  · exact hx0 rfl
  · exact hx1 (CharTwo.add_eq_zero.mp h1)

private lemma coprime_of_three_mul_modEq {m s : ℕ} (hs : 3 * s ≡ 1 [MOD 2 * m]) :
    Nat.Coprime s (2 * m) := by
  refine Nat.coprime_of_dvd fun p hp hps hpm ↦ ?_
  have h1 : 1 ≡ 0 [MOD p] :=
    (hs.of_dvd hpm).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hps 3))
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h1)

end Helpers

section CubeLemmas

/-- Over a finite field `E` of order `2 ^ (2 * m)` with `Odd m`, if
`c ^ 3 * (c + c ^ 2 + c ^ 4) ^ (2 ^ m) ∈ subFieldHalf E m`, then `c` is a cube in `E`. -/
theorem isCube_of_pow_three_mul_pow_natCard_mem {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {c : E}
    (hc : c ^ 3 * (c + c ^ 2 + c ^ 4) ^ (2 ^ m) ∈ subFieldHalf E m) : IsCube c := by
  by_cases hc0 : c = 0
  · subst hc0; exact IsCube.zero
  by_cases hc_mem : c ∈ subFieldHalf E m
  · exact isCube_of_mem_subFieldHalf hm hE hc_mem
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have : Finite (subFieldHalf E m) := Subtype.finite
  have : Algebra.IsQuadraticExtension (subFieldHalf E m) E :=
    isQuadraticExtension_subFieldHalf hE
  have hcardK : Nat.card (subFieldHalf E m) = 2 ^ m := natCard_subFieldHalf hE
  have hcq_ne : c + c ^ (2 ^ m) ≠ 0 :=
    fun h ↦ hc_mem (mem_subFieldHalf.mpr (CharTwo.add_eq_zero.mp h).symm)
  let n : E := c ^ (2 ^ m + 1)
  have hn0 : n ≠ 0 := pow_ne_zero _ hc0
  have hn_pow : n ^ (2 ^ m) = n := mem_subFieldHalf.mp (pow_two_pow_add_one_mem_subFieldHalf hE c)
  have hexp : c ^ 3 * (c + c ^ 2 + c ^ 4) ^ (2 ^ m) =
      n * c ^ 2 + n ^ 2 * c + n ^ 3 * c ^ (2 ^ m) := by
    rw [add_pow_two_pow, add_pow_two_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 4,
      pow_mul, pow_mul]
    dsimp only [n]; rw [pow_succ']; ring
  have heq_q : (n * c ^ 2 + n ^ 2 * c + n ^ 3 * c ^ (2 ^ m)) ^ (2 ^ m) =
      n * c ^ 2 + n ^ 2 * c + n ^ 3 * c ^ (2 ^ m) := by
    rw [← hexp]; exact mem_subFieldHalf.mp hc
  rw [add_pow_two_pow, add_pow_two_pow, mul_pow, mul_pow, mul_pow, hn_pow,
    show (n ^ 2) ^ (2 ^ m) = n ^ 2 by rw [← pow_mul, mul_comm 2, pow_mul, hn_pow],
    show (n ^ 3) ^ (2 ^ m) = n ^ 3 by rw [← pow_mul, mul_comm 3, pow_mul, hn_pow],
    ← pow_mul, mul_comm 2 (2 ^ m), pow_mul, pow_two_pow_pow_two_pow hE] at heq_q
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hfac : n * (c + c ^ (2 ^ m)) * (c + c ^ (2 ^ m) + n + n ^ 2) = 0 := by
    have hsum : n * (c ^ (2 ^ m)) ^ 2 + n ^ 2 * c ^ (2 ^ m) + n ^ 3 * c +
        (n * c ^ 2 + n ^ 2 * c + n ^ 3 * c ^ (2 ^ m)) = 0 := by
      rw [heq_q]; exact CharTwo.add_self_eq_zero _
    rw [← hsum]; ring_nf; simp only [h2, mul_zero, zero_add]
  have htrace_eq : c + c ^ (2 ^ m) = n + n ^ 2 := CharTwo.add_eq_zero.mp (by
    have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hn0 hcq_ne)
    linear_combination h0)
  obtain ⟨v, k, hv0, hk_pow, hck⟩ :=
    exists_mul_relNorm_one_of_ne_zero (subFieldHalf E m) hc0
  change c = (v : E) * k at hck
  have hk_pow' : k ^ (2 ^ m + 1) = 1 := by rwa [hcardK] at hk_pow
  have hk0 : k ≠ 0 := fun h ↦ by
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hk_pow'; exact zero_ne_one hk_pow'
  have hkq : k ^ (2 ^ m) = k⁻¹ := by
    apply mul_right_cancel₀ hk0; rw [← pow_succ, hk_pow', inv_mul_cancel₀ hk0]
  have hcq : c ^ (2 ^ m) = (v : E) * k⁻¹ := by
    rw [hck, mul_pow, mem_subFieldHalf.mp v.2, hkq]
  have hn_v : n = (v : E) ^ 2 := by
    dsimp only [n]; rw [pow_succ', hcq, hck]
    calc (v : E) * k * ((v : E) * k⁻¹) = (v : E) ^ 2 * (k * k⁻¹) := by ring
      _ = (v : E) ^ 2 := by rw [mul_inv_cancel₀ hk0, mul_one]
  have hv0' : (v : E) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hk_sum : k + k⁻¹ = algebraMap (subFieldHalf E m) E (v + v ^ 3) := by
    apply mul_left_cancel₀ hv0'
    calc (v : E) * (k + k⁻¹) = c + c ^ (2 ^ m) := by rw [hcq, hck]; ring
      _ = (v : E) ^ 2 + (v : E) ^ 4 := by rw [htrace_eq, hn_v]; ring
      _ = (v : E) * algebraMap (subFieldHalf E m) E (v + v ^ 3) := by
          simp only [IntermediateField.algebraMap_apply, map_add, map_pow]; ring
  have hk_ne : k ≠ 1 := by rintro rfl; rw [mul_one] at hck; exact hc_mem (hck ▸ v.2)
  rw [hck]
  exact (isCube_of_mem_subFieldHalf hm hE v.2).mul
    (kimMesnager_isCube_of_inv_add_self (subFieldHalf E m) hk_pow hk_ne ⟨v, hk_sum⟩)

/-- Over a finite field `E` of order `2 ^ (2 * m)` with `Odd m` and `Nat.Coprime 3 m`, if
`0 < s`, `3 * s ≡ 1 [MOD 2 * m]`, `x ≠ 0`, `x ≠ 1`, and
`(x + x ^ 2) / (x + x ^ (2 ^ s)) ^ (2 ^ (2 * s) - 2 ^ s + 1) ∈ subFieldHalf E m`, then
`x + x ^ (2 ^ s)` is a cube in `E`. -/
theorem isCube_add_pow_two_pow_of_div_mem {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m s : ℕ} (hm : Odd m) (hm3 : Nat.Coprime 3 m) (hE : Nat.card E = 2 ^ (2 * m))
    (hs_pos : 0 < s) (hs : 3 * s ≡ 1 [MOD 2 * m]) {x : E} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hmem : (x + x ^ 2) / (x + x ^ (2 ^ s)) ^ (2 ^ (2 * s) - 2 ^ s + 1) ∈ subFieldHalf E m) :
    IsCube (x + x ^ (2 ^ s)) := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have hm_ne : m ≠ 0 := by intro h0; rw [h0] at hm3; simp at hm3
  have hcop : Nat.Coprime s (2 * m) := coprime_of_three_mul_modEq hs
  have hs_odd : Odd s := by
    have hmod2 : 3 * s ≡ 1 [MOD 2] := hs.of_dvd (dvd_mul_right 2 m)
    rw [Nat.ModEq, Nat.mul_mod] at hmod2; rw [Nat.odd_iff]; omega
  set d : E := x + x ^ (2 ^ s)
  have hd0 : d ≠ 0 := by
    intro hd
    rcases pow_two_pow_eq_self_of_coprime_mem_subFieldHalf hE hcop
        (CharTwo.add_eq_zero.mp hd).symm with rfl | rfl
    · exact hx0 rfl
    · exact hx1 rfl
  have hx3s : x ^ (2 ^ (3 * s)) = x ^ 2 := by simpa using pow_two_pow_eq_of_modEq hE hs x
  have hsum_d : x + x ^ 2 = d + d ^ (2 ^ s) + d ^ (2 ^ (2 * s)) := by
    have hd1 : d ^ (2 ^ s) = x ^ (2 ^ s) + x ^ (2 ^ (2 * s)) := by
      dsimp only [d]; rw [add_pow_two_pow, ← pow_mul, ← pow_add, ← two_mul]
    have hd2 : d ^ (2 ^ (2 * s)) = x ^ (2 ^ (2 * s)) + x ^ (2 ^ (3 * s)) := by
      dsimp only [d]; rw [add_pow_two_pow, ← pow_mul, ← pow_add, show s + 2 * s = 3 * s by ring]
    rw [hd1, hd2, hx3s]
    linear_combination -(x ^ (2 ^ s) + x ^ (2 ^ (2 * s))) * CharTwo.two_eq_zero (R := E)
  have h2s_ge : 2 ≤ 2 ^ s := Nat.le_self_pow hs_pos.ne' 2
  have h2s_le : 2 ^ s ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp_eq : 2 ^ (2 * s) - 2 ^ s + 1 = (2 ^ s - 1) * 2 ^ s + 1 := by
    rw [Nat.sub_mul, one_mul, ← pow_add, ← two_mul]
  set A : E := d ^ (2 ^ s - 1)
  have hA0 : A ≠ 0 := pow_ne_zero _ hd0
  have hden_eq : d ^ (2 ^ (2 * s) - 2 ^ s + 1) = A ^ (2 ^ s) * d := by
    rw [hexp_eq, pow_succ, pow_mul]
  have hd_2s : d ^ (2 ^ s) = A * d := by
    dsimp only [A]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hd_4s : d ^ (2 ^ (2 * s)) = A * A ^ (2 ^ s) * d := by
    have hexp2 : 2 ^ (2 * s) = (2 ^ s - 1) + (2 ^ (2 * s) - 2 ^ s + 1) := by omega
    rw [hexp2, pow_add, hden_eq]; dsimp only [A]; ring
  have hfrac_eq : (x + x ^ 2) / d ^ (2 ^ (2 * s) - 2 ^ s + 1) + 1 =
      (A + 1) ^ (2 ^ s + 1) / A ^ (2 ^ s) := by
    rw [hsum_d, hden_eq, hd_2s, hd_4s, pow_succ', add_pow_two_pow, one_pow]
    field_simp [hd0, pow_ne_zero (2 ^ s) hA0]
    ring
  have hmem' : (A + 1) ^ (2 ^ s + 1) / A ^ (2 ^ s) ∈ subFieldHalf E m := by
    rw [← hfrac_eq]; exact add_mem hmem (one_mem _)
  by_cases hA1 : A = 1
  · have hdp : d ^ (2 ^ s) = d := by rw [hd_2s, hA1, one_mul]
    rcases pow_two_pow_eq_self_of_coprime_mem_subFieldHalf hE hcop hdp with h0 | h1
    · exact absurd h0 hd0
    · rw [h1]; exact IsCube.one
  · have hA1_ne : A + 1 ≠ 0 := fun h ↦ hA1 (CharTwo.add_eq_zero.mp h)
    set α : E := (A + 1) ^ (2 ^ s + 1) / A ^ (2 ^ s)
    have hα0 : α ≠ 0 := div_ne_zero (pow_ne_zero _ hA1_ne) (pow_ne_zero _ hA0)
    have hα_cube : IsCube α := isCube_of_mem_subFieldHalf hm hE hmem'
    have hnum_cube : IsCube ((A + 1) ^ (2 ^ s + 1)) := by
      obtain ⟨k, hk⟩ := three_dvd_two_pow_add_one_of_odd hs_odd
      exact ⟨(A + 1) ^ k, by rw [← pow_mul, mul_comm k 3, ← hk]⟩
    have hAs_cube : IsCube (A ^ (2 ^ s)) := by
      have heq : A ^ (2 ^ s) = (A + 1) ^ (2 ^ s + 1) / α := by
        dsimp only [α]; field_simp [hα0, pow_ne_zero (2 ^ s) hA0]
      rw [heq]; exact hnum_cube.div hα_cube
    exact isCube_of_isCube_pow (coprime_three_two_pow_sub_one_of_odd hs_odd)
      ((isCube_pow_two_pow_iff A s).mp hAs_cube)

/-- Reduction from `¬ Function.IsAPN (goldPairFn m a b c s)` to the normalized system
`d ^ 3 * b * (x ^ 2 + x) = 1` and `d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β ∈ subFieldHalf E m`
with `d ≠ 0`, `x ≠ 0`, and `x ≠ 1`. -/
theorem goldType_contra_system {E : Type*} [Field E] [Algebra (ZMod 2) E] {m s : ℕ}
    (hm : Odd m) (hE : Nat.card E = 2 ^ (2 * m)) {a b c : E}
    (ha : a ∉ subFieldHalf E m) (hb0 : b ≠ 0)
    (hnot : ¬ Function.IsAPN (goldPairFn m a b c s)) :
    ∃ (d x β : E), d ≠ 0 ∧ x ≠ 0 ∧ x ≠ 1 ∧ β ∈ subFieldHalf E m ∧
      d ^ 3 * b * (x ^ 2 + x) = 1 ∧ d ^ (2 ^ s + 1) * c * (x ^ (2 ^ s) + x) = β := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  rw [isAPN_goldPairFn_iff hE ha b c s] at hnot
  push Not at hnot
  rcases hnot with ⟨d₀, hd₀0, x, hmemF, hmemG, hx0, hx1⟩
  have hxx0 : x + x ^ 2 ≠ 0 := add_sq_ne_zero_of_ne_zero_of_ne_one hx0 hx1
  have hx1' : 1 + x ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h).symm
  let α : E := b * d₀ ^ 3 * (x + x ^ 2)
  have hα0 : α ≠ 0 := mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 3 hd₀0)) hxx0
  obtain ⟨e, he3⟩ :=
    isCube_iff.mp (isCube_of_natCard_eq_two_pow_odd (natCard_subFieldHalf hE) hm ⟨α, hmemF⟩)
  have he_val3 : (e : E) ^ 3 = α := by simpa using congrArg Subtype.val he3
  have he0 : (e : E) ≠ 0 := fun h ↦ hα0 (by rw [← he_val3, h, zero_pow (by decide)])
  refine ⟨d₀ / (e : E), x,
    (c * d₀ ^ (2 ^ s + 1) * (x + x ^ (2 ^ s))) / (e : E) ^ (2 ^ s + 1),
    div_ne_zero hd₀0 he0, hx0, hx1, div_mem hmemG (pow_mem e.2 (2 ^ s + 1)), ?_, ?_⟩
  · rw [div_pow, he_val3]; dsimp only [α]; field_simp [hb0, hd₀0, hx0, hx1']; ring
  · rw [div_pow]; field_simp [pow_ne_zero (2 ^ s + 1) he0]; ring

end CubeLemmas

end Papers.arxiv_2101_11535
