module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, "On $-1$-differential uniformity
   of ternary APN power functions", arXiv:2101.10543 (v1), https://arxiv.org/abs/2101.10543.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Cryptography.DifferentialUniformity.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Preliminaries for $-1$-Differential Uniformity of Ternary APN Power Functions

This module formalizes the foundational definitions, power-function reduction lemma, and
characteristic-$3$ finite-field algebra used throughout Haode Yan,
*"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`):

1. **Power-function reduction (`cDiffUniformity_pow_galoisField`,
   `cDiffUniformity_neg_one_pow_le`)**:
   specializes the Yan--Mesnager--Zhou reduction to `GaloisField p n` and reduces bounding
   ${}_{-1}\Delta_{x^d} \le \delta$ over `GaloisField 3 n` to $\gcd(d, 3^n - 1) \le \delta$ and
   counting solutions of $(x + 1)^d + x^d = b$.
2. **Characteristic-$3$ and quadratic-power toolbox**:
   elementary identities in characteristic $3$, Euler-criterion quadratic power properties on
   `GaloisField 3 n` (`pow_three_mul_quadPow_add_one`), bijectivity of Frobenius-type linearized
   maps $u \mapsto b u^{3^m} + b^{3^m} u$, fiber injectivity when $\gcd(d, 3^n - 1) \mid 2$,
   subtype cardinality helpers (`card_subtype_mono`), and boundary reductions at $x \in \{0, -1\}$.

## Source correspondence

* `main.tex` (`arXiv:2101.10543v1`, Section 1):
  * Definition 1 (`FiniteField.cDiffDeriv`, `FiniteField.cDiffCount`,
    `FiniteField.cDiffUniformity`, `FiniteField.IsDifferentiallyCUniform`,
    `FiniteField.IsPerfectCNonlinear`, `FiniteField.IsAlmostPerfectCNonlinear`).
  * Lemma 1: `cDiffUniformity_pow_galoisField`.
-/

public section

namespace Papers.arxiv_2101_10543

open PaperLib

section PowerReduction

/-- **Yan--Mesnager--Zhou power-function reduction over $\mathrm{GF}(p^n)$**: for a prime `p`,
positive integer `n`, `c ≠ 1` in `GaloisField p n`, and `d : ℕ`, the $c$-differential uniformity
of $x \mapsto x^d$ equals $\max(\max_{b} {}_c\Delta_{x^d}(1, b), \gcd(d, p^n - 1))$. -/
theorem cDiffUniformity_pow_galoisField (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    {c : GaloisField p n} (hc : c ≠ 1) (d : ℕ) :
    FiniteField.cDiffUniformity (GaloisField p n) (fun x ↦ x ^ d) c =
      max (FiniteField.cDiffMaxOne (GaloisField p n) (fun x ↦ x ^ d) c)
        (Nat.gcd d (p ^ n - 1)) := by
  rw [FiniteField.cDiffUniformity_pow hc d, GaloisField.card p n hn.ne']

/-- Over `GaloisField 3 n` (`0 < n`), to prove ${}_{-1}\Delta_{x^d} \le \delta$, it suffices to
show `Nat.gcd d (3 ^ n - 1) ≤ δ` and that $(x + 1)^d + x^d = b$ has at most $\delta$ solutions
for every $b \in \mathrm{GF}(3^n)$. -/
theorem cDiffUniformity_neg_one_pow_le {n : ℕ} (hn : 0 < n) {d δ : ℕ}
    (hgcd : Nat.gcd d (3 ^ n - 1) ≤ δ)
    (hb : ∀ b : GaloisField 3 n,
      Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤ δ) :
    FiniteField.cDiffUniformity (GaloisField 3 n) (fun x ↦ x ^ d) (-1) ≤ δ := by
  have hchar : ringChar (GaloisField 3 n) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 n) 3]
    decide
  have hc : (-1 : GaloisField 3 n) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  rw [← GaloisField.card 3 n hn.ne'] at hgcd
  refine FiniteField.cDiffUniformity_pow_le hc hgcd fun b ↦ ?_
  have heq : {x : GaloisField 3 n // (x + 1) ^ d - (-1) * x ^ d = b} ≃
      {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} :=
    { toFun := fun x ↦ ⟨x.1, by simpa [sub_neg_eq_add, one_mul] using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simpa [sub_neg_eq_add, one_mul] using x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [FiniteField.cDiffCount_def, Nat.card_congr heq]
  exact hb b

end PowerReduction

section CharThreeAlgebra

/-- In any ring of characteristic `3`, `(2 : F) = -1`. -/
theorem two_eq_neg_one {F : Type*} [Ring F] [CharP F 3] : (2 : F) = -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  calc
    (2 : F) = (3 : F) - 1 := by norm_num
    _ = -1 := by rw [h3, zero_sub]

/-- In any field of characteristic `3`, `(-1 : F) ≠ 1`. -/
theorem neg_one_ne_one {F : Type*} [Field F] [CharP F 3] : (-1 : F) ≠ 1 := by
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq F 3]
    decide
  exact Ring.neg_one_ne_one_of_char_ne_two hchar

/-- For odd `n`, `(3 ^ n - 1) / 2` is odd. -/
theorem odd_three_pow_sub_one_div_two {n : ℕ} (hn : Odd n) :
    Odd ((3 ^ n - 1) / 2) := by
  rcases hn with ⟨k, rfl⟩
  have hmod : 3 ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  set q := 3 ^ (2 * k + 1)
  have hq : 1 ≤ q := Nat.one_le_pow _ 3 (by decide)
  rw [Nat.odd_iff]
  omega

/-- Every nonzero element of `GaloisField 3 n` (`n ≠ 0`) satisfies `x ^ (3 ^ n - 1) = 1`. -/
theorem pow_three_pow_sub_one_eq_one {n : ℕ} (hn : n ≠ 0) {x : GaloisField 3 n} (hx : x ≠ 0) :
    x ^ (3 ^ n - 1) = 1 := by
  let _ : Fintype (GaloisField 3 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 n) = 3 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 n hn]
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

/-- For nonzero `x : GaloisField 3 n` (`n ≠ 0`), `(x ^ ((3 ^ n - 1) / 2)) ^ 2 = 1`. -/
theorem quadPow_sq_eq_one {n : ℕ} (hn : n ≠ 0) {x : GaloisField 3 n} (hx : x ≠ 0) :
    (x ^ ((3 ^ n - 1) / 2)) ^ 2 = 1 := by
  have heven : 2 ∣ 3 ^ n - 1 := by
    have hpow : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  rw [← pow_mul, Nat.div_mul_cancel heven]
  exact pow_three_pow_sub_one_eq_one hn hx

/-- For nonzero `x : GaloisField 3 n` (`n ≠ 0`), `x ^ ((3 ^ n - 1) / 2)` is `1` or `-1`. -/
theorem quadPow_dichotomy {n : ℕ} (hn : n ≠ 0) {x : GaloisField 3 n} (hx : x ≠ 0) :
    x ^ ((3 ^ n - 1) / 2) = 1 ∨ x ^ ((3 ^ n - 1) / 2) = -1 :=
  sq_eq_one_iff.mp (quadPow_sq_eq_one hn hx)

/-- For nonzero `x : GaloisField 3 n` (`n ≠ 0`), `x ^ ((3 ^ n - 1) / 2) = 1 ↔ IsSquare x`. -/
theorem quadPow_eq_one_iff_isSquare {n : ℕ} (hn : n ≠ 0) {x : GaloisField 3 n} (hx : x ≠ 0) :
    x ^ ((3 ^ n - 1) / 2) = 1 ↔ IsSquare x := by
  have hdvd : 2 ∣ Nat.card (GaloisField 3 n) - 1 := by
    rw [GaloisField.card 3 n hn]
    have hpow : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have heuler := TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd hx
  rw [GaloisField.card 3 n hn] at heuler
  rw [← heuler]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, hb.symm.trans (sq b)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (sq b).trans hb.symm⟩

/-- For nonzero `x : GaloisField 3 n` (`n ≠ 0`),
`x ^ ((3 ^ n - 1) / 2) = -1 ↔ ¬ IsSquare x`. -/
theorem quadPow_eq_neg_one_iff_not_isSquare {n : ℕ} (hn : n ≠ 0)
    {x : GaloisField 3 n} (hx : x ≠ 0) :
    x ^ ((3 ^ n - 1) / 2) = -1 ↔ ¬ IsSquare x := by
  rw [← quadPow_eq_one_iff_isSquare hn hx]
  constructor
  · intro h1 h2
    exact neg_one_ne_one (h1.symm.trans h2)
  · intro hne
    exact (quadPow_dichotomy hn hx).resolve_left hne

/-- Cubing `x ^ ((3 ^ n - 1) / 2)` in `GaloisField 3 n` (`n ≠ 0`) leaves it unchanged. -/
theorem quadPow_cube {n : ℕ} (hn : n ≠ 0) (x : GaloisField 3 n) :
    (x ^ ((3 ^ n - 1) / 2)) ^ 3 = x ^ ((3 ^ n - 1) / 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hpos : 0 < (3 ^ n - 1) / 2 := by
      have h3 : 3 ≤ 3 ^ n := Nat.le_self_pow hn 3
      omega
    rw [zero_pow hpos.ne', zero_pow (by decide : 3 ≠ 0)]
  · rcases quadPow_dichotomy hn hx with h | h <;> rw [h]
    · exact one_pow 3
    · norm_num

/-- In `GaloisField 3 n` with `Odd n`, `-1` is not a square. -/
theorem not_isSquare_neg_one {n : ℕ} (hn : Odd n) :
    ¬ IsSquare (-1 : GaloisField 3 n) := by
  rw [← quadPow_eq_one_iff_isSquare hn.pos.ne' (neg_ne_zero.mpr one_ne_zero)]
  rw [(odd_three_pow_sub_one_div_two hn).neg_one_pow]
  exact neg_one_ne_one

/-- In `GaloisField 3 n` with `Odd n`, `(-1) ^ ((3 ^ n - 1) / 2) = -1`. -/
theorem quadPow_neg_one {n : ℕ} (hn : Odd n) :
    (-1 : GaloisField 3 n) ^ ((3 ^ n - 1) / 2) = -1 :=
  (quadPow_eq_neg_one_iff_not_isSquare hn.pos.ne' (neg_ne_zero.mpr one_ne_zero)).mpr
    (not_isSquare_neg_one hn)

/-- If `k = 3 * ((3 ^ n - 1) / 2) + 1` (`n ≠ 0`), then `x ^ k = x ^ ((3 ^ n - 1) / 2) * x` for
all `x : GaloisField 3 n`. -/
theorem pow_three_mul_quadPow_add_one {n : ℕ} (hn : n ≠ 0) {k : ℕ}
    (hk : k = 3 * ((3 ^ n - 1) / 2) + 1) (x : GaloisField 3 n) :
    x ^ k = x ^ ((3 ^ n - 1) / 2) * x := by
  rw [hk, pow_add, pow_one, mul_comm 3, pow_mul, quadPow_cube hn x]

end CharThreeAlgebra

section LinearAndFiberHelpers

/-- Over `GaloisField 3 n`, if `b ≠ 0` and `w ^ (3 ^ m - 1) ≠ -1` for all `w`,
then `u ↦ b * u ^ (3 ^ m) + b ^ (3 ^ m) * u` is bijective. -/
theorem bijective_frobenius_lin {n m : ℕ}
    (hw : ∀ w : GaloisField 3 n, w ^ (3 ^ m - 1) ≠ -1)
    {b : GaloisField 3 n} (hb : b ≠ 0) :
    Function.Bijective (fun u : GaloisField 3 n ↦ b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) := by
  let L : GaloisField 3 n →+ GaloisField 3 n :=
    { toFun := fun u ↦ b * u ^ (3 ^ m) + b ^ (3 ^ m) * u
      map_zero' := by
        have hpow : 3 ^ m ≠ 0 := pow_ne_zero m (by decide)
        rw [zero_pow hpow, mul_zero, mul_zero, add_zero]
      map_add' := fun x y ↦ by
        rw [add_pow_char_pow x y 3 m]
        ring }
  change Function.Bijective L
  rw [← Finite.injective_iff_bijective, injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  have hbm : b ^ (3 ^ m) ≠ 0 := pow_ne_zero (3 ^ m) hb
  let w : GaloisField 3 n := u / b
  have hw0 : w ≠ 0 := div_ne_zero hu0 hb
  have hsum : w ^ (3 ^ m) + w = 0 := by
    have hdiv : (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) / b ^ (3 ^ m + 1) = 0 := by
      have hL : b * u ^ (3 ^ m) + b ^ (3 ^ m) * u = 0 := hu
      rw [hL, zero_div]
    have hid : (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) / b ^ (3 ^ m + 1) =
        (u / b) ^ (3 ^ m) + u / b := by
      rw [div_pow, pow_succ']
      field_simp [hb, hbm]
    exact hid.symm.trans hdiv
  have hpow_m : w ^ (3 ^ m) = -w := eq_neg_of_add_eq_zero_left hsum
  have hpow_sub : w ^ (3 ^ m - 1) = -1 := by
    have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hmul : w ^ (3 ^ m - 1) * w = (-1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel hge, hpow_m, neg_one_mul]
    exact mul_right_cancel₀ hw0 hmul
  exact hw w hpow_sub

/-- When `2 * m = n + 1` (`0 < m`), `u ↦ b * u ^ (3 ^ m) + b ^ (3 ^ m) * u` is bijective on
`GaloisField 3 n` for any `b ≠ 0`. -/
theorem bijective_frobenius_lin_of_two_mul {n m : ℕ} (hm : 0 < m) (h2m : 2 * m = n + 1)
    {b : GaloisField 3 n} (hb : b ≠ 0) :
    Function.Bijective (fun u : GaloisField 3 n ↦ b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) := by
  have hn : n ≠ 0 := by omega
  refine bijective_frobenius_lin (fun w hneg ↦ ?_) hb
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hsub_pos : 0 < 3 ^ m - 1 := by
      have h3 : 3 ≤ 3 ^ m := Nat.le_self_pow hm.ne' 3
      omega
    rw [zero_pow hsub_pos.ne'] at hneg
    exact neg_ne_zero.mpr one_ne_zero hneg.symm
  have hodd3m : Odd (3 ^ m) := Odd.pow (by decide)
  have heven_add : Even (3 ^ m + 1) := by
    rcases hodd3m with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have heven_sub : Even (3 ^ m - 1) := by
    rcases hodd3m with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hsq : w ^ 2 = 1 := by
    have hpow := congrArg (· ^ (3 ^ m + 1)) hneg
    rw [heven_add.neg_one_pow, ← pow_mul] at hpow
    have hexp : (3 ^ m - 1) * (3 ^ m + 1) = 3 * (3 ^ n - 1) + 2 := by
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have h2 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      zify [h1, h2]
      calc
        ((3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ m + 1) = (3 : ℤ) ^ (2 * m) - 1 := by ring
        _ = (3 : ℤ) ^ (n + 1) - 1 := by rw [h2m]
        _ = 3 * ((3 : ℤ) ^ n - 1) + 2 := by ring
    rw [hexp, pow_add, mul_comm 3, pow_mul, pow_three_pow_sub_one_eq_one hn hw0,
      one_pow, one_mul] at hpow
    exact hpow
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · rw [one_pow] at hneg
    exact neg_one_ne_one hneg.symm
  · rw [heven_sub.neg_one_pow] at hneg
    exact neg_one_ne_one hneg.symm

/-- When `Odd n`, `u ↦ b * u ^ 3 + b ^ 3 * u` is bijective on `GaloisField 3 n` for `b ≠ 0`. -/
theorem bijective_frobenius_lin_one {n : ℕ} (hn : Odd n)
    {b : GaloisField 3 n} (hb : b ≠ 0) :
    Function.Bijective (fun u : GaloisField 3 n ↦ b * u ^ 3 + b ^ 3 * u) := by
  simpa using bijective_frobenius_lin (n := n) (m := 1) (fun w hneg ↦ by
    have hsq : IsSquare (-1 : GaloisField 3 n) := ⟨w, by simpa [sq] using hneg.symm⟩
    exact not_isSquare_neg_one hn hsq) hb

/-- In a finite field `F`, if `0 < d` and `Nat.gcd d (Nat.card F - 1) ∣ 2`,
then `x ^ d = y ^ d` implies `x = y ∨ x = -y`. -/
theorem pow_eq_pow_iff_of_gcd_dvd_two {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 0 < d) (hgcd : Nat.gcd d (Nat.card F - 1) ∣ 2) {x y : F}
    (hxy : x ^ d = y ^ d) :
    x = y ∨ x = -y := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hd.ne'] at hxy
    exact Or.inl (eq_zero_of_pow_eq_zero hxy.symm).symm
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hd.ne'] at hxy
    exact Or.inl (eq_zero_of_pow_eq_zero hxy)
  let u : Fˣ := Units.mk0 (x / y) (div_ne_zero hx hy)
  have hud : u ^ d = 1 := Units.ext (by simp [u, div_pow, hxy, div_self (pow_ne_zero d hy)])
  have huq : u ^ (Nat.card F - 1) = 1 := by
    let _ : Fintype F := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, ← Fintype.card_units]
    exact pow_card_eq_one
  have hug : u ^ Nat.gcd d (Nat.card F - 1) = 1 := pow_gcd_eq_one.mpr ⟨hud, huq⟩
  rcases hgcd with ⟨k, hk⟩
  have hu2 : u ^ 2 = 1 := by
    rw [hk, pow_mul, hug, one_pow]
  have hsq : (x / y) ^ 2 = 1 := Units.ext_iff.mp hu2
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact Or.inl ((div_eq_one_iff_eq hy).mp h1)
  · rw [div_eq_iff hy, neg_one_mul] at h1
    exact Or.inr h1

/-- In a finite field of characteristic `3` with `0 < d` and `Nat.gcd d (Nat.card F - 1) ∣ 2`,
if `(x₁ + 1) ^ d + x₁ ^ d = (x₂ + 1) ^ d + x₂ ^ d` and `x₁ ^ d = x₂ ^ d`, then `x₁ = x₂`. -/
theorem eq_of_negOneDiff_eq_of_pow_eq {F : Type*} [Field F] [Finite F] [CharP F 3]
    {d : ℕ} (hd : 0 < d) (hgcd : Nat.gcd d (Nat.card F - 1) ∣ 2) {x₁ x₂ : F}
    (hdiff : (x₁ + 1) ^ d + x₁ ^ d = (x₂ + 1) ^ d + x₂ ^ d) (hpow : x₁ ^ d = x₂ ^ d) :
    x₁ = x₂ := by
  have hpow1 : (x₁ + 1) ^ d = (x₂ + 1) ^ d := by
    calc
      (x₁ + 1) ^ d = (x₁ + 1) ^ d + x₁ ^ d - x₁ ^ d := by ring
      _ = (x₂ + 1) ^ d + x₂ ^ d - x₂ ^ d := by rw [hdiff, hpow]
      _ = (x₂ + 1) ^ d := by ring
  rcases pow_eq_pow_iff_of_gcd_dvd_two hd hgcd hpow with h | h
  · exact h
  · rcases pow_eq_pow_iff_of_gcd_dvd_two hd hgcd hpow1 with h1 | h1
    · exact add_right_cancel h1
    · exfalso
      have h20 : (2 : F) = 0 := by
        calc
          (2 : F) = (x₁ + 1) + (x₂ + 1) - (x₁ + x₂) := by ring
          _ = (-(x₂ + 1) + (x₂ + 1)) - (-x₂ + x₂) := by rw [h1, h]
          _ = 0 := by ring
      rw [two_eq_neg_one] at h20
      exact neg_ne_zero.mpr one_ne_zero h20

/-- Over any field `F`, a quadratic equation `t ^ 2 + p * t + q = 0` has at most `2` roots. -/
theorem card_quadratic_roots_le_two {F : Type*} [Field F] (p q : F) :
    Nat.card {t : F // t ^ 2 + p * t + q = 0} ≤ 2 := by
  classical
  by_cases hempty : IsEmpty {t : F // t ^ 2 + p * t + q = 0}
  · simp
  · obtain ⟨t₁, ht₁⟩ := not_isEmpty_iff.mp hempty
    let f : {t : F // t ^ 2 + p * t + q = 0} → Bool :=
      fun t ↦ decide (t.1 = t₁)
    have hinj : Function.Injective f := by
      intro a b hab
      have ha : a.1 = t₁ ∨ a.1 = -t₁ - p := by
        have hfac : (a.1 - t₁) * (a.1 + t₁ + p) = 0 := by
          calc
            (a.1 - t₁) * (a.1 + t₁ + p) =
                (a.1 ^ 2 + p * a.1 + q) - (t₁ ^ 2 + p * t₁ + q) := by ring
            _ = 0 - 0 := by rw [a.2, ht₁]
            _ = 0 := sub_zero 0
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (by linear_combination h)
      have hb : b.1 = t₁ ∨ b.1 = -t₁ - p := by
        have hfac : (b.1 - t₁) * (b.1 + t₁ + p) = 0 := by
          calc
            (b.1 - t₁) * (b.1 + t₁ + p) =
                (b.1 ^ 2 + p * b.1 + q) - (t₁ ^ 2 + p * t₁ + q) := by ring
            _ = 0 - 0 := by rw [b.2, ht₁]
            _ = 0 := sub_zero 0
        rcases mul_eq_zero.mp hfac with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (by linear_combination h)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Subtype.ext (ha.trans hb.symm)
      · have htrue : f a = true := decide_eq_true ha
        rw [hab] at htrue
        have hb' : b.1 = t₁ := of_decide_eq_true htrue
        exact Subtype.ext (ha.trans hb'.symm)
      · have htrue : f b = true := decide_eq_true hb
        rw [← hab] at htrue
        have ha' : a.1 = t₁ := of_decide_eq_true htrue
        exact Subtype.ext (ha'.trans hb.symm)
      · exact Subtype.ext (ha.trans hb.symm)
    have hle := Nat.card_le_card_of_injective f hinj
    simpa using hle

/-- Over any finite field `F`, if `0 < d` and `Nat.gcd d (Nat.card F - 1) ∣ 2`,
then `x ^ d = y` has at most `2` solutions for any `y : F`. -/
theorem card_pow_eq_le_two_of_gcd_dvd_two {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 0 < d) (hgcd : Nat.gcd d (Nat.card F - 1) ∣ 2) (y : F) :
    Nat.card {x : F // x ^ d = y} ≤ 2 := by
  classical
  by_cases hempty : IsEmpty {x : F // x ^ d = y}
  · simp
  · obtain ⟨x₁, hx₁⟩ := not_isEmpty_iff.mp hempty
    let f : {x : F // x ^ d = y} → Bool := fun x ↦ decide (x.1 = x₁)
    have hinj : Function.Injective f := by
      intro a b hab
      have ha : a.1 = x₁ ∨ a.1 = -x₁ :=
        pow_eq_pow_iff_of_gcd_dvd_two hd hgcd (a.2.trans hx₁.symm)
      have hb : b.1 = x₁ ∨ b.1 = -x₁ :=
        pow_eq_pow_iff_of_gcd_dvd_two hd hgcd (b.2.trans hx₁.symm)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Subtype.ext (ha.trans hb.symm)
      · have htrue : f a = true := decide_eq_true ha
        rw [hab] at htrue
        exact Subtype.ext (ha.trans (of_decide_eq_true htrue).symm)
      · have htrue : f b = true := decide_eq_true hb
        rw [← hab] at htrue
        exact Subtype.ext ((of_decide_eq_true htrue).trans hb.symm)
      · exact Subtype.ext (ha.trans hb.symm)
    have hle := Nat.card_le_card_of_injective f hinj
    simpa using hle

/-- When `d` is even and positive over `GaloisField 3 n`, and `b ≠ 1`, any solution `x` to
`(x + 1) ^ d + x ^ d = b` satisfies `x ≠ 0` and `x ≠ -1`. -/
theorem card_negOneDiff_le_of_even_ne_one {n d : ℕ} (hd : 0 < d) (heven : Even d)
    {b : GaloisField 3 n} (hb : b ≠ 1) :
    Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤
      Nat.card {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} := by
  have h0_val : ((0 : GaloisField 3 n) + 1) ^ d + (0 : GaloisField 3 n) ^ d = 1 := by
    rw [zero_add, one_pow, zero_pow hd.ne', add_zero]
  have hm1_val : ((-1 : GaloisField 3 n) + 1) ^ d + (-1 : GaloisField 3 n) ^ d = 1 := by
    rw [neg_add_cancel, zero_pow hd.ne', zero_add, heven.neg_one_pow]
  let e : {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≃
      {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} :=
    { toFun := fun x ↦ ⟨x.1,
        fun hx0 ↦ hb (by have hx2 := x.2; rw [hx0, h0_val] at hx2; exact hx2.symm),
        fun hxm1 ↦ hb (by have hx2 := x.2; rw [hxm1, hm1_val] at hx2; exact hx2.symm),
        x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).le

private lemma card_option_eq (α : Type*) [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  let _ := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]

/-- When `d` is positive over `GaloisField 3 n`, at `b = 1` the solution count of
`(x + 1) ^ d + x ^ d = 1` exceeds the `{0, -1}`-excluded solution count by at most `2`. -/
theorem card_negOneDiff_le_of_even_one (n d : ℕ) :
    Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = 1} ≤
      Nat.card {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = 1} + 2 := by
  classical
  let f : {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = 1} →
      Option (Option {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = 1}) :=
    fun x ↦
      if hx0 : x.1 = 0 then none
      else if hxm1 : x.1 = -1 then some none
      else some (some ⟨x.1, hx0, hxm1, x.2⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · exact Subtype.ext (hx0.trans hy0.symm)
    · simp only [f, dite_eq_left_of_eq_true (eq_true hx0),
        dite_eq_right_of_eq_false (eq_false hy0)] at hxy
      split_ifs at hxy
    · simp only [f, dite_eq_right_of_eq_false (eq_false hx0),
        dite_eq_left_of_eq_true (eq_true hy0)] at hxy
      split_ifs at hxy
    · by_cases hxm1 : x.1 = -1 <;> by_cases hym1 : y.1 = -1
      · exact Subtype.ext (hxm1.trans hym1.symm)
      · simp only [f, dite_eq_right_of_eq_false (eq_false hx0),
          dite_eq_right_of_eq_false (eq_false hy0),
          dite_eq_left_of_eq_true (eq_true hxm1),
          dite_eq_right_of_eq_false (eq_false hym1)] at hxy
        cases hxy
      · simp only [f, dite_eq_right_of_eq_false (eq_false hx0),
          dite_eq_right_of_eq_false (eq_false hy0),
          dite_eq_right_of_eq_false (eq_false hxm1),
          dite_eq_left_of_eq_true (eq_true hym1)] at hxy
        cases hxy
      · simp only [f, dite_eq_right_of_eq_false (eq_false hx0),
          dite_eq_right_of_eq_false (eq_false hy0),
          dite_eq_right_of_eq_false (eq_false hxm1),
          dite_eq_right_of_eq_false (eq_false hym1)] at hxy
        exact Subtype.ext (Subtype.mk.inj (Option.some.inj (Option.some.inj hxy)))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [card_option_eq, card_option_eq] at hle
  exact hle

/-- When `d` is odd over `GaloisField 3 n` and `b ≠ ±1`, any solution `x` to
`(x + 1) ^ d + x ^ d = b` satisfies `x ≠ 0` and `x ≠ -1`. -/
theorem card_negOneDiff_le_of_odd_ne {n d : ℕ} (hodd : Odd d)
    {b : GaloisField 3 n} (hb1 : b ≠ 1) (hbm1 : b ≠ -1) :
    Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤
      Nat.card {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} := by
  have hd : d ≠ 0 := hodd.pos.ne'
  have h0_val : ((0 : GaloisField 3 n) + 1) ^ d + (0 : GaloisField 3 n) ^ d = 1 := by
    rw [zero_add, one_pow, zero_pow hd, add_zero]
  have hm1_val : ((-1 : GaloisField 3 n) + 1) ^ d + (-1 : GaloisField 3 n) ^ d = -1 := by
    rw [neg_add_cancel, zero_pow hd, zero_add, hodd.neg_one_pow]
  let e : {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≃
      {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} :=
    { toFun := fun x ↦ ⟨x.1,
        fun hx0 ↦ hb1 (by have hx2 := x.2; rw [hx0, h0_val] at hx2; exact hx2.symm),
        fun hxm1 ↦ hbm1 (by have hx2 := x.2; rw [hxm1, hm1_val] at hx2; exact hx2.symm),
        x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).le

/-- When `d` is odd over `GaloisField 3 n`, the solution count of
`(x + 1) ^ d + x ^ d = b` exceeds the `{0, -1}`-excluded solution count by at most `1`. -/
theorem card_negOneDiff_le_of_odd_pm_one {n d : ℕ} (hodd : Odd d) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤
      Nat.card {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} + 1 := by
  classical
  have hd : d ≠ 0 := hodd.pos.ne'
  have h0_val : ((0 : GaloisField 3 n) + 1) ^ d + (0 : GaloisField 3 n) ^ d = 1 := by
    rw [zero_add, one_pow, zero_pow hd, add_zero]
  have hm1_val : ((-1 : GaloisField 3 n) + 1) ^ d + (-1 : GaloisField 3 n) ^ d = -1 := by
    rw [neg_add_cancel, zero_pow hd, zero_add, hodd.neg_one_pow]
  let f : {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} →
      Option {x : GaloisField 3 n // x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} :=
    fun x ↦
      if hx : x.1 = 0 ∨ x.1 = -1 then none
      else some ⟨x.1, fun h ↦ hx (Or.inl h), fun h ↦ hx (Or.inr h), x.2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x.1 = 0 ∨ x.1 = -1 <;> by_cases hy : y.1 = 0 ∨ y.1 = -1
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Subtype.ext (hx.trans hy.symm)
      · exfalso
        have h1 : b = 1 := by rw [← x.2, hx, h0_val]
        have hm1 : b = -1 := by rw [← y.2, hy, hm1_val]
        exact neg_one_ne_one (hm1.symm.trans h1)
      · exfalso
        have hm1 : b = -1 := by rw [← x.2, hx, hm1_val]
        have h1 : b = 1 := by rw [← y.2, hy, h0_val]
        exact neg_one_ne_one (hm1.symm.trans h1)
      · exact Subtype.ext (hx.trans hy.symm)
    · simp only [f, dite_eq_left_of_eq_true (eq_true hx),
        dite_eq_right_of_eq_false (eq_false hy)] at hxy
      cases hxy
    · simp only [f, dite_eq_right_of_eq_false (eq_false hx),
        dite_eq_left_of_eq_true (eq_true hy)] at hxy
      cases hxy
    · simp only [f, dite_eq_right_of_eq_false (eq_false hx),
        dite_eq_right_of_eq_false (eq_false hy)] at hxy
      exact Subtype.ext (Subtype.mk.inj (Option.some.inj hxy))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [card_option_eq] at hle
  exact hle

/-- Splitting a finite subtype `{x : α // P x}` by a predicate `Q` bounds its cardinality by
`Nat.card {x : α // P x ∧ Q x} + Nat.card {x : α // P x ∧ ¬ Q x}`. -/
theorem card_subtype_split (α : Type*) [Finite α] (P Q : α → Prop) :
    Nat.card {x : α // P x} ≤
      Nat.card {x : α // P x ∧ Q x} + Nat.card {x : α // P x ∧ ¬ Q x} := by
  classical
  let f : {x : α // P x} → {x : α // P x ∧ Q x} ⊕ {x : α // P x ∧ ¬ Q x} :=
    fun x ↦ if hq : Q x.1 then Sum.inl ⟨x.1, x.2, hq⟩ else Sum.inr ⟨x.1, x.2, hq⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hqx : Q x.1 <;> by_cases hqy : Q y.1
    · simp only [f, dite_eq_left_of_eq_true (eq_true hqx),
        dite_eq_left_of_eq_true (eq_true hqy)] at hxy
      exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj hxy))
    · simp only [f, dite_eq_left_of_eq_true (eq_true hqx),
        dite_eq_right_of_eq_false (eq_false hqy)] at hxy
      cases hxy
    · simp only [f, dite_eq_right_of_eq_false (eq_false hqx),
        dite_eq_left_of_eq_true (eq_true hqy)] at hxy
      cases hxy
    · simp only [f, dite_eq_right_of_eq_false (eq_false hqx),
        dite_eq_right_of_eq_false (eq_false hqy)] at hxy
      exact Subtype.ext (Subtype.mk.inj (Sum.inr.inj hxy))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum] at hle
  exact hle

/-- If every element satisfying `P` also satisfies `Q`, then
`Nat.card {x : α // P x} ≤ Nat.card {x : α // Q x}`. -/
theorem card_subtype_mono {α : Type*} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x : α // P x} ≤ Nat.card {x : α // Q x} :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, h x.1 x.2⟩) fun _ _ hxy ↦
    Subtype.ext (Subtype.mk.inj hxy)

/-- A subsingleton subtype has cardinality at most `1`. -/
theorem card_subtype_le_one {α : Type*} [Finite α] {P : α → Prop}
    (h : ∀ x y : α, P x → P y → x = y) :
    Nat.card {x : α // P x} ≤ 1 := by
  let _ := Fintype.ofFinite {x : α // P x}
  have _ : Subsingleton {x : α // P x} := ⟨fun a b ↦ Subtype.ext (h a.1 b.1 a.2 b.2)⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

/-- An empty subtype has cardinality `0`. -/
theorem card_subtype_eq_zero {α : Type*} {P : α → Prop} (h : ∀ x, ¬ P x) :
    Nat.card {x : α // P x} = 0 := by
  have _ : IsEmpty {x : α // P x} := ⟨fun x ↦ h x.1 x.2⟩
  simp

/-- If `0 < d`, `Nat.gcd d (Nat.card F - 1) ∣ 2`, and every `x` satisfying `P x` solves
`(x + 1) ^ d + x ^ d = b` and satisfies `Q (x ^ d)`, then
`Nat.card {x : F // P x} ≤ Nat.card {u : F // Q u}`. -/
theorem card_fiber_le_of_pow_pred {F : Type*} [Field F] [Finite F] [CharP F 3]
    {d : ℕ} (hd : 0 < d) (hgcd : Nat.gcd d (Nat.card F - 1) ∣ 2) (b : F)
    (P Q : F → Prop) (hdiff : ∀ x, P x → (x + 1) ^ d + x ^ d = b)
    (hq : ∀ x, P x → Q (x ^ d)) :
    Nat.card {x : F // P x} ≤ Nat.card {u : F // Q u} :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1 ^ d, hq x.1 x.2⟩) fun x₁ x₂ h ↦
    Subtype.ext (eq_of_negOneDiff_eq_of_pow_eq hd hgcd
      ((hdiff x₁.1 x₁.2).trans (hdiff x₂.1 x₂.2).symm) (Subtype.mk.inj h))

end LinearAndFiberHelpers

end Papers.arxiv_2101_10543
