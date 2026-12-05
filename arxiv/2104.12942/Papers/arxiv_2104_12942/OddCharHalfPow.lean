module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqiang Wang, Dabin Zheng, "Several
   classes of PcN power functions over finite fields", arXiv:2104.12942 (v1),
   https://arxiv.org/abs/2104.12942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
public import Papers.arxiv_2104_12942.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Data.Nat.PadicValNat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Odd-Characteristic Half-Power Monomials $x^{(p^k + 1)/2}$

This module formalizes Section 2, Lemma 3 of Wang and Zheng
(`arXiv:2104.12942v1`), characterizing the $(-1)$-$\mathrm{PcN}$ property and exact
$(-1)$-differential uniformity of the half-power monomial $F(x) = x^{(p^k + 1)/2}$ over
odd-characteristic finite fields $\mathbb{F}_{p^m}$:

- `half_pow_add_one_isPcN_of_lt`: when $v_2(m) < v_2(k)$, $F(x) = x^{(p^k + 1)/2}$ is
  $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$.
- `half_pow_add_one_isPcN_iff`: sharp $(-1)$-$\mathrm{PcN}$ characterization showing that for
  any odd prime $p$ and positive integers $k, m$, $F(x) = x^{(p^k + 1)/2}$ is
  $(-1)$-$\mathrm{PcN}$ over $\mathbb{F}_{p^m}$ if and only if $v_2(m) < v_2(k)$.
- `half_pow_add_one_cDiffUniformity_ge_of_gt`: when $v_2(k) < v_2(m)$,
  ${}_{-1}\Delta_F \ge (p^{\gcd(k, m)} + 1)/2 > 1$, so $F$ is not $(-1)$-$\mathrm{PcN}$.
- `half_pow_add_one_cDiffUniformity_eq_of_gt`: when $v_2(k) < v_2(m)$,
  ${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1)/2$.

## Main declarations

- `half_pow_add_one_isPcN_of_lt`
- `half_pow_add_one_isPcN_iff`
- `half_pow_add_one_cDiffUniformity_ge_of_gt`
- `half_pow_add_one_cDiffUniformity_eq_of_gt`

## Source correspondence

- `main.tex` (Section 2).

## Formalization Notes

None in this module (see `Papers/arxiv_2104_12942/Errata.lean` for paper-level errata items).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

/-!
### 1. Arithmetic, finite-field, and quadratic-extension helpers
-/

section Helpers

lemma ringChar_eq_of_natCard_eq_pow {p m : ℕ} (hp : p.Prime) (_hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    ringChar K = p := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨q, hq⟩ := CharP.exists K
  obtain ⟨n, hq_prime, hn⟩ := FiniteField.card K q
  have hcard : q ^ (n : ℕ) = p ^ m := by rw [← hn, ← Nat.card_eq_fintype_card, hK]
  have hqp : q = p := (Nat.Prime.eq_one_or_self_of_dvd hp q
    (hq_prime.dvd_of_dvd_pow (hcard ▸ dvd_pow_self q n.property.ne'))).resolve_left hq_prime.ne_one
  subst hqp
  exact CharP.ringChar_of_prime_eq_zero hq_prime (CharP.cast_eq_zero K q)

lemma neg_one_ne_one_of_odd_prime {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    (-1 : K) ≠ 1 := by
  have hrc : ringChar K = p := ringChar_eq_of_natCard_eq_pow hp hm hK
  exact Ring.neg_one_ne_one_of_char_ne_two (hrc ▸ hp2)

lemma two_ne_zero_of_odd_prime {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    (2 : K) ≠ 0 := by
  intro h2
  apply neg_one_ne_one_of_odd_prime hp hp2 hm hK
  linear_combination -h2

lemma pow_natCard_eq_self_in_field {K : Type*} [Field K] [Finite K] (x : K) :
    x ^ Nat.card K = x := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

lemma pow_natCard_sub_one_eq_one_in_field {K : Type*} [Field K] [Finite K]
    {x : K} (hx : x ≠ 0) :
    x ^ (Nat.card K - 1) = 1 := by
  let _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one x hx

lemma units_pow_natCard_sub_one_eq_one {K : Type*} [Field K] [Finite K] (u : Kˣ) :
    u ^ (Nat.card K - 1) = 1 :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact pow_natCard_sub_one_eq_one_in_field u.ne_zero)

lemma pow_eq_pow_of_modEq {K : Type*} [Field K] [Finite K] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hmod : a ≡ b [MOD Nat.card K - 1]) (x : K) :
    x ^ a = x ^ b := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow ha.ne', zero_pow hb.ne']
  · let u : Kˣ := Units.mk0 x hx
    have hu : u ^ a = u ^ b := by
      rw [pow_eq_pow_iff_modEq]
      exact hmod.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr (units_pow_natCard_sub_one_eq_one u))
    exact (Units.val_pow_eq_pow_val u a).symm.trans
      ((congrArg Units.val hu).trans (Units.val_pow_eq_pow_val u b))

lemma odd_pow_modEq_one_or_three {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
  rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, ht⟩; omega

lemma even_of_padicValNat_two_pos {k : ℕ} (hk : 0 < k) (hv : 0 < padicValNat 2 k) :
    Even k := by
  have h2 : 2 ^ 1 ∣ k := (Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne').mpr
    (by rw [← Nat.padicValNat_def]; exact hv)
  rw [pow_one] at h2; exact even_iff_two_dvd.mpr h2

lemma pow_modEq_one_of_even {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : Even k) :
    p ^ k ≡ 1 [MOD 4] := by
  rcases hk with ⟨r, rfl⟩
  rcases (hp.odd_of_ne_two hp2).pow (n := r) with ⟨t, ht⟩
  change p ^ (r + r) % 4 = 1 % 4
  rw [← two_mul, mul_comm 2 r, pow_mul, ht]
  have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
  omega

lemma pow_add_one_div_two_mul_two {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by
  rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, ht⟩; omega

lemma odd_pow_add_one_div_two_of_modEq_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p ^ k ≡ 1 [MOD 4]) :
    Odd ((p ^ k + 1) / 2) := by
  rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, ht⟩
  have hm : p ^ k % 4 = 1 := hmod
  exact ⟨(p ^ k - 1) / 4, by omega⟩

lemma even_pow_add_one_div_two_of_modEq_three {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p ^ k ≡ 3 [MOD 4]) :
    Even ((p ^ k + 1) / 2) := by
  rcases (hp.odd_of_ne_two hp2).pow (n := k) with ⟨t, ht⟩
  have hm : p ^ k % 4 = 3 := hmod
  exact ⟨(p ^ k + 1) / 4, by omega⟩

lemma padicValNat_two_eq_zero_of_modEq_three {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hmod : p ^ k ≡ 3 [MOD 4]) :
    padicValNat 2 k = 0 := by
  by_contra hne
  have h1 : p ^ k % 4 = 1 :=
    pow_modEq_one_of_even hp hp2 (even_of_padicValNat_two_pos hk (Nat.pos_of_ne_zero hne))
  have h3 : p ^ k % 4 = 3 := hmod
  omega

lemma not_isSquare_neg_one_of_modEq_three {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hm3 : p ^ m ≡ 3 [MOD 4]) :
    ¬ IsSquare (-1 : K) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hr2 : r ^ 2 = -1 := by simpa [sq] using hr.symm
  have hr4 : r ^ 4 = 1 := by calc r ^ 4 = (r ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hr2]; ring
  have hflt : r ^ (p ^ m - 1) = 1 := by rw [← hK]; exact pow_natCard_sub_one_eq_one_in_field hr0
  have hm_val : p ^ m % 4 = 3 := hm3
  rw [show p ^ m - 1 = 4 * ((p ^ m - 1) / 4) + 2 by omega, pow_add, pow_mul, hr4, one_pow,
    one_mul, hr2] at hflt
  exact neg_one_ne_one_of_odd_prime hp hp2 hm hK hflt

private lemma isPcN_pow_inv_iff_of_ne_zero {K : Type*} [Field K] [Finite K] {c : K}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hinv : d * e ≡ 1 [MOD Nat.card K - 1]) :
    IsPcN K c (fun x ↦ x ^ d) ↔ IsPcN K ((c⁻¹) ^ e) (fun x ↦ x ^ e) := by
  have hpow_de : ∀ z : K, (z ^ d) ^ e = z := fun z ↦ by
    rw [← pow_mul]; simpa using pow_eq_pow_of_modEq (mul_pos hd he) zero_lt_one hinv z
  have hpow_ed : ∀ z : K, (z ^ e) ^ d = z := fun z ↦ by
    rw [← pow_mul, mul_comm]; simpa using pow_eq_pow_of_modEq (mul_pos hd he) zero_lt_one hinv z
  have hce1 : (c⁻¹) ^ e ≠ 1 := fun h1 ↦ hc1 (inv_eq_one.mp (by
    have h2 := congrArg (fun z : K ↦ z ^ d) h1; rwa [hpow_ed, one_pow] at h2))
  have hdir : ∀ {c₀ : K} {d₀ e₀ : ℕ}, c₀ ≠ 0 → c₀ ≠ 1 →
      (∀ z : K, (z ^ d₀) ^ e₀ = z) → (∀ z : K, (z ^ e₀) ^ d₀ = z) →
      IsPcN K c₀ (fun x ↦ x ^ d₀) → IsPcN K ((c₀⁻¹) ^ e₀) (fun x ↦ x ^ e₀) := by
    intro c₀ d₀ e₀ hc₀0 hc₀1 hde hed hpcn
    have hce₀1 : (c₀⁻¹) ^ e₀ ≠ 1 := fun h1 ↦ hc₀1 (inv_eq_one.mp (by
      have h2 := congrArg (fun z : K ↦ z ^ d₀) h1; rwa [hed, one_pow] at h2))
    rw [isPcN_iff_forall_existsUnique hc₀1] at hpcn
    rw [isPcN_iff_forall_existsUnique hce₀1]
    intro a b
    obtain ⟨x₀, hx₀, huniq⟩ := hpcn b a
    refine ⟨c₀ * x₀ ^ d₀, ?_, ?_⟩
    · simp only [cDeriv_apply] at hx₀ ⊢
      have hsub : (x₀ + b) ^ d₀ - a = c₀ * x₀ ^ d₀ := by linear_combination hx₀
      rw [← hsub, sub_add_cancel, hde, hsub, ← mul_pow, inv_mul_cancel_left₀ hc₀0, hde]; ring
    · intro y hy
      simp only [cDeriv_apply] at hy
      have hx : cDeriv K c₀ (fun z ↦ z ^ d₀) b ((c₀⁻¹) ^ e₀ * y ^ e₀) = a := by
        simp only [cDeriv_apply]
        have hxa : (c₀⁻¹) ^ e₀ * y ^ e₀ + b = (y + a) ^ e₀ := by linear_combination -hy
        rw [hxa, hed, mul_pow, hed, hed, mul_inv_cancel_left₀ hc₀0]; ring
      have h1 := congrArg (fun z : K ↦ c₀ * z ^ d₀) (huniq _ hx)
      rwa [mul_pow, hed, hed, mul_inv_cancel_left₀ hc₀0] at h1
  refine ⟨hdir hc0 hc1 hpow_de hpow_ed, fun h ↦ ?_⟩
  have hce0 : (c⁻¹) ^ e ≠ 0 := pow_ne_zero e (inv_ne_zero hc0)
  have hcc : (((c⁻¹) ^ e)⁻¹) ^ d = c := by
    rw [← inv_pow, inv_inv, hpow_ed]
  simpa only [hcc] using hdir hce0 hce1 hpow_ed hpow_de h

/-- Quadratic extension `AdjoinRoot (X ^ 2 - C ω)` attached to a non-square `ω : K`. -/
abbrev QuadExt {K : Type*} [Field K] (ω : K) : Type _ :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C ω : K[X])

lemma irreducible_X_sq_sub_C {K : Type*} [Field K] {ω : K} (hω : ¬ IsSquare ω) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X]) := by
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.monic_X_pow_add_C (-ω) two_ne_zero
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_X_pow_add_C
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := by rintro rfl; simp [hpq] at hmonic
  have hq0 : q ≠ 0 := by rintro rfl; simp [hpq] at hmonic
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  rcases Nat.eq_zero_or_pos p.natDegree with hp_deg | _
  · left; rw [Polynomial.isUnit_iff]
    refine ⟨p.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hp0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, h0, map_zero]),
      (Polynomial.eq_C_of_natDegree_eq_zero hp_deg).symm⟩
  · rcases Nat.eq_zero_or_pos q.natDegree with hq_deg | _
    · right; rw [Polynomial.isUnit_iff]
      refine ⟨q.coeff 0, isUnit_iff_ne_zero.mpr fun h0 ↦ hq0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero]),
        (Polynomial.eq_C_of_natDegree_eq_zero hq_deg).symm⟩
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      have hp_form := Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le
      have ha_ne : p.coeff 1 ≠ 0 := fun h0 ↦ by
        rw [hp_form, h0, map_zero, zero_mul, zero_add] at hp1; simp at hp1
      let r : K := -p.coeff 0 / p.coeff 1
      have hpr : p.eval r = 0 := by
        rw [hp_form]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        field_simp [ha_ne]; ring
      have hfr : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).eval r = 0 := by
        rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hfr
      exact hω ⟨r, by rw [← sq, hfr]⟩

lemma exists_not_isSquare_of_odd_prime {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    ∃ ω : K, ¬ IsSquare ω := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (fun x : K ↦ x ^ 2) := fun ω ↦ by
    obtain ⟨r, hr⟩ := hall ω; exact ⟨r, by dsimp only; rw [sq, hr]⟩
  exact neg_one_ne_one_of_odd_prime hp hp2 hm hK
    ((Finite.injective_iff_surjective.symm.mp hsurj) (by ring : (-1 : K) ^ 2 = (1 : K) ^ 2))

lemma quadExt_natCard {K : Type*} [Field K] [Finite K] {ω : K} (hω : ¬ IsSquare ω) :
    @Nat.card (QuadExt ω) = (Nat.card K) ^ 2 := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.monic_X_pow_add_C (-ω) two_ne_zero
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.natDegree_X_pow_add_C
  have hfin : Module.finrank K (QuadExt ω) = 2 := by
    rw [(AdjoinRoot.powerBasis' hmonic).finrank]; simp [AdjoinRoot.powerBasis', hdeg]
  have : Module.Finite K (QuadExt ω) := (AdjoinRoot.powerBasis' hmonic).finite
  have : Finite (QuadExt ω) := Module.finite_of_finite K
  rw [Module.natCard_eq_pow_finrank (K := K) (V := QuadExt ω), hfin]

lemma quadExt_isSquare_algebraMap {K : Type*} [Field K] [Finite K] {ω : K}
    (hω : ¬ IsSquare ω) (x : K) :
    @IsSquare (QuadExt ω) _ (algebraMap K (QuadExt ω) x) := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).Monic := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.monic_X_pow_add_C (-ω) two_ne_zero
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C ω : K[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]; exact Polynomial.natDegree_X_pow_add_C
  have hfin : Module.finrank K (QuadExt ω) = 2 := by
    rw [(AdjoinRoot.powerBasis' hmonic).finrank]; simp [AdjoinRoot.powerBasis', hdeg]
  have : Module.Finite K (QuadExt ω) := (AdjoinRoot.powerBasis' hmonic).finite
  have : Finite (QuadExt ω) := Module.finite_of_finite K
  exact FiniteField.isSquare_algebraMap_of_two_dvd_finrank ⟨1, hfin⟩ x

lemma frobenius_pow_add_sub_helpers {p k : ℕ} (hp : p.Prime)
    {E : Type*} [Field E] [CharP E p] (a b : E) :
    (a + b) ^ (p ^ k + 1) + (a - b) ^ (p ^ k + 1) =
      2 * (a ^ (p ^ k + 1) + b ^ (p ^ k + 1)) ∧
    (a + b) ^ (p ^ k + 1) - (a - b) ^ (p ^ k + 1) =
      2 * (a ^ (p ^ k) * b + a * b ^ (p ^ k)) := by
  have : ExpChar E p := ExpChar.prime hp
  have h1 : (a + b) ^ (p ^ k + 1) = (a ^ (p ^ k) + b ^ (p ^ k)) * (a + b) := by
    rw [pow_succ, add_pow_expChar_pow]
  have h2 : (a - b) ^ (p ^ k + 1) = (a ^ (p ^ k) - b ^ (p ^ k)) * (a - b) := by
    rw [pow_succ, sub_pow_expChar_pow]
  rw [h1, h2]
  refine ⟨by ring, by ring⟩

lemma two_pow_add_one_eq_four {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {E : Type*} [Field E] [CharP E p] :
    (2 : E) ^ (p ^ k + 1) = 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hdvd : p ∣ 2 := ⟨t, ht⟩
    have := Nat.le_of_dvd zero_lt_two hdvd
    have := hp.two_le
    exact hp2 (by omega)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  have hpk : (2 : ZMod p) ^ (p ^ k) = 2 := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih]
      calc (2 : ZMod p) ^ p = (2 : ZMod p) ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
        _ = (2 : ZMod p) ^ (p - 1) * 2 := pow_succ _ _
        _ = 2 := by rw [hflt, one_mul]
  have h4 : (2 : ZMod p) ^ (p ^ k + 1) = 4 := by rw [pow_succ, hpk]; norm_num
  have hcast := congrArg (ZMod.castHom (dvd_refl p) E) h4
  simpa only [map_pow, map_ofNat] using hcast

end Helpers

/-!
### 2. Half-power monomials $x^{(p^k + 1)/2}$
-/

section HalfPowerMonomial

private lemma gcd_pow_add_one_two_mul_pow_add_one_of_lt {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hlt : padicValNat 2 m < padicValNat 2 k) :
    Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) = 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hk_even : Even k := even_of_padicValNat_two_pos hk (by omega)
  have hk1 : p ^ k ≡ 1 [MOD 4] := pow_modEq_one_of_even hp hp2 hk_even
  have hnot4 : ¬ 4 ∣ p ^ k + 1 := by
    have : p ^ k % 4 = 1 := hk1
    omega
  set g := Nat.gcd k m
  have heven_quot : Even (k / g) := by
    by_contra hodd_q
    rw [Nat.not_even_iff_odd] at hodd_q
    have h2_not_q : ¬ 2 ∣ k / g := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd_q) (even_iff_two_dvd.mpr h2)
    have h2_k : 2 ^ padicValNat 2 k ∣ k := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 k
    have h2_m : 2 ^ (padicValNat 2 m + 1) ∣ k :=
      dvd_trans (Nat.pow_dvd_pow 2 hlt) h2_k
    have hcop_q : Nat.Coprime (2 ^ (padicValNat 2 m + 1)) (k / g) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_not_q)
    have h2_g : 2 ^ (padicValNat 2 m + 1) ∣ g := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)] at h2_m
      exact hcop_q.dvd_of_dvd_mul_right h2_m
    have h2_m' : 2 ^ (padicValNat 2 m + 1) ∣ m := dvd_trans h2_g (Nat.gcd_dvd_right k m)
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hm.ne', ← Nat.padicValNat_def] at h2_m'
    omega
  have hgcd_eq : Nat.gcd (p ^ k + 1) (p ^ m + 1) = 2 := by
    apply Nat.dvd_antisymm
    · have hdvd_2 : Nat.gcd (p ^ k + 1) (p ^ m + 1) ∣
          Nat.gcd (p ^ (2 * k) - 1) (p ^ (2 * m) - 1) := by
        refine Nat.dvd_gcd ?_ ?_
        · refine dvd_trans (Nat.gcd_dvd_left _ _) ⟨p ^ k - 1, ?_⟩
          have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
          have hsq : (p ^ k) ^ 2 = (p ^ k + 1) * (p ^ k - 1) + 1 := by zify [hx]; ring
          rw [mul_comm 2 k, pow_mul, hsq, Nat.add_sub_cancel]
        · refine dvd_trans (Nat.gcd_dvd_right _ _) ⟨p ^ m - 1, ?_⟩
          have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
          have hsq : (p ^ m) ^ 2 = (p ^ m + 1) * (p ^ m - 1) + 1 := by zify [hx]; ring
          rw [mul_comm 2 m, pow_mul, hsq, Nat.add_sub_cancel]
      rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hdvd_2
      change Nat.gcd (p ^ k + 1) (p ^ m + 1) ∣ p ^ (2 * g) - 1 at hdvd_2
      obtain ⟨r, hr⟩ := heven_quot
      have hk_fac : k = (2 * g) * r := by
        calc k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)).symm
          _ = g * (r + r) := by rw [hr]
          _ = (2 * g) * r := by ring
      have hdvd_sub : p ^ (2 * g) - 1 ∣ p ^ k - 1 := by
        rw [hk_fac, Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one,
          Nat.mul_mod_right, pow_zero, Nat.sub_self]
      have hdvd_pair : Nat.gcd (p ^ k + 1) (p ^ m + 1) ∣ Nat.gcd (p ^ k + 1) (p ^ k - 1) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans hdvd_2 hdvd_sub)
      have hself : Nat.gcd (p ^ k + 1) (p ^ k - 1) = 2 := by
        apply Nat.dvd_antisymm
        · have hsub : Nat.gcd (p ^ k + 1) (p ^ k - 1) ∣ (p ^ k + 1) - (p ^ k - 1) :=
            Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
          have hdiff : (p ^ k + 1) - (p ^ k - 1) = 2 := by omega
          rwa [hdiff] at hsub
        · refine Nat.dvd_gcd ?_ ?_
          · rcases hp_odd.pow (n := k) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          · rcases hp_odd.pow (n := k) with ⟨t, ht⟩; exact ⟨t, by omega⟩
      rwa [hself] at hdvd_pair
    · refine Nat.dvd_gcd ?_ ?_
      · rcases hp_odd.pow (n := k) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      · rcases hp_odd.pow (n := m) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  have hdvd4 : Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣ 4 := by
    have hmul : Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣
        Nat.gcd (2 * (p ^ k + 1)) (2 * (p ^ m + 1)) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_mul_left, hgcd_eq] at hmul
    exact hmul
  have h2dvd : 2 ∣ Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) := by
    refine Nat.dvd_gcd ?_ (dvd_mul_right 2 _)
    rcases hp_odd.pow (n := k) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  obtain ⟨s, hs⟩ := h2dvd
  rw [hs] at hdvd4
  have hs_dvd2 : s ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd4
  rcases (Nat.dvd_prime Nat.prime_two).mp hs_dvd2 with rfl | rfl
  · omega
  · exfalso
    apply hnot4
    have hl := Nat.gcd_dvd_left (p ^ k + 1) (2 * (p ^ m + 1))
    rw [hs] at hl
    exact hl

private lemma eq_one_of_add_inv_eq_two {E : Type*} [Field E] {A B : E}
    (hA : A ≠ 0) (hsum : A + B = 2) (hinv : A * B = 1) : A = 1 := by
  have hmul : A * (A - 1) ^ 2 = 0 := by
    linear_combination A ^ 2 * hsum - A * hinv
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hA))

private lemma eq_neg_one_of_add_inv_eq_neg_two {E : Type*} [Field E] {A B : E}
    (hA : A ≠ 0) (hsum : A + B = 2 * -1) (hinv : A * B = 1) : A = -1 := by
  have hmul : A * (A + 1) ^ 2 = 0 := by
    linear_combination A ^ 2 * hsum - A * hinv
  exact add_eq_zero_iff_eq_neg.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hA))

private lemma exists_quadExt_unit_witness {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    {ω : K} (hω : ¬ IsSquare ω)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X]))] (x : K) :
    ∃ δ : (QuadExt ω)ˣ,
      (algebraMap K (QuadExt ω) (x + 1) =
        (((δ : QuadExt ω) + ((δ⁻¹ : (QuadExt ω)ˣ) : QuadExt ω)) / 2) ^ 2) ∧
      ((δ : QuadExt ω) ^ (p ^ k + 1) + ((δ⁻¹ : (QuadExt ω)ˣ) : QuadExt ω) ^ (p ^ k + 1) =
        2 * algebraMap K (QuadExt ω)
          (cDeriv K (-1) (fun z ↦ z ^ ((p ^ k + 1) / 2)) 1 x)) ∧
      ((δ ^ (2 * (p ^ m - 1)) = 1) ∨ (δ ^ (2 * (p ^ m + 1)) = 1)) := by
  let E := QuadExt ω
  set e := (p ^ k + 1) / 2
  have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hω, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hrcE : ringChar E = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
  have : CharP E p := by
    have hcp : CharP E (ringChar E) := inferInstance
    rwa [hrcE] at hcp
  have h2E : (2 : E) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
  have h4E : (4 : E) ≠ 0 := by
    intro h4; apply h2E
    have hmul : (2 : E) * 2 = 0 := by linear_combination h4
    exact (mul_eq_zero.mp hmul).resolve_left h2E
  have h2pow : (2 : E) ^ (p ^ k + 1) = 4 := two_pow_add_one_eq_four hp hp2
  have hfrob := frobenius_pow_add_sub_helpers (p := p) (k := k) (E := E) hp
  obtain ⟨u, hu⟩ := quadExt_isSquare_algebraMap hω x
  obtain ⟨v, hv⟩ := quadExt_isSquare_algebraMap hω (x + 1)
  have hu2 : u ^ 2 = algebraMap K E x := by rw [sq, ← hu]
  have hv2 : v ^ 2 = algebraMap K E (x + 1) := by rw [sq, ← hv]
  have hvu : (v - u) * (v + u) = 1 := by
    have hdiff : v ^ 2 - u ^ 2 = 1 := by rw [hv2, hu2, map_add, map_one]; ring
    linear_combination hdiff
  have hd_ne : v - u ≠ 0 := left_ne_zero_of_mul_eq_one hvu
  let δ : Eˣ := Units.mk0 (v - u) hd_ne
  have hδ_val : (δ : E) = v - u := rfl
  have hδ_inv : ((δ⁻¹ : Eˣ) : E) = v + u := by
    apply mul_left_cancel₀ hd_ne
    change (δ : E) * ((δ⁻¹ : Eˣ) : E) = (v - u) * (v + u)
    rw [Units.mul_inv, hvu]
  have hv_eq : v = ((δ : E) + ((δ⁻¹ : Eˣ) : E)) / 2 := by
    rw [hδ_val, hδ_inv]; field_simp [h2E]; ring
  have hu_eq : u = (((δ⁻¹ : Eˣ) : E) - (δ : E)) / 2 := by
    rw [hδ_val, hδ_inv]; field_simp [h2E]; ring
  have hsum_pow : (δ : E) ^ (p ^ k + 1) + ((δ⁻¹ : Eˣ) : E) ^ (p ^ k + 1) =
      2 * algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x) := by
    have h1 : v ^ (p ^ k + 1) + u ^ (p ^ k + 1) =
        algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x) := by
      rw [← he_mul, pow_mul, pow_mul, hv2, hu2]
      simp only [cDeriv_apply, map_sub, map_mul, map_neg, map_one, map_pow]
      ring
    have h2 : v ^ (p ^ k + 1) + u ^ (p ^ k + 1) =
        (((δ : E) + ((δ⁻¹ : Eˣ) : E)) / 2) ^ (p ^ k + 1) +
        (((δ : E) - ((δ⁻¹ : Eˣ) : E)) / 2) ^ (p ^ k + 1) := by
      have hev : Even (p ^ k + 1) := ⟨e, by omega⟩
      rw [hv_eq, hu_eq]
      congr 1
      rw [← hev.neg_pow]
      congr 1
      field_simp [h2E]
      ring
    rw [h1] at h2
    rw [div_pow, div_pow, h2pow, ← add_div, (hfrob (δ : E) ((δ⁻¹ : Eˣ) : E)).1] at h2
    have h3 : (4 : E) * algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x) =
        2 * ((δ : E) ^ (p ^ k + 1) + ((δ⁻¹ : Eˣ) : E) ^ (p ^ k + 1)) := by
      rw [h2]; field_simp [h4E]
    apply mul_left_cancel₀ h2E
    linear_combination -h3
  have hpm_u : u ^ (p ^ m) = u ∨ u ^ (p ^ m) = -u := by
    have hsq : (u ^ (p ^ m)) ^ 2 = u ^ 2 := by
      rw [← pow_mul, mul_comm (p ^ m) 2, pow_mul, hu2, ← map_pow, ← hK,
        pow_natCard_eq_self_in_field]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hpm_v : v ^ (p ^ m) = v ∨ v ^ (p ^ m) = -v := by
    have hsq : (v ^ (p ^ m)) ^ 2 = v ^ 2 := by
      rw [← pow_mul, mul_comm (p ^ m) 2, pow_mul, hv2, ← map_pow, ← hK,
        pow_natCard_eq_self_in_field]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have : ExpChar E p := ExpChar.prime hp
  have hδ_pm : (δ : E) ^ (p ^ m) = v ^ (p ^ m) - u ^ (p ^ m) := by
    rw [hδ_val, sub_pow_expChar_pow]
  refine ⟨δ, ?_, hsum_pow, ?_⟩
  · change algebraMap K E (x + 1) = (((δ : E) + ((δ⁻¹ : Eˣ) : E)) / 2) ^ 2
    rw [← hv_eq]
    exact hv2.symm
  rcases hpm_u with hu_pos | hu_neg <;> rcases hpm_v with hv_pos | hv_neg
  · left
    have h1 : δ ^ (p ^ m - 1) = 1 := by
      apply mul_left_cancel (a := δ)
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos), mul_one]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, hδ_pm, hu_pos, hv_pos, ← hδ_val])
    rw [mul_comm, pow_mul, h1, one_pow]
  · right
    have h1 : δ ^ (p ^ m + 1) = -1 := by
      rw [pow_succ δ (p ^ m)]; apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, hδ_pm, hu_pos, hv_neg,
        show -v - u = -(v + u) by ring, ← hδ_inv, neg_mul, mul_comm, Units.mul_inv,
        Units.val_neg, Units.val_one]
    rw [mul_comm, pow_mul, h1, neg_one_sq]
  · right
    have h1 : δ ^ (p ^ m + 1) = 1 := by
      rw [pow_succ δ (p ^ m)]; apply Units.ext
      rw [Units.val_mul, Units.val_pow_eq_pow_val, hδ_pm, hu_neg, hv_pos,
        show v - -u = v + u by ring, ← hδ_inv, mul_comm, Units.mul_inv, Units.val_one]
    rw [mul_comm, pow_mul, h1, one_pow]
  · left
    have h1 : δ ^ (p ^ m - 1) = -1 := by
      apply mul_left_cancel (a := δ)
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp.pos)]
      exact Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, hδ_pm, hu_neg, hv_neg, hδ_val]
        simp only [Units.val_neg, Units.val_one]; ring)
    rw [mul_comm, pow_mul, h1, neg_one_sq]

private lemma exists_quadExt_neg_one_root {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) (hk1 : p ^ k ≡ 1 [MOD 4])
    {ω : K} (hω : ¬ IsSquare ω)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X]))] :
    ∃ δm : (QuadExt ω)ˣ,
      δm ^ 2 = -1 ∧ δm ^ (p ^ k + 1) = -1 ∧
      δm ^ (2 * (p ^ m - 1)) = 1 ∧ δm ^ (2 * (p ^ m + 1)) = 1 := by
  let E := QuadExt ω
  obtain ⟨i, hi⟩ := quadExt_isSquare_algebraMap hω (-1 : K)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi, map_neg, map_one]
  have hi_ne : i ≠ 0 := by rintro rfl; simp at hi2
  let δm : Eˣ := Units.mk0 i hi_ne
  refine ⟨δm, Units.ext (by simpa [δm] using hi2), ?_, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    change i ^ (p ^ k + 1) = -1
    have hk_val : p ^ k % 4 = 1 := hk1
    have hi4 : i ^ 4 = 1 := by
      calc i ^ 4 = (i ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hi2]
        _ = 1 := by ring
    have hdec : p ^ k + 1 = 4 * ((p ^ k + 1) / 4) + 2 := by omega
    rw [hdec, pow_add, pow_mul, hi4, one_pow, one_mul, hi2]
  · apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    change i ^ (2 * (p ^ m - 1)) = 1
    rw [pow_mul, hi2, ← hK]
    rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩
    exact Even.neg_one_pow ⟨t, by rw [hK]; omega⟩
  · apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
    change i ^ (2 * (p ^ m + 1)) = 1
    rw [pow_mul, hi2]
    rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩
    exact Even.neg_one_pow ⟨t + 1, by omega⟩

/-- For an odd prime $p$ and positive integers $m, k$ with $v_2(m) < v_2(k)$, the half-power
monomial $F(x) = x^{(p^k + 1)/2}$ is $(-1)$-$\mathrm{PcN}$ over any finite field $K$ of
cardinality $p^m$. -/
theorem half_pow_add_one_isPcN_of_lt {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hlt : padicValNat 2 m < padicValNat 2 k) :
    IsPcN K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) := by
  have hk_even : Even k := even_of_padicValNat_two_pos hk (by omega)
  have hk1 : p ^ k ≡ 1 [MOD 4] := pow_modEq_one_of_even hp hp2 hk_even
  set e := (p ^ k + 1) / 2
  have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have he_odd : Odd e := odd_pow_add_one_div_two_of_modEq_one hp hp2 hk1
  have he_pos : 0 < e := he_odd.pos
  have hcop : Nat.Coprime e (Nat.card K - 1) := by
    rw [hK]
    have hgcd := Nat.gcd_pow_add_one_div_two_pow_sub_one_of_modEq_one hp hp2 hk hm hk1
    rw [ite_eq_left hlt.le] at hgcd
    exact hgcd
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  refine isPcN_pow_of_ne_one_of_coprime_of_injective hc1 he_pos hcop fun x₁ x₂ hderiv ↦ ?_
  obtain ⟨ω, hω⟩ := exists_not_isSquare_of_odd_prime hp hp2 hm hK
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  let E := QuadExt ω
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hω, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hrcE : ringChar E = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
  have : CharP E p := by
    have hcp : CharP E (ringChar E) := inferInstance
    rwa [hrcE] at hcp
  have h2E : (2 : E) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
  have hgcd_sub : Nat.gcd (p ^ k + 1) (2 * (p ^ m - 1)) = 2 := by
    rw [← he_mul, Nat.gcd_mul_left]
    have hc := Nat.gcd_pow_add_one_div_two_pow_sub_one_of_modEq_one hp hp2 hk hm hk1
    rw [ite_eq_left hlt.le] at hc
    rw [hc, mul_one]
  have hgcd_add : Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) = 2 :=
    gcd_pow_add_one_two_mul_pow_add_one_of_lt hp hp2 hk hm hlt
  have h_ex_delta : ∀ x : K, ∃ δ : Eˣ,
      (algebraMap K E (x + 1) = (((δ : E) + ((δ⁻¹ : Eˣ) : E)) / 2) ^ 2) ∧
      ((δ : E) ^ (p ^ k + 1) + ((δ⁻¹ : Eˣ) : E) ^ (p ^ k + 1) =
        2 * algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x)) ∧
      ((δ ^ (2 * (p ^ m - 1)) = 1) ∨ (δ ^ (2 * (p ^ m + 1)) = 1)) :=
    exists_quadExt_unit_witness hp hp2 hm hK hω
  have h_pm_of_same_branch : ∀ {δ δ₀ : Eˣ},
      δ ^ (p ^ k + 1) = δ₀ ^ (p ^ k + 1) →
      ((δ ^ (2 * (p ^ m - 1)) = 1 ∧ δ₀ ^ (2 * (p ^ m - 1)) = 1) ∨
        (δ ^ (2 * (p ^ m + 1)) = 1 ∧ δ₀ ^ (2 * (p ^ m + 1)) = 1)) →
      δ = δ₀ ∨ δ = -δ₀ := by
    intro δ δ₀ hpk hbr
    let u := δ * δ₀⁻¹
    have hu_pk : u ^ (p ^ k + 1) = 1 := by rw [mul_pow, inv_pow, hpk, mul_inv_cancel]
    have hu2 : u ^ 2 = 1 := by
      rcases hbr with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hu_m : u ^ (2 * (p ^ m - 1)) = 1 := by rw [mul_pow, inv_pow, ha, hb, inv_one, mul_one]
        have hgcd2 : u ^ Nat.gcd (p ^ k + 1) (2 * (p ^ m - 1)) = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
          exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hu_pk, orderOf_dvd_iff_pow_eq_one.mpr hu_m⟩
        rwa [hgcd_sub] at hgcd2
      · have hu_m : u ^ (2 * (p ^ m + 1)) = 1 := by rw [mul_pow, inv_pow, ha, hb, inv_one, mul_one]
        have hgcd2 : u ^ Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
          exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hu_pk, orderOf_dvd_iff_pow_eq_one.mpr hu_m⟩
        rwa [hgcd_add] at hgcd2
    have hsq : (u : E) ^ 2 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu2
    rcases sq_eq_one_iff.mp hsq with h | h
    · left; exact mul_inv_eq_one.mp (Units.ext h)
    · right
      have h' : (δ : E) * ((δ₀⁻¹ : Eˣ) : E) = -1 := h
      have hinv : (δ₀ : E) * ((δ₀⁻¹ : Eˣ) : E) = 1 := Units.mul_inv δ₀
      exact Units.ext (by
        simp only [Units.val_neg]
        linear_combination (δ₀ : E) * h' - (δ : E) * hinv)
  have h_eq_zero_or_neg_one : ∀ x : K,
      (cDeriv K (-1) (fun z ↦ z ^ e) 1 x = 1 ∨
        cDeriv K (-1) (fun z ↦ z ^ e) 1 x = -1) →
      x = 0 ∨ x = -1 := by
    intro x hbx
    obtain ⟨δ, hx_eq, hsum, hbr⟩ := h_ex_delta x
    obtain ⟨δm, hδm_sq, hδm_pk, hδm_sub, hδm_add⟩ := exists_quadExt_neg_one_root hp hp2 hK hk1 hω
    rcases hbx with hb1 | hbm1
    · rw [hb1, map_one, mul_one] at hsum
      have hν : δ ^ (p ^ k + 1) = 1 := Units.ext (eq_one_of_add_inv_eq_two
        (pow_ne_zero _ δ.ne_zero) hsum
        (by rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
          Units.val_one]))
      have hpm : δ = 1 ∨ δ = -1 := by
        refine h_pm_of_same_branch (hν.trans (one_pow _).symm) ?_
        rcases hbr with ha | ha
        · exact Or.inl ⟨ha, one_pow _⟩
        · exact Or.inr ⟨ha, one_pow _⟩
      left
      have hx0 : algebraMap K E (x + 1) = algebraMap K E ((0 : K) + 1) := by
        rw [hx_eq, zero_add, map_one]
        rcases hpm with rfl | rfl <;> (simp; norm_num [h2E])
      have := (algebraMap K E).injective hx0
      linear_combination this
    · rw [hbm1, map_neg, map_one] at hsum
      have hν : δ ^ (p ^ k + 1) = -1 := Units.ext (eq_neg_one_of_add_inv_eq_neg_two
        (pow_ne_zero _ δ.ne_zero) hsum
        (by rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
          Units.val_one]))
      have hpm : δ = δm ∨ δ = -δm := by
        refine h_pm_of_same_branch (hν.trans hδm_pk.symm) ?_
        rcases hbr with ha | ha
        · exact Or.inl ⟨ha, hδm_sub⟩
        · exact Or.inr ⟨ha, hδm_add⟩
      right
      have hinv_m : δm⁻¹ = -δm := by
        apply mul_left_cancel (a := δm)
        rw [mul_inv_cancel, mul_neg, ← sq, hδm_sq, neg_neg]
      have hxm : algebraMap K E (x + 1) = algebraMap K E ((-1 : K) + 1) := by
        rw [hx_eq, neg_add_cancel, map_zero]
        rcases hpm with rfl | rfl
        · rw [hinv_m]; simp
        · simp only [Units.val_neg, inv_neg, hinv_m]; ring
      have := (algebraMap K E).injective hxm
      linear_combination this
  obtain ⟨δ₁, hx₁_eq, hsum₁, hbr₁⟩ := h_ex_delta x₁
  obtain ⟨δ₂, hx₂_eq, hsum₂, hbr₂⟩ := h_ex_delta x₂
  rw [hderiv] at hsum₁
  set ν₁ : Eˣ := δ₁ ^ (p ^ k + 1)
  set ν₂ : Eˣ := δ₂ ^ (p ^ k + 1)
  have hquad : ((ν₂ : E) - (ν₁ : E)) * ((ν₂ : E) - ((ν₁⁻¹ : Eˣ) : E)) = 0 := by
    have hq1 : (ν₁ : E) + ((ν₁⁻¹ : Eˣ) : E) = (ν₂ : E) + ((ν₂⁻¹ : Eˣ) : E) := by
      have hv1 : ((ν₁⁻¹ : Eˣ) : E) = ((δ₁⁻¹ : Eˣ) : E) ^ (p ^ k + 1) := by
        rw [← inv_pow, Units.val_pow_eq_pow_val]
      have hv2 : ((ν₂⁻¹ : Eˣ) : E) = ((δ₂⁻¹ : Eˣ) : E) ^ (p ^ k + 1) := by
        rw [← inv_pow, Units.val_pow_eq_pow_val]
      rw [hv1, hv2, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hsum₁, hsum₂]
    have hmul : (ν₁ : E) * (ν₂ : E) *
        (((ν₂ : E) - (ν₁ : E)) * ((ν₂ : E) - ((ν₁⁻¹ : Eˣ) : E))) = 0 := by
      have hinv1 : (ν₁ : E) * ((ν₁⁻¹ : Eˣ) : E) = 1 := Units.mul_inv ν₁
      have hinv2 : (ν₂ : E) * ((ν₂⁻¹ : Eˣ) : E) = 1 := Units.mul_inv ν₂
      linear_combination -(ν₁ : E) * (ν₂ : E) ^ 2 * hq1 - (ν₁ : E) * (ν₂ : E) * hinv2 +
        (ν₁ : E) * (ν₂ : E) * hinv1
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ν₁.ne_zero ν₂.ne_zero)
  have h_exists_δ₂' : ∃ δ₂' : Eˣ,
      (algebraMap K E (x₂ + 1) = (((δ₂' : E) + ((δ₂'⁻¹ : Eˣ) : E)) / 2) ^ 2) ∧
      δ₂' ^ (p ^ k + 1) = δ₁ ^ (p ^ k + 1) ∧
      ((δ₂' ^ (2 * (p ^ m - 1)) = 1) ∨ (δ₂' ^ (2 * (p ^ m + 1)) = 1)) := by
    rcases mul_eq_zero.mp hquad with h | h
    · refine ⟨δ₂, hx₂_eq, Units.ext (sub_eq_zero.mp h), hbr₂⟩
    · have hnu : ν₂ = ν₁⁻¹ := Units.ext (sub_eq_zero.mp h)
      refine ⟨δ₂⁻¹, by simpa only [inv_inv, add_comm] using hx₂_eq,
        by rw [inv_pow]; exact (inv_eq_iff_eq_inv.mp hnu.symm).symm, ?_⟩
      rcases hbr₂ with ha | ha
      · exact Or.inl (by rw [inv_pow, ha, inv_one])
      · exact Or.inr (by rw [inv_pow, ha, inv_one])
  obtain ⟨δ₂', hx₂'_eq, hpow_eq, hbr₂'⟩ := h_exists_δ₂'
  have h_mixed : (ν₁ ^ 2 = 1) → x₁ = x₂ := by
    intro hν2
    have hb_pm : cDeriv K (-1) (fun z ↦ z ^ e) 1 x₁ = 1 ∨
        cDeriv K (-1) (fun z ↦ z ^ e) 1 x₁ = -1 := by
      have hsq : (ν₁ : E) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hν2
      rcases sq_eq_one_iff.mp hsq with h | h
      · left
        have hν_unit : ν₁ = 1 := Units.ext h
        have h1 : ((δ₁⁻¹ : Eˣ) : E) ^ (p ^ k + 1) = 1 := by
          change ((ν₁⁻¹ : Eˣ) : E) = 1
          rw [hν_unit, inv_one, Units.val_one]
        have h2 : (δ₁ : E) ^ (p ^ k + 1) = 1 := h
        rw [h2, h1] at hsum₁
        have h3 : algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x₁) = algebraMap K E 1 := by
          rw [hderiv, map_one]; apply mul_left_cancel₀ h2E; linear_combination -hsum₁
        exact (algebraMap K E).injective h3
      · right
        have hν_unit : ν₁ = -1 := Units.ext h
        have h1 : ((δ₁⁻¹ : Eˣ) : E) ^ (p ^ k + 1) = -1 := by
          change ((ν₁⁻¹ : Eˣ) : E) = -1
          rw [hν_unit, inv_neg, inv_one, Units.val_neg, Units.val_one]
        have h2 : (δ₁ : E) ^ (p ^ k + 1) = -1 := h
        rw [h2, h1] at hsum₁
        have h3 : algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 x₁) = algebraMap K E (-1) := by
          rw [hderiv, map_neg, map_one]; apply mul_left_cancel₀ h2E; linear_combination -hsum₁
        exact (algebraMap K E).injective h3
    have hx1_or := h_eq_zero_or_neg_one x₁ hb_pm
    have hx2_or := h_eq_zero_or_neg_one x₂ (hderiv ▸ hb_pm)
    have hc0 : cDeriv K (-1) (fun z ↦ z ^ e) 1 0 = 1 := by simp [cDeriv_apply, he_pos.ne']
    have hcm1 : cDeriv K (-1) (fun z ↦ z ^ e) 1 (-1) = -1 := by
      simp only [cDeriv_apply, neg_add_cancel, zero_pow he_pos.ne', he_odd.neg_one_pow]; ring
    rcases hx1_or with rfl | rfl <;> rcases hx2_or with rfl | rfl
    · rfl
    · exfalso; rw [hc0, hcm1] at hderiv; exact hc1 hderiv.symm
    · exfalso; rw [hc0, hcm1] at hderiv; exact hc1 hderiv
    · rfl
  have hgcd_pm : Nat.gcd (p ^ m - 1) (p ^ m + 1) = 2 := by
    apply Nat.dvd_antisymm
    · have hsub : Nat.gcd (p ^ m - 1) (p ^ m + 1) ∣ (p ^ m + 1) - (p ^ m - 1) :=
        Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have hdiff : (p ^ m + 1) - (p ^ m - 1) = 2 := by omega
      rwa [hdiff] at hsub
    · refine Nat.dvd_gcd ?_ ?_
      · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, ht⟩; exact ⟨t, by omega⟩
      · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
  rcases hbr₁ with ha₁ | ha₁ <;> rcases hbr₂' with ha₂ | ha₂
  · have hpm := h_pm_of_same_branch hpow_eq (Or.inl ⟨ha₂, ha₁⟩)
    have hx_eq : algebraMap K E (x₂ + 1) = algebraMap K E (x₁ + 1) := by
      rw [hx₂'_eq, hx₁_eq]
      rcases hpm with rfl | rfl
      · rfl
      · simp only [Units.val_neg, inv_neg]; ring
    have h12 := (algebraMap K E).injective hx_eq
    linear_combination -h12
  · refine h_mixed ?_
    have h1 : ν₁ ^ (p ^ m - 1) = 1 := by
      dsimp only [ν₁]
      rw [← pow_mul, mul_comm (p ^ k + 1), ← he_mul, ← mul_assoc, mul_comm _ 2, pow_mul, ha₁,
        one_pow]
    have h2 : ν₁ ^ (p ^ m + 1) = 1 := by
      dsimp only [ν₁]
      rw [← hpow_eq, ← pow_mul, mul_comm (p ^ k + 1), ← he_mul, ← mul_assoc, mul_comm _ 2,
        pow_mul, ha₂, one_pow]
    have hgcd2 : ν₁ ^ Nat.gcd (p ^ m - 1) (p ^ m + 1) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr h1, orderOf_dvd_iff_pow_eq_one.mpr h2⟩
    rwa [hgcd_pm] at hgcd2
  · refine h_mixed ?_
    have h1 : ν₁ ^ (p ^ m + 1) = 1 := by
      dsimp only [ν₁]
      rw [← pow_mul, mul_comm (p ^ k + 1), ← he_mul, ← mul_assoc, mul_comm _ 2, pow_mul, ha₁,
        one_pow]
    have h2 : ν₁ ^ (p ^ m - 1) = 1 := by
      dsimp only [ν₁]
      rw [← hpow_eq, ← pow_mul, mul_comm (p ^ k + 1), ← he_mul, ← mul_assoc, mul_comm _ 2,
        pow_mul, ha₂, one_pow]
    have hgcd2 : ν₁ ^ Nat.gcd (p ^ m - 1) (p ^ m + 1) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨orderOf_dvd_iff_pow_eq_one.mpr h2, orderOf_dvd_iff_pow_eq_one.mpr h1⟩
    rwa [hgcd_pm] at hgcd2
  · have hpm := h_pm_of_same_branch hpow_eq (Or.inr ⟨ha₂, ha₁⟩)
    have hx_eq : algebraMap K E (x₂ + 1) = algebraMap K E (x₁ + 1) := by
      rw [hx₂'_eq, hx₁_eq]
      rcases hpm with rfl | rfl
      · rfl
      · simp only [Units.val_neg, inv_neg]; ring
    have h12 := (algebraMap K E).injective hx_eq
    linear_combination -h12

/-- For an odd prime $p$ and positive integers $m, k$ with $v_2(k) < v_2(m)$, the
$(-1)$-differential uniformity of $F(x) = x^{(p^k + 1)/2}$ over any finite field $K$ of cardinality
$p^m$ satisfies ${}_{-1}\Delta_F \ge (p^{\gcd(k, m)} + 1) / 2 > 1$, so $F$ is not
$(-1)$-$\mathrm{PcN}$. -/
theorem half_pow_add_one_cDiffUniformity_ge_of_gt {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hlt : padicValNat 2 k < padicValNat 2 m) :
    (p ^ Nat.gcd k m + 1) / 2 ≤ cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) ∧
      ¬ IsPcN K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have he_pos : 0 < (p ^ k + 1) / 2 := by
    have : 2 ≤ p ^ k + 1 := by have := Nat.one_le_pow k p hp.pos; omega
    omega
  have hgcd : Nat.gcd ((p ^ k + 1) / 2) (Nat.card K - 1) = (p ^ Nat.gcd k m + 1) / 2 := by
    rw [hK, Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm, ite_eq_right (not_le.mpr hlt)]
  have hge : (p ^ Nat.gcd k m + 1) / 2 ≤
      cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) := by
    rw [cDiffUniformity_pow_of_ne_one hc1 he_pos, hgcd]
    exact le_max_right _ _
  have hg_pos : 1 ≤ Nat.gcd k m := Nat.gcd_pos_of_pos_left m hk
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow3 : 3 ≤ p ^ Nat.gcd k m := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ Nat.gcd k m := Nat.pow_le_pow_right hp.pos hg_pos
  have hgt1 : 1 < (p ^ Nat.gcd k m + 1) / 2 := by omega
  refine ⟨hge, fun hpcn ↦ ?_⟩
  rw [isPcN_def] at hpcn
  omega

private lemma odd_div_gcd_of_padicValNat_le {k m : ℕ} (hk : 0 < k)
    (hle : padicValNat 2 k ≤ padicValNat 2 m) :
    Odd (k / Nat.gcd k m) := by
  set g := Nat.gcd k m
  set vk := padicValNat 2 k
  have h2_k : 2 ^ vk ∣ k := by
    dsimp only [vk]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 k
  have h2_m : 2 ^ vk ∣ m :=
    dvd_trans (Nat.pow_dvd_pow 2 hle)
      (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 m)
  have h2_g : 2 ^ vk ∣ g := Nat.dvd_gcd h2_k h2_m
  rw [← Nat.not_even_iff_odd]
  rintro ⟨q, hq⟩
  have h2_k' : 2 ^ (vk + 1) ∣ k := by
    rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left k m), hq, pow_succ]
    rcases h2_g with ⟨s, hs⟩
    exact ⟨s * q, by change g * (q + q) = 2 ^ vk * 2 * (s * q); rw [hs]; ring⟩
  have hv_le : vk + 1 ≤ vk := by
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne', ← Nat.padicValNat_def] at h2_k'
    exact h2_k'
  omega

private lemma half_pow_add_one_modEq_of_odd_div {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : d ∣ k) (hq : Odd (k / d)) :
    (p ^ k + 1) / 2 ≡ (p ^ d + 1) / 2 [MOD p ^ d - 1] := by
  have hpd_mul : 2 * ((p ^ d + 1) / 2) = p ^ d + 1 := pow_add_one_div_two_mul_two hp hp2
  have hsq : (p ^ d) ^ 2 = 2 * ((p ^ d + 1) / 2) * (p ^ d - 1) + 1 := by
    have hdiff : (p ^ d) ^ 2 = (p ^ d + 1) * (p ^ d - 1) + 1 := by
      zify [Nat.one_le_pow d p hp.pos]; ring
    rwa [← hpd_mul] at hdiff
  obtain ⟨r, hr⟩ := hq
  have hex : ∀ n : ℕ, ∃ s : ℕ,
      p ^ (d * (2 * n + 1)) + 1 = 2 * s * (p ^ d - 1) + (p ^ d + 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨p ^ (d * (2 * n + 1)) * ((p ^ d + 1) / 2) + s, ?_⟩
      rw [show d * (2 * (n + 1) + 1) = d * (2 * n + 1) + 2 * d by ring, pow_add,
        show p ^ (2 * d) = (p ^ d) ^ 2 by rw [mul_comm, pow_mul], hsq]
      linear_combination hs
  obtain ⟨s, hs⟩ := hex r
  have hk_eq : k = d * (2 * r + 1) := by rw [← hr, Nat.mul_div_cancel' hdvd]
  have hdiv : (p ^ k + 1) / 2 = s * (p ^ d - 1) + (p ^ d + 1) / 2 := by
    rw [hk_eq, hs, ← show 2 * (s * (p ^ d - 1)) = 2 * s * (p ^ d - 1) by ring,
      Nat.mul_add_div zero_lt_two]
  rw [hdiv, add_comm]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))

private lemma pow_half_eq_self_of_isSquare {q : ℕ} (hq_odd : Odd q) {F : Type*} [Field F]
    [Finite F] (hF : Nat.card F = q) {z : F} (hz : IsSquare z) :
    z ^ ((q + 1) / 2) = z := by
  obtain ⟨r, rfl⟩ := hz
  have he : 2 * ((q + 1) / 2) = q + 1 := by rcases hq_odd with ⟨t, rfl⟩; omega
  calc (r * r) ^ ((q + 1) / 2) = r ^ (2 * ((q + 1) / 2)) := by rw [← sq, ← pow_mul]
    _ = r ^ q * r := by rw [he, pow_succ]
    _ = r * r := by rw [← hF, pow_natCard_eq_self_in_field]

private lemma pow_half_eq_neg_of_not_isSquare {q : ℕ} (hq_odd : Odd q) {F : Type*} [Field F]
    [Finite F] (hF : Nat.card F = q) {z : F} (hz : ¬ IsSquare z) :
    z ^ ((q + 1) / 2) = -z := by
  have he : (q + 1) / 2 = q / 2 + 1 := by rcases hq_odd with ⟨t, rfl⟩; omega
  have heul : z ^ (Nat.card F / 2) = -1 := TauCeti.FiniteField.pow_card_div_two_eq_neg_one hz
  rw [hF] at heul; rw [he, pow_succ, heul, neg_one_mul]

private lemma bool_eq_of_ite_neg {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (h2 : (2 : F) ≠ 0)
    {b₁ b₂ : Bool} (h : (if b₁ then -x else x) = (if b₂ then -x else x)) :
    b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exact absurd ((mul_eq_zero.mp (by linear_combination h : (2 : F) * x = 0)).resolve_right hx) h2
  · exact absurd ((mul_eq_zero.mp (by linear_combination -h : (2 : F) * x = 0)).resolve_right hx) h2
  · rfl

private lemma exists_isSquare_not_isSquare_add_one {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 0 < d) (hd1 : p ^ d ≡ 1 [MOD 4]) {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = p ^ d) :
    ∃ x₀ : F, x₀ ≠ 0 ∧ IsSquare x₀ ∧ ¬ IsSquare (x₀ + 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set q := p ^ d
  have hq_mod : q % 4 = 1 := hd1
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq_ge3 : 3 ≤ q := hp3.trans ((pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos hd))
  have hq_ge5 : 5 ≤ q := by omega
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 hd hF
  have hm1_sq : IsSquare (-1 : F) := by
    have hdvd2 : 2 ∣ Nat.card F - 1 := by rw [hF]; omega
    have hev : Even ((Nat.card F - 1) / 2) := by rw [hF]; exact ⟨(q - 1) / 4, by omega⟩
    obtain ⟨r, hr⟩ := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
      hdvd2 (neg_ne_zero.mpr one_ne_zero)).mpr hev.neg_one_pow
    exact ⟨r, by rw [← sq, hr]⟩
  have hcardUnits : Fintype.card Fˣ = q - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hF]
  let S : Finset F := Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ IsSquare x
  have hS_card : 2 * S.card = q - 1 := by
    have hex_u : ∀ s : S, ∃ u : Fˣ, (u : F) ^ 2 = s.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨hx0, r, hr⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨Units.mk0 r (fun h0 ↦ hx0 (by rw [hr, h0, mul_zero])), by simp [sq, hr]⟩
    let r : S → Fˣ := fun s ↦ (hex_u s).choose
    have hr_sq : ∀ s : S, (r s : F) ^ 2 = s.1 := fun s ↦ (hex_u s).choose_spec
    let g : S × Bool → Fˣ := fun sb ↦ if sb.2 then -r sb.1 else r sb.1
    have hg_bij : Function.Bijective g := by
      refine ⟨fun ⟨s₁, b₁⟩ ⟨s₂, b₂⟩ h ↦ ?_, fun u ↦ ?_⟩
      · have hsq : (g (s₁, b₁) : F) ^ 2 = (g (s₂, b₂) : F) ^ 2 := by rw [congrArg Units.val h]
        have hs12 : s₁ = s₂ := Subtype.ext (by
          rw [← hr_sq s₁, ← hr_sq s₂]
          cases b₁ <;> cases b₂ <;>
            simp only [g, Bool.false_eq_true, ↓reduceIte, Units.val_neg, neg_sq] at hsq ⊢ <;>
            exact hsq)
        subst hs12
        have hv := congrArg Units.val h
        simp only [g, apply_ite Units.val, Units.val_neg] at hv
        exact Prod.ext rfl (bool_eq_of_ite_neg (r s₁).ne_zero h2F hv)
      · let s : S := ⟨(u : F) ^ 2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, pow_ne_zero 2 u.ne_zero, ⟨u, sq _⟩⟩⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr_sq s) with hu_eq | hu_neg
        · exact ⟨(s, false), Units.ext (by simpa [g] using hu_eq)⟩
        · exact ⟨(s, true), Units.ext (by
            simp only [g, ↓reduceIte, Units.val_neg]; linear_combination -hu_neg)⟩
    have hcard_eq := Fintype.card_of_bijective hg_bij
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hcardUnits, mul_comm] at hcard_eq
    exact hcard_eq
  by_contra hall
  push Not at hall
  let P : Finset (F × F) := Finset.univ.filter fun uv : F × F ↦ uv.1 ^ 2 - uv.2 ^ 2 = 1
  have hP_card : P.card = q - 1 := by
    have hu_sub : ∀ t : Fˣ,
        ((t : F) + ((t⁻¹ : Fˣ) : F)) / 2 - (((t⁻¹ : Fˣ) : F) - (t : F)) / 2 = (t : F) := by
      intro t; apply mul_left_cancel₀ h2F
      rw [mul_sub, mul_div_cancel₀ _ h2F, mul_div_cancel₀ _ h2F]; ring
    have hu_add : ∀ t : Fˣ,
        ((t : F) + ((t⁻¹ : Fˣ) : F)) / 2 + (((t⁻¹ : Fˣ) : F) - (t : F)) / 2 =
          ((t⁻¹ : Fˣ) : F) := by
      intro t; apply mul_left_cancel₀ h2F
      rw [mul_add, mul_div_cancel₀ _ h2F, mul_div_cancel₀ _ h2F]; ring
    let h : Fˣ → P := fun t ↦
      ⟨(((t : F) + ((t⁻¹ : Fˣ) : F)) / 2, (((t⁻¹ : Fˣ) : F) - (t : F)) / 2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hdiff : (((t : F) + ((t⁻¹ : Fˣ) : F)) / 2) ^ 2 -
              ((((t⁻¹ : Fˣ) : F) - (t : F)) / 2) ^ 2 =
              (((t : F) + ((t⁻¹ : Fˣ) : F)) / 2 - (((t⁻¹ : Fˣ) : F) - (t : F)) / 2) *
              (((t : F) + ((t⁻¹ : Fˣ) : F)) / 2 + (((t⁻¹ : Fˣ) : F) - (t : F)) / 2) := by ring
          rw [hdiff, hu_sub, hu_add, Units.mul_inv]⟩⟩
    have hh_bij : Function.Bijective h := by
      refine ⟨fun t₁ t₂ ht ↦ ?_, fun ⟨⟨u, v⟩, huv⟩ ↦ ?_⟩
      · have hp1 := congrArg (fun p : P ↦ p.1.1 - p.1.2) ht
        dsimp only [h] at hp1; rw [hu_sub t₁, hu_sub t₂] at hp1; exact Units.ext hp1
      · have hprod : (u - v) * (u + v) = 1 := by
          linear_combination (Finset.mem_filter.mp huv).2
        have hne : u - v ≠ 0 := left_ne_zero_of_mul_eq_one hprod
        let t : Fˣ := Units.mk0 (u - v) hne
        have ht_inv : ((t⁻¹ : Fˣ) : F) = u + v := by
          apply mul_left_cancel₀ hne
          change (t : F) * ((t⁻¹ : Fˣ) : F) = (u - v) * (u + v)
          rw [Units.mul_inv, hprod]
        refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
        · change ((t : F) + ((t⁻¹ : Fˣ) : F)) / 2 = u
          rw [show (t : F) = u - v from rfl, ht_inv]; field_simp [h2F]; ring
        · change (((t⁻¹ : Fˣ) : F) - (t : F)) / 2 = v
          rw [show (t : F) = u - v from rfl, ht_inv]; field_simp [h2F]; ring
    have hcard_eq := Fintype.card_of_bijective hh_bij
    rw [Fintype.card_coe, hcardUnits] at hcard_eq; exact hcard_eq.symm
  obtain ⟨r, hr⟩ := hm1_sq
  have hr2 : r ^ 2 = -1 := by rw [sq, ← hr]
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr2
  let S' := S.erase (-1)
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero, ⟨r, hr⟩⟩)
  have hex_uv : ∀ s : S', ∃ uv : F × F, uv.1 ^ 2 = s.1 + 1 ∧ uv.2 ^ 2 = s.1 := by
    rintro ⟨x, hx⟩
    have hx_s := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    obtain ⟨v, hv⟩ := hx_s.2
    obtain ⟨u, hu⟩ := hall x hx_s.1 hx_s.2
    exact ⟨(u, v), by rw [sq, ← hu], by rw [sq, ← hv]⟩
  let uOf : S' → F := fun s ↦ (hex_uv s).choose.1
  let vOf : S' → F := fun s ↦ (hex_uv s).choose.2
  have huOf_sq : ∀ s : S', uOf s ^ 2 = s.1 + 1 := fun s ↦ (hex_uv s).choose_spec.1
  have hvOf_sq : ∀ s : S', vOf s ^ 2 = s.1 := fun s ↦ (hex_uv s).choose_spec.2
  have huOf_ne : ∀ s : S', uOf s ≠ 0 := fun s h0 ↦ by
    have hsq := huOf_sq s; rw [h0] at hsq
    exact (Finset.mem_erase.mp s.2).1 (by linear_combination -hsq)
  have hvOf_ne : ∀ s : S', vOf s ≠ 0 := fun s h0 ↦ by
    have hsq := hvOf_sq s; rw [h0] at hsq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp s.2).2).2.1 (by linear_combination -hsq)
  let Φ : Bool ⊕ (S' × (Bool × Bool)) → P := fun z ↦
    match z with
    | Sum.inl b => ⟨(0, if b then -r else r),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linear_combination -hr2⟩⟩
    | Sum.inr (s, (bu, bv)) =>
      ⟨(if bu then -uOf s else uOf s, if bv then -vOf s else vOf s),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : (if bu then -uOf s else uOf s) ^ 2 = s.1 + 1 := by cases bu <;> simp [huOf_sq]
          have h2 : (if bv then -vOf s else vOf s) ^ 2 = s.1 := by cases bv <;> simp [hvOf_sq]
          dsimp only; rw [h1, h2]; ring⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro z₁ z₂ hz
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hz)
    have hite_ne : ∀ {x : F} (hx : x ≠ 0) (b : Bool), (if b then -x else x) ≠ 0 := by
      intro x hx b; cases b <;> simp [hx]
    rcases z₁ with b₁ | ⟨s₁, bu₁, bv₁⟩ <;> rcases z₂ with b₂ | ⟨s₂, bu₂, bv₂⟩ <;>
      simp only [Φ] at h1 h2
    · rw [bool_eq_of_ite_neg hr0 h2F h2]
    · exact absurd h1.symm (hite_ne (huOf_ne s₂) bu₂)
    · exact absurd h1 (hite_ne (huOf_ne s₁) bu₁)
    · have hs12 : s₁ = s₂ := Subtype.ext (by
        rw [← hvOf_sq s₁, ← hvOf_sq s₂]
        have hv_sq := congrArg (fun x : F ↦ x ^ 2) h2
        cases bv₁ <;> cases bv₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, neg_sq] at hv_sq ⊢ <;> exact hv_sq)
      subst hs12
      rw [bool_eq_of_ite_neg (huOf_ne s₁) h2F h1, bool_eq_of_ite_neg (hvOf_ne s₁) h2F h2]
  have hle_card := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_coe, hS'_card,
    hP_card] at hle_card
  omega

/-- **Sharp $(-1)$-$\mathrm{PcN}$ characterization for $F(x) = x^{(p^k + 1)/2}$ (repaired
Section 2, Lemma 3 `\label{lem:pk+1div2}`, `arXiv:2104.12942v1`)**:
For an odd prime $p$ and positive integers $k, m$, the half-power monomial $F(x) = x^{(p^k + 1)/2}$
is $(-1)$-$\mathrm{PcN}$ over any finite field $K$ of cardinality $p^m$ if and only if
$v_2(m) < v_2(k)$. -/
theorem half_pow_add_one_isPcN_iff {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    IsPcN K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) ↔ padicValNat 2 m < padicValNat 2 k := by
  refine ⟨fun hpcn ↦ ?_, half_pow_add_one_isPcN_of_lt hp hp2 hk hm hK⟩
  by_contra hnot
  have hle : padicValNat 2 k ≤ padicValNat 2 m := not_lt.mp hnot
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have he_pos : 0 < (p ^ k + 1) / 2 := by
    have : 2 ≤ p ^ k + 1 := by have := Nat.one_le_pow k p hp.pos; omega
    omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (half_pow_add_one_cDiffUniformity_ge_of_gt hp hp2 hk hm hK hlt).2 hpcn
  · by_cases h4 : 4 ∣ p ^ k + 1
    · let _ : Fintype K := Fintype.ofFinite K
      have hgcd : Nat.gcd ((p ^ k + 1) / 2) (Nat.card K - 1) = 2 := by
        rw [hK, Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm, ite_eq_left heq.ge,
          ite_eq_left h4]
      have hge : 2 ≤ cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) := by
        rw [cDiffUniformity_pow_of_ne_one hc1 he_pos, hgcd]; exact le_max_right _ _
      rw [isPcN_def] at hpcn; omega
    · have hk1 : p ^ k ≡ 1 [MOD 4] := by
        rcases odd_pow_modEq_one_or_three hp hp2 (k := k) with h1 | h3
        · exact h1
        · exfalso; apply h4; omega
      set d := Nat.gcd k m
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
      have hq_odd : Odd (k / d) := odd_div_gcd_of_padicValNat_le hk heq.le
      have hd1 : p ^ d ≡ 1 [MOD 4] := by
        rcases odd_pow_modEq_one_or_three hp hp2 (k := d) with h1 | h3
        · exact h1
        · exfalso
          obtain ⟨r, hr⟩ := hq_odd
          have hk_eq : k = d * (2 * r + 1) := by
            rw [← hr, Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)]
          have h3_mod : p ^ d ≡ 3 [MOD 4] := h3
          have hsq4 : (p ^ d) ^ 2 ≡ 1 [MOD 4] := by
            change (p ^ d) ^ 2 % 4 = 1 % 4
            rw [pow_two, Nat.mul_mod, show p ^ d % 4 = 3 from h3]
          have hmod4 : (p ^ d) ^ (2 * r + 1) ≡ 3 [MOD 4] := by
            rw [pow_add, pow_mul, pow_one]; simpa using (hsq4.pow r).mul h3_mod
          have hk1' : p ^ k % 4 = 1 := hk1
          rw [hk_eq, pow_mul] at hk1'
          have hpow4' : (p ^ d) ^ (2 * r + 1) % 4 = 3 := hmod4
          omega
      have : Fact p.Prime := ⟨hp⟩
      have hrc : ringChar K = p := ringChar_eq_of_natCard_eq_pow hp hm hK
      have : CharP K p := by
        have hcp : CharP K (ringChar K) := inferInstance; rwa [hrc] at hcp
      let _ : Algebra (ZMod p) K := ZMod.algebra K p
      have hfin : Module.finrank (ZMod p) K = m := by
        have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
        rw [hK, Nat.card_zmod] at hcard
        exact (Nat.pow_right_injective hp.two_le hcard).symm
      let Fd : IntermediateField (ZMod p) K := IntermediateField.frobeniusPow (ZMod p) K d
      have hFd_card : Nat.card Fd = p ^ d := by
        rw [IntermediateField.natCard_frobeniusPow, Nat.card_zmod, hfin,
          Nat.gcd_eq_left (Nat.gcd_dvd_right k m)]
      have hFd_odd : Odd (p ^ d) := (hp.odd_of_ne_two hp2).pow
      have hmod_exp : (p ^ k + 1) / 2 ≡ (p ^ d + 1) / 2 [MOD p ^ d - 1] :=
        half_pow_add_one_modEq_of_odd_div hp hp2 (Nat.gcd_dvd_left k m) hq_odd
      have hed_pos : 0 < (p ^ d + 1) / 2 := by
        have : 2 ≤ p ^ d + 1 := by have := Nat.one_le_pow d p hp.pos; omega
        omega
      have hpow_eq : ∀ y : Fd, (y : K) ^ ((p ^ k + 1) / 2) = (y : K) ^ ((p ^ d + 1) / 2) := by
        intro y
        exact_mod_cast congrArg Subtype.val
          (pow_eq_pow_of_modEq he_pos hed_pos (hFd_card ▸ hmod_exp) y)
      obtain ⟨x₀, _, hx₀_sq, hx₀1_nsq⟩ :=
        exists_isSquare_not_isSquare_add_one hp hp2 hd_pos hd1 hFd_card
      have hx₀_pow : x₀ ^ ((p ^ d + 1) / 2) = x₀ :=
        pow_half_eq_self_of_isSquare hFd_odd hFd_card hx₀_sq
      have hx₀1_pow : (x₀ + 1) ^ ((p ^ d + 1) / 2) = -(x₀ + 1) :=
        pow_half_eq_neg_of_not_isSquare hFd_odd hFd_card hx₀1_nsq
      have hderiv_x₀ : cDeriv K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) 1 (x₀ : K) = -1 := by
        simp only [cDeriv_apply]
        have h1 : ((x₀ : K) + 1) ^ ((p ^ k + 1) / 2) = ((x₀ + 1 : Fd) : K) ^ ((p ^ k + 1) / 2) :=
          by push_cast; rfl
        rw [h1, hpow_eq (x₀ + 1), hpow_eq x₀]
        have h2 : ((x₀ + 1 : Fd) : K) ^ ((p ^ d + 1) / 2) = -(x₀ : K) - 1 := by
          have hval : (((x₀ + 1) ^ ((p ^ d + 1) / 2) : Fd) : K) = ((-(x₀ + 1) : Fd) : K) :=
            congrArg Subtype.val hx₀1_pow
          push_cast at hval
          rw [show ((x₀ + 1 : Fd) : K) = (x₀ : K) + 1 by push_cast; rfl]
          linear_combination hval
        rw [h2, show (x₀ : K) ^ ((p ^ d + 1) / 2) = (x₀ : K) from congrArg Subtype.val hx₀_pow]
        ring
      have hderiv_m1 : cDeriv K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) 1 (-1 : K) = -1 := by
        have he_odd : Odd ((p ^ k + 1) / 2) := odd_pow_add_one_div_two_of_modEq_one hp hp2 hk1
        simp only [cDeriv_apply, neg_add_cancel, zero_pow he_pos.ne', he_odd.neg_one_pow]; ring
      have hne_K : (x₀ : K) ≠ (-1 : K) := by
        intro heq_K
        apply hx₀1_nsq
        rw [show x₀ + 1 = 0 by apply Subtype.ext; push_cast; linear_combination heq_K]
        exact ⟨0, by ring⟩
      rw [isPcN_iff_forall_bijective hc1] at hpcn
      exact hne_K ((hpcn 1).1 (hderiv_x₀.trans hderiv_m1.symm))

private lemma gcd_pow_add_one_two_mul_pow_add_one_dvd {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hlt : padicValNat 2 k < padicValNat 2 m) :
    Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣ p ^ Nat.gcd k m + 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp.one_lt.le
  set g := Nat.gcd k m
  have hq_odd : Odd (k / g) := odd_div_gcd_of_padicValNat_le hk hlt.le
  set G := Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1))
  have hG_2g : G ∣ 2 * (p ^ (2 * g) - 1) := by
    have hmul : G ∣ Nat.gcd (2 * (p ^ (2 * k) - 1)) (2 * (p ^ (2 * m) - 1)) := by
      refine Nat.dvd_gcd ?_ ?_
      · refine dvd_trans (Nat.gcd_dvd_left _ _) ⟨2 * (p ^ k - 1), ?_⟩
        have hsq : (p ^ k) ^ 2 = (p ^ k + 1) * (p ^ k - 1) + 1 := by
          zify [Nat.one_le_pow k p hp1]; ring
        rw [mul_comm 2 k, pow_mul, hsq, Nat.add_sub_cancel]; ring
      · refine dvd_trans (Nat.gcd_dvd_right _ _) ⟨p ^ m - 1, ?_⟩
        have hsq : (p ^ m) ^ 2 = (p ^ m + 1) * (p ^ m - 1) + 1 := by
          zify [Nat.one_le_pow m p hp1]; ring
        rw [mul_comm 2 m, pow_mul, hsq, Nat.add_sub_cancel]; ring
    rwa [Nat.gcd_mul_left, Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left] at hmul
  obtain ⟨t, ht⟩ := hp_odd.pow (n := g)
  have ht' : p ^ g = 2 * t + 1 := ht
  have hG_8 : G ∣ 8 * (p ^ g + 1) := by
    have hsub : p ^ g - 1 = 2 * t := by omega
    have hfac : 2 * (p ^ (2 * g) - 1) = (4 * (p ^ g + 1)) * t := by
      have h2g : p ^ (2 * g) - 1 = (p ^ g - 1) * (p ^ g + 1) := by
        zify [Nat.one_le_pow g p hp1, Nat.one_le_pow (2 * g) p hp1]
        rw [mul_comm 2 g, pow_mul]; ring
      rw [h2g, hsub]; ring
    rw [hfac] at hG_2g
    have hgcd_Gt : Nat.gcd G t ∣ 2 := by
      have ht_dvd : t ∣ p ^ k - 1 :=
        dvd_trans ⟨2, by linarith⟩ (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left k m))
      have hdvd_sub : Nat.gcd G t ∣ (p ^ k + 1) - (p ^ k - 1) :=
        Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_left G t) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right G t) ht_dvd)
      have hx : 1 ≤ p ^ k := Nat.one_le_pow k p hp1
      rwa [show (p ^ k + 1) - (p ^ k - 1) = 2 by omega] at hdvd_sub
    have hG_mul : G ∣ (4 * (p ^ g + 1)) * Nat.gcd G t := by
      have h1 : G ∣ Nat.gcd ((4 * (p ^ g + 1)) * G) ((4 * (p ^ g + 1)) * t) :=
        Nat.dvd_gcd (dvd_mul_left G _) hG_2g
      rwa [Nat.gcd_mul_left] at h1
    exact dvd_trans hG_mul (by
      rw [show 8 * (p ^ g + 1) = (4 * (p ^ g + 1)) * 2 by ring]
      exact Nat.mul_dvd_mul_left _ hgcd_Gt)
  have h2dvd_G : 2 ∣ G := by
    refine Nat.dvd_gcd ?_ (dvd_mul_right 2 _)
    rcases hp_odd.pow (n := k) with ⟨tk, htk⟩; exact ⟨tk + 1, by omega⟩
  obtain ⟨s, hs⟩ := h2dvd_G
  have hm1 : p ^ m ≡ 1 [MOD 4] :=
    pow_modEq_one_of_even hp hp2 (even_of_padicValNat_two_pos hm (by omega))
  have hnot8_G : ¬ 8 ∣ G := by
    intro h8
    have h8m : 8 ∣ 2 * (p ^ m + 1) := dvd_trans h8 (Nat.gcd_dvd_right _ _)
    have hm_val : p ^ m % 4 = 1 := hm1
    omega
  rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hg1 : p ^ g % 4 = 1 := by omega
    have hk1 : p ^ k % 4 = 1 := by
      obtain ⟨r, hr⟩ := hq_odd
      have hk_eq : k = g * (2 * r + 1) := by rw [← hr, Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)]
      rw [hk_eq, pow_mul, Nat.pow_mod, hg1]; norm_num
    have hnot2_s : ¬ 2 ∣ s := by
      intro h2s
      have h4G : 4 ∣ G := by rw [hs]; exact Nat.mul_dvd_mul_left 2 h2s
      have h4k : 4 ∣ p ^ k + 1 := dvd_trans h4G (Nat.gcd_dvd_left _ _)
      omega
    have hpg : p ^ g + 1 = 2 * (2 * u + 1) := by omega
    have hs_dvd : s ∣ 8 * (2 * u + 1) := by
      rw [hs, hpg] at hG_8
      exact Nat.dvd_of_mul_dvd_mul_left zero_lt_two (by convert hG_8 using 1; ring)
    have hcop_s : Nat.Coprime s 8 :=
      (Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2_s)).symm
    rw [hs, hpg]
    exact Nat.mul_dvd_mul_left 2 (hcop_s.dvd_of_dvd_mul_left hs_dvd)
  · have hpg : p ^ g + 1 = 4 * (u + 1) := by omega
    have hnot4_s : ¬ 4 ∣ s := fun h4s ↦ hnot8_G (by
      rw [hs]; exact dvd_trans (Nat.mul_dvd_mul_left 2 h4s) ⟨1, by ring⟩)
    have hs_dvd : s ∣ 16 * (u + 1) := by
      rw [hs, hpg] at hG_8
      exact Nat.dvd_of_mul_dvd_mul_left zero_lt_two (by convert hG_8 using 1; ring)
    have hs_dvd' : s ∣ 2 * (u + 1) := by
      by_cases h2s : 2 ∣ s
      · obtain ⟨s', rfl⟩ := h2s
        have hnot2' : ¬ 2 ∣ s' := fun h2' ↦ hnot4_s (Nat.mul_dvd_mul_left 2 h2')
        have hs'_dvd : s' ∣ 8 * (u + 1) :=
          Nat.dvd_of_mul_dvd_mul_left zero_lt_two (by convert hs_dvd using 1; ring)
        have hcop' : Nat.Coprime s' 8 :=
          (Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2')).symm
        exact Nat.mul_dvd_mul_left 2 (hcop'.dvd_of_dvd_mul_left hs'_dvd)
      · have hcop' : Nat.Coprime s 16 :=
          (Nat.Coprime.pow_left 4 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2s)).symm
        exact dvd_trans (hcop'.dvd_of_dvd_mul_left hs_dvd) ⟨2, by ring⟩
    rw [hs, hpg, show 4 * (u + 1) = 2 * (2 * (u + 1)) by ring]
    exact Nat.mul_dvd_mul_left 2 hs_dvd'

/-- **Exact $(-1)$-differential uniformity when $v_2(k) < v_2(m)$ (Section 2, Lemma 3
`\label{lem:pk+1div2}`, `arXiv:2104.12942v1`)**:
For an odd prime $p$ and positive integers $k, m$ with $v_2(k) < v_2(m)$, the half-power
monomial $F(x) = x^{(p^k + 1)/2}$ has exact $(-1)$-differential uniformity
${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1) / 2$ over any finite field $K$ of cardinality $p^m$. -/
theorem half_pow_add_one_cDiffUniformity_eq_of_gt {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hlt : padicValNat 2 k < padicValNat 2 m) :
    cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) = (p ^ Nat.gcd k m + 1) / 2 := by
  let _ : Fintype K := Fintype.ofFinite K
  set e := (p ^ k + 1) / 2
  set g := Nat.gcd k m
  set M := (p ^ g + 1) / 2
  refine le_antisymm ?_ (half_pow_add_one_cDiffUniformity_ge_of_gt hp hp2 hk hm hK hlt).1
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have he_pos : 0 < e := by
    have : 2 ≤ p ^ k + 1 := by have := Nat.one_le_pow k p hp.pos; omega
    omega
  have hM_mul : 2 * M = p ^ g + 1 := pow_add_one_div_two_mul_two hp hp2
  have hgcd_e : Nat.gcd e (Nat.card K - 1) = M := by
    rw [hK, Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm, ite_eq_right (not_le.mpr hlt)]
  rw [cDiffUniformity_pow_of_ne_one hc1 he_pos, hgcd_e]
  refine max_le (Finset.sup_le fun b _ ↦ ?_) le_rfl
  rw [cDiffCount_def]
  let Sol := { x : K // cDeriv K (-1) (fun z ↦ z ^ e) 1 x = b }
  by_cases hsol : IsEmpty Sol
  · change Nat.card Sol ≤ M; rw [Nat.card_of_isEmpty]; exact Nat.zero_le M
  rw [not_isEmpty_iff] at hsol
  obtain ⟨ω, hω⟩ := exists_not_isSquare_of_odd_prime hp hp2 hm hK
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  let E := QuadExt ω
  have hcardE : Nat.card E = p ^ (m * 2) := by rw [quadExt_natCard hω, hK, ← pow_mul]
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hrcE : ringChar E = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
  have : CharP E p := by
    have hcp : CharP E (ringChar E) := inferInstance; rwa [hrcE] at hcp
  have h2E : (2 : E) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
  have hm1_ne1_E : (-1 : E) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 (by omega) hcardE
  have hgcd_sub : Nat.gcd (p ^ k + 1) (2 * (p ^ m - 1)) = 2 * M := by
    rw [← he_mul, Nat.gcd_mul_left, ← hK, hgcd_e]
  have hgcd_add_dvd : Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣ 2 * M := by
    rw [hM_mul]; exact gcd_pow_add_one_two_mul_pow_add_one_dvd hp hp2 hk hm hlt
  have hgcd_pm : Nat.gcd (p ^ m - 1) (p ^ m + 1) = 2 := by
    apply Nat.dvd_antisymm
    · have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (p ^ m - 1) (p ^ m + 1))
        (Nat.gcd_dvd_left (p ^ m - 1) (p ^ m + 1))
      have hx : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      rwa [show (p ^ m + 1) - (p ^ m - 1) = 2 by omega] at hsub
    · rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩
      exact Nat.dvd_gcd ⟨t, by omega⟩ ⟨t + 1, by omega⟩
  obtain ⟨x₀⟩ := hsol
  obtain ⟨δ₀, _, hsum₀, _⟩ := exists_quadExt_unit_witness hp hp2 hm hK hω x₀.1
  rw [x₀.2] at hsum₀; set ν₀ : Eˣ := δ₀ ^ (p ^ k + 1)
  have hν₀_sum : (ν₀ : E) + ((ν₀⁻¹ : Eˣ) : E) = 2 * algebraMap K E b := by
    rw [show ((ν₀⁻¹ : Eˣ) : E) = ((δ₀⁻¹ : Eˣ) : E) ^ (p ^ k + 1) by
      rw [← inv_pow, Units.val_pow_eq_pow_val], Units.val_pow_eq_pow_val]; exact hsum₀
  let Fiber := { δ : Eˣ // δ ^ (p ^ k + 1) = ν₀ ∧
    (δ ^ (2 * (p ^ m - 1)) = 1 ∨ δ ^ (2 * (p ^ m + 1)) = 1) }
  have hfiber_card : Nat.card Fiber ≤ 2 * M := by
    have h_card_of_all_dvd : ∀ δ_base : Eˣ,
        (∀ δ : Fiber, (δ.1 * δ_base⁻¹) ^ (2 * M) = 1) → Nat.card Fiber ≤ 2 * M := by
      intro δ_base hall_dvd
      let poly : E[X] := Polynomial.X ^ (2 * M) - Polynomial.C 1
      have hpoly_ne : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (R := E) (by omega) (1 : E)
      have hpoly_deg : poly.natDegree ≤ 2 * M := by
        dsimp only [poly]; rw [Polynomial.natDegree_X_pow_sub_C]
      let toRoot : Fiber → { z : E // z ∈ poly.roots } := fun δ ↦
        ⟨((δ.1 * δ_base⁻¹ : Eˣ) : E), by
          rw [Polynomial.mem_roots hpoly_ne]; dsimp only [poly]
          simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
          rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val (hall_dvd δ)⟩
      let _ : Fintype E := Fintype.ofFinite E
      have hle2 : Nat.card { z : E // z ∈ poly.roots } ≤ Multiset.card poly.roots := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact (Finset.card_le_card fun z hz ↦
          Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hz).2).trans (Multiset.toFinset_card_le _)
      exact (Nat.card_le_card_of_injective toRoot (fun δ₁ δ₂ h ↦
        Subtype.ext (mul_right_cancel (Units.ext (congrArg Subtype.val h))))).trans
        (hle2.trans (poly.card_roots'.trans hpoly_deg))
    have hdvd_common : ∀ {N : ℕ}, Nat.gcd (p ^ k + 1) N ∣ 2 * M →
        ∀ {δ₁ δ₂ : Eˣ}, δ₁ ^ (p ^ k + 1) = δ₂ ^ (p ^ k + 1) →
        δ₁ ^ N = 1 → δ₂ ^ N = 1 → (δ₁ * δ₂⁻¹) ^ (2 * M) = 1 := by
      intro N hN δ₁ δ₂ hpk ha hb
      have hgcd2 : (δ₁ * δ₂⁻¹) ^ Nat.gcd (p ^ k + 1) N = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
        exact ⟨orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_pow, inv_pow, hpk, mul_inv_cancel]),
          orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_pow, inv_pow, ha, hb, inv_one, mul_one])⟩
      obtain ⟨r, hr⟩ := hN; rw [hr, pow_mul, hgcd2, one_pow]
    by_cases hfib_empty : IsEmpty Fiber
    · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
    rw [not_isEmpty_iff] at hfib_empty
    by_cases hex_sub : ∃ δ₁ : Fiber, δ₁.1 ^ (2 * (p ^ m - 1)) = 1
    · obtain ⟨δ₁, hδ₁_sub⟩ := hex_sub
      by_cases hex_add : ∃ δ₂ : Fiber, δ₂.1 ^ (2 * (p ^ m + 1)) = 1
      · obtain ⟨δ₂, hδ₂_add⟩ := hex_add
        have hν_sub : ν₀ ^ (p ^ m - 1) = 1 := by
          rw [← δ₁.2.1, ← pow_mul, show (p ^ k + 1) * (p ^ m - 1) = 2 * (p ^ m - 1) * e by
            rw [← he_mul]; ring, pow_mul, hδ₁_sub, one_pow]
        have hν_add : ν₀ ^ (p ^ m + 1) = 1 := by
          rw [← δ₂.2.1, ← pow_mul, show (p ^ k + 1) * (p ^ m + 1) = 2 * (p ^ m + 1) * e by
            rw [← he_mul]; ring, pow_mul, hδ₂_add, one_pow]
        have hν2 : ν₀ ^ 2 = 1 := by
          have hgcd2 : ν₀ ^ Nat.gcd (p ^ m - 1) (p ^ m + 1) = 1 := by
            rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
            exact ⟨orderOf_dvd_iff_pow_eq_one.mpr hν_sub, orderOf_dvd_iff_pow_eq_one.mpr hν_add⟩
          rwa [hgcd_pm] at hgcd2
        rcases sq_eq_one_iff.mp (by
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hν2 : (ν₀ : E) ^ 2 = 1) with
          h | h
        · have hν1 : ν₀ = 1 := Units.ext h
          exact h_card_of_all_dvd 1 fun δ ↦ δ.2.2.elim
            (fun hsub ↦ hdvd_common hgcd_sub.dvd
              (δ.2.1.trans (hν1.trans (one_pow _).symm)) hsub (one_pow _))
            (fun hadd ↦ hdvd_common hgcd_add_dvd
              (δ.2.1.trans (hν1.trans (one_pow _).symm)) hadd (one_pow _))
        · have hνm1 : ν₀ = -1 := Units.ext h
          have hnot4 : ¬ 4 ∣ p ^ k + 1 := by
            rintro ⟨r, hr⟩
            have hhalf_odd : Odd ((p ^ m + 1) / 2) := odd_pow_add_one_div_two_of_modEq_one hp hp2
              (pow_modEq_one_of_even hp hp2 (even_of_padicValNat_two_pos hm (by omega)))
            have h2_mul : 2 * (p ^ m + 1) * r = (p ^ k + 1) * ((p ^ m + 1) / 2) := by
              conv_lhs => rw [← pow_add_one_div_two_mul_two hp hp2]
              rw [hr]; ring
            have hpow1 : (δ₂.1 ^ (2 * (p ^ m + 1))) ^ r = 1 := by rw [hδ₂_add, one_pow]
            rw [← pow_mul, h2_mul, pow_mul, δ₂.2.1, hνm1, hhalf_odd.neg_one_pow] at hpow1
            exact hm1_ne1_E (congrArg Units.val hpow1)
          have hk1 : p ^ k ≡ 1 [MOD 4] :=
            (odd_pow_modEq_one_or_three hp hp2 (k := k)).resolve_right (fun h3 ↦ hnot4 (by omega))
          obtain ⟨δm, _, hδm_pk, hδm_sub, hδm_add⟩ := exists_quadExt_neg_one_root hp hp2 hK hk1 hω
          exact h_card_of_all_dvd δm fun δ ↦ δ.2.2.elim
            (fun hsub ↦
              hdvd_common hgcd_sub.dvd (δ.2.1.trans (hνm1.trans hδm_pk.symm)) hsub hδm_sub)
            (fun hadd ↦
              hdvd_common hgcd_add_dvd (δ.2.1.trans (hνm1.trans hδm_pk.symm)) hadd hδm_add)
      · push Not at hex_add
        exact h_card_of_all_dvd δ₁.1 fun δ ↦ hdvd_common hgcd_sub.dvd
          (δ.2.1.trans δ₁.2.1.symm) (δ.2.2.resolve_right (hex_add δ)) hδ₁_sub
    · push Not at hex_sub
      obtain ⟨δ₂⟩ := hfib_empty
      exact h_card_of_all_dvd δ₂.1 fun δ ↦ hdvd_common hgcd_add_dvd
        (δ.2.1.trans δ₂.2.1.symm) (δ.2.2.resolve_left (hex_sub δ))
        (δ₂.2.2.resolve_left (hex_sub δ₂))
  have hex_fiber_x : ∀ x : Sol, ∃ δ : Fiber,
      algebraMap K E (x.1 + 1) = (((δ.1 : E) + ((δ.1⁻¹ : Eˣ) : E)) / 2) ^ 2 := by
    intro x
    obtain ⟨δ, hx_eq, hsum, hbr⟩ := exists_quadExt_unit_witness hp hp2 hm hK hω x.1
    rw [x.2] at hsum; set ν : Eˣ := δ ^ (p ^ k + 1)
    have hquad : ((ν : E) - (ν₀ : E)) * ((ν : E) - ((ν₀⁻¹ : Eˣ) : E)) = 0 := by
      have hq1 : (ν₀ : E) + ((ν₀⁻¹ : Eˣ) : E) = (ν : E) + ((ν⁻¹ : Eˣ) : E) := by
        rw [show ((ν⁻¹ : Eˣ) : E) = ((δ⁻¹ : Eˣ) : E) ^ (p ^ k + 1) by
          rw [← inv_pow, Units.val_pow_eq_pow_val], hν₀_sum, Units.val_pow_eq_pow_val, hsum]
      have hmul : (ν₀ : E) * (ν : E) *
          (((ν : E) - (ν₀ : E)) * ((ν : E) - ((ν₀⁻¹ : Eˣ) : E))) = 0 := by
        linear_combination -(ν₀ : E) * (ν : E) ^ 2 * hq1 -
          (ν₀ : E) * (ν : E) * (Units.mul_inv ν) + (ν₀ : E) * (ν : E) * (Units.mul_inv ν₀)
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ν₀.ne_zero ν.ne_zero)
    rcases mul_eq_zero.mp hquad with h | h
    · exact ⟨⟨δ, Units.ext (sub_eq_zero.mp h), hbr⟩, hx_eq⟩
    · refine ⟨⟨δ⁻¹, by rw [inv_pow]; exact (inv_eq_iff_eq_inv.mp
          (Units.ext (sub_eq_zero.mp h)).symm).symm,
        hbr.elim (fun ha ↦ Or.inl (by rw [inv_pow, ha, inv_one]))
          (fun ha ↦ Or.inr (by rw [inv_pow, ha, inv_one]))⟩,
        by simpa only [inv_inv, add_comm] using hx_eq⟩
  let ψ : Sol × Bool → Fiber := fun xb ↦
    let δ := (hex_fiber_x xb.1).choose
    if xb.2 then ⟨-δ.1, by
      have hneg := (even_two_mul e).neg_pow δ.1; rw [he_mul] at hneg; exact hneg.trans δ.2.1,
      δ.2.2.elim (fun ha ↦ Or.inl (by rw [(even_two_mul _).neg_pow, ha]))
        (fun ha ↦ Or.inr (by rw [(even_two_mul _).neg_pow, ha]))⟩ else δ
  have hψ_inj : Function.Injective ψ := by
    intro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
    let δ₁ := (hex_fiber_x x₁).choose; let δ₂ := (hex_fiber_x x₂).choose
    have hval_sq : ∀ u : Eˣ, ((((-u : Eˣ) : E) + (((-u)⁻¹ : Eˣ) : E)) / 2) ^ 2 =
        (((u : E) + ((u⁻¹ : Eˣ) : E)) / 2) ^ 2 := fun u ↦ by
      simp only [Units.val_neg, inv_neg]; ring
    have hx12 : x₁ = x₂ := Subtype.ext (by
      have hunit : (ψ (x₁, b₁)).1 = (ψ (x₂, b₂)).1 := congrArg Subtype.val h
      have hsq_eq : (((δ₁.1 : E) + ((δ₁.1⁻¹ : Eˣ) : E)) / 2) ^ 2 =
          (((δ₂.1 : E) + ((δ₂.1⁻¹ : Eˣ) : E)) / 2) ^ 2 := by
        cases b₁ <;> cases b₂ <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte] at hunit
        · rw [hunit]
        · rw [← hval_sq δ₂.1, ← hunit]
        · rw [← hval_sq δ₁.1, hunit]
        · rw [neg_injective hunit]
      dsimp only [δ₁, δ₂] at hsq_eq
      rw [← (hex_fiber_x x₁).choose_spec, ← (hex_fiber_x x₂).choose_spec] at hsq_eq
      linear_combination (algebraMap K E).injective hsq_eq)
    subst hx12
    have hv := congrArg (fun z : Fiber ↦ (z.1 : E)) h
    cases b₁ <;> cases b₂ <;>
      simp only [ψ, Bool.false_eq_true, ↓reduceIte, Units.val_neg] at hv ⊢ <;>
      exact Prod.ext rfl (bool_eq_of_ite_neg δ₁.1.ne_zero h2E hv)
  have hle_sol := Nat.card_le_card_of_injective ψ hψ_inj
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp] at hle_sol; change Nat.card Sol ≤ M; omega

end HalfPowerMonomial

end Papers.arxiv_2104_12942
