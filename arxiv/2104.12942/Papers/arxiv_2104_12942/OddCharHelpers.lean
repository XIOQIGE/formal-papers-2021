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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Arithmetic, Finite-Field, and Quadratic-Extension Helpers

Shared elementary arithmetic, finite-field cardinality/characteristic, and quadratic extension
(`QuadExt`) helpers used across the odd-characteristic modules of `arXiv:2104.12942v1`.

## Main declarations

- `ringChar_eq_of_natCard_eq_pow`, `neg_one_ne_one_of_odd_prime`, `two_ne_zero_of_odd_prime`
- `pow_natCard_eq_self_in_field`, `pow_natCard_sub_one_eq_one_in_field`,
  `units_pow_natCard_sub_one_eq_one`, `pow_eq_pow_of_modEq`
- `odd_pow_modEq_one_or_three`, `even_of_padicValNat_two_pos`, `pow_modEq_one_of_even`,
  `pow_add_one_div_two_mul_two`, `odd_pow_add_one_div_two_of_modEq_one`,
  `even_pow_add_one_div_two_of_modEq_three`, `padicValNat_two_eq_zero_of_modEq_three`,
  `not_isSquare_neg_one_of_modEq_three`
- `QuadExt`, `irreducible_X_sq_sub_C`, `exists_not_isSquare_of_odd_prime`, `quadExt_natCard`,
  `quadExt_isSquare_algebraMap`, `frobenius_pow_add_sub_helpers`, `two_pow_add_one_eq_four`,
  `bool_eq_of_ite_neg`, `exists_isSquare_not_isSquare_add_one`

## Source correspondence

- `main.tex` (Sections 2 & 4).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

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

/-- Quadratic extension `AdjoinRoot (X ^ 2 - C ω)` attached to a non-square `ω : K`. -/
@[nolint defsWithUnderscore]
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

lemma bool_eq_of_ite_neg {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (h2 : (2 : F) ≠ 0)
    {b₁ b₂ : Bool} (h : (if b₁ then -x else x) = (if b₂ then -x else x)) :
    b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exact absurd ((mul_eq_zero.mp (by linear_combination h : (2 : F) * x = 0)).resolve_right hx) h2
  · exact absurd ((mul_eq_zero.mp (by linear_combination -h : (2 : F) * x = 0)).resolve_right hx) h2
  · rfl

lemma exists_isSquare_not_isSquare_add_one {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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

end Papers.arxiv_2104_12942
