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

public import Papers.arxiv_2104_12942.Defs

import PaperLib.FieldTheory.Finite.PowerWaring
import PaperLib.FieldTheory.Finite.ProjectiveBinomial
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# $\mathrm{APcN}$ Property and $c$-Differential Spectra of $x^{p^k + 1}$ in Odd Characteristic

This module formalizes Section 4, Theorem 22 and the accompanying $k = 0$
remark of Wang and Zheng (`arXiv:2104.12942v1`) for power functions $F(x) = x^{p^k + 1}$ over a
finite field $K$ of odd prime power cardinality $|K| = p^m$:

1. **Subfield parameter regime ($c \in \mathbb{F}_{p^{\gcd(m, k)}} \setminus \{1\}$)**:
   - `oddChar_pow_add_one_isAPcN_of_mem_subfield`: for $k > 0$, $F(x) = x^{p^k + 1}$ is
     $c$-$\mathrm{APcN}$ with $a = 1$ spectrum $\{(p^m - 1)/2, 1\}$ ($\omega_0 = (p^m - 1)/2$,
     $\omega_1 = 1$, $\omega_2 = (p^m - 1)/2$) if and only if $v_2(m) \le v_2(k)$.
2. **Non-subfield parameter regime ($c \notin \mathbb{F}_{p^{\gcd(m, k)}}$)**:
   - `oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield`: for $k > 0$, the non-trivial
     $c$-differential uniformity $\max_{b \in K} {}_c\Delta_F(1, b)$ equals $2$ with $a = 1$
     spectrum $\{(p^m - p^{m/2})/2, p^{m/2}\}$ ($\omega_0 = (p^m - p^{m/2})/2$,
     $\omega_1 = p^{m/2}$, $\omega_2 = (p^m - p^{m/2})/2$) if and only if $m$ is even and
     $\gcd(m, k) = m / 2$.
   - `oddChar_pow_add_one_nontriv_apcn_of_lt`: specialization under $1 \le k < m$, where the
     arithmetic condition simplifies to $m$ even and $k = m / 2$.
3. **Squaring remark ($k = 0$, $F(x) = x^2$)**:
   - `oddChar_sq_isAPcN`: for every $c \neq 1$, $F(x) = x^2$ is $c$-$\mathrm{APcN}$ over $K$ with
     $a = 1$ spectrum $\{(p^m - 1)/2, 1\}$ ($\omega_0 = (p^m - 1)/2$, $\omega_1 = 1$,
     $\omega_2 = (p^m - 1)/2$).

## Main declarations

- `oddChar_pow_add_one_isAPcN_of_mem_subfield`
- `oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield`
- `oddChar_pow_add_one_nontriv_apcn_of_lt`
- `oddChar_sq_isAPcN`

## Source correspondence

- `main.tex` (Section 4, `\label{theorem2}` and Remark).
-/

@[expose] public section

namespace Papers.arxiv_2104_12942

/-!
### 1. Finite-field, Frobenius, and square-counting helpers
-/

section Helpers

private lemma charP_of_natCard_eq_pow {p m : ℕ} (hp : p.Prime) (_hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    CharP K p := by
  classical
  let _ := Fintype.ofFinite K
  obtain ⟨q, hq⟩ := CharP.exists K
  obtain ⟨n, hq_prime, hcard⟩ := FiniteField.card K q
  rw [Nat.card_eq_fintype_card, hcard] at hK
  have hdvd : q ∣ p := hq_prime.dvd_of_dvd_pow
    (hK ▸ dvd_pow_self q (Nat.pos_iff_ne_zero.mp n.pos))
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
  · exact (Nat.not_prime_one hq_prime).elim
  · exact hq

private lemma add_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    [CharP R p] (k : ℕ) (x y : R) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]

private lemma sub_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    [CharP R p] (k : ℕ) (x y : R) :
    (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]

private lemma frobenius_pow_bijective {K : Type*} [Field K] [Finite K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (k : ℕ) :
    Function.Bijective (fun x : K ↦ x ^ (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : ExpChar K p := ExpChar.prime hp
  have hinj : Function.Injective (fun x : K ↦ x ^ (p ^ k)) := by
    induction k with
    | zero => exact fun x y hxy ↦ by simpa using hxy
    | succ k ih =>
      intro x y hxy
      apply ih
      apply frobenius_inj K p
      simp only [frobenius_def, ← pow_mul, pow_succ] at hxy ⊢
      exact hxy
  exact Finite.injective_iff_bijective.mp hinj

private lemma gcd_pow_sub_one {p m k : ℕ} (hp : 1 < p) (hm : 0 < m) :
    Nat.gcd (p ^ k - 1) (p ^ m - 1) = p ^ Nat.gcd m k - 1 := by
  set d := Nat.gcd m k
  set g := Nat.gcd (p ^ k - 1) (p ^ m - 1)
  have hdvd_k : p ^ d - 1 ∣ p ^ k - 1 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m k
    rw [ht, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ d) 1 t
  have hdvd_m : p ^ d - 1 ∣ p ^ m - 1 := by
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left m k
    rw [ht, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ d) 1 t
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd hdvd_k hdvd_m)
  have hpm_pos : 0 < p ^ m - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' hp)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hpm_pos
  have : NeZero g := ⟨hg_pos.ne'⟩
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p (zero_lt_one.trans hp)
  have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p (zero_lt_one.trans hp)
  have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p (zero_lt_one.trans hp)
  have hpow_k : (p : ZMod g) ^ k = 1 := by
    have hmod : p ^ k ≡ 1 [MOD g] := ((Nat.modEq_iff_dvd' hpk1).mpr (Nat.gcd_dvd_left _ _)).symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (p ^ k) 1 g).mpr hmod
  have hpow_m : (p : ZMod g) ^ m = 1 := by
    have hmod : p ^ m ≡ 1 [MOD g] := ((Nat.modEq_iff_dvd' hpm1).mpr (Nat.gcd_dvd_right _ _)).symm
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (p ^ m) 1 g).mpr hmod
  have hord_d : orderOf (p : ZMod g) ∣ d :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow_m) (orderOf_dvd_iff_pow_eq_one.mpr hpow_k)
  have hpow_d : (p : ZMod g) ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_d
  have hpow_d' : ((p ^ d : ℕ) : ZMod g) = ((1 : ℕ) : ZMod g) := by push_cast; exact hpow_d
  have hmod_d : 1 ≡ p ^ d [MOD g] := ((ZMod.natCast_eq_natCast_iff (p ^ d) 1 g).mp hpow_d').symm
  exact (Nat.modEq_iff_dvd' hpd1).mp hmod_d

private lemma pow_prime_pow_eq_self_iff_gcd {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) (k : ℕ) (z : K) :
    z ^ (p ^ k) = z ↔ z ^ (p ^ Nat.gcd m k) = z := by
  classical
  let _ := Fintype.ofFinite K
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpd_pos : 0 < p ^ Nat.gcd m k := pow_pos hp.pos (Nat.gcd m k)
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_pow hpk_pos.ne', zero_pow hpd_pos.ne']
  · set u : Kˣ := Units.mk0 z hz
    have hum : u ^ (p ^ m - 1) = 1 := by
      have hcard : Fintype.card Kˣ = p ^ m - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_units, hK]
      rw [← hcard]; exact pow_card_eq_one
    have hiff_k : z ^ (p ^ k) = z ↔ u ^ (p ^ k - 1) = 1 := by
      rw [← Units.val_eq_one, Units.val_pow_eq_pow_val]
      change z ^ (p ^ k) = z ↔ z ^ (p ^ k - 1) = 1
      refine ⟨fun h ↦ mul_right_cancel₀ hz ?_, fun h ↦ ?_⟩
      · rw [← pow_succ, Nat.sub_add_cancel hpk_pos, h, one_mul]
      · rw [← Nat.sub_add_cancel hpk_pos, pow_succ, h, one_mul]
    have hiff_d : z ^ (p ^ Nat.gcd m k) = z ↔ u ^ (p ^ Nat.gcd m k - 1) = 1 := by
      rw [← Units.val_eq_one, Units.val_pow_eq_pow_val]
      change z ^ (p ^ Nat.gcd m k) = z ↔ z ^ (p ^ Nat.gcd m k - 1) = 1
      refine ⟨fun h ↦ mul_right_cancel₀ hz ?_, fun h ↦ ?_⟩
      · rw [← pow_succ, Nat.sub_add_cancel hpd_pos, h, one_mul]
      · rw [← Nat.sub_add_cancel hpd_pos, pow_succ, h, one_mul]
    rw [hiff_k, hiff_d, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
      ← gcd_pow_sub_one hp.one_lt hm, Nat.dvd_gcd_iff]
    exact ⟨fun hk' ↦ ⟨hk', orderOf_dvd_iff_pow_eq_one.mpr hum⟩, fun h ↦ h.1⟩

private lemma inv_one_sub_pow_eq_self_iff {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) [CharP K p]
    (k : ℕ) {c : K} (hc1 : c ≠ 1) :
    ((1 - c)⁻¹) ^ (p ^ k) = (1 - c)⁻¹ ↔ c ^ (p ^ Nat.gcd m k) = c := by
  have _ := hc1
  rw [inv_pow, inv_inj, sub_pow_prime_pow hp k, one_pow, sub_right_inj,
    pow_prime_pow_eq_self_iff_gcd hp hm hK k c]

private lemma cDiffCount_pow_add_one_eq_card {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m) (k : ℕ) {c : K} (hc1 : c ≠ 1) (b : K) :
    let a : K := (1 - c)⁻¹
    cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b =
      Nat.card {y : K // y ^ (p ^ k + 1) + (a - a ^ (p ^ k)) * y = a ^ 2 - a + a * b} := by
  have : CharP K p := charP_of_natCard_eq_pow hp hm hK
  set a : K := (1 - c)⁻¹
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have ha0 : a ≠ 0 := inv_ne_zero h1c
  have hca : (1 - c) * a = 1 := mul_inv_cancel₀ h1c
  have hiff : ∀ x : K,
      cDeriv K c (fun z ↦ z ^ (p ^ k + 1)) 1 x = b ↔
        (x + a) ^ (p ^ k + 1) + (a - a ^ (p ^ k)) * (x + a) = a ^ 2 - a + a * b := by
    intro x
    simp only [cDeriv_apply]
    have hX : x ^ (p ^ k + 1) = x ^ (p ^ k) * x := pow_succ x (p ^ k)
    have hexp1 : (x + 1) ^ (p ^ k + 1) = x ^ (p ^ k) * x + x ^ (p ^ k) + x + 1 := by
      rw [pow_succ, add_pow_prime_pow hp k, one_pow]; ring
    have hexp2 : (x + a) ^ (p ^ k + 1) =
        x ^ (p ^ k) * x + a * x ^ (p ^ k) + a ^ (p ^ k) * x + a ^ (p ^ k) * a := by
      rw [pow_succ, add_pow_prime_pow hp k]; ring
    rw [hX, hexp1, hexp2]
    set X := x ^ (p ^ k) * x
    constructor
    · intro h
      have h0 : a * ((1 - c) * X + x ^ (p ^ k) + x + 1 - b) = 0 := by
        have h' : (1 - c) * X + x ^ (p ^ k) + x + 1 - b = 0 := by linear_combination h
        rw [h', mul_zero]
      linear_combination h0 - X * hca
    · intro h
      have h0 : a * ((1 - c) * X + x ^ (p ^ k) + x + 1 - b) = 0 := by
        linear_combination h + X * hca
      have h' : (1 - c) * X + x ^ (p ^ k) + x + 1 - b = 0 :=
        (mul_eq_zero.mp h0).resolve_left ha0
      linear_combination h'
  rw [cDiffCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x + a, (hiff x).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y - a, (hiff (y - a)).mpr (by simpa [sub_add_cancel] using hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (add_sub_cancel_right x a)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (sub_add_cancel y a) }

private lemma odd_pow_sub_one_even {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    Even (p ^ m - 1) := by
  have _ := hm
  rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩
  exact ⟨t, by omega⟩

private lemma neg_one_ne_one_of_odd_char {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hK : Nat.card K = p ^ m) :
    (-1 : K) ≠ 1 := by
  have : CharP K p := charP_of_natCard_eq_pow hp hm hK
  intro h
  have h2 : ((2 : ℕ) : K) = 0 := by norm_num; linear_combination -h
  rcases (Nat.dvd_prime Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p 2).mp h2) with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

private lemma natCard_pow_fiber_of_gcd_eq_two {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd_pos : 0 < d) (hd_gcd : Nat.gcd d (Nat.card K - 1) = 2) (u : K) :
    Nat.card {y : K // y ^ d = u} =
      by
        classical
        exact if u = 0 then 1 else if IsSquare u then 2 else 0 := by
  classical
  split_ifs with hu0 hsq
  · subst hu0
    exact FiniteField.natCard_pow_fiber_zero (by omega : 1 ≤ d)
  · have hex_sq : ∃ y : K, y ^ Nat.gcd d (Nat.card K - 1) = u := by
      rw [hd_gcd]; rcases hsq with ⟨r, rfl⟩; exact ⟨r, by ring⟩
    have hex : ∃ y : K, y ^ d = u :=
      (FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq (by omega : 1 ≤ d) u).mpr hex_sq
    obtain ⟨y₀, hy₀⟩ := hex
    obtain ⟨y₁, hy₁⟩ := hex_sq
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hu0 (by rw [← hy₀, h0, zero_pow hd_pos.ne'])
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hu0 (by rw [← hy₁, h0, zero_pow (by omega : Nat.gcd d _ ≠ 0)])
    set e := Nat.gcd d (Nat.card K - 1)
    let w₀ : Kˣ := Units.mk0 y₀ hy₀_ne
    let w₁ : Kˣ := Units.mk0 y₁ hy₁_ne
    let wu : Kˣ := Units.mk0 u hu0
    have hw₀ : w₀ ^ d = wu := Units.ext (by simp [w₀, wu, hy₀])
    have hw₁ : w₁ ^ e = wu := Units.ext (by simp [w₁, wu, hy₁])
    have hord_iff : ∀ z : Kˣ, z ^ d = 1 ↔ z ^ e = 1 := by
      intro z
      let _ := Fintype.ofFinite K
      have hcard : Fintype.card Kˣ = Nat.card K - 1 := by
        rw [Fintype.card_units, Nat.card_eq_fintype_card]
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
      exact ⟨fun h ↦ ⟨h, hcard ▸ orderOf_dvd_card⟩, fun h ↦ h.1⟩
    rw [← hd_gcd,
      ← FiniteField.natCard_pow_fiber_of_exists (by omega : 1 ≤ e) (Nat.gcd_dvd_right _ _) hu0
        ⟨y₁, hy₁⟩]
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦
          let hy_ne : y ≠ 0 := fun h0 ↦ hu0 (by rw [← hy, h0, zero_pow hd_pos.ne'])
          ⟨((Units.mk0 y hy_ne * w₀⁻¹ * w₁ : Kˣ) : K), by
            set w : Kˣ := Units.mk0 y hy_ne
            have hw : w ^ d = wu := Units.ext (by simp [w, wu, hy])
            have hz_e : (w * w₀⁻¹) ^ e = 1 :=
              (hord_iff _).mp (by rw [mul_pow, inv_pow, hw, hw₀, mul_inv_cancel])
            have hmul : (w * w₀⁻¹ * w₁) ^ e = wu := by rw [mul_pow, hz_e, one_mul, hw₁]
            exact (Units.val_pow_eq_pow_val _ e).symm.trans (congrArg Units.val hmul)⟩
        invFun := fun ⟨y, hy⟩ ↦
          let hy_ne : y ≠ 0 := fun h0 ↦ hu0 (by rw [← hy, h0, zero_pow (by omega : e ≠ 0)])
          ⟨((Units.mk0 y hy_ne * w₁⁻¹ * w₀ : Kˣ) : K), by
            set w : Kˣ := Units.mk0 y hy_ne
            have hw : w ^ e = wu := Units.ext (by simp [w, wu, hy])
            have hz_d : (w * w₁⁻¹) ^ d = 1 :=
              (hord_iff _).mpr (by rw [mul_pow, inv_pow, hw, hw₁, mul_inv_cancel])
            have hmul : (w * w₁⁻¹ * w₀) ^ d = wu := by rw [mul_pow, hz_d, one_mul, hw₀]
            exact (Units.val_pow_eq_pow_val _ d).symm.trans (congrArg Units.val hmul)⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Units.mk0_val])
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by simp [Units.mk0_val]) }
  · have hno : ¬ ∃ y : K, y ^ d = u := by
      intro hex
      obtain ⟨y, hy⟩ :=
        (FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq (by omega : 1 ≤ d) u).mp hex
      rw [hd_gcd] at hy
      exact hsq ⟨y, by rw [← hy]; ring⟩
    exact FiniteField.natCard_pow_fiber_of_not_exists hno

private lemma card_isSquare_and_not_isSquare {K : Type*} [Field K] [Finite K] {p m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hK : Nat.card K = p ^ m) :
    Nat.card {u : K // u ≠ 0 ∧ IsSquare u} = (p ^ m - 1) / 2 ∧
      Nat.card {u : K // u ≠ 0 ∧ ¬ IsSquare u} = (p ^ m - 1) / 2 := by
  classical
  let _ := Fintype.ofFinite K
  have hneg1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_char hp hp2 hm hK
  have heven : Even (p ^ m - 1) := odd_pow_sub_one_even hp hp2 hm
  let sqHom : Kˣ →* Kˣ := powMonoidHom 2
  have hker_eq : (sqHom.ker : Set Kˣ) = ({1, -1} : Set Kˣ) := by
    ext z
    change z ^ 2 = 1 ↔ z ∈ ({1, -1} : Set Kˣ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val,
      Units.val_one, Units.val_neg]
    constructor
    · intro hz
      have hfac : ((z : K) - 1) * ((z : K) + 1) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linear_combination h1
      · right; linear_combination h2
    · rintro (h1 | h2)
      · rw [h1]; ring
      · rw [h2]; ring
  have hker_card : Nat.card sqHom.ker = 2 := by
    change Nat.card {z : Kˣ // z ∈ (sqHom.ker : Set Kˣ)} = 2
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ Set.ext_iff.mp hker_eq z),
      Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_insert, Set.toFinset_singleton,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    exact fun h ↦ hneg1 (congrArg Units.val h.symm)
  have hcard_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv, hker_card,
    Nat.card_units, hK] at hcard_mul
  have hrange_card : Nat.card sqHom.range = (p ^ m - 1) / 2 := by omega
  have heq_sq : {u : K // u ≠ 0 ∧ IsSquare u} ≃ sqHom.range :=
    { toFun := fun u ↦ ⟨Units.mk0 u.1 u.2.1, by
        rcases u.2.2 with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 ↦ u.2.1 (by rw [hr, h0, mul_zero])
        exact ⟨Units.mk0 r hr0, Units.ext (by simp [sqHom, sq, hr])⟩⟩
      invFun := fun w ↦ ⟨(w.1 : K), w.1.ne_zero, by
        obtain ⟨z, hz⟩ := w.2
        have hz' : (z : K) ^ 2 = (w.1 : K) := by simpa [sqHom] using congrArg Units.val hz
        exact ⟨(z : K), by rw [← hz', sq]⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  have hsq_card : Nat.card {u : K // u ≠ 0 ∧ IsSquare u} = (p ^ m - 1) / 2 :=
    (Nat.card_congr heq_sq).trans hrange_card
  have hpart :
      Nat.card {u : K // u ≠ 0 ∧ IsSquare u} + Nat.card {u : K // u ≠ 0 ∧ ¬ IsSquare u} =
        p ^ m - 1 := by
    simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · have hunion :
          (Finset.univ.filter fun u : K ↦ u ≠ 0 ∧ IsSquare u) ∪
            (Finset.univ.filter fun u : K ↦ u ≠ 0 ∧ ¬ IsSquare u) =
            Finset.univ.filter fun u : K ↦ u ≠ 0 := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hunion, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      have hne0 : Nat.card {u : K // u ≠ 0} = Nat.card K - 1 := by
        rw [← Nat.card_units]
        exact Nat.card_congr
          { toFun := fun u ↦ Units.mk0 u.1 u.2
            invFun := fun u ↦ ⟨u.1, u.ne_zero⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Units.ext rfl }
      rw [hne0, hK]
    · rw [Finset.disjoint_filter]; exact fun _ _ h1 h2 ↦ h2.2 h1.2
  obtain ⟨t, ht⟩ := heven
  exact ⟨hsq_card, by omega⟩

private lemma spectrum_of_two_values {K : Type*} [Field K] [Finite K] {p m d : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hK : Nat.card K = p ^ m)
    {c : K} (hc1 : c ≠ 1) (hd_pos : 0 < d) (hd_gcd : Nat.gcd d (Nat.card K - 1) = 2)
    (hcount : ∀ b : K,
      let a : K := (1 - c)⁻¹
      cDiffCount K c (fun x ↦ x ^ d) 1 b = Nat.card {y : K // y ^ d = a ^ 2 - a + a * b}) :
    let F : K → K := fun x ↦ x ^ d
    IsAPcN K c F ∧
      cDiffFreq K c F 1 0 = (p ^ m - 1) / 2 ∧
      cDiffFreq K c F 1 1 = 1 ∧
      cDiffFreq K c F 1 2 = (p ^ m - 1) / 2 ∧
      cDiffSpectrum K c F 1 = {(p ^ m - 1) / 2, 1} := by
  classical
  let _ := Fintype.ofFinite K
  set F : K → K := fun x ↦ x ^ d
  set a : K := (1 - c)⁻¹
  have ha0 : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc1.symm)
  have hcount_eval : ∀ b : K,
      cDiffCount K c F 1 b =
        if a ^ 2 - a + a * b = 0 then 1
        else if IsSquare (a ^ 2 - a + a * b) then 2 else 0 := by
    intro b
    simpa [F, a] using
      (hcount b).trans (natCard_pow_fiber_of_gcd_eq_two hd_pos hd_gcd (a ^ 2 - a + a * b))
  let aff : K ≃ K :=
    { toFun := fun b ↦ a ^ 2 - a + a * b
      invFun := fun u ↦ (u - (a ^ 2 - a)) / a
      left_inv := fun b ↦ by
        dsimp only; simp only [add_sub_cancel_left]; exact mul_div_cancel_left₀ b ha0
      right_inv := fun u ↦ by
        dsimp only; rw [mul_div_cancel₀ _ ha0, add_sub_cancel] }
  obtain ⟨hsq_card, hnsq_card⟩ := card_isSquare_and_not_isSquare hp hp2 hm hK
  have hfreq0 : cDiffFreq K c F 1 0 = (p ^ m - 1) / 2 := by
    rw [cDiffFreq_def, ← hnsq_card]
    refine Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨aff b, by
          rw [hcount_eval b] at hb
          by_cases hu0 : aff b = 0
          · dsimp [aff] at hu0; simp [hu0] at hb
          · by_cases hsq : IsSquare (aff b)
            · dsimp [aff] at hu0 hsq; simp [hu0, hsq] at hb
            · exact ⟨hu0, hsq⟩⟩
        invFun := fun ⟨u, hu0, hsq⟩ ↦ ⟨aff.symm u, by
          rw [hcount_eval (aff.symm u),
            show a ^ 2 - a + a * aff.symm u = u from aff.apply_symm_apply u]
          simp [hu0, hsq]⟩
        left_inv := fun ⟨b, _⟩ ↦ Subtype.ext (aff.symm_apply_apply b)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (aff.apply_symm_apply u) }
  have hfreq1 : cDiffFreq K c F 1 1 = 1 := by
    rw [cDiffFreq_def, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ Subtype.ext ?_⟩,
      ⟨aff.symm 0, by
        rw [hcount_eval (aff.symm 0),
          show a ^ 2 - a + a * aff.symm 0 = 0 from aff.apply_symm_apply 0]
        simp⟩⟩
    rw [hcount_eval b₁] at hb₁
    rw [hcount_eval b₂] at hb₂
    have hu₁ : aff b₁ = 0 := by dsimp [aff]; split_ifs at hb₁ with h0 <;> simp_all
    have hu₂ : aff b₂ = 0 := by dsimp [aff]; split_ifs at hb₂ with h0 <;> simp_all
    exact aff.injective (hu₁.trans hu₂.symm)
  have hfreq2 : cDiffFreq K c F 1 2 = (p ^ m - 1) / 2 := by
    rw [cDiffFreq_def, ← hsq_card]
    refine Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨aff b, by
          rw [hcount_eval b] at hb
          by_cases hu0 : aff b = 0
          · dsimp [aff] at hu0; simp [hu0] at hb
          · by_cases hsq : IsSquare (aff b)
            · exact ⟨hu0, hsq⟩
            · dsimp [aff] at hu0 hsq; simp [hu0, hsq] at hb⟩
        invFun := fun ⟨u, hu0, hsq⟩ ↦ ⟨aff.symm u, by
          rw [hcount_eval (aff.symm u),
            show a ^ 2 - a + a * aff.symm u = u from aff.apply_symm_apply u]
          simp [hu0, hsq]⟩
        left_inv := fun ⟨b, _⟩ ↦ Subtype.ext (aff.symm_apply_apply b)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (aff.apply_symm_apply u) }
  have hapcn : IsAPcN K c F := by
    rw [isAPcN_pow_iff_of_ne_one hc1 hd_pos]
    refine ⟨hd_gcd.le, fun b ↦ ?_, Or.inl hd_gcd⟩
    rw [hcount_eval b]; split_ifs <;> decide
  have hunif2 : cDiffUniformity K c F = 2 := hapcn
  have hhalf_pos : 0 < (p ^ m - 1) / 2 := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpm3 : 3 ≤ p ^ m := le_trans hp3 (Nat.le_self_pow hm.ne' p)
    omega
  have hspec : cDiffSpectrum K c F 1 = {(p ^ m - 1) / 2, 1} := by
    ext w
    rw [mem_cDiffSpectrum_iff, hunif2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl, hw⟩
      interval_cases i
      · exact Or.inl hfreq0
      · exact Or.inr hfreq1
      · exact Or.inl hfreq2
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, hfreq0.symm, hhalf_pos⟩
      · exact ⟨1, by decide, hfreq1.symm, Nat.zero_lt_one⟩
  exact ⟨hapcn, hfreq0, hfreq1, hfreq2, hspec⟩

end Helpers

/-!
### 2. Theorem 22, Part 1: $c \in \mathbb{F}_{p^{\gcd(m, k)}} \setminus \{1\}$
-/

section SubfieldCase

/-- **Theorem 22, Part 1 (`arXiv:2104.12942v1`, Section 4)**:
For a finite field $K$ of cardinality $p^m$ ($p$ odd prime, $m, k > 0$) and
$c \in \mathbb{F}_{p^{\gcd(m, k)}} \setminus \{1\}$, the power function $F(x) = x^{p^k + 1}$ is
$c$-$\mathrm{APcN}$ with $a = 1$ differential spectrum
$\mathbb{S} = \{\omega_0 = (p^m - 1)/2,\, \omega_1 = 1,\, \omega_2 = (p^m - 1)/2\}$ if and only if
$v_2(m) \le v_2(k)$. -/
theorem oddChar_pow_add_one_isAPcN_of_mem_subfield
    {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hk : 0 < k)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (c : K) (hc_sub : c ^ (p ^ Nat.gcd m k) = c) (hc1 : c ≠ 1) :
    let F : K → K := fun x ↦ x ^ (p ^ k + 1)
    (IsAPcN K c F ∧
      cDiffFreq K c F 1 0 = (p ^ m - 1) / 2 ∧
      cDiffFreq K c F 1 1 = 1 ∧
      cDiffFreq K c F 1 2 = (p ^ m - 1) / 2 ∧
      cDiffSpectrum K c F 1 = {(p ^ m - 1) / 2, 1}) ↔
      padicValNat 2 m ≤ padicValNat 2 k := by
  have : CharP K p := charP_of_natCard_eq_pow hp hm hK
  set F : K → K := fun x ↦ x ^ (p ^ k + 1)
  have hd_pos : 0 < p ^ k + 1 := Nat.succ_pos _
  constructor
  · rintro ⟨hapcn, _⟩
    rw [isAPcN_pow_iff_of_ne_one hc1 hd_pos, hK, gcd_pow_add_one_pow_sub_one hp hk hm,
      ite_eq_right hp2] at hapcn
    by_contra hlt
    rw [ite_eq_right hlt] at hapcn
    have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
    have hg_pos : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left m hk
    have hpow3 : 3 ≤ p ^ Nat.gcd k m := le_trans hp3 (Nat.le_self_pow hg_pos.ne' p)
    exact absurd (le_trans (Nat.succ_le_succ hpow3) hapcn.1) (by decide)
  · intro hv
    have hd_gcd : Nat.gcd (p ^ k + 1) (Nat.card K - 1) = 2 := by
      rw [hK, gcd_pow_add_one_pow_sub_one hp hk hm, ite_eq_right hp2, ite_eq_left hv]
    have ha_fixed : ((1 - c)⁻¹) ^ (p ^ k) = (1 - c)⁻¹ :=
      (inv_one_sub_pow_eq_self_iff hp hm hK k hc1).mpr hc_sub
    refine spectrum_of_two_values hp hp2 hm hK hc1 hd_pos hd_gcd fun b ↦ ?_
    have hred := cDiffCount_pow_add_one_eq_card hp hm hK k hc1 b
    dsimp only at hred ⊢
    simp [hred, ha_fixed]

end SubfieldCase

/-!
### 3. Theorem 22, Part 2: $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$
-/

section NonSubfieldCase

private lemma cDiffCount_pow_add_one_of_notMem_subfield {K : Type*} [Field K] [Finite K]
    {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hK : Nat.card K = p ^ m)
    [CharP K p] {c : K} (hc_sub : c ^ (p ^ Nat.gcd m k) ≠ c) :
    let a : K := (1 - c)⁻¹
    let δ : K := a - a ^ (p ^ k)
    cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 (1 - a) = 2 ∧
      ∀ b : K, b ≠ 1 - a →
        cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b =
          FiniteField.bluherRootCount K p k
            (- (δ ^ (p ^ k + 1) / (a ^ 2 - a + a * b) ^ (p ^ k))) := by
  classical
  let _ := Fintype.ofFinite K
  have _ := hp2
  have hc1 : c ≠ 1 := by rintro rfl; exact hc_sub (one_pow _)
  set a : K := (1 - c)⁻¹
  set δ : K := a - a ^ (p ^ k)
  have ha0 : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc1.symm)
  have hδ0 : δ ≠ 0 := fun h0 ↦
    hc_sub ((inv_one_sub_pow_eq_self_iff hp hm hK k hc1).mp (sub_eq_zero.mp h0).symm)
  refine ⟨?_, ?_⟩
  · have hred := cDiffCount_pow_add_one_eq_card hp hm hK k hc1 (1 - a)
    dsimp only at hred ⊢
    rw [hred, show a ^ 2 - a + a * (1 - a) = 0 by ring]
    obtain ⟨y₂, hy₂⟩ := (frobenius_pow_bijective hp k).surjective (-δ)
    dsimp only at hy₂
    have hy₂_ne : y₂ ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_pos hp.pos k).ne'] at hy₂
      exact hδ0 (neg_eq_zero.mp hy₂.symm)
    have hsol_iff : ∀ y : K, y ^ (p ^ k + 1) + δ * y = 0 ↔ y = 0 ∨ y = y₂ := by
      intro y
      have hfac : y ^ (p ^ k + 1) + δ * y = y * (y ^ (p ^ k) + δ) := by rw [pow_succ]; ring
      rw [hfac, mul_eq_zero]
      refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ by rw [h, hy₂]; ring⟩
      apply (frobenius_pow_bijective hp k).injective
      dsimp only; rw [hy₂]; linear_combination h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun y : K ↦ y ^ (p ^ k + 1) + δ * y = 0) = {0, y₂} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hsol_iff y
    rw [hfilt, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hy₂_ne.symm]
  · intro b hb
    have hred := cDiffCount_pow_add_one_eq_card hp hm hK k hc1 b
    dsimp only at hred ⊢
    rw [hred, FiniteField.bluherRootCount_def]
    set u : K := a ^ 2 - a + a * b
    have hu0 : u ≠ 0 := by
      intro h0; apply hb
      have hfac : a * (b - (1 - a)) = 0 := by linear_combination h0
      have hb0 : b - (1 - a) = 0 := (mul_eq_zero.mp hfac).resolve_left ha0
      linear_combination hb0
    set B : K := - (δ ^ (p ^ k + 1) / u ^ (p ^ k))
    have hpoly : ∀ z : K,
        ((u / δ) * z) ^ (p ^ k + 1) + δ * ((u / δ) * z) = u ↔
          z ^ (p ^ k + 1) - B * z + B = 0 := by
      intro z
      have hδ_pow : δ ^ (p ^ k + 1) ≠ 0 := pow_ne_zero _ hδ0
      have hu_pow : u ^ (p ^ k) ≠ 0 := pow_ne_zero _ hu0
      have hu_pow1 : u ^ (p ^ k + 1) = u ^ (p ^ k) * u := pow_succ u (p ^ k)
      have hid : ((u / δ) * z) ^ (p ^ k + 1) + δ * ((u / δ) * z) - u =
          (u ^ (p ^ k + 1) / δ ^ (p ^ k + 1)) * (z ^ (p ^ k + 1) - B * z + B) := by
        dsimp only [B]; rw [mul_pow, div_pow, hu_pow1]; field_simp [hδ0, hδ_pow, hu_pow]; ring
      rw [← sub_eq_zero, hid, mul_eq_zero,
        or_iff_right (div_ne_zero (pow_ne_zero _ hu0) hδ_pow)]
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨(δ / u) * y, (hpoly ((δ / u) * y)).mp (by
          have hcancel : (u / δ) * ((δ / u) * y) = y := by field_simp [hδ0, hu0]
          rw [hcancel]; exact hy)⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨(u / δ) * z, (hpoly z).mpr hz⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by field_simp [hδ0, hu0])
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by field_simp [hδ0, hu0]) }

private noncomputable def bluherParamEquivOfNotMem {K : Type*} [Field K] [Finite K]
    {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) (hK : Nat.card K = p ^ m)
    [CharP K p] {c : K} (hc_sub : c ^ (p ^ Nat.gcd m k) ≠ c) :
    let a : K := (1 - c)⁻¹
    {b : K // b ≠ 1 - a} ≃ {B : K // B ≠ 0} := by
  have hc1 : c ≠ 1 := by rintro rfl; exact hc_sub (one_pow _)
  set a : K := (1 - c)⁻¹
  set δ : K := a - a ^ (p ^ k)
  have ha0 : a ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc1.symm)
  have hδ0 : δ ≠ 0 := fun h0 ↦
    hc_sub ((inv_one_sub_pow_eq_self_iff hp hm hK k hc1).mp (sub_eq_zero.mp h0).symm)
  have hδ_pow : δ ^ (p ^ k + 1) ≠ 0 := pow_ne_zero _ hδ0
  let frobEquiv : K ≃ K := Equiv.ofBijective _ (frobenius_pow_bijective hp k)
  have hfrob0 : frobEquiv 0 = 0 := zero_pow (pow_pos hp.pos k).ne'
  refine
    { toFun := fun b ↦
        ⟨- (δ ^ (p ^ k + 1) / (a ^ 2 - a + a * b.1) ^ (p ^ k)), by
          have hu0 : a ^ 2 - a + a * b.1 ≠ 0 := by
            intro h0; apply b.2
            have hfac : a * (b.1 - (1 - a)) = 0 := by linear_combination h0
            have hb0 : b.1 - (1 - a) = 0 := (mul_eq_zero.mp hfac).resolve_left ha0
            linear_combination hb0
          exact neg_ne_zero.mpr (div_ne_zero hδ_pow (pow_ne_zero _ hu0))⟩
      invFun := fun B ↦
        ⟨(frobEquiv.symm (- (δ ^ (p ^ k + 1) / B.1)) - (a ^ 2 - a)) / a, by
          intro hb
          have hv0 : frobEquiv.symm (- (δ ^ (p ^ k + 1) / B.1)) = 0 := by
            have h1 : a ^ 2 - a + a * ((frobEquiv.symm (- (δ ^ (p ^ k + 1) / B.1)) -
                (a ^ 2 - a)) / a) = 0 := by rw [hb]; ring
            rw [mul_div_cancel₀ _ ha0, add_sub_cancel] at h1
            exact h1
          have hv0' : - (δ ^ (p ^ k + 1) / B.1) = 0 := by
            have h := congrArg frobEquiv hv0
            rw [frobEquiv.apply_symm_apply, hfrob0] at h
            exact h
          exact neg_ne_zero.mpr (div_ne_zero hδ_pow B.2) hv0'⟩
      left_inv := fun b ↦ Subtype.ext (by
        dsimp only [frobEquiv, Equiv.ofBijective_apply]
        have hu0 : (a ^ 2 - a + a * b.1) ^ (p ^ k) ≠ 0 := by
          apply pow_ne_zero; intro h0; apply b.2
          have hfac : a * (b.1 - (1 - a)) = 0 := by linear_combination h0
          have hb0 : b.1 - (1 - a) = 0 := (mul_eq_zero.mp hfac).resolve_left ha0
          linear_combination hb0
        have hquot : - (δ ^ (p ^ k + 1) / (- (δ ^ (p ^ k + 1) / (a ^ 2 - a + a * b.1) ^ (p ^ k)))) =
            (a ^ 2 - a + a * b.1) ^ (p ^ k) := by field_simp [hδ_pow, hu0]
        rw [hquot]
        have hfrob_eq : (a ^ 2 - a + a * b.1) ^ (p ^ k) = frobEquiv (a ^ 2 - a + a * b.1) := rfl
        rw [hfrob_eq, frobEquiv.symm_apply_apply, add_sub_cancel_left]
        exact mul_div_cancel_left₀ b.1 ha0)
      right_inv := fun B ↦ Subtype.ext (by
        dsimp only
        rw [mul_div_cancel₀ _ ha0, add_sub_cancel]
        change - (δ ^ (p ^ k + 1) / frobEquiv (frobEquiv.symm (- (δ ^ (p ^ k + 1) / B.1)))) = B.1
        rw [frobEquiv.apply_symm_apply]
        field_simp [hδ_pow, B.2]) }

private lemma cDiffFreq_of_notMem_subfield {K : Type*} [Field K] [Finite K]
    {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hK : Nat.card K = p ^ m)
    [CharP K p] {c : K} (hc_sub : c ^ (p ^ Nat.gcd m k) ≠ c) :
    (∀ i : ℕ, i ≠ 2 →
      cDiffFreq K c (fun x ↦ x ^ (p ^ k + 1)) 1 i = FiniteField.bluherParameterCount K p k i) ∧
      cDiffFreq K c (fun x ↦ x ^ (p ^ k + 1)) 1 2 =
        FiniteField.bluherParameterCount K p k 2 + 1 := by
  classical
  let _ := Fintype.ofFinite K
  set a : K := (1 - c)⁻¹
  obtain ⟨h1a, hother⟩ := cDiffCount_pow_add_one_of_notMem_subfield hp hp2 hm hK hc_sub
  let e := bluherParamEquivOfNotMem hp hm hK hc_sub
  have hbluher : ∀ b : {b : K // b ≠ 1 - a},
      cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b.1 = FiniteField.bluherRootCount K p k (e b).1 :=
    fun b ↦ hother b.1 b.2
  have hfreq_other : ∀ i : ℕ,
      Nat.card {b : K // b ≠ 1 - a ∧ cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b = i} =
        FiniteField.bluherParameterCount K p k i := by
    intro i
    rw [FiniteField.bluherParameterCount_def]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨(e ⟨x.1, x.2.1⟩).1, (e ⟨x.1, x.2.1⟩).2, by
          rw [← hbluher ⟨x.1, x.2.1⟩]; exact x.2.2⟩
        invFun := fun y ↦ ⟨(e.symm ⟨y.1, y.2.1⟩).1, (e.symm ⟨y.1, y.2.1⟩).2, by
          rw [hbluher (e.symm ⟨y.1, y.2.1⟩), e.apply_symm_apply]; exact y.2.2⟩
        left_inv := fun x ↦ by
          dsimp only; simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun y ↦ by
          dsimp only; simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨fun i hi2 ↦ ?_, ?_⟩
  · rw [cDiffFreq_def, ← hfreq_other i]
    refine Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨b, fun hb1a ↦ hi2 (by rw [hb1a, h1a] at hb; exact hb.symm), hb⟩
        invFun := fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  · rw [cDiffFreq_eq_card_filter, ← hfreq_other 2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsplit :
        (Finset.univ.filter fun b : K ↦ cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b = 2) =
        insert (1 - a) (Finset.univ.filter fun b : K ↦
          b ≠ 1 - a ∧ cDiffCount K c (fun x ↦ x ^ (p ^ k + 1)) 1 b = 2) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hb : b = 1 - a
      · subst hb; dsimp only [a]; simp [h1a]
      · simp [hb]
    rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm]

/-- **Theorem 22, Part 2 (`arXiv:2104.12942v1`, Section 4)**:
For a finite field $K$ of cardinality $p^m$ ($p$ odd prime, $m, k > 0$) and
$c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, the non-trivial $c$-differential uniformity
$\max_{b \in K} {}_c\Delta_F(1, b)$ of $F(x) = x^{p^k + 1}$ equals $2$ with $a = 1$ differential
spectrum $\mathbb{S} = \{\omega_0 = (p^m - p^{m/2})/2,\, \omega_1 = p^{m/2},\,
\omega_2 = (p^m - p^{m/2})/2\}$ if and only if $m$ is even and $\gcd(m, k) = m / 2$. -/
theorem oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield
    {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hk : 0 < k)
    {K : Type*} [Field K] [Fintype K] (hK : Nat.card K = p ^ m)
    (c : K) (hc_sub : c ^ (p ^ Nat.gcd m k) ≠ c) :
    let F : K → K := fun x ↦ x ^ (p ^ k + 1)
    let nontrivUnif := Finset.sup Finset.univ fun b : K ↦ cDiffCount K c F 1 b
    (nontrivUnif = 2 ∧
      cDiffFreq K c F 1 0 = (p ^ m - p ^ (m / 2)) / 2 ∧
      cDiffFreq K c F 1 1 = p ^ (m / 2) ∧
      cDiffFreq K c F 1 2 = (p ^ m - p ^ (m / 2)) / 2 ∧
      cDiffSpectrum K c F 1 = {(p ^ m - p ^ (m / 2)) / 2, p ^ (m / 2)}) ↔
      Even m ∧ Nat.gcd m k = m / 2 := by
  have : CharP K p := charP_of_natCard_eq_pow hp hm hK
  set F : K → K := fun x ↦ x ^ (p ^ k + 1)
  set nontrivUnif := Finset.sup Finset.univ fun b : K ↦ cDiffCount K c F 1 b
  set d := Nat.gcd m k
  set Q := p ^ d
  have hc1 : c ≠ 1 := by rintro rfl; exact hc_sub (one_pow _)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hm
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
  have hQ3 : 3 ≤ Q := le_trans hp3 (Nat.le_self_pow hd_pos.ne' p)
  have hh_gt1 : 1 < m / d := by
    have hd_dvd : d ∣ m := Nat.gcd_dvd_left m k
    have hh_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
    by_contra hle
    have hh1 : m / d = 1 := by omega
    have hdm : d = m := by
      have := Nat.mul_div_cancel' hd_dvd; rw [hh1, mul_one] at this; exact this
    dsimp only [Q] at hc_sub
    rw [hdm, ← hK, Nat.card_eq_fintype_card] at hc_sub
    exact hc_sub (FiniteField.pow_card c)
  obtain ⟨h1a, hother⟩ := cDiffCount_pow_add_one_of_notMem_subfield hp hp2 hm hK hc_sub
  obtain ⟨hfreq_ne2, hfreq2⟩ := cDiffFreq_of_notMem_subfield hp hp2 hm hK hc_sub
  let e := bluherParamEquivOfNotMem hp hm hK hc_sub
  have hunif_eq_two_iff : nontrivUnif = 2 ↔ FiniteField.bluherParameterCount K p k (Q + 1) = 0 := by
    rw [FiniteField.bluherParameterCount_eq_zero_iff]
    constructor
    · intro hunif2 B hB0 hBtop
      obtain ⟨b, hb⟩ := e.surjective ⟨B, hB0⟩
      have hBeq : (e b).1 = B := congrArg Subtype.val hb
      have hcnt : cDiffCount K c F 1 b.1 = Q + 1 := by
        rw [hother b.1 b.2]
        change FiniteField.bluherRootCount K p k (e b).1 = Q + 1
        rw [hBeq]; exact hBtop
      have hle : cDiffCount K c F 1 b.1 ≤ nontrivUnif := Finset.le_sup (Finset.mem_univ b.1)
      omega
    · intro hno_top
      refine le_antisymm (Finset.sup_le fun b _ ↦ ?_) ?_
      · by_cases hb : b = 1 - (1 - c)⁻¹
        · rw [hb, h1a]
        · rw [hother b hb]
          change FiniteField.bluherRootCount K p k (e ⟨b, hb⟩).1 ≤ 2
          have hB0 : (e ⟨b, hb⟩).1 ≠ 0 := (e ⟨b, hb⟩).2
          have hmem := FiniteField.bluherRootCount_mem_of_ne_zero hp hm hk hK hB0
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h0 | h1 | h2 | htop
          · omega
          · omega
          · omega
          · exact absurd htop (hno_top _ hB0)
      · rw [← h1a]; exact Finset.le_sup (Finset.mem_univ _)
  have harith : m / d = 2 ↔ Even m ∧ d = m / 2 := by
    have hd_dvd : d ∣ m := Nat.gcd_dvd_left m k
    constructor
    · intro hh2
      have hm_eq : m = 2 * d := by
        have := Nat.mul_div_cancel' hd_dvd; rw [hh2] at this; omega
      exact ⟨⟨d, by omega⟩, by omega⟩
    · rintro ⟨⟨t, ht⟩, hd_half⟩
      have hd_eq : d = t := by omega
      rw [ht, ← two_mul, hd_eq, mul_comm 2 t]
      exact Nat.mul_div_cancel_left 2 (by omega : 0 < t)
  constructor
  · rintro ⟨hunif2, _⟩
    exact harith.mp ((FiniteField.bluherParameterCount_top_eq_zero_iff hp hm hk hK hh_gt1).mp
      (hunif_eq_two_iff.mp hunif2))
  · intro hev_d
    have hh2 : m / d = 2 := harith.mpr hev_d
    have hunif2 : nontrivUnif = 2 :=
      hunif_eq_two_iff.mpr
        ((FiniteField.bluherParameterCount_top_eq_zero_iff hp hm hk hK hh_gt1).mpr hh2)
    have heven_h : Even (m / d) := by rw [hh2]; exact even_two
    obtain ⟨hN0, hN1, hN2, _⟩ := FiniteField.bluherParameterCount_even hp hm hk hK heven_h
    rw [hh2] at hN0 hN1 hN2
    have hQ_eq : Q = p ^ (m / 2) := by change p ^ d = p ^ (m / 2); rw [hev_d.2]
    have hQ2_eq : Q ^ 2 = p ^ m := by
      rw [hQ_eq, ← pow_mul]; obtain ⟨t, ht⟩ := hev_d.1; congr 1; omega
    have hQ_le_Q2 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
    have hQ_le_Q3 : Q ≤ Q ^ 3 := Nat.le_self_pow (by decide) Q
    have hdiv0 : (Q ^ (2 + 1) - Q) / (2 * (Q + 1)) = (Q ^ 2 - Q) / 2 := by
      have h1 : Q ^ (2 + 1) - Q = (Q + 1) * (Q ^ 2 - Q) := by
        zify [hQ_le_Q2, hQ_le_Q3]; ring
      rw [h1, mul_comm 2 (Q + 1), Nat.mul_div_mul_left _ _ (by omega : 0 < Q + 1)]
    have hdiv2 : (Q - 2) * (Q ^ 2 - 1) / (2 * (Q - 1)) + 1 = (Q ^ 2 - Q) / 2 := by
      have h1_le_Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
      have h1 : (Q - 2) * (Q ^ 2 - 1) = (Q - 1) * ((Q - 2) * (Q + 1)) := by
        zify [show 1 ≤ Q by omega, show 2 ≤ Q by omega, h1_le_Q2]; ring
      rw [h1, mul_comm 2 (Q - 1), Nat.mul_div_mul_left _ _ (by omega : 0 < Q - 1)]
      obtain ⟨r, hr⟩ := (hp.odd_of_ne_two hp2).pow (n := d)
      have hr1 : 1 ≤ r := by
        have hpd3 : 3 ≤ p ^ d := hQ3
        omega
      have hprod : (Q - 2) * (Q + 1) = 2 * (2 * r ^ 2 + r - 1) := by
        change (p ^ d - 2) * (p ^ d + 1) = 2 * (2 * r ^ 2 + r - 1)
        rw [hr]
        have hs1 : 2 * r + 1 - 2 = 2 * r - 1 := by omega
        have hs2 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
        rw [hs1, hs2]
        have hmul : (2 * r - 1) * (2 * (r + 1)) = 2 * ((2 * r - 1) * (r + 1)) := by ring
        rw [hmul]
        congr 1
        zify [show 1 ≤ 2 * r by omega, show 1 ≤ 2 * r ^ 2 + r by omega]; ring
      have hsub : Q ^ 2 - Q = 2 * (2 * r ^ 2 + r) := by
        change (p ^ d) ^ 2 - p ^ d = 2 * (2 * r ^ 2 + r)
        rw [hr]
        have hsq : (2 * r + 1) ^ 2 = 2 * (2 * r ^ 2 + r) + (2 * r + 1) := by ring
        omega
      rw [hprod, hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega
    have hf0 : cDiffFreq K c F 1 0 = (p ^ m - p ^ (m / 2)) / 2 := by
      rw [hfreq_ne2 0 (by decide), hN0, hdiv0, hQ2_eq, hQ_eq]
    have hf1 : cDiffFreq K c F 1 1 = p ^ (m / 2) := by
      rw [hfreq_ne2 1 (by decide), hN1, pow_one]
      change Q = p ^ (m / 2)
      exact hQ_eq
    have hf2 : cDiffFreq K c F 1 2 = (p ^ m - p ^ (m / 2)) / 2 := by
      rw [hfreq2, hN2, hdiv2, hQ2_eq, hQ_eq]
    have hv_gt : ¬ padicValNat 2 m ≤ padicValNat 2 k := by
      intro hv_le
      have hgcd_eq : Nat.gcd (p ^ k + 1) (p ^ m - 1) = 2 := by
        rw [gcd_pow_add_one_pow_sub_one hp hk hm, ite_eq_right hp2, ite_eq_left hv_le]
      have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m k
      have h2d_dvd_m : 2 * d ∣ m := by
        have := Nat.mul_div_cancel' hd_dvd_m; rw [hh2, mul_comm] at this; exact ⟨1, by omega⟩
      have hdvd_k : p ^ d + 1 ∣ p ^ k + 1 := by
        obtain ⟨s, hs⟩ := Nat.gcd_dvd_right m k
        have hs' : k = d * s := hs
        have hs_odd : Odd s := by
          by_contra hs_even
          rw [Nat.not_odd_iff_even] at hs_even
          obtain ⟨u, hu⟩ := hs_even
          have hle := Nat.le_of_dvd hd_pos
            (Nat.dvd_gcd h2d_dvd_m ⟨u, by rw [hs', hu]; ring⟩)
          omega
        obtain ⟨r, hr⟩ := hs_odd
        rw [hs', hr, pow_mul]
        clear hs hr
        induction r with
        | zero => simp
        | succ r ih =>
          have htot : p ^ d + 1 ∣ (p ^ d) ^ (2 * (r + 1) + 1) + 1 + (p ^ d + 1) * p ^ d := by
            have heq : (p ^ d) ^ (2 * (r + 1) + 1) + 1 + (p ^ d + 1) * p ^ d =
                (p ^ d) ^ 2 * ((p ^ d) ^ (2 * r + 1) + 1) + (p ^ d + 1) := by
              rw [show 2 * (r + 1) + 1 = 2 + (2 * r + 1) by omega, pow_add]; ring
            rw [heq]
            exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)
          exact (Nat.dvd_add_left (dvd_mul_right (p ^ d + 1) (p ^ d))).mp htot
      have hdvd_m : p ^ d + 1 ∣ p ^ m - 1 := by
        obtain ⟨t, ht⟩ := h2d_dvd_m
        have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
        have hdvd1 : p ^ d + 1 ∣ p ^ (2 * d) - 1 := by
          refine ⟨p ^ d - 1, ?_⟩
          have hsq : p ^ (2 * d) = (p ^ d + 1) * (p ^ d - 1) + 1 := by
            rw [mul_comm 2 d, pow_mul]; zify [h1]; ring
          rw [hsq, Nat.add_sub_cancel]
        have hdvd2 : p ^ (2 * d) - 1 ∣ p ^ (2 * d * t) - 1 := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.mul_mod_right, pow_zero,
            Nat.sub_self]
        rw [ht]
        exact dvd_trans hdvd1 hdvd2
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (hgcd_eq ▸ Nat.dvd_gcd hdvd_k hdvd_m)
      omega
    have hunif_full : cDiffUniformity K c F = Q + 1 := by
      rw [cDiffUniformity_pow_of_ne_one hc1 (Nat.succ_pos _), hK,
        gcd_pow_add_one_pow_sub_one hp hk hm, ite_eq_right hp2, ite_eq_right hv_gt]
      change max nontrivUnif (p ^ Nat.gcd k m + 1) = Q + 1
      rw [hunif2, Nat.gcd_comm k m]
      change max 2 (Q + 1) = Q + 1
      omega
    have hhf0_pos : 0 < (p ^ m - p ^ (m / 2)) / 2 := by
      have hQ2_ge : 3 * Q ≤ Q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Q hQ3
      have hle : 6 ≤ Q ^ 2 - Q := by omega
      rw [← hQ2_eq, ← hQ_eq]; omega
    have hspec : cDiffSpectrum K c F 1 = {(p ^ m - p ^ (m / 2)) / 2, p ^ (m / 2)} := by
      ext w
      rw [mem_cDiffSpectrum_iff, hunif_full]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl, hw⟩
        by_cases hi2 : i ≤ 2
        · interval_cases i
          · exact Or.inl hf0
          · exact Or.inr hf1
          · exact Or.inl hf2
        · exfalso
          have h0 : cDiffFreq K c F 1 i = 0 := by
            rw [hfreq_ne2 i (by omega), FiniteField.bluherParameterCount_eq_zero_iff]
            intro B hB0 hBi
            have hmem := FiniteField.bluherRootCount_mem_of_ne_zero hp hm hk hK hB0
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
            rcases hmem with h0 | h1 | h2 | htop
            · omega
            · omega
            · omega
            · have heq_top : i = Q + 1 := hBi.symm.trans htop
              rw [heq_top] at hBi
              have htop0 :=
                (FiniteField.bluherParameterCount_top_eq_zero_iff hp hm hk hK hh_gt1).mpr hh2
              rw [FiniteField.bluherParameterCount_eq_zero_iff] at htop0
              exact htop0 B hB0 hBi
          omega
      · rintro (rfl | rfl)
        · exact ⟨0, Nat.zero_le _, hf0.symm, hhf0_pos⟩
        · exact ⟨1, by omega, hf1.symm, pow_pos hp.pos _⟩
    exact ⟨hunif2, hf0, hf1, hf2, hspec⟩

/-- **Theorem 22, Part 2 under $1 \le k < m$ (`arXiv:2104.12942v1`, Section 4)**:
When $1 \le k < m$ and $c \notin \mathbb{F}_{p^{\gcd(m, k)}}$, the non-trivial $c$-differential
uniformity $\max_{b \in K} {}_c\Delta_F(1, b)$ of $F(x) = x^{p^k + 1}$ equals $2$ with $a = 1$
spectrum $\{(p^m - p^{m/2})/2, p^{m/2}\}$ if and only if $m$ is even and $k = m / 2$. -/
theorem oddChar_pow_add_one_nontriv_apcn_of_lt
    {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hk : 1 ≤ k) (hkm : k < m)
    {K : Type*} [Field K] [Fintype K] (hK : Nat.card K = p ^ m)
    (c : K) (hc_sub : c ^ (p ^ Nat.gcd m k) ≠ c) :
    let F : K → K := fun x ↦ x ^ (p ^ k + 1)
    let nontrivUnif := Finset.sup Finset.univ fun b : K ↦ cDiffCount K c F 1 b
    (nontrivUnif = 2 ∧
      cDiffFreq K c F 1 0 = (p ^ m - p ^ (m / 2)) / 2 ∧
      cDiffFreq K c F 1 1 = p ^ (m / 2) ∧
      cDiffFreq K c F 1 2 = (p ^ m - p ^ (m / 2)) / 2 ∧
      cDiffSpectrum K c F 1 = {(p ^ m - p ^ (m / 2)) / 2, p ^ (m / 2)}) ↔
      Even m ∧ k = m / 2 := by
  refine (oddChar_pow_add_one_nontriv_apcn_of_notMem_subfield hp hp2 hm (by omega : 0 < k) hK c
    hc_sub).trans ?_
  refine and_congr_right fun hev ↦ ?_
  obtain ⟨t, ht⟩ := hev
  have hm2 : m / 2 = t := by omega
  rw [hm2]
  constructor
  · intro hgcd
    obtain ⟨q, hq⟩ : t ∣ k := hgcd ▸ Nat.gcd_dvd_right m k
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · omega
    · have hq1 : q = 1 := by
        by_contra hne1
        have hq2 : 2 ≤ q := by omega
        have hk_ge : t * 2 ≤ k := by rw [hq]; exact Nat.mul_le_mul_left t hq2
        omega
      rw [hq, hq1, mul_one]
  · intro hk_eq
    rw [hk_eq, ht, show t + t = t * 2 by ring]
    exact Nat.gcd_eq_right (dvd_mul_right t 2)

end NonSubfieldCase

/-!
### 4. Remark for $k = 0$: Squaring $F(x) = x^2$
-/

section SquaringRemark

/-- **Section 4 Remark ($k = 0$, `arXiv:2104.12942v1`)**:
For any finite field $K$ of cardinality $p^m$ ($p$ odd prime, $m > 0$) and any $c \neq 1$, the
squaring function $F(x) = x^2$ is $c$-$\mathrm{APcN}$ with $a = 1$ differential spectrum
$\mathbb{S} = \{\omega_0 = (p^m - 1)/2,\, \omega_1 = 1,\, \omega_2 = (p^m - 1)/2\}$. -/
theorem oddChar_sq_isAPcN
    {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (c : K) (hc1 : c ≠ 1) :
    let F : K → K := fun x ↦ x ^ 2
    IsAPcN K c F ∧
      cDiffFreq K c F 1 0 = (p ^ m - 1) / 2 ∧
      cDiffFreq K c F 1 1 = 1 ∧
      cDiffFreq K c F 1 2 = (p ^ m - 1) / 2 ∧
      cDiffSpectrum K c F 1 = {(p ^ m - 1) / 2, 1} := by
  have hd_gcd : Nat.gcd 2 (Nat.card K - 1) = 2 := by
    rw [hK]
    exact Nat.gcd_eq_left (even_iff_two_dvd.mp (odd_pow_sub_one_even hp hp2 hm))
  refine spectrum_of_two_values hp hp2 hm hK hc1 (by decide : 0 < 2) hd_gcd fun b ↦ ?_
  have hred := cDiffCount_pow_add_one_eq_card hp hm hK 0 hc1 b
  dsimp only at hred ⊢
  simpa using hred

end SquaringRemark

end Papers.arxiv_2104_12942
