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
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.FieldTheory.Finite.PowerGcd
import Papers.arxiv_2104_12942.EvenChar
import Papers.arxiv_2104_12942.OddCharHalfPow
import Papers.arxiv_2104_12942.OddCharHelpers
import Papers.arxiv_2104_12942.OddCharSystems
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Classification of $(-1)$-$\mathrm{PcN}$ Power Functions when $p^m \equiv 3 \pmod{4}$

This module formalizes Section 4 of Wang and Zheng (`arXiv:2104.12942v1`):

- `oddChar_three_mod_four_isPcN_iff`: when $p^m \equiv 3 \pmod{4}$ and
  $d(p^k + 1) \equiv 2 \pmod{p^m - 1}$, $F(x) = x^d$ is $(-1)$-$\mathrm{PcN}$ over
  $\mathbb{F}_{p^m}$ if and only if $d$ is odd.
- `oddChar_three_mod_four_examples`: explicit instances $(p, m, d) \in \{(3, 5, 61),
  (7, 3, 43), (11, 3, 111)\}$ with $k = 1$.

## Main declarations

- `oddChar_three_mod_four_isPcN_iff`, `oddChar_three_mod_four_examples`

## Source correspondence

- `main.tex` (Section 4, Theorem 16 & Example 17).

## Formalization Notes

None in this module (see `Papers/arxiv_2104_12942/Errata.lean` for paper-level errata items).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

/-!
### 1. Case $p^m \equiv 3 \pmod{4}$
-/

section ThreeModFour

private lemma coprime_of_mul_modEq_two_of_odd {d a M : ℕ} (hd : Odd d) (hM : Even M)
    (hcong : d * a ≡ 2 [MOD M]) :
    Nat.Coprime d M := by
  have hg : Nat.gcd (d * a) M = Nat.gcd 2 M := hcong.gcd_eq
  have h2M : Nat.gcd 2 M = 2 := Nat.gcd_eq_left (even_iff_two_dvd.mp hM)
  rw [h2M] at hg
  have hd_dvd2 : Nat.gcd d M ∣ 2 := by
    rw [← hg]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) a) (Nat.gcd_dvd_right d M)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd_dvd2 with h1 | h2
  · exact h1
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr (h2 ▸ Nat.gcd_dvd_left d M))

private lemma modEq_one_of_two_mul_modEq_two_of_odd_half {x r : ℕ} (hx : Odd x) (hr : Odd r)
    (h2 : 2 * x ≡ 2 * 1 [MOD 2 * r]) :
    x ≡ 1 [MOD 2 * r] := by
  have hhalf : x ≡ 1 [MOD r] := Nat.ModEq.mul_left_cancel' two_ne_zero h2
  rw [Nat.modEq_iff_dvd] at hhalf ⊢
  obtain ⟨k, hk⟩ := hhalf
  have hk_even : Even k := by
    rw [← Int.not_odd_iff_even]
    intro hk_odd
    rcases hr with ⟨s, rfl⟩
    rcases hk_odd with ⟨u, rfl⟩
    have hmul_odd : Odd (((2 * s + 1 : ℕ) : ℤ) * (2 * u + 1)) :=
      ⟨2 * (s : ℤ) * u + (s : ℤ) + u, by push_cast; ring⟩
    rcases hx with ⟨t, ht⟩
    have hev : Even ((1 : ℤ) - ((2 * t + 1 : ℕ) : ℤ)) := ⟨-(t : ℤ), by push_cast; omega⟩
    push_cast at hk
    rw [← ht, hk] at hev
    exact (Int.not_odd_iff_even.mpr hev) hmul_odd
  obtain ⟨u, rfl⟩ := hk_even
  refine ⟨u, ?_⟩
  push_cast at hk ⊢
  linear_combination hk

private lemma isSquare_neg_of_not_isSquare_of_modEq_three {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hm3 : p ^ m ≡ 3 [MOD 4]) {b : K} (hb0 : b ≠ 0) (hns : ¬ IsSquare b) :
    IsSquare (-b) := by
  have hns1 : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_modEq_three hp hp2 hm hK hm3
  have hdvd2 : 2 ∣ Nat.card K - 1 := by
    rw [hK]; rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t, by omega⟩
  have hdiv : Nat.card K / 2 = (Nat.card K - 1) / 2 := by
    rw [hK]; have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
  have hb_neg := TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
  have h1_neg := TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns1
  rw [hdiv] at hb_neg h1_neg
  obtain ⟨r, hr⟩ := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd2
    (neg_ne_zero.mpr hb0)).mpr (by rw [neg_eq_neg_one_mul, mul_pow, h1_neg, hb_neg]; ring)
  exact ⟨r, by rw [← sq, hr]⟩

private lemma square_rep_pow_add_one {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hk3 : p ^ k ≡ 3 [MOD 4]) (hm3 : p ^ m ≡ 3 [MOD 4]) (u : Kˣ) :
    ∃ α : Kˣ, u = α ^ (p ^ k + 1) ∨ u = -α ^ (p ^ k + 1) := by
  have hodd_q : Odd ((p ^ m - 1) / 2) := by
    have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    refine ⟨(p ^ m - 3) / 4, by omega⟩
  have hm_mul : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by
    have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
  have hcop_half : Nat.Coprime ((p ^ k + 1) / 2) ((p ^ m - 1) / 2) := by
    have hg := Nat.gcd_pow_add_one_pow_sub_one hp hk hm
    have hvk := padicValNat_two_eq_zero_of_modEq_three hp hp2 hk hk3
    have hvm := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
    simp only [hp2, ↓reduceIte, hvk, hvm, le_rfl] at hg
    have he_mul : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
    rw [← he_mul, hm_mul, Nat.gcd_mul_left] at hg
    rw [Nat.coprime_iff_gcd_eq_one]
    omega
  obtain ⟨r, -, hr⟩ := (exists_mul_modEq_one_iff_isCoprime hodd_q.pos).mpr hcop_half
  have h_of_sq : ∀ w : Kˣ, IsSquare (w : K) → ∃ α : Kˣ, w = α ^ (p ^ k + 1) := by
    intro w ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h0 ↦ w.ne_zero (by rw [hs, h0, mul_zero])
    let su : Kˣ := Units.mk0 s hs0
    have hsu2 : su ^ 2 = w := Units.ext (by simpa [su, sq] using hs.symm)
    refine ⟨su ^ r, ?_⟩
    rw [← pow_mul, ← pow_add_one_div_two_mul_two hp hp2, ← mul_assoc, mul_comm r 2,
      mul_assoc 2, pow_mul, hsu2]
    have hw_ord : w ^ ((p ^ m - 1) / 2) = 1 := by
      rw [← hsu2, ← pow_mul, ← hm_mul, ← hK]
      exact units_pow_natCard_sub_one_eq_one su
    have hmod : r * ((p ^ k + 1) / 2) ≡ 1 [MOD (p ^ m - 1) / 2] := by rwa [mul_comm]
    conv_lhs => rw [← pow_one w]
    rw [pow_eq_pow_iff_modEq]
    exact hmod.symm.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hw_ord)
  by_cases hsq : IsSquare (u : K)
  · obtain ⟨α, hα⟩ := h_of_sq u hsq
    exact ⟨α, Or.inl hα⟩
  · have hneg_sq : IsSquare ((-u : Kˣ) : K) :=
      isSquare_neg_of_not_isSquare_of_modEq_three hp hp2 hm hK hm3 u.ne_zero hsq
    obtain ⟨α, hα⟩ := h_of_sq (-u) hneg_sq
    exact ⟨α, Or.inr (neg_eq_iff_eq_neg.mp hα)⟩

private lemma card_four_injective_fiber_le {α β : Type*} [Finite β]
    (hcard : Nat.card β ≤ 4) (f : α → Fin 4 → β)
    (hinj : ∀ a₁ a₂ i₁ i₂, f a₁ i₁ = f a₂ i₂ → a₁ = a₂ ∧ i₁ = i₂) :
    ∀ a₁ a₂ : α, a₁ = a₂ := by
  intro a₁ a₂
  by_contra hne
  let g : Bool × Fin 4 → β := fun ⟨b, i⟩ ↦ if b then f a₁ i else f a₂ i
  have hg_inj : Function.Injective g := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
    cases b₁ <;> cases b₂
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
      obtain ⟨_, hi⟩ := hinj a₂ a₂ i₁ i₂ heq; simp [hi]
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
      obtain ⟨ha, _⟩ := hinj a₂ a₁ i₁ i₂ heq; exact False.elim (hne ha.symm)
    · simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
      obtain ⟨ha, _⟩ := hinj a₁ a₂ i₁ i₂ heq; exact False.elim (hne ha)
    · simp only [g, ↓reduceIte] at heq
      obtain ⟨_, hi⟩ := hinj a₁ a₁ i₁ i₂ heq; simp [hi]
  have hle := Nat.card_le_card_of_injective g hg_inj
  simp at hle
  omega

/-- For an odd prime $p$ and positive integers $m, k, d$ with $p^m \equiv 3 \pmod{4}$ and
$d(p^k + 1) \equiv 2 \pmod{p^m - 1}$, the power function $F(x) = x^d$ over a finite field $K$
of cardinality $p^m$ is $(-1)$-$\mathrm{PcN}$ if and only if $d$ is odd. -/
theorem oddChar_three_mod_four_isPcN_iff {p k m d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) (hd : 0 < d)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hm3 : p ^ m ≡ 3 [MOD 4]) (hcong : d * (p ^ k + 1) ≡ 2 [MOD p ^ m - 1]) :
    IsPcN K (-1) (fun x ↦ x ^ d) ↔ Odd d := by
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 hm hK
  have hm_even : Even (p ^ m - 1) := by
    rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨t, _⟩; exact ⟨t, by omega⟩
  constructor
  · intro hpcn
    rw [← Nat.not_even_iff_odd]
    intro hd_even
    rw [isPcN_iff_forall_existsUnique hc1] at hpcn
    obtain ⟨_, _, huniq⟩ := hpcn 1 1
    have h0 : cDeriv K (-1) (fun x ↦ x ^ d) 1 0 = 1 := by simp [cDeriv_apply, hd.ne']
    have hm1 : cDeriv K (-1) (fun x ↦ x ^ d) 1 (-1) = 1 := by
      simp only [cDeriv_apply, neg_add_cancel, zero_pow hd.ne', hd_even.neg_one_pow]; ring
    exact neg_ne_zero.mpr one_ne_zero ((huniq (-1) hm1).trans (huniq 0 h0).symm)
  · intro hd_odd
    have hcop_d : Nat.Coprime d (p ^ m - 1) := coprime_of_mul_modEq_two_of_odd hd_odd hm_even hcong
    rcases odd_pow_modEq_one_or_three hp hp2 (k := k) with hk1 | hk3
    · set e := (p ^ k + 1) / 2
      have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
      have he_odd : Odd e := odd_pow_add_one_div_two_of_modEq_one hp hp2 hk1
      have he_pos : 0 < e := he_odd.pos
      have hm_mul : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos; omega
      have hodd_half_m : Odd ((p ^ m - 1) / 2) := by
        have hm' : p ^ m % 4 = 3 := hm3; have : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
        refine ⟨(p ^ m - 3) / 4, by omega⟩
      have h2de : 2 * (d * e) ≡ 2 * 1 [MOD 2 * ((p ^ m - 1) / 2)] := by
        rw [← mul_assoc, mul_comm 2 d, mul_assoc d, he_mul, ← hm_mul, mul_one]; exact hcong
      have hde_inv : e * d ≡ 1 [MOD Nat.card K - 1] := by
        rw [hK, mul_comm, hm_mul]
        exact modEq_one_of_two_mul_modEq_two_of_odd_half (hd_odd.mul he_odd) hodd_half_m h2de
      have hvm : padicValNat 2 m = 0 := padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
      have hvk_pos : 0 < padicValNat 2 k := by
        by_contra h0
        have hk_odd : Odd k := by
          rw [← Nat.not_even_iff_odd]; rintro ⟨r, rfl⟩
          have h1 : 1 ≤ padicValNat 2 (r + r) := by
            rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega),
              pow_one]
            exact ⟨r, by ring⟩
          omega
        have hp3 : p % 4 = 3 := by
          have hm' : p ^ m % 4 = 3 := hm3
          have hpow : p ^ m % 4 = (p % 4) ^ m % 4 := Nat.pow_mod p m 4
          rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
          have hp13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hp13 with hp1 | hp3
          · rw [hp1, one_pow, Nat.one_mod] at hpow; omega
          · exact hp3
        have hk3' : p ^ k ≡ 3 [MOD 4] := by
          rcases hk_odd with ⟨r, rfl⟩
          have h1 : p ^ (2 * r) % 4 = 1 := pow_modEq_one_of_even hp hp2 ⟨r, by ring⟩
          change p ^ (2 * r + 1) % 4 = 3 % 4
          rw [pow_succ, Nat.mul_mod, h1, hp3]
        have : p ^ k % 4 = 1 := hk1; have : p ^ k % 4 = 3 := hk3'; omega
      have he_pcn : IsPcN K (-1) (fun x ↦ x ^ e) :=
        half_pow_add_one_isPcN_of_lt hp hp2 hk hm hK (by omega)
      have hiff := isPcN_pow_inv_iff_of_ne_zero (c := (-1 : K)) (by simp) he_pos hd hde_inv
      have hce : ((-1 : K)⁻¹) ^ d = -1 := by rw [inv_neg, inv_one, hd_odd.neg_one_pow]
      rw [hce] at hiff
      exact hiff.mp he_pcn
    · have hcop_K : Nat.Coprime d (Nat.card K - 1) := by rwa [hK]
      refine isPcN_pow_of_ne_one_of_coprime_of_injective hc1 hd hcop_K fun x₁ x₂ hderiv ↦ ?_
      have h_inj_pow : Function.Injective (fun z : K ↦ z ^ d) := by
        intro a b hab
        dsimp only at hab
        have h1 : (a ^ d) ^ ((p ^ k + 1) / 2) = (b ^ d) ^ ((p ^ k + 1) / 2) := by rw [hab]
        rw [← pow_mul, ← pow_mul] at h1
        have he_mul : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
        have hmod : d * ((p ^ k + 1) / 2) * 2 ≡ 2 [MOD Nat.card K - 1] := by
          rw [mul_assoc, mul_comm _ 2, he_mul, hK]; exact hcong
        have h2 := pow_eq_pow_of_modEq (mul_pos (mul_pos hd (by omega)) zero_lt_two)
          zero_lt_two hmod a
        have h3 := pow_eq_pow_of_modEq (mul_pos (mul_pos hd (by omega)) zero_lt_two)
          zero_lt_two hmod b
        rw [pow_mul, h1, ← pow_mul] at h2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2.symm.trans h3) with rfl | hneg
        · rfl
        · have hab' : (-b) ^ d = b ^ d := hneg ▸ hab
          rw [hd_odd.neg_pow] at hab'
          have : (2 : K) * b ^ d = 0 := by linear_combination -hab'
          have hb0 : b = 0 := by
            by_contra hb_ne
            exact pow_ne_zero d hb_ne ((mul_eq_zero.mp this).resolve_left h2K)
          subst hb0; simpa using hneg
      have h_unit_pow_d : ∀ α : Kˣ, (α ^ (p ^ k + 1)) ^ d = α ^ 2 := fun α ↦ by
        rw [← pow_mul, mul_comm, pow_eq_pow_iff_modEq]
        have hord : orderOf α ∣ Nat.card K - 1 := by
          rw [orderOf_dvd_iff_pow_eq_one]; exact units_pow_natCard_sub_one_eq_one α
        rw [hK] at hord
        exact hcong.of_dvd hord
      have hev_pk : Even (p ^ k + 1) := by
        have hk' : p ^ k % 4 = 3 := hk3; exact ⟨(p ^ k + 1) / 2, by omega⟩
      have hev_half_pk : Even ((p ^ k + 1) / 2) :=
        even_pow_add_one_div_two_of_modEq_three hp hp2 hk3
      suffices h_at_most_one : ∀ (b : K) (y₁ y₂ : K),
          y₁ ^ d + (y₁ + 1) ^ d = b → y₂ ^ d + (y₂ + 1) ^ d = b → y₁ = y₂ by
        apply h_at_most_one (x₂ ^ d + (x₂ + 1) ^ d) x₁ x₂ _ rfl
        simp only [cDeriv_apply, neg_mul, one_mul, sub_neg_eq_add, add_comm] at hderiv
        exact hderiv
      intro b
      suffices h_sq_or_zero : ∀ (b₀ : K), (b₀ = 0 ∨ IsSquare b₀) →
          ∀ y₁ y₂ : K, y₁ ^ d + (y₁ + 1) ^ d = b₀ → y₂ ^ d + (y₂ + 1) ^ d = b₀ → y₁ = y₂ by
        intro y₁ y₂ hy₁ hy₂
        rcases eq_or_ne b 0 with rfl | hb0
        · exact h_sq_or_zero 0 (Or.inl rfl) y₁ y₂ hy₁ hy₂
        · by_cases hsq : IsSquare b
          · exact h_sq_or_zero b (Or.inr hsq) y₁ y₂ hy₁ hy₂
          · have hneg_sq := isSquare_neg_of_not_isSquare_of_modEq_three hp hp2 hm hK hm3 hb0 hsq
            have hflip : ∀ y : K, y ^ d + (y + 1) ^ d = b →
                (-1 - y) ^ d + ((-1 - y) + 1) ^ d = -b := by
              intro y hy
              have h1 : (-1 - y) ^ d = -((y + 1) ^ d) := by
                rw [show -1 - y = -(y + 1) by ring, hd_odd.neg_pow]
              have h2 : (-1 - y + 1) ^ d = -(y ^ d) := by
                rw [show -1 - y + 1 = -y by ring, hd_odd.neg_pow]
              rw [h1, h2]; linear_combination -hy
            have h12 := h_sq_or_zero (-b) (Or.inr hneg_sq) (-1 - y₁) (-1 - y₂)
              (hflip y₁ hy₁) (hflip y₂ hy₂)
            linear_combination -h12
      intro b₀ hb₀ y₁ y₂ hy₁ hy₂
      rcases hb₀ with rfl | ⟨r, hr⟩
      · have h_solve0 : ∀ y : K, y ^ d + (y + 1) ^ d = 0 → y + 1 = -y := by
          intro y hy
          apply h_inj_pow
          dsimp only
          rw [hd_odd.neg_pow]
          linear_combination hy
        have h1 := h_solve0 y₁ hy₁
        have h2 := h_solve0 y₂ hy₂
        apply mul_left_cancel₀ h2K
        linear_combination h1 - h2
      · rcases eq_or_ne r 0 with rfl | hr0
        · have h0 : b₀ = 0 := by rw [hr, mul_zero]
          subst h0
          have h1 : y₁ + 1 = -y₁ := h_inj_pow (by
            dsimp only; rw [hd_odd.neg_pow]; linear_combination hy₁)
          have h2 : y₂ + 1 = -y₂ := h_inj_pow (by
            dsimp only; rw [hd_odd.neg_pow]; linear_combination hy₂)
          apply mul_left_cancel₀ h2K
          linear_combination h1 - h2
        · let ru : Kˣ := Units.mk0 r hr0
          have hru2 : (ru : K) ^ 2 = b₀ := by simpa [ru, sq] using hr.symm
          let b' : K := ((ru⁻¹ : Kˣ) : K) ^ 2
          have hb'_half : b' ^ ((p ^ k + 1) / 2) = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) := by
            dsimp only [b']; rw [← pow_mul, pow_add_one_div_two_mul_two hp hp2]
          have h_classify : ∀ y : K, y ≠ 0 → y ≠ -1 → y ^ d + (y + 1) ^ d = b₀ →
              ∃ (tag : Fin 4) (f : Fin 4 → Kˣ × Kˣ),
                (∀ i : Fin 4, match tag with
                  | 0 => SystemI p k b' (f i)
                  | 1 => SystemII p k b' (f i)
                  | 2 => SystemIII p k b' (f i)
                  | 3 => SystemIV p k b' (f i)) ∧
                (∀ i : Fin 4, (y = ((ru * (f i).1 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    y = -((ru * (f i).1 : Kˣ) : K) ^ (p ^ k + 1)) ∧
                  (y + 1 = ((ru * (f i).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    y + 1 = -((ru * (f i).2 : Kˣ) : K) ^ (p ^ k + 1))) ∧
                Function.Injective f := by
            intro y hy0 hym1 hy
            have hy1_0 : y + 1 ≠ 0 := fun h0 ↦ hym1 (by linear_combination h0)
            let uy : Kˣ := Units.mk0 y hy0
            let vy : Kˣ := Units.mk0 (y + 1) hy1_0
            obtain ⟨α₀, hα₀⟩ := square_rep_pow_add_one hp hp2 hk hm hK hk3 hm3 uy
            obtain ⟨β₀, hβ₀⟩ := square_rep_pow_add_one hp hp2 hk hm hK hk3 hm3 vy
            let α₁ : Kˣ := ru⁻¹ * α₀
            let β₁ : Kˣ := ru⁻¹ * β₀
            have hα₀_d : (α₀ ^ (p ^ k + 1) : Kˣ) ^ d = α₀ ^ 2 := h_unit_pow_d α₀
            have hβ₀_d : (β₀ ^ (p ^ k + 1) : Kˣ) ^ d = β₀ ^ 2 := h_unit_pow_d β₀
            have hinv_r : (ru : K) * ((ru⁻¹ : Kˣ) : K) = 1 := Units.mul_inv ru
            let sgn : Fin 4 → Kˣ × Kˣ := fun i ↦ match i with
              | 0 => (α₁, β₁)
              | 1 => (-α₁, β₁)
              | 2 => (α₁, -β₁)
              | 3 => (-α₁, -β₁)
            have hneg_u_ne : ∀ u : Kˣ, u ≠ -u ∧ -u ≠ u := fun u ↦ by
              have hne : u ≠ -u := fun h ↦ by
                have hv := congrArg Units.val h
                simp only [Units.val_neg] at hv
                have : (2 : K) * (u : K) = 0 := by linear_combination hv
                exact u.ne_zero ((mul_eq_zero.mp this).resolve_left h2K)
              exact ⟨hne, hne.symm⟩
            have hsgn_inj : Function.Injective sgn := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp only [sgn, Prod.mk.injEq] at hij ⊢
              all_goals first
                | exact False.elim ((hneg_u_ne α₁).1 hij.1)
                | exact False.elim ((hneg_u_ne α₁).2 hij.1)
                | exact False.elim ((hneg_u_ne β₁).1 hij.2)
                | exact False.elim ((hneg_u_ne β₁).2 hij.2)
            have hsgn_pow : ∀ i : Fin 4,
                ((sgn i).1 : K) ^ 2 = (α₁ : K) ^ 2 ∧ ((sgn i).2 : K) ^ 2 = (β₁ : K) ^ 2 ∧
                ((sgn i).1 : K) ^ (p ^ k + 1) = (α₁ : K) ^ (p ^ k + 1) ∧
                ((sgn i).2 : K) ^ (p ^ k + 1) = (β₁ : K) ^ (p ^ k + 1) := by
              intro i; fin_cases i <;> simp [sgn, hev_pk.neg_pow]
            have h_recover : ∀ i : Fin 4,
                (y = ((ru * (sgn i).1 : Kˣ) : K) ^ (p ^ k + 1) ∨
                  y = -((ru * (sgn i).1 : Kˣ) : K) ^ (p ^ k + 1)) ∧
                (y + 1 = ((ru * (sgn i).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                  y + 1 = -((ru * (sgn i).2 : Kˣ) : K) ^ (p ^ k + 1)) := by
              intro i
              obtain ⟨_, _, hp1, hp2'⟩ := hsgn_pow i
              have ha_eq : ((ru * (sgn i).1 : Kˣ) : K) ^ (p ^ k + 1) = (α₀ : K) ^ (p ^ k + 1) := by
                rw [Units.val_mul, mul_pow, hp1]
                dsimp only [α₁]; rw [Units.val_mul, mul_pow, ← mul_assoc, ← mul_pow, hinv_r,
                  one_pow, one_mul]
              have hb_eq : ((ru * (sgn i).2 : Kˣ) : K) ^ (p ^ k + 1) = (β₀ : K) ^ (p ^ k + 1) := by
                rw [Units.val_mul, mul_pow, hp2']
                dsimp only [β₁]; rw [Units.val_mul, mul_pow, ← mul_assoc, ← mul_pow, hinv_r,
                  one_pow, one_mul]
              rw [ha_eq, hb_eq]
              refine ⟨?_, ?_⟩
              · rcases hα₀ with h | h <;> [left; right] <;>
                  simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val h
              · rcases hβ₀ with h | h <;> [left; right] <;>
                  simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val h
            rcases hα₀ with ha_pos | ha_neg <;> rcases hβ₀ with hb_pos | hb_neg
            · refine ⟨0, sgn, fun i ↦ ?_, h_recover, hsgn_inj⟩
              obtain ⟨hs1, hs2, hp1, hp2'⟩ := hsgn_pow i
              refine ⟨?_, ?_⟩
              · rw [hs1, hs2]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_d : y ^ d = (α₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) ha_pos
                  rw [hα₀_d] at h1; simpa [uy] using congrArg Units.val h1
                have hy1_d : (y + 1) ^ d = (β₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) hb_pos
                  rw [hβ₀_d] at h1; simpa [vy] using congrArg Units.val h1
                have hsum : (α₀ : K) ^ 2 + (β₀ : K) ^ 2 = (ru : K) ^ 2 := by
                  rw [← hy_d, ← hy1_d, hy, hru2]
                calc ((ru⁻¹ : Kˣ) : K) ^ 2 * (α₀ : K) ^ 2 + ((ru⁻¹ : Kˣ) : K) ^ 2 * (β₀ : K) ^ 2
                    = ((ru⁻¹ : Kˣ) : K) ^ 2 * ((α₀ : K) ^ 2 + (β₀ : K) ^ 2) := by ring
                  _ = (((ru⁻¹ : Kˣ) : K) * (ru : K)) ^ 2 := by rw [hsum]; ring
                  _ = 1 := by rw [mul_comm, hinv_r, one_pow]
              · rw [hp1, hp2', hb'_half]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_v : y = (α₀ : K) ^ (p ^ k + 1) := by
                  simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val ha_pos
                have hy1_v : y + 1 = (β₀ : K) ^ (p ^ k + 1) := by
                  simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val hb_pos
                have hdiff : (α₀ : K) ^ (p ^ k + 1) - (β₀ : K) ^ (p ^ k + 1) = -1 := by
                  rw [← hy_v, ← hy1_v]; ring
                calc ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (α₀ : K) ^ (p ^ k + 1) -
                      ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (β₀ : K) ^ (p ^ k + 1)
                    = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) *
                        ((α₀ : K) ^ (p ^ k + 1) - (β₀ : K) ^ (p ^ k + 1)) := by ring
                  _ = -((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) := by rw [hdiff]; ring
            · refine ⟨1, sgn, fun i ↦ ?_, h_recover, hsgn_inj⟩
              obtain ⟨hs1, hs2, hp1, hp2'⟩ := hsgn_pow i
              refine ⟨?_, ?_⟩
              · rw [hs1, hs2]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_d : y ^ d = (α₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) ha_pos
                  rw [hα₀_d] at h1; simpa [uy] using congrArg Units.val h1
                have hy1_d : (y + 1) ^ d = -(β₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) hb_neg
                  rw [hd_odd.neg_pow, hβ₀_d] at h1; simpa [vy] using congrArg Units.val h1
                have hsum : (α₀ : K) ^ 2 - (β₀ : K) ^ 2 = (ru : K) ^ 2 := by
                  rw [hru2, ← hy, hy_d, hy1_d]; ring
                calc ((ru⁻¹ : Kˣ) : K) ^ 2 * (α₀ : K) ^ 2 - ((ru⁻¹ : Kˣ) : K) ^ 2 * (β₀ : K) ^ 2
                    = ((ru⁻¹ : Kˣ) : K) ^ 2 * ((α₀ : K) ^ 2 - (β₀ : K) ^ 2) := by ring
                  _ = (((ru⁻¹ : Kˣ) : K) * (ru : K)) ^ 2 := by rw [hsum]; ring
                  _ = 1 := by rw [mul_comm, hinv_r, one_pow]
              · rw [hp1, hp2', hb'_half]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_v : y = (α₀ : K) ^ (p ^ k + 1) := by
                  simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val ha_pos
                have hy1_v : y + 1 = -(β₀ : K) ^ (p ^ k + 1) := by
                  simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val hb_neg
                have hdiff : (α₀ : K) ^ (p ^ k + 1) + (β₀ : K) ^ (p ^ k + 1) = -1 := by
                  linear_combination hy_v.symm - hy1_v.symm
                calc ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (α₀ : K) ^ (p ^ k + 1) +
                      ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (β₀ : K) ^ (p ^ k + 1)
                    = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) *
                        ((α₀ : K) ^ (p ^ k + 1) + (β₀ : K) ^ (p ^ k + 1)) := by ring
                  _ = -((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) := by rw [hdiff]; ring
            · refine ⟨2, sgn, fun i ↦ ?_, h_recover, hsgn_inj⟩
              obtain ⟨hs1, hs2, hp1, hp2'⟩ := hsgn_pow i
              refine ⟨?_, ?_⟩
              · rw [hs1, hs2]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_d : y ^ d = -(α₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) ha_neg
                  rw [hd_odd.neg_pow, hα₀_d] at h1; simpa [uy] using congrArg Units.val h1
                have hy1_d : (y + 1) ^ d = (β₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) hb_pos
                  rw [hβ₀_d] at h1; simpa [vy] using congrArg Units.val h1
                have hsum : (α₀ : K) ^ 2 - (β₀ : K) ^ 2 = -(ru : K) ^ 2 := by
                  rw [hru2, ← hy, hy_d, hy1_d]; ring
                calc ((ru⁻¹ : Kˣ) : K) ^ 2 * (α₀ : K) ^ 2 - ((ru⁻¹ : Kˣ) : K) ^ 2 * (β₀ : K) ^ 2
                    = ((ru⁻¹ : Kˣ) : K) ^ 2 * ((α₀ : K) ^ 2 - (β₀ : K) ^ 2) := by ring
                  _ = -(((ru⁻¹ : Kˣ) : K) * (ru : K)) ^ 2 := by rw [hsum]; ring
                  _ = -1 := by rw [mul_comm, hinv_r, one_pow]
              · rw [hp1, hp2', hb'_half]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_v : y = -(α₀ : K) ^ (p ^ k + 1) := by
                  simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val ha_neg
                have hy1_v : y + 1 = (β₀ : K) ^ (p ^ k + 1) := by
                  simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val hb_pos
                have hdiff : (α₀ : K) ^ (p ^ k + 1) + (β₀ : K) ^ (p ^ k + 1) = 1 := by
                  linear_combination -hy_v.symm + hy1_v.symm
                calc ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (α₀ : K) ^ (p ^ k + 1) +
                      ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (β₀ : K) ^ (p ^ k + 1)
                    = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) *
                        ((α₀ : K) ^ (p ^ k + 1) + (β₀ : K) ^ (p ^ k + 1)) := by ring
                  _ = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) := by rw [hdiff, mul_one]
            · refine ⟨3, sgn, fun i ↦ ?_, h_recover, hsgn_inj⟩
              obtain ⟨hs1, hs2, hp1, hp2'⟩ := hsgn_pow i
              refine ⟨?_, ?_⟩
              · rw [hs1, hs2]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_d : y ^ d = -(α₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) ha_neg
                  rw [hd_odd.neg_pow, hα₀_d] at h1; simpa [uy] using congrArg Units.val h1
                have hy1_d : (y + 1) ^ d = -(β₀ : K) ^ 2 := by
                  have h1 := congrArg (fun u : Kˣ ↦ (u ^ d : Kˣ)) hb_neg
                  rw [hd_odd.neg_pow, hβ₀_d] at h1; simpa [vy] using congrArg Units.val h1
                have hsum : (α₀ : K) ^ 2 + (β₀ : K) ^ 2 = -(ru : K) ^ 2 := by
                  rw [hru2, ← hy, hy_d, hy1_d]; ring
                calc ((ru⁻¹ : Kˣ) : K) ^ 2 * (α₀ : K) ^ 2 + ((ru⁻¹ : Kˣ) : K) ^ 2 * (β₀ : K) ^ 2
                    = ((ru⁻¹ : Kˣ) : K) ^ 2 * ((α₀ : K) ^ 2 + (β₀ : K) ^ 2) := by ring
                  _ = -(((ru⁻¹ : Kˣ) : K) * (ru : K)) ^ 2 := by rw [hsum]; ring
                  _ = -1 := by rw [mul_comm, hinv_r, one_pow]
              · rw [hp1, hp2', hb'_half]; dsimp only [α₁, β₁]
                rw [Units.val_mul, Units.val_mul, mul_pow, mul_pow]
                have hy_v : y = -(α₀ : K) ^ (p ^ k + 1) := by
                  simpa [uy, Units.val_pow_eq_pow_val] using congrArg Units.val ha_neg
                have hy1_v : y + 1 = -(β₀ : K) ^ (p ^ k + 1) := by
                  simpa [vy, Units.val_pow_eq_pow_val] using congrArg Units.val hb_neg
                have hdiff : (α₀ : K) ^ (p ^ k + 1) - (β₀ : K) ^ (p ^ k + 1) = 1 := by
                  linear_combination -hy_v.symm + hy1_v.symm
                calc ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (α₀ : K) ^ (p ^ k + 1) -
                      ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) * (β₀ : K) ^ (p ^ k + 1)
                    = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) *
                        ((α₀ : K) ^ (p ^ k + 1) - (β₀ : K) ^ (p ^ k + 1)) := by ring
                  _ = ((ru⁻¹ : Kˣ) : K) ^ (p ^ k + 1) := by rw [hdiff, mul_one]
          have h_no_other_pm_one : ∀ y : K, y ≠ 0 → y ≠ -1 → y ^ d + (y + 1) ^ d = b₀ →
              (b' = 1 ∨ b' = -1) → False := by
            intro y hy0 hym1 hy hb'_pm
            obtain ⟨tag, f, hf, _, _⟩ := h_classify y hy0 hym1 hy
            obtain ⟨h0_1, h0_2, h0_3, h0_4⟩ := systemSolCount_eq_zero_of_eq_pm_one
              hp hp2 hk hm hK hk3 hm3 hb'_pm
            fin_cases tag
            · let _ := Fintype.ofFinite { xy : Kˣ × Kˣ // SystemI p k b' xy }
              exact (Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans h0_1)).false
                ⟨f 0, hf 0⟩
            · let _ := Fintype.ofFinite { xy : Kˣ × Kˣ // SystemII p k b' xy }
              exact (Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans h0_2)).false
                ⟨f 0, hf 0⟩
            · let _ := Fintype.ofFinite { xy : Kˣ × Kˣ // SystemIII p k b' xy }
              exact (Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans h0_3)).false
                ⟨f 0, hf 0⟩
            · let _ := Fintype.ofFinite { xy : Kˣ × Kˣ // SystemIV p k b' xy }
              exact (Fintype.card_eq_zero_iff.mp (Nat.card_eq_fintype_card.symm.trans h0_4)).false
                ⟨f 0, hf 0⟩
          have h_b'_pm_iff : (b' = 1 ∨ b' = -1) ↔ (b₀ = 1 ∨ b₀ = -1) := by
            have hbb' : b₀ * b' = 1 := by
              rw [← hru2]; dsimp only [b']; rw [← mul_pow, Units.mul_inv, one_pow]
            constructor
            · rintro (h | h)
              · left; rw [h, mul_one] at hbb'; exact hbb'
              · right; rw [h, mul_neg, mul_one] at hbb'; linear_combination -hbb'
            · rintro (h | h)
              · left; rw [h, one_mul] at hbb'; exact hbb'
              · right; rw [h, neg_mul, one_mul] at hbb'; linear_combination -hbb'
          by_cases hb₀_pm : b₀ = 1 ∨ b₀ = -1
          · have hb'_pm := h_b'_pm_iff.mpr hb₀_pm
            have hy_mem : ∀ y : K, y ^ d + (y + 1) ^ d = b₀ → y = 0 ∨ y = -1 := by
              intro y hy
              by_cases hy0 : y = 0; · exact Or.inl hy0
              by_cases hym1 : y = -1; · exact Or.inr hym1
              exact False.elim (h_no_other_pm_one y hy0 hym1 hy hb'_pm)
            have h0_val : (0 : K) ^ d + ((0 : K) + 1) ^ d = 1 := by simp [hd.ne']
            have hm1_val : (-1 : K) ^ d + ((-1 : K) + 1) ^ d = -1 := by
              simp [hd.ne', hd_odd.neg_one_pow]
            rcases hy_mem y₁ hy₁ with rfl | rfl <;> rcases hy_mem y₂ hy₂ with rfl | rfl
            · rfl
            · exfalso; rw [h0_val] at hy₁; rw [hm1_val] at hy₂; exact hc1 (hy₂.trans hy₁.symm)
            · exfalso; rw [hm1_val] at hy₁; rw [h0_val] at hy₂; exact hc1 (hy₁.trans hy₂.symm)
            · rfl
          · have hy_ne : ∀ y : K, y ^ d + (y + 1) ^ d = b₀ → y ≠ 0 ∧ y ≠ -1 := by
              intro y hy
              refine ⟨?_, ?_⟩
              · rintro rfl; simp [hd.ne'] at hy; exact hb₀_pm (Or.inl hy.symm)
              · rintro rfl; simp [hd.ne', hd_odd.neg_one_pow] at hy; exact hb₀_pm (Or.inr hy.symm)
            obtain ⟨hy₁0, hy₁m1⟩ := hy_ne y₁ hy₁
            obtain ⟨hy₂0, hy₂m1⟩ := hy_ne y₂ hy₂
            obtain ⟨tag₁, f₁, hf₁, hrec₁, hinj₁⟩ := h_classify y₁ hy₁0 hy₁m1 hy₁
            obtain ⟨tag₂, f₂, hf₂, hrec₂, hinj₂⟩ := h_classify y₂ hy₂0 hy₂m1 hy₂
            obtain ⟨hm12, hm13, hm14, hm23, hm24, hm34⟩ :=
              systems_mutually_exclusive hp hp2 hk hm hK hk3 hm3 b'
            have htag_eq : tag₁ = tag₂ := by
              fin_cases tag₁ <;> fin_cases tag₂
              all_goals first
                | rfl
                | exact False.elim (hm12 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm13 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm14 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm12 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
                | exact False.elim (hm23 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm24 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm13 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
                | exact False.elim (hm23 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
                | exact False.elim (hm34 ⟨⟨f₁ 0, hf₁ 0⟩, ⟨f₂ 0, hf₂ 0⟩⟩)
                | exact False.elim (hm14 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
                | exact False.elim (hm24 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
                | exact False.elim (hm34 ⟨⟨f₂ 0, hf₂ 0⟩, ⟨f₁ 0, hf₁ 0⟩⟩)
            subst htag_eq
            have h_same_pair : ∀ (a₁ a₂ : K) (g₁ g₂ : Fin 4 → Kˣ × Kˣ)
                (hg₁ : ∀ i, (a₁ = ((ru * (g₁ i).1 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    a₁ = -((ru * (g₁ i).1 : Kˣ) : K) ^ (p ^ k + 1)) ∧
                  (a₁ + 1 = ((ru * (g₁ i).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    a₁ + 1 = -((ru * (g₁ i).2 : Kˣ) : K) ^ (p ^ k + 1)))
                (hg₂ : ∀ i, (a₂ = ((ru * (g₂ i).1 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    a₂ = -((ru * (g₂ i).1 : Kˣ) : K) ^ (p ^ k + 1)) ∧
                  (a₂ + 1 = ((ru * (g₂ i).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    a₂ + 1 = -((ru * (g₂ i).2 : Kˣ) : K) ^ (p ^ k + 1)))
                (i₁ i₂ : Fin 4), g₁ i₁ = g₂ i₂ → a₁ = a₂ := by
              intro a₁ a₂ g₁ g₂ hg₁ hg₂ i₁ i₂ heq
              obtain ⟨ha1, hb1⟩ := hg₁ i₁
              obtain ⟨ha2, hb2⟩ := hg₂ i₂
              rw [heq] at ha1 hb1
              have h_opp : ∀ (x y : K), x ≠ 0 → y = -x →
                  (x + 1 = ((ru * (g₂ i₂).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    x + 1 = -((ru * (g₂ i₂).2 : Kˣ) : K) ^ (p ^ k + 1)) →
                  (y + 1 = ((ru * (g₂ i₂).2 : Kˣ) : K) ^ (p ^ k + 1) ∨
                    y + 1 = -((ru * (g₂ i₂).2 : Kˣ) : K) ^ (p ^ k + 1)) →
                  False := by
                intro x y hx0 hyx hbx hby
                rcases hbx with hbx | hbx <;> rcases hby with hby | hby
                · have h2x : (2 : K) * x = 0 := by
                    have hsum : x + 1 = y + 1 := hbx.trans hby.symm
                    rw [hyx] at hsum; linear_combination hsum
                  exact hx0 ((mul_eq_zero.mp h2x).resolve_left h2K)
                · exact hc1 (by
                    have hsum : y + 1 = -(x + 1) := by rw [hbx, hby]
                    rw [hyx] at hsum; linear_combination -hsum)
                · exact hc1 (by
                    have hsum : y + 1 = -(x + 1) := by rw [hbx, hby]; ring
                    rw [hyx] at hsum; linear_combination -hsum)
                · have h2x : (2 : K) * x = 0 := by
                    have hsum : x + 1 = y + 1 := hbx.trans hby.symm
                    rw [hyx] at hsum; linear_combination hsum
                  exact hx0 ((mul_eq_zero.mp h2x).resolve_left h2K)
              have hu_ne : ((ru * (g₂ i₂).1 : Kˣ) : K) ^ (p ^ k + 1) ≠ 0 :=
                pow_ne_zero _ (Units.ne_zero _)
              rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
              · exact h1.trans h2.symm
              · exact False.elim (h_opp a₁ a₂ (h1 ▸ hu_ne) (by rw [h1, h2]) hb1 hb2)
              · exact False.elim (h_opp a₁ a₂ (h1 ▸ neg_ne_zero.mpr hu_ne)
                  (by rw [h1, h2]; ring) hb1 hb2)
              · exact h1.trans h2.symm
            have h_contradict_of_count : ∀ (P : Kˣ × Kˣ → Prop),
                (Nat.card { xy // P xy } = 0 ∨ Nat.card { xy // P xy } = 4) →
                (∀ i : Fin 4, P (f₁ i)) → (∀ i : Fin 4, P (f₂ i)) → y₁ = y₂ := by
              intro P hcount hp₁ hp₂
              by_contra hyne
              have hle : Nat.card { xy // P xy } ≤ 4 := by rcases hcount with h0 | h4 <;> omega
              have h12 := card_four_injective_fiber_le (α := Bool) hle
                (fun b i ↦ if b then ⟨f₁ i, hp₁ i⟩ else ⟨f₂ i, hp₂ i⟩)
                (fun b₁ b₂ i₁ i₂ heq ↦ by
                  cases b₁ <;> cases b₂
                  · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at heq
                    exact ⟨rfl, hinj₂ heq⟩
                  · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at heq
                    exact False.elim (hyne (h_same_pair y₂ y₁ f₂ f₁ hrec₂ hrec₁ i₁ i₂ heq).symm)
                  · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at heq
                    exact False.elim (hyne (h_same_pair y₁ y₂ f₁ f₂ hrec₁ hrec₂ i₁ i₂ heq))
                  · simp only [↓reduceIte, Subtype.mk.injEq] at heq
                    exact ⟨rfl, hinj₁ heq⟩)
                true false
              simp at h12
            fin_cases tag₁
            · exact h_contradict_of_count _
                (systemISolCount_eq_zero_or_four hp hp2 hk hm hK hk3 hm3 b') hf₁ hf₂
            · exact h_contradict_of_count _
                (systemIISolCount_eq_zero_or_four hp hp2 hk hm hK hk3 hm3 b') hf₁ hf₂
            · exact h_contradict_of_count _
                (systemIIISolCount_eq_zero_or_four hp hp2 hk hm hK hk3 hm3 b') hf₁ hf₂
            · exact h_contradict_of_count _
                (systemIVSolCount_eq_zero_or_four hp hp2 hk hm hK hk3 hm3 b') hf₁ hf₂

/-- Concrete instances of Theorem 16 for $c = -1$ and $k = 1$:
$(p, m, d) \in \{(3, 5, 61), (7, 3, 43), (11, 3, 111)\}$. -/
theorem oddChar_three_mod_four_examples :
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 3 ^ 5 →
      IsPcN K (-1) (fun x ↦ x ^ 61)) ∧
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 7 ^ 3 →
      IsPcN K (-1) (fun x ↦ x ^ 43)) ∧
    (∀ {K : Type*} [Field K] [Finite K], Nat.card K = 11 ^ 3 →
      IsPcN K (-1) (fun x ↦ x ^ 111)) :=
  ⟨fun hK ↦ (oddChar_three_mod_four_isPcN_iff (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK (by decide) (by decide)).mpr (by decide),
   fun hK ↦ (oddChar_three_mod_four_isPcN_iff (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK (by decide) (by decide)).mpr (by decide),
   fun hK ↦ (oddChar_three_mod_four_isPcN_iff (k := 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) hK (by decide) (by decide)).mpr (by decide)⟩

end ThreeModFour


end Papers.arxiv_2104_12942
