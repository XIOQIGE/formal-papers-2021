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
public import Mathlib.Data.Nat.PadicValNat

import PaperLib.FieldTheory.Finite.PowerGcd
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Papers.arxiv_2104_12942.OddCharHelpers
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
- `half_pow_add_one_cDiffUniformity_eq_of_le`: for $0 < k < m$ and $v_2(k) \le v_2(m)$
  (covering both $v_2(k) < v_2(m)$ and the boundary case $v_2(k) = v_2(m)$),
  ${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1)/2$.
- `half_pow_add_one_lemma3`: full 1-to-1 repaired statement of Section 2, Lemma 3 for
  $1 \le k < m$ and $m \ge 3$.

## Main declarations

- `half_pow_add_one_isPcN_of_lt`
- `half_pow_add_one_isPcN_iff`
- `half_pow_add_one_cDiffUniformity_ge_of_gt`
- `half_pow_add_one_cDiffUniformity_eq_of_gt`
- `half_pow_add_one_cDiffUniformity_eq_of_le`
- `half_pow_add_one_lemma3`

## Source correspondence

- `main.tex` (Section 2, Lemma 3).

## Formalization Notes

- Section 2, Lemma 3 (`main.tex:268-270`) misstates the $(-1)$-$\mathrm{PcN}$ condition as
  $v_2(m) \le v_2(k) + 1$; the true criterion is $v_2(m) < v_2(k)$ (`half_pow_add_one_isPcN_iff`),
  and in the complementary regime $v_2(k) \le v_2(m)$ (with $1 \le k < m$) one has
  ${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1) / 2$ (`half_pow_add_one_cDiffUniformity_eq_of_le`,
  `half_pow_add_one_lemma3`). See also `Papers/arxiv_2104_12942/Errata.lean`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2104_12942

/-!
### 1. Half-power monomials $x^{(p^k + 1)/2}$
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

private lemma quadExt_props {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) {ω : K} (hω : ¬ IsSquare ω)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X]))] :
    Nat.card (QuadExt ω) = p ^ (m * 2) ∧ Finite (QuadExt ω) ∧ CharP (QuadExt ω) p ∧
      (2 : QuadExt ω) ≠ 0 ∧ (-1 : QuadExt ω) ≠ 1 := by
  have hcardE : Nat.card (QuadExt ω) = p ^ (m * 2) := by rw [quadExt_natCard hω, hK, ← pow_mul]
  have hfin : Finite (QuadExt ω) :=
    Nat.finite_of_card_ne_zero (by rw [hcardE]; exact pow_ne_zero _ hp.ne_zero)
  have hrcE : ringChar (QuadExt ω) = p := ringChar_eq_of_natCard_eq_pow hp (by omega) hcardE
  have hcp : CharP (QuadExt ω) p := by
    have hc : CharP (QuadExt ω) (ringChar (QuadExt ω)) := inferInstance
    rwa [hrcE] at hc
  have h2E : (2 : QuadExt ω) ≠ 0 := two_ne_zero_of_odd_prime hp hp2 (by omega) hcardE
  have hm1 : (-1 : QuadExt ω) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 (by omega) hcardE
  exact ⟨hcardE, hfin, hcp, h2E, hm1⟩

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
  obtain ⟨_, _, _, h2E, _⟩ := quadExt_props hp hp2 hm hK hω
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
  obtain ⟨_, _, _, h2E, _⟩ := quadExt_props hp hp2 hm hK hω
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

/-- **Sharp $(-1)$-$\mathrm{PcN}$ characterization for $F(x) = x^{(p^k + 1)/2}$ (repaired
Section 2, Lemma 3, `arXiv:2104.12942v1`)**:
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

private lemma exists_odd_mul_pow_add_one {p a d : ℕ} (hp : Odd p) (hdvd : d ∣ a)
    (hq : Odd (a / d)) :
    ∃ q : ℕ, p ^ a + 1 = (p ^ d + 1) * q ∧ Odd q := by
  obtain ⟨r, hr⟩ := hq
  have ha : a = d * (2 * r + 1) := by rw [← hr, Nat.mul_div_cancel' hdvd]
  rw [ha, pow_mul]
  set x := p ^ d
  have hx_odd : Odd x := hp.pow
  have hx_pos : 1 ≤ x := hx_odd.pos
  clear hr ha
  induction r with
  | zero => exact ⟨1, by ring, odd_one⟩
  | succ n ih =>
    obtain ⟨q, hq_eq, hq_odd⟩ := ih
    have hq_pos : 1 ≤ q := hq_odd.pos
    have hge : x - 1 ≤ x ^ 2 * q := by
      have h1 : x ≤ x ^ 2 := by nlinarith
      have h2 : x ^ 2 ≤ x ^ 2 * q := Nat.le_mul_of_pos_right _ hq_pos
      omega
    refine ⟨x ^ 2 * q - (x - 1), ?_, ?_⟩
    · zify [hx_pos, hge]
      have hq_z : (x : ℤ) ^ (2 * n + 1) + 1 = ((x : ℤ) + 1) * (q : ℤ) := by exact_mod_cast hq_eq
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, pow_add,
        show (x : ℤ) ^ (2 * n + 1) = ((x : ℤ) + 1) * (q : ℤ) - 1 by linear_combination hq_z]
      ring
    · obtain ⟨u, hu⟩ := hx_odd
      obtain ⟨v, hv⟩ := hq_odd
      refine ⟨(2 * u + 1) ^ 2 * v + 2 * u ^ 2 + u, ?_⟩
      zify [hx_pos, hge]
      have hu_z : (x : ℤ) = 2 * u + 1 := by exact_mod_cast hu
      have hv_z : (q : ℤ) = 2 * v + 1 := by exact_mod_cast hv
      rw [hu_z, hv_z]
      ring

private lemma gcd_pow_add_one_two_mul_pow_add_one_dvd {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (_hm : 0 < m) (hle : padicValNat 2 k ≤ padicValNat 2 m) :
    Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣ p ^ Nat.gcd k m + 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp.one_lt.le
  set g := Nat.gcd k m
  have hq_odd : Odd (k / g) := odd_div_gcd_of_padicValNat_le hk hle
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
  obtain ⟨q, hq_eq, hq_odd'⟩ := exists_odd_mul_pow_add_one hp_odd (Nat.gcd_dvd_left k m) hq_odd
  have hG_q : G ∣ (p ^ g + 1) * q := hq_eq ▸ Nat.gcd_dvd_left _ _
  have hgcd_dvd : G ∣ (p ^ g + 1) * Nat.gcd q 8 := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hG_q (by rw [mul_comm]; exact hG_8)
  have hcop : Nat.Coprime q 8 :=
    (Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hq_odd')))).symm
  rwa [hcop, mul_one] at hgcd_dvd

private lemma half_pow_add_one_cDiffUniformity_le_of_le {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hle : padicValNat 2 k ≤ padicValNat 2 m) :
    cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) ≤ (p ^ Nat.gcd k m + 1) / 2 := by
  let _ : Fintype K := Fintype.ofFinite K
  set e := (p ^ k + 1) / 2
  set g := Nat.gcd k m
  set M := (p ^ g + 1) / 2
  have hc1 : (-1 : K) ≠ 1 := neg_one_ne_one_of_odd_prime hp hp2 hm hK
  have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have he_pos : 0 < e := by
    have : 2 ≤ p ^ k + 1 := by have := Nat.one_le_pow k p hp.pos; omega
    omega
  have hM_mul : 2 * M = p ^ g + 1 := pow_add_one_div_two_mul_two hp hp2
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left m hk
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow3 : 3 ≤ p ^ g := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ g := Nat.pow_le_pow_right hp.pos hg_pos
  have hM_ge2 : 2 ≤ M := by omega
  have hgcd_e_le : Nat.gcd e (Nat.card K - 1) ≤ M := by
    rw [hK, Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm]
    split_ifs
    · omega
    · omega
    · exact le_rfl
  have hgcd_sub_dvd : Nat.gcd (p ^ k + 1) (2 * (p ^ m - 1)) ∣ 2 * M := by
    rw [← he_mul, Nat.gcd_mul_left, Nat.gcd_pow_add_one_div_two_pow_sub_one hp hp2 hk hm]
    split_ifs with hv h4
    · have hq_odd := odd_div_gcd_of_padicValNat_le hk hle
      obtain ⟨q, hq_eq, hq_odd'⟩ :=
        exists_odd_mul_pow_add_one (hp.odd_of_ne_two hp2) (Nat.gcd_dvd_left k m) hq_odd
      have h4_pg : 4 ∣ (p ^ g + 1) * q := hq_eq ▸ h4
      have hcop4 : Nat.Coprime 4 q :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hq_odd')))
      rw [hM_mul]
      exact hcop4.dvd_of_dvd_mul_right h4_pg
    · rw [mul_one, hM_mul]
      rcases (hp.odd_of_ne_two hp2).pow (n := g) with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    · exact dvd_refl _
  rw [cDiffUniformity_pow_of_ne_one hc1 he_pos]
  refine max_le (Finset.sup_le fun b _ ↦ ?_) hgcd_e_le
  rw [cDiffCount_def]
  let Sol := { x : K // cDeriv K (-1) (fun z ↦ z ^ e) 1 x = b }
  by_cases hsol : IsEmpty Sol
  · change Nat.card Sol ≤ M; rw [Nat.card_of_isEmpty]; exact Nat.zero_le M
  rw [not_isEmpty_iff] at hsol
  obtain ⟨ω, hω⟩ := exists_not_isSquare_of_odd_prime hp hp2 hm hK
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  let E := QuadExt ω
  obtain ⟨_, _, _, h2E, hm1_ne1_E⟩ := quadExt_props hp hp2 hm hK hω
  have hgcd_add_dvd : Nat.gcd (p ^ k + 1) (2 * (p ^ m + 1)) ∣ 2 * M := by
    rw [hM_mul]; exact gcd_pow_add_one_two_mul_pow_add_one_dvd hp hp2 hk hm hle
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
            (fun hsub ↦ hdvd_common hgcd_sub_dvd
              (δ.2.1.trans (hν1.trans (one_pow _).symm)) hsub (one_pow _))
            (fun hadd ↦ hdvd_common hgcd_add_dvd
              (δ.2.1.trans (hν1.trans (one_pow _).symm)) hadd (one_pow _))
        · have hνm1 : ν₀ = -1 := Units.ext h
          have hk1 : p ^ k ≡ 1 [MOD 4] := by
            rcases odd_pow_modEq_one_or_three hp hp2 (k := m) with hm1 | hm3
            · have hnot4 : ¬ 4 ∣ p ^ k + 1 := by
                rintro ⟨r, hr⟩
                have hhalf_odd : Odd ((p ^ m + 1) / 2) :=
                  odd_pow_add_one_div_two_of_modEq_one hp hp2 hm1
                have h2_mul : 2 * (p ^ m + 1) * r = (p ^ k + 1) * ((p ^ m + 1) / 2) := by
                  conv_lhs => rw [← pow_add_one_div_two_mul_two hp hp2]
                  rw [hr]; ring
                have hpow1 : (δ₂.1 ^ (2 * (p ^ m + 1))) ^ r = 1 := by rw [hδ₂_add, one_pow]
                rw [← pow_mul, h2_mul, pow_mul, δ₂.2.1, hνm1, hhalf_odd.neg_one_pow] at hpow1
                exact hm1_ne1_E (congrArg Units.val hpow1)
              exact (odd_pow_modEq_one_or_three hp hp2 (k := k)).resolve_right
                (fun h3 ↦ hnot4 (by omega))
            · exfalso
              have hvm0 : padicValNat 2 m = 0 :=
                padicValNat_two_eq_zero_of_modEq_three hp hp2 hm hm3
              have hvk0 : padicValNat 2 k = 0 := by omega
              have hk_odd : Odd k := by
                rw [← Nat.not_even_iff_odd]; intro hk_ev
                have hle1 : 1 ≤ padicValNat 2 k := by
                  rw [Nat.padicValNat_def]
                  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hk.ne').mp
                    (by rw [pow_one]; exact even_iff_two_dvd.mp hk_ev)
                omega
              have hp3_mod : p % 4 = 3 := by
                rcases odd_pow_modEq_one_or_three hp hp2 (k := 1) with hp1 | hp3
                · simp only [pow_one] at hp1
                  have : p ^ m % 4 = 1 := by rw [Nat.pow_mod, hp1]; norm_num
                  omega
                · simpa only [pow_one] using hp3
              have hk3 : p ^ k % 4 = 3 := by
                obtain ⟨rk, rfl⟩ := hk_odd
                have h2m : p ^ 2 % 4 = 1 := by
                  rw [pow_two, Nat.mul_mod, hp3_mod]
                rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, h2m]
                simp [hp3_mod]
              obtain ⟨rk, hrk⟩ : 4 ∣ p ^ k + 1 := ⟨(p ^ k + 1) / 4, by omega⟩
              have hhalf_m_odd : Odd ((p ^ m - 1) / 2) := by
                rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨tm, htm⟩
                exact ⟨(p ^ m - 3) / 4, by omega⟩
              have h2_mul : 2 * (p ^ m - 1) * rk = (p ^ k + 1) * ((p ^ m - 1) / 2) := by
                have hsub_mul : 2 * ((p ^ m - 1) / 2) = p ^ m - 1 := by
                  rcases (hp.odd_of_ne_two hp2).pow (n := m) with ⟨tm, htm⟩; omega
                calc 2 * (p ^ m - 1) * rk
                    = 2 * (2 * ((p ^ m - 1) / 2)) * rk := by rw [hsub_mul]
                  _ = 4 * rk * ((p ^ m - 1) / 2) := by ring
                  _ = (p ^ k + 1) * ((p ^ m - 1) / 2) := by rw [hrk]
              have hpow1 : (δ₁.1 ^ (2 * (p ^ m - 1))) ^ rk = 1 := by rw [hδ₁_sub, one_pow]
              rw [← pow_mul, h2_mul, pow_mul, δ₁.2.1, hνm1, hhalf_m_odd.neg_one_pow] at hpow1
              exact hm1_ne1_E (congrArg Units.val hpow1)
          obtain ⟨δm, _, hδm_pk, hδm_sub, hδm_add⟩ := exists_quadExt_neg_one_root hp hp2 hK hk1 hω
          exact h_card_of_all_dvd δm fun δ ↦ δ.2.2.elim
            (fun hsub ↦
              hdvd_common hgcd_sub_dvd (δ.2.1.trans (hνm1.trans hδm_pk.symm)) hsub hδm_sub)
            (fun hadd ↦
              hdvd_common hgcd_add_dvd (δ.2.1.trans (hνm1.trans hδm_pk.symm)) hadd hδm_add)
      · push Not at hex_add
        exact h_card_of_all_dvd δ₁.1 fun δ ↦ hdvd_common hgcd_sub_dvd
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

/-- **Exact $(-1)$-differential uniformity when $v_2(k) < v_2(m)$ (Section 2, Lemma 3,
`arXiv:2104.12942v1`)**:
For an odd prime $p$ and positive integers $k, m$ with $v_2(k) < v_2(m)$, the half-power
monomial $F(x) = x^{(p^k + 1)/2}$ has exact $(-1)$-differential uniformity
${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1) / 2$ over any finite field $K$ of cardinality $p^m$. -/
theorem half_pow_add_one_cDiffUniformity_eq_of_gt {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hm : 0 < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hlt : padicValNat 2 k < padicValNat 2 m) :
    cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) = (p ^ Nat.gcd k m + 1) / 2 :=
  le_antisymm (half_pow_add_one_cDiffUniformity_le_of_le hp hp2 hk hm hK hlt.le)
    (half_pow_add_one_cDiffUniformity_ge_of_gt hp hp2 hk hm hK hlt).1

private lemma half_pow_add_one_cDiffUniformity_ge_of_eq {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hkm : k < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (heq : padicValNat 2 k = padicValNat 2 m) :
    (p ^ Nat.gcd k m + 1) / 2 ≤ cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hm : 0 < m := hk.trans hkm
  set g := Nat.gcd k m
  set e := (p ^ k + 1) / 2
  set M := (p ^ g + 1) / 2
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left m hk
  have he_mul : 2 * e = p ^ k + 1 := pow_add_one_div_two_mul_two hp hp2
  have hM_mul : 2 * M = p ^ g + 1 := pow_add_one_div_two_mul_two hp hp2
  have hq_odd : Odd (k / g) := odd_div_gcd_of_padicValNat_le hk heq.le
  have hr_odd : Odd (m / g) := by
    change Odd (m / Nat.gcd k m)
    rw [Nat.gcd_comm]
    exact odd_div_gcd_of_padicValNat_le hm (by rw [heq])
  have hm_ge_3g : 3 * g ≤ m := by
    have hgm : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
    have hgt1 : 1 < m / g := by
      by_contra hle1
      have h1 : m ≤ g := by nlinarith [Nat.zero_le g]
      have h2 : g ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_left k m)
      omega
    have hge3 : 3 ≤ m / g := by
      rcases hr_odd with ⟨t, ht⟩; omega
    nlinarith
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨qk, hqk_eq, _⟩ := exists_odd_mul_pow_add_one hp_odd (Nat.gcd_dvd_left k m) hq_odd
  obtain ⟨qm, hqm_eq, _⟩ := exists_odd_mul_pow_add_one hp_odd (Nat.gcd_dvd_right k m) hr_odd
  have hdvd_k : p ^ g + 1 ∣ p ^ k + 1 := ⟨qk, hqk_eq⟩
  have hdvd_m : p ^ g + 1 ∣ p ^ m + 1 := ⟨qm, hqm_eq⟩
  obtain ⟨ω, hω⟩ := exists_not_isSquare_of_odd_prime hp hp2 hm hK
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C ω : K[X])) :=
    ⟨irreducible_X_sq_sub_C hω⟩
  let E := QuadExt ω
  obtain ⟨hcardE, _, _, h2E, hm1_ne1_E⟩ := quadExt_props hp hp2 hm hK hω
  have : ExpChar E p := ExpChar.prime hp
  have h4E : (4 : E) ≠ 0 := by
    rw [show (4 : E) = 2 * 2 by ring]; exact mul_ne_zero h2E h2E
  have h2pow_pm : (2 : E) ^ (p ^ m) = 2 := by
    have h4 : (2 : E) ^ (p ^ m + 1) = 4 := two_pow_add_one_eq_four hp hp2
    rw [pow_succ] at h4
    apply mul_left_cancel₀ h2E
    linear_combination h4
  let _ : Fintype E := Fintype.ofFinite E
  have hcard_Eu : Nat.card Eˣ = (p ^ m - 1) * (p ^ m + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardE]
    zify [Nat.one_le_pow m p hp.pos, Nat.one_le_pow (m * 2) p hp.pos]
    rw [pow_mul]; ring
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_ζ : orderOf ζ = (p ^ m - 1) * (p ^ m + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, hcard_Eu]
  set δ₀ : Eˣ := ζ ^ (p ^ m - 1)
  have hord_δ₀ : orderOf δ₀ = p ^ m + 1 := by
    rw [orderOf_pow, hord_ζ, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' hp.one_lt))]
  set η : Eˣ := δ₀ ^ qm
  have hord_η : orderOf η = p ^ g + 1 := by
    rw [orderOf_pow, hord_δ₀, show p ^ m + 1 = (p ^ g + 1) * qm from hqm_eq,
      Nat.gcd_eq_right (dvd_mul_left qm _), Nat.mul_div_cancel _ (by
        have hpos : 0 < (p ^ g + 1) * qm := hqm_eq ▸ Nat.succ_pos _
        exact Nat.pos_of_mul_pos_left hpos)]
  have hη_pm : η ^ (p ^ m + 1) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hord_η]; exact hdvd_m
  have hη_pk : η ^ (p ^ k + 1) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hord_η]; exact hdvd_k
  have hδ₀_pm : δ₀ ^ (p ^ m + 1) = 1 := by
    rw [← hord_δ₀]; exact pow_orderOf_eq_one δ₀
  have hrange_eq : ∀ z : E, z ^ (p ^ m) = z → ∃ y : K, algebraMap K E y = z := by
    intro z hz
    let poly : E[X] := Polynomial.X ^ (p ^ m) - Polynomial.X
    have h1_lt : 1 < p ^ m := Nat.one_lt_pow hm.ne' hp.one_lt
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hcoef := congrArg (fun q : E[X] ↦ q.coeff (p ^ m)) h0
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hcoef
      rw [ite_eq_right h1_lt.ne] at hcoef
      exact one_ne_zero (sub_zero (1 : E) ▸ hcoef)
    have hpoly_deg : poly.natDegree ≤ p ^ m := by
      dsimp only [poly]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans h1_lt.le))
    let _ : Fintype K := Fintype.ofFinite K
    let img : Finset E := Finset.univ.image (algebraMap K E)
    have himg_sub : img ⊆ poly.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp only [poly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero, ← map_pow, ← hK, pow_natCard_eq_self_in_field]
    have himg_card : img.card = p ^ m := by
      rw [Finset.card_image_of_injective _ (algebraMap K E).injective, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hK]
    have hroots_card : poly.roots.toFinset.card ≤ p ^ m :=
      (Multiset.toFinset_card_le _).trans (poly.card_roots'.trans hpoly_deg)
    have hset_eq : img = poly.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hz_mem : z ∈ poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp only [poly, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]; exact hz
    rw [← hset_eq] at hz_mem
    rcases Finset.mem_image.mp hz_mem with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  let δOf : Fin M → Eˣ := fun j ↦ η ^ (j : ℕ) * δ₀
  let vOf : Fin M → E := fun j ↦ ((δOf j : E) + ((δOf j)⁻¹ : Eˣ)) / 2
  have hδOf_pm : ∀ j : Fin M, (δOf j) ^ (p ^ m + 1) = 1 := fun j ↦ by
    dsimp only [δOf]; rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hη_pm, one_pow,
      hδ₀_pm, mul_one]
  have hvOf_fix : ∀ j : Fin M, (vOf j) ^ (p ^ m) = vOf j := fun j ↦ by
    dsimp only [vOf]
    have hpm_u : δOf j ^ (p ^ m) = (δOf j)⁻¹ := by
      apply mul_right_cancel (b := δOf j)
      rw [← pow_succ, hδOf_pm j, inv_mul_cancel]
    have hpm1 : ((δOf j : E) ^ (p ^ m) : E) = (((δOf j)⁻¹ : Eˣ) : E) := by
      rw [← Units.val_pow_eq_pow_val, hpm_u]
    have hpm2 : (((δOf j)⁻¹ : Eˣ) : E) ^ (p ^ m) = (δOf j : E) := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, hpm_u, inv_inv]
    rw [div_pow, h2pow_pm, add_pow_expChar_pow, hpm1, hpm2, add_comm]
  let yOf : Fin M → K := fun j ↦ (hrange_eq (vOf j) (hvOf_fix j)).choose
  have hyOf_spec : ∀ j : Fin M, algebraMap K E (yOf j) = vOf j :=
    fun j ↦ (hrange_eq (vOf j) (hvOf_fix j)).choose_spec
  let xOf : Fin M → K := fun j ↦ yOf j ^ 2 - 1
  have hfrob := frobenius_pow_add_sub_helpers (p := p) (k := k) (E := E) hp
  have h2pow : (2 : E) ^ (p ^ k + 1) = 4 := two_pow_add_one_eq_four hp hp2
  have hcDeriv_const : ∀ j : Fin M,
      2 * algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 (xOf j)) =
        (δ₀ : E) ^ (p ^ k + 1) + ((δ₀⁻¹ : Eˣ) : E) ^ (p ^ k + 1) := by
    intro j
    let u : E := ((δOf j : E) - ((δOf j)⁻¹ : Eˣ)) / 2
    have hxv : algebraMap K E (xOf j + 1) = vOf j ^ 2 := by
      simp only [xOf, map_add, map_sub, map_pow, map_one, hyOf_spec]; ring
    have hxu : algebraMap K E (xOf j) = u ^ 2 := by
      simp only [xOf, map_sub, map_pow, map_one, hyOf_spec, vOf, u]
      have hinv : (δOf j : E) * (((δOf j)⁻¹ : Eˣ) : E) = 1 := Units.mul_inv (δOf j)
      field_simp [h2E]; linear_combination 4 * hinv
    have h1 : algebraMap K E (cDeriv K (-1) (fun z ↦ z ^ e) 1 (xOf j)) =
        vOf j ^ (p ^ k + 1) + u ^ (p ^ k + 1) := by
      simp only [cDeriv_apply, map_sub, map_mul, map_neg, map_one, map_pow]
      rw [← he_mul, pow_mul, pow_mul, hxv, hxu]; ring
    have h2 : vOf j ^ (p ^ k + 1) + u ^ (p ^ k + 1) =
        2 * ((δOf j : E) ^ (p ^ k + 1) + (((δOf j)⁻¹ : Eˣ) : E) ^ (p ^ k + 1)) / 4 := by
      dsimp only [vOf, u]
      rw [div_pow, div_pow, h2pow, ← add_div, (hfrob (δOf j : E) (((δOf j)⁻¹ : Eˣ) : E)).1]
    have hδ_pk : δOf j ^ (p ^ k + 1) = δ₀ ^ (p ^ k + 1) := by
      dsimp only [δOf]; rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hη_pk, one_pow,
        one_mul]
    have hδ_inv_pk : (δOf j)⁻¹ ^ (p ^ k + 1) = δ₀⁻¹ ^ (p ^ k + 1) := by
      rw [inv_pow, hδ_pk, ← inv_pow]
    have h3 : (δOf j : E) ^ (p ^ k + 1) + (((δOf j)⁻¹ : Eˣ) : E) ^ (p ^ k + 1) =
        (δ₀ : E) ^ (p ^ k + 1) + ((δ₀⁻¹ : Eˣ) : E) ^ (p ^ k + 1) := by
      simp only [← Units.val_pow_eq_pow_val, hδ_pk, hδ_inv_pk]
    rw [h1, h2, h3]; field_simp [h4E]; ring
  have hM_pos : 0 < M := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have : 3 ≤ p ^ g := calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ g := Nat.pow_le_pow_right hp.pos hg_pos
    omega
  set j₀ : Fin M := ⟨0, hM_pos⟩
  set b : K := cDeriv K (-1) (fun z ↦ z ^ e) 1 (xOf j₀)
  have hx_sol : ∀ j : Fin M, cDeriv K (-1) (fun z ↦ z ^ e) 1 (xOf j) = b := by
    intro j
    apply (algebraMap K E).injective
    apply mul_left_cancel₀ h2E
    rw [hcDeriv_const j, hcDeriv_const j₀]
  let φ : Fin M → { x : K // cDeriv K (-1) (fun z ↦ z ^ e) 1 x = b } :=
    fun j ↦ ⟨xOf j, hx_sol j⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hx_eq : xOf i = xOf j := congrArg Subtype.val hij
    have hv_sq : vOf i ^ 2 = vOf j ^ 2 := by
      have h1 : algebraMap K E (xOf i + 1) = algebraMap K E (xOf j + 1) := by rw [hx_eq]
      simp only [xOf, map_add, map_sub, map_pow, map_one, hyOf_spec] at h1
      linear_combination h1
    have hδ_cases : δOf i = δOf j ∨ δOf i = -δOf j ∨
        δOf i * δOf j = 1 ∨ δOf i * δOf j = -1 := by
      let A : E := (δOf i : E); let B : E := (δOf j : E)
      have hA0 : A ≠ 0 := (δOf i).ne_zero
      have hB0 : B ≠ 0 := (δOf j).ne_zero
      have hA_inv : (((δOf i)⁻¹ : Eˣ) : E) = A⁻¹ := Units.val_inv_eq_inv_val _
      have hB_inv : (((δOf j)⁻¹ : Eˣ) : E) = B⁻¹ := Units.val_inv_eq_inv_val _
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with hv_eq | hv_neg
      · have hAB : A + A⁻¹ = B + B⁻¹ := by
          dsimp only [vOf] at hv_eq; rw [hA_inv, hB_inv] at hv_eq
          change (A + A⁻¹) / 2 = (B + B⁻¹) / 2 at hv_eq
          apply mul_left_cancel₀ h2E
          calc (2 : E) * (A + A⁻¹) = (2 : E) * (2 * ((A + A⁻¹) / 2)) := by
                rw [mul_div_cancel₀ _ h2E]
            _ = (2 : E) * (2 * ((B + B⁻¹) / 2)) := by rw [hv_eq]
            _ = (2 : E) * (B + B⁻¹) := by rw [mul_div_cancel₀ _ h2E]
        have hfac : (A - B) * (A * B - 1) = 0 := by
          have hmul : (A * B) * ((A + A⁻¹) - (B + B⁻¹)) = (A - B) * (A * B - 1) := by
            field_simp [hA0, hB0]; ring
          rw [hAB, sub_self, mul_zero] at hmul; exact hmul.symm
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (Or.inl (Units.ext (sub_eq_zero.mp h2))))
      · have hAB : A + A⁻¹ = -(B + B⁻¹) := by
          dsimp only [vOf] at hv_neg; rw [hA_inv, hB_inv] at hv_neg
          change (A + A⁻¹) / 2 = -((B + B⁻¹) / 2) at hv_neg
          apply mul_left_cancel₀ h2E
          calc (2 : E) * (A + A⁻¹) = (2 : E) * (2 * ((A + A⁻¹) / 2)) := by
                rw [mul_div_cancel₀ _ h2E]
            _ = (2 : E) * (2 * (-((B + B⁻¹) / 2))) := by rw [hv_neg]
            _ = (2 : E) * -(B + B⁻¹) := by rw [mul_neg, mul_div_cancel₀ _ h2E]
        have hfac : (A + B) * (A * B + 1) = 0 := by
          have hmul : (A * B) * ((A + A⁻¹) + (B + B⁻¹)) = (A + B) * (A * B + 1) := by
            field_simp [hA0, hB0]; ring
          rw [hAB, neg_add_cancel, mul_zero] at hmul; exact hmul.symm
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inr (Or.inl (Units.ext (eq_neg_of_add_eq_zero_left h1)))
        · exact Or.inr (Or.inr (Or.inr (Units.ext (eq_neg_of_add_eq_zero_left h2))))
    have hnot_prod : ∀ {s : Eˣ}, s = 1 ∨ s = -1 → δOf i * δOf j = s → False := by
      intro s hs hprod
      have hpow2 : (δOf i * δOf j) ^ (p ^ g + 1) = 1 := by
        rw [hprod, ← hM_mul]; rcases hs with rfl | rfl
        · exact one_pow _
        · rw [(even_two_mul M).neg_pow, one_pow]
      have hδ₀_2 : δ₀ ^ (2 * (p ^ g + 1)) = 1 := by
        have h1 : (δOf i * δOf j) ^ (p ^ g + 1) =
            (η ^ (p ^ g + 1)) ^ ((i : ℕ) + (j : ℕ)) * δ₀ ^ (2 * (p ^ g + 1)) := by
          dsimp only [δOf]
          calc ((η ^ (i : ℕ) * δ₀) * (η ^ (j : ℕ) * δ₀)) ^ (p ^ g + 1)
              = (η ^ ((i : ℕ) + (j : ℕ)) * δ₀ ^ 2) ^ (p ^ g + 1) := by
                rw [mul_mul_mul_comm, ← pow_add, ← sq]
            _ = (η ^ ((i : ℕ) + (j : ℕ))) ^ (p ^ g + 1) * (δ₀ ^ 2) ^ (p ^ g + 1) := mul_pow _ _ _
            _ = (η ^ (p ^ g + 1)) ^ ((i : ℕ) + (j : ℕ)) * δ₀ ^ (2 * (p ^ g + 1)) := by
                rw [pow_right_comm, ← pow_mul δ₀ 2]
        have hη_eq1 : η ^ (p ^ g + 1) = 1 := by rw [← hord_η]; exact pow_orderOf_eq_one η
        rw [hpow2, hη_eq1, one_pow, one_mul] at h1
        exact h1.symm
      have hdvd_ord : p ^ m + 1 ∣ 2 * (p ^ g + 1) := by
        rw [← hord_δ₀, orderOf_dvd_iff_pow_eq_one]; exact hδ₀_2
      have hle_ord : p ^ m + 1 ≤ 2 * (p ^ g + 1) := Nat.le_of_dvd (by omega) hdvd_ord
      have hpg3 : 3 ≤ p ^ g := by
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ g := Nat.pow_le_pow_right hp.pos hg_pos
      have hpow_3g : (p ^ g) ^ 3 ≤ p ^ m := by
        rw [← pow_mul, mul_comm g 3]; exact Nat.pow_le_pow_right hp.pos hm_ge_3g
      have h9pg : 9 * p ^ g ≤ (p ^ g) ^ 3 := by rw [pow_succ, pow_two]; nlinarith
      omega
    have heq_of_eq : ∀ {a b : Fin M}, δOf a = δOf b → a = b := by
      intro a b hab
      wlog hle : (a : ℕ) ≤ (b : ℕ) generalizing a b
      · exact (this hab.symm (le_of_not_ge hle)).symm
      have hη_eq : η ^ (a : ℕ) = η ^ (b : ℕ) :=
        mul_right_cancel (by simpa only [δOf] using hab)
      have hpow_diff : η ^ ((b : ℕ) - (a : ℕ)) = 1 := by
        apply mul_left_cancel (a := η ^ (a : ℕ))
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hη_eq]
      have hdvd_diff : 2 * M ∣ (b : ℕ) - (a : ℕ) := by
        rw [hM_mul, ← hord_η, orderOf_dvd_iff_pow_eq_one]; exact hpow_diff
      have hdiff_zero : (b : ℕ) - (a : ℕ) = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff
        omega
      exact Fin.ext (by omega)
    have hnot_neg : ∀ {a b : Fin M}, δOf a = -δOf b → False := by
      intro a b hab
      wlog hle : (a : ℕ) ≤ (b : ℕ) generalizing a b
      · exact this (by rw [hab, neg_neg]) (le_of_not_ge hle)
      have hη_neg : η ^ (a : ℕ) = -η ^ (b : ℕ) := by
        apply mul_right_cancel (b := δ₀)
        simpa only [δOf, neg_mul] using hab
      have hsq_eq : (η ^ (b : ℕ)) ^ 2 = (η ^ (a : ℕ)) ^ 2 := by rw [hη_neg, neg_sq]
      have hpow_diff : η ^ (2 * ((b : ℕ) - (a : ℕ))) = 1 := by
        apply mul_left_cancel (a := η ^ (2 * (a : ℕ)))
        rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hle, mul_one, mul_comm 2 (a : ℕ),
          mul_comm 2 (b : ℕ), pow_mul, pow_mul, hsq_eq]
      have hdvd_diff : 2 * M ∣ 2 * ((b : ℕ) - (a : ℕ)) := by
        rw [hM_mul, ← hord_η, orderOf_dvd_iff_pow_eq_one]; exact hpow_diff
      have hdiff_zero : (b : ℕ) - (a : ℕ) = 0 := by
        by_contra hne
        have hM_dvd : M ∣ (b : ℕ) - (a : ℕ) := Nat.dvd_of_mul_dvd_mul_left zero_lt_two hdvd_diff
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hM_dvd
        omega
      have hab_eq : (a : ℕ) = (b : ℕ) := by omega
      rw [hab_eq] at hη_neg
      exact hm1_ne1_E (by
        have h1 : ((η ^ (b : ℕ) : Eˣ) : E) = -((η ^ (b : ℕ) : Eˣ) : E) := by
          simpa only [Units.val_neg] using congrArg Units.val hη_neg
        apply mul_left_cancel₀ (η ^ (b : ℕ)).ne_zero
        calc ((η ^ (b : ℕ) : Eˣ) : E) * (-1) = -((η ^ (b : ℕ) : Eˣ) : E) := by ring
          _ = ((η ^ (b : ℕ) : Eˣ) : E) := h1.symm
          _ = ((η ^ (b : ℕ) : Eˣ) : E) * 1 := by ring)
    rcases hδ_cases with h | h | h | h
    · exact heq_of_eq h
    · exact absurd h hnot_neg
    · exact absurd h (hnot_prod (Or.inl rfl))
    · exact absurd h (hnot_prod (Or.inr rfl))
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_fin] at hle
  exact hle.trans (by
    rw [← cDiffCount_def]
    exact cDiffCount_le_cDiffUniformity (-1) _ (fun _ ↦ one_ne_zero))

/-- **Exact $(-1)$-differential uniformity for $0 < k < m$ and $v_2(k) \le v_2(m)$
(repaired Section 2, Lemma 3, `arXiv:2104.12942v1`)**:
For an odd prime $p$ and positive integers $k < m$ with $v_2(k) \le v_2(m)$ (covering both
$v_2(k) < v_2(m)$ and the boundary case $v_2(k) = v_2(m)$), the half-power monomial
$F(x) = x^{(p^k + 1)/2}$ has exact $(-1)$-differential uniformity
${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1) / 2$ over any finite field $K$ of cardinality $p^m$. -/
theorem half_pow_add_one_cDiffUniformity_eq_of_le {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hkm : k < m) {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m)
    (hle : padicValNat 2 k ≤ padicValNat 2 m) :
    cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) = (p ^ Nat.gcd k m + 1) / 2 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact half_pow_add_one_cDiffUniformity_eq_of_gt hp hp2 hk (hk.trans hkm) hK hlt
  · exact le_antisymm
      (half_pow_add_one_cDiffUniformity_le_of_le hp hp2 hk (hk.trans hkm) hK hle)
      (half_pow_add_one_cDiffUniformity_ge_of_eq hp hp2 hk hkm hK heq)

/-- **Full repaired Section 2, Lemma 3 (`arXiv:2104.12942v1`)**:
For an odd prime $p$ and integers $1 \le k < m$ with $m \ge 3$, $F(x) = x^{(p^k + 1)/2}$ over
a finite field $K$ of cardinality $p^m$ is $(-1)$-$\mathrm{PcN}$ if and only if $v_2(m) < v_2(k)$,
and otherwise ${}_{-1}\Delta_F = (p^{\gcd(k, m)} + 1) / 2$. -/
theorem half_pow_add_one_lemma3 {p k m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hkm : k < m) (hm3 : 3 ≤ m)
    {K : Type*} [Field K] [Finite K] (hK : Nat.card K = p ^ m) :
    (IsPcN K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) ↔ padicValNat 2 m < padicValNat 2 k) ∧
    (¬ padicValNat 2 m < padicValNat 2 k →
      cDiffUniformity K (-1) (fun x ↦ x ^ ((p ^ k + 1) / 2)) =
        (p ^ Nat.gcd k m + 1) / 2) :=
  ⟨half_pow_add_one_isPcN_iff hp hp2 hk (by omega) hK,
    fun hnot ↦ half_pow_add_one_cDiffUniformity_eq_of_le hp hp2 hk hkm hK (not_lt.mp hnot)⟩

end HalfPowerMonomial

end Papers.arxiv_2104_12942
