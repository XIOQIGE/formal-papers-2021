module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhul, Arne Winterhof, "Normality of
   the Thue-Morse function for finite fields along polynomial values", arXiv:2106.12218,
   https://arxiv.org/abs/2106.12218, DOI: https://doi.org/10.1007/s40993-022-00335-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12218.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Data.Nat.Choose.Digits

/-!
# Section 4: Monomial Thue–Morse Pattern Bounds and Normality

This module formalizes Section 4 (`\ref{monomials}`) and the monomial results from Section 1.3 of
Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for finite fields along
polynomial values"* (`arXiv:2106.12218`), proved under standard Lean axioms.

## Main declarations

- `card_patternSet_X_pow_mul_prime_pow`, `patternSet_X_pow_mul_prime_pow_eq_empty_iff`:
  Frobenius invariance $|\mathcal{T}(\underline{c}, \mathcal{A}, X^{d' p^j})| =
  |\mathcal{T}(\underline{c}, \mathcal{A}^{p^j}, X^{d'})|$.
- `monomial_patternSet_bound`, `monomial_patternSet_bound_digits`: repaired Theorem `\ref{Xd}`
  Part 1, establishing the Weil-type bound for monomials $X^d$ under `s ≤ d_0` or
  `s ≤ (d_{m+k} + 1) p^k` together with the repaired guard `p^m (s - 1) ≤ d' - (d' - d_0)/p - 1`.
- `monomial_exists_patternSet_eq_empty`, `monomial_exists_patternSet_eq_empty_digits`: Theorem
  `\ref{Xd}` Part 2, constructing non-normal patterns when $\prod (d_i + 1) \le \min(p, s)$.
- `monomial_exists_patternSet_eq_empty_of_injective`,
  `monomial_exists_patternSet_eq_empty_of_injective_digits`: Theorem `\ref{Xd}` Part 3, showing
  that every $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ of length $s > D r$ omits some pattern
  $\underline{c}$.
- `corollary_monomial_dichotomy_bound`, `corollary_monomial_dichotomy_empty`,
  `corollary_monomial_dichotomy`: Corollary 1 dichotomy for $1 \le d < p$.
- `monomial_r_normality_uniform`, `tendsto_card_patternSet_div_r_normality`: uniform and
  `Filter.Tendsto` $r$-normality asymptotics under the repaired condition.
- `monomial_p_normality_uniform`, `tendsto_card_patternSet_div_p_normality`: uniform and
  `Filter.Tendsto` $p$-normality asymptotics for $1 \le s \le \min(d, \lfloor(r-1)/2\rfloor)$.

## Source correspondence

`main.tex` (`arXiv:2106.12218`):
- Section 1.3 (lines 129–190): `Theorem \ref{Xd}` Parts 1–3, `Corollary 1`, $r$-normality,
  $p$-normality.
- Section 4 (lines 369–498): Frobenius reduction and proofs of `Theorem \ref{Xd}` Parts 1–3.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2106_12218.Errata` for the missing
guard $p^m (s - 1) \le d' - (d' - d_0)/p - 1$ in the $n \ge 2$ branch of `Theorem \ref{Xd}`
Part 1 (`monomial_patternSet_bound`, `monomial_patternSet_bound_digits`) and its $r$-normality
remark (`monomial_r_normality_uniform`, `tendsto_card_patternSet_div_r_normality`), along with
compiling counterexamples (`erratum_Xd_part1_counterexample_three`,
`erratum_Xd_r_normality_disproof`, `erratum_Xd_part1_counterexample_seven`).
-/

public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2106_12218

section FrobeniusAndBasePHelpers

private lemma gcd_card_fq_eq_pow {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq) :
    ∃ j < r, Nat.gcd d (Fintype.card Fq) = p ^ j ∧
      d = (d / Nat.gcd d (Fintype.card Fq)) * p ^ j ∧
      ¬ p ∣ (d / Nat.gcd d (Fintype.card Fq)) := by
  have hp : p.Prime := Fact.out
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  set g := Nat.gcd d (Fintype.card Fq)
  have hg_dvd_pr : g ∣ p ^ r := by rw [← hcard]; exact Nat.gcd_dvd_right d _
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd_pr
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (Fintype.card Fq)
  have hlt : p ^ j < p ^ r := by
    calc p ^ j = g := hj_eq.symm
      _ ≤ d := Nat.le_of_dvd hd hg_dvd_d
      _ < Fintype.card Fq := hdq
      _ = p ^ r := hcard
  have hj_lt : j < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  have hcop : Nat.Coprime (d / g) (Fintype.card Fq / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hpr_div : Fintype.card Fq / g = p ^ (r - j) := by
    rw [hcard, hj_eq, show p ^ r = p ^ j * p ^ (r - j) by
      rw [← pow_add, Nat.add_sub_of_le hj_le], Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
  have hp_dvd : p ∣ Fintype.card Fq / g := by rw [hpr_div]; exact dvd_pow_self p (by omega)
  have hndvd : ¬ p ∣ (d / g) := fun hpd ↦ by
    have h1 : p ∣ Nat.gcd (d / g) (Fintype.card Fq / g) := Nat.dvd_gcd hpd hp_dvd
    rw [hcop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  exact ⟨j, hj_lt, hj_eq, by rw [← hj_eq, Nat.div_mul_cancel hg_dvd_d], hndvd⟩

private lemma sum_digits_lt_pow {p n : ℕ} (hp : 1 < p) (c : ℕ → ℕ)
    (hc : ∀ i < n, c i < p) : ∑ i ∈ Finset.range n, c i * p ^ i < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hn : ∑ i ∈ Finset.range n, c i * p ^ i < p ^ n :=
        ih fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
      have hlast : c n ≤ p - 1 := Nat.le_pred_of_lt (hc n (Nat.lt_succ_self n))
      calc ∑ i ∈ Finset.range n, c i * p ^ i + c n * p ^ n
          < p ^ n + c n * p ^ n := Nat.add_lt_add_right hn _
        _ = (c n + 1) * p ^ n := by ring
        _ ≤ p * p ^ n := Nat.mul_le_mul_right _ (by omega)
        _ = p ^ n * p := mul_comm _ _

private lemma sum_digits_div_mod {p n : ℕ} (hp : 1 < p) (c : ℕ → ℕ)
    (hc : ∀ i < n, c i < p) {i : ℕ} (hi : i < n) :
    (∑ t ∈ Finset.range n, c t * p ^ t) / p ^ i % p = c i := by
  have hp0 : 0 < p ^ i := pow_pos (by omega) i
  have hsplit1 : Finset.range n = Finset.range i ∪ Finset.Ico i n := by
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range i) (Finset.Ico i n) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
  have hlow : ∑ t ∈ Finset.range i, c t * p ^ t < p ^ i :=
    sum_digits_lt_pow hp c fun t ht ↦ hc t (lt_trans ht hi)
  have hsplit2 : Finset.Ico i n = insert i (Finset.Ico (i + 1) n) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have htail : ∑ t ∈ Finset.Ico (i + 1) n, c t * p ^ t =
      p ^ i * (p * ∑ t ∈ Finset.Ico (i + 1) n, c t * p ^ (t - (i + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : i + 1 ≤ t := (Finset.mem_Ico.mp ht).1
    have hpow : p ^ t = p ^ i * (p * p ^ (t - (i + 1))) := by
      rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hsum_eq : ∑ t ∈ Finset.range n, c t * p ^ t =
      (∑ t ∈ Finset.range i, c t * p ^ t) +
        p ^ i * (c i + p * ∑ t ∈ Finset.Ico (i + 1) n, c t * p ^ (t - (i + 1))) := by
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_insert (by simp), htail]; ring
  rw [hsum_eq, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc i hi)]

private lemma sum_digits_div_base_eq {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ i < n, c i < p) :
    let N := ∑ t ∈ Finset.range n, c t * p ^ t
    N % p = c 0 ∧ (N - c 0) / p = N / p := by
  intro N
  have h0 := sum_digits_div_mod hp c hc (i := 0) hn
  simp only [pow_zero, Nat.div_one] at h0
  refine ⟨h0, ?_⟩
  have hmod : N = N % p + p * (N / p) := (Nat.mod_add_div N p).symm
  rw [h0] at hmod
  have hsub : N - c 0 = p * (N / p) := by omega
  rw [hsub, Nat.mul_div_cancel_left _ (by omega)]

private lemma digits_of_sum_digits {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ i < n, c i < p) (hdn : c (n - 1) ≠ 0) :
    p.digits (∑ i ∈ Finset.range n, c i * p ^ i) = List.ofFn (fun i : Fin n ↦ c i.1) := by
  let L := List.ofFn (fun i : Fin n ↦ c i.1)
  have hof : Nat.ofDigits p L = ∑ i ∈ Finset.range n, c i * p ^ i := by
    rw [Nat.ofDigits_eq_sum_mapIdx]
    have hmap : L.mapIdx (fun i a ↦ a * p ^ i) =
        List.ofFn (fun i : Fin n ↦ c i.1 * p ^ i.1) := by
      refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_ <;> simp [L]
    rw [hmap, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i ↦ c i * p ^ i) n]
  have hw1 : ∀ l ∈ L, l < p := fun l hl ↦ by
    dsimp only [L] at hl; rw [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl; exact hc i.1 i.2
  have hw2 : ∀ hne : L ≠ [], L.getLast hne ≠ 0 := fun hne ↦ by
    have hlen : L.length = n := by simp [L]
    rw [List.getLast_eq_getElem hne]
    have hget : L[L.length - 1]'(by omega) = c (n - 1) := by simp [L, hlen]
    rwa [hget]
  rw [← hof]
  exact Nat.digits_ofDigits p hp L hw1 hw2

private lemma prod_digits_succ_of_sum_digits {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n)
    (c : ℕ → ℕ) (hc : ∀ i < n, c i < p) (hdn : c (n - 1) ≠ 0) :
    ((p.digits (∑ i ∈ Finset.range n, c i * p ^ i)).map (· + 1)).prod =
      ∏ i ∈ Finset.range n, (c i + 1) := by
  rw [digits_of_sum_digits hp hn c hc hdn, List.map_ofFn, List.prod_ofFn]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ c i + 1) n

private lemma card_filter_Icc_not_dvd_choose {p d' : ℕ} [Fact p.Prime] (hd' : 1 ≤ d') :
    ((Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k)).card =
      ((p.digits d').map (· + 1)).prod - 1 := by
  have hp : p.Prime := Fact.out
  have h0_not : (0 : ℕ) ∉ (Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k) := by simp
  have hpart : insert (0 : ℕ) ((Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k)) =
      (Finset.range (d' + 1)).filter (fun k ↦ ¬ p ∣ d'.choose k) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨hk, hnd⟩)
      · exact ⟨by omega, by simpa using hp.not_dvd_one⟩
      · exact ⟨by omega, hnd⟩
    · rintro ⟨hk, hnd⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, by omega⟩, hnd⟩
  have hcard : ((Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k)).card + 1 =
      ((p.digits d').map (· + 1)).prod := by
    rw [← Finset.card_insert_of_notMem h0_not, hpart, Nat.card_filter_not_dvd_choose d']
  omega

private lemma digits_data_of_div_gcd {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq) :
    let d' := d / Nat.gcd d (Fintype.card Fq)
    let L := p.digits d'
    1 ≤ L.length ∧ (∀ i < L.length, L[i]! < p) ∧ L[0]! ≠ 0 ∧ L[L.length - 1]! ≠ 0 ∧
      d' = ∑ i ∈ Finset.range L.length, L[i]! * p ^ i ∧
      ∏ i ∈ Finset.range L.length, (L[i]! + 1) = (L.map (· + 1)).prod := by
  intro d' L
  have hp : p.Prime := Fact.out
  obtain ⟨j, _, _, hd_mul, hndvd⟩ := gcd_card_fq_eq_pow B hd hdq
  have hd'_ne : d' ≠ 0 := fun h0 ↦ by
    change d = d' * p ^ j at hd_mul; rw [h0, zero_mul] at hd_mul; omega
  have hL_ne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hd'_ne
  have hn : 1 ≤ L.length := List.length_pos_iff.mpr hL_ne
  have hget : ∀ i (hi : i < L.length), L[i]! = L[i] := fun i hi ↦ by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨hn, fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget i hi]; exact Nat.digits_lt_base hp.one_lt (List.getElem_mem hi)
  · rw [hget 0 hn]
    have hL0 : L[0] = d' % p := by
      simp [L, Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hd'_ne)]
    rw [hL0]
    exact fun hmod ↦ hndvd (Nat.dvd_of_mod_eq_zero hmod)
  · have hlt : L.length - 1 < L.length := by omega
    rw [hget (L.length - 1) hlt, ← List.getLast_eq_getElem hL_ne]
    exact Nat.getLast_digit_ne_zero p hd'_ne
  · have hsum : (L.mapIdx (fun i a ↦ a * p ^ i)).sum = d' := Nat.eq_mapIdx_digits_sum p d'
    have hmap : L.mapIdx (fun i a ↦ a * p ^ i) =
        List.ofFn (fun i : Fin L.length ↦ L[i.1]! * p ^ i.1) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < L.length := by simpa using h1
      simp only [List.getElem_mapIdx, List.getElem_ofFn]
      rw [hget i hi]
    rw [hmap, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i ↦ L[i]! * p ^ i) L.length] at hsum
    exact hsum.symm
  · have hmap : L.map (· + 1) = List.ofFn (fun i : Fin L.length ↦ L[i.1]! + 1) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < L.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [hget i hi]
    rw [hmap, List.prod_ofFn]
    exact (Fin.prod_univ_eq_prod_range (fun i ↦ L[i]! + 1) L.length).symm

end FrobeniusAndBasePHelpers

section FrobeniusInvariance

private lemma iterateFrobenius_map_patternSet {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (d' j : ℕ) (α : Fin s → Fq)
    (c : Fin s → ZMod p) :
    have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
    (patternSet B (X ^ (d' * p ^ j)) α c).map
        (iterateFrobeniusEquiv Fq p j).toEquiv.toEmbedding =
      patternSet B (X ^ d') (fun i ↦ (α i) ^ (p ^ j)) c := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  let f : Fq ≃+* Fq := iterateFrobeniusEquiv Fq p j
  ext η
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_patternSet, Polynomial.eval_pow,
    Polynomial.eval_X]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ i
    have heq : (ξ + α i) ^ (d' * p ^ j) = (f.toEquiv ξ + (α i) ^ (p ^ j)) ^ d' := by
      rw [mul_comm, pow_mul]
      change (f (ξ + α i)) ^ d' = (f ξ + (α i) ^ (p ^ j)) ^ d'
      rw [map_add, iterateFrobeniusEquiv_def Fq p j]; rfl
    change thueMorse B ((f.toEquiv ξ + (α i) ^ (p ^ j)) ^ d') = c i
    rw [← heq]; exact hξ i
  · intro hη
    refine ⟨f.symm η, fun i ↦ ?_, f.apply_symm_apply η⟩
    have heq : (f.symm η + α i) ^ (d' * p ^ j) = (η + (α i) ^ (p ^ j)) ^ d' := by
      rw [mul_comm, pow_mul]
      change (f (f.symm η + α i)) ^ d' = (η + (α i) ^ (p ^ j)) ^ d'
      rw [map_add, f.apply_symm_apply, iterateFrobeniusEquiv_def Fq p j]
    rw [heq]; exact hη i

/-- Frobenius invariance of pattern-set cardinalities for monomials:
$|\mathcal{T}(\underline{c}, \mathcal{A}, X^{d' p^j})| =
|\mathcal{T}(\underline{c}, \mathcal{A}^{p^j}, X^{d'})|$. Proved under standard Lean axioms. -/
theorem card_patternSet_X_pow_mul_prime_pow {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (d' j : ℕ) (α : Fin s → Fq) (c : Fin s → ZMod p) :
    (patternSet B (X ^ (d' * p ^ j)) α c).card =
      (patternSet B (X ^ d') (fun i ↦ (α i) ^ (p ^ j)) c).card := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  rw [← Finset.card_map (iterateFrobeniusEquiv Fq p j).toEquiv.toEmbedding,
    iterateFrobenius_map_patternSet]

/-- Frobenius invariance of pattern-set emptiness for monomials:
$\mathcal{T}(\underline{c}, \mathcal{A}, X^{d' p^j}) = \emptyset \iff
\mathcal{T}(\underline{c}, \mathcal{A}^{p^j}, X^{d'}) = \emptyset$.
Proved under standard Lean axioms. -/
theorem patternSet_X_pow_mul_prime_pow_eq_empty_iff {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (d' j : ℕ) (α : Fin s → Fq) (c : Fin s → ZMod p) :
    patternSet B (X ^ (d' * p ^ j)) α c = ∅ ↔
      patternSet B (X ^ d') (fun i ↦ (α i) ^ (p ^ j)) c = ∅ := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  rw [← iterateFrobenius_map_patternSet B d' j α c, Finset.map_eq_empty]

end FrobeniusInvariance

section MonomialTheoremPart1

private lemma linCombPoly_X_pow_derivative_coeff {p r s d' : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd' : 1 ≤ d') (α' : Fin s → Fq) (a : Fin s → ZMod p) {ℓ : ℕ} (hℓ : ℓ ≤ d' - 1) :
    (linCombPoly B (X ^ d') α' a).derivative.coeff (d' - 1 - ℓ) =
      dualBasisSum B * (d' : Fq) * ((d' - 1).choose ℓ : Fq) *
        ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ ℓ := by
  have hderiv : (linCombPoly B (X ^ d') α' a).derivative =
      C (dualBasisSum B * (d' : Fq)) *
        ∑ i : Fin s, C (algebraMap (ZMod p) Fq (a i)) * (X + C (α' i)) ^ (d' - 1) := by
    rw [linCombPoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_sum]
    have hterm : ∀ i : Fin s,
        (C (algebraMap (ZMod p) Fq (a i)) * (X ^ d').comp (X + C (α' i))).derivative =
          C (d' : Fq) * (C (algebraMap (ZMod p) Fq (a i)) * (X + C (α' i)) ^ (d' - 1)) :=
      fun i ↦ by
      rw [Polynomial.X_pow_comp, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
        mul_one]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, ← mul_assoc, ← map_mul]
  have hcoeff_pow : ∀ u : Fq,
      ((X + C u) ^ (d' - 1)).coeff (d' - 1 - ℓ) = ((d' - 1).choose ℓ : Fq) * u ^ ℓ := by
    intro u
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (d' - 1 + 1),
        (X ^ m * C u ^ (d' - 1 - m) * ((d' - 1).choose m : Fq[X])).coeff (d' - 1 - ℓ) =
          if m = d' - 1 - ℓ then u ^ (d' - 1 - m) * ((d' - 1).choose m : Fq) else 0 := by
      intro m _
      have heq : X ^ m * C u ^ (d' - 1 - m) * ((d' - 1).choose m : Fq[X]) =
          C (u ^ (d' - 1 - m) * ((d' - 1).choose m : Fq)) * X ^ m := by
        rw [← map_pow C u, ← C_eq_natCast, mul_assoc, ← map_mul, mul_comm (X ^ m)]
      rw [heq, Polynomial.coeff_C_mul_X_pow]
      simp only [@eq_comm _ m]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : d' - 1 - ℓ ∈ Finset.range (d' - 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Nat.sub_sub_self hℓ, Nat.choose_symm hℓ,
      mul_comm]
  rw [hderiv, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hsum : ∑ i : Fin s,
        (C (algebraMap (ZMod p) Fq (a i)) * (X + C (α' i)) ^ (d' - 1)).coeff (d' - 1 - ℓ) =
      ((d' - 1).choose ℓ : Fq) * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, hcoeff_pow (α' i)]; ring
  rw [hsum]; ring

private lemma choose_sub_one_not_dvd_branch1 {p d' ℓ : ℕ} [Fact p.Prime]
    (hd' : 1 ≤ d') (hd0_ne : d' % p ≠ 0) (hℓ : ℓ ≤ d' % p - 1) :
    ¬ p ∣ (d' - 1).choose ℓ := by
  have hp : p.Prime := Fact.out
  have hdiv : d' - 1 = (d' % p - 1) + p * (d' / p) := by have := Nat.mod_add_div d' p; omega
  have hr : d' % p - 1 < p := by have := Nat.mod_lt d' hp.pos; omega
  have ha : ℓ < p := by omega
  rw [hdiv, show ℓ = ℓ + p * 0 by omega, Nat.dvd_choose_add_mul_iff hr ha]
  push Not
  exact ⟨by omega, by simpa using hp.not_dvd_one⟩

private lemma choose_sub_one_not_dvd_branch2 {p n m k u : ℕ} [Fact p.Prime]
    (d_coeff : ℕ → ℕ) (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hm : 1 ≤ m) (hmk : m + k ≤ n - 1)
    (hdigit : ∀ i, m ≤ i → i < m + k → d_coeff i = p - 1)
    (hu : u < (d_coeff (m + k) + 1) * p ^ k) :
    let d' := ∑ i ∈ Finset.range n, d_coeff i * p ^ i
    ¬ p ∣ (d' - 1).choose (p ^ m * u) := by
  intro d'
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have hmk_n : m + k < n := by omega
  let d'_c : ℕ → ℕ := fun i ↦ if i = 0 then d_coeff 0 - 1 else d_coeff i
  have hd'_lt : ∀ i < n, d'_c i < p := fun i hi ↦ by
    dsimp only [d'_c]; split_ifs with h0
    · have := hd_lt 0 (by omega); omega
    · exact hd_lt i hi
  have hd'_eq : d' - 1 = ∑ i ∈ Finset.range n, d'_c i * p ^ i := by
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    have hd'_sum : d' = d_coeff 0 + ∑ i ∈ Finset.Ico 1 n, d_coeff i * p ^ i := by
      change ∑ i ∈ Finset.range n, d_coeff i * p ^ i = _
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one]
    have hsub_sum : ∑ i ∈ Finset.range n, d'_c i * p ^ i =
        (d_coeff 0 - 1) + ∑ i ∈ Finset.Ico 1 n, d_coeff i * p ^ i := by
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one]
      have h0 : d'_c 0 = d_coeff 0 - 1 := by simp [d'_c]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [d'_c, hi0]
    rw [hd'_sum, hsub_sum]; omega
  have hd'_lt_pow : d' - 1 < p ^ n := by rw [hd'_eq]; exact sum_digits_lt_pow hp1 d'_c hd'_lt
  have hpu_lt_pow : p ^ m * u < p ^ n := by
    have hcmk : d_coeff (m + k) + 1 ≤ p := hd_lt (m + k) hmk_n
    calc p ^ m * u < p ^ m * ((d_coeff (m + k) + 1) * p ^ k) :=
          Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos m)
      _ ≤ p ^ m * (p * p ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcmk)
      _ = p ^ (m + k + 1) := by rw [← pow_succ', ← pow_add, add_assoc]
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
  have hmod := Choose.choose_modEq_prod_range_choose_nat (p := p) hd'_lt_pow hpu_lt_pow
  intro hdvd
  have hprod_dvd : p ∣ ∏ i ∈ Finset.range n,
      ((d' - 1) / p ^ i % p).choose ((p ^ m * u) / p ^ i % p) :=
    (hmod.dvd_iff dvd_rfl).mp hdvd
  obtain ⟨i, hi_mem, hi_dvd⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hprod_dvd
  have hi : i < n := Finset.mem_range.mp hi_mem
  have hupper : (d' - 1) / p ^ i % p = d'_c i := by
    rw [hd'_eq]; exact sum_digits_div_mod hp1 d'_c hd'_lt hi
  have hle : (p ^ m * u) / p ^ i % p ≤ d'_c i := by
    rcases lt_trichotomy i m with him | rfl | him
    · have hpow_m : p ^ m = p ^ i * (p * p ^ (m - i - 1)) := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
      rw [hpow_m, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos i), mul_assoc,
        Nat.mul_mod_right]
      exact Nat.zero_le _
    · have hci : d'_c i = d_coeff i := by simp [d'_c, show i ≠ 0 by omega]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos i), hci]
        have hu' : u ≤ d_coeff i := by simpa using Nat.lt_succ_iff.mp hu
        rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt hu' (hd_lt i hi))]
      · have hdi : d'_c i = p - 1 := by rw [hci]; exact hdigit i le_rfl (by omega)
        rw [hdi]; exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
    · rcases lt_trichotomy i (m + k) with himk | rfl | himk
      · have hci : d'_c i = p - 1 := by
          dsimp only [d'_c]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          exact hdigit i (le_of_lt him) himk
        rw [hci]; exact Nat.le_pred_of_lt (Nat.mod_lt _ hp.pos)
      · have hci : d'_c (m + k) = d_coeff (m + k) := by
          dsimp only [d'_c]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        have hdiv_eq : (p ^ m * u) / p ^ (m + k) = u / p ^ k := by
          rw [pow_add, Nat.mul_div_mul_left _ _ (pow_pos hp.pos m)]
        have hu_div : u / p ^ k ≤ d_coeff (m + k) :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr hu)
        rw [hci, hdiv_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt hu_div (hd_lt (m + k) hmk_n))]
        exact hu_div
      · have hcmk : d_coeff (m + k) + 1 ≤ p := hd_lt (m + k) hmk_n
        have hlt_pi : p ^ m * u < p ^ i := by
          calc p ^ m * u < p ^ m * ((d_coeff (m + k) + 1) * p ^ k) :=
                Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos m)
            _ ≤ p ^ m * (p * p ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcmk)
            _ = p ^ (m + k + 1) := by rw [← pow_succ', ← pow_add, add_assoc]
            _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos himk
        rw [Nat.div_eq_of_lt hlt_pi, Nat.zero_mod]; exact Nat.zero_le _
  rw [hupper] at hi_dvd
  have hiff := (Nat.dvd_choose_add_mul_iff (q := 0) (b := 0)
    (hd'_lt i hi) (Nat.mod_lt _ hp.pos)).mp (by simpa using hi_dvd)
  rcases hiff with h | h
  · omega
  · exact hp.not_dvd_one (by simpa using h)

private lemma linCombPoly_X_pow_not_artin_schreier {p r s d' n : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hn : 1 ≤ n) (d_coeff : ℕ → ℕ) (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hd_rep : d' = ∑ i ∈ Finset.range n, d_coeff i * p ^ i)
    (hs : 1 ≤ s) (α' : Fin s → Fq) (hα' : Function.Injective α')
    (hs_cond : s ≤ d_coeff 0 ∨
      2 ≤ n ∧ ∃ (m k : ℕ), 1 ≤ m ∧ m + k ≤ n - 1 ∧
        (∀ i, m ≤ i → i < m + k → d_coeff i = p - 1) ∧
        s ≤ (d_coeff (m + k) + 1) * p ^ k ∧
        p ^ m * (s - 1) ≤ d' - (d' - d_coeff 0) / p - 1) :
    ∀ a : Fin s → ZMod p, a ≠ 0 →
      ¬ ∃ (g : Fq[X]) (c₀ : Fq), linCombPoly B (X ^ d') α' a = g ^ p - g + C c₀ := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  have _ : PerfectRing Fq p := PerfectRing.ofFiniteOfIsReduced p Fq
  obtain ⟨hd_mod, hd_div⟩ := sum_digits_div_base_eq hp1 hn d_coeff hd_lt
  rw [← hd_rep] at hd_mod hd_div
  have hd'_ge_d0 : d_coeff 0 ≤ d' := hd_mod ▸ Nat.mod_le d' p
  have hd'_pos : 1 ≤ d' := by omega
  intro a ha ⟨g, c₀, heq⟩
  set F := linCombPoly B (X ^ d') α' a
  have hF_deg : F.natDegree ≤ d' := by simpa [F] using linCombPoly_natDegree_le B (X ^ d') α' a
  have hF_deriv_zero : ∀ k, (d' - d_coeff 0) / p ≤ k → F.derivative.coeff k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos F.natDegree with hdeg0 | hdeg_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C,
        Polynomial.coeff_zero]
    · obtain ⟨_, hF_eq, _⟩ := Polynomial.dvd_natDegree_of_eq_pow_sub_add_C hdeg_pos heq
      have hg_deg : g.natDegree ≤ (d' - d_coeff 0) / p := by
        rw [hd_div]
        exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm, ← hF_eq]; exact hF_deg)
      have hFp : (g ^ p).derivative = 0 := by
        rw [Polynomial.derivative_pow, (CharP.cast_eq_zero_iff Fq p p).mpr dvd_rfl, C_0, zero_mul,
          zero_mul]
      have hF_deriv : F.derivative = -g.derivative := by
        rw [heq, Polynomial.derivative_add, Polynomial.derivative_sub, hFp,
          Polynomial.derivative_C, zero_sub, add_zero]
      rw [hF_deriv, Polynomial.coeff_neg, Polynomial.coeff_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, neg_zero]
  have hsum_zero : ∀ ℓ ≤ d' - (d' - d_coeff 0) / p - 1,
      ((d' - 1).choose ℓ : Fq) *
        ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ ℓ = 0 := by
    intro ℓ hℓ
    have hdiv_le : (d' - d_coeff 0) / p ≤ d' - 1 :=
      le_trans (Nat.div_le_self _ _) (Nat.sub_le_sub_left (Nat.pos_of_ne_zero hd0) d')
    have hℓ1 : ℓ ≤ d' - 1 := by
      have : d' - (d' - d_coeff 0) / p - 1 ≤ d' - 1 := by
        rw [Nat.sub_right_comm]; exact Nat.sub_le _ _
      exact hℓ.trans this
    have hzero := hF_deriv_zero (d' - 1 - ℓ) (by omega)
    change F.derivative.coeff (d' - 1 - ℓ) = 0 at hzero
    rw [linCombPoly_X_pow_derivative_coeff B hd'_pos α' a hℓ1, mul_assoc] at hzero
    have hndvd : ¬ p ∣ d' := by rw [Nat.dvd_iff_mod_eq_zero, hd_mod]; exact hd0
    have hd'q : (d' : Fq) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff Fq p]
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (dualBasisSum_ne_zero B) hd'q)
  have ha_alg_zero : ∀ i : Fin s, algebraMap (ZMod p) Fq (a i) = 0 := by
    rcases hs_cond with hs1 | ⟨_, m, k, hm, hmk, hdigit, hs_le, hpm⟩
    · have hle_bound : ∀ u : Fin s, (u : ℕ) ≤ d' - (d' - d_coeff 0) / p - 1 := fun u ↦ by
        have hmul : (d' - d_coeff 0) / p * p ≤ d' - d_coeff 0 := Nat.div_mul_le_self _ _
        have h2p : 2 * ((d' - d_coeff 0) / p) ≤ (d' - d_coeff 0) / p * p := by
          rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hp.two_le
        omega
      have hpow_zero : ∀ u : Fin s,
          ∑ j : Fin s, algebraMap (ZMod p) Fq (a j) * (α' j) ^ (u : ℕ) = 0 := fun u ↦ by
        have h1 := hsum_zero (u : ℕ) (hle_bound u)
        have hndvd : ¬ p ∣ (d' - 1).choose (u : ℕ) :=
          choose_sub_one_not_dvd_branch1 hd'_pos (by rw [hd_mod]; exact hd0)
            (by rw [hd_mod]; omega)
        have hch : ((d' - 1).choose (u : ℕ) : Fq) ≠ 0 := by
          rwa [Ne, CharP.cast_eq_zero_iff Fq p]
        exact (mul_eq_zero.mp h1).resolve_left hch
      exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα' hpow_zero)
    · let β : Fin s → Fq := fun j ↦ (α' j) ^ (p ^ m)
      have hβ : Function.Injective β := fun j₁ j₂ hj ↦
        hα' ((iterateFrobeniusEquiv Fq p m).injective hj)
      have hpow_zero : ∀ u : Fin s,
          ∑ j : Fin s, algebraMap (ZMod p) Fq (a j) * (β j) ^ (u : ℕ) = 0 := fun u ↦ by
        have hℓ_le : p ^ m * (u : ℕ) ≤ d' - (d' - d_coeff 0) / p - 1 :=
          (Nat.mul_le_mul_left _ (by omega)).trans hpm
        have h1 := hsum_zero (p ^ m * (u : ℕ)) hℓ_le
        have hndvd : ¬ p ∣ (d' - 1).choose (p ^ m * (u : ℕ)) := by
          rw [hd_rep]
          exact choose_sub_one_not_dvd_branch2 d_coeff hd_lt hd0 hm hmk hdigit
            (lt_of_lt_of_le u.2 hs_le)
        have hch : ((d' - 1).choose (p ^ m * (u : ℕ)) : Fq) ≠ 0 := by
          rwa [Ne, CharP.cast_eq_zero_iff Fq p]
        have hsum_eq : ∑ j : Fin s, algebraMap (ZMod p) Fq (a j) * (β j) ^ (u : ℕ) =
            ∑ j : Fin s, algebraMap (ZMod p) Fq (a j) * (α' j) ^ (p ^ m * (u : ℕ)) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [β, ← pow_mul]
        rw [hsum_eq]
        exact (mul_eq_zero.mp h1).resolve_left hch
      exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hβ hpow_zero)
  exact ha (funext fun i ↦ (algebraMap (ZMod p) Fq).injective
    ((ha_alg_zero i).trans (map_zero _).symm))

/-- Repaired monomial pattern-set bound: for $1 \le d < q$ with
$d' = d / \gcd(d, q) = \sum_{i=0}^{n-1} d_i p^i$ ($d_0 \ne 0$, $0 \le d_i < p$), if either
$s \le d_0$ or $n \ge 2$ and there exist $m \ge 1, k \ge 0$ with $m + k \le n - 1$,
$d_m = \dots = d_{m+k-1} = p - 1$, $s \le (d_{m+k} + 1) p^k$, and the exponent guard
$p^m (s - 1) \le d' - (d' - d_0)/p - 1$, then for any injective $\alpha : \mathrm{Fin}\; s \to
\mathbb{F}_q$ and $\underline{c} \in \mathbb{F}_p^s$,
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, X^d)| - p^{r - s} \bigr|
  \le \left(\frac{d}{\gcd(d, q)} - 1\right) q^{1/2}.
$$
Proved under standard Lean axioms. -/
theorem monomial_patternSet_bound {p r s d n : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq) (hn : 1 ≤ n) (d_coeff : ℕ → ℕ)
    (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hd_rep : d / Nat.gcd d (Fintype.card Fq) = ∑ i ∈ Finset.range n, d_coeff i * p ^ i)
    (hs : 1 ≤ s) (α : Fin s → Fq) (hα : Function.Injective α) (c : Fin s → ZMod p)
    (hs_cond : s ≤ d_coeff 0 ∨
      2 ≤ n ∧ ∃ (m k : ℕ), 1 ≤ m ∧ m + k ≤ n - 1 ∧
        (∀ i, m ≤ i → i < m + k → d_coeff i = p - 1) ∧
        s ≤ (d_coeff (m + k) + 1) * p ^ k ∧
        p ^ m * (s - 1) ≤ d / Nat.gcd d (Fintype.card Fq) -
          (d / Nat.gcd d (Fintype.card Fq) - d_coeff 0) / p - 1) :
    |(patternSet B (X ^ d) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have hp : p.Prime := Fact.out
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  obtain ⟨j, _, _, hd_mul, _⟩ := gcd_card_fq_eq_pow B hd hdq
  set d' := d / Nat.gcd d (Fintype.card Fq)
  let α' : Fin s → Fq := fun i ↦ (α i) ^ (p ^ j)
  have hα' : Function.Injective α' := fun i₁ i₂ h ↦
    hα ((iterateFrobeniusEquiv Fq p j).injective h)
  have hcard_eq : (patternSet B (X ^ d) α c).card = (patternSet B (X ^ d') α' c).card := by
    conv_lhs => rw [hd_mul]
    exact card_patternSet_X_pow_mul_prime_pow B d' j α c
  have hnot := linCombPoly_X_pow_not_artin_schreier B hn d_coeff hd_lt hd0 hd_rep hs α' hα'
    hs_cond
  have hweil := abs_card_patternSet_sub_le_weil B hs (X ^ d') α' c hnot
  rw [Polynomial.natDegree_X_pow] at hweil
  rw [hcard_eq]
  have hgdvd : Nat.gcd d (Fintype.card Fq) ∣ d := Nat.gcd_dvd_left d (Fintype.card Fq)
  have hgne : (Nat.gcd d (Fintype.card Fq) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hd).ne'
  have hd'_real : (d' : ℝ) = (d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) := by
    rw [eq_div_iff hgne]; exact_mod_cast Nat.div_mul_cancel hgdvd
  rwa [← hd'_real]

/-- Base-`p` `Nat.digits` corollary of `monomial_patternSet_bound`, expressing the digits and
repaired guard directly via `p.digits (d / gcd(d, q))`.
Proved under standard Lean axioms. -/
theorem monomial_patternSet_bound_digits {p r s d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq) (hs : 1 ≤ s) (α : Fin s → Fq)
    (hα : Function.Injective α) (c : Fin s → ZMod p)
    (hs_cond : let d' := d / Nat.gcd d (Fintype.card Fq)
      let L := p.digits d'
      s ≤ L[0]! ∨
        ∃ (m k : ℕ), 1 ≤ m ∧ m + k ≤ L.length - 1 ∧
          (∀ i, m ≤ i → i < m + k → L[i]! = p - 1) ∧
          s ≤ (L[m + k]! + 1) * p ^ k ∧
          p ^ m * (s - 1) ≤ d' - (d' - L[0]!) / p - 1) :
    |(patternSet B (X ^ d) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  obtain ⟨hn, hd_lt, hd0, _, hd_rep, _⟩ := digits_data_of_div_gcd B hd hdq
  refine monomial_patternSet_bound B hd hdq hn _ hd_lt hd0 hd_rep hs α hα c ?_
  rcases hs_cond with hs1 | ⟨m, k, hm, hmk, hdig, hsle, hpm⟩
  · exact Or.inl hs1
  · exact Or.inr ⟨by omega, m, k, hm, hmk, hdig, hsle, hpm⟩

end MonomialTheoremPart1

section MonomialTheoremPart2And3

private lemma exists_inj_extend_zmod {p m s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (hm : m ≤ p) (hms : m ≤ s)
    (hsq : s ≤ Fintype.card Fq) :
    ∃ α' : Fin s → Fq, Function.Injective α' ∧
      ∀ (i : Fin s), i.1 < m → α' i = algebraMap (ZMod p) Fq (i.1 : ZMod p) := by
  classical
  let f₀ : Fin m → Fq := fun i ↦ algebraMap (ZMod p) Fq (i.1 : ZMod p)
  have hf₀ : Function.Injective f₀ := fun i j hij ↦ by
    have hv := congrArg ZMod.val ((algebraMap (ZMod p) Fq).injective hij)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext hv
  let img : Finset Fq := Finset.univ.image f₀
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ hf₀, Finset.card_univ, Fintype.card_fin]
  let rem : Finset Fq := Finset.univ \ img
  have hrem_card : rem.card = Fintype.card Fq - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himg_card]
  obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq (show s - m ≤ rem.card by omega)
  let e : Fin (s - m) ≃ V := (Finset.equivFinOfCardEq hV_card).symm
  let α' : Fin s → Fq := fun i ↦
    if h : i.1 < m then f₀ ⟨i.1, h⟩ else (e ⟨i.1 - m, by omega⟩ : Fq)
  refine ⟨α', fun i j hij ↦ ?_, fun i hi ↦ by simp [α', hi, f₀]⟩
  dsimp only [α'] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hf₀ hij))
  · have hmem : (e ⟨j.1 - m, by omega⟩ : Fq) ∈ rem := hV_sub (e ⟨j.1 - m, by omega⟩).2
    rw [← hij] at hmem
    exact False.elim
      ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hmem : (e ⟨i.1 - m, by omega⟩ : Fq) ∈ rem := hV_sub (e ⟨i.1 - m, by omega⟩).2
    rw [hij] at hmem
    exact False.elim
      ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hval := congrArg Fin.val (e.injective (Subtype.ext hij))
    exact Fin.ext (by simp only at hval; omega)

private lemma add_pow_sub_pow_eq_sum_filter {p d' : ℕ} {R : Type*} [CommRing R]
    [CharP R p] (x u : R) :
    (x + u) ^ d' - u ^ d' =
      ∑ k ∈ (Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k),
        (d'.choose k : R) * u ^ (d' - k) * x ^ k := by
  rw [add_pow]
  have hsplit : Finset.range (d' + 1) = insert 0 (Finset.Icc 1 d') := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_left]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d') (fun k ↦ ¬ p ∣ d'.choose k)]
  have hzero : ∑ k ∈ (Finset.Icc 1 d').filter (fun k ↦ ¬ ¬ p ∣ d'.choose k),
      x ^ k * u ^ (d' - k) * (d'.choose k : R) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hdvd : p ∣ d'.choose k := by simpa using (Finset.mem_filter.mp hk).2
    simp [(CharP.cast_eq_zero_iff R p _).mpr hdvd]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_patternSet_eq_empty_of_sum_sub_pow_eq_zero {p r s d' : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (α' : Fin s → Fq) (a : Fin s → ZMod p) (ha : a ≠ 0)
    (hsub : ∀ ξ : Fq,
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α' i) ^ d' - (α' i) ^ d') = 0) :
    ∃ c : Fin s → ZMod p, patternSet B (X ^ d') α' c = ∅ := by
  let constVal : ZMod p := thueMorse B (∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ d')
  refine exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const B (X ^ d') α' a ha constVal
    fun ξ ↦ ?_
  have hconst_eval : ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (ξ + α' i) ^ d' =
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ d' := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ by ring) (hsub ξ)
  have htm := congrArg (thueMorse B) hconst_eval
  simp only [thueMorse_sum, ← Algebra.smul_def, thueMorse_smul] at htm
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    htm.trans (by simp [constVal, thueMorse_sum, ← Algebra.smul_def, thueMorse_smul])

/-- Emptiness of some monomial pattern set: if $1 \le d < q$,
$d' = d / \gcd(d, q) = \sum_{i=0}^{n-1} d_i p^i$ ($d_0 d_{n-1} \ne 0$, $0 \le d_i < p$),
$\prod_{i=0}^{n-1} (d_i + 1) \le p$, and $\prod_{i=0}^{n-1} (d_i + 1) \le s \le q$, then there
exist an injective $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ and $\underline{c} \in
\mathbb{F}_p^s$ such that $\mathcal{T}(\underline{c}, \mathcal{A}, X^d) = \emptyset$.
Proved under standard Lean axioms. -/
theorem monomial_exists_patternSet_eq_empty {p r s d n : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq) (hn : 1 ≤ n) (d_coeff : ℕ → ℕ)
    (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0) (hdn : d_coeff (n - 1) ≠ 0)
    (hd_rep : d / Nat.gcd d (Fintype.card Fq) = ∑ i ∈ Finset.range n, d_coeff i * p ^ i)
    (hprod_le : ∏ i ∈ Finset.range n, (d_coeff i + 1) ≤ p)
    (hs_ge : ∏ i ∈ Finset.range n, (d_coeff i + 1) ≤ s) (hs_le : s ≤ Fintype.card Fq) :
    ∃ α : Fin s → Fq, Function.Injective α ∧
      ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅ := by
  classical
  have hp : p.Prime := Fact.out
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  obtain ⟨j, _, _, hd_mul, _⟩ := gcd_card_fq_eq_pow B hd hdq
  set d' := d / Nat.gcd d (Fintype.card Fq)
  have hd'_pos : 1 ≤ d' := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [hd_rep, h0, Finset.sum_insert (by simp), pow_zero, mul_one]; omega
  let S := (Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k)
  let W := Submodule.span (ZMod p) ((fun k : ℕ ↦ (X : (ZMod p)[X]) ^ k) '' (S : Set ℕ))
  have hS_card : S.card = (∏ i ∈ Finset.range n, (d_coeff i + 1)) - 1 := by
    rw [card_filter_Icc_not_dvd_choose hd'_pos, hd_rep,
      prod_digits_succ_of_sum_digits hp.one_lt hn d_coeff hd_lt hdn]
  have hprod_ge2 : 2 ≤ ∏ i ∈ Finset.range n, (d_coeff i + 1) := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [h0, Finset.prod_insert (by simp)]
    have htail : 1 ≤ ∏ i ∈ Finset.Ico 1 n, (d_coeff i + 1) :=
      Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
    have hd0_ge : 1 ≤ d_coeff 0 := Nat.pos_of_ne_zero hd0
    nlinarith
  let m := min s p
  have hm_le : ∏ i ∈ Finset.range n, (d_coeff i + 1) ≤ m := le_min hs_ge hprod_le
  have hm_gt : S.card < m := by omega
  have hW_fin : Module.Finite (ZMod p) W :=
    FiniteDimensional.span_of_finite (ZMod p) (Set.Finite.image _ S.finite_toSet)
  have hW_finrank : Module.finrank (ZMod p) W ≤ S.card := by
    let Tset : Set (ZMod p)[X] := (fun k : ℕ ↦ (X : (ZMod p)[X]) ^ k) '' (S : Set ℕ)
    have hle1 : Module.finrank (ZMod p) W ≤ Tset.toFinset.card := finrank_span_le_card Tset
    have hT_eq : Tset.toFinset = S.image (fun k : ℕ ↦ (X : (ZMod p)[X]) ^ k) := by
      ext q; simp [Tset]
    rw [hT_eq] at hle1; exact hle1.trans Finset.card_image_le
  have hmem_W : ∀ u : ZMod p, (X + C u) ^ d' - C (u ^ d') ∈ W := fun u ↦ by
    have hC : (C (u ^ d') : (ZMod p)[X]) = (C u) ^ d' := map_pow C u d'
    have hbin : (X + C u) ^ d' - C (u ^ d') =
        ∑ k ∈ S, ((d'.choose k : ZMod p) * u ^ (d' - k)) • (X : (ZMod p)[X]) ^ k := by
      rw [hC, add_pow_sub_pow_eq_sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul]; simp only [← C_eq_natCast, map_mul, map_pow]
    rw [hbin]
    exact Submodule.sum_mem W fun k hk ↦
      Submodule.smul_mem W _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)
  let P : Fin m → W := fun k ↦ ⟨(X + C (k.1 : ZMod p)) ^ d' - C ((k.1 : ZMod p) ^ d'), hmem_W _⟩
  have hnot_li : ¬ LinearIndependent (ZMod p) P := fun hli ↦ by
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le; omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨b, hb_sum, k₀, hk₀⟩ := hnot_li
  obtain ⟨α', hα', hα'_val⟩ := exists_inj_extend_zmod (Fq := Fq) (m := m) (s := s)
    (min_le_right s p) (min_le_left s p) hs_le
  let a : Fin s → ZMod p := fun i ↦ if h : i.1 < m then b ⟨i.1, h⟩ else 0
  have ha : a ≠ 0 := fun h0 ↦ hk₀ <| by
    have := congrFun h0 ⟨k₀.1, lt_of_lt_of_le k₀.2 (min_le_left s p)⟩
    simpa [a, k₀.2] using this
  have hpoly_zero : ∑ k : Fin m, C (b k) * ((X + C (k.1 : ZMod p)) ^ d' -
      C ((k.1 : ZMod p) ^ d')) = 0 := by
    have hcoe := congrArg Subtype.val hb_sum
    simpa [P, Submodule.coe_sum, Submodule.coe_smul, Polynomial.smul_eq_C_mul] using hcoe
  have hsub_zero : ∀ ξ : Fq,
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α' i) ^ d' - (α' i) ^ d') = 0 := by
    intro ξ
    have hev := congrArg (Polynomial.eval ξ ∘ Polynomial.map (algebraMap (ZMod p) Fq)) hpoly_zero
    simp only [Function.comp_apply, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, map_pow] at hev
    let incl : Fin m → Fin s := Fin.castLE (min_le_left s p)
    have hincl : Function.Injective incl := fun x y h ↦
      Fin.ext (by simpa [incl] using congrArg Fin.val h)
    have hzero_out : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        i ∉ Finset.univ.image incl →
          algebraMap (ZMod p) Fq (a i) * ((ξ + α' i) ^ d' - (α' i) ^ d') = 0 := by
      intro i _ hnot
      have him : ¬ i.1 < m := fun hlt ↦
        hnot (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [a, him]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero_out,
      Finset.sum_image (fun x _ y _ h ↦ hincl h)]
    have hterm_eq : ∀ k : Fin m,
        algebraMap (ZMod p) Fq (a (incl k)) * ((ξ + α' (incl k)) ^ d' - (α' (incl k)) ^ d') =
          algebraMap (ZMod p) Fq (b k) *
            ((ξ + algebraMap (ZMod p) Fq (k.1 : ZMod p)) ^ d' -
              (algebraMap (ZMod p) Fq (k.1 : ZMod p)) ^ d') := fun k ↦ by
      have ha_eq : a (incl k) = b k := by simp [a, incl, k.2]
      have hα_eq : α' (incl k) = algebraMap (ZMod p) Fq (k.1 : ZMod p) := by
        simpa [incl] using hα'_val (incl k) k.2
      rw [ha_eq, hα_eq]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k]
    exact hev
  obtain ⟨c, hc⟩ := exists_patternSet_eq_empty_of_sum_sub_pow_eq_zero B α' a ha hsub_zero
  let α : Fin s → Fq := fun i ↦ (iterateFrobeniusEquiv Fq p j).symm (α' i)
  have hα : Function.Injective α := fun i₁ i₂ h ↦
    hα' ((iterateFrobeniusEquiv Fq p j).symm.injective h)
  have hα_pow : (fun i ↦ (α i) ^ (p ^ j)) = α' := funext fun i ↦ by
    simp [α, ← iterateFrobeniusEquiv_def Fq p j]
  refine ⟨α, hα, c, ?_⟩
  rw [hd_mul, patternSet_X_pow_mul_prime_pow_eq_empty_iff, hα_pow]
  exact hc

/-- Base-`p` `Nat.digits` corollary of `monomial_exists_patternSet_eq_empty`.
Proved under standard Lean axioms. -/
theorem monomial_exists_patternSet_eq_empty_digits {p r s d : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdq : d < Fintype.card Fq)
    (hprod_le : ((p.digits (d / Nat.gcd d (Fintype.card Fq))).map (· + 1)).prod ≤ p)
    (hs_ge : ((p.digits (d / Nat.gcd d (Fintype.card Fq))).map (· + 1)).prod ≤ s)
    (hs_le : s ≤ Fintype.card Fq) :
    ∃ α : Fin s → Fq, Function.Injective α ∧
      ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅ := by
  obtain ⟨hn, hd_lt, hd0, hdn, hd_rep, hprod_eq⟩ := digits_data_of_div_gcd B hd hdq
  rw [← hprod_eq] at hprod_le hs_ge
  exact monomial_exists_patternSet_eq_empty B hd hdq hn _ hd_lt hd0 hdn hd_rep hprod_le
    hs_ge hs_le

/-- Universal emptiness for large pattern length along monomials: for any $1 \le d < q$ with
$s > \bigl(\prod_{i=0}^{n-1} (d_i + 1) - 1\bigr) r$ and any $\alpha : \mathrm{Fin}\; s \to
\mathbb{F}_q$ (generalizing the injective $s \le q$ case), there exists $\underline{c} \in
\mathbb{F}_p^s$ such that $\mathcal{T}(\underline{c}, \mathcal{A}, X^d) = \emptyset$.
Proved under standard Lean axioms. -/
theorem monomial_exists_patternSet_eq_empty_of_injective {p r s d n : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd : 1 ≤ d) (hdq : d < Fintype.card Fq)
    (hn : 1 ≤ n) (d_coeff : ℕ → ℕ) (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hdn : d_coeff (n - 1) ≠ 0)
    (hd_rep : d / Nat.gcd d (Fintype.card Fq) = ∑ i ∈ Finset.range n, d_coeff i * p ^ i)
    (hs_gt : (∏ i ∈ Finset.range n, (d_coeff i + 1) - 1) * r < s)
    (α : Fin s → Fq) :
    ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅ := by
  classical
  have hp : p.Prime := Fact.out
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  obtain ⟨j, _, _, hd_mul, _⟩ := gcd_card_fq_eq_pow B hd hdq
  set d' := d / Nat.gcd d (Fintype.card Fq)
  have hd'_pos : 1 ≤ d' := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [hd_rep, h0, Finset.sum_insert (by simp), pow_zero, mul_one]; omega
  let α' : Fin s → Fq := fun i ↦ (α i) ^ (p ^ j)
  let S := (Finset.Icc 1 d').filter (fun k ↦ ¬ p ∣ d'.choose k)
  have hS_card : S.card = (∏ i ∈ Finset.range n, (d_coeff i + 1)) - 1 := by
    rw [card_filter_Icc_not_dvd_choose hd'_pos, hd_rep,
      prod_digits_succ_of_sum_digits hp.one_lt hn d_coeff hd_lt hdn]
  let v : Fin s → (S × Fin r → ZMod p) := fun i x ↦
    B.repr (dualBasisSum B * (α' i) ^ (d' - x.1.1)) x.2
  have hfinrank : Module.finrank (ZMod p) (S × Fin r → ZMod p) = S.card * r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin]
  have hnot_li : ¬ LinearIndependent (ZMod p) v := fun hli ↦ by
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfinrank, hS_card] at hcard_le; omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨a, ha_sum, i₀, hi₀⟩ := hnot_li
  have ha : a ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
  have hcoeff_zero : ∀ k ∈ S,
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ (d' - k) = 0 := by
    intro k hk
    have hrepr_zero : ∀ t : Fin r,
        B.repr (∑ i : Fin s, a i • (dualBasisSum B * (α' i) ^ (d' - k))) t = 0 := fun t ↦ by
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      have hcoord := congrFun ha_sum (⟨k, hk⟩, t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      simpa [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] using hcoord
    have hsum_fq : ∑ i : Fin s, a i • (dualBasisSum B * (α' i) ^ (d' - k)) = 0 :=
      B.repr.injective (Finsupp.ext fun t ↦ by simpa using hrepr_zero t)
    have hmul_zero : dualBasisSum B *
        ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ (d' - k) = 0 := by
      rw [Finset.mul_sum, ← hsum_fq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]; ring
    exact (mul_eq_zero.mp hmul_zero).resolve_left (dualBasisSum_ne_zero B)
  have hsub_zero : ∀ ξ : Fq,
      ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α' i) ^ d' - (α' i) ^ d') = 0 := by
    intro ξ
    calc ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α' i) ^ d' - (α' i) ^ d')
        = ∑ i : Fin s, ∑ k ∈ S,
            ((d'.choose k : Fq) * ξ ^ k) *
              (algebraMap (ZMod p) Fq (a i) * (α' i) ^ (d' - k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_pow_sub_pow_eq_sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ S, ((d'.choose k : Fq) * ξ ^ k) *
            ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * (α' i) ^ (d' - k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun k hk ↦ by rw [hcoeff_zero k hk, mul_zero]
  obtain ⟨c, hc⟩ := exists_patternSet_eq_empty_of_sum_sub_pow_eq_zero B α' a ha hsub_zero
  refine ⟨c, ?_⟩
  rw [hd_mul, patternSet_X_pow_mul_prime_pow_eq_empty_iff]
  exact hc

/-- Base-`p` `Nat.digits` corollary of `monomial_exists_patternSet_eq_empty_of_injective`,
holding for all $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ whenever
$s > (\prod (d_i + 1) - 1) r$. Proved under standard Lean axioms. -/
theorem monomial_exists_patternSet_eq_empty_of_injective_digits {p r s d : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (hd : 1 ≤ d) (hdq : d < Fintype.card Fq)
    (hs_gt : (((p.digits (d / Nat.gcd d (Fintype.card Fq))).map (· + 1)).prod - 1) * r < s)
    (α : Fin s → Fq) :
    ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅ := by
  obtain ⟨hn, hd_lt, hd0, hdn, hd_rep, hprod_eq⟩ := digits_data_of_div_gcd B hd hdq
  rw [← hprod_eq] at hs_gt
  exact monomial_exists_patternSet_eq_empty_of_injective B hd hdq hn _ hd_lt hd0 hdn
    hd_rep hs_gt α

end MonomialTheoremPart2And3

section MonomialCorollaryAndNormality

private lemma small_degree_setup {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdp : d < p) :
    d < Fintype.card Fq ∧ Nat.gcd d (Fintype.card Fq) = 1 := by
  have hp : p.Prime := Fact.out
  have hr : 1 ≤ r := one_le_finrank_of_basis B
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  have hdq : d < Fintype.card Fq := by
    rw [hcard]; exact lt_of_lt_of_le hdp (Nat.le_self_pow (by omega) p)
  have hndvd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd hdp
  have hcop : Nat.Coprime d (Fintype.card Fq) := by
    rw [hcard]; exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right r
  exact ⟨hdq, hcop⟩

/-- Small-degree monomial bound: for $1 \le d < p$ and $1 \le s \le d$,
$\bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, X^d)| - p^{r - s} \bigr| \le (d - 1) q^{1/2}$
for every injective $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ and $\underline{c} \in
\mathbb{F}_p^s$. Proved under standard Lean axioms. -/
theorem corollary_monomial_dichotomy_bound {p r s d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdp : d < p) (hs : 1 ≤ s) (hsd : s ≤ d) (α : Fin s → Fq)
    (hα : Function.Injective α) (c : Fin s → ZMod p) :
    |(patternSet B (X ^ d) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  obtain ⟨hdq, hgcd⟩ := small_degree_setup B hd hdp
  have hbound := monomial_patternSet_bound B hd hdq (n := 1) (by decide) (fun _ ↦ d)
    (fun _ _ ↦ hdp) (by omega) (by simp [hgcd]) hs α hα c (Or.inl hsd)
  simpa [hgcd] using hbound

/-- Small-degree monomial emptiness: for $1 \le d < p$ and $d < s \le q$, there exist an injective
$\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ and $\underline{c} \in \mathbb{F}_p^s$ such that
$\mathcal{T}(\underline{c}, \mathcal{A}, X^d) = \emptyset$.
Proved under standard Lean axioms. -/
theorem corollary_monomial_dichotomy_empty {p r s d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdp : d < p) (hds : d < s) (hsq : s ≤ Fintype.card Fq) :
    ∃ α : Fin s → Fq, Function.Injective α ∧
      ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅ := by
  obtain ⟨hdq, hgcd⟩ := small_degree_setup B hd hdp
  exact monomial_exists_patternSet_eq_empty B hd hdq (n := 1) (by decide) (fun _ ↦ d)
    (fun _ _ ↦ hdp) (by omega) (by omega) (by simp [hgcd]) (by simp; omega) (by simp; omega) hsq

/-- Combined small-degree monomial dichotomy for $1 \le d < p$.
Proved under standard Lean axioms. -/
theorem corollary_monomial_dichotomy {p r d : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hd : 1 ≤ d) (hdp : d < p) :
    (∀ (s : ℕ), 1 ≤ s → s ≤ d → ∀ (α : Fin s → Fq), Function.Injective α →
      ∀ (c : Fin s → ZMod p),
        |(patternSet B (X ^ d) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
          ((d : ℝ) - 1) * Real.sqrt (Fintype.card Fq)) ∧
    (∀ (s : ℕ), d < s → s ≤ Fintype.card Fq →
      ∃ α : Fin s → Fq, Function.Injective α ∧
        ∃ c : Fin s → ZMod p, patternSet B (X ^ d) α c = ∅) :=
  ⟨fun _ hs hsd α hα c ↦ corollary_monomial_dichotomy_bound B hd hdp hs hsd α hα c,
    fun _ hds hsq ↦ corollary_monomial_dichotomy_empty B hd hdp hds hsq⟩

/-- Uniform $r$-normality for monomials $X^d$: for fixed $p, j, n, (d_i)_{i<n}, s$ with
$0 \le d_i < p$, $d_0 \ne 0$, and $s$ satisfying the repaired bound condition,
$|\mathcal{T}(\underline{c}, \mathcal{A}, X^d)| / p^{r - s} \to 1$ uniformly over all
$(\mathbb{F}_{p^r}, \mathcal{B}, \mathcal{A}, \underline{c})$ as $r \to \infty$.
Proved under standard Lean axioms. -/
theorem monomial_r_normality_uniform.{u} {p j n s : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (d_coeff : ℕ → ℕ)
    (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hs : 1 ≤ s)
    (hs_cond : s ≤ d_coeff 0 ∨
      2 ≤ n ∧ ∃ (m k : ℕ), 1 ≤ m ∧ m + k ≤ n - 1 ∧
        (∀ i, m ≤ i → i < m + k → d_coeff i = p - 1) ∧
        s ≤ (d_coeff (m + k) + 1) * p ^ k ∧
        p ^ m * (s - 1) ≤ (∑ i ∈ Finset.range n, d_coeff i * p ^ i) -
          ((∑ i ∈ Finset.range n, d_coeff i * p ^ i) - d_coeff 0) / p - 1) :
    let d := (∑ i ∈ Finset.range n, d_coeff i * p ^ i) * p ^ j
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in Filter.atTop,
      ∀ {Fq : Type u} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
        (B : Module.Basis (Fin r) (ZMod p) Fq) (α : Fin s → Fq),
        Function.Injective α → ∀ (c : Fin s → ZMod p),
          |((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| < ε := by
  intro d ε hε
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  set d' := ∑ i ∈ Finset.range n, d_coeff i * p ^ i
  obtain ⟨hd'_mod, _⟩ := sum_digits_div_base_eq hp.one_lt hn d_coeff hd_lt
  have hd'_lt_pn : d' < p ^ n := sum_digits_lt_pow hp.one_lt d_coeff hd_lt
  have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 ↦ by
    change (∑ i ∈ Finset.range n, d_coeff i * p ^ i) = 0 at h0
    rw [h0, Nat.zero_mod] at hd'_mod; exact hd0 hd'_mod.symm
  have hd_pos : 1 ≤ d := Nat.mul_pos hd'_pos (pow_pos hp.pos j)
  have hndvd : ¬ p ∣ d' := by rw [Nat.dvd_iff_mod_eq_zero, hd'_mod]; exact hd0
  have hsqrt_gt : 1 < Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hp.one_lt)
  let C : ℝ := ((d' : ℝ) - 1) * (p : ℝ) ^ s
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (C / ε) hsqrt_gt
  rw [Filter.eventually_atTop]
  refine ⟨max (n + j) N₁, fun r hr {Fq} _ _ _ B α hα c ↦ ?_⟩
  have hnj : n + j ≤ r := le_trans (le_max_left _ _) hr
  have hN₁r : N₁ ≤ r := le_trans (le_max_right _ _) hr
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  have hdq : d < Fintype.card Fq := by
    rw [hcard]
    calc d = d' * p ^ j := rfl
      _ < p ^ n * p ^ j := Nat.mul_lt_mul_of_pos_right hd'_lt_pn (pow_pos hp.pos j)
      _ = p ^ (n + j) := (pow_add p n j).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hnj
  have hgcd : Nat.gcd d (Fintype.card Fq) = p ^ j := by
    rw [hcard]
    have hpr : p ^ r = p ^ (r - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [show d = d' * p ^ j from rfl, hpr, Nat.gcd_mul_right]
    rw [(hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _ |>.gcd_eq_one, one_mul]
  have hd_div : d / Nat.gcd d (Fintype.card Fq) = d' := by
    rw [hgcd, Nat.mul_div_cancel _ (pow_pos hp.pos j)]
  have hbound := monomial_patternSet_bound B hd_pos hdq hn d_coeff hd_lt hd0
    (by rw [hd_div]) hs α hα c (by simpa [hd_div] using hs_cond)
  have hprs_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by positivity
  have hdiv_err : |((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| ≤
      ((d' : ℝ) - 1) * Real.sqrt (Fintype.card Fq) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
    have hsub : ((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1 =
        (((patternSet B (X ^ d) α c).card : ℝ) - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by field_simp
    rw [hsub, abs_div, abs_of_pos hprs_pos]
    have hd'_real : (d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) = d' := by
      rw [hgcd, show d = d' * p ^ j from rfl]; push_cast
      rw [mul_div_cancel_right₀ _ (by positivity)]
    rw [hd'_real] at hbound
    exact div_le_div_of_nonneg_right hbound hprs_pos.le
  have hsqrt_pow : Real.sqrt (Fintype.card Fq) = (Real.sqrt p) ^ r := by
    rw [hcard]; push_cast
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_eq : (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) =
      (Real.sqrt p) ^ r * (Real.sqrt p) ^ r / (p : ℝ) ^ s := by
    rw [zpow_sub₀ hp_ne, zpow_natCast, zpow_natCast, ← mul_pow,
      Real.mul_self_sqrt hp_pos.le]
  have hrhs_eq : ((d' : ℝ) - 1) * Real.sqrt (Fintype.card Fq) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) =
      C / (Real.sqrt p) ^ r := by
    rw [hsqrt_pow, hpow_eq]
    have hsqrt_ne : (Real.sqrt p) ^ r ≠ 0 := by positivity
    dsimp [C]; field_simp
  rw [hrhs_eq] at hdiv_err
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hd'1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd'_pos
    have hps : (0 : ℝ) ≤ (p : ℝ) ^ s := by positivity
    nlinarith
  calc |((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1|
      ≤ C / (Real.sqrt p) ^ r := hdiv_err
    _ ≤ C / (Real.sqrt p) ^ N₁ :=
        div_le_div_of_nonneg_left hC_nonneg (by positivity) (pow_le_pow_right₀ hsqrt_gt.le hN₁r)
    _ < ε := (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hε).mp hN₁; linarith)

/-- `Filter.Tendsto` formulation of monomial $r$-normality for $0 \le d_i < p$, $d_0 \ne 0$,
and $s$ satisfying the repaired bound condition. Proved under standard Lean axioms. -/
theorem tendsto_card_patternSet_div_r_normality.{u} {p j n s : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (d_coeff : ℕ → ℕ)
    (hd_lt : ∀ i < n, d_coeff i < p) (hd0 : d_coeff 0 ≠ 0)
    (hs : 1 ≤ s)
    (hs_cond : s ≤ d_coeff 0 ∨
      2 ≤ n ∧ ∃ (m k : ℕ), 1 ≤ m ∧ m + k ≤ n - 1 ∧
        (∀ i, m ≤ i → i < m + k → d_coeff i = p - 1) ∧
        s ≤ (d_coeff (m + k) + 1) * p ^ k ∧
        p ^ m * (s - 1) ≤ (∑ i ∈ Finset.range n, d_coeff i * p ^ i) -
          ((∑ i ∈ Finset.range n, d_coeff i * p ^ i) - d_coeff 0) / p - 1)
    (Fq : ℕ → Type u) [∀ r, Field (Fq r)] [∀ r, Fintype (Fq r)]
    [∀ r, Algebra (ZMod p) (Fq r)]
    (B : ∀ r : ℕ, 1 ≤ r → Module.Basis (Fin r) (ZMod p) (Fq r))
    (α : ∀ r : ℕ, Fin s → Fq r) (hα : ∀ᶠ r in Filter.atTop, Function.Injective (α r))
    (c : ℕ → Fin s → ZMod p) :
    let d := (∑ i ∈ Finset.range n, d_coeff i * p ^ i) * p ^ j
    Filter.Tendsto
      (fun r : ℕ ↦ if hr : 1 ≤ r then
        ((patternSet (B r hr) (X ^ d) (α r) (c r)).card : ℝ) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) else 0)
      Filter.atTop (nhds 1) := by
  intro d
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (monomial_r_normality_uniform.{u} (j := j) hn d_coeff hd_lt hd0 hs hs_cond ε
    hε).and (hα.and (Filter.eventually_ge_atTop 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun r hr ↦ ?_⟩
  obtain ⟨hbound, hinj, hr1⟩ := hN r hr
  rw [Real.dist_eq]
  simpa only [hr1, ↓reduceDIte] using hbound (B r hr1) (α r) hinj (c r)

/-- Uniform $p$-normality for monomials $X^d$: for fixed $d, r, s$ with
$1 \le s \le \min(d, \lfloor (r - 1)/2 \rfloor)$,
$|\mathcal{T}(\underline{c}, \mathcal{A}, X^d)| / p^{r - s} \to 1$ uniformly over all
$(\mathbb{F}_{p^r}, \mathcal{B}, \mathcal{A}, \underline{c})$ as $p \to \infty$.
Proved under standard Lean axioms. -/
theorem monomial_p_normality_uniform.{u} {d r s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d) (hsr : s ≤ (r - 1) / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in Filter.atTop, ∀ [Fact p.Prime]
      {Fq : Type u} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
      (B : Module.Basis (Fin r) (ZMod p) Fq) (α : Fin s → Fq),
      Function.Injective α → ∀ (c : Fin s → ZMod p),
        |((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| < ε := by
  intro ε hε
  have h2s : 2 * s + 1 ≤ r := by
    have : s * 2 ≤ r - 1 := (Nat.le_div_iff_mul_le (by decide)).mp hsr; omega
  let M : ℕ := Nat.ceil ((d : ℝ) / ε)
  rw [Filter.eventually_atTop]
  refine ⟨max (d + 1) (M ^ 2 + 1), fun p hp _ {Fq} _ _ _ B α hα c ↦ ?_⟩
  have hdp : d < p := by omega
  have hpM : M ^ 2 + 1 ≤ p := le_trans (le_max_right _ _) hp
  have hbound := corollary_monomial_dichotomy_bound B hd hdp hs hsd α hα c
  have hcard : Fintype.card Fq = p ^ r := card_fq_eq_pow B
  have hs_le_r : s ≤ r := by omega
  have hzpow : (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) = (p : ℝ) ^ (r - s) := by
    rw [← Int.ofNat_sub hs_le_r, zpow_natCast]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hprs_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by positivity
  have hdiv_err : |((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| ≤
      ((d : ℝ) - 1) * Real.sqrt (p ^ r) / (p : ℝ) ^ (r - s) := by
    have hsub : ((patternSet B (X ^ d) α c).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1 =
        (((patternSet B (X ^ d) α c).card : ℝ) - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by field_simp
    rw [hsub, abs_div, abs_of_pos hprs_pos, ← hzpow]
    have hbound' : |((patternSet B (X ^ d) α c).card : ℝ) - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
        ((d : ℝ) - 1) * Real.sqrt ((p : ℝ) ^ r) := by simpa [hcard] using hbound
    exact div_le_div_of_nonneg_right hbound' hprs_pos.le
  have hsqrt_le : Real.sqrt ((p : ℝ) ^ r) * Real.sqrt p ≤ (p : ℝ) ^ (r - s) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_succ]
    have hmul_le : (p : ℝ) ^ (r + 1) ≤ ((p : ℝ) ^ (r - s)) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).pos) (by omega)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hmul_le⟩
  have hfrac_le : Real.sqrt ((p : ℝ) ^ r) / (p : ℝ) ^ (r - s) ≤ 1 / Real.sqrt p := by
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hp_pos), one_mul]; exact hsqrt_le
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have herr_p : ((d : ℝ) - 1) * Real.sqrt (p ^ r) / (p : ℝ) ^ (r - s) ≤
      ((d : ℝ) - 1) / Real.sqrt p := by
    calc ((d : ℝ) - 1) * Real.sqrt (p ^ r) / (p : ℝ) ^ (r - s)
        = ((d : ℝ) - 1) * (Real.sqrt (p ^ r) / (p : ℝ) ^ (r - s)) := by ring
      _ ≤ ((d : ℝ) - 1) * (1 / Real.sqrt p) := mul_le_mul_of_nonneg_left hfrac_le hd1
      _ = ((d : ℝ) - 1) / Real.sqrt p := by ring
  have hsqrt_gt : (d : ℝ) / ε < Real.sqrt p := by
    have hM_ge : (d : ℝ) / ε ≤ M := Nat.le_ceil _
    have hnonneg : 0 ≤ (d : ℝ) / ε := by positivity
    have hM_sq : ((M : ℝ) ^ 2) < (p : ℝ) := by exact_mod_cast (show M ^ 2 < p by omega)
    have hsq_lt : ((d : ℝ) / ε) ^ 2 < (p : ℝ) :=
      lt_of_le_of_lt (by nlinarith) hM_sq
    calc (d : ℝ) / ε = Real.sqrt (((d : ℝ) / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hlt_eps : ((d : ℝ) - 1) / Real.sqrt p < ε := by
    have h1 : ((d : ℝ) - 1) / Real.sqrt p < (d : ℝ) / Real.sqrt p :=
      div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hp_pos)
    have h2 : (d : ℝ) / Real.sqrt p < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hp_pos), mul_comm]
      exact (div_lt_iff₀ hε).mp hsqrt_gt
    exact lt_trans h1 h2
  exact lt_of_le_of_lt (hdiv_err.trans herr_p) hlt_eps

/-- `Filter.Tendsto` formulation of monomial $p$-normality over `{p : ℕ // p.Prime}`.
Proved under standard Lean axioms. -/
theorem tendsto_card_patternSet_div_p_normality.{u} {d r s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d) (hsr : s ≤ (r - 1) / 2)
    (Fq : {p : ℕ // p.Prime} → Type u) [∀ p, Field (Fq p)] [∀ p, Fintype (Fq p)]
    [∀ p, Algebra (ZMod p.1) (Fq p)]
    (B : ∀ p : {p : ℕ // p.Prime}, Module.Basis (Fin r) (ZMod p.1) (Fq p))
    (α : ∀ p : {p : ℕ // p.Prime}, Fin s → Fq p)
    (hα : ∀ p : {p : ℕ // p.Prime}, Function.Injective (α p))
    (c : ∀ p : {p : ℕ // p.Prime}, Fin s → ZMod p.1) :
    Filter.Tendsto
      (fun p : {p : ℕ // p.Prime} ↦ ((patternSet (B p) (X ^ d) (α p) (c p)).card : ℝ) /
        ((p.1 : ℕ) : ℝ) ^ ((r : ℤ) - (s : ℤ)))
      Filter.atTop (nhds 1) := by
  have _ : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (monomial_p_normality_uniform hd hs hsd hsr ε hε)
  obtain ⟨P, hNP, hP_prime⟩ := Nat.exists_infinite_primes N
  refine ⟨⟨P, hP_prime⟩, fun p hp ↦ ?_⟩
  have hp_ge : N ≤ p.1 := le_trans hNP hp
  have _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Real.dist_eq]
  exact hN p.1 hp_ge (B p) (α p) (hα p) (c p)

end MonomialCorollaryAndNormality

end Papers.arxiv_2106_12218
