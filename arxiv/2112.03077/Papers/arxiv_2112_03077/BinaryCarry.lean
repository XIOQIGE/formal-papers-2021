module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary Carry Propagation and Dyadic Partitions (`arXiv:2112.03077`)

This module establishes the foundational binary digital arithmetic, canonical set-bit exponent
indexing, carry-propagation key lemma, and greedy monotone dyadic partition lemmas for Kaneko and
Stoll's *Products of integers with few nonzero digits* (`main.tex`,
`arXiv:2112.03077`).

## Main declarations

* Digital and multiplicative inequalities on `Nat.popcount`:
  `NumberTheory.FewNonzeroDigits.popcount_eq_count_nonzero_digits_two`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_le`,
  `NumberTheory.FewNonzeroDigits.popcount_sum_two_pow_le`,
  `NumberTheory.FewNonzeroDigits.popcount_mul_ge_two`,
  `NumberTheory.FewNonzeroDigits.popcount_add_mul_two_pow_eq`,
  `NumberTheory.FewNonzeroDigits.odd_dvd_two_pow_iff`.
* Canonical strictly increasing bit-exponent map `NumberTheory.FewNonzeroDigits.bitExp`:
  `NumberTheory.FewNonzeroDigits.bitExp_def`, `NumberTheory.FewNonzeroDigits.bitExp_strictMono`,
  `NumberTheory.FewNonzeroDigits.bitExp_mono`, `NumberTheory.FewNonzeroDigits.bitExp_lt_iff_lt`,
  `NumberTheory.FewNonzeroDigits.bitExp_le_iff_le`,
  `NumberTheory.FewNonzeroDigits.sum_two_pow_bitExp`,
  `NumberTheory.FewNonzeroDigits.bitExp_zero_of_odd`,
  `NumberTheory.FewNonzeroDigits.lt_two_pow_one_add_bitExp_last`,
  `NumberTheory.FewNonzeroDigits.bitExp_pos_of_odd_of_pos`.
* Carry-propagation key lemma and sharpness witness:
  `NumberTheory.FewNonzeroDigits.keylemma`,
  `NumberTheory.FewNonzeroDigits.le_add_card_sub_two_of_popcount_sum_two_pow_eq_one`,
  `NumberTheory.FewNonzeroDigits.exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one`,
  `NumberTheory.FewNonzeroDigits.keylemma_sharpness_witness`.
* Greedy monotone dyadic partitions:
  `NumberTheory.FewNonzeroDigits.exists_greedy_dyadic_split`,
  `NumberTheory.FewNonzeroDigits.exists_greedy_dyadic_split_mem`.

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  *  (L109, L118) — `popcount_eq_count_nonzero_digits_two`,
    `popcount_mul_le`, `popcount_sum_two_pow_le`, `popcount_mul_ge_two`,
    `popcount_add_mul_two_pow_eq`, `odd_dvd_two_pow_iff`
  * Canonical binary support exponents — `bitExp`, `bitExp_def`, `bitExp_strictMono`,
    `bitExp_mono`, `bitExp_lt_iff_lt`, `bitExp_le_iff_le`, `sum_two_pow_bitExp`,
    `bitExp_zero_of_odd`, `lt_two_pow_one_add_bitExp_last`, `bitExp_pos_of_odd_of_pos`
  *  (L181–195) — `keylemma`,
    `le_add_card_sub_two_of_popcount_sum_two_pow_eq_one`,
    `exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one`, `keylemma_sharpness_witness`
  * Greedy monotone dyadic partitions for multi-bit decompositions —
    `exists_greedy_dyadic_split`, `exists_greedy_dyadic_split_mem`

## Formalization Notes

None.
-/

public section

namespace NumberTheory.FewNonzeroDigits

/-! ### Binary digits, submultiplicativity, and divisibility -/

private theorem sum_eq_length_filter_ne_zero :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → L.sum = (L.filter (· ≠ 0)).length
  | [], _ => by simp
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have htail : ∀ x ∈ L, x < 2 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have ih := sum_eq_length_filter_ne_zero htail
    interval_cases d
    · simp [ih]
    · simp [ih, Nat.add_comm]

/-- The binary Hamming weight `n.popcount` equals the number of nonzero base-`2` digits of `n`. -/
theorem popcount_eq_count_nonzero_digits_two (n : ℕ) :
    n.popcount = ((Nat.digits 2 n).filter (· ≠ 0)).length := by
  rw [Nat.popcount_eq_sum_digits_two]
  exact sum_eq_length_filter_ne_zero fun d hd ↦ Nat.digits_lt_base (by omega) hd

/-- A finite sum of powers of `2` indexed by `s` has binary Hamming weight at most `s.card`. -/
theorem popcount_sum_two_pow_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    (∑ i ∈ s, 2 ^ c i).popcount ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc
      (2 ^ c a + ∑ i ∈ s, 2 ^ c i).popcount
          ≤ (2 ^ c a).popcount + (∑ i ∈ s, 2 ^ c i).popcount := Nat.popcount_add_le _ _
      _ = 1 + (∑ i ∈ s, 2 ^ c i).popcount := by rw [Nat.popcount_two_pow]
      _ ≤ 1 + s.card := Nat.add_le_add_left ih 1
      _ = s.card + 1 := Nat.add_comm 1 s.card

/-- Binary Hamming weight is submultiplicative: `(a * b).popcount ≤ a.popcount * b.popcount`. -/
theorem popcount_mul_le (a b : ℕ) : (a * b).popcount ≤ a.popcount * b.popcount := by
  have hmul :
      a * b = ∑ p ∈ Finset.equivBitIndices a ×ˢ Finset.equivBitIndices b, 2 ^ (p.1 + p.2) := by
    calc
      a * b = (∑ i ∈ Finset.equivBitIndices a, 2 ^ i) *
          (∑ j ∈ Finset.equivBitIndices b, 2 ^ j) := by
            rw [Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow,
              Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow]
      _ = ∑ i ∈ Finset.equivBitIndices a, ∑ j ∈ Finset.equivBitIndices b, 2 ^ (i + j) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
      _ = ∑ p ∈ Finset.equivBitIndices a ×ˢ Finset.equivBitIndices b, 2 ^ (p.1 + p.2) := by
            rw [← Finset.sum_product']
  rw [hmul]
  calc
    (∑ p ∈ Finset.equivBitIndices a ×ˢ Finset.equivBitIndices b, 2 ^ (p.1 + p.2)).popcount
        ≤ (Finset.equivBitIndices a ×ˢ Finset.equivBitIndices b).card :=
          popcount_sum_two_pow_le _ _
    _ = (Finset.equivBitIndices a).card * (Finset.equivBitIndices b).card :=
          Finset.card_product _ _
    _ = a.popcount * b.popcount := by rw [← Nat.popcount_def, ← Nat.popcount_def]

/-- Multiplying a number `b` with `2 ≤ b.popcount` by any positive integer `x` yields a product
with at least two `1`-bits. -/
theorem popcount_mul_ge_two {x b : ℕ} (hx : 0 < x) (hb : 2 ≤ b.popcount) :
    2 ≤ (x * b).popcount := by
  have hb0 : 0 < b := Nat.popcount_pos_iff.mp (by omega)
  have hxb0 : 0 < x * b := Nat.mul_pos hx hb0
  have hpos : 0 < (x * b).popcount := Nat.popcount_pos_iff.mpr hxb0
  by_contra hlt
  have heq1 : (x * b).popcount = 1 := by omega
  obtain ⟨k, hk⟩ := Nat.popcount_eq_one_iff.mp heq1
  have hdvd : b ∣ 2 ^ k := ⟨x, by rw [Nat.mul_comm, hk]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hbp : b.popcount = 1 := by rw [hj, Nat.popcount_two_pow]
  omega

/-- If `x < 2 ^ k`, then `x` and `2 ^ k * y` have disjoint binary supports, so
`(x + 2 ^ k * y).popcount = x.popcount + y.popcount`. -/
theorem popcount_add_mul_two_pow_eq {k x y : ℕ} (hx : x < 2 ^ k) :
    (x + 2 ^ k * y).popcount = x.popcount + y.popcount := by
  have hdisj : Disjoint (Finset.equivBitIndices x) (Finset.equivBitIndices (2 ^ k * y)) := by
    rw [Finset.disjoint_left]
    intro i hix hiy
    rw [Finset.equivBitIndices_apply, List.mem_toFinset] at hix hiy
    have hlt : 2 ^ i < 2 ^ k := (Nat.two_pow_le_of_mem_bitIndices hix).trans_lt hx
    have hik : i < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
    rw [Nat.bitIndices_two_pow_mul, List.mem_map] at hiy
    obtain ⟨j, -, rfl⟩ := hiy
    omega
  have hland : x &&& (2 ^ k * y) = 0 := Nat.disjoint_equivBitIndices_iff.mp hdisj
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow_mul]

/-- The only odd divisor of a power of `2` is `1`. -/
theorem odd_dvd_two_pow_iff {d k : ℕ} (hd : Odd d) : d ∣ 2 ^ k ↔ d = 1 := by
  constructor
  · intro hdvd
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases j with _ | j
    · simpa using hj
    · exfalso
      have heven : Even d := by
        rw [hj, pow_succ']
        exact even_two_mul _
      exact (Nat.not_even_iff_odd.mpr hd) heven
  · rintro rfl
    exact one_dvd _

/-! ### Canonical bit-exponent map -/

/-- The `i`-th `1`-bit exponent of `n : ℕ` in strictly increasing order, extracted from
`n.bitIndices`. -/
def bitExp (n : ℕ) (i : Fin n.popcount) : ℕ :=
  n.bitIndices[i.1]'((Nat.popcount_eq_length_bitIndices n) ▸ i.isLt)

/-- Definitional expansion of `bitExp` as indexing into `n.bitIndices`. -/
theorem bitExp_def (n : ℕ) (i : Fin n.popcount) :
    bitExp n i = n.bitIndices[i.1]'((Nat.popcount_eq_length_bitIndices n) ▸ i.isLt) := by
  rfl

/-- The canonical bit-exponent map `bitExp n` is strictly increasing. -/
theorem bitExp_strictMono (n : ℕ) : StrictMono (bitExp n) := by
  intro i j hij
  simp only [bitExp_def]
  exact Nat.bitIndices_sorted.getElem_lt_getElem_of_lt hij

/-- The canonical bit-exponent map `bitExp n` is monotone. -/
theorem bitExp_mono (n : ℕ) : Monotone (bitExp n) :=
  (bitExp_strictMono n).monotone

/-- Strict inequality on `bitExp n` reduces to strict inequality on indices. -/
@[simp, grind =]
theorem bitExp_lt_iff_lt {n : ℕ} {i j : Fin n.popcount} : bitExp n i < bitExp n j ↔ i < j :=
  (bitExp_strictMono n).lt_iff_lt

/-- Inequality on `bitExp n` reduces to inequality on indices. -/
@[simp, grind =]
theorem bitExp_le_iff_le {n : ℕ} {i j : Fin n.popcount} : bitExp n i ≤ bitExp n j ↔ i ≤ j :=
  (bitExp_strictMono n).le_iff_le

/-- Summing `2 ^ bitExp n i` over `i : Fin n.popcount` recovers `n`. -/
@[simp]
theorem sum_two_pow_bitExp (n : ℕ) : ∑ i : Fin n.popcount, 2 ^ bitExp n i = n := by
  let e : Fin n.popcount ≃ Fin n.bitIndices.length :=
    finCongr (Nat.popcount_eq_length_bitIndices n)
  have heq : ∑ i : Fin n.popcount, 2 ^ bitExp n i =
      ∑ j : Fin n.bitIndices.length, 2 ^ n.bitIndices[j.1] := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rfl
  rw [heq, Fin.sum_univ_fun_getElem, Nat.sum_map_two_pow_bitIndices]

/-- The least `1`-bit exponent of an odd natural number `n` is `0`. -/
theorem bitExp_zero_of_odd {n : ℕ} (hn : Odd n) :
    bitExp n ⟨0, Nat.popcount_pos_iff.mpr hn.pos⟩ = 0 := by
  obtain ⟨k, hk⟩ := hn
  have hbi : n.bitIndices = 0 :: k.bitIndices.map (· + 1) := by
    rw [hk, Nat.bitIndices_two_mul_add_one]
  simp only [bitExp_def]
  have h0 : 0 < n.bitIndices.length := by
    rw [← Nat.popcount_eq_length_bitIndices]
    exact Nat.popcount_pos_iff.mpr (by omega)
  have hget := List.getElem_of_eq hbi h0
  simpa using hget

/-- Every positive-weight natural number `n` satisfies `n < 2 ^ (1 + bitExp n last)`. -/
theorem lt_two_pow_one_add_bitExp_last {n : ℕ} (hn : 0 < n.popcount) :
    n < 2 ^ (1 + bitExp n ⟨n.popcount - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  set last : Fin n.popcount := ⟨n.popcount - 1, Nat.sub_lt hn Nat.one_pos⟩
  conv_lhs => rw [← Finset.sum_toFinset_bitIndices_two_pow n]
  refine Nat.geomSum_lt (by decide) fun i hi ↦ ?_
  rw [List.mem_toFinset, List.mem_iff_getElem] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hj' : j < n.popcount := (Nat.popcount_eq_length_bitIndices n) ▸ hj
  have hle : (⟨j, hj'⟩ : Fin n.popcount) ≤ last := Nat.le_sub_one_of_lt hj'
  have hbit : bitExp n ⟨j, hj'⟩ ≤ bitExp n last := bitExp_mono n hle
  simp only [bitExp_def] at hbit ⊢
  omega

/-- Every bit exponent after index `0` in an odd natural number is positive. -/
theorem bitExp_pos_of_odd_of_pos {n : ℕ} (hn : Odd n) (i : Fin n.popcount) (hi : 0 < i.1) :
    0 < bitExp n i := by
  have h0 : (⟨0, Nat.popcount_pos_iff.mpr hn.pos⟩ : Fin n.popcount) < i := hi
  have hlt := (bitExp_strictMono n) h0
  rwa [bitExp_zero_of_odd hn] at hlt

/-! ### Carry-propagation key lemma and sharpness -/

/-- If a sum of at least two powers of `2` over `Λ` collapses to a single bit, then any minimizer
`n ∈ Λ` of the exponents `c` must occur at least twice in `Λ`. -/
theorem exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one {ι : Type*} {Λ : Finset ι}
    (c : ι → ℕ) (hcard : 2 ≤ Λ.card) (hsum : (∑ n ∈ Λ, 2 ^ c n).popcount = 1)
    {n : ι} (hn : n ∈ Λ) (hmin : ∀ m ∈ Λ, c n ≤ c m) :
    ∃ n' ∈ Λ, n' ≠ n ∧ c n' = c n := by
  classical
  obtain ⟨k, hk⟩ := Nat.popcount_eq_one_iff.mp hsum
  have hsplit : 2 ^ c n + ∑ u ∈ Λ.erase n, 2 ^ c u = 2 ^ k := by
    rw [Finset.add_sum_erase Λ (fun u ↦ 2 ^ c u) hn, hk]
  have hne : (Λ.erase n).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hn]
    omega
  obtain ⟨u₀, hu₀⟩ := hne
  have hrest_pos : 0 < ∑ u ∈ Λ.erase n, 2 ^ c u :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le) ⟨u₀, hu₀, Nat.two_pow_pos _⟩
  have hlt_pow : 2 ^ c n < 2 ^ k := by omega
  have hcn_lt_k : c n < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
  have hdvd_k : 2 ^ (c n + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hcn_lt_k
  by_contra hnone
  push Not at hnone
  have hdvd_rest : 2 ^ (c n + 1) ∣ ∑ u ∈ Λ.erase n, 2 ^ c u := by
    refine Finset.dvd_sum fun u hu ↦ ?_
    have huΛ : u ∈ Λ := Finset.mem_of_mem_erase hu
    have hune : u ≠ n := Finset.ne_of_mem_erase hu
    have hle : c n ≤ c u := hmin u huΛ
    have hne_c : c u ≠ c n := hnone u huΛ hune
    exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd_cn : 2 ^ (c n + 1) ∣ 2 ^ c n := by
    refine (Nat.dvd_add_iff_left hdvd_rest).mpr ?_
    rw [hsplit]
    exact hdvd_k
  have hle_cn : c n + 1 ≤ c n := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hdvd_cn
  omega

private theorem pow_exponent_le_min_add_card_sub_one {ι : Type*} :
    ∀ N : ℕ, 2 ≤ N → ∀ {Λ : Finset ι} (c : ι → ℕ) {k : ℕ}, Λ.card = N →
      ∑ u ∈ Λ, 2 ^ c u = 2 ^ k → ∀ {u₀ : ι}, u₀ ∈ Λ → (∀ u ∈ Λ, c u₀ ≤ c u) →
        k ≤ c u₀ + (Λ.card - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN Λ c k hcard hsum u₀ hu₀ hmin
    classical
    have hsum_pop : (∑ u ∈ Λ, 2 ^ c u).popcount = 1 := by
      rw [hsum, Nat.popcount_two_pow]
    obtain ⟨u₁, hu₁Λ, hu₁ne, hcu₁⟩ :=
      exists_ne_eq_of_isMin_popcount_sum_two_pow_eq_one c (hcard ▸ hN) hsum_pop hu₀ hmin
    rcases Nat.eq_or_lt_of_le hN with rfl | hgt
    · have hsub : {u₀, u₁} ⊆ Λ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heqΛ : ({u₀, u₁} : Finset ι) = Λ :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu₁ne.symm]; omega)
      have h2k : 2 ^ k = 2 ^ (c u₀ + 1) := by
        rw [← hsum, ← heqΛ, Finset.sum_pair hu₁ne.symm, hcu₁, pow_succ', two_mul]
      have hk_eq : k = c u₀ + 1 := Nat.pow_right_injective (by omega) h2k
      omega
    · set Λ' := Λ.erase u₁
      let c' : ι → ℕ := fun u ↦ if u = u₀ then c u₀ + 1 else c u
      have hu₀' : u₀ ∈ Λ' := Finset.mem_erase.mpr ⟨hu₁ne.symm, hu₀⟩
      have hcard' : Λ'.card = N - 1 := by
        rw [Finset.card_erase_of_mem hu₁Λ, hcard]
      have hsum' : ∑ u ∈ Λ', 2 ^ c' u = 2 ^ k := by
        have h1 : ∑ u ∈ Λ', 2 ^ c' u = 2 ^ c' u₀ + ∑ u ∈ Λ'.erase u₀, 2 ^ c' u :=
          (Finset.add_sum_erase Λ' (fun u ↦ 2 ^ c' u) hu₀').symm
        have h2 : ∑ u ∈ Λ'.erase u₀, 2 ^ c' u = ∑ u ∈ Λ'.erase u₀, 2 ^ c u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hne0 : u ≠ u₀ := Finset.ne_of_mem_erase hu
          simp [c', hne0]
        have h3 : ∑ u ∈ Λ, 2 ^ c u =
            2 ^ c u₁ + (2 ^ c u₀ + ∑ u ∈ Λ'.erase u₀, 2 ^ c u) := by
          rw [← Finset.add_sum_erase Λ (fun u ↦ 2 ^ c u) hu₁Λ,
            ← Finset.add_sum_erase Λ' (fun u ↦ 2 ^ c u) hu₀']
        have hc'u₀ : c' u₀ = c u₀ + 1 := by simp [c']
        rw [h1, h2, hc'u₀]
        rw [hsum] at h3
        rw [h3, hcu₁, pow_succ', two_mul]
        omega
      obtain ⟨v₀, hv₀Λ', hv₀min⟩ := Finset.exists_min_image Λ' c' ⟨u₀, hu₀'⟩
      have hN' : 2 ≤ N - 1 := by omega
      have hltN : N - 1 < N := by omega
      have hih := ih (N - 1) hltN hN' c' hcard' hsum' hv₀Λ' hv₀min
      have hv₀_le : c' v₀ ≤ c' u₀ := hv₀min u₀ hu₀'
      have hc'u₀ : c' u₀ = c u₀ + 1 := by simp [c']
      omega

/-- One-sided exponent bound for a sum of at least two powers of `2` whose total Hamming weight is
`1`: for all `n, m ∈ Λ`, `c n ≤ c m + (Λ.card - 2)`. -/
theorem le_add_card_sub_two_of_popcount_sum_two_pow_eq_one {ι : Type*} {Λ : Finset ι}
    (c : ι → ℕ) (hsum : (∑ n ∈ Λ, 2 ^ c n).popcount = 1) {n m : ι}
    (hn : n ∈ Λ) (hm : m ∈ Λ) (hcard : 2 ≤ Λ.card) :
    c n ≤ c m + (Λ.card - 2) := by
  classical
  obtain ⟨k, hk⟩ := Nat.popcount_eq_one_iff.mp hsum
  obtain ⟨u₀, hu₀Λ, hmin⟩ := Finset.exists_min_image Λ c ⟨m, hm⟩
  have hk_le := pow_exponent_le_min_add_card_sub_one Λ.card hcard c rfl hk hu₀Λ hmin
  have hne : (Λ.erase n).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hn]
    omega
  obtain ⟨w, hw⟩ := hne
  have hrest_pos : 0 < ∑ u ∈ Λ.erase n, 2 ^ c u :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le) ⟨w, hw, Nat.two_pow_pos _⟩
  have hsplit : 2 ^ c n + ∑ u ∈ Λ.erase n, 2 ^ c u = 2 ^ k := by
    rw [Finset.add_sum_erase Λ (fun u ↦ 2 ^ c u) hn, hk]
  have hcn_lt_k : c n < k :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ c n < 2 ^ k)
  have hu₀m : c u₀ ≤ c m := hmin m hm
  omega

/-- Key carry-propagation lemma: if `Λ` is a nonempty finite set and
`(∑ n ∈ Λ, 2 ^ c n).popcount = 1`, then
`|(c n : ℤ) - (c m : ℤ)| ≤ max (0 : ℤ) (-2 + (Λ.card : ℤ))` for all `n, m ∈ Λ`. -/
theorem keylemma {ι : Type*} {Λ : Finset ι} (hΛ : Λ.Nonempty) (c : ι → ℕ)
    (hsum : (∑ n ∈ Λ, 2 ^ c n).popcount = 1) {n m : ι} (hn : n ∈ Λ) (hm : m ∈ Λ) :
    |(c n : ℤ) - (c m : ℤ)| ≤ max (0 : ℤ) (-2 + (Λ.card : ℤ)) := by
  classical
  obtain ⟨u', hu', hcu'⟩ := Finset.mem_image.mp (Finset.min'_mem (Λ.image c) (hΛ.image c))
  obtain ⟨u'', hu'', hcu''⟩ := Finset.mem_image.mp (Finset.max'_mem (Λ.image c) (hΛ.image c))
  have hmin_n : c u' ≤ c n := by
    rw [hcu']
    exact Finset.min'_le (Λ.image c) (c n) (Finset.mem_image_of_mem c hn)
  have hmin_m : c u' ≤ c m := by
    rw [hcu']
    exact Finset.min'_le (Λ.image c) (c m) (Finset.mem_image_of_mem c hm)
  have hmax_n : c n ≤ c u'' := by
    rw [hcu'']
    exact Finset.le_max' (Λ.image c) (c n) (Finset.mem_image_of_mem c hn)
  have hmax_m : c m ≤ c u'' := by
    rw [hcu'']
    exact Finset.le_max' (Λ.image c) (c m) (Finset.mem_image_of_mem c hm)
  have habs : |(c n : ℤ) - (c m : ℤ)| ≤ (c u'' : ℤ) - (c u' : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  refine habs.trans ?_
  by_cases hcard : 2 ≤ Λ.card
  · have hbound := le_add_card_sub_two_of_popcount_sum_two_pow_eq_one c hsum hu'' hu' hcard
    omega
  · have hu_eq : u'' = u' := Finset.card_le_one.mp (by omega) u'' hu'' u' hu'
    rw [hu_eq]
    omega

/-- Sharpness witness for `keylemma` on `Fin 4` with exponent family `![0, 0, 1, 2]`: the sum
`2^0 + 2^0 + 2^1 + 2^2 = 2^3` has Hamming weight `1` and achieves `|2 - 0| = -2 + 4 = 2`. -/
theorem keylemma_sharpness_witness :
    let c : Fin 4 → ℕ := ![0, 0, 1, 2]
    (∑ n ∈ (Finset.univ : Finset (Fin 4)), 2 ^ c n).popcount = 1 ∧
      |(c 3 : ℤ) - (c 0 : ℤ)| =
        max (0 : ℤ) (-2 + ((Finset.univ : Finset (Fin 4)).card : ℤ)) := by
  refine ⟨?_, ?_⟩
  · have hsum : (∑ n ∈ (Finset.univ : Finset (Fin 4)), 2 ^ (![0, 0, 1, 2] n : ℕ)) = 2 ^ 3 := by
      simp [Fin.sum_univ_four]
    rw [hsum, Nat.popcount_two_pow]
  · simp [Finset.card_univ]

/-! ### Greedy monotone dyadic partitions -/

private lemma exists_greedy_split_threshold {ι : Type*} {s : Finset ι}
    (c : ι → ℕ) {y R : ℕ} (hdvd : 2 ^ (y + 1) ∣ R) (hsum : ∑ u ∈ s, 2 ^ c u = 2 ^ y + R)
    {u₀ : ι} (hlt : ∑ u ∈ s.filter (fun u ↦ c u < c u₀), 2 ^ c u < 2 ^ y) :
    ∃ k : ℕ, c u₀ ≤ k ∧ k ≤ y ∧
      (∑ u ∈ s.filter (fun u ↦ c u < k), 2 ^ c u) < 2 ^ y ∧
      2 ^ y ≤ (∑ u ∈ s.filter (fun u ↦ c u < k + 1), 2 ^ c u) ∧
      2 ^ k ∣ ∑ u ∈ s.filter (fun u ↦ c u < k), 2 ^ c u := by
  let S : ℕ → ℕ := fun j ↦ ∑ u ∈ s.filter (fun u ↦ c u < j), 2 ^ c u
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ≤ S b := by
    intro a b hab
    refine Finset.sum_le_sum_of_subset ?_
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, lt_of_lt_of_le hu.2 hab⟩
  have hSy : 2 ^ y ≤ S (y + 1) := by
    have hpart : S (y + 1) + ∑ u ∈ s.filter (fun u ↦ ¬ c u < y + 1), 2 ^ c u = 2 ^ y + R := by
      rw [← hsum]
      exact Finset.sum_filter_add_sum_filter_not s (fun u ↦ c u < y + 1) (fun u ↦ 2 ^ c u)
    have hdvdQ : 2 ^ (y + 1) ∣ ∑ u ∈ s.filter (fun u ↦ ¬ c u < y + 1), 2 ^ c u := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      simp only [Finset.mem_filter] at hu
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvdQ
    obtain ⟨r, hr⟩ := hdvd
    have hmod : S (y + 1) % 2 ^ (y + 1) = 2 ^ y := by
      have h1 : (S (y + 1) + 2 ^ (y + 1) * q) % 2 ^ (y + 1) =
          (2 ^ y + 2 ^ (y + 1) * r) % 2 ^ (y + 1) := by
        rw [← hq, ← hr, hpart]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
      have hlt_pow : 2 ^ y < 2 ^ (y + 1) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self y)
      rwa [Nat.mod_eq_of_lt hlt_pow] at h1
    exact hmod ▸ Nat.mod_le (S (y + 1)) (2 ^ (y + 1))
  have hcu₀_le_y : c u₀ ≤ y := by
    by_contra hgt
    have hle : y + 1 ≤ c u₀ := by omega
    have hle_sum : S (y + 1) ≤ S (c u₀) := hS_mono hle
    have hS_lt : S (c u₀) < 2 ^ y := hlt
    omega
  let K := (Finset.Icc (c u₀) y).filter (fun j ↦ S j < 2 ^ y)
  have hK_ne : K.Nonempty :=
    ⟨c u₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hcu₀_le_y⟩, hlt⟩⟩
  set k := K.max' hK_ne
  have hk_mem : k ∈ K := Finset.max'_mem K hK_ne
  have hk_icc : k ∈ Finset.Icc (c u₀) y := (Finset.mem_filter.mp hk_mem).1
  have hcu₀_le_k : c u₀ ≤ k := (Finset.mem_Icc.mp hk_icc).1
  have hky : k ≤ y := (Finset.mem_Icc.mp hk_icc).2
  have hSk_lt : S k < 2 ^ y := (Finset.mem_filter.mp hk_mem).2
  have hSk1_ge : 2 ^ y ≤ S (k + 1) := by
    rcases eq_or_lt_of_le hky with heq | hlt_y
    · exact heq ▸ hSy
    · have hnot : k + 1 ∉ K := by
        intro hmem
        have hle := Finset.le_max' K (k + 1) hmem
        omega
      have hk1_icc : k + 1 ∈ Finset.Icc (c u₀) y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [K, Finset.mem_filter, hk1_icc, true_and, not_lt] at hnot
      exact hnot
  have hdvd_Sk : 2 ^ k ∣ S k := by
    have hpart : S k + ∑ u ∈ s.filter (fun u ↦ ¬ c u < k), 2 ^ c u = 2 ^ y + R := by
      rw [← hsum]
      exact Finset.sum_filter_add_sum_filter_not s (fun u ↦ c u < k) (fun u ↦ 2 ^ c u)
    have hdvd_rem : 2 ^ k ∣ ∑ u ∈ s.filter (fun u ↦ ¬ c u < k), 2 ^ c u := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      simp only [Finset.mem_filter] at hu
      exact Nat.pow_dvd_pow 2 (by omega)
    have hdvd_rhs : 2 ^ k ∣ 2 ^ y + R :=
      Nat.dvd_add (Nat.pow_dvd_pow 2 hky) ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd)
    rw [← hpart] at hdvd_rhs
    exact (Nat.dvd_add_iff_left hdvd_rem).mpr hdvd_rhs
  exact ⟨k, hcu₀_le_k, hky, hSk_lt, hSk1_ge, hdvd_Sk⟩

/-- Greedy monotone dyadic split preserving a prescribed low-exponent element `u₀ ∈ s`: if
`∑ u ∈ s, 2 ^ c u = 2 ^ y + R` with `0 < R`, `2 ^ (y + 1) ∣ R`, and the strict lower prefix sum
below `c u₀` is `< 2 ^ y`, then `s` splits into nonempty `s₁` containing `u₀` (summing to `2 ^ y`)
and `s \ s₁` (summing to `R`) with `c u ≤ c v` for all `u ∈ s₁`, `v ∈ s \ s₁`. -/
theorem exists_greedy_dyadic_split_mem {ι : Type*} [DecidableEq ι] {s : Finset ι} (c : ι → ℕ)
    {y R : ℕ} (hR : 0 < R) (hdvd : 2 ^ (y + 1) ∣ R) (hsum : ∑ u ∈ s, 2 ^ c u = 2 ^ y + R)
    {u₀ : ι} (hu₀ : u₀ ∈ s) (hlt : ∑ u ∈ s.filter (fun u ↦ c u < c u₀), 2 ^ c u < 2 ^ y) :
    ∃ s₁ ⊆ s, s₁.Nonempty ∧ (s \ s₁).Nonempty ∧ u₀ ∈ s₁ ∧
      ∑ u ∈ s₁, 2 ^ c u = 2 ^ y ∧ ∑ u ∈ s \ s₁, 2 ^ c u = R ∧
        (∀ u ∈ s₁, ∀ v ∈ s \ s₁, c u ≤ c v) := by
  let S : ℕ → ℕ := fun j ↦ ∑ u ∈ s.filter (fun u ↦ c u < j), 2 ^ c u
  obtain ⟨k, hcu₀_le_k, hky, hSk_lt, hSk1_ge, hdvd_Sk⟩ :=
    exists_greedy_split_threshold c hdvd hsum hlt
  let B := s.filter (fun u ↦ c u = k)
  have hdisj_B : Disjoint (s.filter (fun u ↦ c u < k)) B := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter, B] at hu1 hu2
    omega
  have hunion_B : s.filter (fun u ↦ c u < k + 1) = s.filter (fun u ↦ c u < k) ∪ B := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union, B]
    constructor
    · rintro ⟨hus, hlt1⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt1) with hlt_k | heq_k
      · exact Or.inl ⟨hus, hlt_k⟩
      · exact Or.inr ⟨hus, heq_k⟩
    · rintro (⟨hus, hlt_k⟩ | ⟨hus, heq_k⟩)
      · exact ⟨hus, Nat.lt_succ_of_lt hlt_k⟩
      · exact ⟨hus, heq_k ▸ Nat.lt_succ_self k⟩
  have hSk1_eq : S (k + 1) = S k + B.card * 2 ^ k := by
    have hsumB : ∑ u ∈ B, 2 ^ c u = B.card * 2 ^ k := by
      calc
        ∑ u ∈ B, 2 ^ c u = ∑ _u ∈ B, 2 ^ k :=
          Finset.sum_congr rfl fun u hu ↦ by simp only [Finset.mem_filter, B] at hu; rw [hu.2]
        _ = B.card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hsumB]
    change ∑ u ∈ s.filter (fun u ↦ c u < k + 1), 2 ^ c u =
      ∑ u ∈ s.filter (fun u ↦ c u < k), 2 ^ c u + ∑ u ∈ B, 2 ^ c u
    rw [hunion_B, Finset.sum_union hdisj_B]
  obtain ⟨m, hm⟩ := hdvd_Sk
  set M := 2 ^ (y - k)
  have hMy : 2 ^ y = 2 ^ k * M := by
    rw [← pow_add, Nat.add_sub_of_le hky]
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm_lt_M : m < M := by
    refine Nat.lt_of_mul_lt_mul_left ?_ (a := 2 ^ k)
    rw [← hm, ← hMy]
    exact hSk_lt
  have hM_le : M ≤ m + B.card := by
    refine Nat.le_of_mul_le_mul_left ?_ h2k_pos
    rw [← hMy, Nat.mul_add, ← hm, Nat.mul_comm (2 ^ k) B.card, ← hSk1_eq]
    exact hSk1_ge
  set t := M - m
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ B.card := by omega
  have hT_ex : ∃ T ⊆ B, T.card = t ∧ (c u₀ = k → u₀ ∈ T) := by
    by_cases hcu₀ : c u₀ = k
    · have hu₀B : u₀ ∈ B := Finset.mem_filter.mpr ⟨hu₀, hcu₀⟩
      have hcard_er : t - 1 ≤ (B.erase u₀).card := by
        rw [Finset.card_erase_of_mem hu₀B]
        omega
      obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq hcard_er
      have hu₀_not : u₀ ∉ T' := fun hmem ↦ (Finset.mem_erase.mp (hT'_sub hmem)).1 rfl
      refine ⟨insert u₀ T',
        Finset.insert_subset_iff.mpr ⟨hu₀B, hT'_sub.trans (Finset.erase_subset _ _)⟩,
        ?_, fun _ ↦ Finset.mem_insert_self u₀ T'⟩
      rw [Finset.card_insert_of_notMem hu₀_not, hT'_card]
      omega
    · obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
      exact ⟨T, hT_sub, hT_card, fun h ↦ absurd h hcu₀⟩
  obtain ⟨T, hT_sub, hT_card, hT_mem⟩ := hT_ex
  set s₁ := s.filter (fun u ↦ c u < k) ∪ T
  have hs₁_sub : s₁ ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (hT_sub.trans (Finset.filter_subset _ _))
  have hu₀_s₁ : u₀ ∈ s₁ := by
    rcases eq_or_lt_of_le hcu₀_le_k with hcu₀_eq | hcu₀_lt
    · exact Finset.mem_union_right _ (hT_mem hcu₀_eq)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu₀, hcu₀_lt⟩)
  have hsum_s1 : ∑ u ∈ s₁, 2 ^ c u = 2 ^ y := by
    have hdisj_T : Disjoint (s.filter (fun u ↦ c u < k)) T :=
      Finset.disjoint_of_subset_right hT_sub hdisj_B
    have hsumT : ∑ u ∈ T, 2 ^ c u = T.card * 2 ^ k := by
      calc
        ∑ u ∈ T, 2 ^ c u = ∑ _u ∈ T, 2 ^ k :=
          Finset.sum_congr rfl fun u hu ↦ by
            have huB := Finset.mem_filter.mp (hT_sub hu)
            rw [huB.2]
        _ = T.card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_union hdisj_T, hsumT, hT_card]
    change S k + t * 2 ^ k = 2 ^ y
    dsimp only [S]
    rw [hm, hMy, Nat.mul_comm t (2 ^ k), ← Nat.mul_add, show m + t = M by omega]
  have hsum_rem : ∑ u ∈ s \ s₁, 2 ^ c u = R := by
    have hsdiff := Finset.sum_sdiff hs₁_sub (f := fun u ↦ 2 ^ c u)
    omega
  have hs₂_ne : (s \ s₁).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hsum_rem
    omega
  refine ⟨s₁, hs₁_sub, ⟨u₀, hu₀_s₁⟩, hs₂_ne, hu₀_s₁, hsum_s1, hsum_rem, ?_⟩
  intro u hu v hv
  simp only [s₁, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, not_or] at hu hv
  have huk : c u ≤ k := by
    rcases hu with hu1 | hu2
    · exact Nat.le_of_lt hu1.2
    · exact (Finset.mem_filter.mp (hT_sub hu2)).2.le
  have hvk : k ≤ c v := by
    by_contra hlt_v
    exact hv.2.1 ⟨hv.1, Nat.lt_of_not_ge hlt_v⟩
  exact huk.trans hvk

/-- Greedy monotone dyadic split: if `∑ u ∈ s, 2 ^ c u = 2 ^ y + R` with `0 < R` and
`2 ^ (y + 1) ∣ R`, then `s` splits into nonempty `s₁` (summing to `2 ^ y`) and `s \ s₁`
(summing to `R`) with `c u ≤ c v` for all `u ∈ s₁`, `v ∈ s \ s₁`. -/
theorem exists_greedy_dyadic_split {ι : Type*} [DecidableEq ι] {s : Finset ι} (c : ι → ℕ)
    {y R : ℕ} (hR : 0 < R) (hdvd : 2 ^ (y + 1) ∣ R) (hsum : ∑ u ∈ s, 2 ^ c u = 2 ^ y + R) :
    ∃ s₁ ⊆ s, s₁.Nonempty ∧ (s \ s₁).Nonempty ∧
      ∑ u ∈ s₁, 2 ^ c u = 2 ^ y ∧ ∑ u ∈ s \ s₁, 2 ^ c u = R ∧
        (∀ u ∈ s₁, ∀ v ∈ s \ s₁, c u ≤ c v) := by
  have hs_ne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hsum
    omega
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image s c hs_ne
  have hlt : ∑ u ∈ s.filter (fun u ↦ c u < c u₀), 2 ^ c u < 2 ^ y := by
    have hemp : s.filter (fun u ↦ c u < c u₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u hu
      exact Nat.not_lt.mpr (hmin u hu)
    rw [hemp, Finset.sum_empty]
    exact Nat.two_pow_pos y
  obtain ⟨s₁, hs₁_sub, hs₁_ne, hs₂_ne, -, hs₁_sum, hs₂_sum, hmono⟩ :=
    exists_greedy_dyadic_split_mem c hR hdvd hsum hu₀ hlt
  exact ⟨s₁, hs₁_sub, hs₁_ne, hs₂_ne, hs₁_sum, hs₂_sum, hmono⟩

end NumberTheory.FewNonzeroDigits
