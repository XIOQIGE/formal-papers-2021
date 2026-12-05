module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem", arXiv:2101.01567, https://arxiv.org/abs/2101.01567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2101_01567.BinaryWindows

/-!
# Dyadic Weights and Modulo-2 Residue Counts

Dyadic exponent weights $A(n, x)$, shifted residue counts $A_{i,k}(n)$, residue weight sums
$A_i(n)$, the double-counting identity $A_i(n) = \sum_{k \ge 0} A_{i,k}(n)$, and the modulo-$2$
congruences from Section 2 (``, lines 132–198) of Rob Burns, *Factorials and
Legendre's three-square theorem* (`arXiv:2101.01567v1`, https://arxiv.org/abs/2101.01567).

## Main declarations

- `Papers.arxiv_2101_01567.dyadicWeight`,
  `Papers.arxiv_2101_01567.dyadicWeight_eq_sSup_add_one`,
  `Papers.arxiv_2101_01567.sSup_two_pow_mul_le_eq_log`,
  `Papers.arxiv_2101_01567.dyadicWeight_eq_ncard`: dyadic weights
  $A(n, x) := \max_k \{k : 2^k x \le n\} + 1$ for $1 \le x \le n$.
- `Papers.arxiv_2101_01567.resCountShift`, `Papers.arxiv_2101_01567.resWeightSum`,
  `Papers.arxiv_2101_01567.resWeightSum_eq_tsum_resCountShift`: shifted residue counts
  $A_{i,k}(n)$, weight sums $A_i(n)$, and the double-counting lemma.
- `Papers.arxiv_2101_01567.ncard_mod_eight_eq_and_le_eight_mul_add`,
  `Papers.arxiv_2101_01567.resCountShift_eq`,
  `Papers.arxiv_2101_01567.resCountShift_modEq_two`,
  `Papers.arxiv_2101_01567.resCountShift_modEq_two_of_isBinaryRepresentation`,
  `Papers.arxiv_2101_01567.resWeightSum_modEq_two`,
  `Papers.arxiv_2101_01567.resWeightSum_modEq_two_of_isBinaryRepresentation`: exact quotient
  formulas and modulo-$2$ congruences for $A_{i,k}(n)$ and $A_i(n)$.

## Source correspondence

* `factorial.tex`, Section 2 (``, lines 132–198):
  * Lines 132–145 ($A(n, x), A_{i,k}(n), A_i(n)$): `dyadicWeight`, `dyadicWeight_eq_sSup_add_one`,
    `nonempty_two_pow_mul_le`, `bddAbove_two_pow_mul_le`, `sSup_two_pow_mul_le_eq_log`,
    `dyadicWeight_eq_ncard`, `resCountShift`, `resWeightSum`, `resWeightSum_eq_sum_filter_Icc`.
  * `` (lines 150–159): `resWeightSum_eq_sum_range_resCountShift`,
    `resWeightSum_eq_tsum_resCountShift`.
  * `` (lines 161–190): `ncard_mod_eight_eq_and_le_eight_mul_add`,
    `tsum_two_pow_mul_binaryDigit_add_three`, `resCountShift_eq`,
    `resCountShift_modEq_two_of_isBinaryRepresentation`, `resCountShift_modEq_two`.
  * `` (lines 194–197): `resWeightSum_modEq_two_of_isBinaryRepresentation`,
    `resWeightSum_modEq_two`.

## Formalization Notes

None in the scope of lines 132–198 of `arXiv:2101.01567v1`; the tacit domain condition
$1 \le x \le n$ in $\max_k \{k : 2^k x \le n\}$ is made explicit.
-/

public section

namespace Papers.arxiv_2101_01567

section DyadicWeights

/-- The dyadic exponent weight $A(n, x) := \max \{k \in \mathbb{N} \mid 2^k x \le n\} + 1$ for
$1 \le x \le n$, guarded to $0$ when $x = 0$ or $n < x$. -/
noncomputable def dyadicWeight (n x : ℕ) : ℕ :=
  if x = 0 ∨ n < x then 0 else sSup {k : ℕ | 2 ^ k * x ≤ n} + 1

/-- Defining formula for `dyadicWeight`. -/
theorem dyadicWeight_def (n x : ℕ) :
    dyadicWeight n x = if x = 0 ∨ n < x then 0 else sSup {k : ℕ | 2 ^ k * x ≤ n} + 1 := by rfl

@[simp, grind =] theorem dyadicWeight_zero_right (n : ℕ) : dyadicWeight n 0 = 0 := by
  simp [dyadicWeight_def]

@[simp, grind =] theorem dyadicWeight_zero_left (x : ℕ) : dyadicWeight 0 x = 0 := by
  rw [dyadicWeight_def]; split_ifs with h; · rfl
  omega

/-- If $n < x$, then `dyadicWeight n x = 0`. -/
theorem dyadicWeight_eq_zero_of_lt {n x : ℕ} (h : n < x) : dyadicWeight n x = 0 := by
  rw [dyadicWeight_def]; split_ifs with hc; · rfl
  exact (hc (Or.inr h)).elim

/-- For $1 \le x \le n$, `dyadicWeight n x = sSup {k | 2 ^ k * x ≤ n} + 1`. -/
theorem dyadicWeight_eq_sSup_add_one {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    dyadicWeight n x = sSup {k : ℕ | 2 ^ k * x ≤ n} + 1 := by
  rw [dyadicWeight_def]; split_ifs with hc; · omega
  rfl

/-- Whenever $x \le n$, the set $\{k \in \mathbb{N} \mid 2^k x \le n\}$ is nonempty. -/
theorem nonempty_two_pow_mul_le {n x : ℕ} (hxn : x ≤ n) :
    {k : ℕ | 2 ^ k * x ≤ n}.Nonempty := ⟨0, by simpa using hxn⟩

/-- Whenever $1 \le x$, the set $\{k \in \mathbb{N} \mid 2^k x \le n\}$ is bounded above. -/
theorem bddAbove_two_pow_mul_le {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    BddAbove {k : ℕ | 2 ^ k * x ≤ n} :=
  ⟨n, fun k hk ↦ le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.le_mul_of_pos_right (2 ^ k) hx).trans hk))⟩

private lemma set_two_pow_mul_le_eq_Iic {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    {k : ℕ | 2 ^ k * x ≤ n} = Set.Iic (Nat.log 2 (n / x)) := by
  have hdiv_ne : n / x ≠ 0 := Nat.ne_of_gt (Nat.div_pos hxn hx)
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  rw [← Nat.le_div_iff_mul_le hx, ← Nat.le_log_iff_pow_le (by decide : 1 < 2) hdiv_ne]

/-- For $1 \le x \le n$, `sSup {k | 2 ^ k * x ≤ n} = Nat.log 2 (n / x)`. -/
theorem sSup_two_pow_mul_le_eq_log {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    sSup {k : ℕ | 2 ^ k * x ≤ n} = Nat.log 2 (n / x) := by
  rw [set_two_pow_mul_le_eq_Iic hx hxn, csSup_Iic]

/-- For $1 \le x \le n$, `dyadicWeight n x` equals $\lfloor \log_2 (n / x) \rfloor + 1$. -/
theorem dyadicWeight_eq_log_add_one {n x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    dyadicWeight n x = Nat.log 2 (n / x) + 1 := by
  rw [dyadicWeight_eq_sSup_add_one hx hxn, sSup_two_pow_mul_le_eq_log hx hxn]

/-- For $x \ge 1$ and $n, k \in \mathbb{N}$, $2^k x \le n \iff k < \mathrm{dyadicWeight}(n, x)$. -/
theorem two_pow_mul_le_iff_lt_dyadicWeight {x : ℕ} (hx : 1 ≤ x) {n k : ℕ} :
    2 ^ k * x ≤ n ↔ k < dyadicWeight n x := by
  by_cases hxn : x ≤ n
  · have hmem : k ∈ {j : ℕ | 2 ^ j * x ≤ n} ↔ k ≤ Nat.log 2 (n / x) := by
      simpa only [Set.mem_ofPred_eq, Set.mem_Iic] using
        Set.ext_iff.mp (set_two_pow_mul_le_eq_Iic hx hxn) k
    rwa [dyadicWeight_eq_log_add_one hx hxn, Nat.lt_succ_iff]
  · rw [dyadicWeight_eq_zero_of_lt (lt_of_not_ge hxn)]
    exact ⟨fun hle ↦ (hxn ((Nat.le_mul_of_pos_left x (pow_pos zero_lt_two k)).trans hle)).elim,
      fun hlt ↦ (Nat.not_lt_zero k hlt).elim⟩

/-- For every $x \ge 1$ and $n \in \mathbb{N}$, `dyadicWeight n x` equals
`{k : ℕ | 2 ^ k * x ≤ n}.ncard`. -/
theorem dyadicWeight_eq_ncard {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    dyadicWeight n x = {k : ℕ | 2 ^ k * x ≤ n}.ncard := by
  have hset : {k : ℕ | 2 ^ k * x ≤ n} = ↑(Finset.range (dyadicWeight n x)) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio,
      two_pow_mul_le_iff_lt_dyadicWeight hx]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

/-- Shifted residue count $A_{i,k}(n)$ of $x \equiv i \pmod 8$ with $2^k x \le n$. -/
noncomputable def resCountShift (i k n : ℕ) : ℕ := {x : ℕ | x % 8 = i ∧ 2 ^ k * x ≤ n}.ncard

/-- Residue weight sum $A_i(n) := \sum_{x \equiv i \pmod 8} A(n, x)$. -/
noncomputable def resWeightSum (i n : ℕ) : ℕ := ∑' x : {x : ℕ // x % 8 = i}, dyadicWeight n x.1

/-- Defining formula for `resCountShift`. -/
theorem resCountShift_def (i k n : ℕ) :
    resCountShift i k n = {x : ℕ | x % 8 = i ∧ 2 ^ k * x ≤ n}.ncard := by rfl

/-- Defining formula for `resWeightSum`. -/
theorem resWeightSum_def (i n : ℕ) :
    resWeightSum i n = ∑' x : {x : ℕ // x % 8 = i}, dyadicWeight n x.1 := by rfl

/-- The set $\{x \in \mathbb{N} \mid x \bmod 8 = i \wedge 2^k x \le n\}$ is finite. -/
theorem finite_mod_eight_eq_and_two_pow_mul_le (i k n : ℕ) :
    {x : ℕ | x % 8 = i ∧ 2 ^ k * x ≤ n}.Finite :=
  (Set.finite_le_nat n).subset fun x hx ↦
    (Nat.le_mul_of_pos_left x (pow_pos zero_lt_two k)).trans hx.2

/-- For $i \in \{1, 3, 5, 7\}$, `resCountShift i k n` equals the cardinality of `[1, n]` filtered
by $x \bmod 8 = i \wedge 2^k x \le n$. -/
theorem resCountShift_eq_card_filter_Icc {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ))
    (k n : ℕ) :
    resCountShift i k n =
      ((Finset.Icc 1 n).filter (fun x ↦ x % 8 = i ∧ 2 ^ k * x ≤ n)).card := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hset : {x : ℕ | x % 8 = i ∧ 2 ^ k * x ≤ n} =
      ↑((Finset.Icc 1 n).filter (fun x ↦ x % 8 = i ∧ 2 ^ k * x ≤ n)) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hmod, hle⟩ ↦ ⟨⟨by omega,
      (Nat.le_mul_of_pos_left x (pow_pos zero_lt_two k)).trans hle⟩, hmod, hle⟩, fun h ↦ h.2⟩
  rw [resCountShift_def, hset, Set.ncard_coe_finset]

/-- For $i \in \{1, 3, 5, 7\}$ and $n < 2^k$, `resCountShift i k n = 0`. -/
theorem resCountShift_eq_zero_of_lt {i k n : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ))
    (h : n < 2 ^ k) : resCountShift i k n = 0 := by
  rw [resCountShift_eq_card_filter_Icc hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨_, hle⟩
  have hpow : 2 ^ k ≤ 2 ^ k * x := Nat.le_mul_of_pos_right (2 ^ k) (Finset.mem_Icc.mp hx).1; omega

/-- For $i \in \{1, 3, 5, 7\}$, `fun k ↦ resCountShift i k n` is summable in $\mathbb{N}$. -/
theorem summable_resCountShift {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (n : ℕ) :
    Summable (fun k ↦ resCountShift i k n) :=
  summable_of_ne_finset_zero (s := Finset.range n) fun _ hk ↦
    resCountShift_eq_zero_of_lt hi (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt (Finset.mem_range.not.mp hk))))

/-- Finite support of `fun x : {x : ℕ // x % 8 = i} ↦ dyadicWeight n x.1`. -/
theorem finite_support_dyadicWeight_subtype (i n : ℕ) :
    {x : {x : ℕ // x % 8 = i} | dyadicWeight n x.1 ≠ 0}.Finite := by
  refine ((Finset.Icc 1 n).finite_toSet.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_Icc]
  refine ⟨by by_contra hx0; exact hx (by simp [show x.1 = 0 by omega]),
    by by_contra hgt; exact hx (dyadicWeight_eq_zero_of_lt (lt_of_not_ge hgt))⟩

/-- Summability of `fun x : {x : ℕ // x % 8 = i} ↦ dyadicWeight n x.1` in $\mathbb{N}$. -/
theorem summable_dyadicWeight_subtype (i n : ℕ) :
    Summable (fun x : {x : ℕ // x % 8 = i} ↦ dyadicWeight n x.1) :=
  summable_of_ne_finset_zero (s := (finite_support_dyadicWeight_subtype i n).toFinset) fun _ hx ↦ by
    by_contra hne; exact hx ((finite_support_dyadicWeight_subtype i n).mem_toFinset.mpr hne)

/-- Finite-sum evaluation of `resWeightSum i n` over `[1, n]` filtered by $x \bmod 8 = i$. -/
theorem resWeightSum_eq_sum_filter_Icc (i n : ℕ) :
    resWeightSum i n = ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ x % 8 = i), dyadicWeight n x := by
  rw [resWeightSum_def]
  have hts : (∑' x : {x : ℕ // x % 8 = i}, dyadicWeight n x.1) =
      ∑' x : ℕ, Set.indicator {x : ℕ | x % 8 = i} (dyadicWeight n) x :=
    tsum_subtype {x : ℕ | x % 8 = i} (dyadicWeight n)
  have hsub : (∑' x : {x : ℕ // x % 8 = i}, dyadicWeight n x.1) =
      ∑' x : ℕ, if x % 8 = i then dyadicWeight n x else 0 := by
    rw [hts]; refine tsum_congr fun x ↦ ?_
    by_cases hx : x % 8 = i <;> simp [Set.indicator, hx]
  rw [hsub, tsum_eq_sum (s := Finset.Icc 1 n), Finset.sum_filter]
  intro x hx; split_ifs with hmod
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact dyadicWeight_zero_right n
    · exact dyadicWeight_eq_zero_of_lt (by simp only [Finset.mem_Icc] at hx; omega)
  · rfl

@[simp, grind =] theorem resWeightSum_zero (i : ℕ) : resWeightSum i 0 = 0 := by
  simp [resWeightSum_eq_sum_filter_Icc]

end DyadicWeights

section ResidueWeightCountingAndModTwo

/-- Bounded finite-sum form of $A_i(n) = \sum_{k=0}^{B-1} A_{i,k}(n)$ for $i \in \{1, 3, 5, 7\}$ and
$n < 2^B$. -/
theorem resWeightSum_eq_sum_range_resCountShift {i n B : ℕ}
    (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (hB : n < 2 ^ B) :
    resWeightSum i n = ∑ k ∈ Finset.range B, resCountShift i k n := by
  rw [resWeightSum_eq_sum_filter_Icc]
  set S := (Finset.Icc 1 n).filter (fun x ↦ x % 8 = i)
  have hterm : ∀ x ∈ S,
      dyadicWeight n x = ∑ k ∈ Finset.range B, if 2 ^ k * x ≤ n then 1 else 0 := fun x hx ↦ by
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range B).filter (fun k ↦ 2 ^ k * x ≤ n) =
        Finset.range (dyadicWeight n x) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, two_pow_mul_le_iff_lt_dyadicWeight hx1]
      refine ⟨fun hk ↦ hk.2, fun hk ↦ ⟨?_, hk⟩⟩
      have hpow : 2 ^ k < 2 ^ B := lt_of_le_of_lt (Nat.le_mul_of_pos_right (2 ^ k) hx1)
        (lt_of_le_of_lt ((two_pow_mul_le_iff_lt_dyadicWeight hx1).mpr hk) hB)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    resCountShift_eq_card_filter_Icc hi k n]
  congr 1; ext x; simp only [S, Finset.mem_filter, and_assoc]

/-- Double-counting identity: for each $i \in \{1, 3, 5, 7\}$ and $n \in \mathbb{N}$,
$A_i(n) = \sum_{k \ge 0} A_{i,k}(n)$. -/
theorem resWeightSum_eq_tsum_resCountShift {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ))
    (n : ℕ) :
    resWeightSum i n = ∑' k : ℕ, resCountShift i k n := by
  rw [resWeightSum_eq_sum_range_resCountShift hi (B := n) Nat.lt_two_pow_self,
    tsum_eq_sum (s := Finset.range n)]
  intro k hk
  exact resCountShift_eq_zero_of_lt hi (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right zero_lt_two (le_of_not_gt (Finset.mem_range.not.mp hk))))

/-- Quotient-remainder residue count: for $i \in \{1, 3, 5, 7\}$ and $w < 8$, the number of
$x \le 8v + w$ with $x \equiv i \pmod 8$ equals $v$ if $w < i$ and $v + 1$ if $w \ge i$. -/
theorem ncard_mod_eight_eq_and_le_eight_mul_add {i v w : ℕ}
    (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (hw : w < 8) :
    {x : ℕ | x % 8 = i ∧ x ≤ 8 * v + w}.ncard = if w < i then v else v + 1 := by
  have hi_lt : i < 8 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
  set m : ℕ := if w < i then v else v + 1
  have himg : {x : ℕ | x % 8 = i ∧ x ≤ 8 * v + w} =
      ↑((Finset.range m).image (fun q ↦ 8 * q + i)) := by
    ext x; simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio]
    refine ⟨fun ⟨hmod, hle⟩ ↦ ⟨x / 8, ⟨by dsimp only [m]; split_ifs <;> omega, by omega⟩⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨by omega, by dsimp only [m] at hq; split_ifs at hq <;> omega⟩
  rw [himg, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun q₁ q₂ (h : 8 * q₁ + i = 8 * q₂ + i) ↦ by omega),
    Finset.card_range]

/-- Binary expansion of the shifted quotient $\lfloor n / 2^m \rfloor$. -/
theorem tsum_two_pow_mul_binaryDigit_shift (n m : ℕ) :
    (∑' j : ℕ, 2 ^ j * binaryDigit n (j + m)) = n / 2 ^ m := by
  rw [← tsum_binaryDigit_mul_two_pow (n / 2 ^ m)]
  exact tsum_congr fun j ↦ by rw [binaryDigit_div_two_pow, mul_comm]

/-- Specialization of `tsum_two_pow_mul_binaryDigit_shift` to shift $k + 3$. -/
theorem tsum_two_pow_mul_binaryDigit_add_three (n k : ℕ) :
    (∑' j : ℕ, 2 ^ j * binaryDigit n (j + k + 3)) = n / 2 ^ (k + 3) := by
  simpa only [add_assoc] using tsum_two_pow_mul_binaryDigit_shift n (k + 3)

/-- Quotient formula for `resCountShift` at $i \in \{1, 3, 5, 7\}$. -/
theorem resCountShift_eq_div_two_pow {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ))
    (k n : ℕ) :
    resCountShift i k n =
      if threeBitWindow n k < i then n / 2 ^ (k + 3) else n / 2 ^ (k + 3) + 1 := by
  have hset : {x : ℕ | x % 8 = i ∧ 2 ^ k * x ≤ n} =
      {x : ℕ | x % 8 = i ∧ x ≤ 8 * (n / 2 ^ (k + 3)) + threeBitWindow n k} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    rw [mul_comm (2 ^ k) x, ← Nat.le_div_iff_mul_le (pow_pos zero_lt_two k),
      threeBitWindow_eq_div_mod_eight,
      ← show (n / 2 ^ k) / 8 = n / 2 ^ (k + 3) by
        rw [Nat.div_div_eq_div_mul, show 2 ^ k * 8 = 2 ^ (k + 3) by rw [pow_add]; rfl],
      Nat.div_add_mod (n / 2 ^ k) 8]
  rw [resCountShift_def, hset,
    ncard_mod_eight_eq_and_le_eight_mul_add hi (threeBitWindow_lt_eight n k)]

/-- Exact binary tail formula for $A_{i,k}(n)$ ($i \in \{1, 3, 5, 7\}$). -/
theorem resCountShift_eq {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (k n : ℕ) :
    resCountShift i k n =
      if threeBitWindow n k < i then
        ∑' j : ℕ, 2 ^ j * binaryDigit n (j + k + 3)
      else
        (∑' j : ℕ, 2 ^ j * binaryDigit n (j + k + 3)) + 1 := by
  rw [tsum_two_pow_mul_binaryDigit_add_three, resCountShift_eq_div_two_pow hi]

/-- Modulo-$2$ congruence for $A_{i,k}(n)$ ($i \in \{1, 3, 5, 7\}$) via `binaryDigit`. -/
theorem resCountShift_modEq_two {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (k n : ℕ) :
    Nat.ModEq 2 (resCountShift i k n)
      (if threeBitWindow n k < i then binaryDigit n (k + 3) else binaryDigit n (k + 3) + 1) := by
  rw [resCountShift_eq_div_two_pow hi]
  have hbase : Nat.ModEq 2 (n / 2 ^ (k + 3)) (binaryDigit n (k + 3)) := by
    rw [Nat.ModEq, binaryDigit_def, Nat.mod_mod]
  split_ifs
  · exact hbase
  · exact hbase.add_right 1

/-- Modulo-$2$ congruence for $A_{i,k}(n)$ ($i \in \{1, 3, 5, 7\}$) for any binary representation
$a$ of $n$. -/
theorem resCountShift_modEq_two_of_isBinaryRepresentation {n i : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (k : ℕ) :
    Nat.ModEq 2 (resCountShift i k n)
      (if ∑ j ∈ Finset.Icc k (k + 2), 2 ^ (j - k) * a j < i then a (k + 3) else a (k + 3) + 1) := by
  have ha_eq : a = binaryDigit n := isBinaryRepresentation_iff.mp ha
  subst ha_eq
  have hwin : (∑ j ∈ Finset.Icc k (k + 2), 2 ^ (j - k) * binaryDigit n j) = threeBitWindow n k := by
    rw [threeBitWindow_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hwin]; exact resCountShift_modEq_two hi k n

private lemma modEq_sum_range {B : ℕ} (f g : ℕ → ℕ)
    (hfg : ∀ k ∈ Finset.range B, Nat.ModEq 2 (f k) (g k)) :
    Nat.ModEq 2 (∑ k ∈ Finset.range B, f k) (∑ k ∈ Finset.range B, g k) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih fun k hk ↦ hfg k (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk)
      (lt_add_one B)))).add (hfg B (Finset.self_mem_range_succ B))

/-- Modulo-$2$ congruence for $A_i(n)$ ($i \in \{1, 3, 5, 7\}$) via `binaryDigit` and
`threeBitWindow`. -/
theorem resWeightSum_modEq_two {i : ℕ} (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) (n : ℕ) :
    Nat.ModEq 2 (resWeightSum i n)
      ((∑' k : ℕ, binaryDigit n (k + 3)) + {k : ℕ | i ≤ threeBitWindow n k}.ncard) := by
  have hi1 : 1 ≤ i := by simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
  rw [resWeightSum_eq_sum_range_resCountShift hi (B := n) Nat.lt_two_pow_self]
  have hsum_mod : Nat.ModEq 2 (∑ k ∈ Finset.range n, resCountShift i k n)
      (∑ k ∈ Finset.range n,
        (binaryDigit n (k + 3) + if i ≤ threeBitWindow n k then 1 else 0)) := by
    refine modEq_sum_range _ _ fun k _ ↦ ?_
    have hrhs : (if threeBitWindow n k < i then binaryDigit n (k + 3)
        else binaryDigit n (k + 3) + 1) =
        binaryDigit n (k + 3) + if i ≤ threeBitWindow n k then 1 else 0 := by split_ifs <;> omega
    rw [← hrhs]; exact resCountShift_modEq_two hi k n
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum_mod
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum_mod
  have hdig : (∑' k : ℕ, binaryDigit n (k + 3)) = ∑ k ∈ Finset.range n, binaryDigit n (k + 3) :=
    tsum_eq_sum fun k hk ↦ by
      have hge : n ≤ k := le_of_not_gt (Finset.mem_range.not.mp hk)
      exact binaryDigit_eq_zero_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right zero_lt_two (by omega)))
  rw [hdig, ncard_le_threeBitWindow_eq_card_filter hi1 Nat.lt_two_pow_self]
  exact hsum_mod

/-- Modulo-$2$ congruence for $A_i(n)$ ($i \in \{1, 3, 5, 7\}$) for any binary representation $a$
of $n$. -/
theorem resWeightSum_modEq_two_of_isBinaryRepresentation {n i : ℕ} {a : ℕ → ℕ}
    (ha : IsBinaryRepresentation n a) (hi : i ∈ ({1, 3, 5, 7} : Finset ℕ)) :
    Nat.ModEq 2 (resWeightSum i n)
      ((∑' k : ℕ, a (k + 3)) +
        {k : ℕ | i ≤ ∑ j ∈ Finset.Icc k (k + 2), 2 ^ (j - k) * a j}.ncard) := by
  have ha_eq : a = binaryDigit n := isBinaryRepresentation_iff.mp ha
  subst ha_eq
  have hwin : ∀ k, (∑ j ∈ Finset.Icc k (k + 2), 2 ^ (j - k) * binaryDigit n j) =
      threeBitWindow n k := fun k ↦ by
    rw [threeBitWindow_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hwin]; exact resWeightSum_modEq_two hi n

end ResidueWeightCountingAndModTwo

end Papers.arxiv_2101_01567
