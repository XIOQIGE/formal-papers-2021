module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Rudnick, "On the sum of digits of
   $1/M$ in $\mathbb{F}_q[x]$", arXiv:2108.10142v1, https://arxiv.org/abs/2108.10142v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Integer Base-$b$ Digits of $1/p$

This module formalizes Subsection 1 (Integers) of Zeev Rudnick's paper
*"On the sum of digits of $1/M$ in $\mathbb{F}_q[x]$"* (`arXiv:2108.10142v1`).

For an integer base $b \ge 2$ and a prime $p$ coprime to $b$, the base-$b$ expansion of $1/p$
is purely periodic with period $T = \mathrm{ord}(b, p) \mid (p - 1)$. When $T$ is even — in
particular, when $b$ is a primitive root modulo $p$ ($T = p - 1$ for odd $p$, and directly
for $p = 2$) — Midy's complementarity $a_k + a_{k + T/2} = b - 1$ implies that the average
digit equals $(b - 1) / 2$.

## Main declarations

- `intRecipRem`, `intRecipDigit`, `intRecipDigitOne`: $0$-indexed remainders, $0$-indexed
  base-$b$ digits, and $1$-indexed base-$b$ digits of $1/p$.
- `intRecipDigit_lt`, `intRecipRem_mul_eq`: digit upper bound and Euclidean division step.
- `inv_nat_eq_sum_add_rem`, `hasSum_intRecipDigit`: exact rational partial-sum formula and
  convergent infinite base-$b$ series in `ℝ`.
- `intRecipPeriod`, `intRecipPeriod_pos`, `intRecipPeriod_dvd_pred`,
  `two_le_intRecipPeriod_of_ne_one`, `intRecipDigit_periodic`,
  `intRecipPeriod_dvd_of_periodic`: multiplicative order $T = \mathrm{ord}(b, p)$ and minimal
  periodicity of the digit sequence.
- `intAvgDigit`, `intAvgDigit_eq_sum_pred`, `tendsto_intAvgDigit_cesaro`: average digit over
  one period, over $p - 1$ digits, and as the Cesàro limit.
- `intRecipDigit_add_half_period`, `intAvgDigit_eq_of_even_period`,
  `intAvgDigit_of_primitive_root`: Midy's complementarity and the unbiased average digit
  $(b - 1) / 2$ for even periods and primitive roots.

## Source correspondence

- Subsection 1 (Integers, lines 126–154) and Eq. (1) of
  `main.tex` (`arXiv:2108.10142v1`).
-/

@[expose] public section

namespace Papers.arxiv_2108_10142

section DigitsAndSeries

/-- The $k$-th remainder $b^k \bmod p$ ($0$-indexed) in the base-$b$ division algorithm for
$1/p$. -/
def intRecipRem (b p k : ℕ) : ℕ :=
  (b ^ k) % p

/-- Unfolding lemma for `intRecipRem`. -/
theorem intRecipRem_def (b p k : ℕ) : intRecipRem b p k = (b ^ k) % p :=
  rfl

/-- At index $0$, the remainder is $1 \bmod p$. -/
@[simp]
theorem intRecipRem_zero (b p : ℕ) : intRecipRem b p 0 = 1 % p := by
  rw [intRecipRem_def, pow_zero]

/-- Each remainder is strictly less than $p$ when $0 < p$. -/
theorem intRecipRem_lt (b p k : ℕ) (hp : 0 < p) : intRecipRem b p k < p :=
  Nat.mod_lt (b ^ k) hp

/-- Recurrence for successive remainders: $r_{k+1} = (r_k \cdot b) \bmod p$. -/
theorem intRecipRem_succ (b p k : ℕ) :
    intRecipRem b p (k + 1) = (intRecipRem b p k * b) % p := by
  rw [intRecipRem_def, intRecipRem_def, pow_succ, Nat.mod_mul_mod]

/-- The $k$-th $0$-indexed base-$b$ fractional digit $\lfloor (b^k \bmod p) b / p \rfloor$ of
$1/p$, so that $k = 0$ corresponds to the first digit after the radix point. -/
def intRecipDigit (b p k : ℕ) : ℕ :=
  ((b ^ k % p) * b) / p

/-- Unfolding lemma for `intRecipDigit`. -/
theorem intRecipDigit_def (b p k : ℕ) : intRecipDigit b p k = ((b ^ k % p) * b) / p :=
  rfl

/-- Base $0$ produces all-zero digits. -/
@[simp]
theorem intRecipDigit_zero_left (p k : ℕ) : intRecipDigit 0 p k = 0 := by
  rw [intRecipDigit_def, mul_zero, Nat.zero_div]

/-- Denominator $0$ produces all-zero digits under natural-number division. -/
@[simp]
theorem intRecipDigit_zero_right (b k : ℕ) : intRecipDigit b 0 k = 0 := by
  rw [intRecipDigit_def, Nat.div_zero]

/-- Denominator $1$ produces all-zero fractional digits. -/
@[simp]
theorem intRecipDigit_one_right (b k : ℕ) : intRecipDigit b 1 k = 0 := by
  rw [intRecipDigit_def, Nat.mod_one, zero_mul, Nat.zero_div]

/-- The $j$-th $1$-indexed base-$b$ fractional digit $a_j$ of $1/p$, matching the paper's
indexing $1/p = 0.\overline{a_1, a_2, \dots, a_T}$ for $j \ge 1$. -/
def intRecipDigitOne (b p j : ℕ) : ℕ :=
  intRecipDigit b p (j - 1)

/-- Unfolding lemma for `intRecipDigitOne`. -/
theorem intRecipDigitOne_def (b p j : ℕ) : intRecipDigitOne b p j = intRecipDigit b p (j - 1) :=
  rfl

/-- At index $0$, `intRecipDigitOne` defaults to `intRecipDigit b p 0`. -/
@[simp]
theorem intRecipDigitOne_zero (b p : ℕ) : intRecipDigitOne b p 0 = intRecipDigit b p 0 :=
  rfl

/-- The first $1$-indexed fractional digit equals the $0$-th $0$-indexed digit. -/
@[simp]
theorem intRecipDigitOne_one (b p : ℕ) : intRecipDigitOne b p 1 = intRecipDigit b p 0 :=
  rfl

/-- Shifting a positive $1$-indexed position $k + 1$ recovers the $0$-indexed digit at $k$. -/
@[simp]
theorem intRecipDigitOne_succ (b p k : ℕ) :
    intRecipDigitOne b p (k + 1) = intRecipDigit b p k :=
  rfl

/-- Every base-$b$ digit of $1/p$ is strictly less than $b$ when $1 < p$ and $0 < b$. -/
theorem intRecipDigit_lt {b p : ℕ} (hp : 1 < p) (hb : 0 < b) (k : ℕ) :
    intRecipDigit b p k < b := by
  rw [intRecipDigit_def]
  have hmod : b ^ k % p < p := Nat.mod_lt (b ^ k) (by omega)
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hmod hb)

/-- Euclidean division identity linking the $k$-th remainder, $k$-th digit, and $(k+1)$-th
remainder: $(b^k \bmod p) \cdot b = a_{k+1} p + (b^{k+1} \bmod p)$. -/
theorem intRecipRem_mul_eq (b p k : ℕ) :
    (b ^ k % p) * b = intRecipDigit b p k * p + b ^ (k + 1) % p := by
  rw [intRecipDigit_def, pow_succ, ← Nat.mod_mul_mod (b ^ k) b p,
    mul_comm (((b ^ k % p) * b) / p) p, Nat.div_add_mod]

/-- Exact rational partial-sum formula with remainder after $N$ base-$b$ digits of $1/p$. -/
theorem inv_nat_eq_sum_add_rem {b p : ℕ} (hp : 1 < p) (hb : 0 < b) (N : ℕ) :
    (1 : ℚ) / p =
      (∑ k ∈ Finset.range N, (intRecipDigit b p k : ℚ) / (b : ℚ) ^ (k + 1)) +
        ((b ^ N % p : ℕ) : ℚ) / ((p : ℚ) * (b : ℚ) ^ N) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    rw [Nat.mod_eq_of_lt hp, Nat.cast_one]
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrem : ((b ^ N % p : ℕ) : ℚ) * (b : ℚ) =
        (intRecipDigit b p N : ℚ) * (p : ℚ) + ((b ^ (N + 1) % p : ℕ) : ℚ) := by
      exact_mod_cast intRecipRem_mul_eq b p N
    rw [pow_succ (b : ℚ) N]
    field_simp
    linear_combination hrem

/-- Infinite base-$b$ series expansion $\sum_{k=0}^{\infty} a_{k+1} / b^{k+1} = 1/p$ in
`ℝ`. -/
theorem hasSum_intRecipDigit {b p : ℕ} (hp : 1 < p) (hb : 2 ≤ b) :
    HasSum (fun k : ℕ ↦ (intRecipDigit b p k : ℝ) / (b : ℝ) ^ (k + 1)) ((p : ℝ)⁻¹) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (intRecipDigit b p k : ℝ) / (b : ℝ) ^ (k + 1) := fun k ↦ by
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (intRecipDigit b p k : ℝ) / (b : ℝ) ^ (k + 1)) =
        (p : ℝ)⁻¹ - ((b ^ N % p : ℕ) : ℝ) / ((p : ℝ) * (b : ℝ) ^ N) := by
    intro N
    have hq : (1 : ℝ) / (p : ℝ) =
        (∑ k ∈ Finset.range N, (intRecipDigit b p k : ℝ) / (b : ℝ) ^ (k + 1)) +
          ((b ^ N % p : ℕ) : ℝ) / ((p : ℝ) * (b : ℝ) ^ N) := by
      have hq0 := congrArg (Rat.cast : ℚ → ℝ) (@inv_nat_eq_sum_add_rem b p hp (by omega) N)
      push_cast at hq0
      exact hq0
    linarith [one_div (p : ℝ)]
  simp_rw [hpart]
  have hp_pos : (0 : ℝ) < p := by positivity
  have hb_gt1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hbinv_nonneg : 0 ≤ (b : ℝ)⁻¹ := by positivity
  have hbinv_lt1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt1
  have hpow : Filter.Tendsto (fun N : ℕ ↦ ((b : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbinv_nonneg hbinv_lt1
  have hrem_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ ((b ^ N % p : ℕ) : ℝ) / ((p : ℝ) * (b : ℝ) ^ N))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow ?_ ?_
    · intro N
      positivity
    · intro N
      have hmod_le : ((b ^ N % p : ℕ) : ℝ) ≤ p := by
        exact_mod_cast (Nat.mod_lt (b ^ N) (by omega)).le
      have hden_pos : 0 < (p : ℝ) * (b : ℝ) ^ N := by positivity
      calc
        ((b ^ N % p : ℕ) : ℝ) / ((p : ℝ) * (b : ℝ) ^ N)
            ≤ (p : ℝ) / ((p : ℝ) * (b : ℝ) ^ N) := div_le_div_of_nonneg_right hmod_le hden_pos.le
        _ = ((b : ℝ)⁻¹) ^ N := by
            rw [inv_pow, div_eq_mul_inv, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ hp_pos.ne', one_mul]
  simpa using tendsto_const_nhds.sub hrem_tendsto

end DigitsAndSeries

section Periodicity

/-- The multiplicative period $T = \mathrm{ord}(b, p)$ of $b$ modulo $p$, defined as the
multiplicative order of $b$ in $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def intRecipPeriod (b p : ℕ) : ℕ :=
  orderOf (b : ZMod p)

/-- Unfolding lemma for `intRecipPeriod`. -/
theorem intRecipPeriod_def (b p : ℕ) : intRecipPeriod b p = orderOf (b : ZMod p) :=
  rfl

private lemma zmod_ne_zero_of_prime_coprime {b p : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p b) : (b : ZMod p) ≠ 0 := by
  intro hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  exact (hp.coprime_iff_not_dvd.mp hcop) hz

/-- For a prime $p$ coprime to $b$, the multiplicative period $T = \mathrm{ord}(b, p)$ is
strictly positive. -/
theorem intRecipPeriod_pos {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) :
    0 < intRecipPeriod b p := by
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_coprime hp hcop
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) hb0
  rw [intRecipPeriod_def]
  change 0 < orderOf (u : ZMod p)
  rw [orderOf_units]
  exact orderOf_pos u

/-- By Fermat's little theorem, the multiplicative period $T = \mathrm{ord}(b, p)$ divides
$p - 1$. -/
theorem intRecipPeriod_dvd_pred {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) :
    intRecipPeriod b p ∣ p - 1 := by
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := zmod_ne_zero_of_prime_coprime hp hcop
  rw [intRecipPeriod_def]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)

/-- If $b \not\equiv 1 \pmod p$, then the multiplicative period $T = \mathrm{ord}(b, p)$ is at
least $2$. -/
theorem two_le_intRecipPeriod_of_ne_one {b p : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p b) (hb1 : (b : ZMod p) ≠ 1) :
    2 ≤ intRecipPeriod b p := by
  have hpos : 0 < intRecipPeriod b p := intRecipPeriod_pos hp hcop
  have hne1 : intRecipPeriod b p ≠ 1 := by
    intro h1
    have hpow := pow_orderOf_eq_one (b : ZMod p)
    rw [← intRecipPeriod_def, h1, pow_one] at hpow
    exact hb1 hpow
  omega

/-- Pure periodicity of remainders modulo $p$: $b^{k + T} \bmod p = b^k \bmod p$. -/
theorem intRecipRem_periodic {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) (k : ℕ) :
    intRecipRem b p (k + intRecipPeriod b p) = intRecipRem b p k := by
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (zmod_ne_zero_of_prime_coprime hp hcop)
  rw [intRecipRem_def, intRecipRem_def, ← ZMod.val_natCast, ← ZMod.val_natCast]
  congr 1
  push_cast
  rw [pow_add, intRecipPeriod_def]
  change (u : ZMod p) ^ k * (u : ZMod p) ^ orderOf (u : ZMod p) = (u : ZMod p) ^ k
  have hu_pow : (u : ZMod p) ^ orderOf (u : ZMod p) = 1 := by
    rw [orderOf_units, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  rw [hu_pow, mul_one]

/-- Pure periodicity of base-$b$ digits of $1/p$: $a_{k + T} = a_k$ for all $k$. -/
theorem intRecipDigit_periodic {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) (k : ℕ) :
    intRecipDigit b p (k + intRecipPeriod b p) = intRecipDigit b p k := by
  rw [intRecipDigit_def, intRecipDigit_def]
  have hrem : b ^ (k + intRecipPeriod b p) % p = b ^ k % p :=
    intRecipRem_periodic hp hcop k
  rw [hrem]

/-- Minimality of $T = \mathrm{ord}(b, p)$: any positive period $m$ of the base-$b$ digit
sequence of $1/p$ is a multiple of $T$. -/
theorem intRecipPeriod_dvd_of_periodic {b p m : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p b) (hb : 2 ≤ b) (hm : 0 < m)
    (hper : ∀ k : ℕ, intRecipDigit b p (k + m) = intRecipDigit b p k) :
    intRecipPeriod b p ∣ m := by
  let f : ℕ → ℝ := fun k ↦ (intRecipDigit b p k : ℝ) / (b : ℝ) ^ (k + 1)
  have hf : HasSum f ((p : ℝ)⁻¹) := hasSum_intRecipDigit hp.one_lt hb
  have hshift_eq : ∀ k : ℕ, f (k + m) = f k * ((b : ℝ)⁻¹) ^ m := by
    intro k
    dsimp only [f]
    rw [hper k, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← mul_inv]
    congr 1
    ring
  have hshift_sum : HasSum (fun k : ℕ ↦ f (k + m)) ((p : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ m) := by
    simpa only [hshift_eq] using hf.mul_right (((b : ℝ)⁻¹) ^ m)
  have hadd_iff : HasSum (fun k : ℕ ↦ f (k + m)) ((p : ℝ)⁻¹ - ∑ k ∈ Finset.range m, f k) :=
    (hasSum_nat_add_iff' m).mpr hf
  have heq_real :
      (p : ℝ)⁻¹ - ∑ k ∈ Finset.range m, f k = (p : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ m :=
    hadd_iff.unique hshift_sum
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_mul : ∀ k ∈ Finset.range m,
      f k * ((p : ℝ) * (b : ℝ) ^ m) =
        (p : ℝ) * ((intRecipDigit b p k : ℝ) * (b : ℝ) ^ (m - 1 - k)) := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    dsimp only [f]
    have hsplit : m = (k + 1) + (m - 1 - k) := by omega
    have hbk : (b : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hb0
    conv_lhs => rhs; rhs; rw [hsplit, pow_add]
    field_simp
  have hsum_mul :
      (∑ k ∈ Finset.range m, f k) * ((p : ℝ) * (b : ℝ) ^ m) =
        (p : ℝ) * ∑ k ∈ Finset.range m,
          (intRecipDigit b p k : ℝ) * (b : ℝ) ^ (m - 1 - k) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl hpow_mul
  have hmul_eq :
      ((p : ℝ)⁻¹ - ∑ k ∈ Finset.range m, f k) * ((p : ℝ) * (b : ℝ) ^ m) =
        ((p : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ m) * ((p : ℝ) * (b : ℝ) ^ m) := by
    rw [heq_real]
  rw [sub_mul, hsum_mul] at hmul_eq
  have hlhs1 : (p : ℝ)⁻¹ * ((p : ℝ) * (b : ℝ) ^ m) = (b : ℝ) ^ m := by
    field_simp
  have hrhs1 : ((p : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ m) * ((p : ℝ) * (b : ℝ) ^ m) = 1 := by
    rw [mul_assoc (p : ℝ)⁻¹, mul_comm (((b : ℝ)⁻¹) ^ m), ← mul_assoc (p : ℝ)⁻¹, hlhs1,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero m hb0)]
  rw [hlhs1, hrhs1] at hmul_eq
  have h1_le_bm : 1 ≤ b ^ m := (Nat.one_lt_pow hm.ne' hb).le
  have hnat_eq :
      b ^ m - 1 = p * ∑ k ∈ Finset.range m, intRecipDigit b p k * b ^ (m - 1 - k) := by
    have hreal_nat :
        ((b ^ m - 1 : ℕ) : ℝ) =
          ((p * ∑ k ∈ Finset.range m, intRecipDigit b p k * b ^ (m - 1 - k) : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1_le_bm]
      push_cast
      linarith [hmul_eq]
    exact_mod_cast hreal_nat
  have hzmod : (b : ZMod p) ^ m = 1 := by
    have h0 : ((b ^ m - 1 : ℕ) : ZMod p) = 0 := by
      rw [hnat_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_sub h1_le_bm, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (zmod_ne_zero_of_prime_coprime hp hcop)
  have hu_pow : u ^ m = 1 := by
    ext
    push_cast
    exact hzmod
  rw [intRecipPeriod_def]
  change orderOf (u : ZMod p) ∣ m
  rw [orderOf_units]
  exact orderOf_dvd_of_pow_eq_one hu_pow

end Periodicity

section AverageDigit

/-- The average base-$b$ digit $A(p) = \frac{1}{T} \sum_{j=1}^T a_j$ of $1/p$ over one
multiplicative period $T = \mathrm{ord}(b, p)$. -/
noncomputable def intAvgDigit (b p : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (intRecipPeriod b p), (intRecipDigit b p k : ℚ)) / (intRecipPeriod b p)

/-- Unfolding lemma for `intAvgDigit`. -/
theorem intAvgDigit_def (b p : ℕ) :
    intAvgDigit b p =
      (∑ k ∈ Finset.range (intRecipPeriod b p), (intRecipDigit b p k : ℚ)) /
        (intRecipPeriod b p) :=
  rfl

private lemma periodic_add_mul {α : Type*} (g : ℕ → α) (T : ℕ)
    (hper : ∀ k : ℕ, g (k + T) = g k) (q k : ℕ) :
    g (k + T * q) = g k := by
  induction q with
  | zero =>
    rw [mul_zero, add_zero]
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, hper, ih]

private lemma sum_range_mul_of_periodic {α : Type*} [AddCommMonoid α]
    (g : ℕ → α) (T : ℕ) (hper : ∀ k : ℕ, g (k + T) = g k) (q : ℕ) :
    ∑ k ∈ Finset.range (T * q), g k = q • ∑ k ∈ Finset.range T, g k := by
  induction q with
  | zero =>
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_smul]
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hlast : ∑ k ∈ Finset.range T, g (T * q + k) = ∑ k ∈ Finset.range T, g k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (T * q) k]
      exact periodic_add_mul g T hper q k
    rw [hlast, succ_nsmul]

/-- The average digit $A(p)$ over one period $T = \mathrm{ord}(b, p)$ equals the average over
$p - 1$ digits: $A(p) = \frac{1}{p - 1} \sum_{j=1}^{p-1} a_j$. -/
theorem intAvgDigit_eq_sum_pred {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) :
    intAvgDigit b p =
      (∑ k ∈ Finset.range (p - 1), (intRecipDigit b p k : ℚ)) / (p - 1) := by
  rw [intAvgDigit_def]
  set T := intRecipPeriod b p
  have hT_pos : 0 < T := intRecipPeriod_pos hp hcop
  have hdvd : T ∣ p - 1 := intRecipPeriod_dvd_pred hp hcop
  obtain ⟨q, hq⟩ := hdvd
  have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq0 : q = 0 := by omega
    rw [hq_eq0, mul_zero] at hq
    omega
  have hsum :
      (∑ k ∈ Finset.range (p - 1), (intRecipDigit b p k : ℚ)) =
        (q : ℚ) * ∑ k ∈ Finset.range T, (intRecipDigit b p k : ℚ) := by
    rw [hq]
    have hper : ∀ k : ℕ, (intRecipDigit b p (k + T) : ℚ) = (intRecipDigit b p k : ℚ) := by
      intro k
      exact_mod_cast intRecipDigit_periodic hp hcop k
    rw [sum_range_mul_of_periodic (fun k ↦ (intRecipDigit b p k : ℚ)) T hper q, nsmul_eq_mul]
  have hpred_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_le
  have hden : (p : ℚ) - 1 = (T : ℚ) * (q : ℚ) := by
    rw [← hpred_cast, hq, Nat.cast_mul]
  have hT0 : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT_pos.ne'
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  rw [hsum, hden]
  field_simp

/-- Cesàro convergence of the base-$b$ digits of $1/p$ to the period average $A(p)$:
$\lim_{N \to \infty} \frac{1}{N} \sum_{j=1}^N a_j = A(p)$. -/
theorem tendsto_intAvgDigit_cesaro {b p : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p b) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range N, (intRecipDigit b p k : ℝ)) / N)
      Filter.atTop
      (nhds (intAvgDigit b p : ℝ)) := by
  set T := intRecipPeriod b p
  have hT_pos : 0 < T := intRecipPeriod_pos hp hcop
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  let f : ℕ → ℝ := fun k ↦ (intRecipDigit b p k : ℝ)
  set S : ℝ := ∑ k ∈ Finset.range T, f k
  have havg_real : (intAvgDigit b p : ℝ) = S / T := by
    rw [intAvgDigit_def]
    push_cast
    rfl
  rw [havg_real]
  have hper : ∀ k : ℕ, f (k + T) = f k := fun k ↦ by
    dsimp only [f]
    exact_mod_cast intRecipDigit_periodic hp hcop k
  have hdecomp : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k) =
        ((N / T : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (N % T), f k := by
    intro N
    conv_lhs => rw [← Nat.div_add_mod N T, Finset.sum_range_add]
    congr 1
    · rw [sum_range_mul_of_periodic f T hper (N / T), nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm (T * (N / T)) k]
      exact periodic_add_mul f T hper (N / T) k
  have hrem_nonneg : ∀ N : ℕ, 0 ≤ ∑ k ∈ Finset.range (N % T), f k := fun N ↦
    Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hrem_le : ∀ N : ℕ, (∑ k ∈ Finset.range (N % T), f k) ≤ S := fun N ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.mod_lt N hT_pos).le)
      fun k _ _ ↦ Nat.cast_nonneg _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  have hlower :
      Filter.Tendsto (fun N : ℕ ↦ S / T - S / N) Filter.atTop (nhds (S / T)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat S)
  have hupper :
      Filter.Tendsto (fun N : ℕ ↦ S / T + S / N) Filter.atTop (nhds (S / T)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [hdecomp N, le_div_iff₀ hN_pos]
    have hN_eq : (N : ℝ) = (T : ℝ) * ((N / T : ℕ) : ℝ) + ((N % T : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N T).symm
    have hmod_le_T : ((N % T : ℕ) : ℝ) ≤ T := by
      exact_mod_cast (Nat.mod_lt N hT_pos).le
    have hrem0 : 0 ≤ ∑ k ∈ Finset.range (N % T), f k := hrem_nonneg N
    have hsub_mul : (S / T - S / N) * N = (N : ℝ) * (S / T) - S := by
      field_simp
    rw [hsub_mul, hN_eq]
    have h1 :
        ((T : ℝ) * ((N / T : ℕ) : ℝ) + ((N % T : ℕ) : ℝ)) * (S / T) - S =
          ((N / T : ℕ) : ℝ) * S + (((N % T : ℕ) : ℝ) / T - 1) * S := by
      field_simp
      ring
    have h2 : (((N % T : ℕ) : ℝ) / T - 1) * S ≤ 0 := by
      have hdiv_le : ((N % T : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_real_pos).mpr hmod_le_T
      nlinarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [hdecomp N, div_le_iff₀ hN_pos]
    have hN_eq : (N : ℝ) = (T : ℝ) * ((N / T : ℕ) : ℝ) + ((N % T : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N T).symm
    have hrem_le_S : (∑ k ∈ Finset.range (N % T), f k) ≤ S := hrem_le N
    have hmod_nonneg : (0 : ℝ) ≤ ((N % T : ℕ) : ℝ) := Nat.cast_nonneg _
    have hadd_mul : (S / T + S / N) * N = (N : ℝ) * (S / T) + S := by
      field_simp
    rw [hadd_mul, hN_eq]
    have h1 :
        ((T : ℝ) * ((N / T : ℕ) : ℝ) + ((N % T : ℕ) : ℝ)) * (S / T) + S =
          ((N / T : ℕ) : ℝ) * S + ((N % T : ℕ) : ℝ) * (S / T) + S := by
      field_simp
    have h2 : 0 ≤ ((N % T : ℕ) : ℝ) * (S / T) := by positivity
    linarith

end AverageDigit

section MidyAndPrimitiveRoots

private lemma zmod_pow_half_period_eq_neg_one {b p h : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p b) (hT : intRecipPeriod b p = h + h) :
    (b : ZMod p) ^ h = -1 := by
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  have hT_pos : 0 < intRecipPeriod b p := intRecipPeriod_pos hp hcop
  have hh_pos : 0 < h := by omega
  have hsq : ((b : ZMod p) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_two, ← hT, intRecipPeriod_def, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hdvd : intRecipPeriod b p ∣ h := by
      rw [intRecipPeriod_def]
      exact orderOf_dvd_of_pow_eq_one h1
    have hle : intRecipPeriod b p ≤ h := Nat.le_of_dvd hh_pos hdvd
    omega
  · exact hm1

private lemma rem_add_rem_half_period {b p h : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p b) (hT : intRecipPeriod b p = h + h) (m : ℕ) :
    b ^ m % p + b ^ (m + h) % p = p := by
  have hhalf : (b : ZMod p) ^ h = -1 := zmod_pow_half_period_eq_neg_one hp hcop hT
  have hr1_lt : b ^ m % p < p := Nat.mod_lt (b ^ m) hp.pos
  have hr2_lt : b ^ (m + h) % p < p := Nat.mod_lt (b ^ (m + h)) hp.pos
  have hr1_ne0 : b ^ m % p ≠ 0 := by
    intro hz
    have hdvd_pow : p ∣ b ^ m := Nat.dvd_of_mod_eq_zero hz
    exact (hp.coprime_iff_not_dvd.mp hcop) (hp.dvd_of_dvd_pow hdvd_pow)
  have hsum_pos : 0 < b ^ m % p + b ^ (m + h) % p := by omega
  have hsum_lt : b ^ m % p + b ^ (m + h) % p < p * 2 := by omega
  have hzmod : ((b ^ m % p + b ^ (m + h) % p : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow,
      pow_add, hhalf, mul_neg_one, add_neg_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hzmod
  obtain ⟨q, hq⟩ := hzmod
  rw [hq] at hsum_pos hsum_lt
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hsum_pos
  have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hsum_lt
  have hq_eq1 : q = 1 := by omega
  rw [hq, hq_eq1, mul_one]

/-- Midy's complementarity theorem: when the multiplicative period $T = \mathrm{ord}(b, p)$ is
even, complementary digits half a period apart sum to $b - 1$, i.e.
$a_{k+1} + a_{k + T/2 + 1} = b - 1$. -/
theorem intRecipDigit_add_half_period {b p : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hcop : Nat.Coprime p b) (heven : Even (intRecipPeriod b p)) (k : ℕ) :
    intRecipDigit b p k + intRecipDigit b p (k + intRecipPeriod b p / 2) = b - 1 := by
  obtain ⟨h, hT⟩ := heven
  have hhalf : intRecipPeriod b p / 2 = h := by omega
  rw [hhalf]
  have hr0 : b ^ k % p + b ^ (k + h) % p = p := rem_add_rem_half_period hp hcop hT k
  have hr1 : b ^ (k + 1) % p + b ^ (k + h + 1) % p = p := by
    simpa only [add_right_comm k 1 h] using rem_add_rem_half_period hp hcop hT (k + 1)
  have hdiv0 := intRecipRem_mul_eq b p k
  have hdiv1 := intRecipRem_mul_eq b p (k + h)
  have hmul :
      b * p = (intRecipDigit b p k + intRecipDigit b p (k + h) + 1) * p := by
    calc
      b * p = (b ^ k % p + b ^ (k + h) % p) * b := by rw [hr0, mul_comm]
      _ = (b ^ k % p) * b + (b ^ (k + h) % p) * b := add_mul _ _ _
      _ = (intRecipDigit b p k * p + b ^ (k + 1) % p) +
            (intRecipDigit b p (k + h) * p + b ^ (k + h + 1) % p) := by rw [hdiv0, hdiv1]
      _ = (intRecipDigit b p k + intRecipDigit b p (k + h)) * p +
            (b ^ (k + 1) % p + b ^ (k + h + 1) % p) := by ring
      _ = (intRecipDigit b p k + intRecipDigit b p (k + h) + 1) * p := by rw [hr1]; ring
  have hb_eq : b = intRecipDigit b p k + intRecipDigit b p (k + h) + 1 :=
    Nat.eq_of_mul_eq_mul_right hp.pos hmul
  omega

/-- When the multiplicative period $T = \mathrm{ord}(b, p)$ is even, the average base-$b$
digit of $1/p$ equals $(b - 1) / 2$. -/
theorem intAvgDigit_eq_of_even_period {b p : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hcop : Nat.Coprime p b) (heven : Even (intRecipPeriod b p)) :
    intAvgDigit b p = ((b : ℚ) - 1) / 2 := by
  have heven' := heven
  obtain ⟨h, hT⟩ := heven'
  have hT_pos : 0 < intRecipPeriod b p := intRecipPeriod_pos hp hcop
  have hh_pos : 0 < h := by omega
  have hhalf : intRecipPeriod b p / 2 = h := by omega
  rw [intAvgDigit_def, hT, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpair : ∀ k ∈ Finset.range h,
      ((intRecipDigit b p k : ℚ) + (intRecipDigit b p (h + k) : ℚ)) = (b : ℚ) - 1 := by
    intro k _
    have hnat := intRecipDigit_add_half_period hp hb hcop heven k
    rw [hhalf, add_comm k h] at hnat
    have hcast : ((intRecipDigit b p k + intRecipDigit b p (h + k) : ℕ) : ℚ) =
        ((b - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    exact hcast
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  push_cast
  field_simp
  ring

/-- When $b$ is a primitive root modulo $p$ ($\mathrm{ord}(b, p) = p - 1$, covering both odd
primes where $p - 1$ is even and $p = 2$), the average base-$b$ digit of $1/p$ equals
$(b - 1) / 2$. -/
theorem intAvgDigit_of_primitive_root {b p : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hcop : Nat.Coprime p b) (hprim : intRecipPeriod b p = p - 1) :
    intAvgDigit b p = ((b : ℚ) - 1) / 2 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hT1 : intRecipPeriod b 2 = 1 := hprim
    rw [intAvgDigit_def, hT1, Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one,
      intRecipDigit_def, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < 2), one_mul]
    have hmod2 : b % 2 = 1 := by
      by_contra h0
      have hdiv2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop hdiv2
    have hb_eq : b = 2 * (b / 2) + 1 := by omega
    have hcast : (b : ℚ) = 2 * ((b / 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast hb_eq
    linarith
  · have heven : Even (intRecipPeriod b p) := by
      rw [hprim]
      refine ⟨(p - 1) / 2, ?_⟩
      omega
    exact intAvgDigit_eq_of_even_period hp hb hcop heven

end MidyAndPrimitiveRoots

section Examples

/-- Concrete primitive-root example in base $10$ modulo $7$: $\mathrm{ord}(10, 7) = 6$. -/
theorem intRecipPeriod_ten_seven : intRecipPeriod 10 7 = 6 := by
  rw [intRecipPeriod_def]
  have h6 : (10 : ZMod 7) ^ 6 = 1 := by decide
  have hdvd : orderOf (10 : ZMod 7) ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpos : 0 < orderOf (10 : ZMod 7) :=
    intRecipPeriod_pos (by decide) (by decide)
  have hpow : (10 : ZMod 7) ^ orderOf (10 : ZMod 7) = 1 := pow_orderOf_eq_one (10 : ZMod 7)
  have hle : orderOf (10 : ZMod 7) ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  interval_cases h : orderOf (10 : ZMod 7) <;>
    first | omega | exact absurd hpow (by decide)

/-- Concrete primitive-root example in base $10$ modulo $7$: $A(7) = 9/2$. -/
theorem intAvgDigit_ten_seven : intAvgDigit 10 7 = 9 / 2 := by
  have havg := intAvgDigit_of_primitive_root (by decide) (by decide) (by decide)
    intRecipPeriod_ten_seven
  norm_num at havg ⊢
  exact havg

/-- Concrete primitive-root example for $p = 2$ in base $3$: $\mathrm{ord}(3, 2) = 1$ and
$A(2) = 1 = (3 - 1)/2$. -/
theorem intAvgDigit_three_two : intAvgDigit 3 2 = 1 := by
  have hT : intRecipPeriod 3 2 = 1 := by
    rw [intRecipPeriod_def]
    have h1 : (3 : ZMod 2) ^ 1 = 1 := by decide
    have hdvd : orderOf (3 : ZMod 2) ∣ 1 := orderOf_dvd_of_pow_eq_one h1
    exact Nat.dvd_one.mp hdvd
  have havg := intAvgDigit_of_primitive_root Nat.prime_two (by decide) (by decide) hT
  norm_num at havg ⊢
  exact havg

/-- Concrete non-primitive even-period example in base $10$ modulo $11$:
$\mathrm{ord}(10, 11) = 2$ and $A(11) = 9/2$. -/
theorem intAvgDigit_ten_eleven : intAvgDigit 10 11 = 9 / 2 := by
  have hT : intRecipPeriod 10 11 = 2 := by
    rw [intRecipPeriod_def]
    have h2 : (10 : ZMod 11) ^ 2 = 1 := by decide
    have hdvd : orderOf (10 : ZMod 11) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hpos : 0 < orderOf (10 : ZMod 11) :=
      intRecipPeriod_pos (by decide) (by decide)
    have hpow : (10 : ZMod 11) ^ orderOf (10 : ZMod 11) = 1 := pow_orderOf_eq_one (10 : ZMod 11)
    have hle : orderOf (10 : ZMod 11) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : orderOf (10 : ZMod 11) <;>
      first | omega | exact absurd hpow (by decide)
  have heven : Even (intRecipPeriod 10 11) := by
    rw [hT]
    exact ⟨1, rfl⟩
  have havg := intAvgDigit_eq_of_even_period (by decide) (by decide) (by decide) heven
  norm_num at havg ⊢
  exact havg

/-- Concrete odd-period biased example in base $2$ modulo $7$: $\mathrm{ord}(2, 7) = 3$ and
$A(7) = 1/3 < 1/2$. -/
theorem intAvgDigit_two_seven : intAvgDigit 2 7 = 1 / 3 := by
  have hT : intRecipPeriod 2 7 = 3 := by
    rw [intRecipPeriod_def]
    have h3 : (2 : ZMod 7) ^ 3 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have hpos : 0 < orderOf (2 : ZMod 7) :=
      intRecipPeriod_pos (by decide) (by decide)
    have hpow : (2 : ZMod 7) ^ orderOf (2 : ZMod 7) = 1 := pow_orderOf_eq_one (2 : ZMod 7)
    have hle : orderOf (2 : ZMod 7) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : orderOf (2 : ZMod 7) <;>
      first | omega | exact absurd hpow (by decide)
  rw [intAvgDigit_def, hT]
  norm_num [intRecipDigit_def, Finset.sum_range_succ]

end Examples

end Papers.arxiv_2108_10142
