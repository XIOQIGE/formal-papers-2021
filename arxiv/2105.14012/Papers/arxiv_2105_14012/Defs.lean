/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankar Sitaraman, "Note on Artin's
   Conjecture on Primitive Roots", arXiv:2105.14012, https://arxiv.org/abs/2105.14012. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArtinPrimitiveRoot.OrderReciprocalSum
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Definitions, Prime-Divisor Counters, and Cyclotomic Reduction (`arXiv:2105.14012`)

Foundational definitions and reduction identities for Sankar Sitaraman, *Note on Artin's Conjecture
on Primitive Roots* (`main.tex`, `arXiv:2105.14012`), formalized in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of the canonical
carriers `Int.IsArtinPrimitiveRoot`, `Int.ArtinPrimitiveRootConjecture`
(`PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic`), and `Int.artinOrderRecipSum`
(`PaperLib.NumberTheory.ArtinPrimitiveRoot.OrderReciprocalSum`):

1. **Primitive roots and Artin bases**: `IsPrimitiveRootMod` and `IsArtinBase`, bridged to
   `Int.IsArtinPrimitiveRoot` and `Int.ArtinPrimitiveRootConjecture`.
2. **Prime-divisor indicators and bounded counters**: `omegaPrime` ($\omega_p(m)$) and `omegaLe`
   ($\omega_x(m)$) counting primes $p \le x$ dividing $m$.
3. **Order-counting and cyclotomic sums**: `countPrimesOrder` ($N(j)$), `sumOmegaCyclotomicDiv`
   ($\sum_{1 \le j < x} \omega_x(\Phi_j(a))/j$), `sumOmegaPowSubOneDiv` ($W(x)$), and
   `sumOmegaPowSubOne` ($D(u)$), together with the reduction chain
   $S(x) = \sum_{1 \le j < x} N(j)/j \le \sum_{1 \le j < x} \omega_x(\Phi_j(a))/j \le W(x)$.

## Main declarations

- `IsPrimitiveRootMod`, `IsArtinBase`, `isArtinPrimitiveRoot_iff_isPrimitiveRootMod`,
  `isArtinPrimitiveRoot_of_artinPrimitiveRootConjecture`.
- `omegaPrime`, `omegaLe`, `omegaLe_eq_sum_primesLE`.
- `countPrimesOrder`, `prime_dvd_cyclotomic_eval_of_orderOf_eq`,
  `countPrimesOrder_le_omegaLe_cyclotomic`, `omegaLe_cyclotomic_le_omegaLe_pow_sub_one`,
  `sumOmegaCyclotomicDiv`, `sumOmegaPowSubOneDiv`, `sumOmegaPowSubOne`,
  `artinOrderRecipSum_eq_sum_countPrimesOrder`, `artinOrderRecipSum_le_sumOmegaCyclotomicDiv`,
  `sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv`, `artinOrderRecipSum_le_sumOmegaPowSubOneDiv`,
  `sumOmegaPowSubOne_eq_sum_primesLE`.

## Source correspondence

- `main.tex` (lines 45--63, 73--74, 122--133, 155--170).
-/

@[expose] public section

namespace Papers.arxiv_2105_14012

open Filter Finset

/-! ### 1. Primitive Roots Modulo Primes, Artin Bases, and Order-Reciprocal Sums -/

/-- An integer `a : ℤ` is a **primitive root modulo `p`** (`p : ℕ`) if `p` is prime and the
multiplicative order of `(a : ZMod p)` equals `p - 1`. -/
def IsPrimitiveRootMod (a : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (a : ZMod p) = p - 1

/-- Definitional equality for `IsPrimitiveRootMod`. -/
lemma isPrimitiveRootMod_def (a : ℤ) (p : ℕ) :
    IsPrimitiveRootMod a p = (p.Prime ∧ orderOf (a : ZMod p) = p - 1) :=
  rfl

/-- Unfolding characterization of `IsPrimitiveRootMod`. -/
@[simp, grind =]
theorem isPrimitiveRootMod_iff {a : ℤ} {p : ℕ} :
    IsPrimitiveRootMod a p ↔ p.Prime ∧ orderOf (a : ZMod p) = p - 1 :=
  Iff.rfl

/-- An integer `a : ℤ` is an **Artin base** if `a ≠ -1` and `a` is not a square in `ℤ`. -/
def IsArtinBase (a : ℤ) : Prop :=
  a ≠ -1 ∧ ¬ IsSquare a

/-- Definitional equality for `IsArtinBase`. -/
lemma isArtinBase_def (a : ℤ) : IsArtinBase a = (a ≠ -1 ∧ ¬ IsSquare a) :=
  rfl

/-- Unfolding characterization of `IsArtinBase`. -/
@[simp, grind =]
theorem isArtinBase_iff {a : ℤ} : IsArtinBase a ↔ a ≠ -1 ∧ ¬ IsSquare a :=
  Iff.rfl

/-- `2` is an Artin base. -/
theorem isArtinBase_two : IsArtinBase 2 := by
  refine ⟨by omega, ?_⟩
  rintro ⟨k, hk⟩
  have h1 : k ≤ 1 := by nlinarith
  have h2 : -1 ≤ k := by nlinarith
  interval_cases k <;> omega

/-- `-2` is an Artin base. -/
theorem isArtinBase_neg_two : IsArtinBase (-2) := by
  refine ⟨by omega, ?_⟩
  rintro ⟨k, hk⟩
  nlinarith [mul_self_nonneg k]

/-- Bridge between `Int.IsArtinPrimitiveRoot` (`PaperLib.NumberTheory.ArtinPrimitiveRoot.Basic`)
and `IsPrimitiveRootMod`. -/
theorem isArtinPrimitiveRoot_iff_isPrimitiveRootMod (a : ℤ) :
    Int.IsArtinPrimitiveRoot a ↔ {p : ℕ | IsPrimitiveRootMod a p}.Infinite :=
  Iff.rfl

/-- Conditional instantiation of `Int.ArtinPrimitiveRootConjecture` on any `IsArtinBase a`. -/
theorem isArtinPrimitiveRoot_of_artinPrimitiveRootConjecture
    (h : Int.ArtinPrimitiveRootConjecture) {a : ℤ} (ha : IsArtinBase a) :
    Int.IsArtinPrimitiveRoot a :=
  h a ha.1 ha.2

/-- Concrete witness that `2` is a primitive root modulo `11`. -/
theorem isPrimitiveRootMod_two_eleven : IsPrimitiveRootMod 2 11 := by
  refine ⟨by norm_num, ?_⟩
  have h10 : ((2 : ℤ) : ZMod 11) ^ 10 = 1 := by decide
  refine orderOf_eq_of_pow_and_pow_div_prime h10 fun q hq hdvd ↦ ?_
  have hq2 := hq.two_le
  have hq10 : q ≤ 10 := Nat.le_of_dvd (by decide) hdvd
  interval_cases q <;>
    simp_all only [Int.cast_ofNat, Nat.add_one_sub_one, Nat.reduceDiv, Nat.ofNat_pos, Nat.div_self,
      pow_one, ne_eq] <;> decide

/-! ### 2. Prime-Divisor Indicators and Bounded Counters -/

private lemma not_prime_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := fun hd ↦ by
  have h1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
  have hp2 := hp.two_le
  omega

/-- Single-prime divisibility indicator $\omega_p(m)$ (`1` if `p` is prime and `p ∣ m`,
and `0` otherwise). -/
def omegaPrime (p : ℕ) (m : ℤ) : ℕ := if p.Prime ∧ (p : ℤ) ∣ m then 1 else 0

/-- Definitional equality for `omegaPrime`. -/
lemma omegaPrime_def (p : ℕ) (m : ℤ) :
    omegaPrime p m = if p.Prime ∧ (p : ℤ) ∣ m then 1 else 0 := rfl

@[simp, grind =] theorem omegaPrime_eq_one_iff {p : ℕ} {m : ℤ} :
    omegaPrime p m = 1 ↔ p.Prime ∧ (p : ℤ) ∣ m := by
  rw [omegaPrime_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem omegaPrime_eq_zero_iff {p : ℕ} {m : ℤ} :
    omegaPrime p m = 0 ↔ ¬ (p.Prime ∧ (p : ℤ) ∣ m) := by
  rw [omegaPrime_def]; split_ifs with h <;> simp [h]

/-- Value of `omegaPrime` when `p` is prime and divides `m`. -/
theorem omegaPrime_of_dvd {p : ℕ} {m : ℤ} (hp : p.Prime) (hd : (p : ℤ) ∣ m) : omegaPrime p m = 1 :=
  omegaPrime_eq_one_iff.mpr ⟨hp, hd⟩

/-- Value of `omegaPrime` when `p` does not divide `m`. -/
theorem omegaPrime_of_not_dvd {p : ℕ} {m : ℤ} (hd : ¬ (p : ℤ) ∣ m) : omegaPrime p m = 0 :=
  omegaPrime_eq_zero_iff.mpr fun h ↦ hd h.2

/-- Value of `omegaPrime` when `p` is not prime. -/
theorem omegaPrime_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (m : ℤ) : omegaPrime p m = 0 :=
  omegaPrime_eq_zero_iff.mpr fun h ↦ hp h.1

@[simp, grind =] theorem omegaPrime_zero_right (p : ℕ) :
    omegaPrime p 0 = if p.Prime then 1 else 0 := by simp [omegaPrime_def]

@[simp, grind =] theorem omegaPrime_one_right (p : ℕ) : omegaPrime p 1 = 0 :=
  omegaPrime_eq_zero_iff.mpr fun ⟨hp, hd⟩ ↦ not_prime_dvd_one hp hd

@[simp, grind =] theorem omegaPrime_neg_one_right (p : ℕ) : omegaPrime p (-1) = 0 :=
  omegaPrime_eq_zero_iff.mpr fun ⟨hp, hd⟩ ↦ not_prime_dvd_one hp (dvd_neg.mp hd)

/-- Sign invariance of `omegaPrime`. -/
theorem omegaPrime_neg (p : ℕ) (m : ℤ) : omegaPrime p (-m) = omegaPrime p m := by
  simp [omegaPrime_def]

/-- `omegaPrime` is bounded by `1`. -/
theorem omegaPrime_le_one (p : ℕ) (m : ℤ) : omegaPrime p m ≤ 1 := by
  rw [omegaPrime_def]; split_ifs <;> omega

/-- For prime `p`, `omegaPrime p m` reduces to the divisibility indicator. -/
theorem omegaPrime_eq_ite_of_prime {p : ℕ} (hp : p.Prime) (m : ℤ) :
    omegaPrime p m = if (p : ℤ) ∣ m then 1 else 0 := by simp [omegaPrime_def, hp]

/-- Number of primes `p ≤ x` dividing `m : ℤ`, corresponding to $\omega_x(m)$. -/
noncomputable def omegaLe (m : ℤ) (x : ℝ) : ℕ :=
  ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p : ℤ) ∣ m)).card

/-- Definitional equality for `omegaLe`. -/
lemma omegaLe_def (m : ℤ) (x : ℝ) :
    omegaLe m x = ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p : ℤ) ∣ m)).card := rfl

private lemma primesLE_floor_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) : Nat.primesLE ⌊x⌋₊ = ∅ := by
  have hfloor : ⌊x⌋₊ ≤ 1 := by
    by_cases hx0 : x ≤ 0
    · rw [Nat.floor_of_nonpos hx0]; decide
    · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt (le_of_not_ge hx0)).mpr (by exact_mod_cast hx); omega
  exact Finset.subset_empty.mp ((Nat.primesLE_mono hfloor).trans (by simp))

@[simp, grind =] theorem omegaLe_of_lt_two (m : ℤ) {x : ℝ} (hx : x < 2) : omegaLe m x = 0 := by
  simp [omegaLe_def, primesLE_floor_eq_empty_of_lt_two hx]

/-- At `m = 0`, `omegaLe` equals `(Nat.primesLE ⌊x⌋₊).card`. -/
theorem omegaLe_zero_left_eq_card (x : ℝ) : omegaLe 0 x = (Nat.primesLE ⌊x⌋₊).card := by
  simp [omegaLe_def]

/-- At `m = 0`, `omegaLe 0 x = Nat.primeCounting ⌊x⌋₊`. -/
theorem omegaLe_zero_left (x : ℝ) : omegaLe 0 x = Nat.primeCounting ⌊x⌋₊ := by
  rw [omegaLe_zero_left_eq_card, Nat.primesLE_card_eq_primeCounting]

@[simp, grind =] theorem omegaLe_one_left (x : ℝ) : omegaLe 1 x = 0 := by
  rw [omegaLe_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p hp hd ↦ not_prime_dvd_one (Nat.prime_of_mem_primesLE hp) hd

@[simp, grind =] theorem omegaLe_neg_one_left (x : ℝ) : omegaLe (-1) x = 0 := by
  rw [omegaLe_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p hp hd ↦ not_prime_dvd_one (Nat.prime_of_mem_primesLE hp) (dvd_neg.mp hd)

/-- Sign invariance of `omegaLe`. -/
theorem omegaLe_neg (m : ℤ) (x : ℝ) : omegaLe (-m) x = omegaLe m x := by simp [omegaLe_def]

/-- Evaluation of `omegaLe` on natural-number casts. -/
theorem omegaLe_natCast (n : ℕ) (x : ℝ) :
    omegaLe (n : ℤ) x = ((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ p ∣ n)).card := by
  simp [omegaLe_def, Int.natCast_dvd_natCast]

/-- `x ↦ omegaLe m x` is monotone nondecreasing on `ℝ`. -/
theorem omegaLe_mono_right (m : ℤ) : Monotone (omegaLe m) := fun _ _ hxy ↦ by
  rw [omegaLe_def, omegaLe_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Nat.primesLE_mono (Nat.floor_mono hxy)))

/-- Monotonicity of `omegaLe` under divisibility in `ℤ`. -/
theorem omegaLe_dvd {m n : ℤ} (h : m ∣ n) (x : ℝ) : omegaLe m x ≤ omegaLe n x := by
  rw [omegaLe_def, omegaLe_def]
  exact Finset.card_le_card fun _ hp ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, dvd_trans (Finset.mem_filter.mp hp).2 h⟩

/-- `omegaLe m x` is bounded above by `Nat.primeCounting ⌊x⌋₊`. -/
theorem omegaLe_le_primeCounting (m : ℤ) (x : ℝ) : omegaLe m x ≤ Nat.primeCounting ⌊x⌋₊ :=
  (omegaLe_dvd (dvd_zero m) x).trans_eq (omegaLe_zero_left x)

/-- For nonzero `m : ℤ`, `omegaLe m x` is bounded above by `m.natAbs.cardDistinctFactors`. -/
theorem omegaLe_le_cardDistinctFactors {m : ℤ} (hm : m ≠ 0) (x : ℝ) :
    omegaLe m x ≤ ArithmeticFunction.cardDistinctFactors m.natAbs := by
  rw [omegaLe_def, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  refine Finset.card_le_card fun _ hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_le, hdvd⟩
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primesLE hp_le, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hm⟩

/-- `omegaLe m x` written as a sum of `0`/`1` divisibility indicators over primes `p ≤ x`. -/
theorem omegaLe_prime_indicator (m : ℤ) (x : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, if (p : ℤ) ∣ m then 1 else 0) = omegaLe m x := by
  rw [omegaLe_def, Finset.card_filter]

/-- `omegaLe m x` written as a sum of `omegaPrime p m` over `Nat.primesLE ⌊x⌋₊`. -/
theorem omegaLe_eq_sum_primesLE (m : ℤ) (x : ℝ) :
    omegaLe m x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, omegaPrime p m := by
  rw [← omegaLe_prime_indicator]
  exact Finset.sum_congr rfl fun p hp ↦
    (omegaPrime_eq_ite_of_prime (Nat.prime_of_mem_primesLE hp) m).symm

/-! ### 3. Order-Counting and Cyclotomic Divisor Sums -/

/-- Number of primes `p < x` with `p ∤ a` and `orderOf (a : ZMod p) = j`, denoted $N(j)$. -/
noncomputable def countPrimesOrder (a : ℤ) (x : ℝ) (j : ℕ) : ℕ :=
  ((Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a ∧ orderOf (a : ZMod p) = j)).card

/-- Definitional equality for `countPrimesOrder`. -/
lemma countPrimesOrder_def (a : ℤ) (x : ℝ) (j : ℕ) :
    countPrimesOrder a x j = ((Nat.primesBelow ⌈x⌉₊).filter
      (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a ∧ orderOf (a : ZMod p) = j)).card := rfl

private lemma orderOf_zmod_pos_and_le_pred {p : ℕ} (hp : p.Prime) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    0 < orderOf (a : ZMod p) ∧ orderOf (a : ZMod p) ∣ p - 1 := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit (a : ZMod p) :=
    isUnit_iff_ne_zero.mpr (by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd])
  refine ⟨orderOf_pos_iff.mpr hu.isOfFinOrder, ?_⟩
  rw [← hu.unit_spec, orderOf_units, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card

@[simp, grind =] theorem countPrimesOrder_zero_right (a : ℤ) (x : ℝ) :
    countPrimesOrder a x 0 = 0 := by
  rw [countPrimesOrder_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨hndvd, hord⟩
  have hpos := (orderOf_zmod_pos_and_le_pred (Nat.prime_of_mem_primesBelow hp) hndvd).1
  omega

@[simp, grind =] theorem countPrimesOrder_of_le_two (a : ℤ) {x : ℝ} (hx : x ≤ 2) (j : ℕ) :
    countPrimesOrder a x j = 0 := by
  have hempty : Nat.primesBelow ⌈x⌉₊ = ∅ := Finset.subset_empty.mp
    ((Nat.primesBelow_mono (Nat.ceil_le.mpr (by exact_mod_cast hx))).trans (by simp))
  simp [countPrimesOrder_def, hempty]

/-- Every prime `p < x` with `p ∤ a` has `orderOf (a : ZMod p) < ⌈x⌉₊`, so
`countPrimesOrder a x j = 0` for `⌈x⌉₊ ≤ j`. -/
theorem countPrimesOrder_eq_zero_of_ceil_le (a : ℤ) (x : ℝ) {j : ℕ} (hj : ⌈x⌉₊ ≤ j) :
    countPrimesOrder a x j = 0 := by
  rw [countPrimesOrder_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨hndvd, rfl⟩
  have hp_prime := Nat.prime_of_mem_primesBelow hp
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt)
    (orderOf_zmod_pos_and_le_pred hp_prime hndvd).2
  have hlt := Nat.lt_of_mem_primesBelow hp
  omega

/-- If `p` is prime, `p ∤ a`, and `orderOf (a : ZMod p) = j`, then `p` divides `Φ_j(a)`. -/
theorem prime_dvd_cyclotomic_eval_of_orderOf_eq {p j : ℕ} (hp : p.Prime) {a : ℤ}
    (hpa : ¬ (p : ℤ) ∣ a) (hord : orderOf (a : ZMod p) = j) :
    (p : ℤ) ∣ (Polynomial.cyclotomic j ℤ).eval a := by
  have hFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨hjpos, hdvd⟩ := hord ▸ orderOf_zmod_pos_and_le_pred hp hpa
  have hp1 := hp.two_le
  have hjlt : j < p := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd).trans_lt (by omega)
  have hnz_j : NeZero (j : ZMod p) :=
    ⟨fun h0 ↦ Nat.not_dvd_of_pos_of_lt hjpos hjlt ((ZMod.natCast_eq_zero_iff j p).mp h0)⟩
  have hroot : (Polynomial.cyclotomic j (ZMod p)).IsRoot (a : ZMod p) :=
    (Polynomial.isRoot_cyclotomic_iff).mpr (IsPrimitiveRoot.iff_orderOf.mpr hord)
  have heval : (((Polynomial.cyclotomic j ℤ).eval a : ℤ) : ZMod p) = 0 := by
    have hev := Polynomial.cyclotomic.eval_apply a j (Int.castRingHom (ZMod p))
    simpa [Polynomial.IsRoot.def] using
      hev.symm.trans (by simpa [Polynomial.IsRoot.def] using hroot)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp heval

private lemma primesBelow_ceil_subset_primesLE_floor (x : ℝ) :
    Nat.primesBelow ⌈x⌉₊ ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦ by
  have hp_lt := Nat.lt_of_mem_primesBelow hp
  have hxpos : 0 < x := by
    by_contra hx0; rw [Nat.ceil_eq_zero.mpr (not_lt.mp hx0)] at hp_lt; omega
  exact Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (Nat.lt_ceil.mp hp_lt).le, Nat.prime_of_mem_primesBelow hp⟩

/-- `countPrimesOrder a x j ≤ omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x`. -/
theorem countPrimesOrder_le_omegaLe_cyclotomic (a : ℤ) (x : ℝ) (j : ℕ) :
    countPrimesOrder a x j ≤ omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x := by
  rw [countPrimesOrder_def, omegaLe_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_below, hndvd, hord⟩
  exact Finset.mem_filter.mpr ⟨primesBelow_ceil_subset_primesLE_floor x hp_below,
    prime_dvd_cyclotomic_eval_of_orderOf_eq (Nat.prime_of_mem_primesBelow hp_below) hndvd hord⟩

/-- `omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x ≤ omegaLe (a ^ j - 1) x`. -/
theorem omegaLe_cyclotomic_le_omegaLe_pow_sub_one (j : ℕ) (a : ℤ) (x : ℝ) :
    omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x ≤ omegaLe (a ^ j - 1) x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, sub_self]; exact omegaLe_dvd (dvd_zero _) x
  · rcases Polynomial.cyclotomic.dvd_X_pow_sub_one j ℤ with ⟨q, hq⟩
    refine omegaLe_dvd ⟨q.eval a, ?_⟩ x
    simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul] using congrArg (Polynomial.eval a) hq

/-- `countPrimesOrder a x j ≤ omegaLe (a ^ j - 1) x` for all `a`, `x`, `j`. -/
theorem countPrimesOrder_le_omegaLe_pow_sub_one (a : ℤ) (x : ℝ) (j : ℕ) :
    countPrimesOrder a x j ≤ omegaLe (a ^ j - 1) x :=
  (countPrimesOrder_le_omegaLe_cyclotomic a x j).trans
    (omegaLe_cyclotomic_le_omegaLe_pow_sub_one j a x)

private lemma sum_Ico_omegaLe_div_mono {f : ℕ → ℝ → ℕ}
    (hf : ∀ j, Monotone (f j)) {x y : ℝ} (hxy : x ≤ y) :
    ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (f j x : ℝ) / (j : ℝ) ≤
      ∑ j ∈ Finset.Ico 1 ⌈y⌉₊, (f j y : ℝ) / (j : ℝ) := by
  refine (Finset.sum_le_sum fun j _ ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hf j hxy)) (by positivity)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.ceil_mono hxy))
    (fun _ _ _ ↦ by positivity)

/-- Cyclotomic prime-divisor reciprocal sum $\sum_{1 \le j < x} \omega_x(\Phi_j(a)) / j$. -/
noncomputable def sumOmegaCyclotomicDiv (a : ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x : ℝ) / (j : ℝ)

/-- Definitional equality for `sumOmegaCyclotomicDiv`. -/
lemma sumOmegaCyclotomicDiv_def (a : ℤ) (x : ℝ) :
    sumOmegaCyclotomicDiv a x =
      ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe ((Polynomial.cyclotomic j ℤ).eval a) x : ℝ) / (j : ℝ) :=
  rfl

@[simp, grind =] theorem sumOmegaCyclotomicDiv_of_lt_two (a : ℤ) {x : ℝ} (hx : x < 2) :
    sumOmegaCyclotomicDiv a x = 0 := by simp [sumOmegaCyclotomicDiv_def, omegaLe_of_lt_two _ hx]

/-- Nonnegativity of `sumOmegaCyclotomicDiv a x`. -/
theorem sumOmegaCyclotomicDiv_nonneg (a : ℤ) (x : ℝ) : 0 ≤ sumOmegaCyclotomicDiv a x := by
  rw [sumOmegaCyclotomicDiv_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Monotonicity of `sumOmegaCyclotomicDiv a` on `ℝ`. -/
theorem sumOmegaCyclotomicDiv_mono (a : ℤ) : Monotone (sumOmegaCyclotomicDiv a) := fun _ _ hxy ↦
  sum_Ico_omegaLe_div_mono (fun j ↦ omegaLe_mono_right ((Polynomial.cyclotomic j ℤ).eval a)) hxy

/-- Weighted prime-divisor sum $W(x) = \sum_{1 \le j < x} \omega_x(a^j - 1) / j$. -/
noncomputable def sumOmegaPowSubOneDiv (a : ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe (a ^ j - 1) x : ℝ) / (j : ℝ)

/-- Definitional equality for `sumOmegaPowSubOneDiv`. -/
lemma sumOmegaPowSubOneDiv_def (a : ℤ) (x : ℝ) :
    sumOmegaPowSubOneDiv a x =
      ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (omegaLe (a ^ j - 1) x : ℝ) / (j : ℝ) := rfl

@[simp, grind =] theorem sumOmegaPowSubOneDiv_of_lt_two (a : ℤ) {x : ℝ} (hx : x < 2) :
    sumOmegaPowSubOneDiv a x = 0 := by simp [sumOmegaPowSubOneDiv_def, omegaLe_of_lt_two _ hx]

/-- Nonnegativity of `sumOmegaPowSubOneDiv a x`. -/
theorem sumOmegaPowSubOneDiv_nonneg (a : ℤ) (x : ℝ) : 0 ≤ sumOmegaPowSubOneDiv a x := by
  rw [sumOmegaPowSubOneDiv_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Monotonicity of `sumOmegaPowSubOneDiv a` on `ℝ`. -/
theorem sumOmegaPowSubOneDiv_mono (a : ℤ) : Monotone (sumOmegaPowSubOneDiv a) := fun _ _ hxy ↦
  sum_Ico_omegaLe_div_mono (fun j ↦ omegaLe_mono_right (a ^ j - 1)) hxy

/-- Fiberwise grouping of `Int.artinOrderRecipSum a x`: `S(x) = ∑_{1 ≤ j < x} N(j) / j`. -/
theorem artinOrderRecipSum_eq_sum_countPrimesOrder (a : ℤ) (x : ℝ) :
    Int.artinOrderRecipSum a x =
      ∑ j ∈ Finset.Ico 1 ⌈x⌉₊, (countPrimesOrder a x j : ℝ) / (j : ℝ) := by
  rw [Int.artinOrderRecipSum_def]
  have hmaps : ∀ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a),
      orderOf (a : ZMod p) ∈ Finset.Ico 1 ⌈x⌉₊ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_below, hndvd⟩
    have hp_prime := Nat.prime_of_mem_primesBelow hp_below
    obtain ⟨hpos, hdvd⟩ := orderOf_zmod_pos_and_le_pred hp_prime hndvd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) hdvd
    have hlt := Nat.lt_of_mem_primesBelow hp_below
    exact Finset.mem_Ico.mpr ⟨hpos, hle.trans_lt (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ p ∈ ((Nat.primesBelow ⌈x⌉₊).filter (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a)).filter
      (fun p : ℕ ↦ orderOf (a : ZMod p) = j), 1 / (orderOf (a : ZMod p) : ℝ) =
      ∑ _p ∈ (Nat.primesBelow ⌈x⌉₊).filter
        (fun p : ℕ ↦ ¬ (p : ℤ) ∣ a ∧ orderOf (a : ZMod p) = j), 1 / (j : ℝ) := by
    rw [Finset.filter_filter]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2.2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, countPrimesOrder_def, mul_one_div]

/-- `Int.artinOrderRecipSum a x ≤ sumOmegaCyclotomicDiv a x`. -/
theorem artinOrderRecipSum_le_sumOmegaCyclotomicDiv (a : ℤ) (x : ℝ) :
    Int.artinOrderRecipSum a x ≤ sumOmegaCyclotomicDiv a x := by
  rw [artinOrderRecipSum_eq_sum_countPrimesOrder, sumOmegaCyclotomicDiv_def]
  exact Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (countPrimesOrder_le_omegaLe_cyclotomic a x j)) (by positivity)

/-- `sumOmegaCyclotomicDiv a x ≤ sumOmegaPowSubOneDiv a x`. -/
theorem sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv (a : ℤ) (x : ℝ) :
    sumOmegaCyclotomicDiv a x ≤ sumOmegaPowSubOneDiv a x := by
  rw [sumOmegaCyclotomicDiv_def, sumOmegaPowSubOneDiv_def]
  exact Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (omegaLe_cyclotomic_le_omegaLe_pow_sub_one j a x)) (by positivity)

/-- Direct reduction `Int.artinOrderRecipSum a x ≤ sumOmegaPowSubOneDiv a x`. -/
theorem artinOrderRecipSum_le_sumOmegaPowSubOneDiv (a : ℤ) (x : ℝ) :
    Int.artinOrderRecipSum a x ≤ sumOmegaPowSubOneDiv a x :=
  (artinOrderRecipSum_le_sumOmegaCyclotomicDiv a x).trans
    (sumOmegaCyclotomicDiv_le_sumOmegaPowSubOneDiv a x)

/-- Partial sum $D(u) = \sum_{j=1}^u \omega_x(a^j - 1)$. -/
noncomputable def sumOmegaPowSubOne (a : ℤ) (x : ℝ) (u : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 u, omegaLe (a ^ j - 1) x

/-- Definitional equality for `sumOmegaPowSubOne`. -/
lemma sumOmegaPowSubOne_def (a : ℤ) (x : ℝ) (u : ℕ) :
    sumOmegaPowSubOne a x u = ∑ j ∈ Finset.Icc 1 u, omegaLe (a ^ j - 1) x := rfl

@[simp, grind =] theorem sumOmegaPowSubOne_of_lt_two (a : ℤ) {x : ℝ} (hx : x < 2) (u : ℕ) :
    sumOmegaPowSubOne a x u = 0 := by simp [sumOmegaPowSubOne_def, omegaLe_of_lt_two _ hx]

@[simp, grind =] theorem sumOmegaPowSubOne_zero_right (a : ℤ) (x : ℝ) :
    sumOmegaPowSubOne a x 0 = 0 := by simp [sumOmegaPowSubOne_def]

/-- Monotonicity of `sumOmegaPowSubOne a x u` in `x`. -/
theorem sumOmegaPowSubOne_mono_mid (a : ℤ) {x y : ℝ} (hxy : x ≤ y) (u : ℕ) :
    sumOmegaPowSubOne a x u ≤ sumOmegaPowSubOne a y u := by
  rw [sumOmegaPowSubOne_def, sumOmegaPowSubOne_def]
  exact Finset.sum_le_sum fun _ _ ↦ omegaLe_mono_right _ hxy

/-- Monotonicity of `sumOmegaPowSubOne a x` in `u`. -/
theorem sumOmegaPowSubOne_mono_right (a : ℤ) (x : ℝ) : Monotone (sumOmegaPowSubOne a x) :=
  fun _ _ huv ↦ by
    rw [sumOmegaPowSubOne_def, sumOmegaPowSubOne_def]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right huv)

/-- Exchange of summation in $D(u)$ over primes `p ≤ x`. -/
theorem sumOmegaPowSubOne_eq_sum_primesLE (a : ℤ) (x : ℝ) (u : ℕ) :
    sumOmegaPowSubOne a x u =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 u, omegaPrime p (a ^ j - 1) := by
  rw [sumOmegaPowSubOne_def]; simp_rw [omegaLe_eq_sum_primesLE]; exact Finset.sum_comm

end Papers.arxiv_2105_14012
