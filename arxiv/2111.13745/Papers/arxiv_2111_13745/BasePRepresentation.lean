module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.OfDigits
public import Papers.arxiv_2111_13745.FixedPoints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-$p$ Expansions of Fixed Points and Action of Sawtooth Maps

This module formalizes the infinite base-$p$ expansion theory from `arXiv:2111.13745v3`
(`ff2023.tex`, §3 and §6) under standard Lean axioms, built on `Real.ofDigits` from
`Mathlib.Analysis.Real.OfDigits` together with explicit infinite-series (`tsum`) bridge lemmas.

## Main declarations

* `Papers.«arxiv-2111.13745».summable_baseP_series`,
  `Papers.«arxiv-2111.13745».ofDigits_eq_tsum`,
  `Papers.«arxiv-2111.13745».ofDigitsUnitInterval`: summability, infinite-series formula
  $\sum_{i=0}^\infty a_i / p^{i+1}$, and `unitInterval` lift for base-$p$ digit streams.
* `Papers.«arxiv-2111.13745».complementDigits`,
  `Papers.«arxiv-2111.13745».ofDigits_complementDigits`: digitwise $(p - 1)$-complement stream
  $i \mapsto p - 1 - a_i$ and the reflection identity $\mathrm{ofDigits}(\overline{a}) = 1 -
  \mathrm{ofDigits}(a)$.
* `Papers.«arxiv-2111.13745».periodicDigits`,
  `Papers.«arxiv-2111.13745».ofDigits_periodicDigits`,
  `Papers.«arxiv-2111.13745».antiperiodicDigits`,
  `Papers.«arxiv-2111.13745».ofDigits_antiperiodicDigits`,
  `Papers.«arxiv-2111.13745».fixedPtDigitsGen`,
  `Papers.«arxiv-2111.13745».fixedPtDigits`: periodic and $2n$-periodic complementary base-$p$
  expansions of $k / (p^n - 1)$ and $(k + 1) / (p^n + 1)$, unified with `fixedPtGen` and
  `fixedPt`.
* `Papers.«arxiv-2111.13745».sawtooth_ofDigits`,
  `Papers.«arxiv-2111.13745».sawtooth_ofDigits_tsum`: unconditional base-$p$ shift-or-complement
  action of the continuous sawtooth map $g_p$ on every digit stream.
* `Papers.«arxiv-2111.13745».sawtoothGen_ofDigits_iff`,
  `Papers.«arxiv-2111.13745».sawtoothGen_ofDigits`,
  `Papers.«arxiv-2111.13745».sawtoothGen_ofDigits_of_exists_lt`: sharp base-$p$ action of the
  generalized piecewise-linear map $g_{p,I}$, characterizing the exact boundary condition on
  improper trailing-$(p - 1)$ expansions.

## Source correspondence

* `ff2023.tex`, §3, Notation 3.2 (fractional base-$p$ notation $(0.a_1 a_2 \dots)_p$):
  `summable_baseP_series`, `ofDigits_eq_tsum`, `ofDigitsUnitInterval`,
  `ofDigits_eq_ofDigitsBig_add_shift`.
* `ff2023.tex`, §3, Proposition 3.3: `periodicDigits`,
  `periodicDigits_apply_fin`, `ofDigitsBig_periodicDigits`, `periodic_periodicDigits`,
  `ofDigits_periodicDigits`, `tsum_periodicDigits`, `antiperiodicDigits`,
  `antiperiodicDigits_apply_fin`, `ofDigitsBig_antiperiodicDigits`,
  `antiperiodicDigits_add_half_period_val`, `periodic_antiperiodicDigits`,
  `ofDigits_antiperiodicDigits`, `tsum_antiperiodicDigits`, `ofDigits_fixedPtDigitsGen`,
  `ofDigits_fixedPtDigits`.
* `ff2023.tex`, §3, Example 3.4 (periodic binary expansions for $p = 2, n = 3$):
  `fixedPtDigits_two_three_blocks`.
* `ff2023.tex`, §3, Proposition 3.5: `sawtooth_ofDigits`,
  `sawtooth_ofDigits_unitInterval`, `sawtooth_ofDigits_tsum`.
* `ff2023.tex`, §6, Proposition 6.4: `sawtoothGen_ofDigits_iff`,
  `sawtoothGen_ofDigits`, `sawtoothGen_ofDigits_tsum`, `sawtoothGen_ofDigits_of_exists_lt`,
  `sawtoothGen_ofDigits_tsum_of_exists_lt`.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped BigOperators

/-! ### 1. Base-$p$ Real Series Bridge, Unit-Interval Lift, and Digit Complement -/

private lemma ofDigitsTerm_eq_div {p : ℕ} (a : ℕ → Fin p) (i : ℕ) :
    Real.ofDigitsTerm a i = ((a i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1) :=
  (div_eq_mul_inv _ _).symm

private lemma ofDigits_eq_tsum_term {p : ℕ} (a : ℕ → Fin p) :
    Real.ofDigits a = ∑' i : ℕ, Real.ofDigitsTerm a i :=
  rfl

/-- Every base-`p` digit stream `a : ℕ → Fin p` gives a summable real series
$\sum_{i=0}^\infty a_i / p^{i+1}$. -/
theorem summable_baseP_series {p : ℕ} (a : ℕ → Fin p) :
    Summable (fun i : ℕ ↦ ((a i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) := by
  have hfun : (fun i : ℕ ↦ ((a i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) = Real.ofDigitsTerm a :=
    funext fun i ↦ (ofDigitsTerm_eq_div a i).symm
  rw [hfun]
  exact Real.summable_ofDigitsTerm

/-- `Real.ofDigits a` equals the infinite series $\sum_{i=0}^\infty a_i / p^{i+1}$. -/
theorem ofDigits_eq_tsum {p : ℕ} (a : ℕ → Fin p) :
    Real.ofDigits a = ∑' i : ℕ, ((a i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1) := by
  rw [ofDigits_eq_tsum_term]
  exact tsum_congr (ofDigitsTerm_eq_div a)

/-- Every base-`p` real expansion lies in `[0, 1]`. -/
theorem ofDigits_mem_unitInterval {p : ℕ} (a : ℕ → Fin p) :
    Real.ofDigits a ∈ unitInterval :=
  ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

/-- Base-`p` evaluation of a digit stream `a : ℕ → Fin p` as an element of `unitInterval`. -/
noncomputable def ofDigitsUnitInterval {p : ℕ} (a : ℕ → Fin p) : unitInterval :=
  ⟨Real.ofDigits a, ofDigits_mem_unitInterval a⟩

theorem ofDigitsUnitInterval_def {p : ℕ} (a : ℕ → Fin p) :
    ofDigitsUnitInterval a = ⟨Real.ofDigits a, ofDigits_mem_unitInterval a⟩ := by
  rfl

@[simp, grind =]
theorem ofDigitsUnitInterval_val {p : ℕ} (a : ℕ → Fin p) :
    (ofDigitsUnitInterval a : ℝ) = Real.ofDigits a := by
  rfl

/-- Digitwise `(p - 1)`-complement of a base-`p` digit stream, sending
$a_i \mapsto p - 1 - a_i$. -/
def complementDigits {p : ℕ} (a : ℕ → Fin p) (i : ℕ) : Fin p :=
  ⟨p - 1 - (a i).1, by have := (a i).2; omega⟩

theorem complementDigits_def {p : ℕ} (a : ℕ → Fin p) (i : ℕ) :
    complementDigits a i = ⟨p - 1 - (a i).1, by have := (a i).2; omega⟩ := by
  rfl

@[simp, grind =]
theorem complementDigits_val {p : ℕ} (a : ℕ → Fin p) (i : ℕ) :
    ((complementDigits a i : Fin p) : ℕ) = p - 1 - (a i : ℕ) := by
  rfl

@[simp]
theorem complementDigits_complementDigits {p : ℕ} (a : ℕ → Fin p) :
    complementDigits (complementDigits a) = a := by
  ext i
  have hlt := (a i).2
  simp only [complementDigits_val]
  omega

theorem cast_complementDigits_val {p : ℕ} (a : ℕ → Fin p) (i : ℕ) :
    ((complementDigits a i : ℕ) : ℝ) = (p : ℝ) - 1 - (a i : ℕ) := by
  have hlt := (a i).2
  have hp1 : 1 ≤ p := by omega
  have hle : (a i : ℕ) ≤ p - 1 := by omega
  rw [complementDigits_val, Nat.cast_sub hle, Nat.cast_sub hp1, Nat.cast_one]

/-- Evaluating the digitwise `(p - 1)`-complement stream reflects `Real.ofDigits a` across
`1 / 2`, giving `1 - Real.ofDigits a` for `2 ≤ p`. -/
theorem ofDigits_complementDigits {p : ℕ} (hp : 2 ≤ p) (a : ℕ → Fin p) :
    Real.ofDigits (complementDigits a) = 1 - Real.ofDigits a := by
  let lastSeq : ℕ → Fin p := fun _ ↦ ⟨p - 1, by omega⟩
  have hterm : ∀ i : ℕ,
      Real.ofDigitsTerm (complementDigits a) i + Real.ofDigitsTerm a i =
        Real.ofDigitsTerm lastSeq i := by
    intro i
    rw [ofDigitsTerm_eq_div, ofDigitsTerm_eq_div, ofDigitsTerm_eq_div, cast_complementDigits_val]
    have hlast : ((lastSeq i : ℕ) : ℝ) = (p : ℝ) - 1 := by
      change ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hlast]
    ring
  have hsum : Real.ofDigits (complementDigits a) + Real.ofDigits a = Real.ofDigits lastSeq := by
    rw [ofDigits_eq_tsum_term, ofDigits_eq_tsum_term, ofDigits_eq_tsum_term,
      ← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
    exact tsum_congr hterm
  have hone : Real.ofDigits lastSeq = 1 := Real.ofDigits_const_last_eq_one' (by omega)
  linarith

/-- Infinite-series form of the `(p - 1)`-complement identity for `2 ≤ p`. -/
theorem tsum_complementDigits {p : ℕ} (hp : 2 ≤ p) (a : ℕ → Fin p) :
    (∑' i : ℕ, ((p : ℝ) - 1 - (a i : ℕ)) / (p : ℝ) ^ (i + 1)) =
      1 - ∑' i : ℕ, ((a i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1) := by
  have hcast :
      (∑' i : ℕ, ((p : ℝ) - 1 - (a i : ℕ)) / (p : ℝ) ^ (i + 1)) =
        Real.ofDigits (complementDigits a) := by
    rw [ofDigits_eq_tsum]
    exact tsum_congr fun i ↦ by rw [cast_complementDigits_val]
  rw [hcast, ofDigits_complementDigits hp, ofDigits_eq_tsum]

private lemma ofDigitsTerm_le_ofDigits {p : ℕ} (a : ℕ → Fin p) (i : ℕ) :
    Real.ofDigitsTerm a i ≤ Real.ofDigits a := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a (i + 1), Finset.sum_range_succ]
  have hpref : 0 ≤ ∑ j ∈ Finset.range i, Real.ofDigitsTerm a j :=
    Finset.sum_nonneg fun _ _ ↦ Real.ofDigitsTerm_nonneg
  have htail : 0 ≤ ((p : ℝ) ^ (i + 1))⁻¹ * Real.ofDigits (fun j ↦ a (j + (i + 1))) :=
    mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
  linarith

/-- `Real.ofDigits a` vanishes if and only if every digit of `a` is zero. -/
theorem ofDigits_eq_zero_iff {p : ℕ} {a : ℕ → Fin p} :
    Real.ofDigits a = 0 ↔ ∀ i, (a i : ℕ) = 0 := by
  constructor
  · intro h0 i
    have hle : Real.ofDigitsTerm a i ≤ 0 := h0 ▸ ofDigitsTerm_le_ofDigits a i
    have heq : Real.ofDigitsTerm a i = 0 := le_antisymm hle Real.ofDigitsTerm_nonneg
    rw [ofDigitsTerm_eq_div, div_eq_zero_iff] at heq
    have hp_pos : (0 : ℝ) < p := by
      have := (a i).2
      exact_mod_cast (show 0 < p by omega)
    have hpow_ne : (p : ℝ) ^ (i + 1) ≠ 0 := by positivity
    rcases heq with ha | hpow
    · exact_mod_cast ha
    · exact absurd hpow hpow_ne
  · intro ha
    rw [ofDigits_eq_tsum]
    simp [ha]

/-- For `2 ≤ p`, `Real.ofDigits a = 1` if and only if every digit of `a` equals `p - 1`. -/
theorem ofDigits_eq_one_iff {p : ℕ} (hp : 2 ≤ p) {a : ℕ → Fin p} :
    Real.ofDigits a = 1 ↔ ∀ i, (a i : ℕ) = p - 1 := by
  have hcomp := ofDigits_complementDigits hp a
  have hzero : Real.ofDigits a = 1 ↔ Real.ofDigits (complementDigits a) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hzero, ofDigits_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i
    have hlt := (a i).2
    rw [complementDigits_val] at hi
    omega
  · simp [complementDigits_val, h i]

/-- Decomposition of `Real.ofDigits a` into its `n`-digit big-endian prefix `ofDigitsBig` and
shifted tail stream `i ↦ a (i + n)`. -/
theorem ofDigits_eq_ofDigitsBig_add_shift {p : ℕ} (a : ℕ → Fin p) (n : ℕ) :
    Real.ofDigits a =
      (ofDigitsBig p (fun i : Fin n ↦ (a i.1 : ℕ)) : ℝ) / (p : ℝ) ^ n +
        Real.ofDigits (fun i ↦ a (i + n)) / (p : ℝ) ^ n := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a n]
  have htail : ((p : ℝ) ^ n)⁻¹ * Real.ofDigits (fun i ↦ a (i + n)) =
      Real.ofDigits (fun i ↦ a (i + n)) / (p : ℝ) ^ n := by
    rw [div_eq_mul_inv, mul_comm]
  rw [htail]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hp_pos : (0 : ℝ) < p := by
      have := (a 0).2
      exact_mod_cast (show 0 < p by omega)
    rw [ofDigitsBig_def, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ Real.ofDigitsTerm a i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofDigitsTerm_eq_div, ← div_eq_mul_inv]
    have hexp : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1 - i.1) * (p : ℝ) ^ (i.1 + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hne : (p : ℝ) ^ (n - 1 - i.1) ≠ 0 := by positivity
    push_cast
    rw [hexp]
    field_simp [hne]

/-- Single-digit head-tail relation
`p * Real.ofDigits a = a 0 + Real.ofDigits (i ↦ a (i + 1))`. -/
theorem mul_ofDigits_eq_head_add_shift {p : ℕ} (a : ℕ → Fin p) :
    (p : ℝ) * Real.ofDigits a = (a 0 : ℕ) + Real.ofDigits (fun i ↦ a (i + 1)) := by
  have hp_pos : (0 : ℝ) < p := by
    have := (a 0).2
    exact_mod_cast (show 0 < p by omega)
  have h1 := ofDigits_eq_ofDigitsBig_add_shift a 1
  have hbig : ofDigitsBig p (fun i : Fin 1 ↦ (a i.1 : ℕ)) = (a 0 : ℕ) := by
    rw [ofDigitsBig_cons, ofDigitsBig_zero]
    simp
  rw [hbig, pow_one] at h1
  rw [h1]
  field_simp [hp_pos.ne']

/-! ### 2. Periodic and Antiperiodic Base-$p$ Expansions of Fixed Points -/

/-- Purely `n`-periodic base-`p` digit stream repeating the `n`-digit big-endian base-`p`
representation of `k < p ^ n`. -/
def periodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) : Fin p :=
  ⟨digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩, digitBig_lt (by omega) _⟩

theorem periodicDigits_def {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) :
    periodicDigits hp hn k m =
      ⟨digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩, digitBig_lt (by omega) _⟩ := by
  rfl

@[simp, grind =]
theorem periodicDigits_val {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) :
    ((periodicDigits hp hn k m : Fin p) : ℕ) = digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩ := by
  rfl

/-- The first `n` digits of `periodicDigits hp hn k` are the big-endian base-`p` digits of `k`. -/
theorem periodicDigits_apply_fin {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (i : Fin n) :
    ((periodicDigits hp hn k i.1 : Fin p) : ℕ) = digitBig p n k.1 i := by
  rw [periodicDigits_val]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.2)

/-- Evaluating the first `n` digits of `periodicDigits hp hn k` in base `p` recovers `k`. -/
theorem ofDigitsBig_periodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    ofDigitsBig p (fun i : Fin n ↦ (periodicDigits hp hn k i.1 : ℕ)) = k.1 := by
  have hfun : (fun i : Fin n ↦ (periodicDigits hp hn k i.1 : ℕ)) = digitBig p n k.1 :=
    funext (periodicDigits_apply_fin hp hn k)
  rw [hfun]
  exact ofDigitsBig_digitBig (by omega) k.2

/-- `periodicDigits hp hn k` has period `n`. -/
theorem periodic_periodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Function.Periodic (periodicDigits hp hn k) n := by
  intro m
  ext
  simp [periodicDigits_val, Nat.add_mod_right]

@[simp]
theorem periodicDigits_add_period {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (m : ℕ) :
    periodicDigits hp hn k (m + n) = periodicDigits hp hn k m :=
  periodic_periodicDigits hp hn k m

/-- The `n`-periodic digit stream `periodicDigits hp hn k` evaluates in base `p` to
`k / (p ^ n - 1)`. -/
theorem ofDigits_periodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Real.ofDigits (periodicDigits hp hn k) = (k.1 : ℝ) / ((p : ℝ) ^ n - 1) := by
  have hpn_ge : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hpn : (2 : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hpn_ge
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by linarith
  have hshift : (fun i ↦ periodicDigits hp hn k (i + n)) = periodicDigits hp hn k :=
    funext (periodicDigits_add_period hp hn k)
  have heq := ofDigits_eq_ofDigitsBig_add_shift (periodicDigits hp hn k) n
  rw [ofDigitsBig_periodicDigits, hshift] at heq
  have hlin : ((p : ℝ) ^ n - 1) * Real.ofDigits (periodicDigits hp hn k) = k.1 := by
    have hmul := congrArg ((p : ℝ) ^ n * ·) heq
    field_simp [hpn_pos.ne'] at hmul
    linarith
  rw [eq_div_iff (by linarith)]
  linarith

/-- Explicit infinite-series evaluation of `periodicDigits hp hn k` to `k / (p ^ n - 1)`. -/
theorem tsum_periodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    (∑' i : ℕ, ((periodicDigits hp hn k i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) =
      (k.1 : ℝ) / ((p : ℝ) ^ n - 1) := by
  rw [← ofDigits_eq_tsum, ofDigits_periodicDigits]

/-- The `2n`-periodic complementary base-`p` digit stream whose first `n` digits represent `k` in
base `p` and whose next `n` digits are `p - 1` minus the first `n` digits. -/
def antiperiodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) : Fin p :=
  ⟨if (m / n) % 2 = 0 then digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩
    else p - 1 - digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩,
    by
      have hlt := digitBig_lt (k := k.1) (by omega : 1 ≤ p) ⟨m % n, Nat.mod_lt m hn⟩
      split_ifs <;> omega⟩

theorem antiperiodicDigits_def {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) :
    antiperiodicDigits hp hn k m =
      ⟨if (m / n) % 2 = 0 then digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩
        else p - 1 - digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩,
        by
          have hlt := digitBig_lt (k := k.1) (by omega : 1 ≤ p) ⟨m % n, Nat.mod_lt m hn⟩
          split_ifs <;> omega⟩ := by
  rfl

@[simp, grind =]
theorem antiperiodicDigits_val {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n))
    (m : ℕ) :
    ((antiperiodicDigits hp hn k m : Fin p) : ℕ) =
      if (m / n) % 2 = 0 then digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩
      else p - 1 - digitBig p n k.1 ⟨m % n, Nat.mod_lt m hn⟩ := by
  rfl

/-- The first `n` digits of `antiperiodicDigits hp hn k` are the big-endian base-`p` digits of
`k`. -/
theorem antiperiodicDigits_apply_fin {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (i : Fin n) :
    ((antiperiodicDigits hp hn k i.1 : Fin p) : ℕ) = digitBig p n k.1 i := by
  rw [antiperiodicDigits_val, Nat.div_eq_of_lt i.2]
  simp only [Nat.zero_mod, ↓reduceIte]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.2)

/-- Evaluating the first `n` digits of `antiperiodicDigits hp hn k` in base `p` recovers `k`. -/
theorem ofDigitsBig_antiperiodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    ofDigitsBig p (fun i : Fin n ↦ (antiperiodicDigits hp hn k i.1 : ℕ)) = k.1 := by
  have hfun : (fun i : Fin n ↦ (antiperiodicDigits hp hn k i.1 : ℕ)) = digitBig p n k.1 :=
    funext (antiperiodicDigits_apply_fin hp hn k)
  rw [hfun]
  exact ofDigitsBig_digitBig (by omega) k.2

/-- Shifting `antiperiodicDigits hp hn k` by `n` places complements every digit:
$a_{m + n} = p - 1 - a_m$. -/
theorem antiperiodicDigits_add_half_period_val {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (m : ℕ) :
    ((antiperiodicDigits hp hn k (m + n) : Fin p) : ℕ) =
      p - 1 - (antiperiodicDigits hp hn k m : ℕ) := by
  rw [antiperiodicDigits_val, antiperiodicDigits_val, Nat.add_div_right m hn]
  have hmod : ⟨(m + n) % n, Nat.mod_lt (m + n) hn⟩ = (⟨m % n, Nat.mod_lt m hn⟩ : Fin n) :=
    Fin.ext (Nat.add_mod_right m n)
  rw [hmod]
  have hlt := digitBig_lt (k := k.1) (by omega : 1 ≤ p) ⟨m % n, Nat.mod_lt m hn⟩
  by_cases hpar : (m / n) % 2 = 0
  · have hpar' : (m / n + 1) % 2 ≠ 0 := by omega
    simp [hpar, hpar']
  · have hpar' : (m / n + 1) % 2 = 0 := by omega
    simp only [hpar, hpar', ↓reduceIte]
    omega

@[simp]
theorem antiperiodicDigits_add_half_period {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (m : ℕ) :
    antiperiodicDigits hp hn k (m + n) = complementDigits (antiperiodicDigits hp hn k) m :=
  Fin.ext (antiperiodicDigits_add_half_period_val hp hn k m)

/-- `antiperiodicDigits hp hn k` has period `2 * n`. -/
theorem periodic_antiperiodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Function.Periodic (antiperiodicDigits hp hn k) (2 * n) := by
  intro m
  have h2n : m + 2 * n = (m + n) + n := by omega
  rw [h2n, antiperiodicDigits_add_half_period]
  ext
  rw [complementDigits_val, antiperiodicDigits_add_half_period_val]
  have hlt := (antiperiodicDigits hp hn k m).2
  omega

@[simp]
theorem antiperiodicDigits_add_period {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) (m : ℕ) :
    antiperiodicDigits hp hn k (m + 2 * n) = antiperiodicDigits hp hn k m :=
  periodic_antiperiodicDigits hp hn k m

/-- The `2n`-periodic complementary stream `antiperiodicDigits hp hn k` evaluates in base `p` to
`(k + 1) / (p ^ n + 1)`. -/
theorem ofDigits_antiperiodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Real.ofDigits (antiperiodicDigits hp hn k) = ((k.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1) := by
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hshift :
      (fun i ↦ antiperiodicDigits hp hn k (i + n)) =
        complementDigits (antiperiodicDigits hp hn k) :=
    funext (antiperiodicDigits_add_half_period hp hn k)
  have heq := ofDigits_eq_ofDigitsBig_add_shift (antiperiodicDigits hp hn k) n
  rw [ofDigitsBig_antiperiodicDigits, hshift, ofDigits_complementDigits hp] at heq
  have hlin : ((p : ℝ) ^ n + 1) * Real.ofDigits (antiperiodicDigits hp hn k) = (k.1 : ℝ) + 1 := by
    have hmul := congrArg ((p : ℝ) ^ n * ·) heq
    field_simp [hpn_pos.ne'] at hmul
    linarith
  rw [eq_div_iff (by positivity)]
  linarith

/-- Explicit infinite-series evaluation of `antiperiodicDigits hp hn k` to
`(k + 1) / (p ^ n + 1)`. -/
theorem tsum_antiperiodicDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    (∑' i : ℕ, ((antiperiodicDigits hp hn k i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) =
      ((k.1 : ℝ) + 1) / ((p : ℝ) ^ n + 1) := by
  rw [← ofDigits_eq_tsum, ofDigits_antiperiodicDigits]

/-- Unified base-`p` digit stream for the `k`-th fixed point `fixedPtGen hp I hn k` of
`(sawtoothGen p I)^[n]`. -/
noncomputable def fixedPtDigitsGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) : ℕ → Fin p :=
  if k.1 ∈ increasingIndices p I n then periodicDigits hp hn k
  else antiperiodicDigits hp hn k

theorem fixedPtDigitsGen_def {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    fixedPtDigitsGen hp I hn k =
      if k.1 ∈ increasingIndices p I n then periodicDigits hp hn k
      else antiperiodicDigits hp hn k := by
  rfl

/-- `fixedPtDigitsGen hp I hn k` evaluates in base `p` to `fixedPtGen hp I hn k`. -/
theorem ofDigits_fixedPtDigitsGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Real.ofDigits (fixedPtDigitsGen hp I hn k) = (fixedPtGen hp I hn k : ℝ) := by
  rw [fixedPtDigitsGen_def, fixedPtGen_val]
  split_ifs
  · exact ofDigits_periodicDigits hp hn k
  · exact ofDigits_antiperiodicDigits hp hn k

theorem tsum_fixedPtDigitsGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    (∑' i : ℕ, ((fixedPtDigitsGen hp I hn k i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) =
      (fixedPtGen hp I hn k : ℝ) := by
  rw [← ofDigits_eq_tsum, ofDigits_fixedPtDigitsGen]

@[simp]
theorem ofDigitsUnitInterval_fixedPtDigitsGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {n : ℕ}
    (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    ofDigitsUnitInterval (fixedPtDigitsGen hp I hn k) = fixedPtGen hp I hn k :=
  Subtype.ext (ofDigits_fixedPtDigitsGen hp I hn k)

/-- Unified base-`p` digit stream for the `k`-th fixed point `fixedPt hp hn k` of
`(sawtooth p)^[n]`: `n`-periodic when `k` is even, and `2n`-periodic complementary when `k` is
odd. -/
def fixedPtDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) : ℕ → Fin p :=
  if Even k.1 then periodicDigits hp hn k else antiperiodicDigits hp hn k

theorem fixedPtDigits_def {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    fixedPtDigits hp hn k =
      if Even k.1 then periodicDigits hp hn k else antiperiodicDigits hp hn k := by
  rfl

theorem fixedPtDigits_eq_fixedPtDigitsGen {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    fixedPtDigits hp hn k = fixedPtDigitsGen hp (evenRange p) hn k := by
  rw [fixedPtDigits_def, fixedPtDigitsGen_def, increasingIndices_evenRange (by omega)]
  by_cases hev : Even k.1 <;> simp [mem_evenRange, hev, k.2]

/-- `fixedPtDigits hp hn k` evaluates in base `p` to `fixedPt hp hn k`. -/
theorem ofDigits_fixedPtDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    Real.ofDigits (fixedPtDigits hp hn k) = (fixedPt hp hn k : ℝ) := by
  rw [fixedPtDigits_eq_fixedPtDigitsGen, fixedPt_def]
  exact ofDigits_fixedPtDigitsGen hp (evenRange p) hn k

theorem tsum_fixedPtDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (k : Fin (p ^ n)) :
    (∑' i : ℕ, ((fixedPtDigits hp hn k i : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)) =
      (fixedPt hp hn k : ℝ) := by
  rw [← ofDigits_eq_tsum, ofDigits_fixedPtDigits]

@[simp]
theorem ofDigitsUnitInterval_fixedPtDigits {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (p ^ n)) :
    ofDigitsUnitInterval (fixedPtDigits hp hn k) = fixedPt hp hn k :=
  Subtype.ext (ofDigits_fixedPtDigits hp hn k)

/-- Explicit 6-digit periodic binary blocks of the eight fixed points of `(sawtooth 2)^[3]`:
`000000`, `001110`, `010010`, `011100`, `100100`, `101010`, `110110`, and `111000`. -/
theorem fixedPtDigits_two_three_blocks :
    let d := fun k : Fin 8 ↦ List.ofFn fun i : Fin 6 ↦
      (fixedPtDigits (p := 2) (by decide) (n := 3) (by decide) k i.1).1
    d 0 = [0, 0, 0, 0, 0, 0] ∧ d 1 = [0, 0, 1, 1, 1, 0] ∧
    d 2 = [0, 1, 0, 0, 1, 0] ∧ d 3 = [0, 1, 1, 1, 0, 0] ∧
    d 4 = [1, 0, 0, 1, 0, 0] ∧ d 5 = [1, 0, 1, 0, 1, 0] ∧
    d 6 = [1, 1, 0, 1, 1, 0] ∧ d 7 = [1, 1, 1, 0, 0, 0] := by
  dsimp only
  simp [fixedPtDigits_def, periodicDigits_val, antiperiodicDigits_val, digitBig_def,
    List.ofFn_succ, Nat.even_iff]

/-! ### 3. Base-$p$ Action of the Continuous Sawtooth Map $g_p$ -/

private lemma ofDigits_subinterval_bounds {p : ℕ} (a : ℕ → Fin p) :
    ((a 0 : ℕ) : ℝ) / p ≤ Real.ofDigits a ∧ Real.ofDigits a ≤ ((a 0 : ℕ) + 1 : ℝ) / p := by
  have hp_pos : (0 : ℝ) < p := by
    have := (a 0).2
    exact_mod_cast (show 0 < p by omega)
  have hmul := mul_ofDigits_eq_head_add_shift a
  have h0 := Real.ofDigits_nonneg (fun i ↦ a (i + 1))
  have h1 := Real.ofDigits_le_one (fun i ↦ a (i + 1))
  constructor
  · rw [div_le_iff₀ hp_pos]
    linarith
  · rw [le_div_iff₀ hp_pos]
    linarith

/-- Unconditional base-`p` representation of `sawtooth p`: for every digit stream `a : ℕ → Fin p`
(including improper expansions with trailing `p - 1`'s), `sawtooth p` shifts the digits left when
`a 0` is even and shifts and complements the digits when `a 0` is odd. -/
theorem sawtooth_ofDigits {p : ℕ} (a : ℕ → Fin p) :
    (sawtooth p (ofDigitsUnitInterval a) : ℝ) =
      if Even (a 0 : ℕ) then Real.ofDigits (fun i ↦ a (i + 1))
      else Real.ofDigits (fun i ↦ complementDigits a (i + 1)) := by
  have hp1 : 1 ≤ p := by
    have := (a 0).2
    omega
  obtain ⟨hxL, hxR⟩ := ofDigits_subinterval_bounds a
  have hmul := mul_ofDigits_eq_head_add_shift a
  by_cases hev : Even (a 0 : ℕ)
  · simp only [hev, ↓reduceIte]
    rw [sawtooth_apply_of_even hp1 (a 0).2 hev hxL hxR, ofDigitsUnitInterval_val]
    linarith
  · simp only [hev, ↓reduceIte]
    have hodd : Odd (a 0 : ℕ) := Nat.not_even_iff_odd.mp hev
    have hp2 : 2 ≤ p := by
      obtain ⟨m, hm⟩ := hodd
      have := (a 0).2
      omega
    rw [sawtooth_apply_of_odd hp1 (a 0).2 hodd hxL hxR, ofDigitsUnitInterval_val]
    have hcomp :
        Real.ofDigits (fun i ↦ complementDigits a (i + 1)) =
          1 - Real.ofDigits (fun i ↦ a (i + 1)) :=
      ofDigits_complementDigits hp2 (fun i ↦ a (i + 1))
    linarith

/-- Unit-interval form of the base-`p` action of `sawtooth p`. -/
theorem sawtooth_ofDigits_unitInterval {p : ℕ} (a : ℕ → Fin p) :
    sawtooth p (ofDigitsUnitInterval a) =
      if Even (a 0 : ℕ) then ofDigitsUnitInterval (fun i ↦ a (i + 1))
      else ofDigitsUnitInterval (fun i ↦ complementDigits a (i + 1)) := by
  ext
  rw [sawtooth_ofDigits]
  split_ifs <;> rfl

/-- Infinite-series form of the base-`p` action of `sawtooth p`. -/
theorem sawtooth_ofDigits_tsum {p : ℕ} (a : ℕ → Fin p) :
    (sawtooth p (ofDigitsUnitInterval a) : ℝ) =
      if Even (a 0 : ℕ) then ∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)
      else ∑' i : ℕ, ((p : ℝ) - 1 - (a (i + 1) : ℕ)) / (p : ℝ) ^ (i + 1) := by
  rw [sawtooth_ofDigits]
  split_ifs
  · exact ofDigits_eq_tsum (fun i ↦ a (i + 1))
  · rw [ofDigits_eq_tsum]
    exact tsum_congr fun i ↦ by rw [cast_complementDigits_val]

/-! ### 4. Sharp Base-$p$ Action of the Generalized Sawtooth Map $g_{p,I}$ -/

/-- Exact necessary-and-sufficient characterization of when `sawtoothGen p I` acts on a base-`p`
digit stream `a : ℕ → Fin p` (`2 ≤ p`) by shifting the digits when `a 0 ∈ I` and shifting and
complementing the digits when `a 0 ∉ I`. -/
theorem sawtoothGen_ofDigits_iff {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) (a : ℕ → Fin p) :
    (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
      (if (a 0 : ℕ) ∈ I then Real.ofDigits (fun i ↦ a (i + 1))
        else Real.ofDigits (fun i ↦ complementDigits a (i + 1))) ↔
      ((∀ i, 1 ≤ i → (a i : ℕ) = p - 1) →
        (a 0 : ℕ) = p - 1 ∨ ((a 0 : ℕ) ∈ I ↔ (a 0 : ℕ) + 1 ∉ I)) := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hmul := mul_ofDigits_eq_head_add_shift a
  set y := Real.ofDigits (fun i ↦ a (i + 1))
  have hcomp : Real.ofDigits (fun i ↦ complementDigits a (i + 1)) = 1 - y :=
    ofDigits_complementDigits hp (fun i ↦ a (i + 1))
  rw [hcomp]
  rcases lt_or_eq_of_le (Real.ofDigits_le_one (fun i ↦ a (i + 1))) with hy_lt | hy_eq
  · have hnot_all : ¬ ∀ i, 1 ≤ i → (a i : ℕ) = p - 1 := by
      intro hall
      have hy1 : y = 1 :=
        (ofDigits_eq_one_iff hp).mpr fun j ↦ hall (j + 1) (by omega)
      linarith
    have hxL : ((a 0 : ℕ) : ℝ) / p ≤ (ofDigitsUnitInterval a : ℝ) :=
      (ofDigits_subinterval_bounds a).1
    have hxR : (ofDigitsUnitInterval a : ℝ) < ((a 0 : ℕ) + 1 : ℝ) / p := by
      rw [ofDigitsUnitInterval_val, lt_div_iff₀ hp_pos]
      linarith
    have hval := sawtoothGen_apply_of_Ico hp1 I (a 0).2 hxL hxR
    rw [hval, ofDigitsUnitInterval_val]
    have hlhs :
        (if (a 0 : ℕ) ∈ I then (p : ℝ) * Real.ofDigits a - (a 0 : ℕ)
          else (a 0 : ℕ) + 1 - (p : ℝ) * Real.ofDigits a) =
        if (a 0 : ℕ) ∈ I then y else 1 - y := by
      split_ifs <;> linarith
    exact iff_of_true hlhs fun hall ↦ absurd hall hnot_all
  · have hall : ∀ i, 1 ≤ i → (a i : ℕ) = p - 1 := by
      have hall' := (ofDigits_eq_one_iff hp).mp hy_eq
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact hall' j
    have hx_val : Real.ofDigits a = ((a 0 : ℕ) + 1 : ℝ) / p := by
      rw [eq_div_iff hp_pos.ne']
      linarith
    have hrhs : (if (a 0 : ℕ) ∈ I then y else 1 - y) = if (a 0 : ℕ) ∈ I then 1 else 0 := by
      have hy1 : y = 1 := hy_eq
      rw [hy1]
      split_ifs <;> ring
    rw [hrhs]
    have ha_le : (a 0 : ℕ) ≤ p - 1 := by
      have := (a 0).2
      omega
    rcases eq_or_lt_of_le ha_le with ha_last | ha_lt
    · have hx1 : ofDigitsUnitInterval a = 1 := by
        ext
        rw [ofDigitsUnitInterval_val, hx_val, ha_last]
        have hcast : ((p - 1 : ℕ) : ℝ) + 1 = p := by
          rw [Nat.cast_sub hp1, Nat.cast_one]
          ring
        rw [hcast, div_self hp_pos.ne']
        rfl
      rw [hx1, sawtoothGen_one hp1 I, ha_last]
      exact iff_of_true rfl fun _ ↦ Or.inl rfl
    · have ha1_lt : (a 0 : ℕ) + 1 < p := by omega
      have hxL : (((a 0 : ℕ) + 1 : ℕ) : ℝ) / p ≤ (ofDigitsUnitInterval a : ℝ) := by
        rw [ofDigitsUnitInterval_val, hx_val]
        push_cast
        exact le_rfl
      have hxR : (ofDigitsUnitInterval a : ℝ) < (((a 0 : ℕ) + 1 : ℕ) + 1 : ℝ) / p := by
        rw [ofDigitsUnitInterval_val, hx_val, div_lt_div_iff_of_pos_right hp_pos]
        push_cast
        linarith
      have hval := sawtoothGen_apply_of_Ico hp1 I ha1_lt hxL hxR
      have hlhs :
          (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
            if (a 0 : ℕ) + 1 ∈ I then 0 else 1 := by
        rw [hval, ofDigitsUnitInterval_val, hx_val]
        push_cast
        field_simp [hp_pos.ne']
        split_ifs <;> ring
      rw [hlhs]
      have hne_last : (a 0 : ℕ) ≠ p - 1 := ne_of_lt ha_lt
      constructor
      · intro heq _
        right
        by_cases h0 : (a 0 : ℕ) ∈ I <;> by_cases h1 : (a 0 : ℕ) + 1 ∈ I
        · simp only [h0, h1, ↓reduceIte] at heq
          norm_num at heq
        · simp [h0, h1]
        · simp [h0, h1]
        · simp only [h0, h1, ↓reduceIte] at heq
          norm_num at heq
      · intro hcond
        rcases hcond hall with h_eq | hiff
        · exact absurd h_eq hne_last
        · by_cases h0 : (a 0 : ℕ) ∈ I
          · have h1 : (a 0 : ℕ) + 1 ∉ I := hiff.mp h0
            simp [h0, h1]
          · have h1 : (a 0 : ℕ) + 1 ∈ I := by
              by_contra h1
              exact h0 (hiff.mpr h1)
            simp [h0, h1]

/-- Sharp base-`p` representation of `sawtoothGen p I` under the exact boundary guard excluding
incompatible trailing-`(p - 1)` expansions at interior subinterval endpoints. -/
theorem sawtoothGen_ofDigits {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) (a : ℕ → Fin p)
    (hproper : (∀ i, 1 ≤ i → (a i : ℕ) = p - 1) →
      (a 0 : ℕ) = p - 1 ∨ ((a 0 : ℕ) ∈ I ↔ (a 0 : ℕ) + 1 ∉ I)) :
    (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
      if (a 0 : ℕ) ∈ I then Real.ofDigits (fun i ↦ a (i + 1))
      else Real.ofDigits (fun i ↦ complementDigits a (i + 1)) :=
  (sawtoothGen_ofDigits_iff hp I a).mpr hproper

/-- Infinite-series form of `sawtoothGen_ofDigits`. -/
theorem sawtoothGen_ofDigits_tsum {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) (a : ℕ → Fin p)
    (hproper : (∀ i, 1 ≤ i → (a i : ℕ) = p - 1) →
      (a 0 : ℕ) = p - 1 ∨ ((a 0 : ℕ) ∈ I ↔ (a 0 : ℕ) + 1 ∉ I)) :
    (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
      if (a 0 : ℕ) ∈ I then ∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)
      else ∑' i : ℕ, ((p : ℝ) - 1 - (a (i + 1) : ℕ)) / (p : ℝ) ^ (i + 1) := by
  rw [sawtoothGen_ofDigits hp I a hproper]
  split_ifs
  · exact ofDigits_eq_tsum (fun i ↦ a (i + 1))
  · rw [ofDigits_eq_tsum]
    exact tsum_congr fun i ↦ by rw [cast_complementDigits_val]

/-- Base-`p` representation of `sawtoothGen p I` for every proper base-`p` expansion (or the
all-`(p - 1)` expansion of `1`), where either `a 0 = p - 1` or at least one tail digit `a i`
(`1 ≤ i`) is strictly less than `p - 1`. -/
theorem sawtoothGen_ofDigits_of_exists_lt {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) (a : ℕ → Fin p)
    (ha : (a 0 : ℕ) = p - 1 ∨ ∃ i, 1 ≤ i ∧ (a i : ℕ) < p - 1) :
    (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
      if (a 0 : ℕ) ∈ I then Real.ofDigits (fun i ↦ a (i + 1))
      else Real.ofDigits (fun i ↦ complementDigits a (i + 1)) := by
  refine sawtoothGen_ofDigits hp I a fun hall ↦ ?_
  rcases ha with ha0 | ⟨i, hi, hlt⟩
  · exact Or.inl ha0
  · exact absurd (hall i hi) (ne_of_lt hlt)

/-- Infinite-series form of `sawtoothGen_ofDigits_of_exists_lt`. -/
theorem sawtoothGen_ofDigits_tsum_of_exists_lt {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    (a : ℕ → Fin p) (ha : (a 0 : ℕ) = p - 1 ∨ ∃ i, 1 ≤ i ∧ (a i : ℕ) < p - 1) :
    (sawtoothGen p I (ofDigitsUnitInterval a) : ℝ) =
      if (a 0 : ℕ) ∈ I then ∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) / (p : ℝ) ^ (i + 1)
      else ∑' i : ℕ, ((p : ℝ) - 1 - (a (i + 1) : ℕ)) / (p : ℝ) ^ (i + 1) := by
  refine sawtoothGen_ofDigits_tsum hp I a fun hall ↦ ?_
  rcases ha with ha0 | ⟨i, hi, hlt⟩
  · exact Or.inl ha0
  · exact absurd (hall i hi) (ne_of_lt hlt)

end Papers.arxiv_2111_13745
