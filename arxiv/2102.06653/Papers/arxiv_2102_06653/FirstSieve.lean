module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab, "Development of sieve of
   Eratosthenes and sieve of Sundaram's proof", arXiv:2102.06653,
   https://arxiv.org/abs/2102.06653. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06653.IndexMaps

import Mathlib.Tactic.NormNum

/-!
# First Development of the Sieve of Eratosthenes (D1SOE)

This module formalizes the first development of the Sieve of Eratosthenes (`D1SOE`) over the odd
index parameterization `oddVal n = 2 * n + 1`, covering the upper index limit `d1Limit`, the
first uncommon multiple order `d1Start`, the step `d1Step`, the real and integer cutoff bounds
`d1CutoffReal` and `d1Cutoff`, the set-theoretic elimination predicate `d1Eliminated` and prime
finset `d1SetPrimes`, and the executable boolean-array sieve `d1soeArray` and `d1soePrimes`.

## Main declarations

- `d1Limit`, `d1Limit_eq_intFloor`, `oddVal_le_iff_le_d1Limit`:
  the odd-index upper bound `(N - 1) / 2` corresponding to `N`.
- `d1Start`, `oddVal_d1Start`, `d1Start_eq_oddIdx_sq`:
  the first uncommon multiple order `2 * (z ^ 2 + z)` of `oddVal z`.
- `d1Step`, `d1Step_derivation`, `oddVal_d1Start_add_mul`, `oddVal_d1Start_add_mul_factor`:
  the odd-index step difference `p` between successive odd multiples of an odd prime `p`.
- `d1CutoffReal`, `d1Cutoff`, `d1Cutoff_eq_d1CutoffReal`, `le_d1Cutoff_iff`,
  `le_d1Cutoff_d1Limit_iff`, `d1Start_le_iff_le_d1Cutoff`, `oddVal_d1Cutoff_le_soeLastBound`:
  the elimination loop bound `⌊√(2q + 1) / 2 - 1 / 2⌋` and its square characterizations.
- `d1Eliminated`, `d1EliminatedAll`, `d1EliminatedAll_iff_d1Eliminated`,
  `d1Eliminated_iff_not_prime`, `d1SetPrimes`, `d1SetPrimes_eq_primesLE`:
  equivalence of prime-only and all-odd elimination and correctness of `d1SetPrimes`.
- `d1soeArray`, `d1soeArray_size`, `getElem_d1soeArray_eq_true_iff`,
  `getElem_d1soeArray_eq_false_iff`, `d1soePrimes`, `d1soePrimes_eq_primesLE`:
  exactness of the executable array-based `D1SOE` sieve against `Nat.primesLE N`.

## Source correspondence

- Section 2 (`First development of SOE (D1SOE)`):
  - Eq. (2.1) (`n_m = \lfloor (N - 1)/2 \rfloor`): `d1Limit`, `d1Limit_eq_intFloor`,
    `oddVal_le_iff_le_d1Limit`.
  - Eq. (2.2) (`m = 2(z^2 + z)`): `d1Start`, `oddVal_d1Start`, `d1Start_eq_oddIdx_sq`.
  - Eq. (2.3) (`d = p`): `d1Step`, `d1Step_derivation`, `oddVal_d1Start_add_mul`,
    `oddVal_d1Start_add_mul_factor`.
  - Eqs. (2.4)–(2.5) (`k = \lfloor \sqrt{2q+1}/2 - 1/2 \rfloor`): `d1CutoffReal`, `d1Cutoff`,
    `d1Cutoff_eq_d1CutoffReal`, `le_d1Cutoff_iff`, `le_d1Cutoff_d1Limit_iff`,
    `d1Start_le_iff_le_d1Cutoff`, `oddVal_d1Cutoff_le_soeLastBound`.
  - Set-theoretic and C++ `D1SOE` algorithm (lines 169–188): `d1Eliminated`, `d1EliminatedAll`,
    `d1EliminatedAll_iff_d1Eliminated`, `d1Eliminated_iff_not_prime`, `d1SetPrimes`,
    `d1SetPrimes_eq_primesLE`, `d1soeArray`, `getElem_d1soeArray_eq_false_iff`, `d1soePrimes`,
    `d1soePrimes_eq_primesLE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_06653

/-! ### Odd-Index Limit, Start, and Step Formulas -/

/-- The odd-index upper limit `(N - 1) / 2` corresponding to the sieve bound `N`. -/
@[expose]
def d1Limit (N : ℕ) : ℕ := (N - 1) / 2

lemma d1Limit_def (N : ℕ) : d1Limit N = (N - 1) / 2 := rfl

@[simp]
theorem d1Limit_zero : d1Limit 0 = 0 := rfl

@[simp]
theorem d1Limit_one : d1Limit 1 = 0 := rfl

/-- Evaluation of `d1Limit` at `2`. -/
theorem d1Limit_two : d1Limit 2 = 0 := rfl

/-- Evaluation of `d1Limit` at `3`. -/
theorem d1Limit_three : d1Limit 3 = 1 := rfl

/-- `d1Limit N` coincides with `oddIdx N`. -/
theorem d1Limit_eq_oddIdx (N : ℕ) : d1Limit N = oddIdx N := by
  rw [d1Limit_def, oddIdx_def]

/-- `d1Limit` is monotone. -/
theorem d1Limit_mono : Monotone d1Limit := by
  intro a b hab
  simp only [d1Limit_def]
  omega

/-- `d1Limit N` is at most `N`. -/
theorem d1Limit_le_self (N : ℕ) : d1Limit N ≤ N := by
  rw [d1Limit_def]
  omega

/-- For `N ≥ 1`, `(d1Limit N : ℤ)` equals the real floor `⌊(N - 1) / 2⌋`. -/
theorem d1Limit_eq_intFloor {N : ℕ} (hN : 1 ≤ N) :
    (d1Limit N : ℤ) = Int.floor (((N : ℝ) - 1) / 2) := by
  rw [d1Limit_eq_oddIdx]
  exact oddIdx_eq_intFloor hN

/-- For `N ≥ 1`, `oddVal n ≤ N` holds if and only if `n ≤ d1Limit N`. -/
theorem oddVal_le_iff_le_d1Limit {n N : ℕ} (hN : 1 ≤ N) :
    oddVal n ≤ N ↔ n ≤ d1Limit N := by
  rw [oddVal_def, d1Limit_def]
  omega

/-- The odd-index order `2 * (z ^ 2 + z)` of the first uncommon multiple `(oddVal z) ^ 2`. -/
@[expose]
def d1Start (z : ℕ) : ℕ := 2 * (z ^ 2 + z)

lemma d1Start_def (z : ℕ) : d1Start z = 2 * (z ^ 2 + z) := rfl

@[simp]
theorem d1Start_zero : d1Start 0 = 0 := rfl

/-- `d1Start` is strictly monotone. -/
theorem d1Start_strictMono : StrictMono d1Start := by
  intro a b hab
  simp only [d1Start_def]
  nlinarith

/-- For `z ≥ 1`, `d1Start z ≥ 4`. -/
theorem d1Start_ge_four_of_pos {z : ℕ} (hz : 1 ≤ z) : 4 ≤ d1Start z := by
  rw [d1Start_def]
  nlinarith

/-- Mapping `d1Start z` back to integers yields `soeFirstMultiple (oddVal z)`. -/
theorem oddVal_d1Start (z : ℕ) : oddVal (d1Start z) = soeFirstMultiple (oddVal z) := by
  rw [oddVal_def, d1Start_def, soeFirstMultiple_def, oddVal_def]
  ring

/-- `d1Start z` is the odd index of `(oddVal z) ^ 2`. -/
theorem d1Start_eq_oddIdx_sq (z : ℕ) : d1Start z = oddIdx ((oddVal z) ^ 2) := by
  rw [← soeFirstMultiple_def, ← oddVal_d1Start, oddIdx_oddVal]

/-- The odd-index step difference between successive odd multiples of `p`. -/
@[expose]
def d1Step (p : ℕ) : ℕ := p

lemma d1Step_def (p : ℕ) : d1Step p = p := rfl

/-- For an odd integer `p`, the step between the odd indices of `p` and `3 * p` is `d1Step p`. -/
theorem d1Step_derivation {p : ℕ} (hp : Odd p) :
    oddIdx (3 * p) - oddIdx p = d1Step p := by
  obtain ⟨k, rfl⟩ := hp
  rw [oddIdx_def, oddIdx_def, d1Step_def]
  omega

/-- Value of `oddVal (d1Start z + t * oddVal z)` expanded as `(oddVal z) ^ 2 + 2 * t * oddVal z`. -/
theorem oddVal_d1Start_add_mul (z t : ℕ) :
    oddVal (d1Start z + t * oddVal z) = (oddVal z) ^ 2 + 2 * t * oddVal z := by
  rw [oddVal_def, d1Start_def, oddVal_def]
  ring

/-- Factored form `oddVal (d1Start z + t * oddVal z) = oddVal z * (oddVal z + 2 * t)`. -/
theorem oddVal_d1Start_add_mul_factor (z t : ℕ) :
    oddVal (d1Start z + t * oddVal z) = oddVal z * (oddVal z + 2 * t) := by
  rw [oddVal_d1Start_add_mul]
  ring

/-- For `z ≥ 1`, every index `d1Start z + t * oddVal z` maps to a composite odd integer. -/
theorem not_prime_oddVal_d1Start_add_mul {z : ℕ} (hz : 1 ≤ z) (t : ℕ) :
    ¬ (oddVal (d1Start z + t * oddVal z)).Prime := by
  rw [oddVal_d1Start_add_mul_factor]
  have hz3 : 3 ≤ oddVal z := oddVal_ge_three_of_pos hz
  exact Nat.not_prime_mul (by omega) (by omega)

/-! ### Elimination Cutoff Bound -/

/-- The real floor cutoff `⌊√(2q + 1) / 2 - 1 / 2⌋` for the outer sieve loop. -/
@[expose]
noncomputable def d1CutoffReal (q : ℕ) : ℤ :=
  Int.floor (Real.sqrt (2 * (q : ℝ) + 1) / 2 - 1 / 2)

lemma d1CutoffReal_def (q : ℕ) :
    d1CutoffReal q = Int.floor (Real.sqrt (2 * (q : ℝ) + 1) / 2 - 1 / 2) := rfl

/-- The natural-number cutoff `(Nat.sqrt (2 * q + 1) - 1) / 2` for the outer sieve loop. -/
@[expose]
def d1Cutoff (q : ℕ) : ℕ := (Nat.sqrt (2 * q + 1) - 1) / 2

lemma d1Cutoff_def (q : ℕ) : d1Cutoff q = (Nat.sqrt (2 * q + 1) - 1) / 2 := rfl

@[simp]
theorem d1Cutoff_zero : d1Cutoff 0 = 0 := rfl

/-- Characterization `n ≤ d1Cutoff q ↔ (oddVal n) ^ 2 ≤ oddVal q`. -/
theorem le_d1Cutoff_iff {n q : ℕ} : n ≤ d1Cutoff q ↔ (oddVal n) ^ 2 ≤ oddVal q := by
  rw [d1Cutoff_def, oddVal_def, oddVal_def]
  have hsqrt_pos : 1 ≤ Nat.sqrt (2 * q + 1) := by
    rw [Nat.le_sqrt']
    omega
  constructor
  · intro hn
    have hle : 2 * n + 1 ≤ Nat.sqrt (2 * q + 1) := by omega
    rwa [← Nat.le_sqrt']
  · intro hsq
    have hle : 2 * n + 1 ≤ Nat.sqrt (2 * q + 1) := Nat.le_sqrt'.mpr hsq
    omega

/-- `d1Cutoff q` agrees with the real floor expression `d1CutoffReal q` for all `q : ℕ`. -/
theorem d1Cutoff_eq_d1CutoffReal (q : ℕ) : (d1Cutoff q : ℤ) = d1CutoffReal q := by
  rw [d1CutoffReal_def, eq_comm, Int.floor_eq_iff]
  have hlo_nat : (oddVal (d1Cutoff q)) ^ 2 ≤ oddVal q := le_d1Cutoff_iff.mp (le_refl _)
  have hhi_nat : oddVal q < (oddVal (d1Cutoff q + 1)) ^ 2 := by
    by_contra hle
    push Not at hle
    exact Nat.not_succ_le_self (d1Cutoff q) (le_d1Cutoff_iff.mpr hle)
  rw [oddVal_def, oddVal_def] at hlo_nat hhi_nat
  have hlo_real : (2 * ((d1Cutoff q : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (q : ℝ) + 1 := by
    exact_mod_cast hlo_nat
  have hhi_real : 2 * (q : ℝ) + 1 < (2 * ((d1Cutoff q : ℕ) : ℝ) + 3) ^ 2 := by
    have hhi_nat' : 2 * q + 1 < (2 * d1Cutoff q + 3) ^ 2 := by
      have heq : 2 * (d1Cutoff q + 1) + 1 = 2 * d1Cutoff q + 3 := by omega
      rwa [← heq]
    exact_mod_cast hhi_nat'
  have hsqrt_lo : 2 * ((d1Cutoff q : ℕ) : ℝ) + 1 ≤ Real.sqrt (2 * (q : ℝ) + 1) := by
    calc
      2 * ((d1Cutoff q : ℕ) : ℝ) + 1 =
          Real.sqrt ((2 * ((d1Cutoff q : ℕ) : ℝ) + 1) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * (q : ℝ) + 1) := Real.sqrt_le_sqrt hlo_real
  have hsqrt_hi : Real.sqrt (2 * (q : ℝ) + 1) < 2 * ((d1Cutoff q : ℕ) : ℝ) + 3 := by
    calc
      Real.sqrt (2 * (q : ℝ) + 1) <
          Real.sqrt ((2 * ((d1Cutoff q : ℕ) : ℝ) + 3) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hhi_real
      _ = 2 * ((d1Cutoff q : ℕ) : ℝ) + 3 := Real.sqrt_sq (by positivity)
  constructor <;> simp only [Int.cast_natCast] <;> linarith

/-- For `N ≥ 1`, `n ≤ d1Cutoff (d1Limit N)` holds if and only if `(oddVal n) ^ 2 ≤ N`. -/
theorem le_d1Cutoff_d1Limit_iff {n N : ℕ} (hN : 1 ≤ N) :
    n ≤ d1Cutoff (d1Limit N) ↔ (oddVal n) ^ 2 ≤ N := by
  simp only [le_d1Cutoff_iff, oddVal_def, d1Limit_def]
  have hsq : (2 * n + 1) ^ 2 = 2 * (2 * n ^ 2 + 2 * n) + 1 := by ring
  omega

/-- `d1Start n ≤ q` holds if and only if `n ≤ d1Cutoff q`. -/
theorem d1Start_le_iff_le_d1Cutoff {n q : ℕ} :
    d1Start n ≤ q ↔ n ≤ d1Cutoff q := by
  rw [le_d1Cutoff_iff, ← soeFirstMultiple_def, ← oddVal_d1Start]
  exact oddVal_strictMono.le_iff_le.symm

/-- `d1Cutoff q` is at most `q`. -/
theorem d1Cutoff_le_self (q : ℕ) : d1Cutoff q ≤ q := by
  rw [d1Cutoff_def]
  have hle : Nat.sqrt (2 * q + 1) ≤ 2 * q + 1 := Nat.sqrt_le_self (2 * q + 1)
  omega

/-- For `N ≥ 1`, `oddVal (d1Cutoff (d1Limit N))` is at most `soeLastBound N`. -/
theorem oddVal_d1Cutoff_le_soeLastBound {N : ℕ} (hN : 1 ≤ N) :
    oddVal (d1Cutoff (d1Limit N)) ≤ soeLastBound N := by
  rw [soeLastBound_def, Nat.le_sqrt']
  exact (le_d1Cutoff_d1Limit_iff hN).mp (le_refl _)

/-! ### Set-Theoretic First Development of SOE -/

/-- Odd index `m` is eliminated up to `q` in prime-only D1SOE if it has the form
`d1Start z + t * oddVal z` for some `1 ≤ z ≤ d1Cutoff q` with `oddVal z` prime. -/
@[expose]
def d1Eliminated (q m : ℕ) : Prop :=
  ∃ z, 1 ≤ z ∧ z ≤ d1Cutoff q ∧ (oddVal z).Prime ∧ ∃ t, m = d1Start z + t * oddVal z

lemma d1Eliminated_def (q m : ℕ) :
    d1Eliminated q m ↔
      ∃ z, 1 ≤ z ∧ z ≤ d1Cutoff q ∧ (oddVal z).Prime ∧ ∃ t, m = d1Start z + t * oddVal z :=
  Iff.rfl

/-- Bounded decidable characterization of `d1Eliminated q m`. -/
theorem d1Eliminated_iff_bounded (q m : ℕ) :
    d1Eliminated q m ↔
      ∃ z < d1Cutoff q + 1, 1 ≤ z ∧ (oddVal z).Prime ∧
        d1Start z ≤ m ∧ (m - d1Start z) % oddVal z = 0 := by
  rw [d1Eliminated_def]
  constructor
  · rintro ⟨z, hz1, hzq, hzp, t, rfl⟩
    have hpos : 0 < oddVal z := by rw [oddVal_def]; omega
    refine ⟨z, Nat.lt_succ_of_le hzq, hz1, hzp, Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_mod_left t (oddVal z)
  · rintro ⟨z, hzq, hz1, hzp, hle, hmod⟩
    refine ⟨z, hz1, Nat.lt_succ_iff.mp hzq, hzp, (m - d1Start z) / oddVal z, ?_⟩
    have hdiv : oddVal z ∣ m - d1Start z := Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.div_mul_cancel hdiv, Nat.add_sub_of_le hle]

instance (q m : ℕ) : Decidable (d1Eliminated q m) :=
  decidable_of_iff _ (d1Eliminated_iff_bounded q m).symm

/-- Odd index `m` is eliminated up to `q` by running over all odd indices `1 ≤ z ≤ d1Cutoff q`. -/
@[expose]
def d1EliminatedAll (q m : ℕ) : Prop :=
  ∃ z, 1 ≤ z ∧ z ≤ d1Cutoff q ∧ ∃ t, m = d1Start z + t * oddVal z

lemma d1EliminatedAll_def (q m : ℕ) :
    d1EliminatedAll q m ↔
      ∃ z, 1 ≤ z ∧ z ≤ d1Cutoff q ∧ ∃ t, m = d1Start z + t * oddVal z :=
  Iff.rfl

private lemma exists_d1Start_add_mul_of_dvd_oddVal {z m : ℕ}
    (hdvd : oddVal z ∣ oddVal m) (hsq : (oddVal z) ^ 2 ≤ oddVal m) :
    ∃ t, m = d1Start z + t * oddVal z := by
  have hp_pos : 0 < oddVal z := by rw [oddVal_def]; omega
  obtain ⟨k, hk⟩ := hdvd
  have hpk : oddVal z ≤ k := by
    rw [hk, sq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp_pos
  have hk_odd : Odd k := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨r, rfl⟩ := hnot
    exact (Nat.not_even_iff_odd.mpr (oddVal_odd m)) ⟨oddVal z * r, by rw [hk]; ring⟩
  obtain ⟨k₀, rfl⟩ := hk_odd
  refine ⟨k₀ - z, oddVal_injective ?_⟩
  rw [oddVal_d1Start_add_mul_factor, hk, oddVal_def]
  have hle : z ≤ k₀ := by rw [oddVal_def] at hpk; omega
  have hsum : 2 * k₀ + 1 = 2 * z + 1 + 2 * (k₀ - z) := by omega
  rw [hsum]

private lemma minFac_oddVal {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ z, 1 ≤ z ∧ oddVal z = (oddVal k).minFac ∧ (oddVal z).Prime ∧
      oddVal z ∣ oddVal k ∧ oddVal z ≤ oddVal k := by
  have hk3 : 3 ≤ oddVal k := oddVal_ge_three_of_pos hk1
  let p := (oddVal k).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ oddVal k := Nat.minFac_dvd (oddVal k)
  have hpne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    exact (Nat.not_even_iff_odd.mpr (oddVal_odd k)) (even_iff_two_dvd.mpr hpdvd)
  obtain ⟨z, hz1, hp_eq, hzp⟩ := oddVal_prime_iff.mp ⟨hp, hpne2⟩
  refine ⟨z, hz1, hp_eq.symm, hzp, ?_, ?_⟩
  · rwa [← hp_eq]
  · rw [← hp_eq]
    exact Nat.minFac_le (by omega)

/-- Eliminating over all odd indices `1 ≤ z ≤ d1Cutoff q` eliminates the exact same indices as
eliminating only prime `oddVal z`. -/
theorem d1EliminatedAll_iff_d1Eliminated (q m : ℕ) :
    d1EliminatedAll q m ↔ d1Eliminated q m := by
  constructor
  · rintro ⟨z, hz1, hzq, t, rfl⟩
    obtain ⟨z', hz'1, _, hz'p, hz'dvd, hz'le⟩ := minFac_oddVal hz1
    have hz'q : z' ≤ d1Cutoff q := by
      rw [le_d1Cutoff_iff]
      exact (Nat.pow_le_pow_left hz'le 2).trans (le_d1Cutoff_iff.mp hzq)
    have hmdvd : oddVal z' ∣ oddVal (d1Start z + t * oddVal z) := by
      rw [oddVal_d1Start_add_mul_factor]
      exact dvd_mul_of_dvd_left hz'dvd _
    have hmsq : (oddVal z') ^ 2 ≤ oddVal (d1Start z + t * oddVal z) := by
      rw [oddVal_d1Start_add_mul_factor]
      calc
        (oddVal z') ^ 2 ≤ (oddVal z) ^ 2 := Nat.pow_le_pow_left hz'le 2
        _ = oddVal z * oddVal z := sq _
        _ ≤ oddVal z * (oddVal z + 2 * t) := Nat.mul_le_mul_left _ (by omega)
    exact ⟨z', hz'1, hz'q, hz'p, exists_d1Start_add_mul_of_dvd_oddVal hmdvd hmsq⟩
  · rintro ⟨z, hz1, hzq, _, t, rfl⟩
    exact ⟨z, hz1, hzq, t, rfl⟩

/-- For `1 ≤ n ≤ q`, `d1Eliminated q n` holds if and only if `oddVal n` is not prime. -/
theorem d1Eliminated_iff_not_prime_of_le {q n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ q) :
    d1Eliminated q n ↔ ¬ (oddVal n).Prime := by
  constructor
  · rintro ⟨z, hz1, _, _, t, rfl⟩
    exact not_prime_oddVal_d1Start_add_mul hz1 t
  · intro hnp
    have hn3 : 3 ≤ oddVal n := oddVal_ge_three_of_pos hn1
    obtain ⟨z, hz1, hmin, hzp, hdvd, _⟩ := minFac_oddVal hn1
    have hsq : (oddVal z) ^ 2 ≤ oddVal n := by
      rw [hmin]
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hzq : z ≤ d1Cutoff q := by
      rw [le_d1Cutoff_iff]
      exact hsq.trans (oddVal_strictMono.monotone hn)
    exact ⟨z, hz1, hzq, hzp, exists_d1Start_add_mul_of_dvd_oddVal hdvd hsq⟩

/-- For `N ≥ 1` and `1 ≤ n ≤ d1Limit N`, `d1Eliminated (d1Limit N) n` holds if and only if
`oddVal n` is not prime. -/
theorem d1Eliminated_iff_not_prime {N n : ℕ} (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hn : n ≤ d1Limit N) :
    d1Eliminated (d1Limit N) n ↔ ¬ (oddVal n).Prime := by
  constructor
  · rintro ⟨z, hz1, _, _, t, rfl⟩
    exact not_prime_oddVal_d1Start_add_mul hz1 t
  · intro hnp
    have hn3 : 3 ≤ oddVal n := oddVal_ge_three_of_pos hn1
    obtain ⟨z, hz1, hmin, hzp, hdvd, _⟩ := minFac_oddVal hn1
    have hsq : (oddVal z) ^ 2 ≤ oddVal n := by
      rw [hmin]
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hzq : z ≤ d1Cutoff (d1Limit N) :=
      (le_d1Cutoff_d1Limit_iff hN).mpr (hsq.trans ((oddVal_le_iff_le_d1Limit hN).mpr hn))
    exact ⟨z, hz1, hzq, hzp, exists_d1Start_add_mul_of_dvd_oddVal hdvd hsq⟩

/-- The set-theoretic `D1SOE` prime finset up to `N`. -/
@[expose]
def d1SetPrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪
    ((Finset.Icc 1 (d1Limit N)).filter fun n ↦ ¬ d1Eliminated (d1Limit N) n).image oddVal

lemma d1SetPrimes_def (N : ℕ) :
    d1SetPrimes N =
      (if 2 ≤ N then {2} else ∅) ∪
        ((Finset.Icc 1 (d1Limit N)).filter fun n ↦ ¬ d1Eliminated (d1Limit N) n).image oddVal :=
  rfl

@[simp]
theorem mem_d1SetPrimes {N p : ℕ} :
    p ∈ d1SetPrimes N ↔
      (2 ≤ N ∧ p = 2) ∨
        ∃ n, 1 ≤ n ∧ n ≤ d1Limit N ∧ ¬ d1Eliminated (d1Limit N) n ∧ oddVal n = p := by
  rw [d1SetPrimes_def, Finset.mem_union]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set-theoretic `D1SOE` sieve equals `Nat.primesLE N`. -/
theorem d1SetPrimes_eq_primesLE (N : ℕ) : d1SetPrimes N = Nat.primesLE N := by
  ext p
  rw [mem_d1SetPrimes, Nat.mem_primesLE]
  constructor
  · rintro (⟨h2N, rfl⟩ | ⟨n, hn1, hn, hnot, rfl⟩)
    · exact ⟨h2N, Nat.prime_two⟩
    · have hN : 1 ≤ N := hn1.trans (hn.trans (d1Limit_le_self N))
      refine ⟨(oddVal_le_iff_le_d1Limit hN).mpr hn, ?_⟩
      by_contra hnp
      exact hnot ((d1Eliminated_iff_not_prime hN hn1 hn).mpr hnp)
  · rintro ⟨hpN, hp⟩
    by_cases h2 : p = 2
    · subst h2
      exact Or.inl ⟨hpN, rfl⟩
    · have hN : 1 ≤ N := le_trans hp.one_lt.le hpN
      obtain ⟨n, hn1, rfl, hpn⟩ := oddVal_prime_iff.mp ⟨hp, h2⟩
      have hn : n ≤ d1Limit N := (oddVal_le_iff_le_d1Limit hN).mp hpN
      have hnot : ¬ d1Eliminated (d1Limit N) n := by
        rw [d1Eliminated_iff_not_prime hN hn1 hn]
        exact not_not.mpr hpn
      exact Or.inr ⟨n, hn1, hn, hnot, rfl⟩

/-! ### Executable Array-Based First Development of SOE -/

private def d1soeStep (n_m : ℕ) (a : Array Bool) (n : ℕ) : Array Bool :=
  if 1 ≤ n ∧ !a.getD n true then
    (List.range ((n_m - d1Start n) / oddVal n + 1)).foldl
      (fun b t ↦ b.setIfInBounds (d1Start n + t * oddVal n) true) a
  else a

private def d1soePrefix (n_m k : ℕ) : Array Bool :=
  (List.range k).foldl (d1soeStep n_m) (Array.replicate (n_m + 1) false)

private lemma size_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr).size = arr.size := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

private lemma getElem_foldl_setIfInBounds {α : Type*} (xs : List α) (f : α → ℕ)
    (arr : Array Bool) (j : ℕ) (hj : j < arr.size) :
    (xs.foldl (fun a x ↦ a.setIfInBounds (f x) true) arr)[j]'(by
        rw [size_foldl_setIfInBounds]; exact hj) =
      (arr[j] || decide (∃ x ∈ xs, f x = j)) := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    have hj' : j < (arr.setIfInBounds (f x) true).size := by
      rw [Array.size_setIfInBounds]; exact hj
    simp only [List.foldl_cons, ih (arr.setIfInBounds (f x) true) hj',
      Array.getElem_setIfInBounds hj, List.mem_cons, exists_eq_or_imp]
    by_cases hfx : f x = j <;> by_cases hex : ∃ y ∈ xs, f y = j <;> simp [hfx, hex]

private lemma size_d1soeStep (n_m : ℕ) (a : Array Bool) (n : ℕ) :
    (d1soeStep n_m a n).size = a.size := by
  by_cases h : 1 ≤ n ∧ !a.getD n true
  · have hstep : d1soeStep n_m a n =
        (List.range ((n_m - d1Start n) / oddVal n + 1)).foldl
          (fun b t ↦ b.setIfInBounds (d1Start n + t * oddVal n) true) a := by
      rw [d1soeStep]; split_ifs; rfl
    rw [hstep]
    exact size_foldl_setIfInBounds _ _ a
  · have hstep : d1soeStep n_m a n = a := by rw [d1soeStep]; split_ifs; rfl
    rw [hstep]

private lemma getElem_d1soeStep (n_m : ℕ) (a : Array Bool) (n j : ℕ) (hj : j < a.size) :
    (d1soeStep n_m a n)[j]'(by rw [size_d1soeStep]; exact hj) =
      if 1 ≤ n ∧ !a.getD n true then
        (a[j] || decide (∃ t < (n_m - d1Start n) / oddVal n + 1,
          d1Start n + t * oddVal n = j))
      else a[j] := by
  by_cases h : 1 ≤ n ∧ !a.getD n true
  · have hstep : d1soeStep n_m a n =
        (List.range ((n_m - d1Start n) / oddVal n + 1)).foldl
          (fun b t ↦ b.setIfInBounds (d1Start n + t * oddVal n) true) a := by
      rw [d1soeStep]; split_ifs; rfl
    have hrhs :
        (if 1 ≤ n ∧ !a.getD n true then
          (a[j] || decide (∃ t < (n_m - d1Start n) / oddVal n + 1,
            d1Start n + t * oddVal n = j))
        else a[j]) =
          (a[j] || decide (∃ t < (n_m - d1Start n) / oddVal n + 1,
            d1Start n + t * oddVal n = j)) := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]
    rw [getElem_foldl_setIfInBounds _ _ a j hj]
    simp only [List.mem_range]
  · have hstep : d1soeStep n_m a n = a := by rw [d1soeStep]; split_ifs; rfl
    have hrhs :
        (if 1 ≤ n ∧ !a.getD n true then
          (a[j] || decide (∃ t < (n_m - d1Start n) / oddVal n + 1,
            d1Start n + t * oddVal n = j))
        else a[j]) = a[j] := by
      split_ifs; rfl
    rw [hrhs]
    simp only [hstep]

private lemma size_d1soePrefix (n_m k : ℕ) : (d1soePrefix n_m k).size = n_m + 1 := by
  induction k with
  | zero => simp [d1soePrefix]
  | succ k ih =>
    simp only [d1soePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [size_d1soeStep]
    exact ih

private lemma getElem_d1soePrefix_iff (n_m k : ℕ) (hk : k ≤ d1Cutoff n_m + 1) :
    ∀ (j : ℕ) (hj : j ≤ n_m),
      (d1soePrefix n_m k)[j]'(by rw [size_d1soePrefix]; omega) = true ↔
        ∃ z, 1 ≤ z ∧ z < k ∧ (oddVal z).Prime ∧ ∃ t, j = d1Start z + t * oddVal z := by
  induction k with
  | zero =>
    intro j _hj
    simp only [d1soePrefix, List.range_zero, List.foldl_nil, Array.getElem_replicate,
      Bool.false_eq_true, Nat.not_lt_zero, false_and, and_false, exists_false]
  | succ k ih =>
    have hk_le : k ≤ d1Cutoff n_m := by omega
    have hk_le' : k ≤ d1Cutoff n_m + 1 := Nat.le_succ_of_le hk_le
    have hk_nm : k ≤ n_m := hk_le.trans (d1Cutoff_le_self n_m)
    have hk_size : k < (d1soePrefix n_m k).size := by rw [size_d1soePrefix]; omega
    have hgetD : (d1soePrefix n_m k).getD k true = (d1soePrefix n_m k)[k]'hk_size :=
      (Array.getElem_eq_getD true).symm
    have hcond : (1 ≤ k ∧ !(d1soePrefix n_m k).getD k true) ↔ (oddVal k).Prime := by
      rw [hgetD]
      constructor
      · rintro ⟨hk1, hfalse⟩
        by_contra hnp
        have hk3 : 3 ≤ oddVal k := oddVal_ge_three_of_pos hk1
        obtain ⟨z, hz1, hmin, hzp, hdvd, _⟩ := minFac_oddVal hk1
        have hpsq : (oddVal z) ^ 2 ≤ oddVal k := by
          rw [hmin]
          exact Nat.minFac_sq_le_self (by omega) hnp
        have hz3 : 3 ≤ oddVal z := oddVal_ge_three_of_pos hz1
        have hzk : z < k := by
          have hlt : oddVal z < oddVal k := by
            have hzsq : oddVal z < (oddVal z) ^ 2 := by
              rw [sq]
              exact Nat.lt_mul_self_iff.mpr (by omega)
            exact lt_of_lt_of_le hzsq hpsq
          exact oddVal_strictMono.lt_iff_lt.mp hlt
        obtain ⟨t, hkeq⟩ := exists_d1Start_add_mul_of_dvd_oddVal hdvd hpsq
        have htrue : (d1soePrefix n_m k)[k]'hk_size = true :=
          (ih hk_le' k hk_nm).mpr ⟨z, hz1, hzk, hzp, t, hkeq⟩
        rw [htrue] at hfalse
        contradiction
      · intro hkp
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, oddVal_zero] at hkp
          exact Nat.not_prime_one hkp
        refine ⟨hk1, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro htrue
        obtain ⟨z, hz1, _, _, t, hkeq⟩ := (ih hk_le' k hk_nm).mp htrue
        rw [hkeq] at hkp
        exact not_prime_oddVal_d1Start_add_mul hz1 t hkp
    intro j hj
    have hj_size : j < (d1soePrefix n_m k).size := by rw [size_d1soePrefix]; omega
    have hstep_eq :
        (d1soePrefix n_m (k + 1))[j]'(by rw [size_d1soePrefix]; omega) =
          (d1soeStep n_m (d1soePrefix n_m k) k)[j]'(by rw [size_d1soeStep]; exact hj_size) := by
      simp only [d1soePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep_eq, getElem_d1soeStep n_m (d1soePrefix n_m k) k j hj_size]
    by_cases hkp : (oddVal k).Prime
    · have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, oddVal_zero] at hkp
        exact Nat.not_prime_one hkp
      have hcond_true : 1 ≤ k ∧ !(d1soePrefix n_m k).getD k true := hcond.mpr hkp
      simp only [hcond_true, and_self, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      rw [ih hk_le' j hj]
      have hstart_le : d1Start k ≤ n_m := d1Start_le_iff_le_d1Cutoff.mpr hk_le
      have hk_pos : 0 < oddVal k := hkp.pos
      have hrange_iff :
          (∃ t < (n_m - d1Start k) / oddVal k + 1, d1Start k + t * oddVal k = j) ↔
            ∃ t, j = d1Start k + t * oddVal k := by
        constructor
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hk_pos).mpr ?_), rfl⟩
          omega
      rw [hrange_iff]
      constructor
      · rintro (⟨z, hz1, hzk, hzp, t, rfl⟩ | ⟨t, rfl⟩)
        · exact ⟨z, hz1, Nat.lt_succ_of_lt hzk, hzp, t, rfl⟩
        · exact ⟨k, hk1, Nat.lt_succ_self k, hkp, t, rfl⟩
      · rintro ⟨z, hz1, hzk, hzp, t, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hzk with hlt | rfl
        · exact Or.inl ⟨z, hz1, hlt, hzp, t, rfl⟩
        · exact Or.inr ⟨t, rfl⟩
    · have hcond_false : ¬ (1 ≤ k ∧ !(d1soePrefix n_m k).getD k true) := mt hcond.mp hkp
      simp only [hcond_false, ↓reduceIte]
      rw [ih hk_le' j hj]
      constructor
      · rintro ⟨z, hz1, hzk, hzp, t, rfl⟩
        exact ⟨z, hz1, Nat.lt_succ_of_lt hzk, hzp, t, rfl⟩
      · rintro ⟨z, hz1, hzk, hzp, t, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hzk with hlt | rfl
        · exact ⟨z, hz1, hlt, hzp, t, rfl⟩
        · exact absurd hzp hkp

/-- Executable boolean array for `D1SOE` on odd indices `{0, ..., n_m}`, where `false` at `n ≥ 1`
indicates that `oddVal n` is prime and `true` indicates a composite odd integer. -/
@[expose]
def d1soeArray (n_m : ℕ) : Array Bool :=
  let init := Array.replicate (n_m + 1) false
  (List.range (d1Cutoff n_m + 1)).foldl
    (fun a n ↦
      if 1 ≤ n ∧ !a.getD n true then
        (List.range ((n_m - d1Start n) / oddVal n + 1)).foldl
          (fun b t ↦ b.setIfInBounds (d1Start n + t * oddVal n) true) a
      else a)
    init

lemma d1soeArray_def (n_m : ℕ) :
    d1soeArray n_m =
      let init := Array.replicate (n_m + 1) false
      (List.range (d1Cutoff n_m + 1)).foldl
        (fun a n ↦
          if 1 ≤ n ∧ !a.getD n true then
            (List.range ((n_m - d1Start n) / oddVal n + 1)).foldl
              (fun b t ↦ b.setIfInBounds (d1Start n + t * oddVal n) true) a
          else a)
        init := rfl

private lemma d1soeArray_eq_d1soePrefix (n_m : ℕ) :
    d1soeArray n_m = d1soePrefix n_m (d1Cutoff n_m + 1) := rfl

@[simp]
theorem d1soeArray_size (n_m : ℕ) : (d1soeArray n_m).size = n_m + 1 := by
  rw [d1soeArray_eq_d1soePrefix, size_d1soePrefix]

/-- For every `n ≤ n_m`, entry `n` of `d1soeArray n_m` is `true` if and only if
`d1Eliminated n_m n` holds. -/
theorem getElem_d1soeArray_eq_true_iff {n_m n : ℕ} (hn : n ≤ n_m) :
    (d1soeArray n_m)[n]'(by rw [d1soeArray_size]; omega) = true ↔ d1Eliminated n_m n := by
  have hprefix := getElem_d1soePrefix_iff n_m (d1Cutoff n_m + 1) (le_refl _) n hn
  simpa only [d1soeArray_eq_d1soePrefix, Nat.lt_succ_iff, d1Eliminated_def] using hprefix

/-- For every `1 ≤ n ≤ n_m`, entry `n` of `d1soeArray n_m` is `true` if and only if `oddVal n`
is not prime. -/
theorem getElem_d1soeArray_eq_true_iff_not_prime {n_m n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ n_m) :
    (d1soeArray n_m)[n]'(by rw [d1soeArray_size]; omega) = true ↔ ¬ (oddVal n).Prime := by
  rw [getElem_d1soeArray_eq_true_iff hn, d1Eliminated_iff_not_prime_of_le hn1 hn]

/-- For every `1 ≤ n ≤ n_m`, entry `n` of `d1soeArray n_m` is `false` if and only if `oddVal n`
is prime. -/
theorem getElem_d1soeArray_eq_false_iff {n_m n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ n_m) :
    (d1soeArray n_m)[n]'(by rw [d1soeArray_size]; omega) = false ↔ (oddVal n).Prime := by
  rw [← Bool.not_eq_true, getElem_d1soeArray_eq_true_iff_not_prime hn1 hn, not_not]

/-- The finset of primes up to `N` extracted from `d1soeArray (d1Limit N)`. -/
@[expose]
def d1soePrimes (N : ℕ) : Finset ℕ :=
  (if 2 ≤ N then {2} else ∅) ∪
    ((Finset.Icc 1 (d1Limit N)).filter fun n ↦ !(d1soeArray (d1Limit N)).getD n true).image oddVal

lemma d1soePrimes_def (N : ℕ) :
    d1soePrimes N =
      (if 2 ≤ N then {2} else ∅) ∪
        ((Finset.Icc 1 (d1Limit N)).filter fun n ↦
          !(d1soeArray (d1Limit N)).getD n true).image oddVal := rfl

@[simp]
theorem mem_d1soePrimes {N p : ℕ} :
    p ∈ d1soePrimes N ↔
      (2 ≤ N ∧ p = 2) ∨
        ∃ n, 1 ≤ n ∧ n ≤ d1Limit N ∧
          (d1soeArray (d1Limit N)).getD n true = false ∧ oddVal n = p := by
  rw [d1soePrimes_def, Finset.mem_union]
  apply or_congr
  · split_ifs with h <;> simp [h]
  · simp [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The executable array-based `D1SOE` finset coincides with `d1SetPrimes N`. -/
theorem d1soePrimes_eq_d1SetPrimes (N : ℕ) : d1soePrimes N = d1SetPrimes N := by
  ext p
  rw [mem_d1soePrimes, mem_d1SetPrimes]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨n, hn1, hn, hgetD, rfl⟩
    have hn_size : n < (d1soeArray (d1Limit N)).size := by rw [d1soeArray_size]; omega
    have hfalse : (d1soeArray (d1Limit N))[n]'hn_size = false := by
      rwa [Array.getElem_eq_getD true]
    have hprime : (oddVal n).Prime := (getElem_d1soeArray_eq_false_iff hn1 hn).mp hfalse
    have hnot : ¬ d1Eliminated (d1Limit N) n := by
      rw [d1Eliminated_iff_not_prime_of_le hn1 hn]
      exact not_not.mpr hprime
    exact ⟨n, hn1, hn, hnot, rfl⟩
  · rintro ⟨n, hn1, hn, hnot, rfl⟩
    have hn_size : n < (d1soeArray (d1Limit N)).size := by rw [d1soeArray_size]; omega
    have hprime : (oddVal n).Prime := by
      by_contra hnp
      exact hnot ((d1Eliminated_iff_not_prime_of_le hn1 hn).mpr hnp)
    have hfalse : (d1soeArray (d1Limit N))[n]'hn_size = false :=
      (getElem_d1soeArray_eq_false_iff hn1 hn).mpr hprime
    exact ⟨n, hn1, hn, (Array.getElem_eq_getD true).symm.trans hfalse, rfl⟩

/-- The executable array-based `D1SOE` sieve equals `Nat.primesLE N`. -/
theorem d1soePrimes_eq_primesLE (N : ℕ) : d1soePrimes N = Nat.primesLE N := by
  rw [d1soePrimes_eq_d1SetPrimes, d1SetPrimes_eq_primesLE]

end Papers.arxiv_2102_06653

end
