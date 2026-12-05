module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.CodingTheorem
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Applications of the Efficient Coding Theorem (Sections 4.1–4.3)

This module formalizes the applications of the Efficient Coding Theorem from Sections 1.1 and
4.1–4.3 of Lu and Oliveira (ICALP 2021):

* **Section 4.1** (Problem 5, Theorems 6 and 21): Equivalence between subexponential-time sampling
  of `n`-bit primes with inverse-subexponential weight and the existence of `n`-bit primes of
  `rKt` complexity `o(n)`.
* **Section 4.2** (Definition 22, Theorems 2(i) and 23): Instance-based search-to-decision
  reduction for `rKt` (both in `(x, k)` form and as a single-query `IsOraclePPTOn` algorithm
  making the sole query `q = x`).
* **Section 4.3** (Theorem 25, Corollaries 3 and 26): Polynomial-time generation of near-optimal
  `rKt` encodings from `log log n + O(1)` bits of advice, and polynomial-time generation of short
  lists of size `log n + O(1)` containing a near-optimal `rKt` encoding.

## Main definitions

* `Papers.lipics_icalp_2021_94.IsNBitPrimeWord`: bit strings representing `n`-bit primes in
  `[2^{n - 1}, 2^n - 1]`.
* `Papers.lipics_icalp_2021_94.Problem5PrimesShortRKt`, `PrimesSubexpSamplable`: Problem 5 and
  Theorem 21(i)/(ii) statements.
* `Papers.lipics_icalp_2021_94.ApproximatesRKt`, `LinearlyApproximatesRKt`, `ApproximatesKt`,
  `LinearlyApproximatesKt`: Definition 22.
* `Papers.lipics_icalp_2021_94.rKtSearchAlg`, `rKtOracleSearchAlg`, `rKtAdviceAlg`,
  `rKtShortListAlg`: concrete polynomial-time algorithms for Theorems 2(i), 23, 25, and
  Corollaries 3 and 26.

## Main results

* `Papers.lipics_icalp_2021_94.theorem_21_samplability_iff_short_rKt`,
  `theorem_6_primes_samplability_iff_short_rKt`: Theorems 21 and 6.
* `Papers.lipics_icalp_2021_94.theorem_2_i_rKt_search_to_decision`,
  `theorem_23_rKt_search_to_decision`: Theorems 2(i) and 23.
* `Papers.lipics_icalp_2021_94.theorem_25_efficient_rKt_generation`: Theorem 25.
* `Papers.lipics_icalp_2021_94.corollary_26_short_lists`, `corollary_3_short_lists`:
  Corollaries 26 and 3.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Elementary Arithmetic Helpers -/

private lemma pmf_outerMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ := by
  have hle1 : μ.toOuterMeasure S ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a, Set.indicator S (fun y => μ y) a
        ≤ ∑' a, μ a := tsum_le_tsum fun a => by by_cases h : a ∈ S <;> simp [h]
      _ = 1 := μ.tsum_coe
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1

private lemma nat_pow_le_const_mul_two_pow (d k : ℕ) : k ^ d ≤ (2 * d) ^ d * 2 ^ k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Nat.one_le_two_pow]
  · have hdiv : k ≤ d * (k / d) + d := by
      have h1 := Nat.div_add_mod k d
      have h2 := Nat.mod_lt k hd
      omega
    have hlt : k / d < 2 ^ (k / d) := Nat.lt_two_pow_self
    have h1le : 1 ≤ 2 ^ (k / d) := Nat.one_le_two_pow
    have hk_le : k ≤ (2 * d) * 2 ^ (k / d) := by
      have hmul : d * (k / d) + d ≤ d * 2 ^ (k / d) + d * 2 ^ (k / d) :=
        Nat.add_le_add (Nat.mul_le_mul_left d hlt.le) (Nat.le_mul_of_pos_right d h1le)
      have heq : d * 2 ^ (k / d) + d * 2 ^ (k / d) = (2 * d) * 2 ^ (k / d) := by ring
      omega
    calc k ^ d ≤ ((2 * d) * 2 ^ (k / d)) ^ d := Nat.pow_le_pow_left hk_le d
      _ = (2 * d) ^ d * (2 ^ (k / d)) ^ d := mul_pow _ _ _
      _ = (2 * d) ^ d * 2 ^ (k / d * d) := by rw [← pow_mul]
      _ ≤ (2 * d) ^ d * 2 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self k d))

private lemma poly_le_const_mul_two_pow_ceil {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, (n + 1) ^ d ≤ K * 2 ^ ⌈ε * (n : ℝ)⌉₊ := by
  let R : ℕ := ⌈1 / ε⌉₊ + 1
  have hR_pos : 1 ≤ R := by dsimp only [R]; omega
  refine ⟨2 * R ^ d * (2 * d) ^ d + 1, by omega, fun n => ?_⟩
  set k := ⌈ε * (n : ℝ)⌉₊
  have hn_le : n + 1 ≤ R * (k + 1) := by
    have h1 : (n : ℝ) ≤ (1 / ε) * (k : ℝ) := by
      have hk : ε * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 1 / ε by positivity)
      have hcancel : (1 / ε) * (ε * (n : ℝ)) = (n : ℝ) := by field_simp [hε.ne']
      linarith
    have h2 : (1 / ε : ℝ) ≤ (R : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      dsimp only [R]; push_cast; linarith
    have h3 : (n : ℝ) + 1 ≤ (R : ℝ) * ((k : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
      nlinarith
    exact_mod_cast h3
  have hk_pow := nat_pow_le_const_mul_two_pow d (k + 1)
  have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  calc (n + 1) ^ d ≤ (R * (k + 1)) ^ d := Nat.pow_le_pow_left hn_le d
    _ = R ^ d * (k + 1) ^ d := mul_pow _ _ _
    _ ≤ R ^ d * ((2 * d) ^ d * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ hk_pow
    _ = (2 * R ^ d * (2 * d) ^ d) * 2 ^ k := by rw [h2pow]; ring
    _ ≤ (2 * R ^ d * (2 * d) ^ d + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)

private lemma clog_le_div_of_large (s : ℕ) (hs : 1 ≤ s) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.clog 2 (n + 1) ≤ n / s := by
  refine ⟨32 * (s + 1) * s + 10, fun n hn => ?_⟩
  have h1 : n + 1 ≤ 2 ^ (n / s) := by
    have hk : 1 ≤ n / s := Nat.div_pos (by nlinarith) hs
    have hpow := nat_pow_le_const_mul_two_pow 2 (n / s)
    have hns : 32 * (s + 1) ≤ n / s := (Nat.le_div_iff_mul_le hs).mpr (by nlinarith)
    have hn_le : n + 1 ≤ 2 * (s + 1) * (n / s) := by
      have hdm := Nat.div_add_mod n s
      have hml := Nat.mod_lt n hs
      nlinarith
    have hsq : 16 * (n + 1) ≤ (n / s) ^ 2 := by
      calc 16 * (n + 1) ≤ 16 * (2 * (s + 1) * (n / s)) := Nat.mul_le_mul_left 16 hn_le
        _ = (32 * (s + 1)) * (n / s) := by ring
        _ ≤ (n / s) * (n / s) := Nat.mul_le_mul_right _ hns
        _ = (n / s) ^ 2 := (sq _).symm
    have h16 : (2 * 2) ^ 2 = 16 := by norm_num
    rw [h16] at hpow
    have h16le : 16 * (n + 1) ≤ 16 * 2 ^ (n / s) := hsq.trans hpow
    omega
  exact Nat.clog_le_of_le_pow h1

/-! ### Section 4.1: Primes with Short `rKt` Descriptions and Subexponential Samplability -/

/-- A bit string `x` represents an `n`-bit prime number in `[2^{n - 1}, 2^n - 1]`. -/
@[expose] def IsNBitPrimeWord (n : ℕ) (x : List Bool) : Prop :=
  x.length = n ∧ Nat.Prime (BitString.binaryValue x) ∧ 2 ^ (n - 1) ≤ BitString.binaryValue x

/-- **Problem 5 (Primes with short descriptions)** / **Theorem 21(ii)**:
for every `δ > 0` and all sufficiently large `n`, there exists an `n`-bit prime `p_n` with
`rKt(p_n) ≤ δ · n`. -/
@[expose] def Problem5PrimesShortRKt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∃ p : List Bool, IsNBitPrimeWord n p ∧
    (rKt p : ℝ) ≤ δ * (n : ℝ)

/-- **Theorem 21(i) / Theorem 6(i)**: for every `ε > 0`, there is a randomized sampler `A(1^n)`
running in time `O(2^{ε n})` such that for every sufficiently large `n`, some `n`-bit prime `q_n`
is output by `A(1^n)` with probability at least `2^{-ε n}`. -/
@[expose] def PrimesSubexpSamplable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (A : ℕ → ProbComp (List Bool)) (C : ℕ),
      ComputesInTimeOn encUnary encBits (fun n => C * 2 ^ ⌈ε * (n : ℝ)⌉₊) A ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ q : List Bool, IsNBitPrimeWord n q ∧
        (2 : ℝ) ^ (-ε * (n : ℝ)) ≤ (ProbComp.eval (A n) q).toReal

/-- **Theorem 21 (Equivalence between fast samplability and short time-bounded descriptions)**:
Subexponential-time sampling of `n`-bit primes with inverse-subexponential weight (Theorem 21(i))
is equivalent to the existence of `n`-bit primes of `rKt` complexity `o(n)` (Theorem 21(ii) /
Problem 5). -/
theorem theorem_21_samplability_iff_short_rKt :
    PrimesSubexpSamplable ↔ Problem5PrimesShortRKt := by
  constructor
  · -- (i) → (ii) via Theorem 16 (Efficient Coding Theorem for `rKt`).
    intro hSamp δ hδ
    obtain ⟨C₀, C₁, C₂, Enc, _, hCod⟩ := theorem_16_codingTheorem
    let ε : ℝ := δ / (4 * ((C₀ : ℝ) + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨A, C, hA_time, N₁, hA_prime⟩ := hSamp ε hε
    obtain ⟨code_A, hcode⟩ := hCod A (fun n => C * 2 ^ ⌈ε * (n : ℝ)⌉₊) hA_time
    let M_const : ℕ := C₀ * (Nat.clog 2 (C + 1) + 10) + C₁ * code_A.length + C₂ + 10
    have hclog_small : ∃ N₂ : ℕ, ∀ n ≥ N₂,
        (C₀ : ℝ) * (Nat.clog 2 (n + 1) : ℝ) + (M_const : ℝ) ≤ (δ / 2) * (n : ℝ) := by
      let s : ℕ := ⌈4 * ((C₀ : ℝ) + 1) / δ⌉₊ + 1
      obtain ⟨N_cl, hcl⟩ := clog_le_div_of_large s (by dsimp only [s]; omega)
      refine ⟨max N_cl (⌈4 * (M_const : ℝ) / δ⌉₊ + 1), fun n hn => ?_⟩
      have hcl_n : (Nat.clog 2 (n + 1) : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
        have hnat := hcl n (le_trans (le_max_left _ _) hn)
        have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp only [s]; positivity
        have hmul : (Nat.clog 2 (n + 1) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
          have : Nat.clog 2 (n + 1) * s ≤ n :=
            (Nat.le_div_iff_mul_le (by dsimp only [s]; omega)).mp hnat
          exact_mod_cast this
        exact (le_div_iff₀ hs_pos).mpr hmul
      have hs_ge : 4 * ((C₀ : ℝ) + 1) / δ ≤ (s : ℝ) := by
        have := Nat.le_ceil (4 * ((C₀ : ℝ) + 1) / δ)
        dsimp only [s]; push_cast; linarith
      have hterm1 : (C₀ : ℝ) * (Nat.clog 2 (n + 1) : ℝ) ≤ (δ / 4) * (n : ℝ) := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp only [s]; positivity
        have hinv : ((C₀ : ℝ) + 1) / (s : ℝ) ≤ δ / 4 := by
          rw [div_le_iff₀ hs_pos]
          have := (div_le_iff₀ hδ).mp hs_ge
          linarith
        calc (C₀ : ℝ) * (Nat.clog 2 (n + 1) : ℝ)
            ≤ ((C₀ : ℝ) + 1) * ((n : ℝ) / (s : ℝ)) := by
              gcongr; linarith
          _ = (((C₀ : ℝ) + 1) / (s : ℝ)) * (n : ℝ) := by ring
          _ ≤ (δ / 4) * (n : ℝ) := by gcongr
      have hterm2 : (M_const : ℝ) ≤ (δ / 4) * (n : ℝ) := by
        have hn2 : 4 * (M_const : ℝ) / δ ≤ (n : ℝ) := by
          have h1 : ⌈4 * (M_const : ℝ) / δ⌉₊ ≤ n :=
            le_trans (by omega) (le_trans (le_max_right _ _) hn)
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have := (div_le_iff₀ hδ).mp hn2
        linarith
      linarith
    obtain ⟨N₂, hN₂⟩ := hclog_small
    refine ⟨max N₁ (max N₂ 4), fun n hn => ?_⟩
    obtain ⟨q, hq_prime, hq_prob⟩ := hA_prime n (le_trans (le_max_left _ _) hn)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-ε * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hcod_q := (hcode n q ((2 : ℝ) ^ (-ε * (n : ℝ))) hpos hq_prob).1
    -- Bound `codingProbExp (2 ^ (-ε * n))` and `Nat.clog 2 (C * 2 ^ ⌈ε * n⌉₊ + 1)`.
    set K := ⌈ε * (n : ℝ)⌉₊
    have hℓ_le : codingProbExp ((2 : ℝ) ^ (-ε * (n : ℝ))) ≤ K + 1 := by
      have hceil_le : ⌈1 / (2 : ℝ) ^ (-ε * (n : ℝ))⌉₊ ≤ 2 ^ K := by
        have h1 : 1 / (2 : ℝ) ^ (-ε * (n : ℝ)) = (2 : ℝ) ^ (ε * (n : ℝ)) := by
          rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul, neg_neg]
        rw [h1]
        have h2 : (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (2 : ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        rw [Real.rpow_natCast] at h2
        exact Nat.ceil_le.mpr (by exact_mod_cast h2)
      exact codingProbExp_le (by omega)
        (hceil_le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ K)))
    have hT_clog : Nat.clog 2 (C * 2 ^ K + 1) ≤ Nat.clog 2 (C + 1) + K + 1 := by
      have hle : C * 2 ^ K + 1 ≤ 2 ^ (Nat.clog 2 (C + 1) + K + 1) := by
        have hC : C + 1 ≤ 2 ^ Nat.clog 2 (C + 1) := Nat.le_pow_clog (by omega) (C + 1)
        have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        calc C * 2 ^ K + 1 ≤ (C + 1) * 2 ^ K := by nlinarith
          _ ≤ 2 ^ Nat.clog 2 (C + 1) * 2 ^ K := Nat.mul_le_mul_right _ hC
          _ = 2 ^ (Nat.clog 2 (C + 1) + K) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (Nat.clog 2 (C + 1) + K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.clog_le_of_le_pow hle
    have hK_real : (K : ℝ) ≤ ε * (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hrKt_nat : rKt q ≤ 2 * C₀ * K + C₀ * Nat.clog 2 (n + 1) +
        C₀ * (Nat.clog 2 (C + 1) + 3) + C₁ * code_A.length + C₂ := by
      have hadd : codingProbExp ((2 : ℝ) ^ (-ε * (n : ℝ))) +
          Nat.clog 2 (C * 2 ^ K + 1) + Nat.clog 2 (n + 1) + 1 ≤
          2 * K + Nat.clog 2 (n + 1) + (Nat.clog 2 (C + 1) + 3) := by omega
      have hmul := Nat.mul_le_mul_left C₀ hadd
      have hdist : C₀ * (2 * K + Nat.clog 2 (n + 1) + (Nat.clog 2 (C + 1) + 3)) =
          2 * C₀ * K + C₀ * Nat.clog 2 (n + 1) + C₀ * (Nat.clog 2 (C + 1) + 3) := by ring
      omega
    have hrKt_real : (rKt q : ℝ) ≤ 2 * (C₀ : ℝ) * (ε * (n : ℝ)) +
        ((C₀ : ℝ) * (Nat.clog 2 (n + 1) : ℝ) + (M_const : ℝ)) := by
      have hcast : (rKt q : ℝ) ≤ 2 * (C₀ : ℝ) * (K : ℝ) +
          (C₀ : ℝ) * (Nat.clog 2 (n + 1) : ℝ) +
          (C₀ : ℝ) * ((Nat.clog 2 (C + 1) : ℝ) + 3) +
          (C₁ : ℝ) * (code_A.length : ℝ) + (C₂ : ℝ) := by
        exact_mod_cast hrKt_nat
      have hM : (C₀ : ℝ) * ((Nat.clog 2 (C + 1) : ℝ) + 3) +
          (C₁ : ℝ) * (code_A.length : ℝ) + (C₂ : ℝ) + 2 * (C₀ : ℝ) ≤ (M_const : ℝ) := by
        dsimp only [M_const]; push_cast; linarith
      have h2K : 2 * (C₀ : ℝ) * (K : ℝ) ≤ 2 * (C₀ : ℝ) * (ε * (n : ℝ)) + 2 * (C₀ : ℝ) := by
        nlinarith
      linarith
    have h2Cε : 2 * (C₀ : ℝ) * (ε * (n : ℝ)) ≤ (δ / 2) * (n : ℝ) := by
      have h1 : 2 * (C₀ : ℝ) * ε ≤ δ / 2 := by
        dsimp only [ε]
        have hpos' : (0 : ℝ) < (C₀ : ℝ) + 1 := by positivity
        rw [show 2 * (C₀ : ℝ) * (δ / (4 * ((C₀ : ℝ) + 1))) =
            ((C₀ : ℝ) / ((C₀ : ℝ) + 1)) * (δ / 2) by field_simp [hpos'.ne']; ring]
        have hle1 : (C₀ : ℝ) / ((C₀ : ℝ) + 1) ≤ 1 := (div_le_one hpos').mpr (by linarith)
        nlinarith
      nlinarith
    have htail := hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    exact ⟨q, hq_prime, by linarith⟩
  · -- (ii) → (i) via universal sampler `U(1^{n / s})` (Claims 19 and 20).
    intro hShort ε hε
    obtain ⟨C_U, D_U, hCU, hDU, hU_time⟩ := claim_19_universalSampler_time
    let s : ℕ := max 2 (⌈4 * ((D_U : ℝ) + 2) / ε⌉₊ + 1)
    have hs_pos : 1 ≤ s := by dsimp only [s]; omega
    have hs_ge : 4 * ((D_U : ℝ) + 2) / ε ≤ (s : ℝ) := by
      have h1 : ⌈4 * ((D_U : ℝ) + 2) / ε⌉₊ ≤ s := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    let A : ℕ → ProbComp (List Bool) := fun n => universalSampler (n / s)
    -- Certify running time `O(2^{ε n})` of `A(1^n)`.
    obtain ⟨t_div, s_div, ht_poly, _, hcomp_div⟩ := ComputableInPolyTime.unary_div_const s
    obtain ⟨d_d, hd_ev⟩ := ht_poly
    rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd_ev
    obtain ⟨N_d, hN_d⟩ := hd_ev
    let c_d : ℕ := (Finset.range (N_d + 1)).sup t_div + 1
    have hcd : ∀ n : ℕ, t_div n ≤ c_d * (n + 1) ^ d_d := by
      intro n
      by_cases hn : N_d ≤ n
      · calc t_div n ≤ n ^ d_d := hN_d n hn
          _ ≤ (n + 1) ^ d_d := Nat.pow_le_pow_left (Nat.le_succ n) d_d
          _ ≤ c_d * (n + 1) ^ d_d := Nat.le_mul_of_pos_left _ (by dsimp only [c_d]; omega)
      · have hlt : n ∈ Finset.range (N_d + 1) := Finset.mem_range.mpr (by omega)
        have hsup : t_div n ≤ c_d := (Finset.le_sup (f := t_div) hlt).trans (Nat.le_succ _)
        exact hsup.trans (Nat.le_mul_of_pos_right _ (by positivity))
    obtain ⟨K_poly, hK_poly, hpoly_le⟩ := poly_le_const_mul_two_pow_ceil hε d_d
    have hA_raw := hU_time.preprocess hcomp_div
    have hDU_le : ∀ n : ℕ, D_U * (n / s) ≤ ⌈ε * (n : ℝ)⌉₊ := by
      intro n
      have hs_real : (0 : ℝ) < (s : ℝ) := by positivity
      have hdiv_r : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ hs_real]
        exact_mod_cast Nat.div_mul_le_self n s
      have hle_r : ((D_U * (n / s) : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
        have h1 : (D_U : ℝ) / (s : ℝ) ≤ ε := by
          rw [div_le_iff₀ hs_real]
          have := (div_le_iff₀ hε).mp hs_ge
          linarith
        calc ((D_U * (n / s) : ℕ) : ℝ) = (D_U : ℝ) * ((n / s : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (D_U : ℝ) * ((n : ℝ) / (s : ℝ)) := by gcongr
          _ = ((D_U : ℝ) / (s : ℝ)) * (n : ℝ) := by ring
          _ ≤ ε * (n : ℝ) := by gcongr
      exact_mod_cast hle_r.trans (Nat.le_ceil _)
    refine ⟨A, 2 * c_d * K_poly + C_U + 4, ?_, ?_⟩
    · refine hA_raw.mono fun n => ?_
      have h1 : t_div n ≤ c_d * (n + 1) ^ d_d := by
        simpa only [encUnary_apply, List.length_replicate] using hcd n
      have h2 : c_d * (n + 1) ^ d_d ≤ c_d * K_poly * 2 ^ ⌈ε * (n : ℝ)⌉₊ := by
        calc c_d * (n + 1) ^ d_d ≤ c_d * (K_poly * 2 ^ ⌈ε * (n : ℝ)⌉₊) :=
              Nat.mul_le_mul_left _ (hpoly_le n)
          _ = c_d * K_poly * 2 ^ ⌈ε * (n : ℝ)⌉₊ := by ring
      have h3 : 2 ^ (D_U * (n / s)) ≤ 2 ^ ⌈ε * (n : ℝ)⌉₊ :=
        Nat.pow_le_pow_right (by omega) (hDU_le n)
      have h4 : 1 ≤ 2 ^ ⌈ε * (n : ℝ)⌉₊ := Nat.one_le_two_pow
      rw [encUnary_apply, List.length_replicate]
      nlinarith
    · -- Existence of `n`-bit prime `q` with probability `≥ 2^{-ε n}` under `U(1^{n / s})`.
      let δ : ℝ := 1 / (2 * (s : ℝ))
      have hδ : 0 < δ := by positivity
      obtain ⟨N₁, hN₁⟩ := hShort δ hδ
      obtain ⟨N₂, hN₂⟩ := clog_le_div_of_large (2 * s) (by omega)
      refine ⟨max N₁ (max N₂ (4 * s + 16)), fun n hn => ?_⟩
      obtain ⟨q, hq_prime, hq_rKt⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
      have hm_pos : 1 ≤ n / s := by
        have : 4 * s + 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        exact Nat.div_pos (by omega) hs_pos
      have hrKt_le : rKt q ≤ n / s := by
        have h1 : (rKt q : ℝ) ≤ (n : ℝ) / (2 * (s : ℝ)) := by
          simpa [δ, one_div_mul_eq_div, div_eq_mul_inv, mul_comm] using hq_rKt
        have hs_real : (0 : ℝ) < (s : ℝ) := by positivity
        have h2 : 2 * (rKt q : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
          have := (le_div_iff₀ (show (0 : ℝ) < 2 * (s : ℝ) by positivity)).mp h1
          linarith
        have hnat : rKt q * s ≤ n := by
          have : 2 * rKt q * s ≤ n := by exact_mod_cast h2
          nlinarith
        exact (Nat.le_div_iff_mul_le hs_pos).mpr hnat
      have hprob := claim_20_universalSampler_prob hrKt_le
      refine ⟨q, hq_prime, le_trans ?_ hprob⟩
      -- Show `2^{-ε n} ≤ (1 / m) * 2^{-m} * (2 / 3)` where `m = n / s`.
      set m := n / s
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
        have h1 : m ≤ n + 1 := (Nat.div_le_self n s).trans (Nat.le_succ n)
        exact_mod_cast h1.trans (Nat.le_pow_clog (by omega) (n + 1))
      have hcl_le : Nat.clog 2 (n + 1) ≤ m := by
        have h1 := hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
        exact h1.trans (Nat.div_le_div_left (by omega) hs_pos)
      have hexp_le : ((m + Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
        have hs_real : (0 : ℝ) < (s : ℝ) := by positivity
        have hm_r : (m : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ hs_real]; exact_mod_cast Nat.div_mul_le_self n s
        have h3m : ((m + Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
          have : m + Nat.clog 2 (n + 1) + 1 ≤ 3 * m := by omega
          exact_mod_cast this
        have h3s : 3 / (s : ℝ) ≤ ε := by
          rw [div_le_iff₀ hs_real]
          have := (div_le_iff₀ hε).mp hs_ge
          linarith
        calc ((m + Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ)
            ≤ 3 * (m : ℝ) := h3m
          _ ≤ 3 * ((n : ℝ) / (s : ℝ)) := by gcongr
          _ = (3 / (s : ℝ)) * (n : ℝ) := by ring
          _ ≤ ε * (n : ℝ) := by gcongr
      have hrpow_le : (2 : ℝ) ^ (-ε * (n : ℝ)) ≤
          (2 : ℝ) ^ (-((m + Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hrpow_eq : (2 : ℝ) ^ (-((m + Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ)) =
          ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, zpow_neg, zpow_natCast]
        have h1 : (2 : ℝ) ^ (m + Nat.clog 2 (n + 1) + 1) =
            (2 : ℝ) ^ m * (2 : ℝ) ^ Nat.clog 2 (n + 1) * 2 := by
          rw [pow_succ, pow_add]
        rw [h1]
        have h2a : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2b : (2 : ℝ) ^ Nat.clog 2 (n + 1) ≠ 0 := by positivity
        field_simp [h2a, h2b]
      have hinv_m : ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ ≤ 1 / (m : ℝ) := by
        rw [one_div]
        exact inv_anti₀ (by exact_mod_cast hm_pos) hm_le_pow
      calc (2 : ℝ) ^ (-ε * (n : ℝ))
          ≤ ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := by
            rwa [hrpow_eq] at hrpow_le
        _ ≤ (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3) := by
            have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
            have h1 : ((2 : ℝ) ^ Nat.clog 2 (n + 1))⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) ≤
                (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) := mul_le_mul_of_nonneg_right hinv_m h2m
            have hnn : (0 : ℝ) ≤ (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) := by positivity
            linarith

/-- **Theorem 6 (Introduction statement — Equivalence between faster samplability and improved
time-bounded descriptions)**: proved by Theorem 21. -/
theorem theorem_6_primes_samplability_iff_short_rKt :
    PrimesSubexpSamplable ↔ Problem5PrimesShortRKt :=
  theorem_21_samplability_iff_short_rKt

/-! ### Section 4.2: Definition 22 and Search-to-Decision for `rKt` (Theorems 2(i) and 23) -/

/-- **Definition 22**: `O : {0, 1}^* → ℕ` `γ`-approximates `rKt` complexity. -/
@[expose] def ApproximatesRKt (γ : ℕ → ℝ) (O : List Bool → ℕ) : Prop :=
  ∀ x : List Bool, (rKt x : ℝ) / γ x.length ≤ (O x : ℝ) ∧
    (O x : ℝ) ≤ γ x.length * (rKt x : ℝ)

/-- **Definition 22**: `O` linearly approximates `rKt` complexity (for a constant `γ ∈ ℕ`). -/
@[expose] def LinearlyApproximatesRKt (O : List Bool → ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ApproximatesRKt (fun _ => (C : ℝ)) O

/-- **Definition 22** (`Kt` counterpart): `O` `γ`-approximates `Kt` complexity. -/
@[expose] def ApproximatesKt (γ : ℕ → ℝ) (O : List Bool → ℕ) : Prop :=
  ∀ x : List Bool, (kt x : ℝ) / γ x.length ≤ (O x : ℝ) ∧
    (O x : ℝ) ≤ γ x.length * (kt x : ℝ)

/-- **Definition 22** (`Kt` counterpart): `O` linearly approximates `Kt` complexity. -/
@[expose] def LinearlyApproximatesKt (O : List Bool → ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ApproximatesKt (fun _ => (C : ℝ)) O

/-- Explicit universal linear upper bound on `rKt(x)` as a function of `|x|`. -/
noncomputable def rKtLinearBound (n : ℕ) : ℕ :=
  (2 * echoRCode.length + 10) * (n + 1)

theorem rKt_le_linearBound (x : List Bool) : rKt x ≤ rKtLinearBound x.length := by
  have h1 := rKt_le_of_isRKtRepr (exists_isRKtRepr x)
  rw [rKtCost_eq_add_clog, List.length_append, length_frame] at h1
  have hclog : Nat.clog 2 (4 * x.length + 5) ≤ 4 * x.length + 5 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold rKtLinearBound
  nlinarith

private lemma computableInPolyTime_rKtLinearBound :
    ComputableInPolyTime rKtLinearBound encUnary encUnary := by
  have haux : ∀ C : ℕ, ComputableInPolyTime (fun n : ℕ => C * (n + 1)) encUnary encUnary :=
    fun C => ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const C).prod
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)))
  exact (haux (2 * echoRCode.length + 10)).of_enc_eq fun _ => rfl

/-- Fixed realization of the universal sampler `U(1^m)` extracted from Claim 19. -/
private noncomputable def univSampC : ℕ := claim_19_universalSampler_time.choose
private noncomputable def univSampD : ℕ := claim_19_universalSampler_time.choose_spec.choose

private theorem univSamp_time :
    ComputesInTimeOn encUnary encBits (fun m => univSampC * 2 ^ (univSampD * m)) universalSampler :=
  claim_19_universalSampler_time.choose_spec.choose_spec.2.2

private theorem exists_univSampCode :
    ∃ code_U : List Bool,
      ∀ (m : ℕ) (x : List Bool) (δ : ℝ),
        0 < δ →
        δ ≤ (ProbComp.eval (universalSampler m) x).toReal →
        let ℓ := codingProbExp δ
        let B := codingConst₀ *
          (ℓ + Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) + Nat.clog 2 (m + 1) + 1) +
          codingConst₁ * code_U.length + codingConst₂
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (codingEncoder (((code_U, m), ℓ), x))).toOuterMeasure
            { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal := by
  obtain ⟨k, State, hfin, M, hM⟩ := univSamp_time
  let _ : Fintype State := Fintype.ofFinite State
  refine ⟨ptmToFramedCode M, fun m x δ hδ hprob => ?_⟩
  intro ℓ B
  have hAm_eq : ProbComp.eval (universalSampler m) =
      ProbComp.eval (M.runClosed (univSampC * 2 ^ (univSampD * m)) (encUnary m)) := by
    have h1 := (hM m).1
    simpa only [encBits, Function.Embedding.coe_refl, PMF.map_id] using h1
  have hx_supp : x ∈ (ProbComp.eval (universalSampler m)).support := by
    rw [PMF.mem_support_iff]
    intro h0
    simp [h0] at hprob
    linarith
  have hxT : x.length ≤ univSampC * 2 ^ (univSampD * m) := by
    simpa only [encBits_apply] using univSamp_time.length_le m hx_supp
  have hheavy_x : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤
      (ProbComp.eval (M.runClosed (univSampC * 2 ^ (univSampD * m))
        (encUnary m)) x).toReal := by
    rw [← hAm_eq]
    exact (two_pow_neg_codingProbExp_le hδ).trans hprob
  exact codingEncoder_prob_ge M m ℓ (univSampC * 2 ^ (univSampD * m)) x
    (codingProbExp_pos δ) hxT (hM m).2 hheavy_x

private noncomputable def univSampCode : List Bool := exists_univSampCode.choose

private theorem univSamp_coding_spec :
    ∀ (m : ℕ) (x : List Bool) (δ : ℝ),
      0 < δ →
      δ ≤ (ProbComp.eval (universalSampler m) x).toReal →
      let ℓ := codingProbExp δ
      let B := codingConst₀ *
        (ℓ + Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) + Nat.clog 2 (m + 1) + 1) +
        codingConst₁ * univSampCode.length + codingConst₂
      (99 / 100 : ℝ) ≤
        ((ProbComp.eval (codingEncoder (((univSampCode, m), ℓ), x))).toOuterMeasure
          { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal :=
  exists_univSampCode.choose_spec

/-- Explicit universal linear factor for the `rKt` search-to-decision complexity bound. -/
noncomputable def rKtSearchFactor : ℕ :=
  codingConst₀ * (univSampD + Nat.clog 2 (univSampC + 1) + 10) +
    codingConst₁ * univSampCode.length + codingConst₂ + 10

/-- Concrete randomized polynomial-time search-to-decision algorithm for `rKt` (Theorem 2(i)):
on `(x, k)` (with `k` in binary), clamps `m = max 1 (min (rKtLinearBound |x|) k)` and invokes
`codingEncoder` on `U(1^m)` with inverse-probability exponent `2 * m + 1`. -/
noncomputable def rKtSearchAlg (inp : List Bool × ℕ) : ProbComp (List Bool) :=
  let x := inp.1
  let m := max 1 (min (rKtLinearBound x.length) inp.2)
  codingEncoder (((univSampCode, m), 2 * m + 1), x)

theorem isPPTOn_rKtSearchAlg :
    IsPPTOn (encPair encBits encNat) encBits rKtSearchAlg := by
  have hx := ComputableInPolyTime.fst encBits encNat
  have hk := ComputableInPolyTime.snd encBits encNat
  have hlen := Decoder.unary.computableInPolyTime.comp hx
  have hbd := computableInPolyTime_rKtLinearBound.comp hlen
  have hmin := ComputableInPolyTime.binary_min_unary' hbd hk
  have hm_u := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1) hmin
  have hm_bin := computableInPolyTime_unaryToBinary.comp hm_u
  have h2m1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hm_u))
    (ComputableInPolyTime.const 1)
  have hprep : ComputableInPolyTime
      (fun inp : List Bool × ℕ =>
        let m := max 1 (min (rKtLinearBound inp.1.length) inp.2)
        (((univSampCode, m), 2 * m + 1), inp.1))
      (encPair encBits encNat) encCodingEncoderInput :=
    (((ComputableInPolyTime.const univSampCode).prod hm_bin).prod h2m1).prod hx
  exact isPPTOn_codingEncoder.preprocess hprep

/-- Core quantitative guarantee of `rKtSearchAlg (x, k)` whenever `rKt x ≤ k`. -/
theorem rKtSearchAlg_prob_ge {x : List Bool} {k : ℕ} (hk : rKt x ≤ k) :
    (99 / 100 : ℝ) ≤
      ((ProbComp.eval (rKtSearchAlg (x, k))).toOuterMeasure
        { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ rKtSearchFactor * (k + 1) }).toReal := by
  set m := max 1 (min (rKtLinearBound x.length) k)
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hrKt_m : rKt x ≤ m :=
    (le_min (rKt_le_linearBound x) hk).trans (le_max_right _ _)
  have hm_le_k1 : m ≤ k + 1 := by
    have h1 : min (rKtLinearBound x.length) k ≤ k := min_le_right _ _
    dsimp only [m]; omega
  have hprob_U := claim_20_universalSampler_prob hrKt_m
  have h2m1_le : (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)) ≤
      (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) * (2 / 3) := by
    have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / (m : ℝ) := by
      rw [one_div]; exact inv_anti₀ hm_rpos hm_pow
    have heq : (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)) =
        ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) * (1 / 2) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        show 2 * m + 1 = m + m + 1 by ring, pow_succ, pow_add]
      field_simp [h2m_pos.ne']
    rw [heq]
    have h2neg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    have h1 : ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ (-(m : ℤ)) ≤
        (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) := mul_le_mul_of_nonneg_right hinv h2neg
    have hnn : (0 : ℝ) ≤ (1 / (m : ℝ)) * (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    linarith
  have hcod := univSamp_coding_spec m x ((2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℤ)))
    (by positivity) (h2m1_le.trans hprob_U)
  rw [codingProbExp_two_pow_neg (2 * m + 1) (by omega)] at hcod
  have hB_le : codingConst₀ *
      (2 * m + 1 + Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) + Nat.clog 2 (m + 1) + 1) +
      codingConst₁ * univSampCode.length + codingConst₂ ≤ rKtSearchFactor * (k + 1) := by
    have hclog_T : Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) ≤
        Nat.clog 2 (univSampC + 1) + univSampD * m + 1 := by
      have hle : univSampC * 2 ^ (univSampD * m) + 1 ≤
          2 ^ (Nat.clog 2 (univSampC + 1) + univSampD * m + 1) := by
        have hC : univSampC + 1 ≤ 2 ^ Nat.clog 2 (univSampC + 1) := Nat.le_pow_clog (by omega) _
        have h2p : 1 ≤ 2 ^ (univSampD * m) := Nat.one_le_two_pow
        calc univSampC * 2 ^ (univSampD * m) + 1 ≤ (univSampC + 1) * 2 ^ (univSampD * m) := by
              nlinarith
          _ ≤ 2 ^ Nat.clog 2 (univSampC + 1) * 2 ^ (univSampD * m) :=
              Nat.mul_le_mul_right _ hC
          _ = 2 ^ (Nat.clog 2 (univSampC + 1) + univSampD * m) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (Nat.clog 2 (univSampC + 1) + univSampD * m + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.clog_le_of_le_pow hle
    have hclog_m : Nat.clog 2 (m + 1) ≤ m :=
      Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := m); omega)
    have hsum : 2 * m + 1 + Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) +
        Nat.clog 2 (m + 1) + 1 ≤ (univSampD + Nat.clog 2 (univSampC + 1) + 10) * (k + 1) := by
      have : (univSampD + Nat.clog 2 (univSampC + 1) + 10) * (k + 1) =
          univSampD * (k + 1) + Nat.clog 2 (univSampC + 1) * (k + 1) + 10 * (k + 1) := by ring
      have hDm : univSampD * m ≤ univSampD * (k + 1) := Nat.mul_le_mul_left _ hm_le_k1
      have hCm : Nat.clog 2 (univSampC + 1) ≤ Nat.clog 2 (univSampC + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hmul := Nat.mul_le_mul_left codingConst₀ hsum
    have hfac : rKtSearchFactor * (k + 1) =
        codingConst₀ * ((univSampD + Nat.clog 2 (univSampC + 1) + 10) * (k + 1)) +
        (codingConst₁ * univSampCode.length + codingConst₂ + 10) * (k + 1) := by
      unfold rKtSearchFactor; ring
    have hconst : codingConst₁ * univSampCode.length + codingConst₂ ≤
        (codingConst₁ * univSampCode.length + codingConst₂ + 10) * (k + 1) := by
      have : codingConst₁ * univSampCode.length + codingConst₂ + 10 ≤
          (codingConst₁ * univSampCode.length + codingConst₂ + 10) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hsub :
      { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤
          codingConst₀ * (2 * m + 1 + Nat.clog 2 (univSampC * 2 ^ (univSampD * m) + 1) +
            Nat.clog 2 (m + 1) + 1) + codingConst₁ * univSampCode.length + codingConst₂ } ⊆
      { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ rKtSearchFactor * (k + 1) } :=
    fun _ ⟨t, hr, hc⟩ => ⟨t, hr, hc.trans hB_le⟩
  have hmono :=
    (ProbComp.eval (codingEncoder (((univSampCode, m), 2 * m + 1), x))).toOuterMeasure.mono hsub
  have hreal := ENNReal.toReal_mono (pmf_outerMeasure_ne_top _ _) hmono
  exact hcod.trans hreal

/-- **Theorem 2(i) (Instance-based search-to-decision reduction for `rKt`, `(x, k)` form)**:
there is a randomized polynomial-time algorithm that, given `x` and any `k ≥ rKt(x)`, outputs with
probability at least `99 / 100` a valid `rKt` representation of `x` of complexity `O(k)`. -/
theorem theorem_2_i_rKt_search_to_decision :
    ∃ (C : ℕ) (Alg : List Bool × ℕ → ProbComp (List Bool)),
      IsPPTOn (encPair encBits encNat) encBits Alg ∧
      ∀ (x : List Bool) (k : ℕ), rKt x ≤ k →
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (Alg (x, k))).toOuterMeasure
            { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ C * (k + 1) }).toReal :=
  ⟨rKtSearchFactor, rKtSearchAlg, isPPTOn_rKtSearchAlg, fun _ _ hk => rKtSearchAlg_prob_ge hk⟩

/-- Logging oracle handler answering any query `((), q)` with `encNat (O q)` while recording the
list of all queries made. -/
@[expose] noncomputable def natOracleLogHandler (O : List Bool → ℕ) :
    Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
  fun (_, q) log => PMF.pure (encNat (O q), log ++ [q])

/-- Evaluation rule for `natOracleLogHandler`. -/
theorem natOracleLogHandler_apply (O : List Bool → ℕ) (q : List Bool) (log : List (List Bool)) :
    natOracleLogHandler O ((), q) log = PMF.pure (encNat (O q), log ++ [q]) := rfl

/-- Single-query oracle PPT search-to-decision algorithm for `rKt` (Theorem 23): queries `O` once
on `q = x`, reads up to `Nat.clog 2 (C_approx + 1) + rKtLinearBound |x| + 10` bits of the binary
answer, and runs `rKtSearchAlg (x, C_approx * k_tilde)`. -/
noncomputable def rKtOracleSearchAlg (C_approx : ℕ) (x : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let reply ← List.take (Nat.clog 2 (C_approx + 1) + rKtLinearBound x.length + 10) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)
  ProbOracleComp.sample (rKtSearchAlg (x, C_approx * Decoder.nat.decode reply))

theorem isOraclePPTOn_rKtOracleSearchAlg (C_approx : ℕ) :
    IsOraclePPTOn (Operation := Unit) encBits encBits (rKtOracleSearchAlg C_approx) := by
  have hlim : ComputableInPolyTime
      (fun x : List Bool => Nat.clog 2 (C_approx + 1) + rKtLinearBound x.length + 10)
      encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (Nat.clog 2 (C_approx + 1)))
        (computableInPolyTime_rKtLinearBound.comp Decoder.unary.computableInPolyTime))
      (ComputableInPolyTime.const 10)
  have hq : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x : List Bool =>
        List.take (Nat.clog 2 (C_approx + 1) + rKtLinearBound x.length + 10) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)) :=
    IsOraclePPTOn.query_take () ComputableInPolyTime.id' hlim
  have hcont_prep : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, C_approx * Decoder.nat.decode p.2))
      (encPair encBits encBits) (encPair encBits encNat) :=
    (ComputableInPolyTime.fst encBits encBits).prod
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const (encOut := encNat) C_approx).prod
          (Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits))))
  have hcont : IsOraclePPTOn (Operation := Unit) (encPair encBits encBits) encBits
      (fun p => ProbOracleComp.sample (rKtSearchAlg (p.1, C_approx * Decoder.nat.decode p.2))) :=
    (isPPTOn_rKtSearchAlg.preprocess hcont_prep).isOraclePPTOn
  exact hq.bind_with hcont

/-- **Theorem 23 (Instance-based search-to-decision reduction for `rKt`)**:
for every function `O : {0, 1}^* → ℕ` linearly approximating `rKt`, there is a randomized
polynomial-time oracle algorithm `Alg` (`IsOraclePPTOn`) that on any input `x`:
1. Makes a **single** query `q = x` to `O` (every supported trace logs query list `[x]`);
2. Outputs with probability at least `99 / 100` a valid `rKt` representation of `x` of complexity
   `O(rKt(x))`. -/
theorem theorem_23_rKt_search_to_decision {O : List Bool → ℕ}
    (hO : LinearlyApproximatesRKt O) :
    ∃ (K : ℕ) (Alg : List Bool → WordOracleComp Unit (List Bool)),
      IsOraclePPTOn (Operation := Unit) encBits encBits Alg ∧
      ∀ x : List Bool,
        (∀ p log, (p, log) ∈ (ProbOracleComp.runWith (natOracleLogHandler O) (Alg x) []).support →
          log = [x]) ∧
        (99 / 100 : ℝ) ≤
          (((ProbOracleComp.runWith (natOracleLogHandler O) (Alg x) []).map Prod.fst).toOuterMeasure
            { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ K * (rKt x + 1) }).toReal := by
  obtain ⟨C, hC_pos, happrox⟩ := hO
  refine ⟨rKtSearchFactor * (C * C + 1), rKtOracleSearchAlg C,
    isOraclePPTOn_rKtOracleSearchAlg C, fun x => ?_⟩
  obtain ⟨hlow, hhigh⟩ := happrox x
  have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hOx_le : O x ≤ C * rKt x := by
    have : (O x : ℝ) ≤ ((C * rKt x : ℕ) : ℝ) := by push_cast; exact hhigh
    exact_mod_cast this
  have hrKt_le_COx : rKt x ≤ C * O x := by
    have h1 := (div_le_iff₀ hC_real).mp hlow
    have : (rKt x : ℝ) ≤ ((C * O x : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlen_Ox : (encNat (O x)).length ≤ Nat.clog 2 (C + 1) + rKtLinearBound x.length + 10 := by
    have hbd_le : O x < 2 ^ (Nat.clog 2 (C + 1) + rKtLinearBound x.length + 10) := by
      have h1 : O x ≤ C * rKtLinearBound x.length :=
        hOx_le.trans (Nat.mul_le_mul_left C (rKt_le_linearBound x))
      have hC_pow : C < 2 ^ Nat.clog 2 (C + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self C) (Nat.le_pow_clog (by omega) (C + 1))
      have hB_pow : rKtLinearBound x.length < 2 ^ rKtLinearBound x.length := Nat.lt_two_pow_self
      have hmul : C * rKtLinearBound x.length <
          2 ^ Nat.clog 2 (C + 1) * 2 ^ rKtLinearBound x.length :=
        Nat.mul_lt_mul_of_lt_of_le' hC_pow hB_pow.le (by unfold rKtLinearBound; nlinarith)
      rw [← pow_add] at hmul
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by omega)))
    exact length_encNat_le_of_lt_two_pow hbd_le
  have htake_Ox : (encNat (O x)).take (Nat.clog 2 (C + 1) + rKtLinearBound x.length + 10) =
      encNat (O x) := List.take_of_length_le hlen_Ox
  have hrun_eq : ProbOracleComp.runWith (natOracleLogHandler O) (rKtOracleSearchAlg C x) [] =
      (ProbComp.eval (rKtSearchAlg (x, C * O x))).map (fun p => (p, [x])) := by
    unfold rKtOracleSearchAlg
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, natOracleLogHandler, List.nil_append, PMF.map,
      PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq, htake_Ox,
      Decoder.nat.decode_enc, ProbOracleComp.runWith_sample]
  refine ⟨fun p log hmem => ?_, ?_⟩
  · rw [hrun_eq] at hmem
    obtain ⟨p', _, hp'⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact (Prod.mk.inj hp').2.symm
  · have hfst : (ProbOracleComp.runWith (natOracleLogHandler O) (rKtOracleSearchAlg C x) []).map
        Prod.fst = ProbComp.eval (rKtSearchAlg (x, C * O x)) := by
      rw [hrun_eq, PMF.map_comp]
      change (ProbComp.eval (rKtSearchAlg (x, C * O x))).map id = _
      exact PMF.map_id _
    rw [hfst]
    have hbase := rKtSearchAlg_prob_ge hrKt_le_COx
    have hcost_le : rKtSearchFactor * (C * O x + 1) ≤
        rKtSearchFactor * (C * C + 1) * (rKt x + 1) := by
      have h1 : C * O x + 1 ≤ (C * C + 1) * (rKt x + 1) := by
        have h2 : C * O x ≤ C * (C * rKt x) := Nat.mul_le_mul_left C hOx_le
        have h3 : (C * C + 1) * (rKt x + 1) = C * (C * rKt x) + C * C + rKt x + 1 := by ring
        omega
      calc rKtSearchFactor * (C * O x + 1)
          ≤ rKtSearchFactor * ((C * C + 1) * (rKt x + 1)) := Nat.mul_le_mul_left _ h1
        _ = rKtSearchFactor * (C * C + 1) * (rKt x + 1) := by ring
    have hsub :
        { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ rKtSearchFactor * (C * O x + 1) } ⊆
        { p | ∃ t, IsRKtRepr x p t ∧
          rKtCost p t ≤ rKtSearchFactor * (C * C + 1) * (rKt x + 1) } :=
      fun _ ⟨t, hr, hc⟩ => ⟨t, hr, hc.trans hcost_le⟩
    have hmono := (ProbComp.eval (rKtSearchAlg (x, C * O x))).toOuterMeasure.mono hsub
    exact hbase.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top _ _) hmono)

/-! ### Section 4.3: Advice Generation (Theorem 25) and Short Lists (Corollaries 3 & 26) -/

/-- Advice string `α(x)` encoding `β = ⌈log₂ (rKt(x) + 1)⌉` in binary
(length `≤ log log |x| + O(1)`). -/
noncomputable def rKtAdvice (x : List Bool) : List Bool :=
  encNat (Nat.clog 2 (rKt x + 1))

/-- Advice length bound `|α(x)| ≤ ⌈log₂ (⌈log₂ (|x| + 1)⌉ + 1)⌉ + O(1)`. -/
theorem length_rKtAdvice_le :
    ∃ C_adv : ℕ, ∀ x : List Bool,
      (rKtAdvice x).length ≤ Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) + C_adv := by
  let γ := 2 * echoRCode.length + 10
  refine ⟨Nat.clog 2 (Nat.clog 2 (γ + 1) + 4) + 4, fun x => ?_⟩
  have h1 : rKt x + 1 ≤ (γ + 1) * (x.length + 1) := by
    have := rKt_le_linearBound x
    unfold rKtLinearBound at this
    dsimp only [γ]; nlinarith
  have h2 : Nat.clog 2 (rKt x + 1) ≤ Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1) := by
    refine Nat.clog_le_of_le_pow ?_
    calc rKt x + 1 ≤ (γ + 1) * (x.length + 1) := h1
      _ ≤ 2 ^ Nat.clog 2 (γ + 1) * 2 ^ Nat.clog 2 (x.length + 1) :=
          Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) (Nat.le_pow_clog (by omega) _)
      _ = 2 ^ (Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1)) := (pow_add 2 _ _).symm
  have hlt : Nat.clog 2 (rKt x + 1) <
      2 ^ (Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) +
        Nat.clog 2 (Nat.clog 2 (γ + 1) + 4) + 4) := by
    have hA : Nat.clog 2 (x.length + 1) + 1 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) :=
      Nat.le_pow_clog (by omega) _
    have hB : Nat.clog 2 (γ + 1) + 4 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (γ + 1) + 4) :=
      Nat.le_pow_clog (by omega) _
    have hposA : 1 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) := Nat.one_le_two_pow
    have hposB : 1 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (γ + 1) + 4) := Nat.one_le_two_pow
    have hmul : (Nat.clog 2 (x.length + 1) + 1) * (Nat.clog 2 (γ + 1) + 4) ≤
        2 ^ (Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) + Nat.clog 2 (Nat.clog 2 (γ + 1) + 4)) := by
      rw [pow_add]; exact Nat.mul_le_mul hA hB
    have hsum : Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1) <
        (Nat.clog 2 (x.length + 1) + 1) * (Nat.clog 2 (γ + 1) + 4) := by nlinarith
    have hpow : 2 ^ (Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) +
          Nat.clog 2 (Nat.clog 2 (γ + 1) + 4)) ≤
        2 ^ (Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) +
          Nat.clog 2 (Nat.clog 2 (γ + 1) + 4) + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  unfold rKtAdvice
  exact length_encNat_le_of_lt_two_pow hlt

/-- Randomized polynomial-time algorithm `E(x, α)` for Theorem 25. -/
noncomputable def rKtAdviceAlg (inp : List Bool × List Bool) : ProbComp (List Bool) :=
  let x := inp.1
  let β_max := Nat.clog 2 (rKtLinearBound x.length + 1)
  let β := min β_max (Decoder.nat.decode inp.2)
  rKtSearchAlg (x, 2 ^ β)

theorem isPPTOn_rKtAdviceAlg :
    IsPPTOn (encPair encBits encBits) encBits rKtAdviceAlg := by
  have hx := ComputableInPolyTime.fst encBits encBits
  have hα := ComputableInPolyTime.snd encBits encBits
  have hbd1 : ComputableInPolyTime (fun p : List Bool × List Bool => rKtLinearBound p.1.length + 1)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.unary_add'
      (computableInPolyTime_rKtLinearBound.comp (Decoder.unary.computableInPolyTime.comp hx))
      (ComputableInPolyTime.const 1)
  have hβmax : ComputableInPolyTime
      (fun p : List Bool × List Bool => Nat.clog 2 (rKtLinearBound p.1.length + 1))
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.unary_clog_const 2).comp hbd1
  have hβ := ComputableInPolyTime.binary_min_unary' hβmax (Decoder.nat.computableInPolyTime.comp hα)
  have h2β := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const (encOut := encNat) 2) hβ
  exact isPPTOn_rKtSearchAlg.preprocess (hx.prod h2β)

/-- **Theorem 25 (Efficient generation of `rKt` descriptions)**:
there is a randomized polynomial-time algorithm `E(x, α)` and constants `C_adv, K` such that for
every string `x`, there is an advice string `α = α(x)` of length at most
`⌈log₂ (⌈log₂ (|x| + 1)⌉ + 1)⌉ + C_adv` such that `E(x, α)` outputs with probability at least
`99 / 100` a valid `rKt` description of `x` of complexity at most `K · (rKt(x) + 1)`. -/
theorem theorem_25_efficient_rKt_generation :
    ∃ (C_adv K : ℕ) (E : List Bool × List Bool → ProbComp (List Bool)),
      IsPPTOn (encPair encBits encBits) encBits E ∧
      ∀ x : List Bool, ∃ α : List Bool,
        α.length ≤ Nat.clog 2 (Nat.clog 2 (x.length + 1) + 1) + C_adv ∧
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (E (x, α))).toOuterMeasure
            { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ K * (rKt x + 1) }).toReal := by
  obtain ⟨C_adv, hC_adv⟩ := length_rKtAdvice_le
  refine ⟨C_adv, 2 * rKtSearchFactor, rKtAdviceAlg, isPPTOn_rKtAdviceAlg, fun x => ?_⟩
  refine ⟨rKtAdvice x, hC_adv x, ?_⟩
  set β := Nat.clog 2 (rKt x + 1)
  have hβ_le : β ≤ Nat.clog 2 (rKtLinearBound x.length + 1) :=
    Nat.clog_mono_right 2 (Nat.add_le_add_right (rKt_le_linearBound x) 1)
  have halg_eq : rKtAdviceAlg (x, rKtAdvice x) = rKtSearchAlg (x, 2 ^ β) := by
    unfold rKtAdviceAlg rKtAdvice
    dsimp only
    rw [Decoder.nat.decode_enc, Nat.min_eq_right hβ_le]
  rw [halg_eq]
  have hrKt_le : rKt x ≤ 2 ^ β :=
    (Nat.le_succ (rKt x)).trans (Nat.le_pow_clog (by omega) (rKt x + 1))
  have hbase := rKtSearchAlg_prob_ge hrKt_le
  have hcost_le : rKtSearchFactor * (2 ^ β + 1) ≤ 2 * rKtSearchFactor * (rKt x + 1) := by
    rcases Nat.eq_zero_or_pos (rKt x) with h0 | hpos
    · have hβ0 : β = 0 := by dsimp only [β]; rw [h0]; simp
      rw [hβ0, h0]; norm_num; omega
    · have hβpos : 1 ≤ β := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
      have hprev : 2 ^ (β - 1) < rKt x + 1 :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega : β - 1 < β)
      have hpow : 2 ^ β = 2 * 2 ^ (β - 1) := by
        conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_succ, mul_comm]
      have hle2 : 2 ^ β + 1 ≤ 2 * (rKt x + 1) := by omega
      calc rKtSearchFactor * (2 ^ β + 1)
          ≤ rKtSearchFactor * (2 * (rKt x + 1)) := Nat.mul_le_mul_left _ hle2
        _ = 2 * rKtSearchFactor * (rKt x + 1) := by ring
  have hsub :
      { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ rKtSearchFactor * (2 ^ β + 1) } ⊆
      { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ 2 * rKtSearchFactor * (rKt x + 1) } :=
    fun _ ⟨t, hr, hc⟩ => ⟨t, hr, hc.trans hcost_le⟩
  have hmono := (ProbComp.eval (rKtSearchAlg (x, 2 ^ β))).toOuterMeasure.mono hsub
  exact hbase.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top _ _) hmono)

private lemma isoSeedLenPow2_mono (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    isoSeedLenPow2 n ℓ₁ ≤ isoSeedLenPow2 n ℓ₂ := by
  rw [isoSeedLenPow2_eq, isoSeedLenPow2_eq]
  exact isoSeedLen_mono n (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega) h))

/-- Number of candidate encodings `d(n) = ⌈log₂ (rKtLinearBound n + 1)⌉ + 1 = log n + O(1)`. -/
noncomputable def rKtShortListCount (n : ℕ) : ℕ :=
  Nat.clog 2 (rKtLinearBound n + 1) + 1

/-- Deterministic assembly of the `log n + O(1)` short list from `x` and a shared seed `u`. -/
noncomputable def rKtShortListDet (p : List Bool × List Bool) : List (List Bool) :=
  let x := p.1
  let u := p.2
  (List.range (rKtShortListCount x.length)).map fun β =>
    let m := max 1 (min (rKtLinearBound x.length) (2 ^ β))
    let s := isoSeedLenPow2 x.length (2 * m + 1)
    codingEncoderDet ((((univSampCode, m), 2 * m + 1), x), u.take s)

/-- **Short-list generator** for Corollaries 3 & 26: samples one seed of length
`isoSeedLenPow2 |x| (2 * rKtLinearBound |x| + 1)` and slices prefixes for each `β < d(|x|)`. -/
noncomputable def rKtShortListAlg (x : List Bool) : ProbComp (List (List Bool)) :=
  (fun u => rKtShortListDet (x, u)) <$>
    BitString.sampleList (isoSeedLenPow2 x.length (2 * rKtLinearBound x.length + 1))

theorem isPPTOn_rKtShortListAlg :
    IsPPTOn encBits (encList encBits) rKtShortListAlg := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    Decoder.unary.computableInPolyTime
  have hbd := computableInPolyTime_rKtLinearBound.comp hlen
  have h2bd1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hbd))
    (ComputableInPolyTime.const 1)
  have hcount : ComputableInPolyTime
      (fun x : List Bool => isoSeedLenPow2 x.length (2 * rKtLinearBound x.length + 1))
      encBits encUnary :=
    computableInPolyTime_isoSeedLenPow2.comp (hlen.prod h2bd1)
  have hdet : ComputableInPolyTime rKtShortListDet (encPair encBits encBits) (encList encBits) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hu := ComputableInPolyTime.snd encBits encBits
    have hbd1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => rKtLinearBound p.1.length + 1)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_add'
        (computableInPolyTime_rKtLinearBound.comp (Decoder.unary.computableInPolyTime.comp hx))
        (ComputableInPolyTime.const 1)
    have hd : ComputableInPolyTime (fun p : List Bool × List Bool => rKtShortListCount p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_clog_const 2).comp hbd1)
        (ComputableInPolyTime.const 1)
    have hrange : ComputableInPolyTime
        (fun p : List Bool × List Bool => List.range (rKtShortListCount p.1.length))
        (encPair encBits encBits) (encList encUnary) :=
      ComputableInPolyTime.unary_range' hd
    have hbody : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          let m := max 1 (min (rKtLinearBound q.1.1.length) (2 ^ q.2))
          let s := isoSeedLenPow2 q.1.1.length (2 * m + 1)
          codingEncoderDet ((((univSampCode, m), 2 * m + 1), q.1.1), q.1.2.take s))
        (encPair (encPair encBits encBits) encUnary) encBits := by
      let encQ := encPair (encPair encBits encBits) encUnary
      have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
      have hβ := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      have hqx := (ComputableInPolyTime.fst encBits encBits).comp hq1
      have hqu := (ComputableInPolyTime.snd encBits encBits).comp hq1
      have hqlen := Decoder.unary.computableInPolyTime.comp hqx
      have hqbd := computableInPolyTime_rKtLinearBound.comp hqlen
      have h2β := ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.const (encOut := encNat) 2) hβ
      have hmin := ComputableInPolyTime.binary_min_unary' hqbd h2β
      have hm_u := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1) hmin
      have hm_bin := computableInPolyTime_unaryToBinary.comp hm_u
      have h2m1 := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hm_u))
        (ComputableInPolyTime.const 1)
      have hs := computableInPolyTime_isoSeedLenPow2.comp (hqlen.prod h2m1)
      have hus := ComputableInPolyTime.bitsTakeWithInput hqu hs
      have hℓ_bin := computableInPolyTime_unaryToBinary.comp h2m1
      have hn_bin := computableInPolyTime_unaryToBinary.comp hqlen
      have hcirc := computableInPolyTime_isolationCircuitCode.comp (hqlen.prod hus)
      have hh := computableInPolyTime_evalCircuitOutputs hcirc hqx
      have hpar : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
          let m := max 1 (min (rKtLinearBound q.1.1.length) (2 ^ q.2))
          let s := isoSeedLenPow2 q.1.1.length (2 * m + 1)
          encCodingParams
            ((((univSampCode, m), (2 * m + 1, q.1.1.length)),
              (q.1.2.take s, evalCircuitOutputs (isolationCircuitCode q.1.1.length (q.1.2.take s))
                q.1.1)))) encQ encBits :=
        ((((ComputableInPolyTime.const univSampCode).prod hm_bin).prod
          (hℓ_bin.prod hn_bin)).prod (hus.prod hh)).of_enc_eq fun _ => rfl
      have htagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hpar
      exact (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.const (frame (eDesc codingDecoderDesc))) htagged).of_enc_eq
        fun q => by
          dsimp only [encBits_apply]
          rw [codingEncoderDet_eq, codingProgram_eq]
    exact ComputableInPolyTime.mapWithInput hrange hbody
  exact IsPPTOn.of_seeded hcount hdet

/-- **Corollary 26 (Time-bounded short lists with short programs in short time)**:
there exist constants `C_list, K` and a randomized polynomial-time algorithm `L` such that on every
input string `x`, `L(x)` always outputs a list of at most `⌈log₂ (|x| + 1)⌉ + C_list` strings,
and with probability at least `99 / 100` this list contains a valid `rKt` encoding of `x` of
complexity at most `K · (rKt(x) + 1)`. -/
theorem corollary_26_short_lists :
    ∃ (C_list K : ℕ) (L : List Bool → ProbComp (List (List Bool))),
      IsPPTOn encBits (encList encBits) L ∧
      ∀ x : List Bool,
        (∀ ws ∈ (ProbComp.eval (L x)).support, ws.length ≤ Nat.clog 2 (x.length + 1) + C_list) ∧
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (L x)).toOuterMeasure
            { ws | ∃ p ∈ ws, ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ K * (rKt x + 1) }).toReal := by
  let γ := 2 * echoRCode.length + 10
  refine ⟨Nat.clog 2 (γ + 1) + 2, 2 * rKtSearchFactor, rKtShortListAlg, isPPTOn_rKtShortListAlg,
    fun x => ?_⟩
  have hcount_le : rKtShortListCount x.length ≤
      Nat.clog 2 (x.length + 1) + Nat.clog 2 (γ + 1) + 2 := by
    have h1 : rKtLinearBound x.length + 1 ≤ (γ + 1) * (x.length + 1) := by
      unfold rKtLinearBound; dsimp only [γ]; nlinarith
    have h2 : Nat.clog 2 (rKtLinearBound x.length + 1) ≤
        Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1) := by
      refine Nat.clog_le_of_le_pow ?_
      calc rKtLinearBound x.length + 1 ≤ (γ + 1) * (x.length + 1) := h1
        _ ≤ 2 ^ Nat.clog 2 (γ + 1) * 2 ^ Nat.clog 2 (x.length + 1) :=
            Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) (Nat.le_pow_clog (by omega) _)
        _ = 2 ^ (Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1)) := (pow_add 2 _ _).symm
    unfold rKtShortListCount; omega
  refine ⟨fun ws hws => ?_, ?_⟩
  · rw [rKtShortListAlg, ProbComp.eval_map, BitString.eval_sampleList] at hws
    obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hws
    simp only [rKtShortListDet, List.length_map, List.length_range]
    omega
  · set β₀ := Nat.clog 2 (rKt x + 1)
    have hβ₀_lt : β₀ < rKtShortListCount x.length := by
      unfold rKtShortListCount
      have := Nat.clog_mono_right 2 (Nat.add_le_add_right (rKt_le_linearBound x) 1)
      omega
    set m₀ := max 1 (min (rKtLinearBound x.length) (2 ^ β₀))
    have hm₀_le : m₀ ≤ rKtLinearBound x.length := by
      have h1 : 1 ≤ rKtLinearBound x.length := by unfold rKtLinearBound; nlinarith
      exact max_le h1 (min_le_left _ _)
    have hs_le : isoSeedLenPow2 x.length (2 * m₀ + 1) ≤
        isoSeedLenPow2 x.length (2 * rKtLinearBound x.length + 1) :=
      isoSeedLenPow2_mono x.length (by omega)
    have hrKt_le : rKt x ≤ 2 ^ β₀ :=
      (Nat.le_succ (rKt x)).trans (Nat.le_pow_clog (by omega) (rKt x + 1))
    have hbase := rKtSearchAlg_prob_ge hrKt_le
    have hcost_le : rKtSearchFactor * (2 ^ β₀ + 1) ≤ 2 * rKtSearchFactor * (rKt x + 1) := by
      rcases Nat.eq_zero_or_pos (rKt x) with h0 | hpos
      · have hβ0 : β₀ = 0 := by dsimp only [β₀]; rw [h0]; simp
        rw [hβ0, h0]; norm_num; omega
      · have hβpos : 1 ≤ β₀ := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
        have hprev : 2 ^ (β₀ - 1) < rKt x + 1 :=
          (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega : β₀ - 1 < β₀)
        have hpow : 2 ^ β₀ = 2 * 2 ^ (β₀ - 1) := by
          conv_lhs => rw [show β₀ = (β₀ - 1) + 1 by omega, pow_succ, mul_comm]
        have hle2 : 2 ^ β₀ + 1 ≤ 2 * (rKt x + 1) := by omega
        calc rKtSearchFactor * (2 ^ β₀ + 1)
            ≤ rKtSearchFactor * (2 * (rKt x + 1)) := Nat.mul_le_mul_left _ hle2
          _ = 2 * rKtSearchFactor * (rKt x + 1) := by ring
    set s₀ := isoSeedLenPow2 x.length (2 * m₀ + 1)
    set GoodP : Set (List Bool) :=
      { p | ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ rKtSearchFactor * (2 ^ β₀ + 1) }
    set GoodList : Set (List (List Bool)) :=
      { ws | ∃ p ∈ ws, ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ 2 * rKtSearchFactor * (rKt x + 1) }
    have heval_search : ProbComp.eval (rKtSearchAlg (x, 2 ^ β₀)) =
        (BitString.uniformList s₀).map
          (fun u => codingEncoderDet ((((univSampCode, m₀), 2 * m₀ + 1), x), u)) := by
      unfold rKtSearchAlg
      exact eval_codingEncoder _
    have hle_enn : (ProbComp.eval (rKtSearchAlg (x, 2 ^ β₀))).toOuterMeasure GoodP ≤
        (ProbComp.eval (rKtShortListAlg x)).toOuterMeasure GoodList := by
      rw [heval_search, rKtShortListAlg, ProbComp.eval_map, BitString.eval_sampleList,
        ← BitString.uniformList_take hs_le, PMF.map_comp]
      classical
      have hmap : ∀ {α β : Type} (μ : PMF α) (f : α → β) (S : Set β),
          (μ.map f).toOuterMeasure S = ∑' a, if f a ∈ S then μ a else 0 := by
        intro α β μ f S
        rw [PMF.toOuterMeasure_apply]
        have hstep : ∀ b, Set.indicator S (fun z => (μ.map f) z) b =
            ∑' a, if b = f a ∧ b ∈ S then μ a else 0 := by
          intro b
          by_cases hb : b ∈ S
          · rw [Set.indicator_of_mem hb, PMF.map_apply]
            refine tsum_congr fun a => ?_
            by_cases heq : b = f a
            · rw [ite_eq_left heq, ite_eq_left ⟨heq, hb⟩]
            · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.1)]
          · rw [Set.indicator_of_notMem hb]
            symm
            exact tsum_eq_zero_iff.mpr fun a => ite_eq_right (fun h => hb h.2)
        change (∑' b, Set.indicator S (fun z => (μ.map f) z) b) = _
        simp_rw [hstep]
        rw [tsum_comm]
        refine tsum_congr fun a => ?_
        by_cases ha : f a ∈ S
        · rw [ite_eq_left ha, tsum_eq_single (f a)]
          · rw [ite_eq_left ⟨rfl, ha⟩]
          · intro b hne; rw [ite_eq_right (fun h => hne h.1)]
        · rw [ite_eq_right ha]
          refine tsum_eq_zero_iff.mpr fun b => ?_
          by_cases heq : b = f a
          · subst heq; rw [ite_eq_right (fun h => ha h.2)]
          · rw [ite_eq_right (fun h => heq h.1)]
      rw [hmap, hmap]
      refine tsum_le_tsum fun u => ?_
      by_cases hu : ((fun u' => codingEncoderDet ((((univSampCode, m₀), 2 * m₀ + 1), x), u')) ∘
          List.take s₀) u ∈ GoodP
      · rw [ite_eq_left hu]
        obtain ⟨t, hrepr, hcost⟩ := hu
        have hmem : codingEncoderDet ((((univSampCode, m₀), 2 * m₀ + 1), x), u.take s₀) ∈
            rKtShortListDet (x, u) := by
          unfold rKtShortListDet
          exact List.mem_map.mpr ⟨β₀, List.mem_range.mpr hβ₀_lt, rfl⟩
        have hgood : rKtShortListDet (x, u) ∈ GoodList :=
          ⟨_, hmem, t, hrepr, hcost.trans hcost_le⟩
        rw [ite_eq_left hgood]
      · rw [ite_eq_right hu]; exact bot_le
    exact hbase.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top _ _) hle_enn)

/-- **Corollary 3 (Introduction statement — Effective short lists with short programs in short
time)**: proved by Corollary 26. -/
theorem corollary_3_short_lists :
    ∃ (C_list K : ℕ) (L : List Bool → ProbComp (List (List Bool))),
      IsPPTOn encBits (encList encBits) L ∧
      ∀ x : List Bool,
        (∀ ws ∈ (ProbComp.eval (L x)).support, ws.length ≤ Nat.clog 2 (x.length + 1) + C_list) ∧
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (L x)).toOuterMeasure
            { ws | ∃ p ∈ ws, ∃ t, IsRKtRepr x p t ∧ rKtCost p t ≤ K * (rKt x + 1) }).toReal :=
  corollary_26_short_lists

end Papers.lipics_icalp_2021_94
