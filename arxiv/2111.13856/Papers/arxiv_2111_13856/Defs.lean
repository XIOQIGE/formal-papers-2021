module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Definitions for Shor-Algorithm Quantum Benchmarks (`arXiv:2111.13856`)

This module defines the core mathematical quantities appearing across E. D. Davis,
*Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`):

## Main definitions

- `Papers.arxiv_2111_13856.minRegisterSize`: the smallest positive integer
  `𝔪_𝔮` satisfying `2 ^ 𝔪_𝔮 > 2 ^ 𝔮 * r ^ 2` (`eq:mqdef`).
- `Papers.arxiv_2111_13856.minIncrement`: the minimum register increment
  `𝔮_min = ⌈log₂ r⌉ - ⌊2 log₂ r⌋` ensuring `2 ^ 𝔪_𝔮 ≥ 2 r`.
- `Papers.arxiv_2111_13856.shorRegisterSize`: Shor's recommended input register size
  `m_Sh = ⌈2 log₂ N⌉`.
- `Papers.arxiv_2111_13856.superpositionSize`: the number of terms
  `m_k = 1 + ⌊(2 ^ m - 1 - k) / r⌋` in the period-finding superposition (`eq:superposition`).
- `Papers.arxiv_2111_13856.normSinc`: the normalized sinc function
  `sinc(x) = sin(π x) / (π x)` (with `normSinc 0 = 1`).
- `Papers.arxiv_2111_13856.sineIntegral`: the sine integral
  `Si(x) = ∫_0^x sin(t) / t dt` (DLMF 6.2.9).
- `Papers.arxiv_2111_13856.limitSuccessProbReal`, `Papers.arxiv_2111_13856.limitSuccessProb`:
  the asymptotic success probability `P_∞^(𝔮)` (`eq:Pq`).
- `Papers.arxiv_2111_13856.absLeastResidues`: the symmetric integer range
  `𝔅[x] = {-⌊x / 2⌋, …, ⌊x / 2⌋}` (`eq:BZi`).
- `Papers.arxiv_2111_13856.oddPart`: the odd part `r_o = ordCompl[2] r` (`main.tex:209`).
- `Papers.arxiv_2111_13856.sincSqSum`: the dominant large-`r` Riemann-sum approximation
  `P^(𝔮)(r_o) = r_o⁻¹ ∑_{j ∈ 𝔅[2^𝔮 r_o]} sinc²(j / r_o)` (`eq:domC`).
-/

public section

namespace Papers.arxiv_2111_13856

open Real Finset MeasureTheory intervalIntegral

/-- Integer-arithmetic predicate equivalent to `0 < m ∧ 2 ^ q * r ^ 2 < 2 ^ m`. -/
private def registerBoundHolds (r : ℕ) (q : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ if 0 ≤ q then 2 ^ q.toNat * r ^ 2 < 2 ^ m else r ^ 2 < 2 ^ (m + (-q).toNat)

private instance instDecidableRegisterBoundHolds (r : ℕ) (q : ℤ) (m : ℕ) :
    Decidable (registerBoundHolds r q m) := by
  unfold registerBoundHolds
  infer_instance

/-- Characterization of `registerBoundHolds` as a real inequality matching `eq:mqdef`. -/
private theorem registerBoundHolds_iff (r : ℕ) (q : ℤ) (m : ℕ) :
    registerBoundHolds r q m ↔ 0 < m ∧ (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := by
  unfold registerBoundHolds
  refine and_congr_right fun _ ↦ ?_
  split_ifs with hq
  · have hq' : (2 : ℝ) ^ q = (2 : ℝ) ^ q.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hq]
    rw [hq']
    exact_mod_cast Iff.rfl
  · have hneg : 0 ≤ -q := by omega
    have hq' : (2 : ℝ) ^ q = ((2 : ℝ) ^ (-q).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, inv_inv]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-q).toNat := by positivity
    rw [hq', inv_mul_lt_iff₀ hpos, ← pow_add, add_comm (-q).toNat m]
    exact_mod_cast Iff.rfl

/-- There always exists a positive integer `m` satisfying `eq:mqdef`. -/
private theorem exists_registerBoundHolds (r : ℕ) (q : ℤ) : ∃ m : ℕ, registerBoundHolds r q m := by
  refine ⟨max 1 (q.toNat + 2 * r + 1), ?_⟩
  unfold registerBoundHolds
  refine ⟨by omega, ?_⟩
  have hsq : r ^ 2 < 2 ^ (2 * r + 1) := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    calc
      r ^ 2 = r * r := sq r
      _ < 2 ^ r * 2 ^ r := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
      _ < 2 ^ (2 * r + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  split_ifs with hq
  · calc
      2 ^ q.toNat * r ^ 2 < 2 ^ q.toNat * 2 ^ (2 * r + 1) :=
        Nat.mul_lt_mul_of_pos_left hsq (by positivity)
      _ = 2 ^ (q.toNat + (2 * r + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ max 1 (q.toNat + 2 * r + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc
      r ^ 2 < 2 ^ (2 * r + 1) := hsq
      _ ≤ 2 ^ (max 1 (q.toNat + 2 * r + 1) + (-q).toNat) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The smallest positive integer `𝔪_𝔮` such that `2 ^ 𝔪_𝔮 > 2 ^ 𝔮 * r ^ 2` (`eq:mqdef`). -/
def minRegisterSize (r : ℕ) (q : ℤ) : ℕ :=
  Nat.find (exists_registerBoundHolds r q)

/-- `minRegisterSize r q` is strictly positive. -/
theorem minRegisterSize_pos (r : ℕ) (q : ℤ) : 0 < minRegisterSize r q :=
  (Nat.find_spec (exists_registerBoundHolds r q)).1

/-- Defining inequality `eq:mqdef`: `2 ^ q * r ^ 2 < 2 ^ minRegisterSize r q`. -/
theorem zpow_mul_sq_lt_pow_minRegisterSize (r : ℕ) (q : ℤ) :
    (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ minRegisterSize r q :=
  ((registerBoundHolds_iff r q _).mp (Nat.find_spec (exists_registerBoundHolds r q))).2

/-- Minimality of `minRegisterSize r q`: for `0 < m`, `minRegisterSize r q ≤ m` iff
`2 ^ q * r ^ 2 < 2 ^ m`. -/
theorem minRegisterSize_le_iff (r : ℕ) (q : ℤ) {m : ℕ} (hm : 0 < m) :
    minRegisterSize r q ≤ m ↔ (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := by
  constructor
  · intro hle
    exact (zpow_mul_sq_lt_pow_minRegisterSize r q).trans_le
      (pow_le_pow_right₀ (by norm_num) hle)
  · intro hlt
    exact Nat.find_min' (exists_registerBoundHolds r q)
      ((registerBoundHolds_iff r q m).mpr ⟨hm, hlt⟩)

/-- Exact characterization of `minRegisterSize r q = m`. -/
theorem minRegisterSize_eq_iff (r : ℕ) (q : ℤ) {m : ℕ} (hm : 0 < m) :
    minRegisterSize r q = m ↔
      (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m ∧
        (m = 1 ∨ (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ q * (r : ℝ) ^ 2) := by
  constructor
  · rintro rfl
    refine ⟨zpow_mul_sq_lt_pow_minRegisterSize r q, ?_⟩
    by_cases h1 : minRegisterSize r q = 1
    · exact Or.inl h1
    · right
      have hm' : 0 < minRegisterSize r q - 1 := by omega
      have hlt : minRegisterSize r q - 1 < minRegisterSize r q := by omega
      have hnot := Nat.find_min (exists_registerBoundHolds r q) hlt
      rw [registerBoundHolds_iff] at hnot
      push Not at hnot
      exact hnot hm'
  · rintro ⟨hlt, hmin⟩
    have hle : minRegisterSize r q ≤ m := (minRegisterSize_le_iff r q hm).mpr hlt
    rcases hmin with rfl | hprev
    · have hpos := minRegisterSize_pos r q
      omega
    · by_contra hne
      have hlt' : minRegisterSize r q ≤ m - 1 := by omega
      have h1 : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ (m - 1) :=
        (zpow_mul_sq_lt_pow_minRegisterSize r q).trans_le
          (pow_le_pow_right₀ (by norm_num) hlt')
      linarith

/-- Minimum increment `𝔮_min = ⌈log₂ r⌉ - ⌊2 log₂ r⌋` from Section 1 (`main.tex:80`). -/
noncomputable def minIncrement (r : ℕ) : ℤ :=
  ⌈Real.logb 2 (r : ℝ)⌉ - ⌊2 * Real.logb 2 (r : ℝ)⌋

/-- Explicit formula for `minIncrement r` (`main.tex:80`). -/
theorem minIncrement_eq (r : ℕ) :
    minIncrement r = ⌈Real.logb 2 (r : ℝ)⌉ - ⌊2 * Real.logb 2 (r : ℝ)⌋ := by
  rfl

/-- Shor's recommended input register size `m_Sh = ⌈2 log₂ N⌉` (`main.tex:760`). -/
noncomputable def shorRegisterSize (N : ℕ) : ℕ :=
  ⌈2 * Real.logb 2 (N : ℝ)⌉₊

/-- Explicit formula for `shorRegisterSize N` (`main.tex:760`). -/
theorem shorRegisterSize_eq (N : ℕ) :
    shorRegisterSize N = ⌈2 * Real.logb 2 (N : ℝ)⌉₊ := by
  rfl

/-- Exact integer formula `minRegisterSize r q = q + ⌊2 log₂ r⌋ + 1` whenever the RHS is
at least `1` (which holds in particular for all `q ≥ minIncrement r`). -/
theorem minRegisterSize_intCast_eq {r : ℕ} (hr : 1 ≤ r) {q : ℤ}
    (hq : 1 ≤ q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1) :
    (minRegisterSize r q : ℤ) = q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 := by
  set m : ℕ := (q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1).toNat with hm_def
  have hm_cast : (m : ℤ) = q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 := Int.toNat_of_nonneg (by omega)
  have hm_pos : 0 < m := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlog : Real.logb 2 ((2 : ℝ) ^ q * (r : ℝ) ^ 2) = q + 2 * Real.logb 2 (r : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_pow]
    push_cast
    ring
  have hlt_real : (q : ℝ) + 2 * Real.logb 2 (r : ℝ) < (m : ℝ) := by
    have hfl : 2 * Real.logb 2 (r : ℝ) < (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hm_r : (m : ℝ) = (q : ℝ) + (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) + 1 := by
      exact_mod_cast hm_cast
    linarith
  have hlt : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := by
    have h1 : (2 : ℝ) ^ q * (r : ℝ) ^ 2 = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ q * (r : ℝ) ^ 2) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    rw [h1, hlog, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_real
  have hprev : m = 1 ∨ (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ q * (r : ℝ) ^ 2 := by
    right
    have hm1_r : ((m - 1 : ℕ) : ℝ) = (q : ℝ) + (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) := by
      have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast this
      have hm_r : (m : ℝ) = (q : ℝ) + (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) + 1 := by
        exact_mod_cast hm_cast
      linarith
    have hle_real : ((m - 1 : ℕ) : ℝ) ≤ (q : ℝ) + 2 * Real.logb 2 (r : ℝ) := by
      rw [hm1_r]
      linarith [Int.floor_le (2 * Real.logb 2 (r : ℝ))]
    have h1 : (2 : ℝ) ^ q * (r : ℝ) ^ 2 = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ q * (r : ℝ) ^ 2) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    rw [h1, hlog, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_real
  have hmq : minRegisterSize r q = m := (minRegisterSize_eq_iff r q hm_pos).mpr ⟨hlt, hprev⟩
  rw [hmq, hm_cast]

/-- Exact characterization of the minimum increment `𝔮_min = ⌈log₂ r⌉ - ⌊2 log₂ r⌋` (`main.tex:80`):
for `r ≥ 2`, `2 ^ 𝔪_𝔮 ≥ 2 r` holds iff `𝔮 ≥ 𝔮_min`. -/
theorem two_mul_le_pow_minRegisterSize_iff {r : ℕ} (hr : 2 ≤ r) (q : ℤ) :
    2 * r ≤ 2 ^ minRegisterSize r q ↔ minIncrement r ≤ q := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hceil_pos : (1 : ℤ) ≤ ⌈Real.logb 2 (r : ℝ)⌉ := by
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
      have h1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (r : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1
    have : ((1 : ℤ) : ℝ) ≤ (⌈Real.logb 2 (r : ℝ)⌉ : ℝ) := by
      push_cast
      exact hlog1.trans (Int.le_ceil _)
    exact_mod_cast this
  have hstep : ∀ m : ℕ, 2 * r ≤ 2 ^ m ↔ 1 + ⌈Real.logb 2 (r : ℝ)⌉ ≤ (m : ℤ) := by
    intro m
    constructor
    · intro hle
      have hle_r : (2 : ℝ) * r ≤ (2 : ℝ) ^ m := by exact_mod_cast hle
      have hlog : Real.logb 2 ((2 : ℝ) * r) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hle_r
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      have hceil : ⌈Real.logb 2 (r : ℝ)⌉ ≤ (m : ℤ) - 1 := by
        rw [Int.ceil_le]
        push_cast
        linarith
      omega
    · intro hle
      have hle_r : 1 + Real.logb 2 (r : ℝ) ≤ (m : ℝ) := by
        have hc : Real.logb 2 (r : ℝ) ≤ (⌈Real.logb 2 (r : ℝ)⌉ : ℝ) := Int.le_ceil _
        have hm' : (1 : ℝ) + (⌈Real.logb 2 (r : ℝ)⌉ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        linarith
      have hpow : (2 : ℝ) * r ≤ (2 : ℝ) ^ m := by
        have h1 : (2 : ℝ) * r = (2 : ℝ) ^ (1 + Real.logb 2 (r : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one,
            Real.rpow_logb (by norm_num) (by norm_num) hr_pos]
        rw [h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_r
      exact_mod_cast hpow
  rw [hstep]
  constructor
  · intro hm
    by_contra hlt
    push Not at hlt
    unfold minIncrement at hlt
    have hq_le : q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 ≤ ⌈Real.logb 2 (r : ℝ)⌉ := by omega
    by_cases hpos : 1 ≤ q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1
    · rw [minRegisterSize_intCast_eq hr1 hpos] at hm
      omega
    · have hlt1 : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ 1 := by
        have hlog : Real.logb 2 ((2 : ℝ) ^ q * (r : ℝ) ^ 2) = q + 2 * Real.logb 2 (r : ℝ) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_pow]
          push_cast
          ring
        have h1 : (2 : ℝ) ^ q * (r : ℝ) ^ 2 =
            (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ q * (r : ℝ) ^ 2) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        have hexp : (q : ℝ) + 2 * Real.logb 2 (r : ℝ) < (1 : ℝ) := by
          have hfl : 2 * Real.logb 2 (r : ℝ) < (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) + 1 :=
            Int.lt_floor_add_one _
          have hle0 : (q : ℝ) + (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) + 1 ≤ 0 := by
            exact_mod_cast (show q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 ≤ 0 by omega)
          linarith
        calc
          (2 : ℝ) ^ q * (r : ℝ) ^ 2 = (2 : ℝ) ^ ((q : ℝ) + 2 * Real.logb 2 (r : ℝ)) := by
            rw [h1, hlog]
          _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
          _ = (2 : ℝ) ^ 1 := by norm_num
      have hmq1 : minRegisterSize r q ≤ 1 := (minRegisterSize_le_iff r q zero_lt_one).mpr hlt1
      omega
  · intro hq
    unfold minIncrement at hq
    have hpos : 1 ≤ q + ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 := by omega
    rw [minRegisterSize_intCast_eq hr1 hpos]
    omega

/-- `2 * log₂ r` is an integer iff `r` is a power of `2` (for `r ≥ 1`). -/
theorem exists_int_eq_two_mul_logb_two_iff {r : ℕ} (hr : 1 ≤ r) :
    (∃ k : ℤ, (k : ℝ) = 2 * Real.logb 2 (r : ℝ)) ↔ ∃ n : ℕ, r = 2 ^ n := by
  constructor
  · rintro ⟨k, hk⟩
    have hr_pos : (0 : ℝ) < r := by positivity
    have hk_nonneg : 0 ≤ k := by
      have h0 : (0 : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) :=
        mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr))
      have : (0 : ℝ) ≤ (k : ℝ) := hk ▸ h0
      exact_mod_cast this
    set m : ℕ := k.toNat
    have hm : (m : ℝ) = 2 * Real.logb 2 (r : ℝ) := by
      rw [← hk]
      exact_mod_cast Int.toNat_of_nonneg hk_nonneg
    have hpow : (r : ℝ) ^ 2 = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast 2 m, hm, mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hr_pos]
      norm_cast
    have hnat : r ^ 2 = 2 ^ m := by exact_mod_cast hpow
    have hprime : (2 : ℕ).Prime := Nat.prime_two
    have hdvd : r ∣ 2 ^ m := by
      have : r ∣ r ^ 2 := dvd_pow_self r (by norm_num)
      rwa [hnat] at this
    rcases (Nat.dvd_prime_pow hprime).mp hdvd with ⟨n, _, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨2 * n, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    ring

/-- The critical register size `𝔪_0` equals `⌈2 log₂ r⌉` if and only if `r` is not a power of `2`
(`main.tex:35, 63, 99` vs `eq:mqdef`). -/
theorem minRegisterSize_zero_eq_ceil_iff {r : ℕ} (hr : 1 ≤ r) :
    minRegisterSize r 0 = ⌈2 * Real.logb 2 (r : ℝ)⌉₊ ↔ ¬ ∃ n : ℕ, r = 2 ^ n := by
  have hnonneg : (0 : ℝ) ≤ 2 * Real.logb 2 (r : ℝ) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr))
  have hfl_nonneg : (0 : ℤ) ≤ ⌊2 * Real.logb 2 (r : ℝ)⌋ := Int.floor_nonneg.mpr hnonneg
  have hmq : (minRegisterSize r 0 : ℤ) = ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 := by
    simpa using minRegisterSize_intCast_eq hr (q := 0) (by omega)
  have hceil_cast : (⌈2 * Real.logb 2 (r : ℝ)⌉₊ : ℤ) = ⌈2 * Real.logb 2 (r : ℝ)⌉ := by
    apply le_antisymm
    · rw [← Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)]
      have h1 : ⌈2 * Real.logb 2 (r : ℝ)⌉₊ ≤ ⌈2 * Real.logb 2 (r : ℝ)⌉.toNat := by
        rw [Nat.ceil_le]
        have hcast : ((⌈2 * Real.logb 2 (r : ℝ)⌉.toNat : ℕ) : ℝ) =
            (⌈2 * Real.logb 2 (r : ℝ)⌉ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hnonneg)
        rw [hcast]
        exact Int.le_ceil _
      exact_mod_cast h1
    · rw [Int.ceil_le]
      exact_mod_cast Nat.le_ceil (2 * Real.logb 2 (r : ℝ))
  rw [← exists_int_eq_two_mul_logb_two_iff hr]
  constructor
  · intro heq ⟨k, hk⟩
    have hfl : ⌊2 * Real.logb 2 (r : ℝ)⌋ = k := by rw [← hk, Int.floor_intCast]
    have hcl : ⌈2 * Real.logb 2 (r : ℝ)⌉ = k := by rw [← hk, Int.ceil_intCast]
    have h1 : (minRegisterSize r 0 : ℤ) = (⌈2 * Real.logb 2 (r : ℝ)⌉₊ : ℤ) := by exact_mod_cast heq
    rw [hmq, hceil_cast, hfl, hcl] at h1
    omega
  · intro hnot
    have hlt : (⌊2 * Real.logb 2 (r : ℝ)⌋ : ℝ) < 2 * Real.logb 2 (r : ℝ) := by
      rcases (Int.floor_le (2 * Real.logb 2 (r : ℝ))).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd ⟨⌊2 * Real.logb 2 (r : ℝ)⌋, heq⟩ hnot
    have hcl : ⌈2 * Real.logb 2 (r : ℝ)⌉ = ⌊2 * Real.logb 2 (r : ℝ)⌋ + 1 := by
      apply le_antisymm
      · exact Int.ceil_le.mpr (by
          push_cast
          linarith [Int.lt_floor_add_one (2 * Real.logb 2 (r : ℝ))])
      · have : ⌊2 * Real.logb 2 (r : ℝ)⌋ < ⌈2 * Real.logb 2 (r : ℝ)⌉ := by
          exact_mod_cast hlt.trans_le (Int.le_ceil _)
        omega
    have h1 : (minRegisterSize r 0 : ℤ) = (⌈2 * Real.logb 2 (r : ℝ)⌉₊ : ℤ) := by
      rw [hmq, hceil_cast, hcl]
    exact_mod_cast h1

/-- Concrete counterexample showing `𝔪_0 ≠ ⌈2 log₂ r⌉` when `r` is a power of `2` (`r = 2`):
`eq:mqdef` gives `𝔪_0 = 3` (since `2 ^ 3 = 8 > 4 = 2 ^ 0 * 2 ^ 2`), while `⌈2 log₂ 2⌉ = 2`. -/
theorem minRegisterSize_zero_two_ne_ceil :
    minRegisterSize 2 0 = 3 ∧ ⌈2 * Real.logb 2 (2 : ℝ)⌉₊ = 2 := by
  constructor
  · rw [minRegisterSize_eq_iff 2 0 (by norm_num)]
    norm_num
  · rw [Real.logb_self_eq_one (by norm_num)]
    norm_num

/-- Number of basis states `m_k = 1 + ⌊(2 ^ m - 1 - k) / r⌋` in the period-finding
superposition (`eq:superposition`). -/
def superpositionSize (m r k : ℕ) : ℕ :=
  1 + (2 ^ m - 1 - k) / r

/-- `superpositionSize m r k` is always at least `1`. -/
theorem superpositionSize_pos (m r k : ℕ) : 0 < superpositionSize m r k := by
  unfold superpositionSize
  exact Nat.add_pos_left zero_lt_one _

/-- Explicit formula for `superpositionSize` (`eq:superposition`). -/
theorem superpositionSize_eq (m r k : ℕ) :
    superpositionSize m r k = 1 + (2 ^ m - 1 - k) / r := by
  rfl

/-- Under constraint `eq:constraint` (`r + 1 + k ≤ 2 ^ m`), `superpositionSize m r k ≥ 2`. -/
theorem two_le_superpositionSize {m r k : ℕ} (hr : 0 < r) (hcons : r + 1 + k ≤ 2 ^ m) :
    2 ≤ superpositionSize m r k := by
  unfold superpositionSize
  have h1 : 1 ≤ (2 ^ m - 1 - k) / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  omega

/-- The index `l` lies below `m_k` iff `k + l * r < 2 ^ m` (under `k < 2 ^ m` and `0 < r`). -/
theorem lt_superpositionSize_iff {m r k l : ℕ} (hr : 0 < r) (hk : k < 2 ^ m) :
    l < superpositionSize m r k ↔ k + l * r < 2 ^ m := by
  unfold superpositionSize
  rw [add_comm 1, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
  omega

/-- The normalized sinc function `sinc(x) = sin(π x) / (π x)` (with `normSinc 0 = 1`),
as defined at `main.tex:407-408`. -/
noncomputable def normSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

/-- Formula relating `normSinc` to Mathlib's `Real.sinc`. -/
theorem normSinc_eq (x : ℝ) : normSinc x = Real.sinc (Real.pi * x) := by
  rfl

/-- `normSinc 0 = 1`. -/
@[simp]
theorem normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc]

/-- `normSinc` is an even function. -/
@[simp]
theorem normSinc_neg (x : ℝ) : normSinc (-x) = normSinc x := by
  simp [normSinc, mul_neg]

/-- Formula `normSinc x = sin(π x) / (π x)` for `x ≠ 0`. -/
theorem normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSinc x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

/-- `normSinc` vanishes at every nonzero integer. -/
theorem normSinc_int_of_ne_zero {n : ℤ} (hn : n ≠ 0) : normSinc (n : ℝ) = 0 := by
  rw [normSinc_of_ne_zero (Int.cast_ne_zero.mpr hn), mul_comm, Real.sin_int_mul_pi, zero_div]

/-- `normSinc` is bounded in absolute value by `1`. -/
theorem abs_normSinc_le_one (x : ℝ) : |normSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- `normSinc x ^ 2 ≤ 1`. -/
theorem normSinc_sq_le_one (x : ℝ) : normSinc x ^ 2 ≤ 1 := by
  have h := abs_normSinc_le_one x
  nlinarith [sq_abs (normSinc x), abs_nonneg (normSinc x)]

/-- `normSinc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_normSinc : Continuous normSinc :=
  Real.continuous_sinc.comp (continuous_const.mul continuous_id)

/-- `normSinc x > 0` for `|x| < 1`. -/
theorem normSinc_pos {x : ℝ} (hx : |x| < 1) : 0 < normSinc x := by
  apply Real.sinc_pos
  rw [abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- `cos(π x) ≤ normSinc x` for `|x| < 1 / 2`. -/
theorem cos_pi_mul_le_normSinc {x : ℝ} (hx : |x| < 1 / 2) :
    Real.cos (Real.pi * x) ≤ normSinc x := by
  apply Real.cos_le_sinc
  rw [abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- The sine integral `Si(x) = ∫_0^x sin(t) / t dt` (DLMF Eq. 6.2.9, `main.tex:89`). -/
noncomputable def sineIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sinc t

/-- `sineIntegral 0 = 0`. -/
@[simp]
theorem sineIntegral_zero : sineIntegral 0 = 0 := by
  simp [sineIntegral]

/-- Derivative of the sine integral: `Si'(x) = Real.sinc x`. -/
theorem hasDerivAt_sineIntegral (x : ℝ) : HasDerivAt sineIntegral (Real.sinc x) x :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable 0 x)
    (Real.continuous_sinc.stronglyMeasurableAtFilter volume (nhds x))
    Real.continuous_sinc.continuousAt

/-- `sineIntegral` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sineIntegral : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sineIntegral x).continuousAt

/-- `sineIntegral` is an odd function. -/
theorem sineIntegral_neg (x : ℝ) : sineIntegral (-x) = -sineIntegral x := by
  unfold sineIntegral
  calc
    ∫ t in (0 : ℝ)..(-x), Real.sinc t
      = -∫ t in (-x)..(0 : ℝ), Real.sinc t := intervalIntegral.integral_symm (-x) 0
    _ = -∫ t in (-x)..(-0 : ℝ), Real.sinc t := by simp only [neg_zero]
    _ = -∫ t in (0 : ℝ)..x, Real.sinc (-t) := by rw [intervalIntegral.integral_comp_neg]
    _ = -∫ t in (0 : ℝ)..x, Real.sinc t := by simp only [Real.sinc_neg]

/-- Continuous interpolation of `P_∞^(𝔮)` for arbitrary real `q` (`eq:Pq`, `main.tex:85-88`). -/
noncomputable def limitSuccessProbReal (q : ℝ) : ℝ :=
  (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) -
    (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi) / ((2 : ℝ) ^ (q / 2 - 1) * Real.pi)) ^ 2

/-- Asymptotic success probability `P_∞^(𝔮)` for integer increment `q` (`eq:Pq`). -/
noncomputable def limitSuccessProb (q : ℤ) : ℝ :=
  limitSuccessProbReal (q : ℝ)

/-- `limitSuccessProbReal` expressed via `normSinc` (`eq:Pq` = `eq:intrep`). -/
theorem limitSuccessProbReal_eq_sub_normSinc_sq (q : ℝ) :
    limitSuccessProbReal q =
      (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) -
        (2 : ℝ) ^ q * normSinc ((2 : ℝ) ^ (q - 1)) ^ 2 := by
  unfold limitSuccessProbReal
  have hne : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
  rw [normSinc_of_ne_zero hne, mul_comm Real.pi, div_pow, div_pow, mul_pow, mul_pow]
  have h1 : ((2 : ℝ) ^ (q / 2 - 1)) ^ 2 = (2 : ℝ) ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have h2 : ((2 : ℝ) ^ (q - 1)) ^ 2 = (2 : ℝ) ^ (2 * q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hpow : (2 : ℝ) ^ q / ((2 : ℝ) ^ (q - 1)) ^ 2 = ((2 : ℝ) ^ (q - 2))⁻¹ := by
    rw [h2, ← Real.rpow_sub (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [h1]
  congr 1
  calc
    Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi) ^ 2 / ((2 : ℝ) ^ (q - 2) * Real.pi ^ 2)
      = ((2 : ℝ) ^ (q - 2))⁻¹ *
          (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi) ^ 2 / Real.pi ^ 2) := by ring
    _ = (2 : ℝ) ^ q / ((2 : ℝ) ^ (q - 1)) ^ 2 *
          (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi) ^ 2 / Real.pi ^ 2) := by rw [hpow]
    _ = (2 : ℝ) ^ q * (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi) ^ 2 /
          (((2 : ℝ) ^ (q - 1)) ^ 2 * Real.pi ^ 2)) := by ring

/-- `limitSuccessProb q` is the restriction of `limitSuccessProbReal` to integer `q`. -/
theorem limitSuccessProb_eq_real (q : ℤ) :
    limitSuccessProb q = limitSuccessProbReal (q : ℝ) := by
  rfl

/-- Closed formula for `limitSuccessProb` in terms of `zpow`, matching `eq:Pq`. -/
theorem limitSuccessProb_eq (q : ℤ) :
    limitSuccessProb q =
      (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) -
        (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi)) ^ 2 / ((2 : ℝ) ^ (q - 2) * Real.pi ^ 2) := by
  unfold limitSuccessProb limitSuccessProbReal
  have h1 : (2 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ q := Real.rpow_intCast 2 q
  have h2 : (2 : ℝ) ^ ((q : ℝ) - 1) = (2 : ℝ) ^ (q - 1) := by
    rw [← Int.cast_one, ← Int.cast_sub, Real.rpow_intCast]
  have h3 : ((2 : ℝ) ^ ((q : ℝ) / 2 - 1)) ^ 2 = (2 : ℝ) ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((q : ℝ) / 2 - 1) * (2 : ℕ) = ((q - 2 : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast]
  rw [h1, h2, div_pow, mul_pow, h3]

/-- Equivalent form of `limitSuccessProb` using `normSinc` (`eq:asympn`, `main.tex:497`). -/
theorem limitSuccessProb_eq_sub_normSinc_sq (q : ℤ) :
    limitSuccessProb q =
      (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) -
        (2 : ℝ) ^ q * normSinc ((2 : ℝ) ^ (q - 1)) ^ 2 := by
  rw [limitSuccessProb_eq]
  have hne : (2 : ℝ) ^ (q - 1) ≠ 0 := by positivity
  rw [normSinc_of_ne_zero hne, mul_comm Real.pi, div_pow, mul_pow]
  have hpow : (2 : ℝ) ^ q / ((2 : ℝ) ^ (q - 1)) ^ 2 = ((2 : ℝ) ^ (q - 2))⁻¹ := by
    have h2 : ((2 : ℝ) ^ (q - 1)) ^ 2 = (2 : ℝ) ^ (2 * q - 2) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rw [h2, ← zpow_sub₀ (by norm_num), ← zpow_neg]
    congr 1; ring
  congr 1
  calc
    (Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi)) ^ 2 / ((2 : ℝ) ^ (q - 2) * Real.pi ^ 2)
      = ((2 : ℝ) ^ (q - 2))⁻¹ * ((Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi)) ^ 2 / Real.pi ^ 2) := by
        ring
    _ = (2 : ℝ) ^ q / ((2 : ℝ) ^ (q - 1)) ^ 2 *
          ((Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi)) ^ 2 / Real.pi ^ 2) := by rw [hpow]
    _ = (2 : ℝ) ^ q * ((Real.sin ((2 : ℝ) ^ (q - 1) * Real.pi)) ^ 2 /
          (((2 : ℝ) ^ (q - 1)) ^ 2 * Real.pi ^ 2)) := by ring

/-- The symmetric integer set `𝔅[x] = {-⌊x / 2⌋₊, …, ⌊x / 2⌋₊}` (`eq:BZi`, `main.tex:299`). -/
noncomputable def absLeastResidues (x : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊x / 2⌋₊ : ℤ)) (⌊x / 2⌋₊ : ℤ)

/-- Membership criterion for `absLeastResidues x`. -/
theorem mem_absLeastResidues {x : ℝ} {j : ℤ} :
    j ∈ absLeastResidues x ↔ -(⌊x / 2⌋₊ : ℤ) ≤ j ∧ j ≤ (⌊x / 2⌋₊ : ℤ) :=
  Finset.mem_Icc

/-- Symmetry of `absLeastResidues x` under negation. -/
theorem neg_mem_absLeastResidues {x : ℝ} {j : ℤ} :
    -j ∈ absLeastResidues x ↔ j ∈ absLeastResidues x := by
  simp only [mem_absLeastResidues]
  omega

/-- Cardinality of `absLeastResidues x` is `2 * ⌊x / 2⌋₊ + 1`. -/
theorem card_absLeastResidues (x : ℝ) :
    (absLeastResidues x).card = 2 * ⌊x / 2⌋₊ + 1 := by
  unfold absLeastResidues
  rw [Int.card_Icc]
  omega

/-- For odd `rOdd`, `absLeastResidues rOdd` has cardinality `rOdd`. -/
theorem card_absLeastResidues_of_odd {rOdd : ℕ} (hodd : Odd rOdd) :
    (absLeastResidues (rOdd : ℝ)).card = rOdd := by
  rw [card_absLeastResidues]
  have hfloor : ⌊(rOdd : ℝ) / 2⌋₊ = rOdd / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    rcases hodd with ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    constructor <;> push_cast <;> linarith
  rw [hfloor]
  rcases hodd with ⟨k, rfl⟩
  omega

/-- For `q ≤ 0`, `absLeastResidues (2 ^ q) = {0}`. -/
theorem absLeastResidues_two_zpow_of_nonpos {q : ℤ} (hq : q ≤ 0) :
    absLeastResidues ((2 : ℝ) ^ q) = {0} := by
  have hlt : (2 : ℝ) ^ q / 2 < 1 := by
    have hle : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hq
    rw [zpow_zero] at hle
    linarith
  have hfl : ⌊(2 : ℝ) ^ q / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
  unfold absLeastResidues
  simp [hfl]

/-- For `1 ≤ q`, `absLeastResidues (2 ^ q) = Icc (-2^(q-1)) (2^(q-1))`. -/
theorem absLeastResidues_two_zpow_of_pos {q : ℤ} (hq : 1 ≤ q) :
    absLeastResidues ((2 : ℝ) ^ q) =
      Finset.Icc (-(2 ^ (q - 1).toNat : ℤ)) (2 ^ (q - 1).toNat : ℤ) := by
  have hfl : ⌊(2 : ℝ) ^ q / 2⌋₊ = 2 ^ (q - 1).toNat := by
    have heq : (2 : ℝ) ^ q / 2 = ((2 ^ (q - 1).toNat : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
        rw [zpow_sub_one₀ (by norm_num)]
        ring
      have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [h1, h2]
      norm_cast
    rw [heq, Nat.floor_natCast]
  unfold absLeastResidues
  rw [hfl]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- Dominant large-`r` approximation `P^(𝔮)(r_o) = r_o⁻¹ ∑_{j ∈ 𝔅[2^𝔮 r_o]} sinc²(j / r_o)`
(`eq:domC`, `main.tex:428-431`). -/
noncomputable def sincSqSum (rOdd : ℕ) (q : ℤ) : ℝ :=
  (rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q * rOdd), normSinc ((j : ℝ) / rOdd) ^ 2

/-- Explicit formula for `sincSqSum` (`eq:domC`). -/
theorem sincSqSum_eq (rOdd : ℕ) (q : ℤ) :
    sincSqSum rOdd q =
      (rOdd : ℝ)⁻¹ * ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q * rOdd),
        normSinc ((j : ℝ) / rOdd) ^ 2 := by
  rfl

/-- Explicit formula for `sineIntegral` (`main.tex:89`). -/
theorem sineIntegral_eq (x : ℝ) : sineIntegral x = ∫ t in (0 : ℝ)..x, Real.sinc t := by
  rfl

/-- Explicit formula for `absLeastResidues x` (`eq:BZi`). -/
theorem absLeastResidues_eq (x : ℝ) :
    absLeastResidues x = Finset.Icc (-(⌊x / 2⌋₊ : ℤ)) (⌊x / 2⌋₊ : ℤ) := by
  rfl

/-- For `1 ≤ q`, `⌊(2 ^ q * rOdd) / 2⌋₊ = 2 ^ (q - 1).toNat * rOdd`. -/
theorem natFloor_two_zpow_mul_div_two_of_pos {q : ℤ} (hq : 1 ≤ q) (rOdd : ℕ) :
    ⌊(2 : ℝ) ^ q * rOdd / 2⌋₊ = 2 ^ (q - 1).toNat * rOdd := by
  have heq : (2 : ℝ) ^ q * rOdd / 2 = ((2 ^ (q - 1).toNat * rOdd : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
      rw [zpow_sub_one₀ (by norm_num)]
      ring
    have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    calc
      (2 : ℝ) ^ q * rOdd / 2 = ((2 : ℝ) ^ q / 2) * rOdd := by ring
      _ = (2 : ℝ) ^ (q - 1).toNat * rOdd := by rw [h1, h2]
      _ = ((2 ^ (q - 1).toNat * rOdd : ℕ) : ℝ) := by push_cast; rfl
  rw [heq, Nat.floor_natCast]

/-- For `q < 0`, `⌊(2 ^ q * rOdd) / 2⌋₊ = rOdd / 2 ^ ((-q).toNat + 1)`. -/
theorem natFloor_two_zpow_mul_div_two_of_neg {q : ℤ} (hq : q < 0) (rOdd : ℕ) :
    ⌊(2 : ℝ) ^ q * rOdd / 2⌋₊ = rOdd / 2 ^ ((-q).toNat + 1) := by
  set d : ℕ := 2 ^ ((-q).toNat + 1) with hd_def
  have hd_pos : 0 < d := by positivity
  have heq : (2 : ℝ) ^ q * rOdd / 2 = (rOdd : ℝ) / (d : ℝ) := by
    have h1 : (2 : ℝ) ^ q = ((2 : ℝ) ^ (-q).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [h1, hd_def, pow_succ]
    push_cast
    ring
  rw [heq, Nat.floor_eq_iff (by positivity)]
  have hdiv := Nat.div_add_mod rOdd d
  have hmod := Nat.mod_lt rOdd hd_pos
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  constructor
  · rw [le_div_iff₀ hd_r]
    exact_mod_cast Nat.div_mul_le_self rOdd d
  · rw [div_lt_iff₀ hd_r]
    have : rOdd < (rOdd / d + 1) * d := by nlinarith
    exact_mod_cast this

/-- The odd part `r_o = ordCompl[2] r` of a natural number `r` (`main.tex:209`). -/
def oddPart (r : ℕ) : ℕ :=
  ordCompl[2] r

/-- `oddPart r = ordCompl[2] r`. -/
theorem oddPart_eq (r : ℕ) : oddPart r = ordCompl[2] r := by
  rfl

/-- `oddPart r` is positive for `0 < r`. -/
theorem oddPart_pos {r : ℕ} (hr : 0 < r) : 0 < oddPart r :=
  Nat.ordCompl_pos 2 hr.ne'

/-- `oddPart r` divides `r`. -/
theorem oddPart_dvd (r : ℕ) : oddPart r ∣ r :=
  Nat.ordCompl_dvd r 2

/-- `oddPart r` is odd for `0 < r` (`main.tex:209-210`). -/
theorem odd_oddPart {r : ℕ} (hr : 0 < r) : Odd (oddPart r) := by
  rw [Nat.odd_iff, oddPart_eq]
  have hcop : Nat.Coprime 2 (ordCompl[2] r) := Nat.coprime_ordCompl Nat.prime_two hr.ne'
  have hndvd : ¬ 2 ∣ ordCompl[2] r := by
    intro h
    have : 2 ∣ Nat.gcd 2 (ordCompl[2] r) := Nat.dvd_gcd dvd_rfl h
    rw [hcop.gcd_eq_one] at this
    omega
  omega

/-- `r.factorization 2 = padicValNat 2 r`. -/
private theorem factorization_two_eq_padicValNat (r : ℕ) : r.factorization 2 = padicValNat 2 r := by
  rw [Nat.factorization_def r Nat.prime_two, Nat.padicValNat_def]

/-- Factorization `r_o * 2 ^ n_r = r` (`main.tex:209`). -/
theorem oddPart_mul_pow_padicValNat (r : ℕ) : oddPart r * 2 ^ padicValNat 2 r = r := by
  rw [oddPart_eq, ← factorization_two_eq_padicValNat, mul_comm]
  exact Nat.ordProj_mul_ordCompl_eq_self r 2

/-- `m > n_r = padicValNat 2 r` whenever `0 < r < 2 ^ m` (`main.tex:213`). -/
theorem padicValNat_two_lt_of_lt_pow {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) :
    padicValNat 2 r < m := by
  have hdvd : 2 ^ padicValNat 2 r ∣ r := by
    rw [← factorization_two_eq_padicValNat]
    exact Nat.ordProj_dvd r 2
  have hle : 2 ^ padicValNat 2 r ≤ r := Nat.le_of_dvd hr hdvd
  have hlt : 2 ^ padicValNat 2 r < 2 ^ m := hle.trans_lt hm
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt

/-- `oddPart (2 ^ n) = 1`. -/
theorem oddPart_two_pow (n : ℕ) : oddPart (2 ^ n) = 1 :=
  Nat.ordCompl_self_pow Nat.prime_two

/-- `oddPart (2 ^ n * m) = oddPart m`. -/
theorem oddPart_two_pow_mul (n m : ℕ) : oddPart (2 ^ n * m) = oddPart m :=
  Nat.ordCompl_self_pow_mul m n Nat.prime_two

/-- Specialization `sincSqSum 1 q = 1` for all `q : ℤ` (`main.tex:434-435`). -/
theorem sincSqSum_one (q : ℤ) : sincSqSum 1 q = 1 := by
  unfold sincSqSum
  simp only [Nat.cast_one, inv_one, one_mul, div_one, mul_one]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    rw [normSinc_int_of_ne_zero hj]
    ring
  · intro h0
    exfalso
    exact h0 (mem_absLeastResidues.mpr ⟨by omega, by omega⟩)

end Papers.arxiv_2111_13856
