module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Lewis, Fabian Salinas, "Optimal
   pebbling of complete binary trees and a meta-Fibonacci sequence", arXiv:2109.07328,
   https://arxiv.org/abs/2109.07328. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2109_07328.MuExpansions

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Reduction, Mersenne Bounds, and Subadditivity of `s_n`

This module formalizes the remaining results of Section 2 of Lewis and Salinas
(`arXiv:2109.07328v1`):

- The characterization of `1`-entries of `seqA` (`seqA (k + 1) = 1 ↔ 2 ∈ mDigits k`) and the
  explicit inverse formula for `s⁻¹(m) = max {k : s_k ≤ m}` via `muDigits m`.
- The integer reduction `natReduce n` (`r(n)`, evaluating the left-shifted `M`-digits
  `S(⟨n⟩_M)`), Lemma `SReductionFormula` (`(s_k - σ(⟨k⟩_M)) / 2 - 2 P_1(⟨k⟩_M) = s_{r(k)}`),
  Corollary `ReduceUpperBound` (`2 s_{r(k)} ≤ s_k`), and Lemma `UpperBound` (`s_k ≤ 2^h →
  k < M_{h-1}` and `|⟨k⟩_M| ≤ h - 2`).
- Optimality of greedy `M`-expansions among all Mersenne representations
  (`listSum_mDigits_le_of_evalM_eq`) and subadditivity of `listSum ∘ mDigits` and `partialSumS`.

## Main declarations

* `Papers.arxiv_2109_07328.sSup_partialSumS_le_eq_evalM_muDigits`,
  `Papers.arxiv_2109_07328.kMax_eq_evalM_muDigits`: explicit `M`-evaluation of `s⁻¹(m)` and
  `k(h)` from `⟨m⟩_μ` and `⟨2^h⟩_μ`.
* `Papers.arxiv_2109_07328.natReduce`, `Papers.arxiv_2109_07328.mDigits_natReduce`:
  integer reduction `r(n)` and `⟨r(n)⟩_M = S(⟨n⟩_M)`.
* `Papers.arxiv_2109_07328.partialSumS_natReduce_eq`,
  `Papers.arxiv_2109_07328.partialSumS_natReduce_rat`: Lemma `SReductionFormula` in `ℕ` and `ℚ`.
* `Papers.arxiv_2109_07328.two_mul_partialSumS_natReduce_le`: Corollary `ReduceUpperBound`.
* `Papers.arxiv_2109_07328.lt_mersenne_of_partialSumS_le_two_pow`,
  `Papers.arxiv_2109_07328.length_mDigits_le_of_partialSumS_le_two_pow`: Lemma `UpperBound`.
* `Papers.arxiv_2109_07328.listSum_mDigits_add_le`,
  `Papers.arxiv_2109_07328.partialSumS_add_le`: subadditivity of `σ(⟨·⟩_M)` and `s`.

## Source correspondence

* §2 (``, ``, `Paper.tex`, lines 417–462):
  `natReduce`, `mDigits_natReduce`, `two_dvd_partialSumS_sub_listSum`,
  `two_mul_listProj_le_half_partialSumS_sub`, `partialSumS_natReduce_eq`,
  `partialSumS_natReduce_rat`, `two_mul_partialSumS_natReduce_le`.
* §2 (``, `Paper.tex`, lines 466–474):
  `lt_mersenne_of_partialSumS_le_two_pow`, `length_mDigits_le_of_partialSumS_le_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

/-! ### Inverse evaluation `s⁻¹(m)` and `k(h)` via `muDigits` -/

/-- Characterization of the `1`-entries of `seqA`: `seqA (k + 1) = 1 ↔ 2 ∈ mDigits k`. -/
theorem seqA_succ_eq_one_iff_two_mem_mDigits (k : ℕ) :
    seqA (k + 1) = 1 ↔ 2 ∈ mDigits k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hℓ : 1 ≤ mMaxIndex k := one_le_mMaxIndex (by omega)
      have hmle : mersenne (mMaxIndex k) ≤ k := mersenne_mMaxIndex_le k
      have hle2 : k ≤ 2 * mersenne (mMaxIndex k) := le_two_mul_mersenne_mMaxIndex k
      have hmpos : 0 < mersenne (mMaxIndex k) := mersenne_pos.mpr hℓ
      set ℓ := mMaxIndex k
      set q := k - mersenne ℓ
      have hm_eq : mersenne ℓ = 2 ^ ℓ - 1 := by
        have h := succ_mersenne ℓ
        omega
      have hk_eq : k + 1 = mersenne ℓ + (q + 1) := by omega
      by_cases hq0 : q = 0
      · have hk_m : k = mersenne ℓ := by omega
        rw [hk_m, mDigits_of_eq_mersenne hℓ]
        have hnot2 : 2 ∉ List.replicate (ℓ - 1) 0 ++ [1] := by simp
        refine iff_of_false ?_ hnot2
        rcases eq_or_lt_of_le hℓ with hℓ1 | hℓ2
        · have hk1 : mersenne ℓ = 1 := by rw [← hℓ1, mersenne_succ, mersenne_zero]
          have h2 : seqA (1 + 1) = seqA 1 := by
            simpa using seqA_two_pow_sub_one_add (ℓ := 1) (i := 1) le_rfl (by omega) (by omega)
          rw [hk1, h2, seqA_one]
          omega
        · have hm3 : 3 ≤ mersenne ℓ := by
            have hle3 : mersenne 2 ≤ mersenne ℓ := mersenne_le_mersenne.mpr hℓ2
            have hm2 : mersenne 2 = 3 := by rw [mersenne_succ, mersenne_succ, mersenne_zero]
            omega
          rw [← hk_m, hk_eq, hq0, zero_add, hm_eq,
            seqA_two_pow_sub_one_add hℓ le_rfl (by omega), seqA_one]
          omega
      · by_cases hqm : q = mersenne ℓ
        · have hk_2m : k = 2 * mersenne ℓ := by omega
          rw [hk_2m, mDigits_of_eq_two_mul_mersenne hℓ]
          have hmem2 : 2 ∈ List.replicate (ℓ - 1) 0 ++ [2] := by simp
          refine iff_of_true ?_ hmem2
          have hk_succ : 2 * mersenne ℓ + 1 = 2 ^ (ℓ + 1) - 1 := by
            have hm_succ := mersenne_succ ℓ
            omega
          rw [hk_succ]
          exact seqA_two_pow_succ_sub_one hℓ
        · have hk_lt : k < 2 * mersenne ℓ := by omega
          have hseq : seqA (k + 1) = seqA (q + 1) := by
            rw [hk_eq, hm_eq]
            exact seqA_two_pow_sub_one_add hℓ (by omega) (by omega)
          have hmem_iff : 2 ∈ padRight (ℓ - 1) (mDigits q) ++ [1] ↔ 2 ∈ mDigits q := by
            simp [mem_padRight_iff]
          rw [mDigits_of_lt_two_mul hℓ hmle hk_lt, hseq, hmem_iff]
          exact ih q (by omega)

/-- Explicit formula for the inverse `s⁻¹(m) = max {k : s_k ≤ m}` via `muDigits`:
`sSup {k : partialSumS k ≤ m} = evalM (muDigits m)`. -/
theorem sSup_partialSumS_le_eq_evalM_muDigits (m : ℕ) :
    sSup {k : ℕ | partialSumS k ≤ m} = evalM (muDigits m) := by
  have hval := isValidMuExpansion_muDigits m
  rw [isValidMuExpansion_def] at hval
  obtain ⟨_, hε_val, hr_two⟩ := hval
  set k := evalM (muDigits m)
  have hmDigits : muDigits m = mDigits k := mDigits_unique hε_val rfl
  have hs_k : partialSumS k = evalMu (muDigits m) := by rw [hmDigits, evalMu_mDigits]
  have hm_eq : muRem m + partialSumS k = m := by rw [hs_k, muRem_add_evalMu_muDigits]
  have hle_m : partialSumS k ≤ m := by omega
  have hlt_succ : m < partialSumS (k + 1) := by
    rw [partialSumS_succ]
    by_cases h2 : 2 ∈ muDigits m
    · have hr0 : muRem m = 0 := hr_two h2
      have hpos : 1 ≤ seqA (k + 1) := one_le_seqA (by omega)
      omega
    · have hnot1 : seqA (k + 1) ≠ 1 := by
        rw [ne_eq, seqA_succ_eq_one_iff_two_mem_mDigits, ← hmDigits]
        exact h2
      have h5 : seqA (k + 1) = 5 := (seqA_eq_one_or_five (by omega)).resolve_left hnot1
      omega
  have hk_le : k ≤ sSup {n : ℕ | partialSumS n ≤ m} := partialSumS_le_iff_le_sSup.mp hle_m
  have hk_not_gt : ¬ k + 1 ≤ sSup {n : ℕ | partialSumS n ≤ m} := fun hge ↦ by
    have hle' := le_trans (partialSumS_mono hge) (partialSumS_sSup_le m)
    omega
  omega

/-- Inverse formula `m - muRem m = 3 * sSup {k | partialSumS k ≤ m} + 2 * listSum (muDigits m)`. -/
theorem sub_muRem_eq_three_mul_sSup_add_two_mul_listSum (m : ℕ) :
    m - muRem m = 3 * sSup {k : ℕ | partialSumS k ≤ m} + 2 * listSum (muDigits m) := by
  have heval : m - muRem m = evalMu (muDigits m) := by
    have h := muRem_add_evalMu_muDigits m
    omega
  rw [heval, evalMu_eq_three_mul_evalM_add_two_mul_listSum, sSup_partialSumS_le_eq_evalM_muDigits]

/-- Explicit `M`-evaluation of `kMax h` from the `μ`-digits of `2 ^ h`. -/
theorem kMax_eq_evalM_muDigits (h : ℕ) : kMax h = evalM (muDigits (2 ^ h)) := by
  rw [kMax_def, sSup_partialSumS_le_eq_evalM_muDigits]

/-- Explicit `μ`-evaluation of `partialSumS (kMax h)` from the `μ`-digits of `2 ^ h`. -/
theorem partialSumS_kMax_eq_evalMu_muDigits (h : ℕ) :
    partialSumS (kMax h) = evalMu (muDigits (2 ^ h)) := by
  have hval := isValidMuExpansion_muDigits (2 ^ h)
  rw [isValidMuExpansion_def] at hval
  have hm : muDigits (2 ^ h) = mDigits (kMax h) :=
    mDigits_unique hval.2.1 (kMax_eq_evalM_muDigits h).symm
  rw [hm, evalMu_mDigits]

/-! ### Integer reduction `natReduce` and Mersenne upper bound -/

/-- Integer reduction `r(n)`, evaluating the left-shifted `M`-digit list `S(⟨n⟩_M)`. -/
def natReduce (n : ℕ) : ℕ :=
  evalM (listShift (mDigits n))

theorem natReduce_def (n : ℕ) : natReduce n = evalM (listShift (mDigits n)) := by rfl

@[simp]
theorem natReduce_zero : natReduce 0 = 0 := by simp [natReduce]

@[simp]
theorem natReduce_one : natReduce 1 = 0 := by
  have hm1 : mDigits 1 = [1] := by
    symm
    refine mDigits_unique ?_ (by simp)
    rw [isValidMDigits_def]
    refine ⟨fun d hd ↦ by simp at hd; omega, fun _ ↦ by simp, fun i j hi hj hij _ ↦ ?_⟩
    simp at hi hj; omega
  rw [natReduce, hm1, listShift_cons, evalM_nil]

@[simp]
theorem natReduce_two : natReduce 2 = 0 := by
  have hm2 : mDigits 2 = [2] := by
    symm
    refine mDigits_unique ?_ (by simp)
    rw [isValidMDigits_def]
    refine ⟨fun d hd ↦ by simp at hd; omega, fun _ ↦ by simp, fun i j hi hj hij _ ↦ ?_⟩
    simp at hi hj; omega
  rw [natReduce, hm2, listShift_cons, evalM_nil]

/-- Concrete integer reduction `r(40) = 18`. -/
theorem natReduce_forty : natReduce 40 = 18 := by
  have hm_eval : evalM [2, 0, 1, 0, 1] = 40 := by
    rw [evalM_def]
    simp [Finset.sum_range_succ, mersenne_succ, mersenne_zero]
  have hm_val : IsValidMDigits [2, 0, 1, 0, 1] := by
    rw [isValidMDigits_def]
    refine ⟨?_, fun _ ↦ by simp, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    · intro i j hi hj hij hj2
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases j <;> simp at hj2
      omega
  have hm40 : mDigits 40 = [2, 0, 1, 0, 1] := (mDigits_unique hm_val hm_eval).symm
  rw [natReduce, hm40, listShift_cons, evalM_def]
  simp [Finset.sum_range_succ, mersenne_succ, mersenne_zero]

/-- Left-shifting a valid `M`-digit list preserves `IsValidMDigits`. -/
theorem isValidMDigits_listShift {ε : List ℕ} (hε : IsValidMDigits ε) :
    IsValidMDigits (listShift ε) := by
  rw [isValidMDigits_def] at hε ⊢
  rcases ε with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp
  · simp
  · simp only [listShift_cons]
    refine ⟨fun d hd ↦ hε.1 d (List.mem_cons_of_mem a hd), fun _ ↦ ?_, fun i j hi hj hij hj2 ↦ ?_⟩
    · have hlast : (b :: tail).getLast (by simp) = (a :: b :: tail).getLast (by simp) := by simp
      rw [hlast]
      exact hε.2.1 (by simp)
    · have hi' : i + 1 < (a :: b :: tail).length := by simp only [List.length_cons] at hi ⊢; omega
      have hj' : j + 1 < (a :: b :: tail).length := by simp only [List.length_cons] at hj ⊢; omega
      exact hε.2.2 (i + 1) (j + 1) hi' hj' (by omega) hj2

/-- The `M`-digits of `natReduce n` equal the left-shift `S(⟨n⟩_M)` for every `n`. -/
@[simp]
theorem mDigits_natReduce (n : ℕ) : mDigits (natReduce n) = listShift (mDigits n) :=
  (mDigits_unique (isValidMDigits_listShift (isValidMDigits_mDigits n)) rfl).symm

private lemma evalMu_eq_listSum_add_two_mul (ε : List ℕ) :
    evalMu ε = listSum ε + 2 * (2 * listProj 1 ε + evalMu (listShift ε)) := by
  cases ε with
  | nil => simp
  | cons a tail =>
    rw [evalMu_def, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, muNum_one,
      listSum_cons, listProj_one_cons, listShift_cons, listSum_eq_sum_range, evalMu_def]
    have htail :
        ∑ i ∈ Finset.range tail.length, (a :: tail).getD (i + 1) 0 * muNum (i + 1 + 1) =
          ∑ i ∈ Finset.range tail.length, tail.getD i 0 +
            2 * ∑ i ∈ Finset.range tail.length, tail.getD i 0 * muNum (i + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.getD_cons_succ, muNum_succ (i + 1)]
      ring
    rw [htail]
    ring

/-- Fundamental additive reduction identity:
`s_k = σ(⟨k⟩_M) + 2 * (2 P_1(⟨k⟩_M) + s_{r(k)})`. -/
theorem partialSumS_eq_listSum_add_two_mul_natReduce (k : ℕ) :
    partialSumS k =
      listSum (mDigits k) + 2 * (2 * listProj 1 (mDigits k) + partialSumS (natReduce k)) := by
  rw [← evalMu_mDigits k, evalMu_eq_listSum_add_two_mul (mDigits k), ← mDigits_natReduce k,
    evalMu_mDigits]

/-- Bound `listSum (mDigits k) ≤ partialSumS k`. -/
theorem listSum_mDigits_le_partialSumS (k : ℕ) : listSum (mDigits k) ≤ partialSumS k := by
  have h := partialSumS_eq_listSum_add_two_mul_natReduce k
  omega

/-- Parity divisibility `2 ∣ (s_k - σ(⟨k⟩_M))`. -/
theorem two_dvd_partialSumS_sub_listSum (k : ℕ) :
    2 ∣ (partialSumS k - listSum (mDigits k)) := by
  refine ⟨2 * listProj 1 (mDigits k) + partialSumS (natReduce k), ?_⟩
  have h := partialSumS_eq_listSum_add_two_mul_natReduce k
  omega

/-- No-underflow bound `2 P_1(⟨k⟩_M) ≤ (s_k - σ(⟨k⟩_M)) / 2`. -/
theorem two_mul_listProj_le_half_partialSumS_sub (k : ℕ) :
    2 * listProj 1 (mDigits k) ≤ (partialSumS k - listSum (mDigits k)) / 2 := by
  have h := partialSumS_eq_listSum_add_two_mul_natReduce k
  omega

/-- Exact `ℕ` reduction formula `(s_k - σ(⟨k⟩_M)) / 2 - 2 P_1(⟨k⟩_M) = s_{r(k)}`. -/
theorem partialSumS_natReduce_eq (k : ℕ) :
    (partialSumS k - listSum (mDigits k)) / 2 - 2 * listProj 1 (mDigits k) =
      partialSumS (natReduce k) := by
  have h := partialSumS_eq_listSum_add_two_mul_natReduce k
  omega

/-- Exact `ℚ` reduction formula `((s_k : ℚ) - σ(⟨k⟩_M)) / 2 - 2 P_1(⟨k⟩_M) = s_{r(k)}`. -/
theorem partialSumS_natReduce_rat (k : ℕ) :
    ((partialSumS k : ℚ) - listSum (mDigits k)) / 2 - 2 * listProj 1 (mDigits k) =
      partialSumS (natReduce k) := by
  have h : (partialSumS k : ℚ) =
      listSum (mDigits k) + 2 * (2 * listProj 1 (mDigits k) + partialSumS (natReduce k)) := by
    exact_mod_cast partialSumS_eq_listSum_add_two_mul_natReduce k
  linarith

/-- Halving bound `2 s_{r(k)} ≤ s_k` for integer reduction. -/
theorem two_mul_partialSumS_natReduce_le (k : ℕ) :
    2 * partialSumS (natReduce k) ≤ partialSumS k := by
  have h := partialSumS_eq_listSum_add_two_mul_natReduce k
  omega

/-- Mersenne upper bound: if `1 ≤ h`, `1 ≤ k`, and `s_k ≤ 2 ^ h`, then `k < M_{h-1}`. -/
theorem lt_mersenne_of_partialSumS_le_two_pow {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hs : partialSumS k ≤ 2 ^ h) : k < mersenne (h - 1) := by
  have hs1 : 5 ≤ 2 ^ h := le_trans (by simpa using partialSumS_mono hk) hs
  have hh3 : 3 ≤ h := by
    by_contra hlt3
    interval_cases h <;> norm_num at hs1
  by_contra hge
  push Not at hge
  have hmu_le : muNum (h - 1) ≤ 2 ^ h := by
    rw [← partialSumS_mersenne (by omega)]
    exact le_trans (partialSumS_mono hge) hs
  rw [muNum_eq_two_pow] at hmu_le
  have hsub : h - 1 + 1 = h := by omega
  rw [hsub] at hmu_le
  have hpow2 : 4 ≤ 2 ^ (h - 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Digit-length bound: whenever `s_k ≤ 2 ^ h`, `(mDigits k).length ≤ h - 2`. -/
theorem length_mDigits_le_of_partialSumS_le_two_pow {h k : ℕ} (hs : partialSumS k ≤ 2 ^ h) :
    (mDigits k).length ≤ h - 2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := by omega
    have hs1 : 5 ≤ 2 ^ h := le_trans (by simpa using partialSumS_mono hk1) hs
    have hh3 : 3 ≤ h := by
      by_contra hlt3
      interval_cases h <;> norm_num at hs1
    have hlt := lt_mersenne_of_partialSumS_le_two_pow (by omega) hk1 hs
    have hh_eq : h - 1 = (h - 2) + 1 := by omega
    rw [hh_eq] at hlt
    rw [length_mDigits]
    by_contra hgt
    have hge : mersenne ((h - 2) + 1) ≤ k := le_mMaxIndex_iff.mp (by omega)
    omega

/-! ### Mersenne rewrite normalization and subadditivity -/

private def phiPot (c : List ℕ) : ℕ :=
  sumWeighted (fun i ↦ 4 ^ i) c

private lemma phiPot_append_zero (c : List ℕ) : phiPot (c ++ [0]) = phiPot c := by
  simp [phiPot]

private lemma phiPot_le_sq_evalM (c : List ℕ) : phiPot c ≤ evalM c * evalM c := by
  rw [phiPot, sumWeighted_def]
  conv_rhs => arg 1; rw [evalM_def]
  conv_rhs => rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hck : c.getD k 0 = 0
  · rw [hck]; simp
  · have h2m : 2 ^ k ≤ mersenne (k + 1) := two_pow_le_mersenne_succ k
    have hsingle : c.getD k 0 * mersenne (k + 1) ≤ evalM c := by
      rw [evalM_def]
      exact Finset.single_le_sum (f := fun i ↦ c.getD i 0 * mersenne (i + 1))
        (fun i _ ↦ Nat.zero_le _) hk
    have h1 : 1 * mersenne (k + 1) ≤ c.getD k 0 * mersenne (k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2_le_eval : 2 ^ k ≤ evalM c := le_trans h2m (le_trans (by simpa using h1) hsingle)
    have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← Nat.mul_pow]
    calc
      c.getD k 0 * 4 ^ k = (c.getD k 0 * 2 ^ k) * 2 ^ k := by rw [h4]; ring
      _ ≤ (c.getD k 0 * mersenne (k + 1)) * evalM c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2m) h2_le_eval

private lemma mersenne_rewrite_three (j : ℕ) (hj : 1 ≤ j) :
    3 * mersenne (j + 1) = 2 * mersenne (j - 1 + 1) + mersenne (j + 2) := by
  have hj_sub : j - 1 + 1 = j := by omega
  rw [hj_sub, mersenne_succ (j + 1), mersenne_succ j]
  ring

private lemma mersenne_rewrite_one_two (i j : ℕ) :
    mersenne (i + 1) + 2 * mersenne (j + 1) = 2 * mersenne i + mersenne (j + 2) := by
  rw [mersenne_succ i, mersenne_succ (j + 1)]
  ring

private lemma sub_mul_add_cancel {a b c : ℕ} (h : b ≤ a) : (a - b) * c + b * c = a * c := by
  rw [← Nat.add_mul, Nat.sub_add_cancel h]

private lemma sumWeighted_set_add (w : ℕ → ℕ) (l : List ℕ) {i : ℕ} (hi : i < l.length) (d : ℕ) :
    sumWeighted w (l.set i (l[i] + d)) = sumWeighted w l + d * w i := by
  have h := sumWeighted_set w l hi (l[i] + d)
  have hmul : (l[i] + d) * w i = l[i] * w i + d * w i := by ring
  omega

private lemma sumWeighted_set_sub (w : ℕ → ℕ) (l : List ℕ) {i : ℕ} (hi : i < l.length) {d : ℕ}
    (hd : d ≤ l[i]) :
    sumWeighted w (l.set i (l[i] - d)) + d * w i = sumWeighted w l := by
  have h := sumWeighted_set w l hi (l[i] - d)
  have hsub := sub_mul_add_cancel (c := w i) hd
  omega

private lemma exists_step_of_not_admissible {c : List ℕ} (hnot : ¬ IsAdmissibleMDigits c) :
    ∃ c' : List ℕ, evalM c' = evalM c ∧
      (listSum c' < listSum c ∨ (listSum c' = listSum c ∧ phiPot c < phiPot c')) := by
  rw [isAdmissibleMDigits_def] at hnot
  by_cases hbound : ∀ d ∈ c, d ≤ 2
  · have hex : ∃ i, ∃ hi : i < c.length, ∃ j, ∃ hj : j < c.length,
        i < j ∧ c[j] = 2 ∧ c[i] ≠ 0 := by
      by_contra hall
      apply hnot
      refine ⟨hbound, fun i j hi hj hij hj2 ↦ ?_⟩
      by_contra hne0
      exact hall ⟨i, hi, j, hj, hij, hj2, hne0⟩
    rcases hex with ⟨i, hi, j, hj, hij, hj2, hi_ne0⟩
    set u := c ++ [0]
    have hu_len : u.length = c.length + 1 := by simp [u]
    have hu_sum : listSum u = listSum c := by simp [u]
    have hu_eval : evalM u = evalM c := by simp [u]
    have hu_phi : phiPot u = phiPot c := phiPot_append_zero c
    have hi_u : i < u.length := by omega
    have hj_u : j < u.length := by omega
    have hj1_u : j + 1 < u.length := by omega
    have hui : 1 ≤ u[i] := by
      have hci : u[i] = c[i] := List.getElem_append_left hi
      omega
    have huj : u[j] = 2 := by
      have hcj : u[j] = c[j] := List.getElem_append_left hj
      omega
    rcases eq_or_ne i 0 with hi0 | hi_pos
    · have hu0 : 1 ≤ u[0] := by simpa [hi0] using hui
      have h0_u : 0 < u.length := by omega
      set u₁ := u.set 0 (u[0] - 1)
      have hu1_len : u₁.length = u.length := by simp [u₁]
      have hj_u1 : j < u₁.length := by omega
      have hu1_j : 2 ≤ u₁[j] := by
        have h : u₁[j] = u[j] := List.getElem_set_ne (by omega) _
        omega
      set u₂ := u₁.set j (u₁[j] - 2)
      have hu2_len : u₂.length = u.length := by simp [u₂, u₁]
      have hj1_u2 : j + 1 < u₂.length := by omega
      set c' := u₂.set (j + 1) (u₂[j + 1] + 1)
      refine ⟨c', ?_, Or.inl ?_⟩
      · have he1 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u h0_u hu0
        have he2 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u₁ hj_u1 hu1_j
        have he3 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₂ hj1_u2 1
        have hm := mersenne_rewrite_one_two 0 j
        simp only [mersenne_zero, mul_zero, zero_add] at hm
        rw [evalM_eq_sumWeighted, ← hu_eval, evalM_eq_sumWeighted]
        dsimp only [c', u₂, u₁] at *
        simp only [zero_add, Nat.add_assoc, Nat.reduceAdd] at he1 he2 he3 hm
        omega
      · have hs1 := sumWeighted_set_sub (fun _ ↦ 1) u h0_u hu0
        have hs2 := sumWeighted_set_sub (fun _ ↦ 1) u₁ hj_u1 hu1_j
        have hs3 := sumWeighted_set_add (fun _ ↦ 1) u₂ hj1_u2 1
        rw [← sumWeighted_one_eq_listSum, ← hu_sum, ← sumWeighted_one_eq_listSum]
        dsimp only [c', u₂, u₁] at *
        omega
    · have hi1_u : i - 1 < u.length := by omega
      set u₁ := u.set i (u[i] - 1)
      have hu1_len : u₁.length = u.length := by simp [u₁]
      have hj_u1 : j < u₁.length := by omega
      have hu1_j : 2 ≤ u₁[j] := by
        have h : u₁[j] = u[j] := List.getElem_set_ne (by omega) _
        omega
      set u₂ := u₁.set j (u₁[j] - 2)
      have hu2_len : u₂.length = u.length := by simp [u₂, u₁]
      have hi1_u2 : i - 1 < u₂.length := by omega
      set u₃ := u₂.set (i - 1) (u₂[i - 1] + 2)
      have hu3_len : u₃.length = u.length := by simp [u₃, u₂, u₁]
      have hj1_u3 : j + 1 < u₃.length := by omega
      set c' := u₃.set (j + 1) (u₃[j + 1] + 1)
      refine ⟨c', ?_, Or.inr ⟨?_, ?_⟩⟩
      · have he1 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u hi_u hui
        have he2 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u₁ hj_u1 hu1_j
        have he3 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₂ hi1_u2 2
        have he4 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₃ hj1_u3 1
        have hi_sub : i - 1 + 1 = i := by omega
        rw [hi_sub] at he3
        have hm := mersenne_rewrite_one_two i j
        rw [evalM_eq_sumWeighted, ← hu_eval, evalM_eq_sumWeighted]
        dsimp only [c', u₃, u₂, u₁] at *
        simp only [Nat.add_assoc, Nat.reduceAdd] at he1 he2 he3 he4 hm
        omega
      · have hs1 := sumWeighted_set_sub (fun _ ↦ 1) u hi_u hui
        have hs2 := sumWeighted_set_sub (fun _ ↦ 1) u₁ hj_u1 hu1_j
        have hs3 := sumWeighted_set_add (fun _ ↦ 1) u₂ hi1_u2 2
        have hs4 := sumWeighted_set_add (fun _ ↦ 1) u₃ hj1_u3 1
        rw [← sumWeighted_one_eq_listSum, ← hu_sum, ← sumWeighted_one_eq_listSum]
        dsimp only [c', u₃, u₂, u₁] at *
        omega
      · have hp1 := sumWeighted_set_sub (fun k ↦ 4 ^ k) u hi_u hui
        have hp2 := sumWeighted_set_sub (fun k ↦ 4 ^ k) u₁ hj_u1 hu1_j
        have hp3 := sumWeighted_set_add (fun k ↦ 4 ^ k) u₂ hi1_u2 2
        have hp4 := sumWeighted_set_add (fun k ↦ 4 ^ k) u₃ hj1_u3 1
        have h4ij : 4 ^ i ≤ 4 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h4j : 4 ^ j = 4 * 4 ^ (j - 1) := by
          conv_lhs => rw [(by omega : j = (j - 1) + 1), pow_succ']
        have h4j1 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ']
        have hpos4 : 1 ≤ 4 ^ (i - 1) := Nat.one_le_pow _ _ (by omega)
        rw [← hu_phi, phiPot, phiPot]
        dsimp only [c', u₃, u₂, u₁] at *
        omega
  · push Not at hbound
    rcases hbound with ⟨d, hd, hd3⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    set u := c ++ [0]
    have hu_len : u.length = c.length + 1 := by simp [u]
    have hu_sum : listSum u = listSum c := by simp [u]
    have hu_eval : evalM u = evalM c := by simp [u]
    have hu_phi : phiPot u = phiPot c := phiPot_append_zero c
    have hj_u : j < u.length := by omega
    have hj1_u : j + 1 < u.length := by omega
    have huj : 3 ≤ u[j] := by
      have hcj : u[j] = c[j] := List.getElem_append_left hj
      omega
    rcases eq_or_ne j 0 with hj0 | hj_pos
    · have hu0 : 3 ≤ u[0] := by simpa [hj0] using huj
      have h0_u : 0 < u.length := by omega
      set u₁ := u.set 0 (u[0] - 3)
      have hu1_len : u₁.length = u.length := by simp [u₁]
      have h1_u1 : 1 < u₁.length := by omega
      set c' := u₁.set 1 (u₁[1] + 1)
      refine ⟨c', ?_, Or.inl ?_⟩
      · have he1 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u h0_u hu0
        have he2 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₁ h1_u1 1
        have hm2 : mersenne 2 = 3 * mersenne 1 := by
          rw [mersenne_succ, mersenne_succ, mersenne_zero]
        rw [evalM_eq_sumWeighted, ← hu_eval, evalM_eq_sumWeighted]
        dsimp only [c', u₁] at *
        simp only [zero_add, Nat.reduceAdd] at he1 he2 hm2
        omega
      · have hs1 := sumWeighted_set_sub (fun _ ↦ 1) u h0_u hu0
        have hs2 := sumWeighted_set_add (fun _ ↦ 1) u₁ h1_u1 1
        rw [← sumWeighted_one_eq_listSum, ← hu_sum, ← sumWeighted_one_eq_listSum]
        dsimp only [c', u₁] at *
        omega
    · have hj_prev : j - 1 < u.length := by omega
      set u₁ := u.set j (u[j] - 3)
      have hu1_len : u₁.length = u.length := by simp [u₁]
      have hj_prev_u1 : j - 1 < u₁.length := by omega
      set u₂ := u₁.set (j - 1) (u₁[j - 1] + 2)
      have hu2_len : u₂.length = u.length := by simp [u₂, u₁]
      have hj1_u2 : j + 1 < u₂.length := by omega
      set c' := u₂.set (j + 1) (u₂[j + 1] + 1)
      refine ⟨c', ?_, Or.inr ⟨?_, ?_⟩⟩
      · have he1 := sumWeighted_set_sub (fun k ↦ mersenne (k + 1)) u hj_u huj
        have he2 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₁ hj_prev_u1 2
        have he3 := sumWeighted_set_add (fun k ↦ mersenne (k + 1)) u₂ hj1_u2 1
        have hm := mersenne_rewrite_three j (by omega)
        rw [evalM_eq_sumWeighted, ← hu_eval, evalM_eq_sumWeighted]
        dsimp only [c', u₂, u₁] at *
        simp only [Nat.add_assoc, Nat.reduceAdd] at he1 he2 he3 hm
        omega
      · have hs1 := sumWeighted_set_sub (fun _ ↦ 1) u hj_u huj
        have hs2 := sumWeighted_set_add (fun _ ↦ 1) u₁ hj_prev_u1 2
        have hs3 := sumWeighted_set_add (fun _ ↦ 1) u₂ hj1_u2 1
        rw [← sumWeighted_one_eq_listSum, ← hu_sum, ← sumWeighted_one_eq_listSum]
        dsimp only [c', u₂, u₁] at *
        omega
      · have hp1 := sumWeighted_set_sub (fun k ↦ 4 ^ k) u hj_u huj
        have hp2 := sumWeighted_set_add (fun k ↦ 4 ^ k) u₁ hj_prev_u1 2
        have hp3 := sumWeighted_set_add (fun k ↦ 4 ^ k) u₂ hj1_u2 1
        have h4j : 4 ^ j = 4 * 4 ^ (j - 1) := by
          conv_lhs => rw [(by omega : j = (j - 1) + 1), pow_succ']
        have h4j1 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ']
        have hpos4 : 1 ≤ 4 ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
        rw [← hu_phi, phiPot, phiPot]
        dsimp only [c', u₂, u₁] at *
        omega

/-- Optimality of the greedy `M`-expansion: among all nonnegative Mersenne representations
`evalM c = n`, `mDigits n` minimizes the digit sum `listSum`. -/
theorem listSum_mDigits_le_of_evalM_eq {c : List ℕ} {n : ℕ} (hc : evalM c = n) :
    listSum (mDigits n) ≤ listSum c := by
  suffices haux : ∀ M : ℕ, ∀ c : List ℕ, evalM c = n →
      (n * n + 1) * listSum c + (n * n - phiPot c) = M → listSum (mDigits n) ≤ listSum c from
    haux _ c hc rfl
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro c hc hM
    by_cases hadm : IsAdmissibleMDigits c
    · by_cases hn0 : n = 0
      · subst hn0; simp
      · have hpos : 0 < evalM c := by omega
        obtain ⟨ε', hε', _, hpad⟩ := exists_valid_trim_of_admissible hadm hpos
        have heval_ε' : evalM ε' = n := by
          rw [← hc]; conv_rhs => rw [hpad, evalM_padRight]
        have hε'_eq : ε' = mDigits n := mDigits_unique hε' heval_ε'
        have hsum_eq : listSum c = listSum (mDigits n) := by
          conv_lhs => rw [hpad, listSum_padRight, hε'_eq]
        omega
    · obtain ⟨c', hc'_eval_c, hstep⟩ := exists_step_of_not_admissible hadm
      have hc'_eval : evalM c' = n := hc'_eval_c.trans hc
      have hphi_c : phiPot c ≤ n * n := by simpa [hc] using phiPot_le_sq_evalM c
      have hphi_c' : phiPot c' ≤ n * n := by simpa [hc'_eval] using phiPot_le_sq_evalM c'
      set M' := (n * n + 1) * listSum c' + (n * n - phiPot c')
      have hlt_M : M' < M ∧ listSum c' ≤ listSum c := by
        dsimp only [M']
        rcases hstep with hsum_lt | ⟨hsum_eq, hphi_lt⟩
        · refine ⟨?_, hsum_lt.le⟩
          have hmul : (n * n + 1) * (listSum c' + 1) ≤ (n * n + 1) * listSum c :=
            Nat.mul_le_mul_left _ hsum_lt
          have hexpand : (n * n + 1) * (listSum c' + 1) =
              (n * n + 1) * listSum c' + (n * n + 1) := by ring
          omega
        · have hmul_eq : (n * n + 1) * listSum c' = (n * n + 1) * listSum c := by rw [hsum_eq]
          have hsub : (n * n - phiPot c') + (phiPot c' - phiPot c) = n * n - phiPot c := by omega
          exact ⟨by omega, hsum_eq.le⟩
      exact le_trans (ih M' hlt_M.1 c' hc'_eval rfl) hlt_M.2

/-- Subadditivity of `M`-digit sums:
`listSum (mDigits (a + b)) ≤ listSum (mDigits a) + listSum (mDigits b)`. -/
theorem listSum_mDigits_add_le (a b : ℕ) :
    listSum (mDigits (a + b)) ≤ listSum (mDigits a) + listSum (mDigits b) := by
  set L := max (mDigits a).length (mDigits b).length
  set ua := padRight L (mDigits a)
  set ub := padRight L (mDigits b)
  have hlen_a : ua.length = L := length_padRight_of_le (le_max_left _ _)
  have hlen_b : ub.length = L := length_padRight_of_le (le_max_right _ _)
  have hlen_eq : ua.length = ub.length := hlen_a.trans hlen_b.symm
  set c := List.zipWith (· + ·) ua ub
  have hc_eval : evalM c = a + b := by
    rw [evalM_eq_sumWeighted, sumWeighted_zipWith_add _ hlen_eq, ← evalM_eq_sumWeighted,
      ← evalM_eq_sumWeighted, evalM_padRight, evalM_padRight, evalM_mDigits, evalM_mDigits]
  have hc_sum : listSum c = listSum (mDigits a) + listSum (mDigits b) := by
    rw [← sumWeighted_one_eq_listSum, sumWeighted_zipWith_add _ hlen_eq,
      sumWeighted_one_eq_listSum, sumWeighted_one_eq_listSum, listSum_padRight, listSum_padRight]
  rw [← hc_sum]
  exact listSum_mDigits_le_of_evalM_eq hc_eval

/-- Subadditivity of `partialSumS`: `partialSumS (a + b) ≤ partialSumS a + partialSumS b`. -/
theorem partialSumS_add_le (a b : ℕ) :
    partialSumS (a + b) ≤ partialSumS a + partialSumS b := by
  rw [partialSumS_eq_three_mul_add_two_mul_listSum (a + b),
    partialSumS_eq_three_mul_add_two_mul_listSum a,
    partialSumS_eq_three_mul_add_two_mul_listSum b]
  have hsub := listSum_mDigits_add_le a b
  omega

end Papers.arxiv_2109_07328
