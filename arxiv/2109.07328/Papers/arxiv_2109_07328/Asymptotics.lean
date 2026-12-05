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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2109_07328.Reduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Analysis of `k(h)`

This module formalizes Section 5 of Lewis and Salinas (`arXiv:2109.07328v1`), establishing the
three-term asymptotic expansion of `kMax h = max {k : s_k ≤ 2^h}` and the oscillatory behavior of
its third-order coefficient `alphaSeq`.

- We define `sInverse m = max {n : s_n ≤ m}` and `phiSeq m = σ(⟨m⟩_μ)`, relate
  `kMax h = sInverse (2^h)`, and prove `m - muRem m = 3 * sInverse m + 2 * phiSeq m` together
  with the exact real identity for `kMax h`.
- We construct the unique root `xStar h` of `h - 2 x - 1 - log₂(x + 1) = 0` on `(-1, ∞)` for
  `h ≥ 2` and show `⌈xStar h⌉₊ = jStar h = min {j : 2^(h - 2j - 1) - 1 ≤ j}`.
- We formalize the successive `μ`-subtractions from `2^h`, prove `alphaSeq h ≤ 1` for all `h ≥ 2`
  and `-1 ≤ alphaSeq h` for `h = 4` and all `h ≥ 6` (with explicit counterexamples at
  `h ∈ {2, 3, 5}`), and establish `liminf alphaSeq = -1` and `limsup alphaSeq = 1` via the
  thin-tree (`h_k = 2^(k+1) + k - 1`) and thick-tree (`h_k = 2^(k+2) - k`) families.
- We derive the `O(1)` asymptotic expansion of `kMax h` and the `log₂(h / 2 + 1)` asymptotic for
  the bottom-layer transition level `h - 2 jStar h - 1`.

## Main declarations

* `Papers.arxiv_2109_07328.sInverse`, `Papers.arxiv_2109_07328.phiSeq`:
  generalized inverse `s⁻¹(m)` and `μ`-digit sum `φ(m)`.
* `Papers.arxiv_2109_07328.exists_rem_sInverse`,
  `Papers.arxiv_2109_07328.exists_rem_kMax_cast_eq`:
  remainder relation `m - r = 3 s⁻¹(m) + 2 φ(m)` and real identity for `k(h)`.
* `Papers.arxiv_2109_07328.xStar`, `Papers.arxiv_2109_07328.jStar`:
  root `x^*(h)` and ceiling threshold `j^*(h)`.
* `Papers.arxiv_2109_07328.alphaSeq`, `Papers.arxiv_2109_07328.neg_one_le_alphaSeq`,
  `Papers.arxiv_2109_07328.alphaSeq_le_one`,
  `Papers.arxiv_2109_07328.liminf_alphaSeq_eq_neg_one`,
  `Papers.arxiv_2109_07328.limsup_alphaSeq_eq_one`:
  oscillatory coefficient `α(h)`, pointwise bounds, and `liminf`/`limsup` evaluations.
* `Papers.arxiv_2109_07328.kMax_asymptotic_isBigO`:
  three-term asymptotic expansion of `k(h)` up to `O(1)`.

## Source correspondence

* §5 (``, ``, Eq. ``, `Paper.tex`,
  lines 860–898): `sInverse`, `phiSeq`, `kMax_eq_sInverse_two_pow`, `phiSeq_236`, `phiSeq_253`,
  `sub_muRem_eq_three_mul_sInverse_add_two_mul_phiSeq`, `exists_rem_sInverse`,
  `kMax_cast_eq_sub_muRem`, `exists_rem_kMax_cast_eq`.
* §5 (Eqs. `` and ``, `Paper.tex`, lines 900–973):
  `alphaSeq`, `xStar`, `jStar`, `natCeil_xStar_eq_jStar`, `two_pow_sub_sum_muNum`,
  `neg_one_le_alphaSeq`, `neg_one_le_alphaSeq_iff`, `alphaSeq_le_one`,
  `thinH`, `thinJ`, `two_pow_thinH_sub_sum_muNum`, `phiSeq_two_pow_thinH`,
  `liminf_alphaSeq_eq_neg_one`, `thickH`, `thickJ`, `two_pow_thickH_sub_sum_muNum`,
  `phiSeq_two_pow_thickH`, `limsup_alphaSeq_eq_one`.
* §5 (Eq. `` and transition-level remark, `Paper.tex`, lines 977–1005):
  `kMax_sub_asymptoticMainTerm_eq`, `kMax_asymptotic_isBigO`, `tendsto_bottomLevel_div_logb`.

## Formalization Notes

* §5, unnumbered theorem (`Paper.tex`, line 907, `arXiv:2109.07328v1`): The statement asserts
  `-1 ≤ α(h) ≤ 1` for all `h ≥ 2`. While `α(h) ≤ 1` holds for all `h ≥ 2`, the lower bound
  `-1 ≤ α(h)` fails at `h ∈ {2, 3, 5}`: `α(2) = -2 < -1` (`phiSeq 4 = 0`),
  `α(3) = -3 / log₂ 5 < -1` (`phiSeq 8 = 1`), and `α(5) = -3 / log₂ 7 < -1` (`phiSeq 32 = 2`),
  because in the proof (`Paper.tex`, lines 929–934) the index `h - 2 j^* - 1` of the
  `(j^* + 1)`-st `μ`-subtraction is `-1`, `0`, and `0` at `h = 2, 3, 5` rather than `≥ 1`. At
  `h = 4` and for all `h ≥ 6`, `-1 ≤ α(h)` holds; see `alphaSeq_two_lt_neg_one`,
  `alphaSeq_three_lt_neg_one`, `alphaSeq_five_lt_neg_one`, `neg_one_le_alphaSeq`, and
  `neg_one_le_alphaSeq_iff`.
-/

public section

namespace Papers.arxiv_2109_07328

open Filter Topology

/-! ### Generalized inverse `sInverse`, `μ`-digit sum `phiSeq`, and exact `kMax` identity -/

/-- Generalized inverse `s⁻¹(m) = max {n : s_n ≤ m}` of the partial-sum sequence `partialSumS`. -/
noncomputable def sInverse (m : ℕ) : ℕ :=
  sSup {n : ℕ | partialSumS n ≤ m}

theorem sInverse_def (m : ℕ) : sInverse m = sSup {n : ℕ | partialSumS n ≤ m} := by rfl

/-- Sum `φ(m) = σ(⟨m⟩_μ)` of the greedy `μ`-digits of `m`. -/
def phiSeq (m : ℕ) : ℕ :=
  listSum (muDigits m)

theorem phiSeq_def (m : ℕ) : phiSeq m = listSum (muDigits m) := by rfl

/-- Sublevel bound `partialSumS (sInverse m) ≤ m`. -/
theorem partialSumS_sInverse_le (m : ℕ) : partialSumS (sInverse m) ≤ m := by
  rw [sInverse_def]; exact partialSumS_sSup_le m

/-- Stepping past `sInverse m` strictly exceeds `m`. -/
theorem lt_partialSumS_sInverse_succ (m : ℕ) : m < partialSumS (sInverse m + 1) := by
  rw [sInverse_def]; exact lt_partialSumS_sSup_succ m

/-- Galois threshold characterization `partialSumS k ≤ m ↔ k ≤ sInverse m`. -/
theorem partialSumS_le_iff_le_sInverse {k m : ℕ} : partialSumS k ≤ m ↔ k ≤ sInverse m := by
  rw [sInverse_def]; exact partialSumS_le_iff_le_sSup

/-- Monotonicity of `sInverse`. -/
theorem sInverse_mono : Monotone sInverse := fun _ _ hmn ↦
  partialSumS_le_iff_le_sInverse.mp (le_trans (partialSumS_sInverse_le _) hmn)

/-- Explicit `M`-evaluation `sInverse m = evalM (muDigits m)`. -/
theorem sInverse_eq_evalM_muDigits (m : ℕ) : sInverse m = evalM (muDigits m) := by
  rw [sInverse_def, sSup_partialSumS_le_eq_evalM_muDigits]

/-- For `m ≤ 4`, `sInverse m = 0`. -/
theorem sInverse_of_le_four {m : ℕ} (hm : m ≤ 4) : sInverse m = 0 := by
  rw [sInverse_eq_evalM_muDigits, muDigits_of_le_four hm, evalM_nil]

@[simp]
theorem sInverse_zero : sInverse 0 = 0 := sInverse_of_le_four (by omega)

/-- Identification `kMax h = sInverse (2 ^ h)`. -/
theorem kMax_eq_sInverse_two_pow (h : ℕ) : kMax h = sInverse (2 ^ h) := by
  rw [kMax_def, sInverse_def]

/-- For `m ≤ 4`, `phiSeq m = 0`. -/
theorem phiSeq_of_le_four {m : ℕ} (hm : m ≤ 4) : phiSeq m = 0 := by
  rw [phiSeq_def, muDigits_of_le_four hm, listSum_nil]

@[simp]
theorem phiSeq_zero : phiSeq 0 = 0 := phiSeq_of_le_four (by omega)

/-- At a single `μ`-number `muNum ℓ` (`1 ≤ ℓ`), `phiSeq (muNum ℓ) = 1`. -/
theorem phiSeq_muNum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : phiSeq (muNum ℓ) = 1 := by
  have hm5 : 5 ≤ muNum ℓ := five_le_muNum hℓ
  rw [phiSeq_def, listSum_muDigits_of_lt_two_mul hℓ le_rfl (by omega), Nat.sub_self,
    muDigits_zero, listSum_nil, zero_add]

/-- At `2 * muNum ℓ` (`1 ≤ ℓ`), `phiSeq (2 * muNum ℓ) = 2`. -/
theorem phiSeq_two_mul_muNum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : phiSeq (2 * muNum ℓ) = 2 := by
  have hval : IsValidMuExpansion 0 (List.replicate (ℓ - 1) 0 ++ [2]) := by
    rw [isValidMuExpansion_def, isValidMDigits_def]
    refine ⟨by omega, ⟨fun d hd ↦ ?_, fun _ ↦ by simp, fun i j _ hj hij _ ↦ ?_⟩, fun _ ↦ rfl⟩
    · rw [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · rw [List.mem_replicate] at hd; omega
      · omega
    · rw [List.length_append, List.length_replicate, List.length_singleton] at hj
      have hi_lt : i < ℓ - 1 := by omega
      rw [List.getElem_append_left (by simpa using hi_lt), List.getElem_replicate]
  have heval : 0 + evalMu (List.replicate (ℓ - 1) 0 ++ [2]) = 2 * muNum ℓ := by
    rw [zero_add, evalMu_replicate_zero_append_singleton, Nat.sub_add_cancel hℓ]
  rw [phiSeq_def, ← (muExpansion_unique hval heval).2, listSum_append, listSum_replicate,
    mul_zero, zero_add, listSum_singleton]

/-- Greedy subtraction step for `phiSeq` when `1 ≤ ℓ` and `muNum ℓ ≤ n < 2 * muNum ℓ`. -/
theorem phiSeq_of_lt_two_mul {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hle : muNum ℓ ≤ n)
    (hlt : n < 2 * muNum ℓ) : phiSeq n = phiSeq (n - muNum ℓ) + 1 := by
  rw [phiSeq_def, phiSeq_def, listSum_muDigits_of_lt_two_mul hℓ hle hlt]

/-- Concrete `μ`-digit sum `phiSeq 236 = 4` (`236 = 2 μ_2 + μ_3 + μ_6`). -/
theorem phiSeq_236 : phiSeq 236 = 4 := by
  have hval : IsValidMuExpansion 0 [0, 2, 1, 0, 0, 1] := by
    rw [isValidMuExpansion_def, isValidMDigits_def]
    refine ⟨by omega, ⟨fun d hd ↦ ?_, fun _ ↦ by simp, fun i j hi hj hij hj2 ↦ ?_⟩, fun _ ↦ rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    · simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases j <;> simp at hj2
      interval_cases i; rfl
  have heval : 0 + evalMu [0, 2, 1, 0, 0, 1] = 236 := by
    rw [zero_add, evalMu_def]; simp [Finset.sum_range_succ, muNum_succ]
  rw [phiSeq_def, ← (muExpansion_unique hval heval).2]; simp

/-- Concrete `μ`-digit sum `phiSeq 253 = 3` (`253 = 4 + μ_2 + μ_4 + μ_6`). -/
theorem phiSeq_253 : phiSeq 253 = 3 := by
  have hval : IsValidMuExpansion 4 [0, 1, 0, 1, 0, 1] := by
    rw [isValidMuExpansion_def, isValidMDigits_def]
    refine ⟨by omega, ⟨fun d hd ↦ ?_, fun _ ↦ by simp, fun i j hi hj _ hj2 ↦ ?_⟩,
      fun h ↦ by simp at h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    · simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases j <;> simp at hj2
  have heval : 4 + evalMu [0, 1, 0, 1, 0, 1] = 253 := by
    rw [evalMu_def]; simp [Finset.sum_range_succ, muNum_succ]
  rw [phiSeq_def, ← (muExpansion_unique hval heval).2]; simp

/-- Exact additive decomposition `m = muRem m + 3 * sInverse m + 2 * phiSeq m`. -/
theorem eq_muRem_add_three_mul_sInverse_add_two_mul_phiSeq (m : ℕ) :
    m = muRem m + 3 * sInverse m + 2 * phiSeq m := by
  have hrem := muRem_add_evalMu_muDigits m
  have hsub := sub_muRem_eq_three_mul_sSup_add_two_mul_listSum m
  rw [← sInverse_def, ← phiSeq_def] at hsub; omega

/-- Exact subtraction formula `m - muRem m = 3 * sInverse m + 2 * phiSeq m`. -/
theorem sub_muRem_eq_three_mul_sInverse_add_two_mul_phiSeq (m : ℕ) :
    m - muRem m = 3 * sInverse m + 2 * phiSeq m := by
  rw [sInverse_def, phiSeq_def]; exact sub_muRem_eq_three_mul_sSup_add_two_mul_listSum m

/-- Remainder relation for `sInverse`: for every `m`, there exists `r ∈ {0, 1, 2, 3, 4}` with
`m - r = 3 * sInverse m + 2 * phiSeq m`. -/
theorem exists_rem_sInverse (m : ℕ) :
    ∃ r : ℕ, r ≤ 4 ∧ m - r = 3 * sInverse m + 2 * phiSeq m :=
  ⟨muRem m, muRem_le_four m, sub_muRem_eq_three_mul_sInverse_add_two_mul_phiSeq m⟩

/-- Non-truncating form of `exists_rem_sInverse` recording `r ≤ m` explicitly. -/
theorem exists_rem_le_sInverse (m : ℕ) :
    ∃ r : ℕ, r ≤ 4 ∧ r ≤ m ∧ m - r = 3 * sInverse m + 2 * phiSeq m := by
  refine ⟨muRem m, muRem_le_four m, ?_, sub_muRem_eq_three_mul_sInverse_add_two_mul_phiSeq m⟩
  have h := eq_muRem_add_three_mul_sInverse_add_two_mul_phiSeq m; omega

/-- Exact real expression for `kMax h` in terms of `phiSeq (2 ^ h)` and `muRem (2 ^ h)`. -/
theorem kMax_cast_eq_sub_muRem (h : ℕ) :
    (kMax h : ℝ) =
      (2 : ℝ) ^ h / 3 - 2 * (phiSeq (2 ^ h) : ℝ) / 3 - (muRem (2 ^ h) : ℝ) / 3 := by
  have hnat := eq_muRem_add_three_mul_sInverse_add_two_mul_phiSeq (2 ^ h)
  rw [← kMax_eq_sInverse_two_pow] at hnat
  have hreal : ((2 ^ h : ℕ) : ℝ) =
      (muRem (2 ^ h) : ℝ) + 3 * (kMax h : ℝ) + 2 * (phiSeq (2 ^ h) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_pow, Nat.cast_ofNat] at hreal; linarith

/-- For every `h`, there exists `r ∈ {0, 1, 2, 3, 4}` such that
`kMax h = 2^h / 3 - 2 φ(2^h) / 3 - r / 3`. -/
theorem exists_rem_kMax_cast_eq (h : ℕ) :
    ∃ r : ℕ, r ≤ 4 ∧
      (kMax h : ℝ) = (2 : ℝ) ^ h / 3 - 2 * (phiSeq (2 ^ h) : ℝ) / 3 - (r : ℝ) / 3 :=
  ⟨muRem (2 ^ h), muRem_le_four (2 ^ h), kMax_cast_eq_sub_muRem h⟩

/-! ### Base-2 logarithm helpers, root `xStar`, and ceiling threshold `jStar` -/

private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma logb_two_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x :=
  Real.logb_pos (by norm_num) hx

private lemma logb_two_add_two_pos (h : ℕ) : 0 < Real.logb 2 ((h : ℝ) + 2) :=
  logb_two_pos_of_one_lt (by linarith [Nat.cast_nonneg (α := ℝ) h])

private lemma le_logb_two_iff_two_pow_le {n : ℕ} {y : ℝ} (hy : 0 < y) :
    (n : ℝ) ≤ Real.logb 2 y ↔ (2 : ℝ) ^ n ≤ y := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) hy, Real.rpow_natCast]

private lemma logb_two_le_iff_le_two_pow {x : ℝ} {n : ℕ} (hx : 0 < x) :
    Real.logb 2 x ≤ (n : ℝ) ↔ x ≤ (2 : ℝ) ^ n := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]

/-- Discrete threshold `j^*(h) = min {j : 2^(h - 2j - 1) - 1 ≤ j}` governing the bottom-layer
subtractions in the `μ`-expansion of `2^h`. -/
noncomputable def jStar (h : ℕ) : ℕ :=
  sInf {j : ℕ | 2 ^ (h - 2 * j - 1) - 1 ≤ j}

theorem jStar_def (h : ℕ) : jStar h = sInf {j : ℕ | 2 ^ (h - 2 * j - 1) - 1 ≤ j} := by rfl

private lemma jStar_set_nonempty (h : ℕ) : {j : ℕ | 2 ^ (h - 2 * j - 1) - 1 ≤ j}.Nonempty :=
  ⟨h, by have h0 : h - 2 * h - 1 = 0 := by omega
         simp [h0]⟩

/-- Defining lower bound `2 ^ (h - 2 * jStar h - 1) - 1 ≤ jStar h`. -/
theorem two_pow_sub_one_le_jStar (h : ℕ) : 2 ^ (h - 2 * jStar h - 1) - 1 ≤ jStar h := by
  rw [jStar_def]; exact Nat.sInf_mem (jStar_set_nonempty h)

/-- Minimality of `jStar h` among all `j` satisfying `2 ^ (h - 2 * j - 1) - 1 ≤ j`. -/
theorem jStar_le_of_le {h j : ℕ} (hj : 2 ^ (h - 2 * j - 1) - 1 ≤ j) : jStar h ≤ j := by
  rw [jStar_def]; exact Nat.sInf_le hj

/-- Every `j < jStar h` violates the stopping inequality: `j < 2 ^ (h - 2 * j - 1) - 1`. -/
theorem lt_two_pow_sub_one_of_lt_jStar {h j : ℕ} (hj : j < jStar h) :
    j < 2 ^ (h - 2 * j - 1) - 1 := by
  by_contra hge; push Not at hge; exact absurd (jStar_le_of_le hge) (by omega)

/-- Exact characterization of `jStar h` by its stopping inequality and minimality. -/
theorem eq_jStar_iff {h j : ℕ} :
    j = jStar h ↔
      2 ^ (h - 2 * j - 1) - 1 ≤ j ∧ ∀ i < j, i < 2 ^ (h - 2 * i - 1) - 1 := by
  refine ⟨?_, fun ⟨hle, hmin⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨two_pow_sub_one_le_jStar h, fun _ hi ↦ lt_two_pow_sub_one_of_lt_jStar hi⟩
  · have hj1 : jStar h ≤ j := jStar_le_of_le hle
    by_contra hne
    have hbad := hmin (jStar h) (by omega)
    have hgood := two_pow_sub_one_le_jStar h; omega

/-- Upper bound `2 * jStar h ≤ h` valid for every `h : ℕ`. -/
theorem two_mul_jStar_le (h : ℕ) : 2 * jStar h ≤ h := by
  have hj : jStar h ≤ h / 2 := jStar_le_of_le (by
    have h0 : h - 2 * (h / 2) - 1 = 0 := by omega
    simp [h0])
  omega

/-- For `2 ≤ h`, `1 ≤ jStar h`. -/
theorem one_le_jStar {h : ℕ} (hh : 2 ≤ h) : 1 ≤ jStar h := by
  by_contra hlt
  have hj0 : jStar h = 0 := by omega
  have hmem := two_pow_sub_one_le_jStar h
  rw [hj0] at hmem; simp only [mul_zero, tsub_zero] at hmem
  have hpow : 2 ^ 1 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  norm_num at hpow; omega

private noncomputable def rootEqFun (h : ℕ) (x : ℝ) : ℝ :=
  (h : ℝ) - 2 * x - 1 - Real.logb 2 (x + 1)

private lemma rootEqFun_strictAntiOn (h : ℕ) : StrictAntiOn (rootEqFun h) (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hlog : Real.logb 2 (x + 1) < Real.logb 2 (y + 1) :=
    Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
  dsimp [rootEqFun]; linarith

private lemma exists_rootEqFun_eq_zero {h : ℕ} (hh : 2 ≤ h) :
    ∃ x ∈ Set.Icc (0 : ℝ) h, rootEqFun h x = 0 := by
  have hcont : ContinuousOn (rootEqFun h) (Set.Icc 0 h) := by
    change ContinuousOn (fun x : ℝ ↦ (h : ℝ) - 2 * x - 1 - Real.log (x + 1) / Real.log 2)
      (Set.Icc 0 h)
    refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.sub continuousOn_const
      (continuousOn_const.mul continuousOn_id)) continuousOn_const) ?_
    refine ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ ne_of_gt (Real.log_pos (by norm_num))
    exact (continuousOn_id.add continuousOn_const).log fun x hx ↦
      ne_of_gt (by dsimp; linarith [hx.1])
  have h0 : 0 ≤ rootEqFun h 0 := by
    dsimp [rootEqFun]; rw [zero_add, Real.logb_one]
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hh_val : rootEqFun h h ≤ 0 := by
    dsimp [rootEqFun]
    linarith [Real.logb_nonneg (b := 2) (by norm_num) (by linarith : (1 : ℝ) ≤ (h : ℝ) + 1)]
  exact intermediate_value_Icc' (by positivity) hcont ⟨hh_val, h0⟩

/-- Unique root `x^*(h)` of `h - 2 x - 1 - log₂(x + 1) = 0` on `(-1, ∞)` for `2 ≤ h`
(and `0` for `h < 2`). -/
noncomputable def xStar (h : ℕ) : ℝ :=
  if hh : 2 ≤ h then (exists_rootEqFun_eq_zero hh).choose else 0

/-- Defining equation `h - 2 x^*(h) - 1 - log₂(x^*(h) + 1) = 0` for `2 ≤ h`. -/
theorem xStar_spec {h : ℕ} (hh : 2 ≤ h) :
    (h : ℝ) - 2 * xStar h - 1 - Real.logb 2 (xStar h + 1) = 0 := by
  dsimp [xStar]; simp only [hh, ↓reduceDIte]
  exact (exists_rootEqFun_eq_zero hh).choose_spec.2

/-- Nonnegativity `0 ≤ xStar h` for all `h`. -/
theorem xStar_nonneg (h : ℕ) : 0 ≤ xStar h := by
  dsimp [xStar]; split_ifs with hh
  · exact (exists_rootEqFun_eq_zero hh).choose_spec.1.1
  · exact le_rfl

/-- Strict positivity `0 < xStar h` for `2 ≤ h`. -/
theorem xStar_pos {h : ℕ} (hh : 2 ≤ h) : 0 < xStar h := by
  rcases eq_or_lt_of_le (xStar_nonneg h) with heq | hlt
  · exfalso
    have hspec := xStar_spec hh
    rw [← heq, mul_zero, sub_zero, zero_add, Real.logb_one, sub_zero] at hspec
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  · exact hlt

/-- Uniqueness of `xStar h` on `(-1, ∞)` for `2 ≤ h`. -/
theorem eq_xStar_of_root {h : ℕ} {x : ℝ} (hh : 2 ≤ h) (hx : -1 < x)
    (heq : (h : ℝ) - 2 * x - 1 - Real.logb 2 (x + 1) = 0) : x = xStar h := by
  have hxStar_mem : xStar h ∈ Set.Ioi (-1 : ℝ) := by rw [Set.mem_Ioi]; linarith [xStar_nonneg h]
  have heq' : rootEqFun h x = rootEqFun h (xStar h) := by
    dsimp [rootEqFun]; rw [heq, xStar_spec hh]
  rcases lt_trichotomy x (xStar h) with hlt | rfl | hgt
  · linarith [rootEqFun_strictAntiOn h hx hxStar_mem hlt]
  · rfl
  · linarith [rootEqFun_strictAntiOn h hxStar_mem hx hgt]

/-- Equivalence `⌈x^*(h)⌉₊ = jStar h` between the analytic ceiling and discrete threshold. -/
theorem natCeil_xStar_eq_jStar {h : ℕ} (hh : 2 ≤ h) : ⌈xStar h⌉₊ = jStar h := by
  have hiff : ∀ j : ℕ, ⌈xStar h⌉₊ ≤ j ↔ 2 ^ (h - 2 * j - 1) - 1 ≤ j := fun j ↦ by
    rw [Nat.ceil_le]
    have hx_mem : xStar h ∈ Set.Ioi (-1 : ℝ) := by rw [Set.mem_Ioi]; linarith [xStar_nonneg h]
    have hj_mem : (j : ℝ) ∈ Set.Ioi (-1 : ℝ) := by
      rw [Set.mem_Ioi]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hmon : xStar h ≤ (j : ℝ) ↔ rootEqFun h (j : ℝ) ≤ 0 := by
      rw [← xStar_spec hh]
      change xStar h ≤ (j : ℝ) ↔ rootEqFun h (j : ℝ) ≤ rootEqFun h (xStar h)
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · rcases eq_or_lt_of_le hle with hEq | hlt
        · rw [hEq]
        · exact (rootEqFun_strictAntiOn h hx_mem hj_mem hlt).le
      · by_contra hgt; push Not at hgt
        linarith [rootEqFun_strictAntiOn h hj_mem hx_mem hgt]
    rw [hmon]; dsimp [rootEqFun]
    rw [sub_le_iff_le_add, zero_add,
      Real.le_logb_iff_rpow_le (by norm_num) (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    rcases le_or_gt (2 * j + 1) h with hle_h | hgt_h
    · have hexp : (h : ℝ) - 2 * (j : ℝ) - 1 = ((h - 2 * j - 1 : ℕ) : ℝ) := by
        have hsum : h - 2 * j - 1 + (2 * j + 1) = h := by omega
        have hc : ((h - 2 * j - 1 : ℕ) : ℝ) + (2 * (j : ℝ) + 1) = (h : ℝ) := by
          exact_mod_cast hsum
        linarith
      rw [hexp, Real.rpow_natCast]
      refine ⟨fun hr ↦ ?_, fun hn ↦ ?_⟩
      · have hn : 2 ^ (h - 2 * j - 1) ≤ j + 1 := by exact_mod_cast hr
        omega
      · exact_mod_cast (by omega : 2 ^ (h - 2 * j - 1) ≤ j + 1)
    · have hsub0 : h - 2 * j - 1 = 0 := by omega
      rw [hsub0]; simp only [pow_zero, tsub_self, zero_le, iff_true]
      have hexp_neg : (h : ℝ) - 2 * (j : ℝ) - 1 ≤ 0 := by
        have hgt_real : (h : ℝ) < 2 * (j : ℝ) + 1 := by exact_mod_cast hgt_h
        linarith
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hexp_neg]
  exact le_antisymm ((hiff (jStar h)).mpr (two_pow_sub_one_le_jStar h))
    (jStar_le_of_le ((hiff ⌈xStar h⌉₊).mp le_rfl))

/-- Logarithmic lower bound `(h + 2) / 2 - log₂(h + 2) / 2 ≤ jStar h + 1`. -/
theorem half_add_two_sub_logb_le_jStar_add_one (h : ℕ) :
    ((h : ℝ) + 2) / 2 - Real.logb 2 ((h : ℝ) + 2) / 2 ≤ (jStar h : ℝ) + 1 := by
  have hj2 : 2 * jStar h ≤ h := two_mul_jStar_le h
  rcases eq_or_lt_of_le hj2 with heq | hlt
  · have hcast : 2 * (jStar h : ℝ) = (h : ℝ) := by exact_mod_cast heq
    linarith [logb_two_add_two_pos h]
  · have hmem : 2 ^ (h - 2 * jStar h - 1) ≤ jStar h + 1 := by
      have := two_pow_sub_one_le_jStar h; omega
    have hpow_nat : 2 ^ (h - 2 * jStar h) ≤ h + 2 := by
      have hexp : h - 2 * jStar h = (h - 2 * jStar h - 1) + 1 := by omega
      have hmul : 2 ^ (h - 2 * jStar h) = 2 * 2 ^ (h - 2 * jStar h - 1) := by
        conv_lhs => rw [hexp, pow_succ']
      omega
    have hpow_real : (2 : ℝ) ^ (h - 2 * jStar h) ≤ (h : ℝ) + 2 := by exact_mod_cast hpow_nat
    have hlog :=
      (le_logb_two_iff_two_pow_le (by positivity : (0 : ℝ) < (h : ℝ) + 2)).mpr hpow_real
    rw [Nat.cast_sub hj2, Nat.cast_mul, Nat.cast_ofNat] at hlog
    linarith

/-! ### Successive `μ`-subtractions from `2^h` and digit-sum bounds -/

/-- Exact algebraic identity `2^h = ∑_{i=1}^j μ_{h - 2i} + (2^(h - 2j) + j)` for `2 * j ≤ h`. -/
theorem sum_muNum_add_two_pow_eq {h j : ℕ} (hj : 2 * j ≤ h) :
    (∑ i ∈ Finset.Icc 1 j, muNum (h - 2 * i)) + (2 ^ (h - 2 * j) + j) = 2 ^ h := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
    set m := h - 2 * (j + 1)
    have hm2 : h - 2 * j = m + 2 := by omega
    rw [hm2, muNum_eq_two_pow m]
    have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow_m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

/-- Subtraction form `2^h - ∑_{i=1}^j μ_{h - 2i} = 2^(h - 2j) + j` for `2 * j ≤ h`. -/
theorem two_pow_sub_sum_muNum {h j : ℕ} (hj : 2 * j ≤ h) :
    2 ^ h - ∑ i ∈ Finset.Icc 1 j, muNum (h - 2 * i) = 2 ^ (h - 2 * j) + j := by
  rw [← sum_muNum_add_two_pow_eq hj, Nat.add_sub_cancel_left]

/-- Greedy `phiSeq` invariant across `j` successive `μ`-subtractions from `2^h`: whenever
`2 * j < h` and `j + 2 ≤ 2 ^ (h - 2 * j + 1)`,
`phiSeq (2 ^ h) = j + phiSeq (2 ^ (h - 2 * j) + j)`. -/
theorem phiSeq_two_pow_eq_add_phiSeq {h j : ℕ} (hj : 2 * j < h)
    (hbound : j + 2 ≤ 2 ^ (h - 2 * j + 1)) :
    phiSeq (2 ^ h) = j + phiSeq (2 ^ (h - 2 * j) + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow_mono : 2 ^ (h - 2 * (j + 1) + 1) ≤ 2 ^ (h - 2 * j + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [ih (by omega) (by omega)]
    set ℓ := h - 2 * (j + 1)
    have hℓ1 : 1 ≤ ℓ := by omega
    have hprev_exp : h - 2 * j = ℓ + 2 := by omega
    have hbound_ℓ : j + 3 ≤ 2 ^ (ℓ + 1) := by
      have hexp : h - 2 * (j + 1) + 1 = ℓ + 1 := by omega
      simpa [hexp] using hbound
    have hpow1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have h2_ℓ1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
    have h2_ℓ2 : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by ring
    have hmu_eq : muNum ℓ = 3 * 2 ^ ℓ - 1 := by rw [muNum_eq_two_pow]; omega
    have hle : muNum ℓ ≤ 2 ^ (h - 2 * j) + j := by rw [hprev_exp]; omega
    have hlt : 2 ^ (h - 2 * j) + j < 2 * muNum ℓ := by rw [hprev_exp]; omega
    have hsub : 2 ^ (h - 2 * j) + j - muNum ℓ = 2 ^ ℓ + (j + 1) := by rw [hprev_exp]; omega
    rw [phiSeq_of_lt_two_mul hℓ1 hle hlt, hsub]; omega

private lemma listSum_le_length_add_one_of_admissible {ε : List ℕ} (hε : IsAdmissibleMDigits ε) :
    listSum ε ≤ ε.length + 1 := by
  induction ε using List.reverseRecOn with
  | nil => simp
  | append_singleton init d ih =>
    have hinit : IsAdmissibleMDigits init := isAdmissibleMDigits_of_append_singleton hε
    have hd : d ≤ 2 := (isAdmissibleMDigits_def _).mp hε |>.1 d (by simp)
    rw [listSum_append, listSum_singleton, List.length_append, List.length_singleton]
    rcases eq_or_lt_of_le hd with rfl | hd1
    · rw [eq_replicate_zero_of_append_two hε, listSum_replicate, mul_zero]; omega
    · have hle := ih hinit; omega

/-- Digit-sum bound `phiSeq n ≤ m` whenever `1 ≤ m` and `n ≤ muNum m`. -/
theorem phiSeq_le_of_le_muNum {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ muNum m) : phiSeq n ≤ m := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [phiSeq_muNum hm]; exact hm
  · by_cases hn4 : n ≤ 4
    · rw [phiSeq_of_le_four hn4]; omega
    · have hadm : IsAdmissibleMDigits (muDigits n) :=
        ((isValidMuExpansion_def _ _).mp (isValidMuExpansion_muDigits n)).2.1.admissible
      have hsum := listSum_le_length_add_one_of_admissible hadm
      rw [← phiSeq_def, length_muDigits] at hsum
      have hidx : muMaxIndex n ≤ m - 1 := by
        by_contra hgt
        have hmu_le : muNum m ≤ n := (le_muMaxIndex_iff hm).mp (by omega)
        omega
      omega

/-- For `8 ≤ h`, the `(jStar h + 1)`-st `μ`-index `h - 2 * jStar h - 1` is at least `1`. -/
theorem one_le_bottomIndex {h : ℕ} (hh : 8 ≤ h) : 1 ≤ h - 2 * jStar h - 1 := by
  have hj1 : 1 ≤ jStar h := one_le_jStar (by omega)
  have hprev := lt_two_pow_sub_one_of_lt_jStar (h := h) (j := jStar h - 1) (by omega)
  by_contra hlt1
  have hpow_le : 2 ^ (h - 2 * (jStar h - 1) - 1) ≤ 2 ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Sandwich `jStar h + 1 ≤ phiSeq (2 ^ h) ≤ h - jStar h` for all `8 ≤ h`. -/
theorem jStar_add_one_le_and_phiSeq_two_pow_le {h : ℕ} (hh : 8 ≤ h) :
    jStar h + 1 ≤ phiSeq (2 ^ h) ∧ phiSeq (2 ^ h) ≤ h - jStar h := by
  set j := jStar h
  have hj1 : 1 ≤ j := one_le_jStar (by omega)
  have hm1 : 1 ≤ h - 2 * j - 1 := one_le_bottomIndex hh
  set m := h - 2 * j - 1
  have hm_eq : h - 2 * j = m + 1 := by omega
  have hprev : j - 1 < 2 ^ (m + 2) - 1 := by
    have hp := lt_two_pow_sub_one_of_lt_jStar (h := h) (j := j - 1) (by omega)
    rwa [show h - 2 * (j - 1) - 1 = m + 2 by omega] at hp
  have hj_upper : j + 1 ≤ 2 ^ (m + 2) := by omega
  have hj_lower : 2 ^ m - 1 ≤ j := two_pow_sub_one_le_jStar h
  have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rcases eq_or_lt_of_le hj_upper with hj_eq | hj_lt
  · have hprev_bound : (j - 1) + 2 ≤ 2 ^ (h - 2 * (j - 1) + 1) := by
      have hpow_le : 2 ^ (m + 2) ≤ 2 ^ (h - 2 * (j - 1) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hstep := phiSeq_two_pow_eq_add_phiSeq (h := h) (j := j - 1) (by omega) hprev_bound
    have hrem : 2 ^ (h - 2 * (j - 1)) + (j - 1) = 2 * muNum (m + 1) := by
      rw [show h - 2 * (j - 1) = m + 3 by omega, muNum_eq_two_pow (m + 1)]
      have h1 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
      have h2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [hrem, phiSeq_two_mul_muNum (by omega)] at hstep; omega
  · have hj_bound : j + 2 ≤ 2 ^ (h - 2 * j + 1) := by
      rw [show h - 2 * j + 1 = m + 2 by omega]; omega
    rw [phiSeq_two_pow_eq_add_phiSeq (by omega) hj_bound, hm_eq]
    have h2_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2_m2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    have hmu_eq : muNum m = 3 * 2 ^ m - 1 := by rw [muNum_eq_two_pow]; omega
    have hle_mu : muNum m ≤ 2 ^ (m + 1) + j := by omega
    have hle_2mu : 2 ^ (m + 1) + j ≤ 2 * muNum m := by omega
    rcases eq_or_lt_of_le hle_2mu with heq2 | hlt2
    · rw [heq2, phiSeq_two_mul_muNum hm1]; omega
    · rw [phiSeq_of_lt_two_mul hm1 hle_mu hlt2]
      have hpA : phiSeq (2 ^ (m + 1) + j - muNum m) ≤ m :=
        phiSeq_le_of_le_muNum hm1 (by omega)
      omega

/-! ### Oscillatory sequence `alphaSeq`, pointwise bounds, and small-`h` counterexamples -/

/-- Third-order oscillatory sequence `α(h) = (2 φ(2^h) - (h + 2)) / log₂(h + 2)`. -/
noncomputable def alphaSeq (h : ℕ) : ℝ :=
  (2 * (phiSeq (2 ^ h) : ℝ) - ((h : ℝ) + 2)) / Real.logb 2 ((h : ℝ) + 2)

theorem alphaSeq_def (h : ℕ) :
    alphaSeq h = (2 * (phiSeq (2 ^ h) : ℝ) - ((h : ℝ) + 2)) / Real.logb 2 ((h : ℝ) + 2) := by
  rfl

private lemma phiSeq_eight : phiSeq 8 = 1 := by
  have h := phiSeq_of_lt_two_mul (ℓ := 1) (n := 8) le_rfl (by simp) (by simp)
  rw [muNum_one] at h; rw [h, phiSeq_of_le_four (by omega)]

private lemma phiSeq_sixteen : phiSeq 16 = 2 := by
  have hmu2 : muNum 2 = 11 := by rw [muNum_succ, muNum_one]
  have h := phiSeq_of_lt_two_mul (ℓ := 2) (n := 16) (by omega) (by omega) (by omega)
  rw [h, hmu2, show 16 - 11 = muNum 1 by rw [muNum_one], phiSeq_muNum le_rfl]

private lemma phiSeq_thirty_two : phiSeq 32 = 2 := by
  have hmu3 : muNum 3 = 23 := by rw [muNum_succ, muNum_succ, muNum_one]
  have h1 := phiSeq_of_lt_two_mul (ℓ := 3) (n := 32) (by omega) (by omega) (by omega)
  have h2 := phiSeq_of_lt_two_mul (ℓ := 1) (n := 9) le_rfl (by simp) (by simp)
  rw [muNum_one] at h2
  rw [h1, hmu3, (by omega : 32 - 23 = 9), h2, phiSeq_of_le_four (by omega)]

private lemma phiSeq_sixty_four : phiSeq 64 = 3 := by
  have hmu4 : muNum 4 = 47 := by rw [muNum_succ, muNum_succ, muNum_succ, muNum_one]
  have hmu2 : muNum 2 = 11 := by rw [muNum_succ, muNum_one]
  have h1 := phiSeq_of_lt_two_mul (ℓ := 4) (n := 64) (by omega) (by omega) (by omega)
  have h2 := phiSeq_of_lt_two_mul (ℓ := 2) (n := 17) (by omega) (by omega) (by omega)
  have h3 := phiSeq_of_lt_two_mul (ℓ := 1) (n := 6) le_rfl (by simp) (by simp)
  rw [muNum_one] at h3
  rw [h1, hmu4, (by omega : 64 - 47 = 17), h2, hmu2, (by omega : 17 - 11 = 6), h3,
    phiSeq_of_le_four (by omega)]

private lemma phiSeq_128 : phiSeq 128 = 4 := by
  have hmu5 : muNum 5 = 95 := by rw [muNum_succ, muNum_succ, muNum_succ, muNum_succ, muNum_one]
  have hmu3 : muNum 3 = 23 := by rw [muNum_succ, muNum_succ, muNum_one]
  have h1 := phiSeq_of_lt_two_mul (ℓ := 5) (n := 128) (by omega) (by omega) (by omega)
  have h2 := phiSeq_of_lt_two_mul (ℓ := 3) (n := 33) (by omega) (by omega) (by omega)
  rw [h1, hmu5, (by omega : 128 - 95 = 33), h2, hmu3, (by simp : 33 - 23 = 2 * muNum 1),
    phiSeq_two_mul_muNum le_rfl]

/-- Exact value `alphaSeq 2 = -2`. -/
theorem alphaSeq_two : alphaSeq 2 = -2 := by
  rw [alphaSeq_def, show phiSeq (2 ^ 2) = 0 from phiSeq_of_le_four (by norm_num)]
  push_cast
  have hlog : Real.logb 2 (2 + 2) = 2 := by
    rw [(by norm_num : (2 : ℝ) + 2 = (2 : ℝ) ^ (2 : ℕ)), logb_two_pow]; norm_num
  rw [hlog]; norm_num

/-- Counterexample at `h = 2`: `alphaSeq 2 < -1`. -/
theorem alphaSeq_two_lt_neg_one : alphaSeq 2 < -1 := by
  rw [alphaSeq_two]; norm_num

/-- Counterexample at `h = 3`: `alphaSeq 3 < -1` (`phiSeq 8 = 1` and `log₂ 5 < 3`). -/
theorem alphaSeq_three_lt_neg_one : alphaSeq 3 < -1 := by
  rw [alphaSeq_def, div_lt_iff₀ (logb_two_add_two_pos 3), (by norm_num : 2 ^ 3 = 8), phiSeq_eight]
  push_cast
  have hlt3 : Real.logb 2 (3 + 2) < 3 := by
    have h8 : Real.logb 2 (3 + 2) < Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    simpa [logb_two_pow] using h8
  linarith

/-- At `h = 4`, `-1 ≤ alphaSeq 4`. -/
theorem neg_one_le_alphaSeq_four : -1 ≤ alphaSeq 4 := by
  rw [alphaSeq_def, le_div_iff₀ (logb_two_add_two_pos 4), (by norm_num : 2 ^ 4 = 16),
    phiSeq_sixteen]
  push_cast
  have hge2 : (2 : ℝ) ≤ Real.logb 2 (4 + 2) := by
    have h := (le_logb_two_iff_two_pow_le (n := 2) (by norm_num : (0 : ℝ) < 4 + 2)).mpr
      (by norm_num)
    simpa using h
  linarith

/-- Counterexample at `h = 5`: `alphaSeq 5 < -1` (`phiSeq 32 = 2` and `log₂ 7 < 3`). -/
theorem alphaSeq_five_lt_neg_one : alphaSeq 5 < -1 := by
  rw [alphaSeq_def, div_lt_iff₀ (logb_two_add_two_pos 5), (by norm_num : 2 ^ 5 = 32),
    phiSeq_thirty_two]
  push_cast
  have hlt3 : Real.logb 2 (5 + 2) < 3 := by
    have h8 : Real.logb 2 (5 + 2) < Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    simpa [logb_two_pow] using h8
  linarith

/-- Pointwise lower bound `-1 ≤ alphaSeq h` for all `6 ≤ h`. -/
theorem neg_one_le_alphaSeq {h : ℕ} (hh : 6 ≤ h) : -1 ≤ alphaSeq h := by
  have hpos : 0 < Real.logb 2 ((h : ℝ) + 2) := logb_two_add_two_pos h
  rw [alphaSeq_def, le_div_iff₀ hpos]
  rcases (by omega : h = 6 ∨ h = 7 ∨ 8 ≤ h) with rfl | rfl | hh8
  · rw [(by norm_num : 2 ^ 6 = 64), phiSeq_sixty_four]; push_cast
    have hge3 : (3 : ℝ) ≤ Real.logb 2 (6 + 2) := by
      simpa using (le_logb_two_iff_two_pow_le (n := 3) (by norm_num : (0 : ℝ) < 6 + 2)).mpr
        (by norm_num)
    linarith
  · rw [(by norm_num : 2 ^ 7 = 128), phiSeq_128]; push_cast
    have hge3 : (3 : ℝ) ≤ Real.logb 2 (7 + 2) := by
      simpa using (le_logb_two_iff_two_pow_le (n := 3) (by norm_num : (0 : ℝ) < 7 + 2)).mpr
        (by norm_num)
    linarith
  · have hj_phi : ((jStar h : ℝ) + 1) ≤ (phiSeq (2 ^ h) : ℝ) := by
      exact_mod_cast (jStar_add_one_le_and_phiSeq_two_pow_le hh8).1
    linarith [half_add_two_sub_logb_le_jStar_add_one h]

/-- Pointwise lower bound `-1 ≤ alphaSeq h` for all `2 ≤ h` outside `{2, 3, 5}`. -/
theorem neg_one_le_alphaSeq_of_ne {h : ℕ} (hh : 2 ≤ h) (h2 : h ≠ 2) (h3 : h ≠ 3) (h5 : h ≠ 5) :
    -1 ≤ alphaSeq h := by
  rcases (by omega : h = 4 ∨ 6 ≤ h) with rfl | hh6
  · exact neg_one_le_alphaSeq_four
  · exact neg_one_le_alphaSeq hh6

/-- Exact characterization of `-1 ≤ alphaSeq h` for `2 ≤ h`. -/
theorem neg_one_le_alphaSeq_iff {h : ℕ} (hh : 2 ≤ h) :
    -1 ≤ alphaSeq h ↔ h = 4 ∨ 6 ≤ h := by
  refine ⟨fun hge ↦ ?_, ?_⟩
  · by_contra hnot
    rcases (by omega : h = 2 ∨ h = 3 ∨ h = 5) with rfl | rfl | rfl
    · linarith [alphaSeq_two_lt_neg_one]
    · linarith [alphaSeq_three_lt_neg_one]
    · linarith [alphaSeq_five_lt_neg_one]
  · rintro (rfl | hh6)
    · exact neg_one_le_alphaSeq_four
    · exact neg_one_le_alphaSeq hh6

/-- Pointwise upper bound `alphaSeq h ≤ 1` for all `2 ≤ h`. -/
theorem alphaSeq_le_one {h : ℕ} (hh : 2 ≤ h) : alphaSeq h ≤ 1 := by
  have hpos : 0 < Real.logb 2 ((h : ℝ) + 2) := logb_two_add_two_pos h
  rw [alphaSeq_def, div_le_iff₀ hpos]
  rcases lt_or_ge h 8 with hlt8 | hh8
  · interval_cases h
    · rw [show phiSeq (2 ^ 2) = 0 from phiSeq_of_le_four (by norm_num)]; push_cast at hpos ⊢
      linarith
    · rw [(by norm_num : 2 ^ 3 = 8), phiSeq_eight]; push_cast at hpos ⊢; linarith
    · rw [(by norm_num : 2 ^ 4 = 16), phiSeq_sixteen]; push_cast at hpos ⊢; linarith
    · rw [(by norm_num : 2 ^ 5 = 32), phiSeq_thirty_two]; push_cast at hpos ⊢; linarith
    · rw [(by norm_num : 2 ^ 6 = 64), phiSeq_sixty_four]; push_cast at hpos ⊢; linarith
    · rw [(by norm_num : 2 ^ 7 = 128), phiSeq_128]; push_cast at hpos ⊢; linarith
  · have hphi_le : (phiSeq (2 ^ h) : ℝ) ≤ (h : ℝ) - (jStar h : ℝ) := by
      have hnat := (jStar_add_one_le_and_phiSeq_two_pow_le hh8).2
      have hj_le : jStar h ≤ h := by have := two_mul_jStar_le h; omega
      have hcast : (phiSeq (2 ^ h) : ℝ) ≤ ((h - jStar h : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub hj_le] at hcast
    linarith [half_add_two_sub_logb_le_jStar_add_one h]

/-! ### Thin-tree and thick-tree families, `liminf`, and `limsup` -/

/-- Thin-tree height sequence `h_k = 2 ^ (k + 1) + k - 1`. -/
def thinH (k : ℕ) : ℕ :=
  2 ^ (k + 1) + k - 1

theorem thinH_def (k : ℕ) : thinH k = 2 ^ (k + 1) + k - 1 := by rfl

/-- Thin-tree subtraction count `j^*_k = 2 ^ k - 1`. -/
def thinJ (k : ℕ) : ℕ :=
  2 ^ k - 1

theorem thinJ_def (k : ℕ) : thinJ k = 2 ^ k - 1 := by rfl

/-- Exact subtraction identity `2^(thinH k) - ∑_{i=1}^{thinJ k} μ_{thinH k - 2i} =
μ_{thinH k - 2 thinJ k - 1}`. -/
theorem two_pow_thinH_sub_sum_muNum (k : ℕ) :
    2 ^ thinH k - ∑ i ∈ Finset.Icc 1 (thinJ k), muNum (thinH k - 2 * i) =
      muNum (thinH k - 2 * thinJ k - 1) := by
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hj_le : 2 * thinJ k ≤ thinH k := by rw [thinJ_def, thinH_def]; omega
  have hexp1 : thinH k - 2 * thinJ k = k + 1 := by rw [thinJ_def, thinH_def]; omega
  have hexp2 : thinH k - 2 * thinJ k - 1 = k := by rw [thinJ_def, thinH_def]; omega
  rw [two_pow_sub_sum_muNum hj_le, hexp2, hexp1, muNum_eq_two_pow, thinJ_def]; omega

/-- Exact `μ`-digit sum `phiSeq (2 ^ thinH k) = 2 ^ k` for `1 ≤ k`. -/
theorem phiSeq_two_pow_thinH {k : ℕ} (hk : 1 ≤ k) : phiSeq (2 ^ thinH k) = 2 ^ k := by
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpow3 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hj_lt : 2 * thinJ k < thinH k := by rw [thinJ_def, thinH_def]; omega
  have hexp : thinH k - 2 * thinJ k = k + 1 := by rw [thinJ_def, thinH_def]; omega
  have hbound : thinJ k + 2 ≤ 2 ^ (thinH k - 2 * thinJ k + 1) := by rw [hexp, thinJ_def]; omega
  rw [phiSeq_two_pow_eq_add_phiSeq hj_lt hbound, hexp]
  have hmu : 2 ^ (k + 1) + thinJ k = muNum k := by rw [thinJ_def, muNum_eq_two_pow]; omega
  rw [hmu, phiSeq_muNum hk, thinJ_def]; omega

private lemma tendsto_thinH_atTop : Tendsto thinH atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ ?_⟩
  rw [thinH_def]
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

private lemma tendsto_one_div_nat_add_two :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Along the thin-tree subsequence `thinH k`, `alphaSeq (thinH k) → -1` as `k → ∞`. -/
theorem tendsto_alphaSeq_thinH :
    Tendsto (fun k : ℕ ↦ alphaSeq (thinH k)) atTop (𝓝 (-1)) := by
  have h_upper : Tendsto (fun k : ℕ ↦ (-1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (-1)) := by
    simpa using tendsto_const_nhds.add tendsto_one_div_nat_add_two
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hnum_nat : thinH k + 2 = 2 ^ (k + 1) + k + 1 := by rw [thinH_def]; omega
    have hnum_cast : (thinH k : ℝ) + 2 = (2 : ℝ) ^ (k + 1) + (k : ℝ) + 1 := by
      exact_mod_cast hnum_nat
    have hphi : (phiSeq (2 ^ thinH k) : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast phiSeq_two_pow_thinH hk
    have hnum_sub : 2 * (phiSeq (2 ^ thinH k) : ℝ) - ((thinH k : ℝ) + 2) = -((k : ℝ) + 1) := by
      rw [hphi, hnum_cast]; ring
    have hlog_pos : 0 < Real.logb 2 ((thinH k : ℝ) + 2) := logb_two_add_two_pos (thinH k)
    have hlog_ge : (k : ℝ) + 1 ≤ Real.logb 2 ((thinH k : ℝ) + 2) := by
      have hk_nn : (0 : ℝ) ≤ k := by positivity
      have hle_pow : (2 : ℝ) ^ (k + 1) ≤ (thinH k : ℝ) + 2 := by rw [hnum_cast]; linarith
      simpa using (le_logb_two_iff_two_pow_le (n := k + 1) (by positivity)).mpr hle_pow
    rw [alphaSeq_def, le_div_iff₀ hlog_pos, hnum_sub]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hpow1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hk_lt : k + 1 ≤ 2 ^ (k + 1) := by have := @Nat.lt_two_pow_self (k + 1); omega
    have hnum_nat : thinH k + 2 = 2 ^ (k + 1) + k + 1 := by rw [thinH_def]; omega
    have hnum_cast : (thinH k : ℝ) + 2 = (2 : ℝ) ^ (k + 1) + (k : ℝ) + 1 := by
      exact_mod_cast hnum_nat
    have hphi : (phiSeq (2 ^ thinH k) : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast phiSeq_two_pow_thinH hk
    have hnum_sub : 2 * (phiSeq (2 ^ thinH k) : ℝ) - ((thinH k : ℝ) + 2) = -((k : ℝ) + 1) := by
      rw [hphi, hnum_cast]; ring
    have hlog_pos : 0 < Real.logb 2 ((thinH k : ℝ) + 2) := logb_two_add_two_pos (thinH k)
    have hlog_le : Real.logb 2 ((thinH k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      have hnat : thinH k + 2 ≤ 2 ^ (k + 2) := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      have hle_pow : (thinH k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast hnat
      simpa [Nat.cast_add] using
        (logb_two_le_iff_le_two_pow (n := k + 2) (by positivity)).mpr hle_pow
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv_eq : (-1 : ℝ) + 1 / ((k : ℝ) + 2) = -((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp; ring
    rw [alphaSeq_def, hdiv_eq, div_le_div_iff₀ hlog_pos hk2_pos, hnum_sub]
    nlinarith

/-- Thick-tree height sequence `h_k = 2 ^ (k + 2) - k`. -/
def thickH (k : ℕ) : ℕ :=
  2 ^ (k + 2) - k

theorem thickH_def (k : ℕ) : thickH k = 2 ^ (k + 2) - k := by rfl

/-- Thick-tree subtraction count `j^*_k = 2 ^ (k + 1) - k`. -/
def thickJ (k : ℕ) : ℕ :=
  2 ^ (k + 1) - k

theorem thickJ_def (k : ℕ) : thickJ k = 2 ^ (k + 1) - k := by rfl

/-- Exact subtraction identity `2^(thickH k) - ∑_{i=1}^{thickJ k} μ_{thickH k - 2i} =
2^k + (2^(k+1) - k)`. -/
theorem two_pow_thickH_sub_sum_muNum (k : ℕ) :
    2 ^ thickH k - ∑ i ∈ Finset.Icc 1 (thickJ k), muNum (thickH k - 2 * i) =
      2 ^ k + (2 ^ (k + 1) - k) := by
  have hk_lt : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
  have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hj_le : 2 * thickJ k ≤ thickH k := by rw [thickJ_def, thickH_def]; omega
  have hexp : thickH k - 2 * thickJ k = k := by rw [thickJ_def, thickH_def]; omega
  rw [two_pow_sub_sum_muNum hj_le, hexp, thickJ_def]

/-- Exact top-layer identity `2^k + (2^(k+1) - k) = ∑_{i=2}^{k-1} μ_i + 2 μ_1` for `2 ≤ k`. -/
theorem two_pow_add_eq_sum_muNum_add_two_mul_muNum_one {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k + (2 ^ (k + 1) - k) = (∑ i ∈ Finset.Icc 2 (k - 1), muNum i) + 2 * muNum 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_sub : k = (k - 1) + 1 := by omega
    rw [show k + 1 - 1 = k by omega]
    conv_rhs => rw [hk_sub, Finset.sum_Icc_succ_top (by omega), ← hk_sub]
    have hlhs : 2 ^ (k + 1) + (2 ^ (k + 2) - (k + 1)) =
        (2 ^ k + (2 ^ (k + 1) - k)) + muNum k := by
      have hk_lt : k + 1 ≤ 2 ^ (k + 1) := by have := @Nat.lt_two_pow_self (k + 1); omega
      rw [muNum_eq_two_pow k]
      have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [hlhs, ih]; ring

private lemma evalMu_two_cons_replicate_one (m : ℕ) :
    evalMu (2 :: List.replicate m 1) = (∑ i ∈ Finset.Icc 2 (m + 1), muNum i) + 2 * muNum 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrep : (2 :: List.replicate (m + 1) 1) = (2 :: List.replicate m 1) ++ [1] := by
      simp [List.replicate_succ']
    have hlen : (2 :: List.replicate m 1).length + 1 = (m + 1) + 1 := by simp
    rw [hrep, evalMu_append_singleton, ih, hlen, one_mul]
    conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma phiSeq_thickTop {k : ℕ} (hk : 2 ≤ k) :
    phiSeq (2 ^ k + (2 ^ (k + 1) - k)) = k := by
  set ε := 2 :: List.replicate (k - 2) 1
  have hval : IsValidMuExpansion 0 ε := by
    rw [isValidMuExpansion_def, isValidMDigits_def]
    refine ⟨by omega, ⟨fun d hd ↦ ?_, fun _ ↦ ?_, fun i j _ hj hij hj2 ↦ ?_⟩, fun _ ↦ rfl⟩
    · simp only [ε, List.mem_cons, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> omega
    · rcases eq_or_lt_of_le hk with rfl | hk3
      · simp [ε]
      · have hne_rep : List.replicate (k - 2) 1 ≠ [] := by simp; omega
        simp [ε, List.getLast_cons hne_rep, List.getLast_replicate]
    · cases j with
      | zero => omega
      | succ j' =>
        simp only [ε, List.length_cons, List.length_replicate] at hj
        simp only [ε, List.getElem_cons_succ, List.getElem_replicate] at hj2; omega
  have heval : 0 + evalMu ε = 2 ^ k + (2 ^ (k + 1) - k) := by
    rw [zero_add, evalMu_two_cons_replicate_one, (by omega : k - 2 + 1 = k - 1),
      ← two_pow_add_eq_sum_muNum_add_two_mul_muNum_one hk]
  rw [phiSeq_def, ← (muExpansion_unique hval heval).2]
  simp only [ε, listSum_cons, listSum_replicate, mul_one]; omega

/-- Exact `μ`-digit sum `phiSeq (2 ^ thickH k) = 2 ^ (k + 1)` for `1 ≤ k`. -/
theorem phiSeq_two_pow_thickH {k : ℕ} (hk : 1 ≤ k) :
    phiSeq (2 ^ thickH k) = 2 ^ (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show thickH 1 = 7 by rw [thickH_def]; norm_num, (by norm_num : 2 ^ 7 = 128), phiSeq_128]
    norm_num
  · have hk_lt : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hj_lt : 2 * thickJ k < thickH k := by rw [thickJ_def, thickH_def]; omega
    have hexp : thickH k - 2 * thickJ k = k := by rw [thickJ_def, thickH_def]; omega
    have hbound : thickJ k + 2 ≤ 2 ^ (thickH k - 2 * thickJ k + 1) := by
      rw [hexp, thickJ_def]; omega
    rw [phiSeq_two_pow_eq_add_phiSeq hj_lt hbound, hexp, thickJ_def, phiSeq_thickTop hk2]; omega

private lemma two_mul_add_one_le_two_pow_add_two (k : ℕ) : 2 * (k + 1) ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by rw [Nat.add_right_comm, pow_succ']
    omega

private lemma tendsto_thickH_atTop : Tendsto thickH atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 2, fun k hk ↦ ?_⟩
  rw [thickH_def]
  have hpow := two_mul_add_one_le_two_pow_add_two k
  omega

/-- Along the thick-tree subsequence `thickH k`, `alphaSeq (thickH k) → 1` as `k → ∞`. -/
theorem tendsto_alphaSeq_thickH :
    Tendsto (fun k : ℕ ↦ alphaSeq (thickH k)) atTop (𝓝 1) := by
  have h_lower : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 4 * (1 / ((k : ℝ) + 2))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_nat_add_two)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_lt : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hnum_nat : thickH k + 2 = 2 ^ (k + 2) + 2 - k := by rw [thickH_def]; omega
    have hnum_cast : (thickH k : ℝ) + 2 = (2 : ℝ) ^ (k + 2) + 2 - (k : ℝ) := by
      have hk_le : k ≤ 2 ^ (k + 2) + 2 := by omega
      have h1 : ((thickH k + 2 : ℕ) : ℝ) = ((2 ^ (k + 2) + 2 - k : ℕ) : ℝ) := by
        exact_mod_cast hnum_nat
      rw [Nat.cast_sub hk_le] at h1; push_cast at h1; linarith
    have hphi : (phiSeq (2 ^ thickH k) : ℝ) = (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast phiSeq_two_pow_thickH (by omega)
    have hnum_sub : 2 * (phiSeq (2 ^ thickH k) : ℝ) - ((thickH k : ℝ) + 2) = (k : ℝ) - 2 := by
      rw [hphi, hnum_cast]; ring
    have hlog_pos : 0 < Real.logb 2 ((thickH k : ℝ) + 2) := logb_two_add_two_pos (thickH k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog_le : Real.logb 2 ((thickH k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      have hle_pow : (thickH k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 2) := by rw [hnum_cast]; linarith
      simpa [Nat.cast_add] using
        (logb_two_le_iff_le_two_pow (n := k + 2) (by positivity)).mpr hle_pow
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv_eq : (1 : ℝ) - 4 * (1 / ((k : ℝ) + 2)) = ((k : ℝ) - 2) / ((k : ℝ) + 2) := by
      field_simp; ring
    rw [alphaSeq_def, hdiv_eq, div_le_div_iff₀ hk2_pos hlog_pos, hnum_sub]
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hge2 : 2 ≤ thickH k := by
      rw [thickH_def]
      have hpow := two_mul_add_one_le_two_pow_add_two k
      omega
    exact alphaSeq_le_one hge2

private lemma isBoundedUnder_le_alphaSeq : IsBoundedUnder (· ≤ ·) atTop alphaSeq :=
  ⟨1, eventually_map.mpr (by
    filter_upwards [eventually_ge_atTop 2] with h hh
    exact alphaSeq_le_one hh)⟩

private lemma isBoundedUnder_ge_alphaSeq : IsBoundedUnder (· ≥ ·) atTop alphaSeq :=
  ⟨-1, eventually_map.mpr (by
    filter_upwards [eventually_ge_atTop 6] with h hh
    exact neg_one_le_alphaSeq hh)⟩

/-- Limit inferior `liminf_{h → ∞} α(h) = -1`. -/
theorem liminf_alphaSeq_eq_neg_one : Filter.liminf alphaSeq Filter.atTop = -1 := by
  have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop alphaSeq :=
    isBoundedUnder_le_alphaSeq.isCobounded_ge
  have hbdd_sub : IsBoundedUnder (· ≤ ·) (map thinH atTop) alphaSeq := by
    refine ⟨1, eventually_map.mpr (eventually_map.mpr ?_)⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h2 : 2 ≤ thinH k := by
      rw [thinH_def]
      have hpow : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at hpow; omega
    exact alphaSeq_le_one h2
  apply le_antisymm
  · calc
      Filter.liminf alphaSeq atTop ≤ Filter.liminf (alphaSeq ∘ thinH) atTop :=
        tendsto_thinH_atTop.liminf_le_liminf_comp hbdd_sub.isCobounded_ge
          isBoundedUnder_ge_alphaSeq
      _ = -1 := tendsto_alphaSeq_thinH.liminf_eq
  · refine le_liminf_of_le hcob_ge ?_
    filter_upwards [eventually_ge_atTop 6] with h hh
    exact neg_one_le_alphaSeq hh

/-- Limit superior `limsup_{h → ∞} α(h) = 1`. -/
theorem limsup_alphaSeq_eq_one : Filter.limsup alphaSeq Filter.atTop = 1 := by
  have hcob_le : IsCoboundedUnder (· ≤ ·) atTop alphaSeq :=
    isBoundedUnder_ge_alphaSeq.isCobounded_le
  have hbdd_sub : IsBoundedUnder (· ≥ ·) (map thickH atTop) alphaSeq := by
    refine ⟨-1, eventually_map.mpr (eventually_map.mpr ?_)⟩
    filter_upwards [eventually_ge_atTop 4] with k hk
    have h6 : 6 ≤ thickH k := by
      rw [thickH_def]
      have hpow := two_mul_add_one_le_two_pow_add_two k
      omega
    exact neg_one_le_alphaSeq h6
  apply le_antisymm
  · refine limsup_le_of_le hcob_le ?_
    filter_upwards [eventually_ge_atTop 2] with h hh
    exact alphaSeq_le_one hh
  · calc
      (1 : ℝ) = Filter.limsup (alphaSeq ∘ thickH) atTop :=
        tendsto_alphaSeq_thickH.limsup_eq.symm
      _ ≤ Filter.limsup alphaSeq atTop :=
        tendsto_thickH_atTop.limsup_comp_le_limsup hbdd_sub.isCobounded_le
          isBoundedUnder_le_alphaSeq

/-! ### Three-term asymptotic expansion of `kMax h` and bottom-layer transition level -/

/-- Exact remainder identity for the three-term asymptotic expansion of `kMax h`. -/
theorem kMax_sub_asymptoticMainTerm_eq (h : ℕ) :
    (kMax h : ℝ) -
        ((1 / 3 : ℝ) * (2 : ℝ) ^ h - (1 / 3 : ℝ) * ((h : ℝ) + 2) -
          (1 / 3 : ℝ) * alphaSeq h * Real.logb 2 ((h : ℝ) + 2)) =
      -(muRem (2 ^ h) : ℝ) / 3 := by
  have hlog_ne : Real.logb 2 ((h : ℝ) + 2) ≠ 0 := ne_of_gt (logb_two_add_two_pos h)
  have halpha : alphaSeq h * Real.logb 2 ((h : ℝ) + 2) =
      2 * (phiSeq (2 ^ h) : ℝ) - ((h : ℝ) + 2) := by
    rw [alphaSeq_def, div_mul_cancel₀ _ hlog_ne]
  rw [kMax_cast_eq_sub_muRem h, mul_assoc (1 / 3 : ℝ), halpha]
  ring

/-- Three-term asymptotic expansion of `kMax h` with `O(1)` error:
`k(h) = (1/3) 2^h - (1/3)(h + 2) - (1/3) α(h) log₂(h + 2) + O(1)`. -/
theorem kMax_asymptotic_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ ↦
        (kMax h : ℝ) -
          ((1 / 3 : ℝ) * (2 : ℝ) ^ h - (1 / 3 : ℝ) * ((h : ℝ) + 2) -
            (1 / 3 : ℝ) * alphaSeq h * Real.logb 2 ((h : ℝ) + 2)))
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (4 / 3 : ℝ) (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [kMax_sub_asymptoticMainTerm_eq h, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  have hrem_le : (muRem (2 ^ h) : ℝ) ≤ 4 := by exact_mod_cast muRem_le_four (2 ^ h)
  have hrem_nn : (0 : ℝ) ≤ muRem (2 ^ h) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- Asymptotic equivalence `(h - 2 j^*(h) - 1) / log₂(h / 2 + 1) → 1` as `h → ∞` for the starting
level of the regular bottom layer of `T^h`. -/
theorem tendsto_bottomLevel_div_logb :
    Tendsto
      (fun h : ℕ ↦ ((h : ℝ) - 2 * (jStar h : ℝ) - 1) / Real.logb 2 ((h : ℝ) / 2 + 1))
      atTop (𝓝 1) := by
  have hlog_atTop : Tendsto (fun h : ℕ ↦ Real.logb 2 ((h : ℝ) / 2 + 1)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds)
  have h_lower :
      Tendsto (fun h : ℕ ↦ (1 : ℝ) - 3 / Real.logb 2 ((h : ℝ) / 2 + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 8] with h hh
    have hh8_real : (8 : ℝ) ≤ h := by exact_mod_cast hh
    set j := jStar h
    have hj1 : 1 ≤ j := one_le_jStar (by omega)
    have hm1 : 1 ≤ h - 2 * j - 1 := one_le_bottomIndex hh
    set m := h - 2 * j - 1
    have hprev : j - 1 < 2 ^ (m + 2) - 1 := by
      have hp := lt_two_pow_sub_one_of_lt_jStar (h := h) (j := j - 1) (by omega)
      rwa [show h - 2 * (j - 1) - 1 = m + 2 by omega] at hp
    have hj_le : j ≤ 2 ^ (m + 2) - 1 := by omega
    have hm_lt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have hh_le : h + 2 ≤ 2 ^ (m + 4) := by
      have h_eq : h = 2 * j + m + 1 := by omega
      have hpow4 : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by ring
      have hpow2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega
    have hhalf_le : (h : ℝ) / 2 + 1 ≤ (2 : ℝ) ^ (m + 3) := by
      have hcast : (h : ℝ) + 2 ≤ (2 : ℝ) ^ (m + 4) := by exact_mod_cast hh_le
      have hpow : (2 : ℝ) ^ (m + 4) = 2 * (2 : ℝ) ^ (m + 3) := by ring
      linarith
    have hlog_pos : 0 < Real.logb 2 ((h : ℝ) / 2 + 1) := logb_two_pos_of_one_lt (by linarith)
    have hlog_le : Real.logb 2 ((h : ℝ) / 2 + 1) ≤ (m : ℝ) + 3 := by
      simpa [Nat.cast_add] using
        (logb_two_le_iff_le_two_pow (n := m + 3) (by linarith)).mpr hhalf_le
    have hm_cast : (h : ℝ) - 2 * (j : ℝ) - 1 = (m : ℝ) := by
      have hc : (m : ℝ) + (2 * (j : ℝ) + 1) = (h : ℝ) := by
        exact_mod_cast (show m + (2 * j + 1) = h by omega)
      linarith
    have hdiv_eq :
        (1 : ℝ) - 3 / Real.logb 2 ((h : ℝ) / 2 + 1) =
          (Real.logb 2 ((h : ℝ) / 2 + 1) - 3) / Real.logb 2 ((h : ℝ) / 2 + 1) := by
      rw [sub_div, div_self (ne_of_gt hlog_pos)]
    rw [hm_cast, hdiv_eq, div_le_div_iff_of_pos_right hlog_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 8] with h hh
    have hh8_real : (8 : ℝ) ≤ h := by exact_mod_cast hh
    set j := jStar h
    have hm1 : 1 ≤ h - 2 * j - 1 := one_le_bottomIndex hh
    set m := h - 2 * j - 1
    have hj_lower : 2 ^ m ≤ j + 1 := by
      have := two_pow_sub_one_le_jStar h; dsimp [m, j]; omega
    have hpow_le_h : 2 * 2 ^ m ≤ h + 2 := by
      have : 2 * j + m + 1 = h := by omega
      omega
    have hpow_half : (2 : ℝ) ^ m ≤ (h : ℝ) / 2 + 1 := by
      have hcast : 2 * (2 : ℝ) ^ m ≤ (h : ℝ) + 2 := by exact_mod_cast hpow_le_h
      linarith
    have hlog_pos : 0 < Real.logb 2 ((h : ℝ) / 2 + 1) := logb_two_pos_of_one_lt (by linarith)
    have hm_le_log : (m : ℝ) ≤ Real.logb 2 ((h : ℝ) / 2 + 1) :=
      (le_logb_two_iff_two_pow_le (by linarith)).mpr hpow_half
    have hm_cast : (h : ℝ) - 2 * (j : ℝ) - 1 = (m : ℝ) := by
      have hc : (m : ℝ) + (2 * (j : ℝ) + 1) = (h : ℝ) := by
        exact_mod_cast (show m + (2 * j + 1) = h by omega)
      linarith
    rw [hm_cast, div_le_iff₀ hlog_pos, one_mul]
    exact hm_le_log

end Papers.arxiv_2109_07328
