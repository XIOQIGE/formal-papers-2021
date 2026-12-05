module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.BinomialBounds
import Papers.arxiv_2108_06253.ContainerFamily
import Papers.arxiv_2108_06253.Supersaturation

/-!
# General Abelian Counting Theorem for Bounded Sumsets

This module formalizes Theorems 4.3 and 1.2 of Campos, Coulson, Serra, and Wötzel
(`arXiv:2108.06253`), bounding the number of subset pairs `(X₁, X₂)` of prescribed sizes
`(s₁, s₂)` in `n`-element subsets `F₁, F₂` of an arbitrary abelian group `G` whose sumset
`X₁ + X₂` has cardinality at most `m`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».countingLambda`: the logarithmic tradeoff parameter
  `λ(s₁, s₂, m) = min(m / (m - s₁ - s₂), log(s₁ + s₂))` (or `log(s₁ + s₂)` at `m = s₁ + s₂`).
* `Papers.«arxiv-2108.06253».thm_counting_abeliangroups`: Theorem 4.3
  (`\label{thm:counting_abeliangroups}`), quantitative counting bound via additive hypergraph
  containers and Pollard–Campos supersaturation.
* `Papers.«arxiv-2108.06253».thm_easymain_counting`: Theorem 1.2
  (`\label{thm:easymain_counting}`), asymptotic counting corollary over an arbitrary abelian group
  `G`.

## Source correspondence

* `main.tex:855-880` (`\label{thm:counting_abeliangroups}`): `countingLambda`,
  `thm_counting_abeliangroups`.
* `main.tex:146-150` (`\label{thm:easymain_counting}`): `thm_easymain_counting`.
* Boundary cases (`n ≤ 1`, `n < s₂`, and `s₂ = 1` where `log 1 = 0`) are handled directly.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### The logarithmic tradeoff parameter `countingLambda` -/

/-- The logarithmic tradeoff parameter
`λ(s₁, s₂, m) = min(m / (m - s₁ - s₂), log(s₁ + s₂))` when `m ≠ s₁ + s₂`, and `log(s₁ + s₂)`
when `m = s₁ + s₂`. -/
noncomputable def countingLambda (s₁ s₂ m : ℕ) : ℝ :=
  if m = s₁ + s₂ then Real.log ((s₁ : ℝ) + (s₂ : ℝ))
  else min ((m : ℝ) / ((m : ℝ) - ((s₁ : ℝ) + (s₂ : ℝ)))) (Real.log ((s₁ : ℝ) + (s₂ : ℝ)))

/-- Equational definition of `countingLambda`. -/
theorem countingLambda_def (s₁ s₂ m : ℕ) :
    countingLambda s₁ s₂ m =
      if m = s₁ + s₂ then Real.log ((s₁ : ℝ) + (s₂ : ℝ))
      else min ((m : ℝ) / ((m : ℝ) - ((s₁ : ℝ) + (s₂ : ℝ))))
        (Real.log ((s₁ : ℝ) + (s₂ : ℝ))) := by
  rfl

/-- At `m = s₁ + s₂`, `countingLambda s₁ s₂ m` equals `log (s₁ + s₂)`. -/
theorem countingLambda_eq_log_of_eq {s₁ s₂ m : ℕ} (h : m = s₁ + s₂) :
    countingLambda s₁ s₂ m = Real.log ((s₁ : ℝ) + (s₂ : ℝ)) := by
  rw [countingLambda_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]

/-- For `s₁ + s₂ < m`, `countingLambda s₁ s₂ m` equals
`min (m / (m - (s₁ + s₂))) (log (s₁ + s₂))`. -/
theorem countingLambda_eq_min_of_gt {s₁ s₂ m : ℕ} (h : s₁ + s₂ < m) :
    countingLambda s₁ s₂ m =
      min ((m : ℝ) / ((m : ℝ) - ((s₁ : ℝ) + (s₂ : ℝ)))) (Real.log ((s₁ : ℝ) + (s₂ : ℝ))) := by
  rw [countingLambda_def, ite_eq_right_iff.mpr fun h_eq ↦ False.elim (h.ne' h_eq)]

private lemma one_lt_countingLambda {s₁ s₂ m : ℕ} (hs : 3 ≤ s₁ + s₂) (hm : s₁ + s₂ ≤ m) :
    1 < countingLambda s₁ s₂ m := by
  have hlog : 1 < Real.log ((s₁ : ℝ) + (s₂ : ℝ)) := by
    have h3 : (3 : ℝ) ≤ (s₁ : ℝ) + (s₂ : ℝ) := by exact_mod_cast hs
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < _)
  rcases eq_or_lt_of_le hm with h_eq | h_gt
  · rw [countingLambda_eq_log_of_eq h_eq.symm]
    exact hlog
  · rw [countingLambda_eq_min_of_gt h_gt]
    refine lt_min ?_ hlog
    have hS : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by exact_mod_cast (by omega : 0 < s₁ + s₂)
    have hdiff : (0 : ℝ) < (m : ℝ) - ((s₁ : ℝ) + (s₂ : ℝ)) := by
      have : ((s₁ : ℝ) + (s₂ : ℝ)) < (m : ℝ) := by exact_mod_cast h_gt
      linarith
    exact (one_lt_div hdiff).mpr (by linarith)

/-- For `3 ≤ s₁ + s₂ ≤ m`, `countingLambda s₁ s₂ m` is at least `1`. -/
theorem one_le_countingLambda {s₁ s₂ m : ℕ} (hs : 3 ≤ s₁ + s₂) (hm : s₁ + s₂ ≤ m) :
    1 ≤ countingLambda s₁ s₂ m :=
  (one_lt_countingLambda hs hm).le

/-- For `1 ≤ s₁ + s₂`, `countingLambda s₁ s₂ m` is at most `log (s₁ + s₂)`. -/
theorem countingLambda_le_log {s₁ s₂ m : ℕ} (hs : 1 ≤ s₁ + s₂) :
    countingLambda s₁ s₂ m ≤ Real.log ((s₁ : ℝ) + (s₂ : ℝ)) := by
  have hnn : 0 ≤ Real.log ((s₁ : ℝ) + (s₂ : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast hs)
  by_cases hm : m = s₁ + s₂
  · rw [countingLambda_eq_log_of_eq hm]
  · rw [countingLambda_def, ite_eq_right_iff.mpr fun h_eq ↦ False.elim (hm h_eq)]
    exact min_le_right _ _

/-! ### Auxiliary analytic and container-counting estimates -/

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos (1 / 2)) (by nlinarith [Real.exp_pos (1 / 2)])

private lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < _)

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma log_four_add_one_lt_three : Real.log 4 + 1 < 3 := by
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2_lt_e
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma counting_params_bounds {s₁ s₂ n m : ℕ} (hn2 : 2 ≤ n) (hs : s₁ ≤ s₂)
    (hs₂n : s₂ ≤ n)
    (hs₁ : max (Real.sqrt (((s₁ : ℝ) + (s₂ : ℝ)) * Real.log (n : ℝ)))
        (2 ^ 48 * Real.log (n : ℝ) ^ 3 - (s₂ : ℝ)) ≤ (s₁ : ℝ))
    (hm_lo : s₁ + s₂ ≤ m)
    (hm_hi : (m : ℝ) ≤ min ((s₁ : ℝ) ^ 2 / Real.log (n : ℝ))
        (((s₁ : ℝ) + (s₂ : ℝ)) ^ 2 / (2 ^ 48 * Real.log (n : ℝ) ^ 3))) :
    let S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
    let lam : ℝ := countingLambda s₁ s₂ m
    (2 : ℝ) ^ 45 < S ∧ (2 : ℝ) ^ 44 < (s₂ : ℝ) ∧ 20 < Real.log (n : ℝ) ∧
      20 < Real.log S ∧ 1 ≤ s₁ ∧ 2 ≤ s₂ ∧ 3 ≤ s₁ + s₂ ∧
      Real.log (n : ℝ) ≤ (s₂ : ℝ) ∧ (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) ∧
      1 < lam ∧ lam ≤ Real.log S := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set lam : ℝ := countingLambda s₁ s₂ m
  have hlog2_n : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hS_from_log : 2 ^ 48 * Real.log (n : ℝ) ^ 3 ≤ S := by
    have h := (le_max_right _ _).trans hs₁
    linarith
  have hS_45 : (2 : ℝ) ^ 45 < S := by
    have hpow : ((1 / 2 : ℝ) ^ 3) < Real.log (n : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlog2_n (by positivity) (by decide)
    linarith [show (2 : ℝ) ^ 48 * ((1 / 2 : ℝ) ^ 3) = (2 : ℝ) ^ 45 by norm_num]
  have hs₂_44 : (2 : ℝ) ^ 44 < (s₂ : ℝ) := by
    have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
    linarith
  have hn_44 : (2 : ℝ) ^ 44 < (n : ℝ) := hs₂_44.trans_le (by exact_mod_cast hs₂n)
  have hlog_n_20 : 20 < Real.log (n : ℝ) := by
    have hpow : Real.log ((2 : ℝ) ^ 44) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hn_44
    rw [Real.log_pow] at hpow
    push_cast at hpow
    linarith [log_two_gt_half]
  have hlog_S_20 : 20 < Real.log S := by
    have hpow : Real.log ((2 : ℝ) ^ 45) < Real.log S :=
      Real.log_lt_log (by positivity) hS_45
    rw [Real.log_pow] at hpow
    push_cast at hpow
    linarith [log_two_gt_half]
  have hs₁_sq : S * Real.log (n : ℝ) ≤ (s₁ : ℝ) ^ 2 := by
    have hsqrt : Real.sqrt (S * Real.log (n : ℝ)) ≤ (s₁ : ℝ) := (le_max_left _ _).trans hs₁
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hs₁_ge : 1 ≤ s₁ := by
    have h1 : (1 : ℝ) < (s₁ : ℝ) ^ 2 := by nlinarith
    by_contra h0
    have : s₁ = 0 := by omega
    rw [this] at h1
    norm_num at h1
  have hs₂_ge : 2 ≤ s₂ := by exact_mod_cast (by linarith only [hs₂_44] : (2 : ℝ) ≤ (s₂ : ℝ))
  have hlog_le_s₂ : Real.log (n : ℝ) ≤ (s₂ : ℝ) := by
    have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
    have hlog_sq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith only [hlog_n_20]
    have hcub : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 3 := by nlinarith only [hlog_sq, hlog_n_20]
    have h2 : 2 * Real.log (n : ℝ) ≤ 2 * (s₂ : ℝ) := by nlinarith only [hcub, hS_from_log, hs_r]
    linarith only [h2]
  have hm_ub_cf : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hm1 : (m : ℝ) ≤ (s₁ : ℝ) ^ 2 / Real.log (n : ℝ) := hm_hi.trans (min_le_left _ _)
    have hlog_sq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith only [hlog_n_20]
    have hdiv : (s₁ : ℝ) ^ 2 / Real.log (n : ℝ) ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hlog_n_20])]
      calc (s₁ : ℝ) ^ 2 = (s₁ : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg _)
        _ = (s₁ : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (n : ℝ) := by ring
    exact hm1.trans hdiv
  exact ⟨hS_45, hs₂_44, hlog_n_20, hlog_S_20, hs₁_ge, hs₂_ge, by omega, hlog_le_s₂,
    hm_ub_cf, one_lt_countingLambda (by omega) hm_lo, countingLambda_le_log (by omega)⟩

private lemma eps_and_Q_bounds {m S lam logn : ℝ} (hm : S ≤ m) (hS : (2 : ℝ) ^ 45 < S)
    (hlam1 : 1 < lam) (hlam_le : lam ≤ Real.log S) (hlogn : 20 < logn)
    (hm_ub : m ≤ S ^ 2 / (2 ^ 48 * logn ^ 3)) :
    let Q : ℝ := m ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) * Real.sqrt logn
    let ε : ℝ :=
      2 ^ 6 * m ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn
    0 < ε ∧ ε < 1 / 4 ∧
      4 * ε * m =
        2 ^ 8 * m ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn ∧
      2 ^ 20 * (((4 / 5 : ℝ) * ε)⁻¹) ^ 2 * Real.sqrt m * logn ^ ((3 : ℝ) / 2) = 400 * Q ∧
      ε * lam * S = 64 * Q ∧
      1 ≤ (1 / 100 : ℝ) * ε * S ∧
      (S < m → m / (m - S) ≤ Real.log S → 1 ≤ (1 / 100 : ℝ) * ε * (m - S)) := by
  have hS_pos : 0 < S := by positivity
  have hm_pos : 0 < m := hS_pos.trans_le hm
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
  have hlogn_pos : 0 < logn := by linarith
  have hsqrt_pos : 0 < Real.sqrt logn := Real.sqrt_pos.mpr hlogn_pos
  set Q : ℝ := m ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) * Real.sqrt logn
  set ε : ℝ :=
    2 ^ 6 * m ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn
  have hε_pos : 0 < ε := by positivity
  have hm_rpow : m ^ ((1 : ℝ) / 6) ≤ S ^ ((1 : ℝ) / 3) / (2 ^ 8 * Real.sqrt logn) := by
    have hpow := Real.rpow_le_rpow hm_pos.le hm_ub (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hbase : (S ^ 2 / (2 ^ 48 * logn ^ 3)) ^ ((1 : ℝ) / 6) =
        S ^ ((1 : ℝ) / 3) / (2 ^ 8 * Real.sqrt logn) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hS2 : (S ^ (2 : ℕ)) ^ ((1 : ℝ) / 6) = S ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
      have h248 : ((2 : ℝ) ^ (48 : ℕ)) ^ ((1 : ℝ) / 6) = 2 ^ 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hl3 : (logn ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) = Real.sqrt logn := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le, Real.sqrt_eq_rpow]
        norm_num
      rw [hS2, h248, hl3]
    exact hpow.trans_eq hbase
  have hlam_neg_lt : lam ^ (-(1 : ℝ) / 3) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hlam1 (by norm_num : -(1 : ℝ) / 3 < 0)
    simpa using h
  have hε_lt : ε < 1 / 4 := by
    have h1 : ε ≤ 2 ^ 6 * (S ^ ((1 : ℝ) / 3) / (2 ^ 8 * Real.sqrt logn)) *
        S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn := by
      dsimp only [ε]; gcongr
    have hScanc : S ^ ((1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hS_pos]; norm_num
    have h2 : 2 ^ 6 * (S ^ ((1 : ℝ) / 3) / (2 ^ 8 * Real.sqrt logn)) *
        S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn =
        (1 / 4 : ℝ) * lam ^ (-(1 : ℝ) / 3) := by
      calc 2 ^ 6 * (S ^ ((1 : ℝ) / 3) / (2 ^ 8 * Real.sqrt logn)) *
            S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn
          = (2 ^ 6 / 2 ^ 8) * (S ^ ((1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 3)) *
            (Real.sqrt logn / Real.sqrt logn) * lam ^ (-(1 : ℝ) / 3) := by ring
        _ = (1 / 4 : ℝ) * lam ^ (-(1 : ℝ) / 3) := by
            rw [hScanc, div_self hsqrt_pos.ne']; norm_num
    nlinarith
  have h4εm : 4 * ε * m =
      2 ^ 8 * m ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn := by
    have hm76 : m ^ ((1 : ℝ) / 6) * m = m ^ ((7 : ℝ) / 6) := by
      conv_lhs => rhs; rw [← Real.rpow_one m]
      rw [← Real.rpow_add hm_pos]; norm_num
    calc 4 * ε * m
        = 4 * 2 ^ 6 * (m ^ ((1 : ℝ) / 6) * m) *
            S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt logn := by dsimp only [ε]; ring
      _ = 2 ^ 8 * m ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) *
            Real.sqrt logn := by
          rw [hm76]; ring_nf
  have h400Q :
      2 ^ 20 * (((4 / 5 : ℝ) * ε)⁻¹) ^ 2 * Real.sqrt m * logn ^ ((3 : ℝ) / 2) = 400 * Q := by
    have hm_id : (m ^ ((1 : ℝ) / 6))⁻¹ ^ 2 * Real.sqrt m = m ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (m ^ _), ← Real.rpow_mul hm_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      norm_num
    have hS_id : (S ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 = S ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_neg hS_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
    have hlam_id : (lam ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 = lam ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_neg hlam_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; norm_num
    have hlog_id : (Real.sqrt logn)⁻¹ ^ 2 * logn ^ ((3 : ℝ) / 2) = Real.sqrt logn := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlogn_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hlogn_pos.le, ← Real.rpow_add hlogn_pos]
      norm_num
    have hε_inv : (((4 / 5 : ℝ) * ε)⁻¹) ^ 2 = (25 / 16 : ℝ) * 2⁻¹ ^ 12 *
        ((m ^ ((1 : ℝ) / 6))⁻¹ ^ 2 * (S ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 *
          (lam ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 * (Real.sqrt logn)⁻¹ ^ 2) := by
      dsimp only [ε]
      rw [mul_inv, mul_inv, mul_inv, mul_inv, mul_inv,
        mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      ring_nf
    rw [hε_inv]
    calc 2 ^ 20 * ((25 / 16 : ℝ) * 2⁻¹ ^ 12 *
            ((m ^ ((1 : ℝ) / 6))⁻¹ ^ 2 * (S ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 *
              (lam ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 * (Real.sqrt logn)⁻¹ ^ 2)) *
          Real.sqrt m * logn ^ ((3 : ℝ) / 2)
        = (2 ^ 20 * (25 / 16 : ℝ) * 2⁻¹ ^ 12) *
            ((m ^ ((1 : ℝ) / 6))⁻¹ ^ 2 * Real.sqrt m) * (S ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 *
            (lam ^ (-(1 : ℝ) / 3))⁻¹ ^ 2 * ((Real.sqrt logn)⁻¹ ^ 2 * logn ^ ((3 : ℝ) / 2)) := by
          ring
      _ = 400 * Q := by rw [hm_id, hS_id, hlam_id, hlog_id]; dsimp only [Q]; ring
  have h64Q : ε * lam * S = 64 * Q := by
    have hS_id : S ^ (-(1 : ℝ) / 3) * S = S ^ ((2 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS_pos]; norm_num
    have hlam_id : lam ^ (-(1 : ℝ) / 3) * lam = lam ^ ((2 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam_pos]; norm_num
    calc ε * lam * S
        = 2 ^ 6 * m ^ ((1 : ℝ) / 6) * (S ^ (-(1 : ℝ) / 3) * S) *
            (lam ^ (-(1 : ℝ) / 3) * lam) * Real.sqrt logn := by dsimp only [ε]; ring
      _ = 64 * Q := by rw [hS_id, hlam_id]; dsimp only [Q]; ring
  have hlogS_ub : Real.log S ≤ 2 * S ^ ((1 : ℝ) / 2) := by
    simpa [Real.sqrt_eq_rpow] using log_le_two_sqrt hS_pos
  have hlam13_ub : lam ^ ((1 : ℝ) / 3) ≤ 2 * S ^ ((1 : ℝ) / 6) := by
    have h1 : lam ^ ((1 : ℝ) / 3) ≤ (2 * S ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hlam_pos.le (hlam_le.trans hlogS_ub) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hS_pos.le] at h1
    have h213 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) / 3 ≤ 1)
    have hmul : (2 : ℝ) ^ ((1 : ℝ) / 3) * S ^ ((1 : ℝ) / 2 * ((1 : ℝ) / 3)) ≤
        2 * S ^ ((1 : ℝ) / 6) := by
      norm_num; gcongr
    exact h1.trans hmul
  have hsqrt_logn_gt4 : 4 < Real.sqrt logn := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hεS : 1 ≤ (1 / 100 : ℝ) * ε * S := by
    have hlam_inv : (1 / 2 : ℝ) * S ^ (-(1 : ℝ) / 6) ≤ lam ^ (-(1 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam_pos.le,
        show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hS_pos.le]
      rw [show (1 / 2 : ℝ) * (S ^ ((1 : ℝ) / 6))⁻¹ = (2 * S ^ ((1 : ℝ) / 6))⁻¹ by ring]
      exact inv_anti₀ (by positivity) hlam13_ub
    have hm16 : S ^ ((1 : ℝ) / 6) ≤ m ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hS_pos.le hm (by norm_num)
    have hlb : 2 ^ 6 * S ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) *
        ((1 / 2 : ℝ) * S ^ (-(1 : ℝ) / 6)) * 4 ≤ ε := by
      dsimp only [ε]; gcongr
    have hS_pow : S ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 6) * S =
        S ^ ((2 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
      norm_num
    have hS23 : (2 : ℝ) ^ 30 ≤ S ^ ((2 : ℝ) / 3) := by
      have h := Real.rpow_le_rpow (by positivity) hS.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hpow : ((2 : ℝ) ^ (45 : ℕ)) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ 30 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact hpow ▸ h
    nlinarith [show (2 ^ 6 * S ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) *
        ((1 / 2 : ℝ) * S ^ (-(1 : ℝ) / 6)) * 4) * S = 128 * S ^ ((2 : ℝ) / 3) by
      rw [← hS_pow]; ring]
  refine ⟨hε_pos, hε_lt, h4εm, h400Q, h64Q, hεS, ?_⟩
  intro hSm hdiv_le
  have hdiff_pos : 0 < m - S := sub_pos.mpr hSm
  have hlogS_pos : 0 < Real.log S := by
    have : (1 : ℝ) < S := by linarith
    exact Real.log_pos this
  have hdiff_lb : m / Real.log S ≤ m - S := by
    rw [div_le_iff₀ hlogS_pos]
    linarith [(div_le_iff₀ hdiff_pos).mp hdiv_le]
  have hprod_ub : lam ^ ((1 : ℝ) / 3) * Real.log S ≤ 4 * S ^ ((2 : ℝ) / 3) := by
    have h1 : lam ^ ((1 : ℝ) / 3) * Real.log S ≤ Real.log S ^ ((1 : ℝ) / 3) * Real.log S := by
      gcongr
    have h2 : Real.log S ^ ((1 : ℝ) / 3) * Real.log S = Real.log S ^ ((4 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log S)]
      rw [← Real.rpow_add hlogS_pos]; norm_num
    have h3 : Real.log S ^ ((4 : ℝ) / 3) ≤ (2 * S ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow hlogS_pos.le hlogS_ub (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hS_pos.le] at h3
    have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
      have : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at this; exact this
    have h4 : (2 : ℝ) ^ ((4 : ℝ) / 3) * S ^ ((1 : ℝ) / 2 * ((4 : ℝ) / 3)) ≤
        4 * S ^ ((2 : ℝ) / 3) := by
      norm_num; gcongr
    exact h1.trans (h2.symm ▸ h3.trans h4)
  have hm76 : S ^ ((7 : ℝ) / 6) ≤ m ^ ((1 : ℝ) / 6) * m := by
    have hm16 : S ^ ((1 : ℝ) / 6) ≤ m ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow hS_pos.le hm (by norm_num)
    have hS76 : S ^ ((1 : ℝ) / 6) * S = S ^ ((7 : ℝ) / 6) := by
      conv_lhs => rhs; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS_pos]; norm_num
    calc S ^ ((7 : ℝ) / 6) = S ^ ((1 : ℝ) / 6) * S := hS76.symm
      _ ≤ m ^ ((1 : ℝ) / 6) * m := mul_le_mul hm16 hm hS_pos.le (by positivity)
  have hS16 : 2 ^ 7 ≤ S ^ ((1 : ℝ) / 6) := by
    have h42 : (2 : ℝ) ^ 42 ≤ S := by linarith [show (2 : ℝ) ^ 42 ≤ 2 ^ 45 by norm_num]
    have h := Real.rpow_le_rpow (by positivity) h42 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hpow : ((2 : ℝ) ^ (42 : ℕ)) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact hpow ▸ h
  have hε_diff : 2 ^ 13 ≤ ε * (m - S) := by
    calc (2 : ℝ) ^ 13 = 64 * (2 : ℝ) ^ 7 := by norm_num
      _ ≤ 64 * S ^ ((1 : ℝ) / 6) := by linarith
      _ = 2 ^ 6 * (S ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3)) * 4 / (4 * S ^ ((2 : ℝ) / 3)) := by
          have hpow : S ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) =
              S ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; norm_num
          rw [hpow]; field_simp; ring
      _ ≤ 2 ^ 6 * (m ^ ((1 : ℝ) / 6) * m * S ^ (-(1 : ℝ) / 3)) * Real.sqrt logn /
            (lam ^ ((1 : ℝ) / 3) * Real.log S) := by
          gcongr
      _ = ε * (m / Real.log S) := by
          dsimp only [ε]
          rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam_pos.le]
          field_simp
      _ ≤ ε * (m - S) := mul_le_mul_of_nonneg_left hdiff_lb hε_pos.le
  linarith

private lemma container_sum_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G × Finset G × Finset G} {s₁ s₂ m n : ℕ} {ε ε' : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hT₁ : s₁ ≤ #T.1) (hT₂ : s₂ ≤ #T.2.1) (hT₃ : #T.2.2 ≤ m)
    (hlog_n : 20 < Real.log (n : ℝ)) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hε' : ε' = (4 / 5) * ε)
    (hstr : max (#T.1 : ℝ) (#T.2.1 : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
      (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 + p.2 ∉ T.2.2)) : ℝ) ≤
        ε' ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ)) :
    (#T.1 : ℝ) + (#T.2.1 : ℝ) ≤
      (1 + 2 * ε) * ((m : ℝ) + (maxBoundedSubgroupCard G ((1 + 4 * ε) * (m : ℝ)) : ℝ)) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hβ_nn : (0 : ℝ) ≤ (maxBoundedSubgroupCard G ((1 + 4 * ε) * (m : ℝ)) : ℝ) :=
    Nat.cast_nonneg _
  rcases hstr with hmax_le | hbad_le
  · have hsum_le : (#T.1 : ℝ) + (#T.2.1 : ℝ) ≤ 2 * ((m : ℝ) / Real.log (n : ℝ)) := by
      linarith [le_max_left (#T.1 : ℝ) (#T.2.1 : ℝ), le_max_right (#T.1 : ℝ) (#T.2.1 : ℝ)]
    have hdiv : 2 * ((m : ℝ) / Real.log (n : ℝ)) ≤ (m : ℝ) := by
      rw [show 2 * ((m : ℝ) / Real.log (n : ℝ)) = (2 / Real.log (n : ℝ)) * (m : ℝ) by ring]
      refine mul_le_of_le_one_left hm_nn ?_
      exact (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  · have hT1_ne : T.1.Nonempty := Finset.card_pos.mp (by omega)
    have hT2_ne : T.2.1.Nonempty := Finset.card_pos.mp (by omega)
    have hT1_pos : (0 : ℝ) < (#T.1 : ℝ) := Nat.cast_pos.mpr hT1_ne.card_pos
    have hT2_pos : (0 : ℝ) < (#T.2.1 : ℝ) := Nat.cast_pos.mpr hT2_ne.card_pos
    have hε'lt : ε' ^ 2 < ε ^ 2 := by rw [hε']; nlinarith
    have hbad_lt : (#((T.1 ×ˢ T.2.1).filter (fun p ↦ p.1 + p.2 ∉ T.2.2)) : ℝ) <
        ε ^ 2 * (#T.1 : ℝ) * (#T.2.1 : ℝ) := by
      refine hbad_le.trans_lt ?_
      have : 0 < (#T.1 : ℝ) * (#T.2.1 : ℝ) := mul_pos hT1_pos hT2_pos
      nlinarith
    have hB_ne : T.2.2.Nonempty := by
      by_contra h_emp
      rw [not_nonempty_iff_eq_empty] at h_emp
      rw [h_emp] at hbad_lt
      simp only [notMem_empty, not_false_eq_true, filter_true, card_product, Nat.cast_mul]
        at hbad_lt
      have hε2 : ε ^ 2 < 1 := by nlinarith
      nlinarith [mul_pos hT1_pos hT2_pos]
    have hlt_sum : (#T.1 : ℝ) + (#T.2.1 : ℝ) <
        (1 + 2 * ε) * ((#T.2.2 : ℝ) +
          (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#T.2.2 : ℝ)) : ℝ)) := by
      by_contra hge
      push Not at hge
      have hsup := cor_supersat hT1_ne hT2_ne hB_ne hε₀ (by linarith) hge
      linarith
    have hBm : (#T.2.2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hT₃
    have hβ_mono : (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#T.2.2 : ℝ)) : ℝ) ≤
        (maxBoundedSubgroupCard G ((1 + 4 * ε) * (m : ℝ)) : ℝ) :=
      Nat.cast_le.mpr
        (maxBoundedSubgroupCard_mono G (mul_le_mul_of_nonneg_left hBm (by linarith)))
    nlinarith

private lemma container_choose_caseA {s₁ s₂ : ℕ} {m β ε Q lam : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hSm : (s₁ : ℝ) + (s₂ : ℝ) < m) (hβ : 0 ≤ β)
    (hε : 0 < ε) (hlam_pos : 0 < lam) (hlam_eq : lam = m / (m - ((s₁ : ℝ) + (s₂ : ℝ))))
    (hgap : 1 ≤ (1 / 100 : ℝ) * ε * (m - ((s₁ : ℝ) + (s₂ : ℝ))))
    (h64Q : ε * lam * ((s₁ : ℝ) + (s₂ : ℝ)) = 64 * Q) :
    Ring.choose ((s₁ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
      Ring.choose ((s₂ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ ≤
      Real.exp (512 * Q) *
        Ring.choose ((s₁ : ℝ) * (m + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set M : ℝ := (1 + 2 * ε) * (m + β)
  have hS_pos : 0 < S := by positivity
  have hdiff_pos : 0 < m - S := sub_pos.mpr hSm
  have hβ_diff_pos : 0 < m + β - S := by linarith
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  have hb₁_gt : (s₁ : ℝ) < (s₁ : ℝ) * (m + β) / S :=
    (lt_div_iff₀ hS_pos).mpr (by nlinarith)
  have hb₂_gt : (s₂ : ℝ) < (s₂ : ℝ) * (m + β) / S :=
    (lt_div_iff₀ hS_pos).mpr (by nlinarith)
  have hM1 : m + β ≤ M + 1 := by
    dsimp only [M]
    nlinarith [show 0 ≤ m + β by linarith]
  have ha₁_ge : (s₁ : ℝ) * (m + β) / S ≤ (s₁ : ℝ) * (M + 1) / S := by gcongr
  have ha₂_ge : (s₂ : ℝ) * (m + β) / S ≤ (s₂ : ℝ) * (M + 1) / S := by gcongr
  have hpow₁ := ringChoose_le_pow_mul_ringChoose s₁ hb₁_gt ha₁_ge
  have hpow₂ := ringChoose_le_pow_mul_ringChoose s₂ hb₂_gt ha₂_ge
  have hfac_eq : ∀ {s : ℕ}, (s : ℝ) ≠ 0 →
      ((s : ℝ) * (M + 1) / S - (s : ℝ)) / ((s : ℝ) * (m + β) / S - (s : ℝ)) =
        (M + 1 - S) / (m + β - S) := fun hs_ne ↦ by
    field_simp [hs_ne, hS_pos.ne']
  rw [hfac_eq hs₁_pos.ne'] at hpow₁
  rw [hfac_eq hs₂_pos.ne'] at hpow₂
  have hfrac_le : (m + β) / (m + β - S) ≤ lam := by
    rw [hlam_eq, div_le_div_iff₀ hβ_diff_pos hdiff_pos]
    nlinarith
  have hlam_gt1 : 1 ≤ lam := by
    rw [hlam_eq]
    exact (one_le_div hdiff_pos).mpr (by linarith only [hS_pos])
  have hinv_le : 1 / (m + β - S) ≤ ε * lam := by
    have h1 : 1 ≤ ε * (m + β - S) := by nlinarith
    have h2 : 1 / (m + β - S) ≤ ε := (div_le_iff₀ hβ_diff_pos).mpr h1
    nlinarith
  have hratio_le : (M + 1 - S) / (m + β - S) ≤ Real.exp (3 * ε * lam) := by
    have hrew : (M + 1 - S) / (m + β - S) =
        1 + (2 * ε * ((m + β) / (m + β - S)) + 1 / (m + β - S)) := by
      dsimp only [M]; field_simp; ring
    rw [hrew]
    refine le_trans (by nlinarith) (Real.add_one_le_exp (3 * ε * lam))
  have hratio_nn : 0 ≤ (M + 1 - S) / (m + β - S) :=
    div_nonneg (by linarith) hβ_diff_pos.le
  have hpow_comb : ((M + 1 - S) / (m + β - S)) ^ s₁ * ((M + 1 - S) / (m + β - S)) ^ s₂ ≤
      Real.exp (512 * Q) := by
    rw [← pow_add]
    calc ((M + 1 - S) / (m + β - S)) ^ (s₁ + s₂)
        ≤ (Real.exp (3 * ε * lam)) ^ (s₁ + s₂) := pow_le_pow_left₀ hratio_nn hratio_le _
      _ = Real.exp (((s₁ + s₂ : ℕ) : ℝ) * (3 * ε * lam)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (3 * (ε * lam * S)) := by push_cast; dsimp only [S]; ring_nf
      _ = Real.exp (192 * Q) := by rw [h64Q]; ring_nf
      _ ≤ Real.exp (512 * Q) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul_nn : 0 ≤ ε * lam * S := by positivity
          linarith only [hmul_nn, h64Q]
  have hc₁_nn : 0 ≤ Ring.choose ((s₁ : ℝ) * (m + β) / S) s₁ := ringChoose_nonneg (by linarith)
  have hc₂_nn : 0 ≤ Ring.choose ((s₂ : ℝ) * (m + β) / S) s₂ := ringChoose_nonneg (by linarith)
  calc Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ * Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂
      ≤ (((M + 1 - S) / (m + β - S)) ^ s₁ * Ring.choose ((s₁ : ℝ) * (m + β) / S) s₁) *
          (((M + 1 - S) / (m + β - S)) ^ s₂ * Ring.choose ((s₂ : ℝ) * (m + β) / S) s₂) :=
        mul_le_mul hpow₁ hpow₂ (ringChoose_nonneg (by linarith)) (by positivity)
    _ = (((M + 1 - S) / (m + β - S)) ^ s₁ * ((M + 1 - S) / (m + β - S)) ^ s₂) *
          (Ring.choose ((s₁ : ℝ) * (m + β) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * (m + β) / S) s₂) := by ring
    _ ≤ Real.exp (512 * Q) *
          (Ring.choose ((s₁ : ℝ) * (m + β) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * (m + β) / S) s₂) :=
        mul_le_mul_of_nonneg_right hpow_comb (mul_nonneg hc₁_nn hc₂_nn)
    _ = Real.exp (512 * Q) * Ring.choose ((s₁ : ℝ) * (m + β) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m + β) / S) s₂ := by ring

private lemma container_choose_caseB {s₁ s₂ : ℕ} {m β ε Q lam : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hSm : (s₁ : ℝ) + (s₂ : ℝ) ≤ m)
    (hm_ub : m ≤ (20 / 19 : ℝ) * ((s₁ : ℝ) + (s₂ : ℝ)))
    (hβ₀ : 0 ≤ β) (hβ_ub : β ≤ 2 * m)
    (hε : 0 < ε) (hlogS : 20 < Real.log ((s₁ : ℝ) + (s₂ : ℝ)))
    (hlam_eq : lam = Real.log ((s₁ : ℝ) + (s₂ : ℝ)))
    (hgapS : 1 ≤ (1 / 100 : ℝ) * ε * ((s₁ : ℝ) + (s₂ : ℝ)))
    (h64Q : ε * lam * ((s₁ : ℝ) + (s₂ : ℝ)) = 64 * Q) :
    Ring.choose ((s₁ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
      Ring.choose ((s₂ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ ≤
      Real.exp (512 * Q) *
        Ring.choose ((s₁ : ℝ) * (m + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set a₁ : ℝ := (s₁ : ℝ) * (m + β) / S
  set a₂ : ℝ := (s₂ : ℝ) * (m + β) / S
  set δ : ℝ := 2 * ε + 1 / (m + β)
  have hS_pos : 0 < S := by positivity
  have hmβ_ge_S : S ≤ m + β := by linarith
  have hmβ_pos : 0 < m + β := hS_pos.trans_le hmβ_ge_S
  have hδ_nn : 0 ≤ δ := by positivity
  have ha₁_ge : (s₁ : ℝ) ≤ a₁ := (le_div_iff₀ hS_pos).mpr (by nlinarith)
  have ha₂_ge : (s₂ : ℝ) ≤ a₂ := (le_div_iff₀ hS_pos).mpr (by nlinarith)
  have harg₁ : (s₁ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / S = (1 + δ) * a₁ := by
    dsimp only [a₁, δ]; field_simp; ring
  have harg₂ : (s₂ : ℝ) * ((1 + 2 * ε) * (m + β) + 1) / S = (1 + δ) * a₂ := by
    dsimp only [a₂, δ]; field_simp; ring
  rw [harg₁, harg₂]
  have hb₁ := ringChoose_one_add_mul_le_exp_log (a := a₁) (δ := δ) s₁ hδ_nn hs₁ ha₁_ge
  have hb₂ := ringChoose_one_add_mul_le_exp_log (a := a₂) (δ := δ) s₂ hδ_nn hs₂ ha₂_ge
  have hmβ_ub : m + β ≤ (60 / 19 : ℝ) * S := by linarith
  have ha₁_ub : a₁ ≤ 4 * S := by
    dsimp only [a₁]
    rw [div_le_iff₀ hS_pos]
    have hs₁_le_S : (s₁ : ℝ) ≤ S := by dsimp only [S]; linarith
    calc (s₁ : ℝ) * (m + β) ≤ S * ((60 / 19 : ℝ) * S) :=
          mul_le_mul hs₁_le_S hmβ_ub hmβ_pos.le hS_pos.le
      _ ≤ 4 * S * S := by nlinarith [sq_nonneg S]
  have ha₂_ub : a₂ ≤ 4 * S := by
    dsimp only [a₂]
    rw [div_le_iff₀ hS_pos]
    have hs₂_le_S : (s₂ : ℝ) ≤ S := by dsimp only [S]; linarith
    calc (s₂ : ℝ) * (m + β) ≤ S * ((60 / 19 : ℝ) * S) :=
          mul_le_mul hs₂_le_S hmβ_ub hmβ_pos.le hS_pos.le
      _ ≤ 4 * S * S := by nlinarith [sq_nonneg S]
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le (Nat.cast_pos.mpr hs₁) ha₁_ge
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le (Nat.cast_pos.mpr hs₂) ha₂_ge
  have hlog_4S : Real.log (4 * S) + 1 ≤ (6 / 5 : ℝ) * lam := by
    rw [Real.log_mul (by norm_num) hS_pos.ne', ← hlam_eq]
    linarith [log_four_add_one_lt_three]
  have hlog_a₁ : Real.log a₁ + 1 ≤ (6 / 5 : ℝ) * lam :=
    (add_le_add_left (Real.log_le_log ha₁_pos ha₁_ub) 1).trans hlog_4S
  have hlog_a₂ : Real.log a₂ + 1 ≤ (6 / 5 : ℝ) * lam :=
    (add_le_add_left (Real.log_le_log ha₂_pos ha₂_ub) 1).trans hlog_4S
  have hδ_ub : δ ≤ (201 / 100 : ℝ) * ε := by
    have hinv : 1 / (m + β) ≤ (1 / 100 : ℝ) * ε := by
      rw [div_le_iff₀ hmβ_pos]
      nlinarith
    dsimp only [δ]; linarith
  have ha_sum : a₁ + a₂ = m + β := by
    dsimp only [a₁, a₂]; rw [← add_div, ← add_mul]; field_simp [S]; dsimp only [S]
  have hexp_le : δ * a₁ * (Real.log a₁ + 1) + δ * a₂ * (Real.log a₂ + 1) ≤ 512 * Q := by
    have hlam_nn : 0 ≤ lam := by linarith
    calc δ * a₁ * (Real.log a₁ + 1) + δ * a₂ * (Real.log a₂ + 1)
        ≤ δ * a₁ * ((6 / 5 : ℝ) * lam) + δ * a₂ * ((6 / 5 : ℝ) * lam) := by gcongr
      _ = δ * (a₁ + a₂) * ((6 / 5 : ℝ) * lam) := by ring
      _ ≤ ((201 / 100 : ℝ) * ε) * ((60 / 19 : ℝ) * S) * ((6 / 5 : ℝ) * lam) := by
          rw [ha_sum]; gcongr
      _ = ((201 / 100 : ℝ) * (60 / 19 : ℝ) * (6 / 5 : ℝ)) * (ε * lam * S) := by ring
      _ ≤ 8 * (ε * lam * S) := by
          have hmul_nn : 0 ≤ ε * lam * S := by positivity
          nlinarith
      _ = 512 * Q := by rw [h64Q]; ring
  have hc₁_nn : 0 ≤ Ring.choose a₁ s₁ := ringChoose_nonneg (by linarith only [ha₁_ge])
  have hc₂_nn : 0 ≤ Ring.choose a₂ s₂ := ringChoose_nonneg (by linarith only [ha₂_ge])
  have ha₂_scaled : (s₂ : ℝ) ≤ (1 + δ) * a₂ :=
    ha₂_ge.trans (le_mul_of_one_le_left ha₂_pos.le (by linarith only [hδ_nn]))
  calc Ring.choose ((1 + δ) * a₁) s₁ * Ring.choose ((1 + δ) * a₂) s₂
      ≤ (Real.exp (δ * a₁ * (Real.log a₁ + 1)) * Ring.choose a₁ s₁) *
          (Real.exp (δ * a₂ * (Real.log a₂ + 1)) * Ring.choose a₂ s₂) :=
        mul_le_mul hb₁ hb₂ (ringChoose_nonneg (by linarith only [ha₂_scaled])) (by positivity)
    _ = Real.exp (δ * a₁ * (Real.log a₁ + 1) + δ * a₂ * (Real.log a₂ + 1)) *
          (Ring.choose a₁ s₁ * Ring.choose a₂ s₂) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (512 * Q) * (Ring.choose a₁ s₁ * Ring.choose a₂ s₂) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (mul_nonneg hc₁_nn hc₂_nn)
    _ = Real.exp (512 * Q) * Ring.choose a₁ s₁ * Ring.choose a₂ s₂ := by ring

/-! ### Main counting theorem in arbitrary abelian groups (Theorem 4.3) -/

/-- Theorem 4.3 (`\label{thm:counting_abeliangroups}`): for any abelian group `G`, subsets
`F₁, F₂ ⊆ G` of size `n`, and sizes `s₁, s₂, m` satisfying the theorem's quantitative bounds, the
number of pairs `(X₁, X₂)` with `Xᵢ ⊆ Fᵢ`, `|Xᵢ| = sᵢ`, and `|X₁ + X₂| ≤ m` is at most
`exp(2^10 m^(1/6) (s₁ + s₂)^(2/3) λ^(2/3) √(log n)) * C(s₁(m+β)/(s₁+s₂), s₁) *
C(s₂(m+β)/(s₁+s₂), s₂)`. -/
theorem thm_counting_abeliangroups {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s₁ s₂ n m : ℕ} (hs : s₁ ≤ s₂)
    (hs₁ : max (Real.sqrt (((s₁ : ℝ) + (s₂ : ℝ)) * Real.log (n : ℝ)))
        (2 ^ 48 * Real.log (n : ℝ) ^ 3 - (s₂ : ℝ)) ≤ (s₁ : ℝ))
    (hm_lo : s₁ + s₂ ≤ m)
    (hm_hi : (m : ℝ) ≤ min ((s₁ : ℝ) ^ 2 / Real.log (n : ℝ))
        (((s₁ : ℝ) + (s₂ : ℝ)) ^ 2 / (2 ^ 48 * Real.log (n : ℝ) ^ 3)))
    {F₁ F₂ : Finset G} (hF₁ : #F₁ = n) (hF₂ : #F₂ = n) :
    let lam := countingLambda s₁ s₂ m
    let β := (maxBoundedSubgroupCard G
      ((m : ℝ) + 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ))) : ℝ)
    (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ) ≤
      Real.exp (2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * ((s₁ : ℝ) + (s₂ : ℝ)) ^ ((2 : ℝ) / 3) *
        lam ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) *
      Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
      Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  classical
  dsimp only
  by_cases hn1 : n ≤ 1
  · have hlog0 : Real.log (n : ℝ) = 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    have hm0 : m = 0 := by
      have hm_le0 : (m : ℝ) ≤ 0 := by
        simpa [hlog0] using hm_hi.trans (min_le_left _ _)
      exact Nat.cast_nonpos.mp hm_le0
    have hs10 : s₁ = 0 := by omega
    have hs20 : s₂ = 0 := by omega
    have hsub : boundedSumsetPairs F₁ F₂ s₁ s₂ m ⊆ {(∅, ∅)} := fun P hP ↦ by
      rw [mem_boundedSumsetPairs_iff] at hP
      have h1 : P.1 = ∅ := card_eq_zero.mp (hP.2.1.trans hs10)
      have h2 : P.2 = ∅ := card_eq_zero.mp (hP.2.2.2.1.trans hs20)
      rw [mem_singleton, Prod.ext_iff]
      exact ⟨h1, h2⟩
    have hcard : (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_singleton (∅, ∅))
    simpa [hs10, hs20, hm0, hlog0] using hcard
  have hn2 : 2 ≤ n := by omega
  by_cases hsn : n < s₂
  · have hemp : boundedSumsetPairs F₁ F₂ s₁ s₂ m = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro P hP
      rw [mem_boundedSumsetPairs_iff] at hP
      have hle : s₂ ≤ n := hP.2.2.2.1 ▸ hF₂ ▸ card_le_card hP.2.2.1
      omega
    rw [hemp, card_empty, Nat.cast_zero]
    set lam := countingLambda s₁ s₂ m
    set β := (maxBoundedSubgroupCard G
      ((m : ℝ) + 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) *
        ((s₁ : ℝ) + (s₂ : ℝ)) ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ))) : ℝ)
    have hS_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by exact_mod_cast (by omega : 0 < s₁ + s₂)
    have hm_ge : (s₁ : ℝ) + (s₂ : ℝ) ≤ (m : ℝ) + β := by
      have h1 : (s₁ : ℝ) + (s₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
      have h2 : 0 ≤ β := Nat.cast_nonneg _
      linarith only [h1, h2]
    have ha₁ : (s₁ : ℝ) ≤ (s₁ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ)) :=
      (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg s₁))
    have ha₂ : (s₂ : ℝ) ≤ (s₂ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ)) :=
      (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hm_ge (Nat.cast_nonneg s₂))
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (ringChoose_nonneg (by linarith only [ha₁])))
      (ringChoose_nonneg (by linarith only [ha₂]))
  push Not at hsn
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set lam : ℝ := countingLambda s₁ s₂ m
  obtain ⟨hS_45, _, hlog_n_20, hlog_S_20, hs₁_ge, hs₂_ge, hS_ge3, hlog_le_s₂, hm_ub_cf, hlam1,
    hlam_le⟩ := counting_params_bounds hn2 hs hsn hs₁ hm_lo hm_hi
  have hS_pos : 0 < S := by positivity
  have hm_ge_S : S ≤ (m : ℝ) := by dsimp only [S]; exact_mod_cast hm_lo
  have hm_ub_248 : (m : ℝ) ≤ S ^ 2 / (2 ^ 48 * Real.log (n : ℝ) ^ 3) :=
    hm_hi.trans (min_le_right _ _)
  set Q : ℝ := (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) *
    Real.sqrt (Real.log (n : ℝ))
  set ε : ℝ := 2 ^ 6 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) *
    Real.sqrt (Real.log (n : ℝ))
  obtain ⟨hε_pos, hε_lt, h4εm, h400Q, h64Q, hεS, hgapA⟩ :=
    eps_and_Q_bounds hm_ge_S hS_45 hlam1 hlam_le hlog_n_20 hm_ub_248
  change 0 < ε at hε_pos
  change ε < 1 / 4 at hε_lt
  change 4 * ε * (m : ℝ) = _ at h4εm
  change 2 ^ 20 * (((4 / 5 : ℝ) * ε)⁻¹) ^ 2 * Real.sqrt (m : ℝ) *
    Real.log (n : ℝ) ^ ((3 : ℝ) / 2) = 400 * Q at h400Q
  change ε * lam * S = 64 * Q at h64Q
  change 1 ≤ (1 / 100 : ℝ) * ε * S at hεS
  change S < (m : ℝ) → (m : ℝ) / ((m : ℝ) - S) ≤ Real.log S →
    1 ≤ (1 / 100 : ℝ) * ε * ((m : ℝ) - S) at hgapA
  set ε' : ℝ := (4 / 5 : ℝ) * ε
  have hε'_pos : 0 < ε' := by positivity
  obtain ⟨𝒜, h𝒜_card, h𝒜_cov, h𝒜_str⟩ := thm_containerfamily_add hε'_pos hlog_le_s₂ hs
    (by omega : s₂ ≤ m) hm_ub_cf hF₁ hF₂
  let 𝒜_good := 𝒜.filter (fun T ↦ s₁ ≤ #T.1 ∧ s₂ ≤ #T.2.1 ∧ #T.2.2 ≤ m)
  have hcov_good : boundedSumsetPairs F₁ F₂ s₁ s₂ m ⊆
      𝒜_good.biUnion (fun T ↦ T.1.powersetCard s₁ ×ˢ T.2.1.powersetCard s₂) := by
    intro P hP
    rw [mem_boundedSumsetPairs_iff] at hP
    obtain ⟨hP1, hP1c, hP2, hP2c, hPsum⟩ := hP
    obtain ⟨T, hTm, hXT1, hXT2, hTB⟩ := h𝒜_cov hP1 hP1c hP2 hP2c hPsum
    refine mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTm, ?_⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨hXT1, hP1c⟩, mem_powersetCard.mpr ⟨hXT2, hP2c⟩⟩⟩
    exact ⟨hP1c ▸ card_le_card hXT1, hP2c ▸ card_le_card hXT2, (card_le_card hTB).trans hPsum⟩
  set β : ℝ := (maxBoundedSubgroupCard G
    ((m : ℝ) + 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) *
      lam ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) : ℝ)
  have hβ_eq : β = (maxBoundedSubgroupCard G ((1 + 4 * ε) * (m : ℝ)) : ℝ) := by
    dsimp only [β]; rw [show (1 + 4 * ε) * (m : ℝ) = (m : ℝ) + 4 * ε * (m : ℝ) by ring, h4εm]
  have hβ_nn : 0 ≤ β := Nat.cast_nonneg _
  have hmβ_ge_S : S ≤ (m : ℝ) + β := by linarith only [hm_ge_S, hβ_nn]
  set M : ℝ := (1 + 2 * ε) * ((m : ℝ) + β)
  have hsM : S ≤ M := by
    have h1e : 1 ≤ 1 + 2 * ε := by linarith only [hε_pos]
    have hmβ_nn : 0 ≤ (m : ℝ) + β := by linarith only [hm_ge_S, hβ_nn, hS_pos]
    exact hmβ_ge_S.trans (le_mul_of_one_le_left hmβ_nn h1e)
  have hT_choose_le : ∀ T ∈ 𝒜_good,
      ((#T.1).choose s₁ : ℝ) * ((#T.2.1).choose s₂ : ℝ) ≤
        Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ * Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂ := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTm, hT1, hT2, hT3⟩ := hT
    obtain ⟨_, _, _, hstr⟩ := h𝒜_str T hTm
    have hsum_le := container_sum_card_le hs₁_ge (by omega : 1 ≤ s₂) hT1 hT2 hT3 hlog_n_20
      hε_pos hε_lt rfl hstr
    rw [← hβ_eq] at hsum_le
    exact natChoose_mul_le_ringChoose_add_one (by omega) hsum_le hsM
  have hS_le_M1 : S ≤ M + 1 := by linarith only [hsM]
  have hr1_M : (s₁ : ℝ) ≤ (s₁ : ℝ) * (M + 1) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hS_le_M1 (Nat.cast_nonneg s₁))
  have hr2_M : (s₂ : ℝ) ≤ (s₂ : ℝ) * (M + 1) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hS_le_M1 (Nat.cast_nonneg s₂))
  have hc1_M : 0 ≤ Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ :=
    ringChoose_nonneg (by linarith only [hr1_M])
  have hc2_M : 0 ≤ Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂ :=
    ringChoose_nonneg (by linarith only [hr2_M])
  have hpair_le : (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ) ≤
      (#𝒜 : ℝ) *
        (Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ * Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂) := by
    have hcard_nat : #(boundedSumsetPairs F₁ F₂ s₁ s₂ m) ≤
        ∑ T ∈ 𝒜_good, (#T.1).choose s₁ * (#T.2.1).choose s₂ := by
      refine (card_le_card hcov_good).trans (card_biUnion_le.trans ?_)
      refine sum_le_sum fun T _ ↦ ?_
      rw [card_product, card_powersetCard, card_powersetCard]
    have hcast : (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ) ≤
        ∑ T ∈ 𝒜_good, ((#T.1).choose s₁ : ℝ) * ((#T.2.1).choose s₂ : ℝ) := by
      exact_mod_cast hcard_nat
    refine hcast.trans ?_
    calc ∑ T ∈ 𝒜_good, ((#T.1).choose s₁ : ℝ) * ((#T.2.1).choose s₂ : ℝ)
        ≤ ∑ _T ∈ 𝒜_good,
            (Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂) :=
          sum_le_sum fun T hT ↦ hT_choose_le T hT
      _ = (#𝒜_good : ℝ) *
            (Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (#𝒜 : ℝ) *
            (Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂) := by
          have hsub : (#𝒜_good : ℝ) ≤ (#𝒜 : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
          exact mul_le_mul_of_nonneg_right hsub (mul_nonneg hc1_M hc2_M)
  have h𝒜_400 : (#𝒜 : ℝ) ≤ Real.exp (400 * Q) := by
    refine h𝒜_card.trans ?_
    rw [h400Q]
  have hchoose_512 :
      Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ * Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂ ≤
        Real.exp (512 * Q) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂ := by
    have hm_nn : 0 ≤ (m : ℝ) := by linarith only [hS_pos, hm_ge_S]
    have hβ_ub_calc : β ≤ 2 * (m : ℝ) := by
      rw [hβ_eq]
      have h14_nn : 0 ≤ (1 + 4 * ε) * (m : ℝ) := by positivity
      have h14_le : (1 + 4 * ε) * (m : ℝ) ≤ 2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε_lt]) hm_nn
      exact (maxBoundedSubgroupCard_le_of_le G h14_nn).trans h14_le
    rcases eq_or_lt_of_le hm_lo with hm_eq | hm_gt
    · have hm_eq_r : (m : ℝ) = S := by dsimp only [S]; exact_mod_cast hm_eq.symm
      have hlam_eq : lam = Real.log S := countingLambda_eq_log_of_eq hm_eq.symm
      exact container_choose_caseB hs₁_ge (by omega) hm_ge_S (by linarith only [hm_eq_r, hS_pos])
        hβ_nn hβ_ub_calc hε_pos hlog_S_20 hlam_eq hεS h64Q
    · have hSm_r : S < (m : ℝ) := by dsimp only [S]; exact_mod_cast hm_gt
      have hdiff_pos : 0 < (m : ℝ) - S := sub_pos.mpr hSm_r
      have hlam_min : lam = min ((m : ℝ) / ((m : ℝ) - S)) (Real.log S) :=
        countingLambda_eq_min_of_gt hm_gt
      by_cases hcaseA : (m : ℝ) / ((m : ℝ) - S) ≤ Real.log S
      · have hlam_eq : lam = (m : ℝ) / ((m : ℝ) - S) := hlam_min.trans (min_eq_left hcaseA)
        exact container_choose_caseA hs₁_ge (by omega) hSm_r hβ_nn hε_pos
          (zero_lt_one.trans hlam1) hlam_eq (hgapA hSm_r hcaseA) h64Q
      · push Not at hcaseA
        have hlam_eq : lam = Real.log S := hlam_min.trans (min_eq_right hcaseA.le)
        have hm_ub_B : (m : ℝ) ≤ (20 / 19 : ℝ) * S := by
          have h1 : 20 * ((m : ℝ) - S) < (m : ℝ) := by
            have := (lt_div_iff₀ hdiff_pos).mp (hlog_S_20.trans hcaseA)
            linarith only [this]
          linarith only [h1]
        exact container_choose_caseB hs₁_ge (by omega) hm_ge_S hm_ub_B hβ_nn hβ_ub_calc
          hε_pos hlog_S_20 hlam_eq hεS h64Q
  have hQ_nn : 0 ≤ Q := by positivity
  have hexp_1024 : Real.exp (400 * Q) * Real.exp (512 * Q) ≤ Real.exp (2 ^ 10 * Q) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [hQ_nn]
  have hr1' : (s₁ : ℝ) ≤ (s₁ : ℝ) * ((m : ℝ) + β) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hmβ_ge_S (Nat.cast_nonneg s₁))
  have hr2' : (s₂ : ℝ) ≤ (s₂ : ℝ) * ((m : ℝ) + β) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hmβ_ge_S (Nat.cast_nonneg s₂))
  have hc₁_nn : 0 ≤ Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ :=
    ringChoose_nonneg (by linarith only [hr1'])
  have hc₂_nn : 0 ≤ Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂ :=
    ringChoose_nonneg (by linarith only [hr2'])
  have h10Q : 2 ^ 10 * Q = 2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) *
      lam ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) := by
    dsimp only [Q]; ring
  calc (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ)
      ≤ (#𝒜 : ℝ) *
          (Ring.choose ((s₁ : ℝ) * (M + 1) / S) s₁ * Ring.choose ((s₂ : ℝ) * (M + 1) / S) s₂) :=
        hpair_le
    _ ≤ Real.exp (400 * Q) *
          (Real.exp (512 * Q) *
            Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂) :=
        mul_le_mul h𝒜_400 hchoose_512 (mul_nonneg hc1_M hc2_M) (Real.exp_nonneg _)
    _ = (Real.exp (400 * Q) * Real.exp (512 * Q)) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂ := by ring
    _ ≤ Real.exp (2 ^ 10 * Q) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp_1024 hc₁_nn) hc₂_nn
    _ = Real.exp (2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) *
          lam ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / S) s₂ := by
        rw [h10Q]

/-! ### Asymptotic counting corollary over arbitrary abelian groups (Theorem 1.2) -/

private lemma rpow_one_sixth_sixteen_le_two : (16 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
  have h : (16 : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 ^ 6 : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  exact h.trans_eq (by simpa using h2)

section EasyMain

universe u

/-- Theorem 1.2 (`\label{thm:easymain_counting}`): asymptotic counting upper bound on pairs
`(X₁, X₂) ∈ binom(F₁, s₁) × binom(F₂, s₂)` with `|X₁ + X₂| ≤ m` in an arbitrary abelian group
`G`, deduced from `thm_counting_abeliangroups`. -/
theorem thm_easymain_counting :
    ∀ (c ε₁ ε₂ : ℝ), 0 < c → 0 < ε₁ → 0 < ε₂ →
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧
    ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] {n s₂ s₁ m : ℕ} {F₁ F₂ : Finset G},
      N₀ ≤ n → 1 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ n → c * (s₂ : ℝ) ≤ (s₁ : ℝ) →
      s₁ + s₂ ≤ m →
      (m : ℝ) ≤ η * (s₂ : ℝ) ^ 2 / (Real.log (s₂ : ℝ) ^ 4 * Real.log (n : ℝ) ^ 3) →
      #F₁ = n → #F₂ = n →
      let β := (maxBoundedSubgroupCard G ((1 + ε₂) * (m : ℝ)) : ℝ)
      (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ) ≤
        (2 : ℝ) ^ (ε₁ * (s₂ : ℝ)) *
        Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  intro c ε₁ ε₂ hc hε₁ hε₂
  let η : ℝ := min ((2 : ℝ)⁻¹ ^ 52)
    (min (c ^ 2 / 32) (min ((ε₂ / 2 ^ 9) ^ 6) ((ε₁ / 2 ^ 13) ^ 6)))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, 3, hη_pos, ?_⟩
  intro G _ _ n s₂ s₁ m F₁ F₂ hn hs₁_pos hs hs₂n hcs hm_lo hm_ub hF₁ hF₂
  dsimp only
  have hη_52 : η ≤ (2 : ℝ)⁻¹ ^ 52 := min_le_left _ _
  have hη_c : η ≤ c ^ 2 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_ε₂ : η ≤ (ε₂ / 2 ^ 9) ^ 6 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_ε₁ : η ≤ (ε₁ / 2 ^ 13) ^ 6 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_n_gt1 : 1 < Real.log (n : ℝ) := log_gt_one_of_three_le hn
  have hlog_n_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_n_gt1
  have hs₂_ge2 : 2 ≤ s₂ := by
    by_contra hs₂_lt
    have hs₂_eq1 : s₂ = 1 := by omega
    have hm_le0 : (m : ℝ) ≤ 0 := by simpa [hs₂_eq1] using hm_ub
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    linarith
  have hlog_s₂_gt : (1 / 2 : ℝ) < Real.log (s₂ : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hs₂_ge2))
  have hlog_s₂_pos : 0 < Real.log (s₂ : ℝ) := by linarith
  have hlog4_gt : (1 / 16 : ℝ) < Real.log (s₂ : ℝ) ^ 4 := by
    have hpow := pow_lt_pow_left₀ hlog_s₂_gt (by positivity) (by decide : 4 ≠ 0)
    linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast (by omega : 0 < s₂)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  have hS_pos : 0 < S := by positivity
  have hs₂_le_S : (s₂ : ℝ) ≤ S := by
    dsimp only [S]; linarith [show (0 : ℝ) ≤ (s₁ : ℝ) by positivity]
  have hS_le_2s₂ : S ≤ 2 * (s₂ : ℝ) := by
    have : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
    dsimp only [S]; linarith
  have hm_16η : (m : ℝ) ≤ 16 * η * (s₂ : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3 := by
    refine hm_ub.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : η * (s₂ : ℝ) ^ 2 * Real.log (n : ℝ) ^ 3 ≤
        16 * η * (s₂ : ℝ) ^ 2 * (Real.log (s₂ : ℝ) ^ 4 * Real.log (n : ℝ) ^ 3) := by
      have h16 : (1 : ℝ) ≤ 16 * Real.log (s₂ : ℝ) ^ 4 := by linarith
      calc η * (s₂ : ℝ) ^ 2 * Real.log (n : ℝ) ^ 3
          = (η * (s₂ : ℝ) ^ 2 * Real.log (n : ℝ) ^ 3) * 1 := (mul_one _).symm
        _ ≤ (η * (s₂ : ℝ) ^ 2 * Real.log (n : ℝ) ^ 3) * (16 * Real.log (s₂ : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = 16 * η * (s₂ : ℝ) ^ 2 * (Real.log (s₂ : ℝ) ^ 4 * Real.log (n : ℝ) ^ 3) := by ring
    exact hmul
  have hs₂_lb : Real.log (n : ℝ) ^ 3 ≤ 16 * η * (s₂ : ℝ) := by
    have hs₂_le_m : (s₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : s₂ ≤ m)
    have h1 : (s₂ : ℝ) ≤ 16 * η * (s₂ : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3 := hs₂_le_m.trans hm_16η
    have h2 : (s₂ : ℝ) * Real.log (n : ℝ) ^ 3 ≤ 16 * η * (s₂ : ℝ) * (s₂ : ℝ) := by
      linarith [(le_div_iff₀ (by positivity)).mp h1]
    exact le_of_mul_le_mul_right (by linarith) hs₂_pos
  have hS_48 : 2 ^ 48 * Real.log (n : ℝ) ^ 3 ≤ S := by
    have h16_le : 16 * η ≤ (2 : ℝ)⁻¹ ^ 48 := by
      calc 16 * η ≤ 16 * (2 : ℝ)⁻¹ ^ 52 := by linarith
        _ = (2 : ℝ)⁻¹ ^ 48 := by norm_num
    have h248_inv : (2 : ℝ) ^ 48 * (16 * η) ≤ 1 := by
      nlinarith [show (2 : ℝ) ^ 48 * (2 : ℝ)⁻¹ ^ 48 = 1 by norm_num]
    have hmul : 2 ^ 48 * Real.log (n : ℝ) ^ 3 ≤ (s₂ : ℝ) := by
      calc 2 ^ 48 * Real.log (n : ℝ) ^ 3 ≤ 2 ^ 48 * (16 * η * (s₂ : ℝ)) := by gcongr
        _ = (2 ^ 48 * (16 * η)) * (s₂ : ℝ) := by ring
        _ ≤ 1 * (s₂ : ℝ) := mul_le_mul_of_nonneg_right h248_inv hs₂_pos.le
        _ = (s₂ : ℝ) := one_mul _
    exact hmul.trans hs₂_le_S
  have hs₁_sqrt : Real.sqrt (S * Real.log (n : ℝ)) ≤ (s₁ : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hlog_sq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith only [hlog_n_gt1]
    have hcub : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 3 := by nlinarith only [hlog_sq, hlog_n_gt1]
    have h16c : 16 * η ≤ c ^ 2 / 2 := by linarith only [hη_c]
    have h2log : 2 * Real.log (n : ℝ) ≤ c ^ 2 * (s₂ : ℝ) := by
      calc 2 * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) ^ 3 := by linarith only [hcub]
        _ ≤ 2 * (16 * η * (s₂ : ℝ)) := by linarith only [hs₂_lb]
        _ ≤ 2 * ((c ^ 2 / 2) * (s₂ : ℝ)) := by gcongr
        _ = c ^ 2 * (s₂ : ℝ) := by ring
    calc S * Real.log (n : ℝ) ≤ (2 * (s₂ : ℝ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hS_le_2s₂ hlog_n_pos.le
      _ = (s₂ : ℝ) * (2 * Real.log (n : ℝ)) := by ring
      _ ≤ (s₂ : ℝ) * (c ^ 2 * (s₂ : ℝ)) := mul_le_mul_of_nonneg_left h2log hs₂_pos.le
      _ = (c * (s₂ : ℝ)) ^ 2 := by ring
      _ ≤ (s₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
  have hs₁_max : max (Real.sqrt (S * Real.log (n : ℝ)))
      (2 ^ 48 * Real.log (n : ℝ) ^ 3 - (s₂ : ℝ)) ≤ (s₁ : ℝ) :=
    max_le hs₁_sqrt (by dsimp only [S] at hS_48; linarith only [hS_48])
  have hm_hi_main : (m : ℝ) ≤ min ((s₁ : ℝ) ^ 2 / Real.log (n : ℝ))
      (S ^ 2 / (2 ^ 48 * Real.log (n : ℝ) ^ 3)) := by
    refine le_min ?_ ?_
    · have hlog_sq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith only [hlog_n_gt1]
      have hcub : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 3 := by
        nlinarith only [hlog_sq, hlog_n_gt1]
      have hc2 : 16 * η ≤ c ^ 2 := by linarith only [hη_c, sq_nonneg c]
      calc (m : ℝ) ≤ 16 * η * (s₂ : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3 := hm_16η
        _ ≤ c ^ 2 * (s₂ : ℝ) ^ 2 / Real.log (n : ℝ) :=
            div_le_div₀ (by positivity) (by gcongr) hlog_n_pos hcub
        _ = (c * (s₂ : ℝ)) ^ 2 / Real.log (n : ℝ) := by ring
        _ ≤ (s₁ : ℝ) ^ 2 / Real.log (n : ℝ) := by gcongr
    · have h16_le : 16 * η ≤ (2 : ℝ)⁻¹ ^ 48 := by
        calc 16 * η ≤ 16 * (2 : ℝ)⁻¹ ^ 52 := by linarith only [hη_52]
          _ = (2 : ℝ)⁻¹ ^ 48 := by norm_num
      have hS2 : (s₂ : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs₂_pos.le hs₂_le_S 2
      calc (m : ℝ) ≤ 16 * η * (s₂ : ℝ) ^ 2 / Real.log (n : ℝ) ^ 3 := hm_16η
        _ ≤ (2 : ℝ)⁻¹ ^ 48 * S ^ 2 / Real.log (n : ℝ) ^ 3 := by gcongr
        _ = S ^ 2 / (2 ^ 48 * Real.log (n : ℝ) ^ 3) := by ring
  have hmain := thm_counting_abeliangroups hs hs₁_max hm_lo hm_hi_main hF₁ hF₂
  dsimp only at hmain
  set lam : ℝ := countingLambda s₁ s₂ m
  set β_count := (maxBoundedSubgroupCard G
    ((m : ℝ) + 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) *
      S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) : ℝ)
  set β_easy := (maxBoundedSubgroupCard G ((1 + ε₂) * (m : ℝ)) : ℝ)
  have hlam1 : 1 ≤ lam := one_le_countingLambda (by omega) hm_lo
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  have hlam_le_logS : lam ≤ Real.log S := countingLambda_le_log (by omega)
  have hlam_le_2log : lam ≤ 2 * Real.log (s₂ : ℝ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (s₂ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hs₂_ge2)
    have hlogS_le : Real.log S ≤ Real.log (2 * (s₂ : ℝ)) :=
      Real.log_le_log hS_pos hS_le_2s₂
    rw [Real.log_mul (by norm_num) hs₂_pos.ne'] at hlogS_le
    linarith only [hlam_le_logS, hlog2_le, hlogS_le]
  have hm_16η_S : (m : ℝ) ≤ 16 * η * S ^ 2 / Real.log (n : ℝ) ^ 3 := by
    have hS2 : (s₂ : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs₂_pos.le hs₂_le_S 2
    exact hm_16η.trans (by gcongr)
  have hm16_ub_easy : (m : ℝ) ^ ((1 : ℝ) / 6) ≤
      (16 * η) ^ ((1 : ℝ) / 6) * S ^ ((1 : ℝ) / 3) / Real.sqrt (Real.log (n : ℝ)) := by
    have hpow := Real.rpow_le_rpow hm_pos.le hm_16η_S (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hbase : (16 * η * S ^ 2 / Real.log (n : ℝ) ^ 3) ^ ((1 : ℝ) / 6) =
        (16 * η) ^ ((1 : ℝ) / 6) * S ^ ((1 : ℝ) / 3) / Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hS2 : (S ^ (2 : ℕ)) ^ ((1 : ℝ) / 6) = S ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
      have hl3 : (Real.log (n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) = Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_n_pos.le, Real.sqrt_eq_rpow]; norm_num
      rw [hS2, hl3]
    exact hpow.trans_eq hbase
  have hβ_arg_le : (m : ℝ) + 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) *
      S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ)) ≤
      (1 + ε₂) * (m : ℝ) := by
    have hm76_eq : (m : ℝ) ^ ((7 : ℝ) / 6) = (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) := by
      conv_rhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]; norm_num
    have hlam_neg1 : lam ^ (-(1 : ℝ) / 3) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num : -(1 : ℝ) / 3 ≤ 0)
      simpa using h
    have hcoeff_ub : 2 ^ 8 * (16 * η) ^ ((1 : ℝ) / 6) ≤ ε₂ := by
      have hη16 : η ^ ((1 : ℝ) / 6) ≤ ε₂ / 2 ^ 9 := by
        have h := Real.rpow_le_rpow hη_pos.le hη_ε₂ (by norm_num : (0 : ℝ) ≤ 1 / 6)
        have heq : ((ε₂ / 2 ^ 9) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = ε₂ / 2 ^ 9 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact h.trans_eq heq
      rw [Real.mul_rpow (by norm_num) hη_pos.le]
      calc 2 ^ 8 * ((16 : ℝ) ^ ((1 : ℝ) / 6) * η ^ ((1 : ℝ) / 6))
          ≤ 2 ^ 8 * (2 * (ε₂ / 2 ^ 9)) := by
            gcongr; exact rpow_one_sixth_sixteen_le_two
        _ = ε₂ := by ring
    have hScanc : S ^ ((1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hS_pos]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_n_pos
    have hterm : 2 ^ 8 * (m : ℝ) ^ ((7 : ℝ) / 6) * S ^ (-(1 : ℝ) / 3) * lam ^ (-(1 : ℝ) / 3) *
        Real.sqrt (Real.log (n : ℝ)) ≤ ε₂ * (m : ℝ) := by
      rw [hm76_eq]
      calc 2 ^ 8 * ((m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ)) * S ^ (-(1 : ℝ) / 3) *
            lam ^ (-(1 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))
          ≤ 2 ^ 8 * (((16 * η) ^ ((1 : ℝ) / 6) * S ^ ((1 : ℝ) / 3) /
              Real.sqrt (Real.log (n : ℝ))) * (m : ℝ)) *
            S ^ (-(1 : ℝ) / 3) * 1 * Real.sqrt (Real.log (n : ℝ)) := by gcongr
        _ = (2 ^ 8 * (16 * η) ^ ((1 : ℝ) / 6)) * (S ^ ((1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 3)) *
            (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))) * (m : ℝ) := by ring
        _ = (2 ^ 8 * (16 * η) ^ ((1 : ℝ) / 6)) * (m : ℝ) := by
            rw [hScanc, div_self hsqrt_pos.ne', mul_one, mul_one]
        _ ≤ ε₂ * (m : ℝ) := mul_le_mul_of_nonneg_right hcoeff_ub hm_pos.le
    linarith only [hterm]
  have hβ_le : β_count ≤ β_easy :=
    Nat.cast_le.mpr (maxBoundedSubgroupCard_mono G hβ_arg_le)
  have hS_le_m : S ≤ (m : ℝ) := by dsimp only [S]; exact_mod_cast hm_lo
  have hβ_nn : 0 ≤ β_count := Nat.cast_nonneg _
  have hS_le_mβ : S ≤ (m : ℝ) + β_count := by linarith only [hS_le_m, hβ_nn]
  have ha₁_ge : (s₁ : ℝ) ≤ (s₁ : ℝ) * ((m : ℝ) + β_count) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hS_le_mβ (Nat.cast_nonneg s₁))
  have ha₂_ge : (s₂ : ℝ) ≤ (s₂ : ℝ) * ((m : ℝ) + β_count) / S :=
    (le_div_iff₀ hS_pos).mpr (mul_le_mul_of_nonneg_left hS_le_mβ (Nat.cast_nonneg s₂))
  have hchoose₁ : Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β_count) / S) s₁ ≤
      Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β_easy) / S) s₁ :=
    ringChoose_mono s₁ (by linarith only [ha₁_ge]) (by gcongr)
  have hchoose₂ : Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β_count) / S) s₂ ≤
      Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β_easy) / S) s₂ :=
    ringChoose_mono s₂ (by linarith only [ha₂_ge]) (by gcongr)
  have hc₁_nn : 0 ≤ Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β_count) / S) s₁ :=
    ringChoose_nonneg (by linarith only [ha₁_ge])
  have hc₂_nn : 0 ≤ Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β_count) / S) s₂ :=
    ringChoose_nonneg (by linarith only [ha₂_ge])
  have hm16_exact : (m : ℝ) ^ ((1 : ℝ) / 6) ≤ η ^ ((1 : ℝ) / 6) * (s₂ : ℝ) ^ ((1 : ℝ) / 3) *
      Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
    have hpow := Real.rpow_le_rpow hm_pos.le hm_ub (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hbase :
        (η * (s₂ : ℝ) ^ 2 / (Real.log (s₂ : ℝ) ^ 4 * Real.log (n : ℝ) ^ 3)) ^ ((1 : ℝ) / 6) =
        η ^ ((1 : ℝ) / 6) * (s₂ : ℝ) ^ ((1 : ℝ) / 3) *
          Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3) * (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hη_pos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hs2_2 : ((s₂ : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 6) = (s₂ : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs₂_pos.le]; norm_num
      have hls4 : (Real.log (s₂ : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 6) =
          (Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_s₂_pos.le,
          show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hlog_s₂_pos.le, inv_inv]
        norm_num
      have hln3 :
          (Real.log (n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 6) = Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_n_pos.le, Real.sqrt_eq_rpow]; norm_num
      rw [hs2_2, hls4, hln3, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, inv_inv]
    exact hpow.trans_eq hbase
  have hS23_ub : S ^ ((2 : ℝ) / 3) ≤ 2 * (s₂ : ℝ) ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow hS_pos.le hS_le_2s₂ (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) hs₂_pos.le] at h
    have h223 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
    exact h.trans (mul_le_mul_of_nonneg_right h223 (by positivity))
  have hlam23_ub : lam ^ ((2 : ℝ) / 3) ≤ 2 * Real.log (s₂ : ℝ) ^ ((2 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow hlam_pos.le hlam_le_2log (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) hlog_s₂_pos.le] at h
    have h223 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
    exact h.trans (mul_le_mul_of_nonneg_right h223 (by positivity))
  have hexp_arg : 2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) *
      Real.sqrt (Real.log (n : ℝ)) ≤ Real.log 2 * (ε₁ * (s₂ : ℝ)) := by
    have hη_e1 : η ^ ((1 : ℝ) / 6) ≤ ε₁ / 2 ^ 13 := by
      have h := Real.rpow_le_rpow hη_pos.le hη_ε₁ (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have heq : ((ε₁ / 2 ^ 13) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = ε₁ / 2 ^ 13 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      exact h.trans_eq heq
    have hs2_canc : (s₂ : ℝ) ^ ((1 : ℝ) / 3) * (s₂ : ℝ) ^ ((2 : ℝ) / 3) = (s₂ : ℝ) := by
      rw [← Real.rpow_add hs₂_pos]; norm_num
    have hls_canc :
        Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3) * Real.log (s₂ : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hlog_s₂_pos]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_n_pos
    calc 2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ))
        ≤ 2 ^ 10 * (η ^ ((1 : ℝ) / 6) * (s₂ : ℝ) ^ ((1 : ℝ) / 3) *
            Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3) * (Real.sqrt (Real.log (n : ℝ)))⁻¹) *
            (2 * (s₂ : ℝ) ^ ((2 : ℝ) / 3)) * (2 * Real.log (s₂ : ℝ) ^ ((2 : ℝ) / 3)) *
            Real.sqrt (Real.log (n : ℝ)) := by gcongr
      _ = 2 ^ 12 * η ^ ((1 : ℝ) / 6) * ((s₂ : ℝ) ^ ((1 : ℝ) / 3) * (s₂ : ℝ) ^ ((2 : ℝ) / 3)) *
            (Real.log (s₂ : ℝ) ^ (-(2 : ℝ) / 3) * Real.log (s₂ : ℝ) ^ ((2 : ℝ) / 3)) *
            ((Real.sqrt (Real.log (n : ℝ)))⁻¹ * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ = 2 ^ 12 * η ^ ((1 : ℝ) / 6) * (s₂ : ℝ) := by
          rw [hs2_canc, hls_canc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one, mul_one]
      _ ≤ 2 ^ 12 * (ε₁ / 2 ^ 13) * (s₂ : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (ε₁ * (s₂ : ℝ)) := by ring
      _ ≤ Real.log 2 * (ε₁ * (s₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right log_two_gt_half.le (by positivity)
  have hexp_2 : Real.exp (2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) *
      lam ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (n : ℝ))) ≤ (2 : ℝ) ^ (ε₁ * (s₂ : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (ε₁ * (s₂ : ℝ))]
    exact Real.exp_le_exp.mpr hexp_arg
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ (ε₁ * (s₂ : ℝ)) := by positivity
  calc (#(boundedSumsetPairs F₁ F₂ s₁ s₂ m) : ℝ)
      ≤ Real.exp (2 ^ 10 * (m : ℝ) ^ ((1 : ℝ) / 6) * S ^ ((2 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3) *
          Real.sqrt (Real.log (n : ℝ))) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β_count) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β_count) / S) s₂ := hmain
    _ ≤ (2 : ℝ) ^ (ε₁ * (s₂ : ℝ)) *
          Ring.choose ((s₁ : ℝ) * ((m : ℝ) + β_easy) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * ((m : ℝ) + β_easy) / S) s₂ :=
        mul_le_mul (mul_le_mul hexp_2 hchoose₁ hc₁_nn h2pow_nn) hchoose₂ hc₂_nn
          (mul_nonneg h2pow_nn (hc₁_nn.trans hchoose₁))

end EasyMain

end Papers.arxiv_2108_06253
