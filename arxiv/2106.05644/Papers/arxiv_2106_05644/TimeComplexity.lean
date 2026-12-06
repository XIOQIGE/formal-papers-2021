module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import Papers.arxiv_2106_05644.Concentration
public import Papers.arxiv_2106_05644.Recovery
public import Papers.arxiv_2106_05644.SparseSolver

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Recovery Corollary and Time Complexity of Algorithm 1

This module proves the partial-recovery formulation of Theorem 1 and the full time-complexity
analysis of Algorithm 1 (`\label{coro:time}`, Appendix A.2) in `arXiv:2106.05644v1`
(Wang–Liu–Zhou–So) under standard Lean axioms by connecting `Recovery.lean` with the constructive
sparse projected-power solver (`SparseSolver.lean`):

- **Partial-recovery phrasing of Theorem 1 (`thm_1_partialRecovery`)**: states Theorem 1
  directly in terms of `partialRecoveryCond`.
- **Algorithm 1 time complexity (`coro_time_explicit`, `coro_time`)**: proves Corollary 1
  (`\label{coro:time}`, Appendix A.2) with explicit universal step-count constant `910`: when
  `IsSymmetricSBM P p q Hstar A`, `p = α log n / n`, `q = β log n / n`, and
  `√K < √α - √β`, executing `runPpmSolver` for `ppmTotalIters n` iterations outputs `H* Q` in at
  most `910 * (K^2 + 3 α + 3 (K - 1) β) * n (log n)^2 / log log n` arithmetic operations with
  probability at least `1 - n^{-c}` (`c > 0`, explicit finite-sample tail in `coro_time_explicit`).

## Main declarations

- `Papers.arxiv_2106_05644.thm_1_partialRecovery`
- `Papers.arxiv_2106_05644.coro_time_explicit`
- `Papers.arxiv_2106_05644.coro_time`

## Source correspondence

- `PPM.tex`, and Appendix A.2 (lines 1162–1184).

## Formalization Notes

None in the complexity bounds or partial-recovery statements formalized in this module.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Partial-Recovery Formulation of Theorem 1 -/

section PartialRecoveryCorollary

/-- **Theorem 1 via `partialRecoveryCond`**: for
every initialization `H₀` satisfying `partialRecoveryCond H₀ Hstar (ppmTheta K α β γ)` and every
Algorithm 1 trajectory `IsPpmTrajectory (A ω) H₀ H`, `H` converges to `Hstar * Q` for a
valid community-label permutation `Q` within `ppmTotalIters n` steps and stabilizes thereafter,
with probability at least `1 - n ^ (-c)`. -/
theorem thm_1_partialRecovery.{u} (K : ℕ) (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N₀ : ℝ,
      ∀ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℝ}
        {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ},
        IsSymmetricSBM P p q Hstar A →
        p = α * Real.log n / n →
        q = β * Real.log n / n →
        N₀ < (n : ℝ) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ,
            partialRecoveryCond H₀ Hstar (ppmTheta K α β γ) →
            ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
              IsPpmTrajectory (A ω) H₀ H →
              ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
                H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} := by
  obtain ⟨γ, hγ, c, hc, N₀, hthm⟩ := thm_1.{u} K hK hβ hthr
  refine ⟨γ, hγ, c, hc, N₀, fun {n Ω} _ P p q Hstar A h hp_eq hq_eq hn ↦ ?_⟩
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := hthm h hp_eq hq_eq hn
  have hsub :
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
          H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
          ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β γ * Real.sqrt n →
          IsPpmTrajectory (A ω) H₀ H →
          H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} ⊆
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ,
        partialRecoveryCond H₀ Hstar (ppmTheta K α β γ) →
        ∀ H : ℕ → Matrix (Fin n) (Fin K) ℝ,
          IsPpmTrajectory (A ω) H₀ H →
          ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
            H (ppmTotalIters n) = Hstar * Q ∧ ∀ k ≥ ppmTotalIters n, H k = Hstar * Q} := by
    intro ω hω H₀ hinit H htraj
    obtain ⟨hH₀, Q, hQ, hdist⟩ := partialRecoveryCond_iff.mp hinit
    exact ⟨Q, hQ, hω H₀ Q H hH₀ hQ hdist htraj⟩
  exact h1.trans (measureReal_mono hsub (measure_ne_top P _))

end PartialRecoveryCorollary

/-! ### Logarithmic and Complexity-Arithmetic Helpers -/

section ComplexityHelpers

private theorem beta_lt_alpha_tc {K : ℕ} (hK : 0 < K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) : β < α := by
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hsqrt_lt : Real.sqrt β < Real.sqrt α := by linarith
  exact (Real.sqrt_lt_sqrt_iff hβ.le).mp hsqrt_lt

private theorem eight_le_max_tc {x : ℝ} (hx : 0 < x) :
    (8 : ℝ) ≤ max (64 * x) (1 / x) := by
  by_cases h : (8 : ℝ) ≤ 64 * x
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have hlt : 8 < 1 / x := (lt_div_iff₀ hx).mpr (by linarith)
    exact hlt.le.trans (le_max_right _ _)

private theorem eight_lt_log_of_threshold {n K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hn_thr : ppmThresholdN K α β (ppmGamma K α β) (ppmC₁ α) < n) :
    (8 : ℝ) < Real.log n := by
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  have hα : 0 < α := hβ.trans (beta_lt_alpha_tc hK_pos hβ hthr)
  have hγ : 0 < ppmGamma K α β := ppmGamma_pos hK_pos hβ hthr
  have hc₁ : 0 < ppmC₁ α := ppmC₁_pos hα
  rw [ppmThresholdN_def] at hn_thr
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos _) hn_thr
  have hlog_thr := (Real.lt_log_iff_exp_lt hn_pos).mpr hn_thr
  have h8 : (8 : ℝ) ≤ max (64 * (ppmC₁ α ^ 2 / ppmGamma K α β ^ 2))
      (1 / (ppmC₁ α ^ 2 / ppmGamma K α β ^ 2)) :=
    eight_le_max_tc (by positivity)
  rw [show 64 * (ppmC₁ α ^ 2 / ppmGamma K α β ^ 2) =
      64 * ppmC₁ α ^ 2 / ppmGamma K α β ^ 2 by ring,
    show 1 / (ppmC₁ α ^ 2 / ppmGamma K α β ^ 2) =
      ppmGamma K α β ^ 2 / ppmC₁ α ^ 2 by field_simp [hc₁.ne', hγ.ne']] at h8
  exact lt_of_le_of_lt (h8.trans (le_max_left _ _)) hlog_thr

private theorem two_lt_log_log_of_eight_lt {n : ℕ} (hlog : (8 : ℝ) < Real.log n) :
    (2 : ℝ) < Real.log (Real.log n) := by
  have h2 : (2 : ℝ) < Real.log 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    have hlog2 := Real.log_two_gt_d9
    norm_num at hlog2 ⊢
    linarith
  exact h2.trans (Real.log_lt_log (by norm_num) hlog)

private theorem totalIters_ge_two_of_eight_lt {n : ℕ} :
    2 ≤ ppmTotalIters n := by
  rw [ppmTotalIters_def, ppmN1_def]
  omega

private theorem totalIters_le_fourteen_mul {n : ℕ} (hlog : (8 : ℝ) < Real.log n) :
    (ppmTotalIters n : ℝ) ≤ 14 * (Real.log n / Real.log (Real.log n)) := by
  set L : ℝ := Real.log n
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := lt_trans (by norm_num) hlog
  have hLL_gt2 : (2 : ℝ) < LL := two_lt_log_log_of_eight_lt hlog
  have hLL_pos : 0 < LL := lt_trans (by norm_num) hLL_gt2
  have hceil1 : (Nat.ceil (2 * LL) : ℝ) < 2 * LL + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil2 : (Nat.ceil (2 * L / LL) : ℝ) < 2 * L / LL + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hLL_sq_le : LL ^ 2 ≤ 4 * L := by
    have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hlog_sqrt : LL = 2 * Real.log (Real.sqrt L) := by
      calc
        LL = Real.log (Real.sqrt L ^ 2) := by dsimp [LL]; rw [Real.sq_sqrt hL_pos.le]
        _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
    have hle_sqrt : LL ≤ 2 * Real.sqrt L := by
      rw [hlog_sqrt]
      linarith [Real.log_le_sub_one_of_pos hsqrtL_pos]
    have hsq := pow_le_pow_left₀ hLL_pos.le hle_sqrt 2
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt hL_pos.le] at hsq
  have hLL_le_div : LL ≤ 4 * (L / LL) := by
    have h1 : LL ≤ 4 * L / LL := (le_div_iff₀ hLL_pos).mpr (by linarith [hLL_sq_le])
    rwa [mul_div_assoc] at h1
  have hLL_le_L : LL ≤ L := by
    dsimp [LL]
    linarith [Real.log_le_sub_one_of_pos hL_pos]
  have hone_le_div : 1 ≤ L / LL := (one_le_div hLL_pos).mpr hLL_le_L
  have htot_eq : (ppmTotalIters n : ℝ) =
      (Nat.ceil (2 * LL) : ℝ) + (Nat.ceil (2 * L / LL) : ℝ) + 2 := by
    rw [ppmTotalIters_eq]
    push_cast
    rfl
  have h2L : 2 * L / LL = 2 * (L / LL) := mul_div_assoc _ _ _
  rw [htot_eq]
  linarith

private theorem nat_log2_add_two_add_one_le {n : ℕ} (hlog : (8 : ℝ) < Real.log n) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 2 * Real.log n := by
  have hL_pos : 0 < Real.log n := lt_trans (by norm_num) hlog
  have hexp8 : Real.exp 8 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.cast_zero, Real.log_zero] at hlog
      linarith
    · exact (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hn_pos)).mp hlog
  have hn_gt256 : 256 < n := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h256 : (256 : ℝ) < Real.exp 8 := by
      calc
        (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ h2_lt_e (by norm_num) (by decide)
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    exact_mod_cast h256.trans hexp8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (2 : ℝ) ^ (Nat.log 2 (n + 2)) ≤ 2 * (n : ℝ) := by
    have hnat : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hcast : ((2 ^ Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    exact hcast.trans hn2
  have hlog_pow : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log n := by
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 (n + 2))) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_mul (by norm_num) hn_pos.ne'] at h1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have hd := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hnat_log_le : (Nat.log 2 (n + 2) : ℝ) ≤ 1 + Real.log n / Real.log 2 := by
    have hdiv : (Nat.log 2 (n + 2) : ℝ) ≤ (Real.log 2 + Real.log n) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog_pow
    rwa [add_div, div_self hlog2_pos.ne'] at hdiv
  have hdiv_le : Real.log n / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log n := by
    rw [div_eq_mul_inv, mul_comm]
    have hinv : (Real.log 2)⁻¹ ≤ (3 / 2 : ℝ) :=
      inv_le_of_inv_le₀ (by norm_num)
        (by rw [inv_eq_one_div, div_le_iff₀ (by norm_num)]; linarith)
    exact mul_le_mul_of_nonneg_right hinv hL_pos.le
  push_cast
  linarith

private theorem total_cost_bound_of_nnz {n K : ℕ} (hK : 2 ≤ K) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hlog : (8 : ℝ) < Real.log n) {nnz : ℕ} (cost : ℕ)
    (hcost : cost ≤
      ppmTotalIters n * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * nnz))
    (hnnz : (nnz : ℝ) < ((3 * α + 3 * ((K : ℝ) - 1) * β) / K) * n * Real.log n) :
    (cost : ℝ) ≤
      910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
        (n * (Real.log n) ^ 2 / Real.log (Real.log n))) := by
  have hL_pos : 0 < Real.log n := lt_trans (by norm_num) hlog
  have hLL_pos : 0 < Real.log (Real.log n) :=
    lt_trans (by norm_num) (two_lt_log_log_of_eight_lt hlog)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK2_ge : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith
  have hαβ_pos : 0 ≤ 3 * α + 3 * ((K : ℝ) - 1) * β := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcost_cast : (cost : ℝ) ≤
      (ppmTotalIters n : ℝ) *
        (32 * (K : ℝ) ^ 2 * (n : ℝ) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) +
          (n : ℝ) + (K : ℝ) * (nnz : ℝ)) := by
    exact_mod_cast hcost
  have hterm1 : 32 * (K : ℝ) ^ 2 * (n : ℝ) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤
      64 * (K : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    have hlog2 := nat_log2_add_two_add_one_le hlog
    calc
      32 * (K : ℝ) ^ 2 * (n : ℝ) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
          ≤ 32 * (K : ℝ) ^ 2 * (n : ℝ) * (2 * Real.log n) := by
        exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 64 * (K : ℝ) ^ 2 * (n : ℝ) * Real.log n := by ring
  have hterm2 : (n : ℝ) ≤ (K : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    have hL1 : 1 ≤ Real.log n := by linarith
    calc
      (n : ℝ) = 1 * (n : ℝ) * 1 := by ring
      _ ≤ (K : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hK2_ge hn_nn) hL1 zero_le_one (by positivity)
  have hterm3 : (K : ℝ) * (nnz : ℝ) ≤
      (3 * α + 3 * ((K : ℝ) - 1) * β) * (n : ℝ) * Real.log n := by
    have hmul := mul_le_mul_of_nonneg_left hnnz.le hK_pos.le
    have heq : (K : ℝ) * (((3 * α + 3 * ((K : ℝ) - 1) * β) / (K : ℝ)) * (n : ℝ) * Real.log n) =
        (3 * α + 3 * ((K : ℝ) - 1) * β) * (n : ℝ) * Real.log n := by
      field_simp [hK_pos.ne']
    linarith
  have hper_le :
      32 * (K : ℝ) ^ 2 * (n : ℝ) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) +
          (n : ℝ) + (K : ℝ) * (nnz : ℝ) ≤
        65 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) * ((n : ℝ) * Real.log n)) := by
    nlinarith [mul_nonneg hαβ_pos (mul_nonneg hn_nn hL_pos.le)]
  have hiters_le := totalIters_le_fourteen_mul hlog
  have hprod :
      (ppmTotalIters n : ℝ) *
          (32 * (K : ℝ) ^ 2 * (n : ℝ) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) +
            (n : ℝ) + (K : ℝ) * (nnz : ℝ)) ≤
        (14 * (Real.log n / Real.log (Real.log n))) *
          (65 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) * ((n : ℝ) * Real.log n))) :=
    mul_le_mul hiters_le hper_le (by positivity) (by positivity)
  have hrhs :
      (14 * (Real.log n / Real.log (Real.log n))) *
          (65 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) * ((n : ℝ) * Real.log n))) =
        910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
          ((n : ℝ) * (Real.log n) ^ 2 / Real.log (Real.log n))) := by
    ring
  exact hcost_cast.trans (hprod.trans_eq hrhs)

end ComplexityHelpers

/-! ### Time Complexity of Algorithm 1 -/

section TimeComplexityCorollaries

/-- **Explicit finite-sample time complexity and recovery**: above the
threshold `ppmThresholdN`, running `runPpmSolver` for `ppmTotalIters n` iterations from any
qualified partial-recovery initialization `H₀` outputs `Hstar * Q` in at most
`910 * (K^2 + 3 α + 3 (K - 1) β) * n (log n)^2 / log log n` operations with probability at least
`1 - n^{-3} - K n^{-c₂} - 2 n^{1 - (α + (K - 1) β) / K}`. -/
theorem coro_time_explicit {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n)
    (hn_thr : ppmThresholdN K α β (ppmGamma K α β) (ppmC₁ α) < n) :
    1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) -
        2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) ≤
      P.real {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
        ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β (ppmGamma K α β) * Real.sqrt n →
        let res :=
          runPpmSolver (lt_of_lt_of_le (by decide) h.two_le_K)
            (adjOfMatrix (A ω)) H₀ (ppmTotalIters n - 1)
        res.1 = Hstar * Q ∧
          (res.2 : ℝ) ≤
            910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
              (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) h.two_le_K
  have hα : 0 < α := hβ.trans (beta_lt_alpha_tc hK_pos hβ hthr)
  have hlog : (8 : ℝ) < Real.log n := eight_lt_log_of_threshold h.two_le_K hβ hthr hn_thr
  have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices h.Hstar_mem
  have hiters_ge : 2 ≤ ppmTotalIters n := totalIters_ge_two_of_eight_lt
  have hN_eq : (ppmTotalIters n - 1) + 1 = ppmTotalIters n := by omega
  let E₁ : Set Ω := {ω | ppmGoodEvent p q α β Hstar (A ω)}
  let E₂ : Set Ω :=
    {ω | (matrixNnzCard (A ω) : ℝ) < ((3 * α + 3 * ((K : ℝ) - 1) * β) / K) * n * Real.log n}
  have hE₁_fail : P.real E₁ᶜ ≤
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) :=
    ppmGoodEvent_fail_le h hβ hthr hp_eq hq_eq
  have hE₂_compl : E₂ᶜ =
      {ω | ((3 * α + 3 * ((K : ℝ) - 1) * β) / K) * n * Real.log n ≤
        (matrixNnzCard (A ω) : ℝ)} := by
    ext ω
    simp [E₂]
  have hE₂_fail : P.real E₂ᶜ ≤ 2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) := by
    rw [hE₂_compl]
    exact matrixNnzCard_tail_le h hα hβ hp_eq hq_eq
  have hcompl_le : P.real (E₁ ∩ E₂)ᶜ ≤
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) +
        2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) := by
    rw [Set.compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hE₁_fail hE₂_fail)
  have huniv_le : (1 : ℝ) ≤ P.real (E₁ ∩ E₂) + P.real (E₁ ∩ E₂)ᶜ := by
    have hmu : P Set.univ ≤ P (E₁ ∩ E₂) + P (E₁ ∩ E₂)ᶜ := by
      simpa only [Set.union_compl_self] using measure_union_le (E₁ ∩ E₂) (E₁ ∩ E₂)ᶜ
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      hmu
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hr
    change P.real Set.univ ≤ P.real (E₁ ∩ E₂) + P.real (E₁ ∩ E₂)ᶜ at hr
    rwa [probReal_univ] at hr
  have hinter_prob :
      1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) -
          2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) ≤
        P.real (E₁ ∩ E₂) := by
    linarith
  have hsub : E₁ ∩ E₂ ⊆
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
        ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β (ppmGamma K α β) * Real.sqrt n →
        let res :=
          runPpmSolver (lt_of_lt_of_le (by decide) h.two_le_K)
            (adjOfMatrix (A ω)) H₀ (ppmTotalIters n - 1)
        res.1 = Hstar * Q ∧
          (res.2 : ℝ) ≤
            910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
              (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
    rintro ω ⟨hgood, hnnz⟩ H₀ Q _ hQ hdist
    obtain ⟨_, hA01, _, _⟩ := ppmGoodEvent_iff.mp hgood
    obtain ⟨traj, htraj, hres1, hres2⟩ :=
      runPpmSolver_spec hK_pos hdvd hA01 H₀ (ppmTotalIters n - 1)
    rw [hN_eq] at hres1 hres2
    obtain ⟨hrec, _⟩ := ppmTrajectory_recovery_of_goodEvent hgood h.two_le_K hβ hthr hp_eq hq_eq
      h.Hstar_mem hn_thr hQ hdist htraj
    refine ⟨hres1.trans hrec, total_cost_bound_of_nnz h.two_le_K hα hβ hlog _ hres2 hnnz⟩
  exact hinter_prob.trans (measureReal_mono hsub (measure_ne_top P _))

/-- **Corollary 1**: there is a universal constant `C > 0` (witnessed by
`C = 910`) such that for every valid `(K, α, β)` above the information-theoretic threshold and
sufficiently large `n`, Algorithm 1 executed via `runPpmSolver` from any partial-recovery
initialization `H₀` outputs a true permuted partition `Hstar * Q` in at most
`C * (K^2 + 3 α + 3 (K - 1) β) * n (log n)^2 / log log n` operations with probability at least
`1 - n^{-c}` (`c > 0`). -/
theorem coro_time.{u} :
    ∃ C > (0 : ℝ), ∀ (K : ℕ) (hK : 2 ≤ K) {α β : ℝ} (hβ : 0 < β)
      (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β),
      ∃ γ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ N₀ : ℝ,
        ∀ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℝ}
          {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ},
          IsSymmetricSBM P p q Hstar A →
          p = α * Real.log n / n →
          q = β * Real.log n / n →
          N₀ < (n : ℝ) →
          1 - (n : ℝ) ^ (-c) ≤
            P.real {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ,
              partialRecoveryCond H₀ Hstar (ppmTheta K α β γ) →
              ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
                let res :=
                  runPpmSolver (lt_of_lt_of_le (by decide) hK)
                    (adjOfMatrix (A ω)) H₀ (ppmTotalIters n - 1)
                res.1 = Hstar * Q ∧
                  (res.2 : ℝ) ≤
                    C * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
                      (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
  refine ⟨910, by norm_num, fun K hK α β hβ hthr ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) hK
  set γ : ℝ := ppmGamma K α β
  set c₂ : ℝ := ppmC₂ K α β
  set c₃ : ℝ := (α + ((K : ℝ) - 1) * β) / K - 1
  set c : ℝ := min (min (3 : ℝ) c₂) c₃ / 2
  have hγ_pos : 0 < γ := ppmGamma_pos hK_pos hβ hthr
  have hc₂_pos : 0 < c₂ := ppmC₂_pos hK_pos hthr
  have hc₃_pos : 0 < c₃ := by
    have hlt := one_sub_avgDeg_lt_zero hK hβ hthr
    dsimp [c₃]
    linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set N₀ : ℝ := max (ppmThresholdN K α β γ (ppmC₁ α)) ((3 + (K : ℝ)) ^ (1 / c))
  refine ⟨γ, hγ_pos, c, hc_pos, N₀, fun {n Ω} _ P p q Hstar A h hp_eq hq_eq hn_gt ↦ ?_⟩
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn_thr : ppmThresholdN K α β γ (ppmC₁ α) < n := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_pow : (3 + (K : ℝ)) ^ (1 / c) < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (3 + (K : ℝ)) ^ (1 / c) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by positivity)
    exact lt_of_le_of_lt h1 hn_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn_gt_one
  have hn_c : 3 + (K : ℝ) < (n : ℝ) ^ c := by
    have h1 : ((3 + (K : ℝ)) ^ (1 / c)) ^ c = 3 + (K : ℝ) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc_pos.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_lt_rpow (by positivity) hn_pow hc_pos
  have hc_le_3 : 2 * c ≤ 3 := by
    dsimp [c]
    linarith [(min_le_left (min (3 : ℝ) c₂) c₃).trans (min_le_left 3 c₂)]
  have hc_le_c₂ : 2 * c ≤ c₂ := by
    dsimp [c]
    linarith [(min_le_left (min (3 : ℝ) c₂) c₃).trans (min_le_right 3 c₂)]
  have hc_le_c₃ : 2 * c ≤ c₃ := by
    dsimp [c]
    linarith [min_le_right (min (3 : ℝ) c₂) c₃]
  have h3_le : (n : ℝ) ^ (-(3 : ℝ)) ≤ (n : ℝ) ^ (-(2 * c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
  have hc₂_le : (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-(2 * c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
  have hc₃_le : (n : ℝ) ^ (-c₃) ≤ (n : ℝ) ^ (-(2 * c)) :=
    Real.rpow_le_rpow_of_exponent_le hn_gt_one.le (by linarith)
  have hsplit : (n : ℝ) ^ (-(2 * c)) = (n : ℝ) ^ (-c) * (n : ℝ) ^ (-c) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring
  have hinv_c : (3 + (K : ℝ)) * (n : ℝ) ^ (-c) ≤ 1 := by
    have hnc_pos : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
    rw [Real.rpow_neg hn_pos.le, mul_inv_le_iff₀ hnc_pos, one_mul]
    exact hn_c.le
  have herr_le :
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂) +
          2 * (n : ℝ) ^ (1 - (α + ((K : ℝ) - 1) * β) / K) ≤
        (n : ℝ) ^ (-c) := by
    have hneg_c₃ : 1 - (α + ((K : ℝ) - 1) * β) / K = -c₃ := by dsimp [c₃]; ring
    rw [hneg_c₃]
    calc
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-c₂) + 2 * (n : ℝ) ^ (-c₃)
          ≤ (n : ℝ) ^ (-(2 * c)) + (K : ℝ) * (n : ℝ) ^ (-(2 * c)) +
              2 * (n : ℝ) ^ (-(2 * c)) := by gcongr
      _ = ((3 + (K : ℝ)) * (n : ℝ) ^ (-c)) * (n : ℝ) ^ (-c) := by rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right hinv_c (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-c) := one_mul _
  have hexp := coro_time_explicit h hβ hthr hp_eq hq_eq hn_thr
  have hsub :
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ, ∀ Q : Matrix (Fin K) (Fin K) ℝ,
        H₀ ∈ clusteringMatrices n K → Q.IsPermutationMatrix →
        ‖H₀ - Hstar * Q‖ ≤ ppmTheta K α β γ * Real.sqrt n →
        let res :=
          runPpmSolver (lt_of_lt_of_le (by decide) h.two_le_K)
            (adjOfMatrix (A ω)) H₀ (ppmTotalIters n - 1)
        res.1 = Hstar * Q ∧
          (res.2 : ℝ) ≤
            910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
              (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} ⊆
      {ω | ∀ H₀ : Matrix (Fin n) (Fin K) ℝ,
        partialRecoveryCond H₀ Hstar (ppmTheta K α β γ) →
        ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧
          let res :=
            runPpmSolver (lt_of_lt_of_le (by decide) hK)
              (adjOfMatrix (A ω)) H₀ (ppmTotalIters n - 1)
          res.1 = Hstar * Q ∧
            (res.2 : ℝ) ≤
              910 * (((K : ℝ) ^ 2 + 3 * α + 3 * ((K : ℝ) - 1) * β) *
                (n * (Real.log n) ^ 2 / Real.log (Real.log n)))} := by
    intro ω hω H₀ hinit
    obtain ⟨hH₀, Q, hQ, hdist⟩ := partialRecoveryCond_iff.mp hinit
    obtain ⟨hrec, hcost⟩ := hω H₀ Q hH₀ hQ hdist
    exact ⟨Q, hQ, hrec, hcost⟩
  exact le_trans (by linarith) (hexp.trans (measureReal_mono hsub (measure_ne_top P _)))

end TimeComplexityCorollaries

end Papers.arxiv_2106_05644
