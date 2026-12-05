module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02703.DyadicPoincare

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxation Time and Search Time Scaling for the Logarithmic Spectrum

Establishes rigorous analytical upper and lower bounds for the spectral relaxation time `τ_rlx`
and the uniform-start dissipative search time across all three inverse-temperature regimes of the
logarithmic auxiliary spectrum `η_k = a ln(k + 1)`, `ε = -b ln N` (`0 < a < b`, `β > 0`, `v > 0`)
in Section 2 (Eqs. `eq:tauln`, `eq:taupl`, Figs. 1–2) of A. E. Allahverdyan and D. Petrosyan,
*Dissipative search of an unstructured database*, arXiv:2106.02703.

## Main definitions

* `supercriticalRelaxConst`: explicit constant `C_sup(γ)` for `γ = a β > 1`.
* `subcriticalRelaxConst`: explicit constant `C_sub(γ)` for `0 < γ = a β < 1`.

## Main results

* `relaxationTime_log_supercritical_le`: for `a β > 1`, `τ_rlx(N, ℓ) ≤ C_sup(a β) / v` uniformly
  in `N ≥ 2` and target `ℓ` (proving and sharpening Eq. `eq:tauln`).
* `relaxationTime_log_subcritical_le`: for `0 < a β < 1`,
  `τ_rlx(N, ℓ) ≤ C_sub(a β) N^{1 - a β} / v` (Eq. `eq:taupl`, exponent `κ = 1 - a β < 1`,
  beating `√N` for `1/2 < a β < 1`).
* `relaxationTime_log_critical_le`: at criticality `a β = 1`,
  `τ_rlx(N, ℓ) ≤ (3200 / (ln 2)²) (ln N)² / v`.
* `relaxationTime_log_lower_bound`, `relaxationTime_log_subcritical_lower`,
  `relaxationTime_log_critical_lower`: universal Rayleigh lower bounds matching `Θ(N^{1 - a β} / v)`
  for `0 < a β < 1` and `Ω(ln N / v)` at `a β = 1`.
* `uniform_search_supercritical_upper`, `uniform_search_log_time_upper`: starting from the uniform
  distribution `p_k(0) = 1/N` in the supercritical phase (`a β > 1`), `p_ℓ(t)` reaches `π_ℓ - δ`
  in `O(ln N / v)` time.
* `uniform_search_lyapunov_lower`: universal Lyapunov lower bound `v t ≥ p_ℓ(t) ln N - 1`,
  showing that uniform-start search takes `Ω(ln N / v)` time in all regimes (hence exact
  `Θ(ln N / v)` for `a β > 1`).
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix
open Filter Topology

section RelaxationTimeTheorems

private lemma exp_rpow_log'' {x p : ℝ} (hx : 0 < x) :
    Real.exp (p * Real.log x) = x ^ p := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- Supercritical relaxation-time constant `C_sup(γ)` for `γ = a β > 1`. -/
noncomputable def supercriticalRelaxConst (γ : ℝ) : ℝ :=
  16 * (8 : ℝ) ^ γ * (1 + 3 * (8 : ℝ) ^ γ / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2)

/-- `supercriticalRelaxConst γ > 0` whenever `γ > 1`. -/
theorem supercriticalRelaxConst_pos {γ : ℝ} (hγ : 1 < γ) :
    0 < supercriticalRelaxConst γ := by
  unfold supercriticalRelaxConst
  have hlt : (2 : ℝ) ^ ((1 - γ) / 2) < 1 := by
    calc (2 : ℝ) ^ ((1 - γ) / 2) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hden : 0 < (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2 := sq_pos_of_pos (by linarith)
  positivity

/-- Subcritical relaxation-time constant `C_sub(γ)` for `0 < γ = a β < 1`. -/
noncomputable def subcriticalRelaxConst (γ : ℝ) : ℝ :=
  16 * (8 : ℝ) ^ γ *
    (1 + 3 * (8 : ℝ) ^ γ * (2 : ℝ) ^ (1 - γ) / ((2 : ℝ) ^ (1 - γ) - 1) ^ 2)

/-- `subcriticalRelaxConst γ > 0` whenever `γ < 1`. -/
theorem subcriticalRelaxConst_pos {γ : ℝ} (hγ1 : γ < 1) :
    0 < subcriticalRelaxConst γ := by
  unfold subcriticalRelaxConst
  have hgt : 1 < (2 : ℝ) ^ (1 - γ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (1 - γ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hden : 0 < ((2 : ℝ) ^ (1 - γ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  positivity

private lemma dyadic_block_hardy {N : ℕ} (hN : 2 ≤ N) {a b β H : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ : Fin N) (f : Fin N → ℝ) (hH : 0 ≤ H)
    (hhardy : ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
        ((2 : ℝ) ^ (1 - a * β)) ^ m *
          (∑ j ∈ Finset.Icc 1 m,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1))) ^ 2 ≤
      H * ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
        ((2 : ℝ) ^ (1 - a * β)) ^ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f (m - 1)) ^ 2) :
    ∑ m ∈ Finset.Icc 1 (Nat.log 2 N),
        dyadicBlockWeight a b β ℓ m *
          (dyadicBlockMean a b β ℓ f m - dyadicBlockMean a b β ℓ f 0) ^ 2 ≤
      3 * (8 : ℝ) ^ (a * β) * H * dyadicBetweenEnergy a b β ℓ f := by
  refine block_hardy_from_rpow hN b ha hβ ℓ f hH ?_
  simpa only [telescope_Icc (dyadicBlockMean a b β ℓ f)] using hhardy

private lemma relaxationTime_log_le_of_sorted_poincare {N : ℕ} (hN : 2 ≤ N) {a b β v C : ℝ}
    (hv : 0 < v) (hC : 0 < C) (ℓ : Fin N)
    (hpoin : ∀ f : Fin N → ℝ,
      gibbsVar (sortedLogEnergies a b ℓ) β f ≤
        C * dirichletForm (glauberRate (sortedLogEnergies a b ℓ) β v)
          (sortedLogEnergies a b ℓ) β f) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    relaxationTime hdb (by simpa using hN) ≤ C := by
  intro ε hdb
  rw [(relaxationTime_log_eq_sorted hN a b β v ℓ).2]
  exact (poincare_implies_relaxationTime_le
    (fun k l hne ↦ glauberRate_pos hv hne)
    (glauberRate_detailedBalance (sortedLogEnergies a b ℓ) β v)
    (by simpa using hN) hC hpoin).2

/-- **Main Theorem 1 (Supercritical Phase, `a β > 1`, sharpening Eq. `eq:tauln`)**:
for any database size `N ≥ 2`, `0 < a < b`, `β > 0`, `v > 0` with `a β > 1`, and ANY target
`ℓ : Fin N`, the spectral relaxation time `τ_rlx = -α₂⁻¹` is bounded uniformly in `N` and `ℓ` by
`supercriticalRelaxConst (a * β) / v = O(1 / v)`. -/
theorem relaxationTime_log_supercritical_le {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (hgt1 : 1 < a * β) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    relaxationTime hdb (by simpa using hN) ≤ supercriticalRelaxConst (a * β) / v := by
  have hCpos : 0 < supercriticalRelaxConst (a * β) / v :=
    div_pos (supercriticalRelaxConst_pos hgt1) hv
  refine relaxationTime_log_le_of_sorted_poincare hN hv hCpos ℓ fun f ↦ ?_
  let ε_s := sortedLogEnergies a b ℓ
  set γ : ℝ := a * β
  set r : ℝ := (2 : ℝ) ^ (1 - γ)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    calc r < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hsqrt_r : Real.sqrt r = (2 : ℝ) ^ ((1 - γ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [r]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hH_nn : 0 ≤ (1 - Real.sqrt r)⁻¹ ^ 2 := sq_nonneg _
  have hhardy := dyadic_block_hardy hN ha hβ ℓ f hH_nn
    (hardy_decaying hr0 hr1 (Nat.log 2 N)
      (fun j ↦ dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)))
  have hvar := gibbsVar_le_dyadic_decomp hN a b β ℓ f
  have hdir := dyadic_within_add_between_le_dirichlet hN ha hab hβ hv ℓ f
  have hDw_nn := dyadicWithinVar_nonneg a b β ℓ f
  have hDb_nn := dyadicBetweenEnergy_nonneg a b β ℓ f
  have hcoef : 3 * (8 : ℝ) ^ γ * (1 - Real.sqrt r)⁻¹ ^ 2 =
      3 * (8 : ℝ) ^ γ / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2 := by
    rw [hsqrt_r, inv_pow, ← div_eq_mul_inv]
  have hH2_nn : 0 ≤ 3 * (8 : ℝ) ^ γ / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2 := by positivity
  have h1 : gibbsVar ε_s β f ≤
      (1 + 3 * (8 : ℝ) ^ γ / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2) *
        (dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f) := by
    rw [hcoef] at hhardy
    nlinarith [hvar, hhardy, hDw_nn, hDb_nn, hH2_nn]
  calc gibbsVar ε_s β f
      ≤ (1 + 3 * (8 : ℝ) ^ γ / (1 - (2 : ℝ) ^ ((1 - γ) / 2)) ^ 2) *
          ((16 * (8 : ℝ) ^ γ / v) * dirichletForm (glauberRate ε_s β v) ε_s β f) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hdir (by positivity))
    _ = (supercriticalRelaxConst γ / v) * dirichletForm (glauberRate ε_s β v) ε_s β f := by
        unfold supercriticalRelaxConst; ring

/-- **Main Theorem 2 (Subcritical Phase, `0 < a β < 1`, Eq. `eq:taupl` Upper Bound)**:
for `N ≥ 2`, `0 < a < b`, `β > 0`, `v > 0` with `a β < 1`, and ANY target `ℓ : Fin N`,
`τ_rlx(N, ℓ) ≤ subcriticalRelaxConst (a * β) * N^{1 - a β} / v`. The power-law exponent
`κ = 1 - a β` is strictly smaller than `1` (beating classical `O(N)`) and strictly smaller
than `1/2` (beating Grover `O(√N)`) whenever `1/2 < a β < 1`. -/
theorem relaxationTime_log_subcritical_le {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (hlt1 : a * β < 1) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    relaxationTime hdb (by simpa using hN) ≤
      subcriticalRelaxConst (a * β) * (N : ℝ) ^ (1 - a * β) / v := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hCpos : 0 < subcriticalRelaxConst (a * β) * (N : ℝ) ^ (1 - a * β) / v :=
    div_pos (mul_pos (subcriticalRelaxConst_pos hlt1) (Real.rpow_pos_of_pos hNpos _)) hv
  refine relaxationTime_log_le_of_sorted_poincare hN hv hCpos ℓ fun f ↦ ?_
  let ε_s := sortedLogEnergies a b ℓ
  set γ : ℝ := a * β
  set r : ℝ := (2 : ℝ) ^ (1 - γ)
  have hr1 : 1 < r := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hrM_le : r ^ Nat.log 2 N ≤ (N : ℝ) ^ (1 - γ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - γ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (1 - γ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hle : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    exact Real.rpow_le_rpow (by positivity) hle (by linarith)
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - γ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have hH_nn : 0 ≤ (r / (r - 1) ^ 2) * r ^ Nat.log 2 N := by positivity
  have hhardy := dyadic_block_hardy hN ha hβ ℓ f hH_nn
    (hardy_growing hr1 (Nat.log 2 N)
      (fun j ↦ dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)))
  have hvar := gibbsVar_le_dyadic_decomp hN a b β ℓ f
  have hdir := dyadic_within_add_between_le_dirichlet hN ha hab hβ hv ℓ f
  have hDw_nn := dyadicWithinVar_nonneg a b β ℓ f
  have hDb_nn := dyadicBetweenEnergy_nonneg a b β ℓ f
  have hcoef_le : 3 * (8 : ℝ) ^ γ * ((r / (r - 1) ^ 2) * r ^ Nat.log 2 N) ≤
      (3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) := by
    have hpos : 0 ≤ 3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2 := by positivity
    calc 3 * (8 : ℝ) ^ γ * ((r / (r - 1) ^ 2) * r ^ Nat.log 2 N)
        = (3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * r ^ Nat.log 2 N := by ring
      _ ≤ (3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) :=
          mul_le_mul_of_nonneg_left hrM_le hpos
  have h1 : gibbsVar ε_s β f ≤
      (1 + 3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) *
        (dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f) := by
    have hstep1 : dyadicWithinVar a b β ℓ f ≤ (N : ℝ) ^ (1 - γ) * dyadicWithinVar a b β ℓ f := by
      nlinarith
    have hstep2 : 3 * (8 : ℝ) ^ γ * ((r / (r - 1) ^ 2) * r ^ Nat.log 2 N) *
          dyadicBetweenEnergy a b β ℓ f ≤
        (3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) *
          dyadicBetweenEnergy a b β ℓ f :=
      mul_le_mul_of_nonneg_right hcoef_le hDb_nn
    have h3 : 0 ≤ (3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) *
        dyadicWithinVar a b β ℓ f := by positivity
    have h4 : 0 ≤ (N : ℝ) ^ (1 - γ) * dyadicBetweenEnergy a b β ℓ f := by positivity
    nlinarith [hvar, hhardy]
  calc gibbsVar ε_s β f
      ≤ (1 + 3 * (8 : ℝ) ^ γ * r / (r - 1) ^ 2) * (N : ℝ) ^ (1 - γ) *
          ((16 * (8 : ℝ) ^ γ / v) * dirichletForm (glauberRate ε_s β v) ε_s β f) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hdir (by positivity))
    _ = (subcriticalRelaxConst γ * (N : ℝ) ^ (1 - γ) / v) *
          dirichletForm (glauberRate ε_s β v) ε_s β f := by
        unfold subcriticalRelaxConst; ring

/-- **Main Theorem 3 (Critical Phase, `a β = 1`)**:
at criticality `a β = 1`, `τ_rlx(N, ℓ) ≤ (3200 / (ln 2)²) * (ln N)² / v` uniformly for all
`N ≥ 2` and all targets `ℓ`. -/
theorem relaxationTime_log_critical_le {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (heq1 : a * β = 1) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    relaxationTime hdb (by simpa using hN) ≤
      (3200 / (Real.log 2) ^ 2) * (Real.log (N : ℝ)) ^ 2 / v := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hCpos : 0 < (3200 / (Real.log 2) ^ 2) * (Real.log (N : ℝ)) ^ 2 / v := by positivity
  refine relaxationTime_log_le_of_sorted_poincare hN hv hCpos ℓ fun f ↦ ?_
  let ε_s := sortedLogEnergies a b ℓ
  set M : ℕ := Nat.log 2 N
  have hM1 : 1 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN)
  have hM_le : (M : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have hpow : ((2 : ℝ) ^ M) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hlog
  have hM2_le : (M : ℝ) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hM_le 2
  have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    nlinarith
  have hhardy := dyadic_block_hardy hN ha hβ ℓ f (sq_nonneg (M : ℝ)) (by
    have hr1 : (2 : ℝ) ^ (1 - a * β) = 1 := by rw [heq1, sub_self, Real.rpow_zero]
    simp_rw [hr1, one_pow, one_mul]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        (∑ j ∈ Finset.Icc 1 m,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1))) ^ 2 ≤
          (M : ℝ) * ∑ j ∈ Finset.Icc 1 M,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 m) (fun _ ↦ (1 : ℝ))
        (fun j ↦ dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1))
      simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
      have hcard_le : ((m + 1 - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (show m + 1 - 1 ≤ M by omega)
      have hsub : ∑ j ∈ Finset.Icc 1 m,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 ≤
          ∑ j ∈ Finset.Icc 1 M,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm.2)
          (fun _ _ _ ↦ sq_nonneg _)
      exact le_trans hcs (mul_le_mul hcard_le hsub
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    calc ∑ m ∈ Finset.Icc 1 M,
          (∑ j ∈ Finset.Icc 1 m,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1))) ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 M, (M : ℝ) * ∑ j ∈ Finset.Icc 1 M,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (M : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 M,
            (dyadicBlockMean a b β ℓ f j - dyadicBlockMean a b β ℓ f (j - 1)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
          rw [this]; ring)
  have hvar := gibbsVar_le_dyadic_decomp hN a b β ℓ f
  have hdir := dyadic_within_add_between_le_dirichlet hN ha hab hβ hv ℓ f
  rw [heq1, Real.rpow_one] at hhardy hdir
  have hDw_nn := dyadicWithinVar_nonneg a b β ℓ f
  have hDb_nn := dyadicBetweenEnergy_nonneg a b β ℓ f
  have h1 : gibbsVar ε_s β f ≤
      25 * (M : ℝ) ^ 2 * (dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f) := by
    nlinarith [hvar, hhardy, hDw_nn, hDb_nn, hM2_ge1]
  have h2 : 25 * (M : ℝ) ^ 2 * (dyadicWithinVar a b β ℓ f + dyadicBetweenEnergy a b β ℓ f) ≤
      25 * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) *
        ((16 * 8 / v) * dirichletForm (glauberRate ε_s β v) ε_s β f) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hM2_le (by norm_num)) hdir
      (add_nonneg hDw_nn hDb_nn) (by positivity)
  calc gibbsVar ε_s β f
      ≤ 25 * ((Real.log (N : ℝ)) ^ 2 / (Real.log 2) ^ 2) *
          ((16 * 8 / v) * dirichletForm (glauberRate ε_s β v) ε_s β f) := le_trans h1 h2
    _ = ((3200 / (Real.log 2) ^ 2) * (Real.log (N : ℝ)) ^ 2 / v) *
          dirichletForm (glauberRate ε_s β v) ε_s β f := by ring

/-- **Universal Spectral Relaxation-Time Lower Bound** (Rayleigh test function `f = 1_{k ≠ 0}`):
for ALL `N ≥ 2`, `0 < a < b`, `β > 0`, `v > 0`, and ANY target `ℓ : Fin N`,
`τ_rlx(N, ℓ) ≥ π_ℓ * (S(N, a β) - 1) / (v * 2^{a β} * (1 + (a β)⁻¹))`. -/
theorem relaxationTime_log_lower_bound {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    gibbsProb ε β ℓ * (pSeriesSum N (a * β) - 1) /
        (v * (2 : ℝ) ^ (a * β) * (1 + (a * β)⁻¹)) ≤
      relaxationTime hdb (by simpa using hN) := by
  intro ε hdb
  rw [(relaxationTime_log_eq_sorted hN a b β v ℓ).2]
  let ε_s := sortedLogEnergies a b ℓ
  let hdb_s := glauberRate_detailedBalance ε_s β v
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  have hvpos : ∀ k l : Fin N, k ≠ l → 0 < glauberRate ε_s β v k l :=
    fun k l hne ↦ glauberRate_pos hv hne
  set γ : ℝ := a * β
  have hγ : 0 < γ := mul_pos ha hβ
  have hZpos : 0 < gibbsPartition ε_s β := gibbsPartition_pos ε_s β
  let z0 : Fin N := ⟨0, by omega⟩
  have hpi0_eq : gibbsProb ε β ℓ = gibbsProb ε_s β z0 := by
    rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
    have hZeq : gibbsPartition ε β = gibbsPartition ε_s β := by
      rw [gibbsPartition_eq_sum, gibbsPartition_eq_sum]
      rw [← Equiv.sum_comp (sortedLogPerm ℓ)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ε_s]; rw [sortedLogEnergies_eq_comp]; rfl
    have hε0 : ε_s z0 = ε ℓ := by
      rw [show ε_s z0 = (ε ∘ sortedLogPerm ℓ) z0 from congrFun (sortedLogEnergies_eq_comp a b ℓ) z0]
      simp [z0, sortedLogPerm_zero (by omega : 0 < N)]
    rw [hZeq, hε0]
  rw [hpi0_eq]
  let f : Fin N → ℝ := fun k ↦ if k = z0 then 0 else 1
  have hray := neg_secondEigenvalue_le_rayleigh hvpos hdb_s hcard f
  have hmean : gibbsMean ε_s β f = 1 - gibbsProb ε_s β z0 := by
    rw [gibbsMean_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hcongr : ∑ k ∈ Finset.univ.erase z0, gibbsProb ε_s β k * f k =
        ∑ k ∈ Finset.univ.erase z0, gibbsProb ε_s β k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk]
    rw [hcongr]
    have htot := Finset.add_sum_erase Finset.univ (gibbsProb ε_s β) (Finset.mem_univ z0)
    rw [sum_gibbsProb] at htot
    simp only [f, ↓reduceIte, mul_zero, zero_add]; linarith
  have hvar : gibbsVar ε_s β f = gibbsProb ε_s β z0 * (1 - gibbsProb ε_s β z0) := by
    rw [gibbsVar_eq_sum, hmean, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hcongr : ∑ k ∈ Finset.univ.erase z0,
        gibbsProb ε_s β k * (f k - (1 - gibbsProb ε_s β z0)) ^ 2 =
        (gibbsProb ε_s β z0) ^ 2 * (1 - gibbsProb ε_s β z0) := by
      have hc : ∀ k ∈ Finset.univ.erase z0,
          gibbsProb ε_s β k * (f k - (1 - gibbsProb ε_s β z0)) ^ 2 =
          gibbsProb ε_s β k * (gibbsProb ε_s β z0) ^ 2 := fun k hk ↦ by
        simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
      have htot := Finset.add_sum_erase Finset.univ (gibbsProb ε_s β) (Finset.mem_univ z0)
      rw [sum_gibbsProb] at htot
      rw [show ∑ k ∈ Finset.univ.erase z0, gibbsProb ε_s β k = 1 - gibbsProb ε_s β z0 by linarith]
      ring
    rw [hcongr]; simp only [f, ↓reduceIte]; ring
  have h1sub_ge : (gibbsPartition ε_s β)⁻¹ * (pSeriesSum N γ - 1) ≤ 1 - gibbsProb ε_s β z0 := by
    have htot := Finset.add_sum_erase Finset.univ (gibbsProb ε_s β) (Finset.mem_univ z0)
    rw [sum_gibbsProb] at htot
    rw [show 1 - gibbsProb ε_s β z0 = ∑ k ∈ Finset.univ.erase z0, gibbsProb ε_s β k by linarith]
    have hsum_ge : ∑ k ∈ Finset.univ.erase z0, (gibbsPartition ε_s β)⁻¹ * (k.val + 1 : ℝ) ^ (-γ) ≤
        ∑ k ∈ Finset.univ.erase z0, gibbsProb ε_s β k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k.val :=
        Nat.one_le_iff_ne_zero.mpr (fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h))
      exact (gibbsProb_sortedLog_excited_bounds b ha hβ ℓ k hk1).1
    refine le_trans ?_ hsum_ge
    rw [← Finset.mul_sum]
    have hpeq : ∑ k ∈ Finset.univ.erase z0, (k.val + 1 : ℝ) ^ (-γ) = pSeriesSum N γ - 1 := by
      have htot' := Finset.add_sum_erase Finset.univ (fun k : Fin N ↦ (k.val + 1 : ℝ) ^ (-γ))
        (Finset.mem_univ z0)
      have hall : ∑ k : Fin N, (k.val + 1 : ℝ) ^ (-γ) = pSeriesSum N γ := by
        rw [pSeriesSum_eq_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-γ))]
        refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
      rw [hall] at htot'
      have hz0 : (z0.val + 1 : ℝ) ^ (-γ) = 1 := by simp [z0]
      linarith
    rw [hpeq]
  have hdir_le : dirichletForm (glauberRate ε_s β v) ε_s β f ≤
      v * (2 : ℝ) ^ γ * (1 + γ⁻¹) * (gibbsPartition ε_s β)⁻¹ := by
    rw [dirichletForm_eq_sum_lt hdb_s f]
    have honly0 : ∑ u : Fin N, ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w),
          gibbsProb ε_s β w * glauberRate ε_s β v u w * (f w - f u) ^ 2 =
        ∑ w ∈ Finset.univ.erase z0, gibbsProb ε_s β w * glauberRate ε_s β v z0 w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hrest : ∑ u ∈ Finset.univ.erase z0,
          ∑ w ∈ Finset.univ.filter (fun w : Fin N ↦ u < w),
            gibbsProb ε_s β w * glauberRate ε_s β v u w * (f w - f u) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun w hw ↦ ?_
        have hu' : u ≠ z0 := Finset.ne_of_mem_erase hu
        have hw' : w ≠ z0 := by
          have hlt : u.val < w.val := (Finset.mem_filter.mp hw).2
          intro h; rw [h] at hlt; dsimp [z0] at hlt; omega
        simp [f, hu', hw']
      rw [hrest, add_zero]
      have hfilt : Finset.univ.filter (fun w : Fin N ↦ z0 < w) = Finset.univ.erase z0 := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro h; exact ne_of_gt h
        · intro h
          have hw0 : w.val ≠ 0 := fun h0 ↦ h (Fin.ext h0)
          exact show z0.val < w.val by dsimp [z0]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp [f, Finset.ne_of_mem_erase hw]
    rw [honly0]
    have hterm : ∀ w ∈ Finset.univ.erase z0,
        gibbsProb ε_s β w * glauberRate ε_s β v z0 w ≤
          v * (2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ * (w.val + 1 : ℝ) ^ (-(1 + γ)) := by
      intro w hw
      have hwne : w ≠ z0 := Finset.ne_of_mem_erase hw
      have hw1 : 1 ≤ w.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hwne (Fin.ext h))
      have hpi_le := (gibbsProb_sortedLog_excited_bounds b ha hβ ℓ w hw1).2
      have hrate_le : glauberRate ε_s β v z0 w ≤ v / (w.val + 1 : ℝ) := by
        have hrc0 : rankCount ε_s z0 = 1 := by rw [rankCount_sortedLogEnergies hN ha hab]
        have hrcw := rankCount_sortedLogEnergies hN ha hab ℓ w
        have hmax : max (rankCount ε_s z0 : ℝ) (rankCount ε_s w : ℝ) = (w.val + 1 : ℝ) := by
          rw [hrc0, hrcw]; push_cast
          exact max_eq_right (by linarith [show (0 : ℝ) ≤ (w.val : ℝ) by positivity])
        rw [glauberRate_apply_ne _ _ _ hwne.symm, hmax]
        have hinv : (1 + Real.exp (-(β * ε_s w) + β * ε_s z0))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (-(β * ε_s w) + β * ε_s z0)]
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ v / (w.val + 1 : ℝ))
      have hwpos : (0 : ℝ) < (w.val + 1 : ℝ) := by positivity
      calc gibbsProb ε_s β w * glauberRate ε_s β v z0 w
          ≤ ((2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ * (w.val + 1 : ℝ) ^ (-γ)) *
              (v / (w.val + 1 : ℝ)) :=
            mul_le_mul hpi_le hrate_le (glauberRate_nonneg hv.le _ _) (by positivity)
        _ = v * (2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ * (w.val + 1 : ℝ) ^ (-(1 + γ)) := by
            rw [div_eq_mul_inv, show (w.val + 1 : ℝ) ^ (-(1 + γ)) =
                (w.val + 1 : ℝ) ^ (-γ) * (w.val + 1 : ℝ)⁻¹ by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hwpos]; congr 1; ring]
            ring
    have hsum_le : ∑ w ∈ Finset.univ.erase z0, (w.val + 1 : ℝ) ^ (-(1 + γ)) ≤ 1 + γ⁻¹ := by
      have hall : ∑ w : Fin N, (w.val + 1 : ℝ) ^ (-(1 + γ)) = pSeriesSum N (1 + γ) := by
        rw [pSeriesSum_eq_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + γ)))]
        refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
      have hsub : ∑ w ∈ Finset.univ.erase z0, (w.val + 1 : ℝ) ^ (-(1 + γ)) ≤
          ∑ w : Fin N, (w.val + 1 : ℝ) ^ (-(1 + γ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)
      have hp := (pSeriesSum_bounds_gt_one (by omega : 1 ≤ N) (by linarith : 1 < 1 + γ)).2
      rw [show (1 + γ) - 1 = γ by ring] at hp
      linarith
    calc ∑ w ∈ Finset.univ.erase z0, gibbsProb ε_s β w * glauberRate ε_s β v z0 w
        ≤ ∑ w ∈ Finset.univ.erase z0,
            v * (2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ * (w.val + 1 : ℝ) ^ (-(1 + γ)) :=
          Finset.sum_le_sum hterm
      _ = v * (2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ *
            ∑ w ∈ Finset.univ.erase z0, (w.val + 1 : ℝ) ^ (-(1 + γ)) := by rw [← Finset.mul_sum]
      _ ≤ v * (2 : ℝ) ^ γ * (gibbsPartition ε_s β)⁻¹ * (1 + γ⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = v * (2 : ℝ) ^ γ * (1 + γ⁻¹) * (gibbsPartition ε_s β)⁻¹ := by ring
  have hneg_pos : 0 < -secondEigenvalue hdb_s hcard :=
    neg_pos.mpr (secondEigenvalue_lt_zero hvpos hdb_s hcard)
  have hchain : (-secondEigenvalue hdb_s hcard) *
      (gibbsProb ε_s β z0 * ((gibbsPartition ε_s β)⁻¹ * (pSeriesSum N γ - 1))) ≤
      v * (2 : ℝ) ^ γ * (1 + γ⁻¹) * (gibbsPartition ε_s β)⁻¹ := by
    have hvar_ge : gibbsProb ε_s β z0 * ((gibbsPartition ε_s β)⁻¹ * (pSeriesSum N γ - 1)) ≤
        gibbsVar ε_s β f := by
      rw [hvar]
      exact mul_le_mul_of_nonneg_left h1sub_ge (gibbsProb_nonneg ε_s β z0)
    exact le_trans (mul_le_mul_of_nonneg_left hvar_ge hneg_pos.le) (le_trans hray hdir_le)
  have hcancel : (-secondEigenvalue hdb_s hcard) * (gibbsProb ε_s β z0 * (pSeriesSum N γ - 1)) ≤
      v * (2 : ℝ) ^ γ * (1 + γ⁻¹) := by
    have hZinv : 0 < (gibbsPartition ε_s β)⁻¹ := inv_pos.mpr hZpos
    have hmul : (gibbsPartition ε_s β)⁻¹ *
        ((-secondEigenvalue hdb_s hcard) * (gibbsProb ε_s β z0 * (pSeriesSum N γ - 1))) ≤
        (gibbsPartition ε_s β)⁻¹ * (v * (2 : ℝ) ^ γ * (1 + γ⁻¹)) := by
      linarith
    exact le_of_mul_le_mul_left hmul hZinv
  rw [relaxationTime_eq, div_le_iff₀ (by positivity : 0 < v * (2 : ℝ) ^ γ * (1 + γ⁻¹))]
  have hdiv : gibbsProb ε_s β z0 * (pSeriesSum N γ - 1) ≤
      (-secondEigenvalue hdb_s hcard)⁻¹ * (v * (2 : ℝ) ^ γ * (1 + γ⁻¹)) := by
    calc gibbsProb ε_s β z0 * (pSeriesSum N γ - 1)
        = (-secondEigenvalue hdb_s hcard)⁻¹ *
            ((-secondEigenvalue hdb_s hcard) * (gibbsProb ε_s β z0 * (pSeriesSum N γ - 1))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hneg_pos.ne', one_mul]
      _ ≤ (-secondEigenvalue hdb_s hcard)⁻¹ * (v * (2 : ℝ) ^ γ * (1 + γ⁻¹)) :=
            mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hneg_pos.le)
  simpa [mul_comm] using hdiv

/-- **Subcritical Lower Bound (`0 < a β < 1`, matching `Ω(N^{1 - a β} / v)`)**:
together with `relaxationTime_log_subcritical_le`, establishes exact `Θ(N^{1 - a β} / v)`
scaling whenever `gibbsProb ε β ℓ` is bounded away from `0` (in particular whenever `b β > 1`). -/
theorem relaxationTime_log_subcritical_lower {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (hlt1 : a * β < 1) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    gibbsProb ε β ℓ * (((N + 1 : ℝ) ^ (1 - a * β) - 1) / (1 - a * β) - 1) /
        (v * (2 : ℝ) ^ (a * β) * (1 + (a * β)⁻¹)) ≤
      relaxationTime hdb (by simpa using hN) := by
  intro ε hdb
  have hlb := relaxationTime_log_lower_bound hN ha hab hβ hv ℓ
  have hp := (pSeriesSum_bounds_lt_one (by omega : 1 ≤ N) (mul_pos ha hβ) hlt1).1
  refine le_trans ?_ hlb
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (gibbsProb_nonneg ε β ℓ))
    (by positivity)

/-- **Critical Lower Bound (`a β = 1`, `Ω(ln N / v)`)**:
at criticality `a β = 1`, `τ_rlx(N, ℓ) ≥ π_ℓ * (ln(N + 1) - 1) / (4 v)`. -/
theorem relaxationTime_log_critical_lower {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (heq1 : a * β = 1) (ℓ : Fin N) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    gibbsProb ε β ℓ * (Real.log (N + 1 : ℝ) - 1) / (4 * v) ≤
      relaxationTime hdb (by simpa using hN) := by
  intro ε hdb
  have hlb := relaxationTime_log_lower_bound hN ha hab hβ hv ℓ
  have hp := (pSeriesSum_bounds_one (by omega : 1 ≤ N)).1
  rw [heq1] at hlb
  refine le_trans ?_ hlb
  have h4 : v * (2 : ℝ) ^ (1 : ℝ) * (1 + (1 : ℝ)⁻¹) = 4 * v := by norm_num; ring
  rw [h4]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (gibbsProb_nonneg ε β ℓ)) (by positivity)

end RelaxationTimeTheorems

section UniformSearchTime

/-- Elementary log-factorial lower bound by induction: for all `M ≥ 1`,
`M * (ln M - 1) ≤ ∑_{k=0}^{M-1} ln(k + 1)`. -/
private lemma sum_log_succ_ge (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) * (Real.log (M : ℝ) - 1) ≤ ∑ k ∈ Finset.range M, Real.log ((k : ℝ) + 1) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have ihm := ih hm1
      rw [Finset.sum_range_succ]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog_step : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) ≤ 1 := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
        have hmul := mul_le_mul_of_nonneg_left hle hm_pos.le
        have hsimp : (m : ℝ) * (((m : ℝ) + 1) / (m : ℝ) - 1) = 1 := by
          field_simp [hm_pos.ne']; ring
        linarith
      push_cast
      nlinarith

/-- **Main Theorem 4 (Supercritical Uniform-Start Convergence Rate, `a β > 1`)**:
starting from the uniform distribution `u(k) = 1/N`, the target occupation probability `p_ℓ(t)`
converges to the Gibbs equilibrium `π_ℓ` at exponential rate `v / supercriticalRelaxConst(a β)`
with prefactor `√(2 + (a β - 1)⁻¹) * N^{(b + a) β / 2}`. -/
theorem uniform_search_supercritical_upper {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (hgt1 : 1 < a * β) (ℓ : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let C := supercriticalRelaxConst (a * β)
    |(NormedSpace.exp (t • glauberMatrix ε β v) *ᵥ (fun _ ↦ (N : ℝ)⁻¹)) ℓ - gibbsProb ε β ℓ| ≤
      Real.sqrt (2 + (a * β - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) * Real.exp (-(v * t / C)) := by
  intro ε C
  have : Nonempty (Fin N) := ⟨ℓ⟩
  have hcard : 2 ≤ Fintype.card (Fin N) := by simpa using hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  set γ : ℝ := a * β
  let ε_s := sortedLogEnergies a b ℓ
  let hdb_s := glauberRate_detailedBalance ε_s β v
  have hvpos : ∀ k l : Fin N, k ≠ l → 0 < glauberRate ε_s β v k l :=
    fun k l hne ↦ glauberRate_pos hv hne
  let z0 : Fin N := ⟨0, by omega⟩
  have hpi0_eq : gibbsProb ε β ℓ = gibbsProb ε_s β z0 := by
    rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
    have hZeq : gibbsPartition ε β = gibbsPartition ε_s β := by
      rw [gibbsPartition_eq_sum, gibbsPartition_eq_sum, ← Equiv.sum_comp (sortedLogPerm ℓ)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ε_s]; rw [sortedLogEnergies_eq_comp]; rfl
    have hε0 : ε_s z0 = ε ℓ := by
      rw [show ε_s z0 = (ε ∘ sortedLogPerm ℓ) z0 from congrFun (sortedLogEnergies_eq_comp a b ℓ) z0]
      simp [z0, sortedLogPerm_zero (by omega : 0 < N)]
    rw [hZeq, hε0]
  rw [exp_glauber_uniform_unsorted_eq_sorted (by omega) a b β v ℓ ht, hpi0_eq]
  have hunif : ∑ _k : Fin N, (N : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  have habs := abs_sub_gibbsProb_le_exp_secondEigenvalue hvpos hdb_s hcard hunif ht z0
  rw [← glauberMatrix_eq_masterMatrix] at habs
  have hCpos : 0 < C := supercriticalRelaxConst_pos hgt1
  have hrlx : relaxationTime hdb_s hcard ≤ C / v := by
    rw [← (relaxationTime_log_eq_sorted hN a b β v ℓ).2]
    exact relaxationTime_log_supercritical_le hN ha hab hβ hv hgt1 ℓ
  have hneg_pos : 0 < -secondEigenvalue hdb_s hcard :=
    neg_pos.mpr (secondEigenvalue_lt_zero hvpos hdb_s hcard)
  have hgap : v / C ≤ -secondEigenvalue hdb_s hcard := by
    rw [relaxationTime_eq] at hrlx
    have hinv := inv_anti₀ (inv_pos.mpr hneg_pos) hrlx
    simpa [inv_inv, inv_div] using hinv
  have hexp_le : Real.exp (secondEigenvalue hdb_s hcard * t) ≤ Real.exp (-(v * t / C)) := by
    apply Real.exp_le_exp.mpr
    have h1 : (v / C) * t ≤ (-secondEigenvalue hdb_s hcard) * t :=
      mul_le_mul_of_nonneg_right hgap ht
    have h2 : (v / C) * t = v * t / C := by ring
    linarith
  have hZ_le : gibbsPartition ε_s β ≤ (2 + (γ - 1)⁻¹) * (N : ℝ) ^ (b * β) := by
    rw [gibbsPartition_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have h0_le : Real.exp (-(β * ε_s z0)) ≤ (N : ℝ) ^ (b * β) := by
      have hε0 : ε_s z0 = a * Real.log (ℓ.val + 1 : ℝ) - b * Real.log (N : ℝ) :=
        sortedLogEnergies_zero (by omega) a b ℓ
      rw [hε0, ← exp_rpow_log'' hNpos]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log (ℓ.val + 1 : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ ℓ.val + 1 by omega))
      nlinarith
    have hrest_le : ∑ k ∈ Finset.univ.erase z0, Real.exp (-(β * ε_s k)) ≤ 1 + (γ - 1)⁻¹ := by
      have hterm : ∀ k ∈ Finset.univ.erase z0,
          Real.exp (-(β * ε_s k)) ≤ (k.val : ℝ) ^ (-γ) := by
        intro k hk
        have hk_ne0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
        have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk_ne0
        have hkpos : (0 : ℝ) < (k.val : ℝ) := by exact_mod_cast hk1
        have harg := sortedLogArg_bounds ℓ k hk1
        have hεk : ε_s k = a * Real.log (sortedLogArg ℓ k : ℝ) :=
          sortedLogEnergies_of_ne_zero a b ℓ k hk_ne0
        rw [hεk, show -(β * (a * Real.log (sortedLogArg ℓ k : ℝ))) =
          (-γ) * Real.log (sortedLogArg ℓ k : ℝ) by dsimp only [γ]; ring,
          exp_rpow_log'' (by exact_mod_cast harg.1)]
        exact Real.rpow_le_rpow_of_nonpos hkpos (by exact_mod_cast harg.2.1) (by linarith)
      have hbij : ∑ k ∈ Finset.univ.erase z0, (k.val : ℝ) ^ (-γ) =
          pSeriesSum (N - 1) γ := by
        rw [pSeriesSum_eq_sum]
        refine Finset.sum_bij (fun k _ ↦ k.val - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have hk0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have h1 : k₁.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hk₁ (Fin.ext h0)
          have h2 : k₂.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hk₂ (Fin.ext h0)
          exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨⟨j + 1, by omega⟩, ?_, by simp⟩
          simp [z0, Fin.ext_iff]
        · intro k hk
          have hk0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
          have : k.val - 1 + 1 = k.val := by omega
          simp [this]
      calc ∑ k ∈ Finset.univ.erase z0, Real.exp (-(β * ε_s k))
          ≤ ∑ k ∈ Finset.univ.erase z0, (k.val : ℝ) ^ (-γ) := Finset.sum_le_sum hterm
        _ = pSeriesSum (N - 1) γ := hbij
        _ ≤ 1 + (γ - 1)⁻¹ := (pSeriesSum_bounds_gt_one (by omega : 1 ≤ N - 1) hgt1).2
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (b * β) :=
      Real.one_le_rpow hN1 (mul_pos (lt_trans ha hab) hβ).le
    have hpos_c : 0 ≤ 1 + (γ - 1)⁻¹ := by positivity
    nlinarith
  have hchi : gibbsProb ε_s β z0 *
      ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k ≤
      (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by
    have hZpos : 0 < gibbsPartition ε_s β := gibbsPartition_pos ε_s β
    have hpi_inv : ∀ k : Fin N,
        (gibbsProb ε_s β k)⁻¹ ≤ (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk_eq : k = z0 := Fin.ext hk0
        rw [hk_eq]
        have hε_le : ∀ j : Fin N, ε_s z0 ≤ ε_s j := fun j ↦
          (sortedLogEnergies_strictMono hN ha hab ℓ).monotone (show z0 ≤ j from Nat.zero_le j.val)
        have hmax : ∀ j : Fin N, gibbsProb ε_s β j ≤ gibbsProb ε_s β z0 := fun j ↦ by
          rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hε_le j])) (inv_nonneg.mpr hZpos.le)
        have hpi0_ge : (N : ℝ)⁻¹ ≤ gibbsProb ε_s β z0 := by
          have hsum := sum_gibbsProb ε_s β
          have hle : (1 : ℝ) ≤ (N : ℝ) * gibbsProb ε_s β z0 := by
            calc (1 : ℝ) = ∑ j : Fin N, gibbsProb ε_s β j := hsum.symm
              _ ≤ ∑ _j : Fin N, gibbsProb ε_s β z0 := Finset.sum_le_sum fun j _ ↦ hmax j
              _ = (N : ℝ) * gibbsProb ε_s β z0 := by simp
          rw [inv_le_iff_one_le_mul₀ hNpos]; linarith
        have hinv_le : (gibbsProb ε_s β z0)⁻¹ ≤ (N : ℝ) := by
          simpa using inv_anti₀ (inv_pos.mpr hNpos) hpi0_ge
        have h1_le_ba : (1 : ℝ) ≤ (b + a) * β := by nlinarith
        have hN_le : (N : ℝ) ≤ (N : ℝ) ^ ((b + a) * β) := by
          calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (N : ℝ) ^ ((b + a) * β) := Real.rpow_le_rpow_of_exponent_le hN1 h1_le_ba
        have h2ge : (1 : ℝ) ≤ 2 + (γ - 1)⁻¹ := by
          linarith [inv_pos.mpr (show 0 < γ - 1 by linarith)]
        nlinarith [hNpos]
      · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
        have hlo := (gibbsProb_sortedLog_excited_bounds b ha hβ ℓ k hk1).1
        have hk_le : (k.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
        have hpow_ge : (N : ℝ) ^ (-γ) ≤ (k.val + 1 : ℝ) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk_le (by linarith)
        have hpi_ge : (gibbsPartition ε_s β)⁻¹ * (N : ℝ) ^ (-γ) ≤ gibbsProb ε_s β k :=
          le_trans (mul_le_mul_of_nonneg_left hpow_ge (inv_nonneg.mpr hZpos.le)) hlo
        have hinv_le : (gibbsProb ε_s β k)⁻¹ ≤ gibbsPartition ε_s β * (N : ℝ) ^ γ := by
          have h1 := inv_anti₀ (by positivity : 0 < (gibbsPartition ε_s β)⁻¹ * (N : ℝ) ^ (-γ))
            hpi_ge
          rwa [mul_inv, inv_inv, ← Real.rpow_neg hNpos.le, neg_neg] at h1
        calc (gibbsProb ε_s β k)⁻¹
            ≤ gibbsPartition ε_s β * (N : ℝ) ^ γ := hinv_le
          _ ≤ ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ (b * β)) * (N : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_right hZ_le (by positivity)
          _ = (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by
              rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; dsimp only [γ]; ring
    have hexpand : ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k =
        (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, (gibbsProb ε_s β k)⁻¹) - 1 := by
      have hterm : ∀ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k =
          (N : ℝ)⁻¹ ^ 2 * (gibbsProb ε_s β k)⁻¹ - 2 * (N : ℝ)⁻¹ + gibbsProb ε_s β k := fun k ↦ by
        have hp := (gibbsProb_pos ε_s β k).ne'
        field_simp [hp]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_gibbsProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']; ring
    have hsum_inv : ∑ k : Fin N, (gibbsProb ε_s β k)⁻¹ ≤
        (N : ℝ) * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) := by
      calc ∑ k : Fin N, (gibbsProb ε_s β k)⁻¹
          ≤ ∑ _k : Fin N, (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) :=
            Finset.sum_le_sum fun k _ ↦ hpi_inv k
        _ = (N : ℝ) * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) := by simp
    have hchi_le : ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k ≤
        (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by
      rw [hexpand]
      have h1 : (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, (gibbsProb ε_s β k)⁻¹) ≤
          (N : ℝ)⁻¹ * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) := by
        calc (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, (gibbsProb ε_s β k)⁻¹)
            ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β))) :=
              mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
          _ = (N : ℝ)⁻¹ * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) := by
              field_simp [hNpos.ne']
      have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have hpos_r : 0 ≤ (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by positivity
      have h2 : (N : ℝ)⁻¹ * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) ≤
          (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hNinv hpos_r
      linarith
    have hpi0_le1 : gibbsProb ε_s β z0 ≤ 1 := gibbsProb_le_one ε_s β z0
    have hsum_nn : 0 ≤ ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (gibbsProb_nonneg ε_s β k)
    calc gibbsProb ε_s β z0 *
          ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k
        ≤ 1 * ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) :=
          mul_le_mul hpi0_le1 hchi_le hsum_nn (by norm_num)
      _ = (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β) := one_mul _
  have hsqrt_chi : Real.sqrt (gibbsProb ε_s β z0 *
        ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k) ≤
      Real.sqrt (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) := by
    calc _ ≤ Real.sqrt ((2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β)) := Real.sqrt_le_sqrt hchi
      _ = Real.sqrt (2 + (γ - 1)⁻¹) * Real.sqrt ((N : ℝ) ^ ((b + a) * β)) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have habs' : |(NormedSpace.exp (t • glauberMatrix ε_s β v) *ᵥ fun _ ↦ (N : ℝ)⁻¹) z0 -
        gibbsProb ε_s β z0| ≤
      Real.exp (secondEigenvalue hdb_s hcard * t) *
        Real.sqrt (gibbsProb ε_s β z0 *
          ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k) := by
    rw [Real.sqrt_mul (gibbsProb_nonneg ε_s β z0)]
    linarith [habs]
  calc |(NormedSpace.exp (t • glauberMatrix ε_s β v) *ᵥ fun _ ↦ (N : ℝ)⁻¹) z0 -
        gibbsProb ε_s β z0|
      ≤ Real.exp (secondEigenvalue hdb_s hcard * t) *
          Real.sqrt (gibbsProb ε_s β z0 *
            ∑ k : Fin N, ((N : ℝ)⁻¹ - gibbsProb ε_s β k) ^ 2 / gibbsProb ε_s β k) := habs'
    _ ≤ Real.exp (-(v * t / C)) *
          (Real.sqrt (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2)) :=
        mul_le_mul hexp_le hsqrt_chi (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.sqrt (2 + (γ - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) * Real.exp (-(v * t / C)) := by
        ring

/-- **Corollary (`O(ln N / v)` Uniform-Start Search Time in the Supercritical Phase)**:
for any tolerance `δ > 0`, at any time
`t ≥ (C / v) * (((b + a) β / 2) ln N + ln(√(2 + (a β - 1)⁻¹) / δ))`,
the uniform-start target occupation probability satisfies
`p_ℓ(t) ≥ 1 - (1 + (a β - 1)⁻¹) N^{-(b - a) β} - δ`. -/
theorem uniform_search_log_time_upper {N : ℕ} (hN : 2 ≤ N) {a b β v δ : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (hgt1 : 1 < a * β) (hδ : 0 < δ)
    (ℓ : Fin N) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (supercriticalRelaxConst (a * β) / v) *
        (((b + a) * β / 2) * Real.log (N : ℝ) +
          Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ)) ≤ t) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    1 - (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) - δ ≤
      (NormedSpace.exp (t • glauberMatrix ε β v) *ᵥ (fun _ ↦ (N : ℝ)⁻¹)) ℓ := by
  intro ε
  set C := supercriticalRelaxConst (a * β)
  have hCpos : 0 < C := supercriticalRelaxConst_pos hgt1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsqrt_pos : 0 < Real.sqrt (2 + (a * β - 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
  have hup := uniform_search_supercritical_upper hN ha hab hβ hv hgt1 ℓ ht0
  have herr := errorProb_log_supercritical_bound (by omega : 1 ≤ N) (b := b) ha hβ hgt1 ℓ
  rw [errorProb_eq_one_sub] at herr
  have hvt : ((b + a) * β / 2) * Real.log (N : ℝ) +
      Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ) ≤ v * t / C := by
    have hmul := mul_le_mul_of_nonneg_left ht (div_pos hv hCpos).le
    have hsimp : (v / C) * (C / v * (((b + a) * β / 2) * Real.log (N : ℝ) +
        Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ))) =
        ((b + a) * β / 2) * Real.log (N : ℝ) +
        Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ) := by
      field_simp [hv.ne', hCpos.ne']
    have hsimp2 : (v / C) * t = v * t / C := by ring
    linarith
  have hδ_bound : Real.sqrt (2 + (a * β - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) *
      Real.exp (-(v * t / C)) ≤ δ := by
    have hexp_le : Real.exp (-(v * t / C)) ≤
        Real.exp (-(((b + a) * β / 2) * Real.log (N : ℝ) +
          Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_eq : Real.exp (-(((b + a) * β / 2) * Real.log (N : ℝ) +
          Real.log (Real.sqrt (2 + (a * β - 1)⁻¹) / δ))) =
        ((N : ℝ) ^ ((b + a) * β / 2))⁻¹ * (δ / Real.sqrt (2 + (a * β - 1)⁻¹)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, exp_rpow_log'' hNpos,
        Real.exp_log (div_pos hsqrt_pos hδ), inv_div]
    calc Real.sqrt (2 + (a * β - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) * Real.exp (-(v * t / C))
        ≤ Real.sqrt (2 + (a * β - 1)⁻¹) * (N : ℝ) ^ ((b + a) * β / 2) *
            (((N : ℝ) ^ ((b + a) * β / 2))⁻¹ * (δ / Real.sqrt (2 + (a * β - 1)⁻¹))) := by
          rw [← hexp_eq]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ := by
          have h1 : (N : ℝ) ^ ((b + a) * β / 2) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          field_simp [h1, hsqrt_pos.ne']
  have habs_le : |(NormedSpace.exp (t • glauberMatrix ε β v) *ᵥ (fun _ ↦ (N : ℝ)⁻¹)) ℓ -
      gibbsProb ε β ℓ| ≤ δ := le_trans hup hδ_bound
  have hsub := (abs_le.mp habs_le).1
  linarith

/-- **Main Theorem 5 (Universal `Ω(ln N / v)` Search-Time Lower Bound via Lyapunov Potential)**:
for ALL `N ≥ 2`, `0 < a < b`, any real inverse temperature `β`, `v > 0`, ANY target `ℓ : Fin N`,
and ANY `t ≥ 0`, starting from the uniform distribution `u(k) = 1/N`,
`p_ℓ(t) * ln N - 1 ≤ v * t`.
Together with `uniform_search_log_time_upper`, this establishes exact `Θ(ln N / v)` dissipative
search time in the supercritical phase `a β > 1`. -/
theorem uniform_search_lyapunov_lower {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) (ℓ : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    (NormedSpace.exp (t • glauberMatrix ε β v) *ᵥ (fun _ ↦ (N : ℝ)⁻¹)) ℓ * Real.log (N : ℝ) - 1 ≤
      v * t := by
  intro ε
  rw [exp_glauber_uniform_unsorted_eq_sorted (by omega) a b β v ℓ ht]
  let ε_s := sortedLogEnergies a b ℓ
  let A := glauberMatrix ε_s β v
  let rate := glauberRate ε_s β v
  let u : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  let z0 : Fin N := ⟨0, by omega⟩
  let p : ℝ → Fin N → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ u
  let Φ : ℝ → ℝ := fun s ↦ ∑ k : Fin N, p s k * Real.log (k.val + 1 : ℝ)
  let G : ℝ → ℝ := fun s ↦ Φ s + v * s
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hunif : ∑ k : Fin N, u k = 1 := by
    simp [u, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  have hp_stoch : ∀ s : ℝ, 0 ≤ s → (∀ k : Fin N, 0 ≤ p s k) ∧ ∑ k : Fin N, p s k = 1 := by
    intro s hs
    have hst := exp_smul_masterMatrix_mem_colStochastic (v := rate)
      (fun k l _ ↦ glauberRate_nonneg hv.le k l) hs
    have hA_eq : A = masterMatrix rate := glauberMatrix_eq_masterMatrix _ _ _
    constructor
    · intro k
      rw [show p s k = ∑ j : Fin N, NormedSpace.exp (s • masterMatrix rate) k j * u j by
        simp [p, hA_eq, Matrix.mulVec, dotProduct]]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hst.1 k j) (by positivity)
    · rw [show p s = NormedSpace.exp (s • masterMatrix rate) *ᵥ u by simp [p, hA_eq]]
      rw [Matrix.sum_mulVec_of_mem_colStochastic hst, hunif]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G
      ((∑ k : Fin N, (A *ᵥ p s) k * Real.log (k.val + 1 : ℝ)) + v) s := by
    intro s
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun r ↦ p r k * Real.log (k.val + 1 : ℝ))
          ((A *ᵥ p s) k * Real.log (k.val + 1 : ℝ)) s := by
      intro k _
      have hp_k : HasDerivAt (fun r ↦ p r k) ((A *ᵥ p s) k) s := by
        have ht' : ∀ j ∈ (Finset.univ : Finset (Fin N)),
            HasDerivAt (fun r ↦ NormedSpace.exp (r • A) k j * u j)
              ((NormedSpace.exp (s • A) * A) k j * u j) s := fun j _ ↦
          (Matrix.hasDerivAt_exp_smul_const_apply A s k j).mul_const (u j)
        have hsum := HasDerivAt.fun_sum ht'
        have hcomm : NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) :=
          ((Commute.refl A).smul_right s).exp_right.symm
        have hval : ∑ j : Fin N, (NormedSpace.exp (s • A) * A) k j * u j = (A *ᵥ p s) k := by
          rw [hcomm]; exact (congrFun (Matrix.mulVec_mulVec u A (NormedSpace.exp (s • A))) k).symm
        simpa [p, Matrix.mulVec, dotProduct, hval] using hsum
      exact hp_k.mul_const _
    have hΦ := HasDerivAt.fun_sum hterm
    have hvs : HasDerivAt (fun r : ℝ ↦ v * r) v s := by simpa using (hasDerivAt_id s).const_mul v
    exact hΦ.add hvs
  have hG_nonneg : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (∑ k : Fin N, (A *ᵥ p s) k * Real.log (k.val + 1 : ℝ)) + v := by
    intro s hs
    have hrew : ∑ k : Fin N, (A *ᵥ p s) k * Real.log (k.val + 1 : ℝ) =
        ∑ l : Fin N, p s l *
          ∑ k : Fin N, rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)) := by
      have hA_eq : A = masterMatrix rate := glauberMatrix_eq_masterMatrix _ _ _
      have h1 : ∑ k : Fin N, (A *ᵥ p s) k * Real.log (k.val + 1 : ℝ) =
          ∑ l : Fin N, p s l * ∑ k : Fin N, masterMatrix rate k l * Real.log (k.val + 1 : ℝ) := by
        calc ∑ k : Fin N, (A *ᵥ p s) k * Real.log (k.val + 1 : ℝ)
            = ∑ k : Fin N, ∑ l : Fin N,
                masterMatrix rate k l * p s l * Real.log (k.val + 1 : ℝ) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hA_eq, Matrix.mulVec, dotProduct, Finset.sum_mul]
          _ = ∑ l : Fin N, ∑ k : Fin N,
                masterMatrix rate k l * p s l * Real.log (k.val + 1 : ℝ) := Finset.sum_comm
          _ = ∑ l : Fin N, p s l * ∑ k : Fin N,
                masterMatrix rate k l * Real.log (k.val + 1 : ℝ) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), masterMatrix_apply]
      simp only [↓reduceIte, exitRate_eq_sum]
      have herase : ∑ k ∈ Finset.univ.erase l, masterMatrix rate k l * Real.log (k.val + 1 : ℝ) =
          ∑ k ∈ Finset.univ.erase l, rate k l * Real.log (k.val + 1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [masterMatrix_apply_ne _ (Finset.ne_of_mem_erase hk)]
      rw [herase]
      have hself : rate l l = 0 := glauberRate_self _ _ _ l
      have hdiag : (∑ k : Fin N, rate k l) = ∑ k ∈ Finset.univ.erase l, rate k l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hself, zero_add]
      rw [hself, hdiag, ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun k : Fin N ↦ rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)))
        (Finset.mem_univ l), sub_self, mul_zero, zero_add]
      have hexp : ∀ k ∈ Finset.univ.erase l,
          rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)) =
            rate k l * Real.log (k.val + 1 : ℝ) - rate k l * Real.log (l.val + 1 : ℝ) :=
        fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have hdrift : ∀ l : Fin N,
        -v ≤ ∑ k : Fin N, rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)) := by
      intro l
      have hterm : ∀ k : Fin N,
          (if k < l then -(v / (l.val + 1 : ℝ)) *
              (Real.log (l.val + 1 : ℝ) - Real.log (k.val + 1 : ℝ)) else 0) ≤
            rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)) := by
        intro k
        split_ifs with hkl
        · have hne : k ≠ l := ne_of_lt hkl
          have hrck := rankCount_sortedLogEnergies hN ha hab ℓ k
          have hrcl := rankCount_sortedLogEnergies hN ha hab ℓ l
          have hmax : max (rankCount ε_s k : ℝ) (rankCount ε_s l : ℝ) = (l.val + 1 : ℝ) := by
            rw [hrck, hrcl]; push_cast
            exact max_eq_right (by
              have : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast le_of_lt hkl
              linarith)
          have hrate_le : rate k l ≤ v / (l.val + 1 : ℝ) := by
            dsimp only [rate]
            rw [glauberRate_apply_ne _ _ _ hne, hmax]
            have hinv : (1 + Real.exp (-(β * ε_s l) + β * ε_s k))⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (-(β * ε_s l) + β * ε_s k)]
            simpa [mul_one] using
              mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ v / (l.val + 1 : ℝ))
          have hlog_ge : 0 ≤ Real.log (l.val + 1 : ℝ) - Real.log (k.val + 1 : ℝ) := by
            have hle : (k.val + 1 : ℝ) ≤ (l.val + 1 : ℝ) := by
              exact_mod_cast Nat.succ_le_succ (le_of_lt hkl)
            linarith [Real.log_le_log (by positivity) hle]
          nlinarith
        · have hlk : l ≤ k := not_lt.mp hkl
          have hlog_nn : 0 ≤ Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ) := by
            have hle : (l.val + 1 : ℝ) ≤ (k.val + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hlk
            linarith [Real.log_le_log (by positivity) hle]
          exact mul_nonneg (glauberRate_nonneg hv.le k l) hlog_nn
      have hlow : ∑ k : Fin N, (if k < l then -(v / (l.val + 1 : ℝ)) *
            (Real.log (l.val + 1 : ℝ) - Real.log (k.val + 1 : ℝ)) else 0) =
          -(v / (l.val + 1 : ℝ)) *
            (((l.val + 1 : ℕ) : ℝ) * Real.log ((l.val + 1 : ℕ) : ℝ) -
              ∑ k ∈ Finset.range (l.val + 1), Real.log ((k : ℝ) + 1)) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k < l),
              (Real.log (l.val + 1 : ℝ) - Real.log (k.val + 1 : ℝ)) =
            ∑ j ∈ Finset.range l.val, (Real.log (l.val + 1 : ℝ) - Real.log ((j : ℝ) + 1)) := by
          refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨⟨j, lt_trans hj l.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
          · intro k _; rfl
        rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_succ]
        push_cast; ring
      have hlog_bd := sum_log_succ_ge (l.val + 1) (by omega)
      have hdiff_le : ((l.val + 1 : ℕ) : ℝ) * Real.log ((l.val + 1 : ℕ) : ℝ) -
          ∑ k ∈ Finset.range (l.val + 1), Real.log ((k : ℝ) + 1) ≤ (l.val + 1 : ℝ) := by
        push_cast at hlog_bd ⊢; linarith
      have hge : -v ≤ -(v / (l.val + 1 : ℝ)) *
          (((l.val + 1 : ℕ) : ℝ) * Real.log ((l.val + 1 : ℕ) : ℝ) -
            ∑ k ∈ Finset.range (l.val + 1), Real.log ((k : ℝ) + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ v / (l.val + 1 : ℝ))
        have hsimp : v / (l.val + 1 : ℝ) * (l.val + 1 : ℝ) = v :=
          div_mul_cancel₀ v (by positivity : (l.val + 1 : ℝ) ≠ 0)
        linarith
      exact le_trans hge (by rw [← hlow]; exact Finset.sum_le_sum fun k _ ↦ hterm k)
    rw [hrew]
    have hsum_ge : ∑ l : Fin N, p s l * (-v) ≤
        ∑ l : Fin N, p s l *
          ∑ k : Fin N, rate k l * (Real.log (k.val + 1 : ℝ) - Real.log (l.val + 1 : ℝ)) :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hdrift l) ((hp_stoch s hs).1 l)
    rw [← Finset.sum_mul, (hp_stoch s hs).2, one_mul] at hsum_ge
    linarith
  have hmono : MonotoneOn G (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hG_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hG_deriv s).hasDerivWithinAt)
      (fun s hs ↦ hG_nonneg s (interior_subset hs))
  have hGt : Φ 0 ≤ Φ t + v * t := by
    have h := hmono (le_refl (0 : ℝ)) ht ht
    simpa [G] using h
  have hΦ0 : Real.log (N : ℝ) - 1 ≤ Φ 0 := by
    have hp0 : p 0 = u := by simp [p, zero_smul, NormedSpace.exp_zero]
    have hsum : Φ 0 = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 1) := by
      dsimp only [Φ]
      rw [hp0]
      simp only [u, ← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) N
    rw [hsum]
    have hbd := sum_log_succ_ge N (by omega)
    calc Real.log (N : ℝ) - 1
        = (N : ℝ)⁻¹ * ((N : ℝ) * (Real.log (N : ℝ) - 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, Real.log ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hNpos.le)
  have hΦt : Φ t ≤ (1 - p t z0) * Real.log (N : ℝ) := by
    dsimp only [Φ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : p t z0 * Real.log (z0.val + 1 : ℝ) = 0 := by simp [z0]
    rw [hz0, zero_add]
    have hle : ∑ k ∈ Finset.univ.erase z0, p t k * Real.log (k.val + 1 : ℝ) ≤
        ∑ k ∈ Finset.univ.erase z0, p t k * Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ ((hp_stoch t ht).1 k)
      exact Real.log_le_log (by positivity) (by exact_mod_cast k.isLt)
    have hsum_er : ∑ k ∈ Finset.univ.erase z0, p t k = 1 - p t z0 := by
      have htot := Finset.add_sum_erase Finset.univ (p t) (Finset.mem_univ z0)
      rw [(hp_stoch t ht).2] at htot; linarith
    rw [← Finset.sum_mul, hsum_er] at hle
    exact hle
  linarith

end UniformSearchTime

end Papers.arxiv_2106_02703
