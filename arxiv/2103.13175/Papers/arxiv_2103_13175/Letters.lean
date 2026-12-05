module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Broda, António Machiavelo, Nelma
   Moreira, Rogério Reis, "On the Uniform Distribution of Regular Expressions",
   arXiv:2103.13175v1, https://arxiv.org/abs/2103.13175v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13175.Asymptotics

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Estimates for the Number of Letters (`L_k(z)`) and Theorems 5, 6, 7, 8

This module formalizes Section 4.1 (`main.tex:710-902`,
`arXiv:2103.13175`), counting the total number of letter occurrences across regular expressions in
`R` of size `n` (equivalently, the number of non-initial states of the Glushkov automaton):

* Combinatorial letter counts `letterCount k n = [z^n] L_k(z)` and
  `letterPCount k n = [z^n] P_k(z)` and their exact recurrences (`eq:Lk`, `eq:Pk`,
  `main.tex:729-730`).
* Exact generating function `L_analytic k z = k z^(2k) C_k / 2 + k z g_k(z) / (2 √Δ_k(z))` with
  the true polynomial `gPoly_true k z = 2 - C_k z^(2k-1) (h_k(z) - C_k z^(2k+1))`.
* Sharp repaired Theorem 5 (`thm_asymt_Lk`, `main.tex:781-788`) and unlabeled Theorem 6
  (`thm_asymt_letter_ratio`, `main.tex:793-802`), together with public 0-`sorry` disproofs
  (`thm_asymt_Lk_printed_false`, `thm_asymt_letter_ratio_printed_false`, and concrete witness at
  `k = 2`) showing that the literal printed exponent `2k - 1` in `eq:gk` (`main.tex:760`) yields a
  strictly wrong leading constant for every `k ≥ 1`.
* Lemma 7 (`lemma_asymptCk`, `lemma:asymptCk`, `main.tex:879-884`):
  `lim_{k → ∞} C_k k^t η_k^(2k + s) = 0`.
* Limits `lim_{k → ∞} g_k(η_k) = lim_{k → ∞} ψ_k(η_k) = 2` and Theorem 8 (`thm_UmEmeio`,
  `thm:UmEmeio`, `main.tex:899-902`): the asymptotic letter ratio tends to `1 / 2` as `k → ∞`.

## Main results

* `thm_asymt_Lk`, `thm_asymt_letter_ratio` — repaired Theorems 5 and 6 with `gReal_true`.
* `gReal_printed_ne_true`, `thm_asymt_Lk_printed_false`, `thm_asymt_letter_ratio_printed_false` —
  Refutations of the literal printed `eq:gk` (`main.tex:760`).
* `lemma_asymptCk` — Lemma 7 (`lemma:asymptCk`, `main.tex:879-884`).
* `tendsto_gReal_true_eta`, `tendsto_psiReal_eta`, `thm_UmEmeio` — Theorem 8 (`main.tex:899-902`).
-/

public section

open Asymptotics Complex Filter Metric Polynomial Set
open scoped Topology Real BigOperators

namespace Papers.arxiv_2103_13175

/-! ### Combinatorial Letter Counts and Recurrences -/

/-- Total number of letters across all expressions of size `n` in `R` over `Fin k`
(`[z^n] L_k(z)`, `main.tex:721-722`). -/
public def letterCount (k n : ℕ) : ℕ :=
  ∑ r ∈ rFinset k n, alphaSize r

/-- Total number of letters across all expressions of size `n` in `R_P` over `Fin k`
(`[z^n] P_k(z)`, `main.tex:730`). -/
public def letterPCount (k n : ℕ) : ℕ :=
  ∑ r ∈ rPFinset k n, alphaSize r

/-- Elementary geometric upper bound `letterCount k n ≤ (16 * k + 24) ^ n`. -/
public theorem letterCount_le_pow (k n : ℕ) :
    letterCount k n ≤ (16 * k + 24) ^ n := by
  have h1 : letterCount k n ≤ n * rCount k n := by
    rw [letterCount, rCount_eq_card]
    calc ∑ r ∈ rFinset k n, alphaSize r
        ≤ ∑ _r ∈ rFinset k n, n := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [← ((mem_rFinset_iff k n r).mp hr).2]
          exact alphaSize_le_treeSize r
      _ = (rFinset k n).card * n := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ = n * (rFinset k n).card := mul_comm _ _
  have h2 : n ≤ 2 ^ n := le_of_lt (Nat.lt_two_pow_self (n := n))
  have h3 : rCount k n ≤ (8 * k + 12) ^ n := le_trans (rCount_le_bCount k n) (bCount_le_pow k n)
  calc letterCount k n ≤ n * rCount k n := h1
    _ ≤ 2 ^ n * (8 * k + 12) ^ n := Nat.mul_le_mul h2 h3
    _ = (2 * (8 * k + 12)) ^ n := (Nat.mul_pow 2 (8 * k + 12) n).symm
    _ = (16 * k + 24) ^ n := by ring_nf

/-- Base value `letterCount k 0 = 0`. -/
public lemma letterCount_zero (k : ℕ) : letterCount k 0 = 0 := by
  simp [letterCount, rFinset_zero]

/-- `letterCount k 1 = k` (only the `k` letters contribute `1`, while `ε` contributes `0`). -/
public lemma letterCount_one (k : ℕ) : letterCount k 1 = k := by
  rw [letterCount, rFinset_one,
    Finset.sum_union (by simp [Finset.disjoint_singleton_left]),
    Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  change alphaSize (1 : RegularExpression (Fin k)) + ∑ x : Fin k, alphaSize (.char x) = k
  simp

/-- Relation `P_k(z) = L_k(z) - k C_k z^(2k)` (`eq:Pk`, `main.tex:730`). -/
public theorem letterPCount_add_absorbing {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    letterPCount k n + (if n = 2 * k then k * C_k k else 0) = letterCount k n := by
  rw [letterPCount, letterCount]
  exact (sum_rFinset_eq_rPFinset_add_absorbing hk n alphaSize k
    (fun r hr ↦ by simpa using (isAbsorbingPattern_spec hr).2.2.1)).symm

/-- Symmetry helper:
`∑ i ∈ range n, f (i + 1) * g (n - i) = ∑ i ∈ range n, f (n - i) * g (i + 1)`. -/
public lemma sum_range_mul_symm {M : Type*} [AddCommMonoid M] (f g : ℕ → M) (n : ℕ)
    (mul_fn : M → M → M) :
    ∑ i ∈ Finset.range n, mul_fn (f (i + 1)) (g (n - i)) =
      ∑ i ∈ Finset.range n, mul_fn (f (n - i)) (g (i + 1)) := by
  rw [← Finset.sum_range_reflect (fun i ↦ mul_fn (f (i + 1)) (g (n - i))) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  congr 1 <;> congr 1 <;> omega

/-- Exact combinatorial recurrence for `letterCount k` (`eq:Lk`, `main.tex:729`):
`L_k(z) = k z + z L_k(z) + 2 z P_k(z) R_{P,k}(z) + 2 z L_k(z) R_k(z)`. -/
public theorem letterCount_succ_succ (k n : ℕ) :
    letterCount k (n + 2) =
      letterCount k (n + 1) +
      2 * (∑ i ∈ Finset.range n, letterPCount k (i + 1) * rPCount k (n - i)) +
      2 * (∑ i ∈ Finset.range n, letterCount k (i + 1) * rCount k (n - i)) := by
  have h := sum_rFinset_succ_succ k n alphaSize
  have hprod_sum : ∀ (S T : Finset (RegularExpression (Fin k))),
      ∑ p ∈ S ×ˢ T, (alphaSize p.1 + alphaSize p.2) =
        (∑ r ∈ S, alphaSize r) * T.card + S.card * (∑ r ∈ T, alphaSize r) := by
    intro S T
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hplus_eq :
      ∑ i ∈ Finset.range n,
        ∑ p ∈ rPFinset k (i + 1) ×ˢ rPFinset k (n - i), alphaSize (.plus p.1 p.2) =
      2 * ∑ i ∈ Finset.range n, letterPCount k (i + 1) * rPCount k (n - i) := by
    simp_rw [RegularExpression.plus_def, alphaSize_plus, hprod_sum, Finset.sum_add_distrib,
      ← rPCount_eq_card]
    change (∑ i ∈ Finset.range n, letterPCount k (i + 1) * rPCount k (n - i)) +
        (∑ i ∈ Finset.range n, rPCount k (i + 1) * letterPCount k (n - i)) = _
    rw [sum_range_mul_symm (rPCount k) (letterPCount k) n (· * ·)]
    have hcomm : ∑ i ∈ Finset.range n, rPCount k (n - i) * letterPCount k (i + 1) =
        ∑ i ∈ Finset.range n, letterPCount k (i + 1) * rPCount k (n - i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, two_mul]
  have hcomp_eq :
      ∑ i ∈ Finset.range n,
        ∑ p ∈ rFinset k (i + 1) ×ˢ rFinset k (n - i), alphaSize (.comp p.1 p.2) =
      2 * ∑ i ∈ Finset.range n, letterCount k (i + 1) * rCount k (n - i) := by
    simp_rw [RegularExpression.comp_def, alphaSize_comp, hprod_sum, Finset.sum_add_distrib,
      ← rCount_eq_card]
    change (∑ i ∈ Finset.range n, letterCount k (i + 1) * rCount k (n - i)) +
        (∑ i ∈ Finset.range n, rCount k (i + 1) * letterCount k (n - i)) = _
    rw [sum_range_mul_symm (rCount k) (letterCount k) n (· * ·)]
    have hcomm : ∑ i ∈ Finset.range n, rCount k (n - i) * letterCount k (i + 1) =
        ∑ i ∈ Finset.range n, letterCount k (i + 1) * rCount k (n - i) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, two_mul]
  rw [letterCount, h, hplus_eq, hcomp_eq]
  simp only [alphaSize_star]
  rfl

/-! ### Exact Generating Function `L_analytic` and Repaired `g_k` -/

/-- Repaired polynomial `g_k(z) = 2 - C_k z^(2k-1) (h_k(z) - C_k z^(2k+1))`
(correcting the exponent `2k - 1` → `2k + 1` inside parentheses in `eq:gk`, `main.tex:760`). -/
public noncomputable def gPoly_true (k : ℕ) : Polynomial ℂ :=
  2 - Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k - 1) *
    (hPoly k - Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k + 1))

/-- Literal printed polynomial `g_k(z) = 2 - C_k z^(2k-1) (h_k(z) - C_k z^(2k-1))`
from `eq:gk` (`main.tex:760`). -/
public noncomputable def gPoly_printed (k : ℕ) : Polynomial ℂ :=
  2 - Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k - 1) *
    (hPoly k - Polynomial.C (C_k k : ℂ) * Polynomial.X ^ (2 * k - 1))

/-- Real-valued repaired `g_k(x) = 2 - C_k x^(2k-1) (h_k(x) - C_k x^(2k+1))`. -/
public noncomputable def gReal_true (k : ℕ) (x : ℝ) : ℝ :=
  2 - (C_k k : ℝ) * x ^ (2 * k - 1) * (hReal k x - (C_k k : ℝ) * x ^ (2 * k + 1))

/-- Real-valued literal printed `g_k(x) = 2 - C_k x^(2k-1) (h_k(x) - C_k x^(2k-1))`
(`main.tex:760`). -/
public noncomputable def gReal_printed (k : ℕ) (x : ℝ) : ℝ :=
  2 - (C_k k : ℝ) * x ^ (2 * k - 1) * (hReal k x - (C_k k : ℝ) * x ^ (2 * k - 1))

/-- Evaluation of `gPoly_true`. -/
public lemma gPoly_true_eval (k : ℕ) (z : ℂ) :
    (gPoly_true k).eval z =
      2 - (C_k k : ℂ) * z ^ (2 * k - 1) * ((hPoly k).eval z - (C_k k : ℂ) * z ^ (2 * k + 1)) := by
  simp [gPoly_true]

/-- Real evaluation of `gPoly_true`. -/
public lemma gPoly_true_eval_ofReal (k : ℕ) (x : ℝ) :
    (gPoly_true k).eval (x : ℂ) = (gReal_true k x : ℂ) := by
  rw [gPoly_true_eval, hPoly_eval, gReal_true, hReal_apply]
  push_cast
  ring

/-- Analytic letter-count generating function `L_k(z) = k z^(2k) C_k / 2 + k z g_k(z) / (2 √Δ_k(z))`
(`eq:Lk`, `main.tex:775-776`, with repaired `gPoly_true`). -/
public noncomputable def L_analytic (k : ℕ) (z : ℂ) : ℂ :=
  (k : ℂ) * z ^ (2 * k) * (C_k k : ℂ) / 2 +
    (k : ℂ) * z * (gPoly_true k).eval z / (2 * sqrtDelta k z)

/-- `L_analytic k` is holomorphic on `deltaDomain (eta k) (radR k / eta k) φ`. -/
public theorem differentiableOn_L_analytic {k : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ : φ < Real.pi / 2) :
    DifferentiableOn ℂ (L_analytic k) (deltaDomain (eta k : ℂ) (radR k / eta k) φ) := by
  have hsqrtD := differentiableOn_sqrtDelta hk hφ0 hφ
  refine DifferentiableOn.add ?_ ?_
  · exact ((((differentiableOn_const _).mul (differentiableOn_id.pow _)).mul
      (differentiableOn_const _)).div_const 2)
  · refine DifferentiableOn.div
      (((differentiableOn_const _).mul differentiableOn_id).mul (gPoly_true k).differentiableOn)
      ((differentiableOn_const 2).mul hsqrtD) ?_
    intro z hz
    exact mul_ne_zero (by norm_num) (sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ hz)

/-- Exact algebraic linear equation satisfied by `L_analytic k z`:
`√Δ_k(z) * L_k(z) = k z - 2 k C_k z^(2k+1) (R_k(z) - C_k z^(2k))`. -/
private lemma sqrtDelta_mul_L_analytic {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hsq : sqrtDelta k z ≠ 0) :
    sqrtDelta k z * L_analytic k z =
      (k : ℂ) * z - 2 * (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k + 1) *
        (R_analytic k z - (C_k k : ℂ) * z ^ (2 * k)) := by
  have h4zR := four_mul_z_mul_R_analytic k z
  rw [L_analytic, gPoly_true_eval, hPoly_eval]
  have h2s : 2 * sqrtDelta k z ≠ 0 := mul_ne_zero (by norm_num) hsq
  have h2k : z ^ (2 * k) = z * z ^ (2 * k - 1) := by
    rw [← pow_succ', show (2 * k - 1) + 1 = 2 * k by omega]
  have h2k1 : z ^ (2 * k + 1) = z ^ 2 * z ^ (2 * k - 1) := by
    rw [pow_succ', h2k]; ring
  have hpow3 : z ^ (2 * k + 1) * R_analytic k z =
      z ^ (2 * k) * ((rPoly k).eval z - sqrtDelta k z) / 4 := by
    calc z ^ (2 * k + 1) * R_analytic k z
        = z ^ (2 * k) * (4 * z * R_analytic k z) / 4 := by rw [pow_succ]; ring
      _ = z ^ (2 * k) * ((rPoly k).eval z - sqrtDelta k z) / 4 := by rw [h4zR]
  have hR_sub : z ^ (2 * k + 1) * (R_analytic k z - (C_k k : ℂ) * z ^ (2 * k)) =
      z ^ (2 * k) * ((rPoly k).eval z - sqrtDelta k z) / 4 -
        (C_k k : ℂ) * z ^ (2 * k + 1) * z ^ (2 * k) := by
    rw [mul_sub, hpow3]; ring
  rw [mul_assoc (2 * (k : ℂ) * (C_k k : ℂ)), hR_sub, rPoly_eval, h2k1, h2k]
  field_simp [h2s]
  ring

/-- Exact Taylor coefficients of `L_analytic k`:
`taylorCoeff (L_analytic k) n = letterCount k n`. -/
public theorem taylorCoeff_L_analytic {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    taylorCoeff (L_analytic k) n = (letterCount k n : ℂ) := by
  set M : ℝ := (16 * k + 24 : ℝ)
  have hM : 0 < M := by positivity
  have hboundL : ∀ m : ℕ, ‖(letterCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    rw [Complex.norm_natCast]
    have h := letterCount_le_pow k m
    have hcast : (letterCount k m : ℝ) ≤ ((16 * k + 24 : ℕ) : ℝ) ^ m := by exact_mod_cast h
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hboundR : ∀ m : ℕ, ‖(rCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    rw [Complex.norm_natCast]
    have h1 := le_trans (rCount_le_bCount k m) (bCount_le_pow k m)
    have h2 : (8 * k + 12) ^ m ≤ (16 * k + 24) ^ m := Nat.pow_le_pow_left (by omega) m
    have hcast : (rCount k m : ℝ) ≤ ((16 * k + 24 : ℕ) : ℝ) ^ m := by
      exact_mod_cast le_trans h1 h2
    simpa only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hboundLP : ∀ m : ℕ, ‖(letterPCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    refine le_trans ?_ (hboundL m)
    rw [Complex.norm_natCast, Complex.norm_natCast]
    have := letterPCount_add_absorbing hk m
    exact_mod_cast (show letterPCount k m ≤ letterCount k m by omega)
  have hboundRP : ∀ m : ℕ, ‖(rPCount k m : ℂ)‖ ≤ M ^ m := fun m ↦ by
    refine le_trans ?_ (hboundR m)
    rw [Complex.norm_natCast, Complex.norm_natCast]
    have := rPCount_add_absorbing hk m
    exact_mod_cast (show rPCount k m ≤ rCount k m by omega)
  set FL : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (letterCount k m : ℂ) * z ^ m
  set FR : ℂ → ℂ := fun z ↦ ∑' m : ℕ, (rCount k m : ℂ) * z ^ m
  have hFL_series := hasFPowerSeriesOnBall_tsum_of_bound hM hboundL
  have hFR_series := hasFPowerSeriesOnBall_tsum_of_bound hM hboundR
  have hFR_eq : FR =ᶠ[𝓝 (0 : ℂ)] R_analytic k := by
    have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hη_pos := eta_pos hk
    have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
    have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
    have hR_diff : DifferentiableOn ℂ (R_analytic k) (Metric.ball 0 (eta k)) :=
      (differentiableOn_R_analytic hk hφ0 hφ).mono
        (by
          have := ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ
          rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at this)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη_pos] with z hz
    have hsum := hasSum_taylorCoeff_on_ball hR_diff hz
    simp_rw [taylorCoeff_R_analytic hk] at hsum
    exact hsum.tsum_eq
  have hFL_lin : ∀ z : ℂ, ‖z‖ < (2 * M)⁻¹ →
      FL z = (k : ℂ) * z + z * FL z +
        2 * z * ((FL z - (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k)) *
          (FR z - (C_k k : ℂ) * z ^ (2 * k))) +
        2 * z * (FL z * FR z) := by
    intro z hz
    have hzM : ‖z‖ < M⁻¹ := lt_trans hz (by rw [inv_lt_inv₀ (by positivity) hM]; linarith)
    have hsumL : Summable (fun m : ℕ ↦ (letterCount k m : ℂ) * z ^ m) :=
      (summable_norm_mul_pow_of_bound hM hboundL hzM).of_norm
    have hsumR : Summable (fun m : ℕ ↦ (rCount k m : ℂ) * z ^ m) :=
      (summable_norm_mul_pow_of_bound hM hboundR hzM).of_norm
    have hLP_sum : FL z - (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k) =
        ∑' m : ℕ, (letterPCount k m : ℂ) * z ^ m := by
      have hsing : Summable
          (fun m : ℕ ↦ (if m = 2 * k then (k : ℂ) * (C_k k : ℂ) else 0) * z ^ m) := by
        refine summable_of_ne_finset_zero (s := {2 * k}) fun m hm ↦ ?_
        simp only [Finset.mem_singleton] at hm; simp [hm]
      have htsum_sing :
          ∑' m : ℕ, (if m = 2 * k then (k : ℂ) * (C_k k : ℂ) else 0) * z ^ m =
          (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k) := by
        rw [tsum_eq_single (2 * k)]
        · simp
        · intro m hm; simp [hm]
      rw [← htsum_sing, ← hsumL.tsum_sub hsing]
      refine tsum_congr fun m ↦ ?_
      have h := letterPCount_add_absorbing hk m
      have hcast : (letterPCount k m : ℂ) +
          (if m = 2 * k then (k : ℂ) * (C_k k : ℂ) else 0) = (letterCount k m : ℂ) := by
        split_ifs with hm
        · exact_mod_cast (by simpa [hm] using h)
        · exact_mod_cast (by simpa [hm] using h)
      linear_combination -z ^ m * hcast
    have hRP_sum : FR z - (C_k k : ℂ) * z ^ (2 * k) =
        ∑' m : ℕ, (rPCount k m : ℂ) * z ^ m := by
      have hsing : Summable (fun m : ℕ ↦ (if m = 2 * k then (C_k k : ℂ) else 0) * z ^ m) := by
        refine summable_of_ne_finset_zero (s := {2 * k}) fun m hm ↦ ?_
        simp only [Finset.mem_singleton] at hm; simp [hm]
      have htsum_sing : ∑' m : ℕ, (if m = 2 * k then (C_k k : ℂ) else 0) * z ^ m =
          (C_k k : ℂ) * z ^ (2 * k) := by
        rw [tsum_eq_single (2 * k)]
        · simp
        · intro m hm; simp [hm]
      rw [← htsum_sing, ← hsumR.tsum_sub hsing]
      refine tsum_congr fun m ↦ ?_
      have h := rPCount_add_absorbing hk m
      have hcast : (rPCount k m : ℂ) + (if m = 2 * k then (C_k k : ℂ) else 0) =
          (rCount k m : ℂ) := by
        split_ifs with hm
        · exact_mod_cast (by simpa [hm] using h)
        · exact_mod_cast (by simpa [hm] using h)
      linear_combination -z ^ m * hcast
    have hLP0 : letterPCount k 0 = 0 := by
      have := letterPCount_add_absorbing hk 0; rw [letterCount_zero] at this; omega
    have hRP0 : rPCount k 0 = 0 := by
      have := rPCount_add_absorbing hk 0; rw [rCount_zero] at this; omega
    have hFL_shift : FL z = (k : ℂ) * z +
        ∑' m : ℕ, (letterCount k (m + 2) : ℂ) * z ^ (m + 2) := by
      dsimp only [FL]
      rw [hsumL.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsumL).tsum_eq_zero_add]
      simp only [letterCount_zero, letterCount_one, Nat.cast_zero, zero_mul, zero_add, pow_one]
    have hFL_one : z * FL z = ∑' m : ℕ, (letterCount k (m + 1) : ℂ) * z ^ (m + 2) := by
      dsimp only [FL]
      rw [hsumL.tsum_eq_zero_add]
      simp only [letterCount_zero, Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have h2zPR : 2 * z * ((FL z - (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k)) *
        (FR z - (C_k k : ℂ) * z ^ (2 * k))) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (letterPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [hLP_sum, hRP_sum, mul_assoc,
        mul_tsum_mul_tsum_of_bound hM hboundLP hboundRP (by simp [hLP0]) (by simp [hRP0]) hz,
        ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have h2zLR : 2 * z * (FL z * FR z) =
        ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
          (letterCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2) := by
      rw [mul_assoc, mul_tsum_mul_tsum_of_bound hM hboundL hboundR (by simp [letterCount_zero])
        (by simp [rCount_zero]) hz, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_; ring
    have hsum1 : Summable (fun m : ℕ ↦ (letterCount k (m + 1) : ℂ) * z ^ (m + 2)) :=
      (((summable_nat_add_iff 1).mpr hsumL).mul_left z).congr fun m ↦ by ring
    have hsumPR : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (letterPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundLP hboundRP hz).mul_left 2).congr fun m ↦ by ring
    have hsumLR : Summable (fun m : ℕ ↦
        (2 * ∑ i ∈ Finset.range m, (letterCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) *
          z ^ (m + 2)) :=
      ((summable_cauchy_shift_of_bound hM hboundL hboundR hz).mul_left 2).congr fun m ↦ by ring
    calc FL z = (k : ℂ) * z + ∑' m : ℕ, (letterCount k (m + 2) : ℂ) * z ^ (m + 2) := hFL_shift
      _ = (k : ℂ) * z + ((∑' m : ℕ, (letterCount k (m + 1) : ℂ) * z ^ (m + 2)) +
            ((∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (letterPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) * z ^ (m + 2)) +
              ∑' m : ℕ, (2 * ∑ i ∈ Finset.range m,
                (letterCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) * z ^ (m + 2))) := by
          rw [← hsumPR.tsum_add hsumLR, ← hsum1.tsum_add (hsumPR.add hsumLR)]
          congr 1; refine tsum_congr fun m ↦ ?_
          have hrec : (letterCount k (m + 2) : ℂ) = (letterCount k (m + 1) : ℂ) +
              2 * (∑ i ∈ Finset.range m, (letterPCount k (i + 1) : ℂ) * (rPCount k (m - i) : ℂ)) +
              2 * (∑ i ∈ Finset.range m, (letterCount k (i + 1) : ℂ) * (rCount k (m - i) : ℂ)) := by
            exact_mod_cast letterCount_succ_succ k m
          rw [hrec]; ring
      _ = _ := by rw [← hFL_one, ← h2zPR, ← h2zLR]; ring
  have heq_nhds : FL =ᶠ[𝓝 (0 : ℂ)] L_analytic k := by
    have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
    have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hη_pos := eta_pos hk
    have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
    have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
    have hD0 : (0 : ℂ) ∈ deltaDomain (eta k : ℂ) (radR k / eta k) (Real.pi / 4) :=
      ball_subset_deltaDomain hη_ne hR_gt hφ0 hφ (by
        rw [mem_ball_zero_iff, norm_zero, norm_pos_iff]; exact hη_ne)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (by positivity : 0 < 2 * M)),
      hFR_eq, (isOpen_deltaDomain _ _ _).mem_nhds hD0] with z hz hFRz hzD
    have hsq_ne : sqrtDelta k z ≠ 0 := sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ hzD
    have hlin := hFL_lin z (mem_ball_zero_iff.mp hz)
    rw [hFRz] at hlin
    have h4zR := four_mul_z_mul_R_analytic k z
    rw [rPoly_eval] at h4zR
    have hcoef : sqrtDelta k z * FL z =
        (k : ℂ) * z - 2 * (k : ℂ) * (C_k k : ℂ) * z ^ (2 * k + 1) *
          (R_analytic k z - (C_k k : ℂ) * z ^ (2 * k)) := by
      have hpow : z * z ^ (2 * k) = z ^ (2 * k + 1) := by rw [pow_succ']
      linear_combination hlin + FL z * h4zR -
        2 * (C_k k : ℂ) * (FL z + (k : ℂ) * (R_analytic k z - (C_k k : ℂ) * z ^ (2 * k))) * hpow
    have hL_eq := sqrtDelta_mul_L_analytic hk hsq_ne
    exact mul_left_cancel₀ hsq_ne (hcoef.trans hL_eq.symm)
  have hL_series : HasFPowerSeriesAt (L_analytic k)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (letterCount k m : ℂ)) 0 :=
    hFL_series.hasFPowerSeriesAt.congr heq_nhds
  exact taylorCoeff_eq_of_hasFPowerSeriesAt hL_series n

/-! ### Positivity of `gReal_true k (η_k)` and Repaired Theorems 5 & 6 -/

/-- Uniform bound `C_k * η_k^(2k - 1) ≤ 1 / 2^k` for all `k ≥ 1`. -/
public lemma C_k_mul_eta_pow_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    (C_k k : ℝ) * (eta k) ^ (2 * k - 1) ≤ 1 / (2 : ℝ) ^ k := by
  have hη_pos := eta_pos hk
  have hη_lt := (eta_mem_Ioo hk).2
  have hη_gt := (eta_mem_Ioo hk).1
  have h1 : (C_k k : ℝ) * (eta k) ^ (2 * k) ≤ 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := by
    have hpow : (eta k) ^ (2 * k) ≤ (radR k) ^ (2 * k) :=
      pow_le_pow_left₀ (le_of_lt hη_pos) (le_of_lt hη_lt) _
    have hR2k : (radR k) ^ (2 * k) = ((8 + 8 * (k : ℝ)) ^ k)⁻¹ := by
      rw [pow_mul, radR_sq, inv_pow]
    calc (C_k k : ℝ) * (eta k) ^ (2 * k)
        ≤ (C_k k : ℝ) * (radR k) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (C_k k : ℝ) / (8 + 8 * (k : ℝ)) ^ k := by rw [hR2k, div_eq_mul_inv]
      _ ≤ 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := C_k_div_eight_add_pow_le hk
  have hinv_le : (eta k)⁻¹ ≤ 4 * ((k : ℝ) + 1) := by
    have h2 : (eta k)⁻¹ ≤ (rho k)⁻¹ := inv_anti₀ (rho_pos k) (le_of_lt hη_gt)
    rw [inv_rho] at h2
    have hsq_le : Real.sqrt (8 + 8 * (k : ℝ)) ≤ 2 * ((k : ℝ) + 1) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hmul_eq : (C_k k : ℝ) * (eta k) ^ (2 * k - 1) =
      ((C_k k : ℝ) * (eta k) ^ (2 * k)) * (eta k)⁻¹ := by
    rw [show (eta k) ^ (2 * k) = (eta k) ^ (2 * k - 1) * eta k by
        rw [← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]]
    field_simp [ne_of_gt hη_pos]
  rw [hmul_eq]
  calc ((C_k k : ℝ) * (eta k) ^ (2 * k)) * (eta k)⁻¹
      ≤ (1 / (4 * 2 ^ k * ((k : ℝ) + 1))) * (4 * ((k : ℝ) + 1)) :=
        mul_le_mul h1 hinv_le (inv_nonneg.mpr (le_of_lt hη_pos)) (by positivity)
    _ = 1 / (2 : ℝ) ^ k := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]

/-- Strict lower bound `1 < gReal_true k (eta k)` (hence `0 < gReal_true k (eta k)`) for `k ≥ 1`. -/
public theorem one_lt_gReal_true_eta {k : ℕ} (hk : 1 ≤ k) : 1 < gReal_true k (eta k) := by
  have hη_pos := eta_pos hk
  have hη_q := eta_lt_quarter hk
  have hC1 := C_k_mul_eta_pow_sub_one_le hk
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hC1_le : (C_k k : ℝ) * (eta k) ^ (2 * k - 1) ≤ 1 / 2 := by
    refine le_trans hC1 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hC2_le : (C_k k : ℝ) * (eta k) ^ (2 * k + 1) ≤ 1 / 32 := by
    have hpow : (eta k) ^ (2 * k + 1) = (eta k) ^ (2 * k - 1) * (eta k) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc]
    have hsq : (eta k) ^ 2 ≤ 1 / 16 := by nlinarith
    have hnonneg : 0 ≤ (C_k k : ℝ) * (eta k) ^ (2 * k - 1) := by positivity
    nlinarith
  have hmid : hReal k (eta k) - (C_k k : ℝ) * (eta k) ^ (2 * k + 1) ≤ 1 := by
    rw [hReal_apply]
    have hnonneg : 0 ≤ (C_k k : ℝ) * (eta k) ^ (2 * k + 1) := by positivity
    linarith
  have hC0 : 0 ≤ (C_k k : ℝ) * (eta k) ^ (2 * k - 1) := by positivity
  rw [gReal_true]
  nlinarith

/-- **Repaired Theorem 5 (`thm:asymt_Lk`, `main.tex:781-788`)**:
for every `k ≥ 1`, using the true polynomial `gReal_true k` (see `thm_asymt_Lk_printed_false` below
for the refutation of the literal printed exponent `2k - 1` at `main.tex:760`),
`[z^n] L_k(z) ~ (k * η_k * gReal_true k (η_k)) / (2 * √π * √(ψ_k(η_k))) * n^(-1/2) * η_k^(-n)`. -/
public theorem thm_asymt_Lk {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (letterCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        ((k : ℝ) * eta k * gReal_true k (eta k) /
          (2 * Real.sqrt Real.pi * Real.sqrt (psiReal k (eta k)))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta k ^ n)⁻¹) := by
  have hη_pos := eta_pos hk
  have hη_ne : (eta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη_pos)
  have hR_gt : 1 < radR k / eta k := (one_lt_div hη_pos).mpr (eta_mem_Ioo hk).2
  have hφ0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  set D := deltaDomain (eta k : ℂ) (radR k / eta k) (Real.pi / 4)
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hg_pos : 0 < gReal_true k (eta k) := lt_trans zero_lt_one (one_lt_gReal_true_eta hk)
  set lam : ℂ := ((k : ℂ) * (eta k : ℂ) * (gReal_true k (eta k) : ℂ)) /
    (2 * (Real.sqrt (psiReal k (eta k)) : ℂ))
  have hlam_ne : lam ≠ 0 := by
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg_ne : (gReal_true k (eta k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg_pos)
    have hsq_ne : (Real.sqrt (psiReal k (eta k)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hk_ne hη_ne) hg_ne)
      (mul_ne_zero (by norm_num) hsq_ne)
  have hasymp : (fun z : ℂ ↦ (L_analytic k z - 0) -
        lam * (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)))
      =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ))) := by
    have hη_ball : (eta k : ℂ) ∈ Metric.ball (0 : ℂ) (radR k) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (eta_mem_Ioo hk).2
    have hsqrtPsi_cont : ContinuousAt (sqrtPsi k) (eta k : ℂ) :=
      ((differentiableOn_sqrtPsi hk).differentiableAt
        (Metric.isOpen_ball.mem_nhds hη_ball)).continuousAt
    have hsqrtPsi_val : sqrtPsi k (eta k : ℂ) = (Real.sqrt (psiReal k (eta k)) : ℂ) :=
      sqrtPsi_ofReal_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
    have hsqrtPsi_ne : sqrtPsi k (eta k : ℂ) ≠ 0 := by
      rw [hsqrtPsi_val]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
    -- Factor out `(1 - z / η)^(-1/2)`: the cofactor tends to `0`.
    have hcpow_half_tend : Tendsto (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u : ℂ ↦ u ^ (1 / 2 : ℂ)) 0 :=
        Complex.continuousAt_cpow_const_of_re_pos (Or.inl (le_refl 0)) (by norm_num)
      have hm : Tendsto (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
        have hct : ContinuousAt (fun z : ℂ ↦ 1 - z / (eta k : ℂ)) (eta k : ℂ) := by fun_prop
        simpa [div_self hη_ne] using hct.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        hc.tendsto.comp hm
    have hpart1 : Tendsto (fun z : ℂ ↦
        ((k : ℂ) * z ^ (2 * k) * (C_k k : ℂ) / 2) * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      have hpoly : ContinuousAt (fun z : ℂ ↦ (k : ℂ) * z ^ (2 * k) * (C_k k : ℂ) / 2)
          (eta k : ℂ) := by fun_prop
      simpa using (hpoly.tendsto.mono_left nhdsWithin_le_nhds).mul hcpow_half_tend
    have hpart2 : Tendsto (fun z : ℂ ↦
        (k : ℂ) * z * (gPoly_true k).eval z / (2 * sqrtPsi k z) - lam)
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      have hnum : ContinuousAt (fun z : ℂ ↦ (k : ℂ) * z * (gPoly_true k).eval z) (eta k : ℂ) :=
        ((continuousAt_const.mul continuousAt_id).mul (gPoly_true k).continuous.continuousAt)
      have hden : ContinuousAt (fun z : ℂ ↦ 2 * sqrtPsi k z) (eta k : ℂ) :=
        continuousAt_const.mul hsqrtPsi_cont
      have hdiv : Tendsto (fun z : ℂ ↦ (k : ℂ) * z * (gPoly_true k).eval z / (2 * sqrtPsi k z))
          (𝓝[D] (eta k : ℂ))
          (𝓝 ((k : ℂ) * (eta k : ℂ) * (gPoly_true k).eval (eta k : ℂ) /
            (2 * sqrtPsi k (eta k : ℂ)))) :=
        (hnum.div hden (mul_ne_zero (by norm_num) hsqrtPsi_ne)).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [gPoly_true_eval_ofReal, hsqrtPsi_val] at hdiv
      simpa [lam] using hdiv.sub_const lam
    have htot : Tendsto (fun z : ℂ ↦
        ((k : ℂ) * z ^ (2 * k) * (C_k k : ℂ) / 2) * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) +
        ((k : ℂ) * z * (gPoly_true k).eval z / (2 * sqrtPsi k z) - lam))
        (𝓝[D] (eta k : ℂ)) (𝓝 0) := by
      simpa using hpart1.add hpart2
    have hcpow_ne_on : ∀ z ∈ D, (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
      intro z hzm
      have hz_ne : z ≠ (eta k : ℂ) := ((mem_deltaDomain_iff_arg hη_ne hφ0 hφ).mp hzm).2.1
      have h1z_ne : 1 - z / (eta k : ℂ) ≠ 0 := by
        intro h0; exact hz_ne ((div_eq_one_iff_eq hη_ne).mp (sub_eq_zero.mp h0).symm)
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun ⟨h, _⟩ ↦ h1z_ne h
    have ho : (fun z : ℂ ↦
        (((k : ℂ) * z ^ (2 * k) * (C_k k : ℂ) / 2) * (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) +
          ((k : ℂ) * z * (gPoly_true k).eval z / (2 * sqrtPsi k z) - lam)) *
        (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)))
        =o[𝓝[D] (eta k : ℂ)] (fun z : ℂ ↦ (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ))) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hzm
        have hne : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
          rw [Complex.cpow_neg]
          exact inv_ne_zero (hcpow_ne_on z hzm)
        exact (mul_div_cancel_right₀ _ hne).symm
      · filter_upwards [self_mem_nhdsWithin] with z hzm h0
        have hne : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
          rw [Complex.cpow_neg]
          exact inv_ne_zero (hcpow_ne_on z hzm)
        exact absurd h0 hne
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hzm
    have hcpow_inv : (1 - z / (eta k : ℂ)) ^ (-(1 / 2 : ℂ)) =
        ((1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
    have hcpow_ne : (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := hcpow_ne_on z hzm
    have hpsi_ne : sqrtPsi k z ≠ 0 := by
      have hD := sqrtDelta_ne_zero_of_mem_deltaDomain hk hφ0 hφ hzm
      rw [sqrtDelta_eq_mul] at hD
      exact right_ne_zero_of_mul hD
    rw [sub_zero, L_analytic, sqrtDelta_eq_mul, hcpow_inv]
    set w := (1 - z / (eta k : ℂ)) ^ (1 / 2 : ℂ)
    field_simp [hcpow_ne, hpsi_ne]
    ring
  have hν : ∀ m : ℕ, -(1 / 2 : ℂ) ≠ (m : ℂ) := fun m hm ↦ by
    have hre := congr_arg Complex.re hm
    simp only [neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, Complex.natCast_re] at hre
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have htr := thm_approxNewtonBinomial_add_const_isEquivalent hη_ne hR_gt hφ0 hφ hν hlam_ne 0
    (differentiableOn_L_analytic hk hφ0 hφ) hasymp
  apply isEquivalent_real_of_complex
  refine (htr.congr_left
    (Filter.Eventually.of_forall fun n ↦ taylorCoeff_L_analytic hk n)).congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg : -(-(1 / 2 : ℂ)) = (1 / 2 : ℂ) := by ring
  rw [hneg, gamma_one_half]
  have hpow : (n : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow (le_of_lt hn_pos)]
  rw [hpow]
  simp only [lam]
  push_cast
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hsq : (Real.sqrt (psiReal k (eta k)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hψ_pos))
  field_simp [hpi, hsq]

/-- **Repaired Theorem 6 (unlabeled Theorem at `main.tex:793-802`)**:
for every `k ≥ 1`, using the true polynomial `gReal_true k`,
`[z^n] L_k(z) / (n * [z^n] R_k(z)) ~ 4 * k * η_k² * gReal_true k (η_k) / ψ_k(η_k)`. -/
public theorem thm_asymt_letter_ratio {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (letterCount k n : ℝ) / ((n : ℝ) * (rCount k n : ℝ))) ~[atTop]
      (fun _ : ℕ ↦ 4 * (k : ℝ) * (eta k) ^ 2 * gReal_true k (eta k) / psiReal k (eta k)) := by
  have hden := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul (thm_asymt_Rk hk)
  have hdiv := (thm_asymt_Lk hk).div hden
  refine hdiv.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos := eta_pos hk
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hsq : Real.sqrt (psiReal k (eta k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hψ_pos)
  have hpow : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hpow_ne : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
  have hηn_ne : (eta k ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (ne_of_gt hη_pos))
  have hstep : (n : ℝ) * ((Real.sqrt (psiReal k (eta k)) / (8 * eta k * Real.sqrt Real.pi)) *
      (n : ℝ) ^ (-(3 / 2 : ℝ)) * (eta k ^ n)⁻¹) =
      (Real.sqrt (psiReal k (eta k)) / (8 * eta k * Real.sqrt Real.pi)) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta k ^ n)⁻¹ := by
    rw [← hpow]; ring
  simp only [Pi.div_apply, Pi.mul_apply]
  rw [hstep]
  field_simp [hpi, hsq, hpow_ne, hηn_ne, ne_of_gt hη_pos, ne_of_gt hψ_pos]
  rw [Real.sq_sqrt (le_of_lt hψ_pos)]
  ring

/-! ### Refutations of the Literal Printed `eq:gk` (`main.tex:760`) -/

/-- Exact discrepancy between literal printed `eq:gk` (`main.tex:760`) and the true `g_k`:
`gReal_printed k x - gReal_true k x = C_k² x^(4k - 2) (1 - x²)`. -/
public theorem gReal_printed_sub_true {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    gReal_printed k x - gReal_true k x =
      (C_k k : ℝ) ^ 2 * x ^ (4 * k - 2) * (1 - x ^ 2) := by
  rw [gReal_printed, gReal_true]
  have hpow1 : x ^ (2 * k - 1) * x ^ (2 * k - 1) = x ^ (4 * k - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : x ^ (2 * k - 1) * x ^ (2 * k + 1) = x ^ (4 * k - 2) * x ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  linear_combination (C_k k : ℝ) ^ 2 * hpow1 - (C_k k : ℝ) ^ 2 * hpow2

/-- For every `k ≥ 1`, the printed formula `eq:gk` (`main.tex:760`) strictly overestimates
`gReal_true k (eta k)`. -/
public theorem gReal_printed_ne_true {k : ℕ} (hk : 1 ≤ k) :
    gReal_printed k (eta k) ≠ gReal_true k (eta k) := by
  have hdiff := gReal_printed_sub_true hk (eta k)
  have hC : 0 < (C_k k : ℝ) := Nat.cast_pos.mpr (C_k_pos hk)
  have hη_pos := eta_pos hk
  have hη_lt := eta_lt_quarter hk
  have h1sub : 0 < 1 - (eta k) ^ 2 := by nlinarith
  have hpos : 0 < (C_k k : ℝ) ^ 2 * (eta k) ^ (4 * k - 2) * (1 - (eta k) ^ 2) := by positivity
  linarith

/-- **Refutation of literal printed Theorem 5 (`thm:asymt_Lk`, `main.tex:781`)**:
for every `k ≥ 1`, substituting the literal printed `g_k` from `eq:gk` (`main.tex:760`) makes the
stated asymptotic equivalence for `[z^n] L_k(z)` false. -/
public theorem thm_asymt_Lk_printed_false {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((fun n : ℕ ↦ (letterCount k n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        ((k : ℝ) * eta k * gReal_printed k (eta k) /
          (2 * Real.sqrt Real.pi * Real.sqrt (psiReal k (eta k)))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta k ^ n)⁻¹)) := by
  intro hprinted
  have hrel := (thm_asymt_Lk hk).symm.trans hprinted
  have hlim := hrel.tendsto_div_nhds_zero
  have hη_pos := eta_pos hk
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hg_pos : 0 < gReal_true k (eta k) := lt_trans zero_lt_one (one_lt_gReal_true_eta hk)
  have hgp_pos : 0 < gReal_printed k (eta k) := by
    have hdiff := gReal_printed_sub_true hk (eta k)
    have hC : 0 < (C_k k : ℝ) := Nat.cast_pos.mpr (C_k_pos hk)
    have h1sub : 0 < 1 - (eta k) ^ 2 := by nlinarith [eta_lt_quarter hk]
    have : 0 < (C_k k : ℝ) ^ 2 * (eta k) ^ (4 * k - 2) * (1 - (eta k) ^ 2) := by positivity
    linarith
  have hconst : Tendsto (fun _ : ℕ ↦
      (gReal_true k (eta k) - gReal_printed k (eta k)) / gReal_printed k (eta k))
      atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_ne : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have hηn_ne : (eta k ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (ne_of_gt hη_pos))
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hsq : Real.sqrt (psiReal k (eta k)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hψ_pos)
    simp only [Pi.sub_apply]
    field_simp [hpow_ne, hηn_ne, hk_ne, ne_of_gt hη_pos, hpi, hsq, ne_of_gt hgp_pos]
  have heq0 : (gReal_true k (eta k) - gReal_printed k (eta k)) / gReal_printed k (eta k) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  exact gReal_printed_ne_true hk
    (sub_eq_zero.mp ((div_eq_zero_iff.mp heq0).resolve_right (ne_of_gt hgp_pos))).symm

/-- **Refutation of literal printed Theorem 6 (`main.tex:793-802`)**:
for every `k ≥ 1`, substituting the literal printed `g_k` from `eq:gk` (`main.tex:760`) makes the
stated asymptotic letter-ratio equivalence false. -/
public theorem thm_asymt_letter_ratio_printed_false {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((fun n : ℕ ↦ (letterCount k n : ℝ) / ((n : ℝ) * (rCount k n : ℝ))) ~[atTop]
      (fun _ : ℕ ↦ 4 * (k : ℝ) * (eta k) ^ 2 * gReal_printed k (eta k) / psiReal k (eta k))) := by
  intro hprinted
  have hrel := (thm_asymt_letter_ratio hk).symm.trans hprinted
  have hlim := hrel.tendsto_div_nhds_zero
  have hη_pos := eta_pos hk
  have hψ_pos : 0 < psiReal k (eta k) := psiReal_pos_on_Icc hk ⟨le_of_lt hη_pos, le_refl _⟩
  have hgp_pos : 0 < gReal_printed k (eta k) := by
    have hdiff := gReal_printed_sub_true hk (eta k)
    have hC : 0 < (C_k k : ℝ) := Nat.cast_pos.mpr (C_k_pos hk)
    have h1sub : 0 < 1 - (eta k) ^ 2 := by nlinarith [eta_lt_quarter hk]
    have : 0 < (C_k k : ℝ) ^ 2 * (eta k) ^ (4 * k - 2) * (1 - (eta k) ^ 2) := by positivity
    linarith [one_lt_gReal_true_eta hk]
  have heq0 : (4 * (k : ℝ) * (eta k) ^ 2 * gReal_true k (eta k) / psiReal k (eta k) -
        4 * (k : ℝ) * (eta k) ^ 2 * gReal_printed k (eta k) / psiReal k (eta k)) /
      (4 * (k : ℝ) * (eta k) ^ 2 * gReal_printed k (eta k) / psiReal k (eta k)) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [Pi.sub_apply] using hlim)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (gReal_true k (eta k) - gReal_printed k (eta k)) / gReal_printed k (eta k) = 0 := by
    rw [← heq0]
    field_simp [hk_ne, ne_of_gt hη_pos, ne_of_gt hψ_pos, ne_of_gt hgp_pos]
  exact gReal_printed_ne_true hk
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hrat).resolve_right (ne_of_gt hgp_pos))).symm

/-- Non-vacuity ground witness (`k = 2`) for the refutation of literal printed `eq:gk`. -/
public theorem thm_asymt_Lk_printed_false_two :
    gReal_printed 2 (eta 2) ≠ gReal_true 2 (eta 2) ∧
    ¬ ((fun n : ℕ ↦ (letterCount 2 n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        ((2 : ℝ) * eta 2 * gReal_printed 2 (eta 2) /
          (2 * Real.sqrt Real.pi * Real.sqrt (psiReal 2 (eta 2)))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * (eta 2 ^ n)⁻¹)) :=
  ⟨gReal_printed_ne_true (by norm_num), thm_asymt_Lk_printed_false (by norm_num)⟩

/-! ### Lemma 7 (`lemma:asymptCk`) and Theorem 8 (`thm:UmEmeio`) -/

/-- `eta k → 0` as `k → ∞`. -/
public theorem tendsto_eta_zero : Tendsto eta atTop (𝓝 0) := by
  have hrad : Tendsto radR atTop (𝓝 0) := by
    have hinf : Tendsto (fun k : ℕ ↦ Real.sqrt (8 + 8 * (k : ℝ))) atTop atTop := by
      have hlin : Tendsto (fun k : ℕ ↦ 8 + 8 * (k : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop 8
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))
      exact Real.tendsto_sqrt_atTop.comp hlin
    refine (tendsto_inv_atTop_zero.comp hinf).congr fun k ↦ ?_
    simp only [Function.comp_apply, ← inv_radR, inv_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrad ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact le_of_lt (eta_pos hk)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact le_of_lt (eta_mem_Ioo hk).2

/-- **Lemma 7 (`lemma:asymptCk`, `main.tex:879-884`)**:
for all `t, s : ℝ`, `lim_{k → ∞} C_k * k^t * η_k^(2k + s) = 0`. -/
public theorem lemma_asymptCk (t s : ℝ) :
    Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (k : ℝ) ^ t * (eta k) ^ (2 * (k : ℝ) + s))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun k : ℕ ↦
      ((4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2)) * ((k : ℝ) ^ (t + |s| / 2) / (2 : ℝ) ^ k))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ x ^ (t + |s| / 2) * Real.exp (-Real.log 2 * x))
        atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (t + |s| / 2) (Real.log 2)
        (Real.log_pos (by norm_num))
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (t + |s| / 2) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      refine (hbase.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp only [Function.comp_apply]
      rw [div_eq_mul_inv]
      congr 1
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simpa using hnat.const_mul ((4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hη_pos := eta_pos hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hη_pos := eta_pos hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (eta k) ^ (2 * (k : ℝ) + s) = (eta k) ^ (2 * k) * (eta k) ^ s := by
      rw [Real.rpow_add hη_pos]
      congr 1
      rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    have hC2k : (C_k k : ℝ) * (eta k) ^ (2 * k) ≤ 1 / (2 : ℝ) ^ k := by
      have hpow : (eta k) ^ (2 * k) ≤ (radR k) ^ (2 * k) :=
        pow_le_pow_left₀ (le_of_lt hη_pos) (le_of_lt (eta_mem_Ioo hk).2) _
      have hR2k : (radR k) ^ (2 * k) = ((8 + 8 * (k : ℝ)) ^ k)⁻¹ := by
        rw [pow_mul, radR_sq, inv_pow]
      calc (C_k k : ℝ) * (eta k) ^ (2 * k)
          ≤ (C_k k : ℝ) * (radR k) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = (C_k k : ℝ) / (8 + 8 * (k : ℝ)) ^ k := by rw [hR2k, div_eq_mul_inv]
        _ ≤ 1 / (4 * 2 ^ k * ((k : ℝ) + 1)) := C_k_div_eight_add_pow_le hk
        _ ≤ 1 / (2 : ℝ) ^ k := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    -- Upper bound `(eta k)^s ≤ (4 * √(2k))^|s|` since `1 / (4 * √(2k)) ≤ rho k < eta k < 1`.
    have hη_lo : (4 * Real.sqrt (2 * (k : ℝ)))⁻¹ ≤ eta k := by
      refine le_trans ?_ (le_of_lt (eta_mem_Ioo hk).1)
      rw [← inv_inv (rho k), inv_rho]
      refine inv_anti₀ (by positivity) ?_
      have h8 : 8 + 8 * (k : ℝ) ≤ 16 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hsq : Real.sqrt (8 + 8 * (k : ℝ)) ≤ 2 * Real.sqrt (2 * (k : ℝ)) * Real.sqrt 2 := by
        calc Real.sqrt (8 + 8 * (k : ℝ)) ≤ Real.sqrt (16 * (k : ℝ)) := Real.sqrt_le_sqrt h8
          _ = Real.sqrt (4 ^ 2 * (k : ℝ)) := by norm_num
          _ = 4 * Real.sqrt (k : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          _ = 2 * Real.sqrt (2 * (k : ℝ)) * Real.sqrt 2 := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
              linear_combination 2 * Real.sqrt (k : ℝ) * h2.symm
      have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1_le : 1 ≤ Real.sqrt (2 * (k : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      nlinarith [Real.sqrt_nonneg (2 * (k : ℝ))]
    have hη_s_le : (eta k) ^ s ≤ (4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2) * (k : ℝ) ^ (|s| / 2) := by
      have h1 : (eta k) ^ s ≤ (eta k) ^ (-|s|) :=
        Real.rpow_le_rpow_of_exponent_ge hη_pos
          (le_of_lt (lt_trans (eta_lt_quarter hk) (by norm_num))) (neg_abs_le s)
      have h2 : (eta k) ^ (-|s|) = ((eta k)⁻¹) ^ |s| := by
        rw [Real.rpow_neg (le_of_lt hη_pos), Real.inv_rpow (le_of_lt hη_pos)]
      have hinv : (eta k)⁻¹ ≤ 4 * Real.sqrt (2 * (k : ℝ)) := by
        have := inv_anti₀ (by positivity) hη_lo
        rwa [inv_inv] at this
      have h3 : ((eta k)⁻¹) ^ |s| ≤ (4 * Real.sqrt (2 * (k : ℝ))) ^ |s| :=
        Real.rpow_le_rpow (by positivity) hinv (abs_nonneg s)
      have h4 : (4 * Real.sqrt (2 * (k : ℝ))) ^ |s| =
          (4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2) * (k : ℝ) ^ (|s| / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * |s| = |s| / 2 by ring,
          Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      exact le_trans h1 (by rw [h2, ← h4]; exact h3)
    rw [hsplit]
    calc (C_k k : ℝ) * (k : ℝ) ^ t * ((eta k) ^ (2 * k) * (eta k) ^ s)
        = ((C_k k : ℝ) * (eta k) ^ (2 * k)) * ((k : ℝ) ^ t * (eta k) ^ s) := by ring
      _ ≤ (1 / (2 : ℝ) ^ k) *
            ((k : ℝ) ^ t * ((4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2) * (k : ℝ) ^ (|s| / 2))) := by
          gcongr
      _ = ((4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2)) *
            (((k : ℝ) ^ t * (k : ℝ) ^ (|s| / 2)) / (2 : ℝ) ^ k) := by ring
      _ = ((4 : ℝ) ^ |s| * (2 : ℝ) ^ (|s| / 2)) * ((k : ℝ) ^ (t + |s| / 2) / (2 : ℝ) ^ k) := by
          rw [← Real.rpow_add hk_pos]

/-- `lim_{k → ∞} gReal_true k (eta k) = 2` (`main.tex:888`). -/
public theorem tendsto_gReal_true_eta :
    Tendsto (fun k : ℕ ↦ gReal_true k (eta k)) atTop (𝓝 2) := by
  have h1 : Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (eta k) ^ (2 * k - 1)) atTop (𝓝 0) := by
    have hl := lemma_asymptCk 0 (-1)
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hη_pos := eta_pos hk
    rw [Real.rpow_zero, mul_one,
      show 2 * (k : ℝ) + (-1 : ℝ) = ((2 * k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_natCast]
  have h2 : Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (eta k) ^ (2 * k + 1)) atTop (𝓝 0) := by
    have hl := lemma_asymptCk 0 1
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_zero, mul_one,
      show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
  have hmid : Tendsto (fun k : ℕ ↦ hReal k (eta k) - (C_k k : ℝ) * (eta k) ^ (2 * k + 1))
      atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_eta_zero).sub (h2.const_mul 2)
    simp only [sub_zero, mul_zero] at h
    refine h.congr fun k ↦ ?_
    rw [hReal_apply]; ring
  have hsub := tendsto_const_nhds (x := (2 : ℝ)) |>.sub (h1.mul hmid)
  simpa [gReal_true] using hsub

/-- Explicit formula for `psiReal k (eta k) = -η_k * Δ_k'(η_k)` (`eq:psik`, `main.tex:643`). -/
private lemma psiReal_eta_formula {k : ℕ} (hk : 1 ≤ k) :
    psiReal k (eta k) =
      2 * eta k + 2 * (7 + 8 * (k : ℝ)) * (eta k) ^ 2 -
      4 * ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k + 1) * hReal k (eta k) +
      4 * (C_k k : ℝ) * (eta k) ^ (2 * k + 2) *
        (1 + ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k)) := by
  have h1 := psiPoly_eval_eta hk
  rw [psiPoly_eval_ofReal hk (eta k)] at h1
  have hd := derivative_deltaPoly_eval k (eta k : ℂ)
  rw [hd, hPoly_eval] at h1
  have hre := congr_arg Complex.re h1
  have hcast_rhs :
      -(eta k : ℂ) * ((-2 - 2 * (7 + 8 * (k : ℂ)) * (eta k : ℂ)) +
        4 * (C_k k : ℂ) * (((2 * k + 1 : ℕ) : ℂ) * (eta k : ℂ) ^ (2 * k) *
          (1 - (eta k : ℂ) - (C_k k : ℂ) * (eta k : ℂ) ^ (2 * k + 1)) +
          (eta k : ℂ) ^ (2 * k + 1) *
            (-1 - (C_k k : ℂ) * (((2 * k + 1 : ℕ) : ℂ) * (eta k : ℂ) ^ (2 * k))))) =
      ((2 * eta k + 2 * (7 + 8 * (k : ℝ)) * (eta k) ^ 2 -
        4 * ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k + 1) * hReal k (eta k) +
        4 * (C_k k : ℝ) * (eta k) ^ (2 * k + 2) *
          (1 + ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k)) : ℝ) : ℂ) := by
    rw [hReal_apply]
    push_cast
    have hp1 : (eta k : ℂ) * (eta k : ℂ) ^ (2 * k) = (eta k : ℂ) ^ (2 * k + 1) :=
      (pow_succ' (eta k : ℂ) (2 * k)).symm
    have hp2 : (eta k : ℂ) * (eta k : ℂ) ^ (2 * k + 1) = (eta k : ℂ) ^ (2 * k + 2) :=
      (pow_succ' (eta k : ℂ) (2 * k + 1)).symm
    linear_combination -4 * (C_k k : ℂ) * ((2 * k + 1 : ℕ) : ℂ) *
      (1 - (eta k : ℂ) - (C_k k : ℂ) * (eta k : ℂ) ^ (2 * k + 1)) * hp1 +
      4 * (C_k k : ℂ) * (1 + ((2 * k + 1 : ℕ) : ℂ) * (C_k k : ℂ) * (eta k : ℂ) ^ (2 * k)) * hp2
  rw [hcast_rhs, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- `lim_{k → ∞} ψ_k(η_k) = 2` (`main.tex:889`). -/
public theorem tendsto_psiReal_eta :
    Tendsto (fun k : ℕ ↦ psiReal k (eta k)) atTop (𝓝 2) := by
  have h1 : Tendsto (fun k : ℕ ↦ 2 * eta k + 2 * (7 + 8 * (k : ℝ)) * (eta k) ^ 2) atTop (𝓝 2) := by
    have h := (tendsto_eta_zero.const_mul 2).add
      (((tendsto_eta_zero.pow 2).const_mul 14).add (tendsto_mul_eta_sq.const_mul 16))
    have hval : 2 * (0 : ℝ) + (14 * (0 : ℝ) ^ 2 + 16 * (1 / 8)) = 2 := by norm_num
    rw [hval] at h
    refine h.congr fun k ↦ by ring
  have hC1 : Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (eta k) ^ (2 * k + 1)) atTop (𝓝 0) := by
    refine (lemma_asymptCk 0 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_zero, mul_one,
      show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hkC1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k + 1)) atTop (𝓝 0) := by
    refine (lemma_asymptCk 1 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_one,
      show 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    ring
  have hC2 : Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (eta k) ^ (2 * k + 2)) atTop (𝓝 0) := by
    refine (lemma_asymptCk 0 2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_zero, mul_one,
      show 2 * (k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hkC0 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k)) atTop (𝓝 0) := by
    refine (lemma_asymptCk 1 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_one, add_zero,
      show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    ring
  have hC0 : Tendsto (fun k : ℕ ↦ (C_k k : ℝ) * (eta k) ^ (2 * k)) atTop (𝓝 0) := by
    refine (lemma_asymptCk 0 0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.rpow_zero, mul_one, add_zero,
      show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hh : Tendsto (fun k : ℕ ↦ hReal k (eta k)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_eta_zero).sub hC1
    simp only [sub_zero] at h
    exact h.congr fun k ↦ (hReal_apply k (eta k)).symm
  have hterm3 : Tendsto (fun k : ℕ ↦
      4 * ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k + 1) * hReal k (eta k))
      atTop (𝓝 0) := by
    have h := (((hkC1.const_mul 8).add (hC1.const_mul 4)).mul hh)
    simp only [mul_zero, add_zero, zero_mul] at h
    refine h.congr fun k ↦ by push_cast; ring
  have hterm4 : Tendsto (fun k : ℕ ↦
      4 * (C_k k : ℝ) * (eta k) ^ (2 * k + 2) *
        (1 + ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k)))
      atTop (𝓝 0) := by
    have hfac : Tendsto (fun k : ℕ ↦
        1 + ((2 * k + 1 : ℕ) : ℝ) * (C_k k : ℝ) * (eta k) ^ (2 * k)) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add ((hkC0.const_mul 2).add hC0)
      simp only [mul_zero, add_zero] at h
      refine h.congr fun k ↦ by push_cast; ring
    have h := (hC2.const_mul 4).mul hfac
    simp only [mul_zero, zero_mul] at h
    refine h.congr fun k ↦ by ring
  have htot := (h1.sub hterm3).add hterm4
  simp only [sub_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (psiReal_eta_formula hk).symm

/-- **Theorem 8 (`thm:UmEmeio`, `main.tex:899-902`)**:
in regular expressions without `Σ*` in unions, the asymptotic ratio of letters
`4 * k * η_k² * g_k(η_k) / ψ_k(η_k)` tends to `1 / 2` as `k → ∞`. -/
public theorem thm_UmEmeio :
    Tendsto (fun k : ℕ ↦
      4 * (k : ℝ) * (eta k) ^ 2 * gReal_true k (eta k) / psiReal k (eta k))
      atTop (𝓝 (1 / 2)) := by
  have hnum : Tendsto (fun k : ℕ ↦ 4 * (k : ℝ) * (eta k) ^ 2 * gReal_true k (eta k))
      atTop (𝓝 1) := by
    have h := (tendsto_mul_eta_sq.const_mul 4).mul tendsto_gReal_true_eta
    have hval : 4 * (1 / 8 : ℝ) * 2 = 1 := by norm_num
    rw [hval] at h
    refine h.congr fun k ↦ by ring
  have hdiv : Tendsto
      (fun k : ℕ ↦ 4 * (k : ℝ) * (eta k) ^ 2 * gReal_true k (eta k) / psiReal k (eta k))
      atTop (𝓝 (1 / 2)) :=
    hnum.div tendsto_psiReal_eta (by norm_num : (2 : ℝ) ≠ 0)
  exact hdiv

end Papers.arxiv_2103_13175
