module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2106_08119.IntegralBounds

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Benchmark Gaussian-Power Integral Estimates (``)

This module formalizes Lemma 5.3 (``) under standard Lean axioms from Section 5
(`Estimating integrals`) of Alexander Barvinok and Mark Rudelson, *When a system of real quadratic
equations has a solution*, `arXiv:2106.08119v2` (`main.tex`).

Specifically, for the benchmark radial Gaussian-power integral
`J_m = ∫ τ in Ioi 0, τ ^ (m - 1) * exp (-τ ^ 2 / 4)`:
1. Exact Gamma evaluation `J_m = 2 ^ (m - 1) * Gamma (m / 2)`.
2. Stirling lower bound (`` Part 1):
   `m ^ (m / 2) * √(π / m) * (2 / e) ^ (m / 2) ≤ J_m`.
3. Tail upper bound (`` Part 2) via Gaussian Mills ratio:
   `∫ τ in Ioi (5 * √m), τ ^ (m - 1) * exp (-τ ^ 2 / 4) ≤
     √(2 * π / (m - 1)) * 2 ^ m * m ^ (m / 2) * exp (-25 * (m - 1) / 8)`.
4. Initial-interval lower bound on `(0, 5 * √m]` by subtracting the tail bound from `J_m`, plus
   a non-degenerate matrix witness simultaneously satisfying all spectral and moment bounds of
   Lemmas 5.1 and 5.2.

## Main declarations

- `Papers.arxiv_2106_08119.integrableOn_pow_mul_exp_neg_sq_div_four`: integrability of
  `τ ↦ τ ^ (m - 1) * exp (-τ ^ 2 / 4)` on `(0, ∞)`.
- `Papers.arxiv_2106_08119.integral_Ioi_pow_mul_exp_neg_sq_div_four`: exact Gamma identity.
- `Papers.arxiv_2106_08119.stirling_le_integral_Ioi_pow_mul_exp_neg_sq_div_four`: Stirling lower
  bound (``, Part 1).
- `Papers.arxiv_2106_08119.integral_Ioi_tail_pow_mul_exp_neg_sq_div_four_le`: tail upper bound
  (``, Part 2).
- `Papers.arxiv_2106_08119.le_integral_Ioc_pow_mul_exp_neg_sq_div_four`: initial-interval lower
  bound on `(0, 5 * √m]`.
- `Papers.arxiv_2106_08119.exists_tame_symm_matrix_of_two_le`: joint non-vacuity witness for the
  Section 5 spectral and moment conditions.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`, ``):
- `` (L915–957): `integral_Ioi_pow_mul_exp_neg_sq_div_four`,
  `stirling_le_integral_Ioi_pow_mul_exp_neg_sq_div_four`,
  `integral_Ioi_tail_pow_mul_exp_neg_sq_div_four_le`,
  `le_integral_Ioc_pow_mul_exp_neg_sq_div_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Benchmark Gaussian-power integral identity, Stirling lower bound, and tail upper bound -/

section BenchmarkIntegral

/-- For every `m : ℕ`, `τ ↦ τ ^ (m - 1) * exp (-τ ^ 2 / 4)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_sq_div_four (m : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) (Ioi (0 : ℝ)) volume := by
  have hs : (-1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 4) hs).congr_fun
    (fun τ _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_natCast]
  exact congrArg (τ ^ (m - 1) * ·) (congrArg Real.exp (by ring))

/-- Exact Gamma evaluation
`∫ τ in Ioi 0, τ ^ (m - 1) * exp (-τ ^ 2 / 4) = 2 ^ (m - 1) * Gamma (m / 2)` for `1 ≤ m`. -/
theorem integral_Ioi_pow_mul_exp_neg_sq_div_four {m : ℕ} (hm : 1 ≤ m) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) =
      (2 : ℝ) ^ (m - 1) * Real.Gamma ((m : ℝ) / 2) := by
  have hq : (-1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
  have hcongr : ∫ τ in Ioi (0 : ℝ), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) =
      ∫ τ in Ioi (0 : ℝ), τ ^ ((m - 1 : ℕ) : ℝ) * Real.exp (-(1 / 4 : ℝ) * τ ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      rw [Real.rpow_natCast, Real.rpow_two]
      exact congrArg (τ ^ (m - 1) * ·) (congrArg Real.exp (by ring))
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos hq (by positivity)]
  have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hm1]; congr 1
  have hbase : (1 / 4 : ℝ) ^ (-(m : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ ((-2 : ℤ) : ℝ) by rw [Real.rpow_intCast]; norm_num,
      ← Real.rpow_mul zero_le_two,
      show ((-2 : ℤ) : ℝ) * (-(m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hbase]; conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  ring

/-- Stirling lower bound
`m ^ (m / 2) * √(π / m) * (2 / exp 1) ^ (m / 2) ≤ ∫ τ in Ioi 0, τ ^ (m - 1) * exp (-τ ^ 2 / 4)`
for `1 ≤ m`. -/
theorem stirling_le_integral_Ioi_pow_mul_exp_neg_sq_div_four {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.pi / (m : ℝ)) *
        (2 / Real.exp 1) ^ ((m : ℝ) / 2) ≤
      ∫ τ in Ioi (0 : ℝ), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [integral_Ioi_pow_mul_exp_neg_sq_div_four hm]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.sqrt_two_pi_mul_rpow_le_Gamma (by positivity : (0 : ℝ) < (m : ℝ) / 2)) (by positivity))
  have hA : Real.sqrt (Real.pi / (m : ℝ)) = Real.sqrt Real.pi / (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow (m : ℝ)]
  have hB : (2 / Real.exp 1) ^ ((m : ℝ) / 2) =
      (2 : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-((m : ℝ) / 2)) := by
    rw [Real.div_rpow zero_le_two (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_neg,
      div_eq_mul_inv]
  have hC : Real.sqrt (2 * Real.pi) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow 2]
  have hD : ((m : ℝ) / 2) ^ ((m : ℝ) / 2 - 1 / 2) = ((m : ℝ) ^ ((m : ℝ) / 2) /
      (m : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 - (m : ℝ) / 2) := by
    rw [Real.div_rpow hm_pos.le zero_le_two, Real.rpow_sub hm_pos, div_eq_mul_inv _ ((2 : ℝ) ^ _),
      ← Real.rpow_neg zero_le_two]
    congr 2; ring
  have h2 : (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 - (m : ℝ) / 2) =
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hm, Nat.cast_one, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1; ring
  rw [hA, hB, hC, hD]
  calc (m : ℝ) ^ ((m : ℝ) / 2) * (Real.sqrt Real.pi / (m : ℝ) ^ (1 / 2 : ℝ)) *
        ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-((m : ℝ) / 2)))
    _ = ((2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 - (m : ℝ) / 2)) *
          ((m : ℝ) ^ ((m : ℝ) / 2) * (Real.sqrt Real.pi / (m : ℝ) ^ (1 / 2 : ℝ)) *
            Real.exp (-((m : ℝ) / 2))) := by rw [h2]; ring
    _ = _ := by ring

/-- Benchmark tail upper bound
`∫ τ in Ioi (5 * √m), τ ^ (m - 1) * exp (-τ ^ 2 / 4) ≤
√(2 * π / (m - 1)) * 2 ^ m * m ^ (m / 2) * exp (-25 * (m - 1) / 8)` for `2 ≤ m`. -/
theorem integral_Ioi_tail_pow_mul_exp_neg_sq_div_four_le {m : ℕ} (hm : 2 ≤ m) :
    ∫ τ in Ioi (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) ≤
      Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) * (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) / 2) *
        Real.exp (-25 * ((m : ℝ) - 1) / 8) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sub_pos : 0 < (m : ℝ) - 1 := by linarith
  set c : ℝ := 2 * Real.sqrt (m : ℝ)
  have hc_pos : 0 < c := by positivity
  have hcov1 : ∫ τ in Ioi (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) =
      (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) / 2) *
        ∫ s in Ioi (5 / 2 : ℝ), s ^ (m - 1) * Real.exp (-(m : ℝ) * s ^ 2) := by
    rw [show 5 * Real.sqrt (m : ℝ) = c * (5 / 2 : ℝ) by dsimp only [c]; ring,
      ← integral_comp_mul_left_Ioi' (fun τ : ℝ ↦ τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4))
        (5 / 2 : ℝ) hc_pos, smul_eq_mul]
    have hfun : (fun s : ℝ ↦ (c * s) ^ (m - 1) * Real.exp (-(c * s) ^ 2 / 4)) =
        fun s : ℝ ↦ c ^ (m - 1) * (s ^ (m - 1) * Real.exp (-(m : ℝ) * s ^ 2)) := funext fun s ↦ by
      have hexp_eq : -(c * s) ^ 2 / 4 = -(m : ℝ) * s ^ 2 := by
        dsimp only [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [mul_pow, hexp_eq, mul_assoc]
    rw [hfun, integral_const_mul, ← mul_assoc]
    congr 1; rw [← pow_succ', Nat.sub_add_cancel hm1]; dsimp only [c]
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hm_pos.le, show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring]
  have hs_gt : (-1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) * Real.exp (-(m : ℝ) * s ^ 2))
      (Ioi (5 / 2 : ℝ)) volume :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq hm_pos hs_gt).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 5 / 2))).congr_fun
      (fun s _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ Real.exp (-((m : ℝ) - 1) * s ^ 2 / 2))
      (Ioi (5 / 2 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq (b := ((m : ℝ) - 1) / 2) (by positivity)).integrableOn
      (s := Ioi (5 / 2 : ℝ))).congr_fun
      (fun s _ ↦ congrArg Real.exp (by ring)) measurableSet_Ioi
  have hmono : ∫ s in Ioi (5 / 2 : ℝ), s ^ (m - 1) * Real.exp (-(m : ℝ) * s ^ 2) ≤
      ∫ s in Ioi (5 / 2 : ℝ), Real.exp (-((m : ℝ) - 1) * s ^ 2 / 2) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
    rw [← Real.rpow_natCast, Nat.cast_sub hm1, Nat.cast_one, Real.rpow_def_of_pos hs_pos, mul_comm,
      ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log s ≤ s ^ 2 / 2 := by
      nlinarith [Real.log_le_sub_one_of_pos hs_pos, sq_nonneg (s - 1)]
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le hm_sub_pos.le
    nlinarith [sq_nonneg s]
  set k : ℝ := Real.sqrt ((m : ℝ) - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hm_sub_pos
  have hgauss : ∫ s in Ioi (5 / 2 : ℝ), Real.exp (-((m : ℝ) - 1) * s ^ 2 / 2) ≤
      Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) * Real.exp (-25 * ((m : ℝ) - 1) / 8) := by
    have hfun : (fun s : ℝ ↦ Real.exp (-((m : ℝ) - 1) * s ^ 2 / 2)) =
        fun s : ℝ ↦ Real.exp (-(k * s) ^ 2 / 2) := funext fun s ↦ by
      refine congrArg Real.exp ?_; dsimp only [k]; rw [mul_pow, Real.sq_sqrt hm_sub_pos.le]; ring
    rw [hfun, integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (5 / 2 : ℝ) hk_pos,
      smul_eq_mul]
    have hQ : ∫ u in Ioi (k * (5 / 2 : ℝ)), Real.exp (-u ^ 2 / 2) =
        Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianQ (k * (5 / 2 : ℝ)) := by
      rw [ProbabilityTheory.gaussianQ_def, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    have hchern : ProbabilityTheory.gaussianQ (k * (5 / 2 : ℝ)) ≤
        Real.exp (-25 * ((m : ℝ) - 1) / 8) := by
      have hc := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
        (by positivity : 0 ≤ k * (5 / 2 : ℝ))
      have hexp_eq : -(k * (5 / 2 : ℝ)) ^ 2 / 2 = -25 * ((m : ℝ) - 1) / 8 := by
        dsimp only [k]; rw [mul_pow, Real.sq_sqrt hm_sub_pos.le]; ring
      rw [hexp_eq] at hc; linarith [Real.exp_pos (-25 * ((m : ℝ) - 1) / 8)]
    rw [hQ, ← mul_assoc, show k⁻¹ * Real.sqrt (2 * Real.pi) =
      Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) by
        dsimp only [k]; rw [Real.sqrt_div (by positivity), inv_mul_eq_div]]
    exact mul_le_mul_of_nonneg_left hchern (by positivity)
  rw [hcov1]
  exact (mul_le_mul_of_nonneg_left (hmono.trans hgauss) (by positivity)).trans_eq (by ring)

/-- Initial-interval benchmark lower bound on `(0, 5 * √m]` obtained by subtracting the
`(5 * √m, ∞)` tail bound from the `(0, ∞)` Stirling lower bound for `2 ≤ m`. -/
theorem le_integral_Ioc_pow_mul_exp_neg_sq_div_four {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ ((m : ℝ) / 2) * Real.sqrt (Real.pi / (m : ℝ)) * (2 / Real.exp 1) ^ ((m : ℝ) / 2) -
        Real.sqrt (2 * Real.pi / ((m : ℝ) - 1)) * (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) / 2) *
          Real.exp (-25 * ((m : ℝ) - 1) / 8) ≤
      ∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
  have hint := integrableOn_pow_mul_exp_neg_sq_div_four m
  have hsplit : ∫ τ in Ioi (0 : ℝ), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) =
      (∫ τ in Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) +
        ∫ τ in Ioi (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt (m : ℝ))]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by positivity)))
  linarith [stirling_le_integral_Ioi_pow_mul_exp_neg_sq_div_four (by omega : 1 ≤ m),
    integral_Ioi_tail_pow_mul_exp_neg_sq_div_four_le hm]

end BenchmarkIntegral

/-! ### 2. Domain-authentic active witness satisfying all spectral and moment hypotheses -/

section Witnesses

/-- For every `2 ≤ m`, there exist `N ≥ 2` and a symmetric matrix `A : Matrix (Fin N) (Fin N) ℝ`
simultaneously satisfying `(A * A).trace = 1`, `‖A‖ ≤ 1 / (10 * √m)`,
`|(A ^ 3).trace| ≤ 1 / (25 * m ^ (3 / 2))`, and `(A ^ 4).trace ≤ 1 / (625 * m ^ 2)`. -/
theorem exists_tame_symm_matrix_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ),
      2 ≤ N ∧ A.IsSymm ∧ (A * A).trace = 1 ∧ ‖A‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)) ∧
        |(A ^ 3).trace| ≤ 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) ∧
        (A ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2) := by
  let N : ℕ := 625 * m ^ 3
  have hN2 : 2 ≤ N := by have := Nat.pow_le_pow_left hm 3; dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hN_cast : (N : ℝ) = 625 * (m : ℝ) ^ 3 := by dsimp only [N]; push_cast; ring
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let A : Matrix (Fin N) (Fin N) ℝ := (Real.sqrt (N : ℝ))⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)
  refine ⟨N, A, hN2, isSymm_one.smul _, ?_, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [smul_mul_smul_comm, mul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      ← sq, inv_pow, Real.sq_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
  · dsimp only [A]
    have hone : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrtN_pos.le)]
    have h10_le : 10 * Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 * Real.sqrt (m : ℝ))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le, hN_cast]; nlinarith [sq_nonneg (m : ℝ)]
    exact (mul_le_mul_of_nonneg_left hone (inv_nonneg.mpr hsqrtN_pos.le)).trans <|
      (mul_one _).le.trans <| (one_div (Real.sqrt (N : ℝ))).symm.le.trans <|
        one_div_le_one_div_of_le (by positivity) h10_le
  · dsimp only [A]
    rw [smul_pow, one_pow, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    have hval : (Real.sqrt (N : ℝ))⁻¹ ^ 3 * (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
      conv_lhs => enter [2]; rw [(Real.sq_sqrt hN_pos.le).symm]
      rw [inv_pow]; field_simp [hsqrtN_pos.ne']
    have hsqrtN_eq : Real.sqrt (N : ℝ) = 25 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hN_cast, Real.sqrt_mul (by norm_num), show Real.sqrt 625 = 25 by
          rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ), ← Real.rpow_mul hm_pos.le]
      norm_num
    rw [hval, hsqrtN_eq, abs_of_pos (by positivity)]
  · dsimp only [A]
    rw [smul_pow, one_pow, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    have hval : (Real.sqrt (N : ℝ))⁻¹ ^ 4 * (N : ℝ) = 1 / (625 * (m : ℝ) ^ 3) := by
      rw [inv_pow, show (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hN_pos.le, hN_cast]
      field_simp [hm_pos.ne']
    rw [hval]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (m : ℝ)])

end Witnesses

end Papers.arxiv_2106_08119
