module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00621.CofactorBridge

/-!
# Section III-C: Trivariate WB2 Two-Bus AC-OPF Benchmark

This module formalizes the trivariate polynomial optimization benchmark in Section III-C and
Table III of Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of Candidate
Solutions to Polynomial Optimization Problems using a Determinant Relaxation Hierarchy*
(`arXiv:2101.00621v1`), modeling the two-bus alternating current optimal power flow (AC-OPF) test
case WB2 from Bukhsh et al. (2013), under standard Lean axioms:

1. **Problem formulation (`trivariateWB2Pop`)**: minimizing
   `f(x_1, x_2, x_3) = (2500 / 13) x_1^2 - (12500 / 13) x_1 x_3 - (2500 / 13) x_1 x_2`
   subject to all 12 inequality constraints of `(16)`: the two power-balance equalities
   `g_1(x) = 0`, `g_2(x) = 0` (encoded as `±g_1 ≥ 0`, `±g_2 ≥ 0`), active/reactive power limits
   `0 ≤ P_{12} ≤ 6` and `-4 ≤ Q_{12} ≤ 4`, and voltage magnitude bounds
   `0.9025 ≤ x_1^2 ≤ 1.1025` and `0.9025 ≤ x_2^2 + x_3^2 ≤ 1.1025`.
2. **Exact analytical global minimizer & linear KKT certificates (`trivariateGlobalMin`,
   `trivariateCertMultipliers`)**: the exact global minimizer
   `xHat = (√159985 / 420, 4557 / (20 √159985), -1764 / (5 √159985))` (approximated by
   `(0.95234, 0.56965, -0.88204)` in Table III) is feasible with exact objective value
   `7900 / 9 ≈ 877.78`, and admits an explicit 5-multiplier linear determinant KKT certificate at
   every relaxation order `d ≥ 1` (in particular `d = 1` and `d = 2`), certifying
   `trivariateWB2Pop.IsGlobalMin trivariateGlobalMin`.
3. **Suboptimality and linear KKT infeasibility at local candidates (`Table III`)**: any feasible
   point with objective strictly exceeding `7900 / 9`—and in particular the exact analytical local
   minimizer `trivariateLocalMin = (19 / 20, (361 - √2193) / 760, -84 / 95)` with objective
   `700 + 25 (809 + √2193) / 104 ≈ 905.73` (approximated by `(0.950, 0.413, -0.884)` in
   Table III)—is not globally optimal and admits no linear determinant KKT multiplier bundle at
   any order `d ≥ 1`.

## Main declarations

- `Papers.«arxiv-2101.00621».trivariateWB2Pop`,
  `Papers.«arxiv-2101.00621».wb2Con1`,
  `Papers.«arxiv-2101.00621».wb2Con2`,
  `Papers.«arxiv-2101.00621».trivariateWB2Pop_minOrder_le_one`,
  `Papers.«arxiv-2101.00621».trivariateWB2Pop_obj_totalDegree_le`.
- `Papers.«arxiv-2101.00621».trivariateGlobalMin`,
  `Papers.«arxiv-2101.00621».trivariateGlobalMin_isFeasible`,
  `Papers.«arxiv-2101.00621».eval_trivariateGlobalMin_obj`,
  `Papers.«arxiv-2101.00621».trivariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».satisfiesLinearDetKKT_trivariateCertMultipliers`,
  `Papers.«arxiv-2101.00621».trivariateGlobalMin_isGlobalMin`.
- `Papers.«arxiv-2101.00621».trivariateLocalMin`,
  `Papers.«arxiv-2101.00621».trivariateLocalMin_isFeasible`,
  `Papers.«arxiv-2101.00621».eval_trivariateLocalMin_obj_gt`,
  `Papers.«arxiv-2101.00621».trivariateLocalMin_not_isGlobalMin`,
  `Papers.«arxiv-2101.00621».not_satisfiesLinearDetKKT_trivariateLocalMin`.

## Source correspondence

- Section III-C, equations `(15)`–`(16)` (`cdc.tex:596-611`), objective comparison
  (`cdc.tex:644`), and Table III (`cdc.tex:662-682`): `trivariateWB2Pop`, `trivariateGlobalMin`,
  `eval_trivariateGlobalMin_obj`, `trivariateCertMultipliers`,
  `satisfiesLinearDetKKT_trivariateCertMultipliers`, `trivariateGlobalMin_isGlobalMin`,
  `trivariateLocalMin`, `eval_trivariateLocalMin_obj_gt`,
  `not_satisfiesLinearDetKKT_trivariateLocalMin`.

## Formalization Notes

- None in Section III-C; see `BasisAndJacobi.lean`, `Univariate.lean`, and `README.md`
  (`## Formalization Notes`) for Section II eq. (8) and Section III-A eq. (14).
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2101_00621

/-! ### 1. Trivariate WB2 Two-Bus AC-OPF Formulation -/

/-- First power-balance equality polynomial
`g_1(x) = (25/26) x_0 x_1 - (125/26) x_0 x_2 - (25/26) x_1^2 - (25/26) x_2^2 - 7/2`. -/
noncomputable def wb2Con1 : MvPolynomial (Fin 3) ℝ :=
  C (25 / 26) * X 0 * X 1 - C (125 / 26) * X 0 * X 2 -
    C (25 / 26) * X 1 ^ 2 - C (25 / 26) * X 2 ^ 2 - C (7 / 2)

/-- Second power-balance equality polynomial
`g_2(x) = (125/26) x_0 x_1 + (25/26) x_0 x_2 - (125/26) x_1^2 - (125/26) x_2^2 + 7/2`. -/
noncomputable def wb2Con2 : MvPolynomial (Fin 3) ℝ :=
  C (125 / 26) * X 0 * X 1 + C (25 / 26) * X 0 * X 2 -
    C (125 / 26) * X 1 ^ 2 - C (125 / 26) * X 2 ^ 2 + C (7 / 2)

/-- Active power flow polynomial `(25/26) x_0^2 - (125/26) x_0 x_2 - (25/26) x_0 x_1`. -/
noncomputable def wb2ActivePower : MvPolynomial (Fin 3) ℝ :=
  C (25 / 26) * X 0 ^ 2 - C (125 / 26) * X 0 * X 2 - C (25 / 26) * X 0 * X 1

/-- Reactive power flow polynomial `(25/26) x_0 x_2 - (125/26) x_0 x_1 + (125/26) x_0^2`. -/
noncomputable def wb2ReactivePower : MvPolynomial (Fin 3) ℝ :=
  C (25 / 26) * X 0 * X 2 - C (125 / 26) * X 0 * X 1 + C (125 / 26) * X 0 ^ 2

/-- The Section III-C trivariate WB2 two-bus AC-OPF polynomial optimization problem with all 12
inequality constraints from `(16)` encoding `g_1 = 0`, `g_2 = 0`, `0 ≤ P_{12} ≤ 6`,
`-4 ≤ Q_{12} ≤ 4`, `0.9025 ≤ x_0^2 ≤ 1.1025`, and `0.9025 ≤ x_1^2 + x_2^2 ≤ 1.1025`. -/
noncomputable def trivariateWB2Pop : PolyOptProblem 3 12 where
  obj := C (2500 / 13) * X 0 ^ 2 - C (12500 / 13) * X 0 * X 2 - C (2500 / 13) * X 0 * X 1
  con := ![wb2Con1, -wb2Con1, wb2Con2, -wb2Con2, wb2ActivePower, C 6 - wb2ActivePower,
    wb2ReactivePower + C 4, C 4 - wb2ReactivePower,
    X 0 ^ 2 - C (361 / 400), C (441 / 400) - X 0 ^ 2,
    X 1 ^ 2 + X 2 ^ 2 - C (361 / 400), C (441 / 400) - X 1 ^ 2 - X 2 ^ 2]

/-- Closed-form scalar evaluation of `trivariateWB2Pop.obj` at `(x₀, x₁, x₂)`. -/
noncomputable def trivariateObjVal (x₀ x₁ x₂ : ℝ) : ℝ :=
  (2500 / 13) * x₀ ^ 2 - (12500 / 13) * x₀ * x₂ - (2500 / 13) * x₀ * x₁

@[simp, grind =]
theorem eval_trivariateWB2Pop_obj (x : Fin 3 → ℝ) :
    eval x trivariateWB2Pop.obj = trivariateObjVal (x 0) (x 1) (x 2) := by
  simp [trivariateWB2Pop, trivariateObjVal]

private lemma trivariate_totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {D : ℕ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) : (p - q).totalDegree ≤ D := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
  exact (show (-q).totalDegree ≤ q.totalDegree by
    rw [show -q = (-1 : ℝ) • q by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q).trans hq

private lemma trivariate_totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [show -p = (-1 : ℝ) • p by simp]; exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) p

private lemma totalDegree_C_mul_X_mul_X_le (c : ℝ) (i j : Fin 3) :
    (C c * X i * X j).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (C c * X i).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; simp)
  have h2 : (X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp
  omega

private lemma totalDegree_C_mul_X_sq_le (c : ℝ) (i : Fin 3) :
    (C c * X i ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp))

private lemma totalDegree_wb2Con1_le : wb2Con1.totalDegree ≤ 2 := by
  dsimp only [wb2Con1]
  refine trivariate_totalDegree_sub_le ?_ (by simp)
  refine trivariate_totalDegree_sub_le ?_ (totalDegree_C_mul_X_sq_le _ _)
  refine trivariate_totalDegree_sub_le ?_ (totalDegree_C_mul_X_sq_le _ _)
  exact trivariate_totalDegree_sub_le (totalDegree_C_mul_X_mul_X_le _ _ _)
    (totalDegree_C_mul_X_mul_X_le _ _ _)

private lemma totalDegree_wb2Con2_le : wb2Con2.totalDegree ≤ 2 := by
  dsimp only [wb2Con2]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine trivariate_totalDegree_sub_le ?_ (totalDegree_C_mul_X_sq_le _ _)
  refine trivariate_totalDegree_sub_le ?_ (totalDegree_C_mul_X_sq_le _ _)
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_C_mul_X_mul_X_le _ _ _) (totalDegree_C_mul_X_mul_X_le _ _ _))

private lemma totalDegree_wb2ActivePower_le : wb2ActivePower.totalDegree ≤ 2 := by
  dsimp only [wb2ActivePower]
  exact trivariate_totalDegree_sub_le
    (trivariate_totalDegree_sub_le (totalDegree_C_mul_X_sq_le _ _)
      (totalDegree_C_mul_X_mul_X_le _ _ _))
    (totalDegree_C_mul_X_mul_X_le _ _ _)

private lemma totalDegree_wb2ReactivePower_le : wb2ReactivePower.totalDegree ≤ 2 := by
  dsimp only [wb2ReactivePower]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (trivariate_totalDegree_sub_le (totalDegree_C_mul_X_mul_X_le _ _ _)
      (totalDegree_C_mul_X_mul_X_le _ _ _)) (totalDegree_C_mul_X_sq_le _ _))

/-- Every constraint polynomial of `trivariateWB2Pop` has half-degree ceiling at most `1`. -/
theorem polyHalfDegree_trivariateWB2Pop_con_le_one (i : Fin 12) :
    polyHalfDegree (trivariateWB2Pop.con i) ≤ 1 := by
  rw [polyHalfDegree_le_iff]
  fin_cases i
  · exact totalDegree_wb2Con1_le
  · exact (trivariate_totalDegree_neg_le _).trans totalDegree_wb2Con1_le
  · exact totalDegree_wb2Con2_le
  · exact (trivariate_totalDegree_neg_le _).trans totalDegree_wb2Con2_le
  · exact totalDegree_wb2ActivePower_le
  · exact trivariate_totalDegree_sub_le (by simp) totalDegree_wb2ActivePower_le
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le totalDegree_wb2ReactivePower_le (by simp))
  · exact trivariate_totalDegree_sub_le (by simp) totalDegree_wb2ReactivePower_le
  · exact trivariate_totalDegree_sub_le
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp)) (by simp)
  · exact trivariate_totalDegree_sub_le
      (by simp) ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
  · exact trivariate_totalDegree_sub_le
      ((MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))
          ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))))
      (by simp)
  · exact trivariate_totalDegree_sub_le
      (trivariate_totalDegree_sub_le (by simp) ((MvPolynomial.totalDegree_pow _ 2).trans (by simp)))
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp))

/-- Minimum relaxation order `d^{\mathrm{min}} ≤ 1` for `trivariateWB2Pop`. -/
theorem trivariateWB2Pop_minOrder_le_one : trivariateWB2Pop.minOrder ≤ 1 :=
  trivariateWB2Pop.minOrder_le_iff.mpr polyHalfDegree_trivariateWB2Pop_con_le_one

/-- Objective degree bound `trivariateWB2Pop.obj.totalDegree ≤ 2 * d` for every `1 ≤ d`. -/
theorem trivariateWB2Pop_obj_totalDegree_le (d : ℕ) (hd : 1 ≤ d) :
    trivariateWB2Pop.obj.totalDegree ≤ 2 * d := by
  have hle2 : trivariateWB2Pop.obj.totalDegree ≤ 2 := by
    dsimp only [trivariateWB2Pop]
    exact trivariate_totalDegree_sub_le
      (trivariate_totalDegree_sub_le (totalDegree_C_mul_X_sq_le _ _)
        (totalDegree_C_mul_X_mul_X_le _ _ _))
      (totalDegree_C_mul_X_mul_X_le _ _ _)
  omega

/-- Algebraic reduction on `trivariateWB2Pop.feasibleSet`: every feasible point `x` satisfies
`x 0 * x 2 = -21 / 25`, `x 0 * x 1 = x 1 ^ 2 + x 2 ^ 2 - 14 / 25`, `0 < x 1 ^ 2 + x 2 ^ 2`, and
`7900 / 9 ≤ eval x trivariateWB2Pop.obj`. -/
theorem trivariateWB2_feasible_identities {x : Fin 3 → ℝ} (hx : trivariateWB2Pop.IsFeasible x) :
    x 0 * x 2 = -(21 / 25) ∧
    x 0 * x 1 = x 1 ^ 2 + x 2 ^ 2 - 14 / 25 ∧
    0 < x 1 ^ 2 + x 2 ^ 2 ∧
    7900 / 9 ≤ eval x trivariateWB2Pop.obj := by
  rw [PolyOptProblem.isFeasible_iff] at hx
  have hc0 : 0 ≤ eval x wb2Con1 := hx 0
  have hc1 : 0 ≤ eval x (-wb2Con1) := hx 1
  have hc2 : 0 ≤ eval x wb2Con2 := hx 2
  have hc3 : 0 ≤ eval x (-wb2Con2) := hx 3
  have hc11 : 0 ≤ eval x (C (441 / 400) - X 1 ^ 2 - X 2 ^ 2) := hx 11
  rw [map_neg] at hc1 hc3
  have hg1 : eval x wb2Con1 = 0 := by linarith
  have hg2 : eval x wb2Con2 = 0 := by linarith
  simp only [wb2Con1, wb2Con2, map_add, map_sub, map_mul, map_pow, eval_C, eval_X] at hg1 hg2
  simp only [map_sub, map_pow, eval_C, eval_X] at hc11
  have hx02 : x 0 * x 2 = -(21 / 25) := by
    linear_combination -(26 / 650) * (5 * hg1 - hg2)
  have hx01 : x 0 * x 1 = x 1 ^ 2 + x 2 ^ 2 - 14 / 25 := by
    linear_combination (26 / 25) * hg1 + 5 * hx02
  have hv_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle; push Not at hle
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [h1, h2] at hx01; norm_num at hx01
  set v : ℝ := x 1 ^ 2 + x 2 ^ 2
  have huv : x 0 ^ 2 * v = (v - 14 / 25) ^ 2 + (21 / 25) ^ 2 := by
    dsimp only [v]
    calc x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2)
        = (x 0 * x 1) ^ 2 + (x 0 * x 2) ^ 2 := by ring
      _ = (x 1 ^ 2 + x 2 ^ 2 - 14 / 25) ^ 2 + (21 / 25) ^ 2 := by rw [hx01, hx02]; ring
  have hv_le : v ≤ 441 / 400 := by dsimp only [v]; linarith
  have hobj_eq : eval x trivariateWB2Pop.obj = 700 + 196 / v := by
    rw [eval_trivariateWB2Pop_obj]; dsimp only [trivariateObjVal]
    have hv_ne : v ≠ 0 := hv_pos.ne'
    rw [← sub_eq_iff_eq_add', eq_div_iff hv_ne]
    calc ((2500 / 13) * x 0 ^ 2 - (12500 / 13) * x 0 * x 2 - (2500 / 13) * x 0 * x 1 - 700) * v
        = (2500 / 13) * (x 0 ^ 2 * v) - (12500 / 13) * (x 0 * x 2) * v -
            (2500 / 13) * (x 0 * x 1) * v - 700 * v := by ring
      _ = (2500 / 13) * ((v - 14 / 25) ^ 2 + (21 / 25) ^ 2) -
            (12500 / 13) * (-(21 / 25)) * v - (2500 / 13) * (v - 14 / 25) * v - 700 * v := by
          rw [huv, hx02, hx01]
      _ = 196 := by ring
  have hobj_ge : 7900 / 9 ≤ eval x trivariateWB2Pop.obj := by
    rw [hobj_eq]
    have hdiv : 196 / (441 / 400 : ℝ) ≤ 196 / v :=
      div_le_div_of_nonneg_left (by norm_num) hv_pos hv_le
    linarith
  exact ⟨hx02, hx01, hv_pos, hobj_ge⟩

/-! ### 2. Exact Analytical Global Minimizer & Linear KKT Certificate (`d ≥ 1`) -/

/-- Exact analytical global minimizer
`(√159985 / 420, 4557 / (20 √159985), -1764 / (5 √159985))` of `trivariateWB2Pop`,
approximated by `(0.95234, 0.56965, -0.88204)` in Table III (`cdc.tex:655`, `676`). -/
noncomputable def trivariateGlobalMin : Fin 3 → ℝ :=
  ![Real.sqrt 159985 / 420, 4557 / (20 * Real.sqrt 159985), -1764 / (5 * Real.sqrt 159985)]

private lemma trivariateGlobalMin_quadratic_relations :
    trivariateGlobalMin 0 ^ 2 = 31997 / 35280 ∧
    trivariateGlobalMin 1 ^ 2 + trivariateGlobalMin 2 ^ 2 = 441 / 400 ∧
    trivariateGlobalMin 0 * trivariateGlobalMin 1 = 217 / 400 ∧
    trivariateGlobalMin 0 * trivariateGlobalMin 2 = -(21 / 25) := by
  have hsq : Real.sqrt 159985 ^ 2 = 159985 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 159985 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 : trivariateGlobalMin 0 = Real.sqrt 159985 / 420 := rfl
  have h1 : trivariateGlobalMin 1 = 4557 / (20 * Real.sqrt 159985) := rfl
  have h2 : trivariateGlobalMin 2 = -1764 / (5 * Real.sqrt 159985) := rfl
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; rw [hsq]; norm_num
  · field_simp; ring_nf; rw [hsq]; norm_num
  · calc (Real.sqrt 159985 / 420) * (4557 / (20 * Real.sqrt 159985))
      _ = (Real.sqrt 159985 / Real.sqrt 159985) * (4557 / 8400) := by ring
      _ = 1 * (4557 / 8400) := by rw [div_self hne]
      _ = 217 / 400 := by norm_num
  · calc (Real.sqrt 159985 / 420) * (-1764 / (5 * Real.sqrt 159985))
      _ = (Real.sqrt 159985 / Real.sqrt 159985) * (-1764 / 2100) := by ring
      _ = 1 * (-1764 / 2100) := by rw [div_self hne]
      _ = -(21 / 25) := by norm_num

/-- `trivariateGlobalMin` satisfies all 12 constraints of `trivariateWB2Pop`. -/
theorem trivariateGlobalMin_isFeasible : trivariateWB2Pop.IsFeasible trivariateGlobalMin := by
  obtain ⟨hx0_sq, hv_eq, hx01, hx02⟩ := trivariateGlobalMin_quadratic_relations
  rw [PolyOptProblem.isFeasible_iff]; intro i
  fin_cases i <;>
    dsimp [trivariateWB2Pop, wb2Con1, wb2Con2, wb2ActivePower, wb2ReactivePower] <;>
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, eval_C, eval_X] <;>
    linarith

/-- Exact optimal objective value `eval trivariateGlobalMin trivariateWB2Pop.obj = 7900 / 9`
(`≈ 877.78`, `cdc.tex:644`). -/
theorem eval_trivariateGlobalMin_obj :
    eval trivariateGlobalMin trivariateWB2Pop.obj = 7900 / 9 := by
  obtain ⟨hx0_sq, _, hx01, hx02⟩ := trivariateGlobalMin_quadratic_relations
  rw [eval_trivariateWB2Pop_obj]; dsimp only [trivariateObjVal]; linarith

/-- First coordinate unit multi-index `e_1 = (1, 0, 0)` of degree at most `d`. -/
noncomputable def triIdxE1 (d : ℕ) (hd : 1 ≤ d) : BoundedDegreeIndex (Fin 3) d :=
  ⟨Finsupp.single 0 1, by simp [hd]⟩

/-- Second coordinate unit multi-index `e_2 = (0, 1, 0)` of degree at most `d`. -/
noncomputable def triIdxE2 (d : ℕ) (hd : 1 ≤ d) : BoundedDegreeIndex (Fin 3) d :=
  ⟨Finsupp.single 1 1, by simp [hd]⟩

/-- Third coordinate unit multi-index `e_3 = (0, 0, 1)` of degree at most `d`. -/
noncomputable def triIdxE3 (d : ℕ) (hd : 1 ≤ d) : BoundedDegreeIndex (Fin 3) d :=
  ⟨Finsupp.single 2 1, by simp [hd]⟩

/-- Zero localizing multi-index `0` of degree at most `d - d_i` for constraint `i`. -/
noncomputable def triLoc0 (i : Fin 12) (d : ℕ) :
    BoundedDegreeIndex (Fin 3) (d - polyHalfDegree (trivariateWB2Pop.con i)) :=
  ⟨0, by simp⟩

private lemma tri_ne_e1_e2 (d : ℕ) (hd : 1 ≤ d) : triIdxE1 d hd ≠ triIdxE2 d hd := fun h ↦ by
  simpa [triIdxE1, triIdxE2] using congrArg (fun z : BoundedDegreeIndex (Fin 3) d ↦ z.1 0) h

private lemma tri_ne_e1_e3 (d : ℕ) (hd : 1 ≤ d) : triIdxE1 d hd ≠ triIdxE3 d hd := fun h ↦ by
  simpa [triIdxE1, triIdxE3] using congrArg (fun z : BoundedDegreeIndex (Fin 3) d ↦ z.1 0) h

private lemma tri_pair_ne_12_13 (d : ℕ) (hd : 1 ≤ d) :
    ({triIdxE1 d hd, triIdxE2 d hd} : Finset _) ≠ {triIdxE1 d hd, triIdxE3 d hd} := fun h ↦ by
  have hmem : triIdxE2 d hd ∈ ({triIdxE1 d hd, triIdxE3 d hd} : Finset _) := h ▸ by simp
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact tri_ne_e1_e2 d hd h1.symm
  · rw [Finset.mem_singleton] at h2
    exact absurd (congrArg (fun z : BoundedDegreeIndex (Fin 3) d ↦ z.1 1) h2)
      (by simp [triIdxE2, triIdxE3])

/-- Closed-form 5-multiplier order-`d` (`1 ≤ d`) linear KKT dual bundle certifying
`trivariateGlobalMin`: `lamEq = 7900 / 9`, two `2 × 2` moment pair multipliers on
`{e_1, e_2}` and `{e_1, e_3}` with weight `1000000 / 5733`, and three `1 × 1` localizing
multipliers on `g_1` (`15800 / 63`), `-g_2` (`3200 / 63`), and `441 / 400 - x_1^2 - x_2^2`
(`407680000 / 2528253`). -/
noncomputable def trivariateCertMultipliers (d : ℕ) (hd : 1 ≤ d) :
    DetKKTMultipliers trivariateWB2Pop d where
  lamEq := 7900 / 9
  lamMom I :=
    if I = {triIdxE1 d hd, triIdxE2 d hd} then 1000000 / 5733
    else if I = {triIdxE1 d hd, triIdxE3 d hd} then 1000000 / 5733
    else 0
  lamLoc i J :=
    if J = {triLoc0 i d} then
      if i = 0 then 15800 / 63
      else if i = 3 then 3200 / 63
      else if i = 11 then 407680000 / 2528253
      else 0
    else 0

/-- **Linear KKT Certification at Every Order `d ≥ 1` (`d = 1` and `d = 2`)**:
`trivariateCertMultipliers d hd` satisfies
`SatisfiesLinearDetKKT trivariateWB2Pop d trivariateGlobalMin (trivariateCertMultipliers d hd)`. -/
theorem satisfiesLinearDetKKT_trivariateCertMultipliers (d : ℕ) (hd : 1 ≤ d) :
    SatisfiesLinearDetKKT trivariateWB2Pop d trivariateGlobalMin
      (trivariateCertMultipliers d hd) := by
  let S₀ : Finset (Finset (BoundedDegreeIndex (Fin 3) d)) :=
    {{triIdxE1 d hd, triIdxE2 d hd}, {triIdxE1 d hd, triIdxE3 d hd}}
  let S : ∀ i : Fin 12,
      Finset (Finset (BoundedDegreeIndex (Fin 3) (d - polyHalfDegree (trivariateWB2Pop.con i)))) :=
    fun i ↦ if i = 0 ∨ i = 3 ∨ i = 11 then {{triLoc0 i d}} else ∅
  obtain ⟨hx0_sq, hv_eq, hx01, hx02⟩ := trivariateGlobalMin_quadratic_relations
  refine satisfiesLinearDetKKT_of_poly_eq (trivariateWB2Pop_obj_totalDegree_le d hd)
    trivariateGlobalMin (trivariateCertMultipliers d hd) S₀ ?_ ?_ S ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> exact Finset.insert_nonempty _ _
  · intro I _ hnot
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [trivariateCertMultipliers, hnot.1, hnot.2]
  · intro i J hJ
    dsimp only [S] at hJ; split_ifs at hJ with hi
    · rw [Finset.mem_singleton.mp hJ]; exact Finset.singleton_nonempty _
    · simp at hJ
  · intro i J _ hnot
    dsimp only [S] at hnot; split_ifs at hnot with hi
    · have hne : J ≠ {triLoc0 i d} := fun h ↦ hnot (Finset.mem_singleton.mpr h)
      simp [trivariateCertMultipliers, hne]
    · push Not at hi
      by_cases hJ : J = {triLoc0 i d}
      · simp [trivariateCertMultipliers, hJ, hi.1, hi.2.1, hi.2.2]
      · simp [trivariateCertMultipliers, hJ]
  · have hS₀_sum :
        (∑ I ∈ S₀, (trivariateCertMultipliers d hd).lamMom I •
          momCofactorPoly d trivariateGlobalMin I) =
        (1000000 / 5733 : ℝ) •
          momCofactorPoly d trivariateGlobalMin {triIdxE1 d hd, triIdxE2 d hd} +
        (1000000 / 5733 : ℝ) •
          momCofactorPoly d trivariateGlobalMin {triIdxE1 d hd, triIdxE3 d hd} := by
      dsimp only [S₀]; rw [Finset.sum_pair (tri_pair_ne_12_13 d hd)]
      simp [trivariateCertMultipliers, (tri_pair_ne_12_13 d hd).symm]
    have hS_sum :
        (∑ i : Fin 12, ∑ J ∈ S i, (trivariateCertMultipliers d hd).lamLoc i J •
          locCofactorPoly trivariateWB2Pop d i trivariateGlobalMin J) =
        (15800 / 63 : ℝ) • locCofactorPoly trivariateWB2Pop d 0 trivariateGlobalMin {triLoc0 0 d} +
        (3200 / 63 : ℝ) • locCofactorPoly trivariateWB2Pop d 3 trivariateGlobalMin {triLoc0 3 d} +
        (407680000 / 2528253 : ℝ) •
          locCofactorPoly trivariateWB2Pop d 11 trivariateGlobalMin {triLoc0 11 d} := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp [S, trivariateCertMultipliers, add_assoc]
    have hk0 : polyHalfDegree (trivariateWB2Pop.con 0) ≤ d :=
      (polyHalfDegree_trivariateWB2Pop_con_le_one 0).trans hd
    have hk3 : polyHalfDegree (trivariateWB2Pop.con 3) ≤ d :=
      (polyHalfDegree_trivariateWB2Pop_con_le_one 3).trans hd
    have hk11 : polyHalfDegree (trivariateWB2Pop.con 11) ≤ d :=
      (polyHalfDegree_trivariateWB2Pop_con_le_one 11).trans hd
    rw [hS₀_sum, hS_sum,
      momCofactorPoly_pair trivariateGlobalMin (tri_ne_e1_e2 d hd),
      momCofactorPoly_pair trivariateGlobalMin (tri_ne_e1_e3 d hd),
      locCofactorPoly_singleton trivariateWB2Pop hk0 trivariateGlobalMin (triLoc0 0 d),
      locCofactorPoly_singleton trivariateWB2Pop hk3 trivariateGlobalMin (triLoc0 3 d),
      locCofactorPoly_singleton trivariateWB2Pop hk11 trivariateGlobalMin (triLoc0 11 d)]
    have hv1 : monomialVec d trivariateGlobalMin (triIdxE1 d hd) = trivariateGlobalMin 0 := by
      simp [monomialVec_apply, Fin.prod_univ_three, triIdxE1]
    have hv2 : monomialVec d trivariateGlobalMin (triIdxE2 d hd) = trivariateGlobalMin 1 := by
      simp [monomialVec_apply, Fin.prod_univ_three, triIdxE2]
    have hv3 : monomialVec d trivariateGlobalMin (triIdxE3 d hd) = trivariateGlobalMin 2 := by
      simp [monomialVec_apply, Fin.prod_univ_three, triIdxE3]
    have hm1 : (monomial (triIdxE1 d hd).1 (1 : ℝ)) = X 0 := by simp [triIdxE1, X]
    have hm2 : (monomial (triIdxE2 d hd).1 (1 : ℝ)) = X 1 := by simp [triIdxE2, X]
    have hm3 : (monomial (triIdxE3 d hd).1 (1 : ℝ)) = X 2 := by simp [triIdxE3, X]
    have hl0 : (monomial (triLoc0 0 d).1 (1 : ℝ)) = 1 := by simp [triLoc0]
    have hl3 : (monomial (triLoc0 3 d).1 (1 : ℝ)) = 1 := by simp [triLoc0]
    have hl11 : (monomial (triLoc0 11 d).1 (1 : ℝ)) = 1 := by simp [triLoc0]
    have hcon0 : trivariateWB2Pop.con 0 = wb2Con1 := rfl
    have hcon3 : trivariateWB2Pop.con 3 = -wb2Con2 := rfl
    have hcon11 : trivariateWB2Pop.con 11 = C (441 / 400) - X 1 ^ 2 - X 2 ^ 2 := rfl
    rw [hv1, hv2, hv3, hm1, hm2, hm3, hl0, hl3, hl11, hcon0, hcon3, hcon11]
    have hc_x00 :
        (2500 / 13 : ℝ) -
          (1000000 / 5733) * (trivariateGlobalMin 1 ^ 2 + trivariateGlobalMin 2 ^ 2) = 0 := by
      rw [hv_eq]; norm_num
    have hc_x01 :
        -(2500 / 13 : ℝ) -
          ((1000000 / 5733) * (-2 * trivariateGlobalMin 1 * trivariateGlobalMin 0) +
            (15800 / 63) * (25 / 26) + (3200 / 63) * (-(125 / 26))) = 0 := by
      linear_combination (2000000 / 5733 : ℝ) * hx01
    have hc_x02 :
        -(12500 / 13 : ℝ) -
          ((1000000 / 5733) * (-2 * trivariateGlobalMin 2 * trivariateGlobalMin 0) +
            (15800 / 63) * (-(125 / 26)) + (3200 / 63) * (-(25 / 26))) = 0 := by
      linear_combination (2000000 / 5733 : ℝ) * hx02
    have hc_x11 :
        -((1000000 / 5733 : ℝ) * trivariateGlobalMin 0 ^ 2 +
            (15800 / 63) * (-(25 / 26)) + (3200 / 63) * (125 / 26) +
            (407680000 / 2528253) * (-1)) = 0 := by
      linear_combination -(1000000 / 5733 : ℝ) * hx0_sq
    have hc_1 :
        -(7900 / 9 : ℝ) -
          ((15800 / 63) * (-(7 / 2)) + (3200 / 63) * (-(7 / 2)) +
            (407680000 / 2528253) * (441 / 400)) = 0 := by
      norm_num
    dsimp only [trivariateCertMultipliers, trivariateWB2Pop, wb2Con1, wb2Con2]
    simp only [smul_eq_C_mul]
    apply sub_eq_zero.mp
    have hpoly_id :
        C (2500 / 13) * X 0 ^ 2 - C (12500 / 13) * X 0 * X 2 - C (2500 / 13) * X 0 * X 1 -
          C (7900 / 9) -
          (C (1000000 / 5733) *
              (C (trivariateGlobalMin 1) * X 0 - C (trivariateGlobalMin 0) * X 1) ^ 2 +
            C (1000000 / 5733) *
              (C (trivariateGlobalMin 2) * X 0 - C (trivariateGlobalMin 0) * X 2) ^ 2 +
            (C (15800 / 63) *
                ((C (25 / 26) * X 0 * X 1 - C (125 / 26) * X 0 * X 2 -
                  C (25 / 26) * X 1 ^ 2 - C (25 / 26) * X 2 ^ 2 - C (7 / 2)) * 1 ^ 2) +
              C (3200 / 63) *
                (-(C (125 / 26) * X 0 * X 1 + C (25 / 26) * X 0 * X 2 -
                  C (125 / 26) * X 1 ^ 2 - C (125 / 26) * X 2 ^ 2 + C (7 / 2)) * 1 ^ 2) +
              C (407680000 / 2528253) * ((C (441 / 400) - X 1 ^ 2 - X 2 ^ 2) * 1 ^ 2))) =
        (C ((2500 / 13 : ℝ) -
            (1000000 / 5733) * (trivariateGlobalMin 1 ^ 2 + trivariateGlobalMin 2 ^ 2)) *
            X 0 ^ 2 +
          C (-(2500 / 13 : ℝ) -
            ((1000000 / 5733) * (-2 * trivariateGlobalMin 1 * trivariateGlobalMin 0) +
              (15800 / 63) * (25 / 26) + (3200 / 63) * (-(125 / 26)))) * (X 0 * X 1) +
          C (-(12500 / 13 : ℝ) -
            ((1000000 / 5733) * (-2 * trivariateGlobalMin 2 * trivariateGlobalMin 0) +
              (15800 / 63) * (-(125 / 26)) + (3200 / 63) * (-(25 / 26)))) * (X 0 * X 2) +
          C (-((1000000 / 5733 : ℝ) * trivariateGlobalMin 0 ^ 2 +
            (15800 / 63) * (-(25 / 26)) + (3200 / 63) * (125 / 26) +
            (407680000 / 2528253) * (-1))) * (X 1 ^ 2 + X 2 ^ 2) +
          C (-(7900 / 9 : ℝ) -
            ((15800 / 63) * (-(7 / 2)) + (3200 / 63) * (-(7 / 2)) +
              (407680000 / 2528253) * (441 / 400))) : MvPolynomial (Fin 3) ℝ) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
      ring
    refine hpoly_id.trans ?_
    rw [hc_x00, hc_x01, hc_x02, hc_x11, hc_1]
    simp
  · intro I hI
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> simp [trivariateCertMultipliers] <;> norm_num
  · intro i J hJ
    dsimp only [S] at hJ; split_ifs at hJ with hi
    · rw [Finset.mem_singleton.mp hJ]
      rcases hi with rfl | rfl | rfl <;> simp [trivariateCertMultipliers] <;> norm_num
    · simp at hJ
  · intro α hα
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hα
    exfalso; rcases hα with h | h
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (tri_ne_e1_e2 d hd)] at hc; omega
    · have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (tri_ne_e1_e3 d hd)] at hc; omega
  · intro i α hα
    dsimp only [S] at hα; split_ifs at hα with hi
    · have hk := (polyHalfDegree_trivariateWB2Pop_con_le_one i).trans hd
      rw [localizingDiag_candidateMomentVec_eq_eval_mul_sq trivariateWB2Pop hk
        trivariateGlobalMin α]
      have hev0 : eval trivariateGlobalMin (trivariateWB2Pop.con i) = 0 := by
        rcases hi with rfl | rfl | rfl
        · dsimp [trivariateWB2Pop, wb2Con1]
          simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
          linarith
        · dsimp [trivariateWB2Pop, wb2Con2]
          simp only [map_add, map_sub, map_neg, map_mul, map_pow, eval_C, eval_X]
          linarith
        · dsimp [trivariateWB2Pop]
          simp only [map_sub, map_pow, eval_C, eval_X]
          linarith
      rw [hev0, zero_mul, zero_mul]
    · simp at hα

/-- **Global Optimality of `trivariateGlobalMin`**: certified by `trivariateCertMultipliers`
at relaxation order `d = 1` (and `d = 2`). -/
theorem trivariateGlobalMin_isGlobalMin : trivariateWB2Pop.IsGlobalMin trivariateGlobalMin :=
  isGlobalMin_of_satisfiesLinearDetKKT trivariateGlobalMin_isFeasible
    trivariateWB2Pop_minOrder_le_one (trivariateWB2Pop_obj_totalDegree_le 1 le_rfl)
    (satisfiesLinearDetKKT_trivariateCertMultipliers 1 le_rfl)

/-! ### 3. Suboptimality & Linear KKT Infeasibility at Local Candidates (`Table III`) -/

/-- Any feasible point `x` whose objective value strictly exceeds `7900 / 9` is not globally
optimal and admits no linear determinant KKT multiplier bundle at any relaxation order `d ≥ 1`. -/
theorem not_isGlobalMin_and_not_satisfiesLinearDetKKT_of_obj_gt {x : Fin 3 → ℝ}
    (hx : trivariateWB2Pop.IsFeasible x) (hgt : 7900 / 9 < eval x trivariateWB2Pop.obj) :
    ¬ trivariateWB2Pop.IsGlobalMin x ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (μ : DetKKTMultipliers trivariateWB2Pop d),
        ¬ SatisfiesLinearDetKKT trivariateWB2Pop d x μ := by
  have hnot_glob : ¬ trivariateWB2Pop.IsGlobalMin x := fun hglob ↦ by
    linarith [hglob.eval_le trivariateGlobalMin_isFeasible, eval_trivariateGlobalMin_obj]
  refine ⟨hnot_glob, fun d hd μ hKKT ↦ hnot_glob ?_⟩
  exact isGlobalMin_of_satisfiesLinearDetKKT hx (trivariateWB2Pop_minOrder_le_one.trans hd)
    (trivariateWB2Pop_obj_totalDegree_le d hd) hKKT

/-- Exact analytical local minimizer `(19 / 20, (361 - √2193) / 760, -84 / 95)` of
`trivariateWB2Pop` on the power-balance manifold (`x_0 = 0.950`, `x_1 ≈ 0.41338`,
`x_2 ≈ -0.88421`), with objective value `700 + 25 (809 + √2193) / 104 ≈ 905.73`
(`cdc.tex:644`, Table III). -/
noncomputable def trivariateLocalMin : Fin 3 → ℝ :=
  ![19 / 20, (361 - Real.sqrt 2193) / 760, -84 / 95]

private lemma trivariateLocalMin_relations :
    trivariateLocalMin 0 ^ 2 = 361 / 400 ∧
    trivariateLocalMin 1 ^ 2 + trivariateLocalMin 2 ^ 2 = (809 - Real.sqrt 2193) / 800 ∧
    trivariateLocalMin 0 * trivariateLocalMin 1 =
      (809 - Real.sqrt 2193) / 800 - 14 / 25 ∧
    trivariateLocalMin 0 * trivariateLocalMin 2 = -(21 / 25) := by
  have hsq : Real.sqrt 2193 ^ 2 = 2193 := Real.sq_sqrt (by norm_num)
  have h0 : trivariateLocalMin 0 = 19 / 20 := rfl
  have h1 : trivariateLocalMin 1 = (361 - Real.sqrt 2193) / 760 := rfl
  have h2 : trivariateLocalMin 2 = -84 / 95 := rfl
  rw [h0, h1, h2]
  refine ⟨by norm_num, ?_, by ring, by norm_num⟩
  ring_nf; rw [hsq]; ring

private lemma sqrt_2193_bounds : 46 < Real.sqrt 2193 ∧ Real.sqrt 2193 < 47 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 46)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `trivariateLocalMin` is feasible for `trivariateWB2Pop`. -/
theorem trivariateLocalMin_isFeasible : trivariateWB2Pop.IsFeasible trivariateLocalMin := by
  obtain ⟨hx0_sq, hv_eq, hx01, hx02⟩ := trivariateLocalMin_relations
  obtain ⟨hlo, hhi⟩ := sqrt_2193_bounds
  rw [PolyOptProblem.isFeasible_iff]; intro i
  fin_cases i <;>
    dsimp [trivariateWB2Pop, wb2Con1, wb2Con2, wb2ActivePower, wb2ReactivePower] <;>
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, eval_C, eval_X] <;>
    linarith

/-- Objective value at `trivariateLocalMin` is `700 + 25 (809 + √2193) / 104 > 905 > 7900 / 9`
(`≈ 905.73`, `cdc.tex:644`). -/
theorem eval_trivariateLocalMin_obj_gt :
    905 < eval trivariateLocalMin trivariateWB2Pop.obj := by
  obtain ⟨hx0_sq, _, hx01, hx02⟩ := trivariateLocalMin_relations
  obtain ⟨hlo, _⟩ := sqrt_2193_bounds
  rw [eval_trivariateWB2Pop_obj]; dsimp only [trivariateObjVal]; linarith

/-- `trivariateLocalMin` is not a global minimizer of `trivariateWB2Pop`. -/
theorem trivariateLocalMin_not_isGlobalMin : ¬ trivariateWB2Pop.IsGlobalMin trivariateLocalMin :=
  (not_isGlobalMin_and_not_satisfiesLinearDetKKT_of_obj_gt trivariateLocalMin_isFeasible
    (by linarith [eval_trivariateLocalMin_obj_gt])).1

/-- For every relaxation order `d ≥ 1`, the order-`d` linear determinant KKT system is
infeasible at `trivariateLocalMin`. -/
theorem not_satisfiesLinearDetKKT_trivariateLocalMin (d : ℕ) (hd : 1 ≤ d)
    (μ : DetKKTMultipliers trivariateWB2Pop d) :
    ¬ SatisfiesLinearDetKKT trivariateWB2Pop d trivariateLocalMin μ :=
  (not_isGlobalMin_and_not_satisfiesLinearDetKKT_of_obj_gt trivariateLocalMin_isFeasible
    (by linarith [eval_trivariateLocalMin_obj_gt])).2 d hd μ

end Papers.arxiv_2101_00621
