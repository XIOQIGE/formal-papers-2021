module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.HalfLineSOS
public import Papers.arxiv_2107_12593.Kinship

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hankel SDP Reformulation for Optimal Polynomial Kinship Functions

This module formalizes the finite-dimensional Hankel semidefinite programming (SDP) reformulation
of order-`ρ` polynomial kinship functions from Appendix A (`appendix.tex`, Eqs. (19)–(20)) of He
and Zhang (*PoBO*, `arXiv:2107.12593v2`), together with compiling counterexamples for the four
typographical
discrepancies in `eq:sol_poly_kinship`:

1. **Shifted-derivative Taylor expansion**: `coeff_derivative_comp_X_sub_one` expresses the `m`-th
   coefficient of `p.derivative.comp (X - 1)` in terms of `p.coeff i` for `m + 1 ≤ i ≤ ρ`.
2. **Repaired Hankel SDP equivalence**: `isPolyKinship_iff_exists_posSemidef` characterizes
   `IsPolyKinship ρ p` (`ρ ≥ 1`) via positive semidefinite Gram matrices `Y₁, Y₂` and
   `Optimization.SumOfSquares.hankelSelector` traces over `0 ≤ m ≤ ρ - 1`.
3. **Appendix A errata counterexamples**:
   - `erratum_eq_sol_poly_kinship_omitted_top_constraint`: omitting `m = ρ - 1` makes the SDP
     unbounded below at `ρ = 3`;
   - `erratum_eq_sol_poly_kinship_factorial_typo`: writing `k!` instead of `m!` evaluates to `6 ≠ 3`
     on `(X + 1)^3` at `ρ = 3, m = 2, k = 1`;
   - `erratum_eq_sol_poly_kinship_hankel_indexing`: anti-diagonal offset `i + j = m + 1` makes
     `m = 0` infeasible on `(1/2)(X + 1) + (1/2)(X + 1)^2` under both 1-based and 0-based indexing;
   - `erratum_eq_sol_poly_kinship_unshifted_H2`: omitting the `m - 1` shift on `H₂` makes
     `(X + 1)^2` infeasible at `ρ = 3`.

## Main declarations

- `Papers.arxiv_2107_12593.coeff_derivative_comp_X_sub_one`,
  `Papers.arxiv_2107_12593.isPolyKinship_iff_exists_posSemidef`,
  `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_omitted_top_constraint`,
  `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_factorial_typo`,
  `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_hankel_indexing`,
  `Papers.arxiv_2107_12593.erratum_eq_sol_poly_kinship_unshifted_H2`.

## Source correspondence

- `appendix.tex`: Appendix A, Eqs. (19)–(20) (`coeff_derivative_comp_X_sub_one`,
  `isPolyKinship_iff_exists_posSemidef`). See `README.md` (`## Formalization Notes`) for details on
  the four indexing/factorial discrepancies in lines 6–10 and 41–43.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_2107_12593

section HankelSDP

private lemma poly_eq_sum_range_of_natDegree_le_aux {ρ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ) :
    p = ∑ i ∈ Finset.range (ρ + 1), C (p.coeff i) * X ^ i := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hp 1),
    ← p.as_sum_range_C_mul_X_pow]
  have hzero : ∑ i ∈ Finset.Ico (p.natDegree + 1) (ρ + 1), C (p.coeff i) * X ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (Finset.mem_Ico.mp hi).1, map_zero, zero_mul]
  rw [hzero, add_zero]

private lemma trace_submatrix_hankel_eq {n m : ℕ} (h : n = m)
    (Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (Y.submatrix (finCongr h.symm) (finCongr h.symm) *
      Optimization.SumOfSquares.hankelSelector m k).trace =
      (Y * Optimization.SumOfSquares.hankelSelector n k).trace := by
  subst h; rfl

private lemma poly_eval_neg_one_eq_sum {ρ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ) :
    p.eval (-1) = ∑ i ∈ Finset.range (ρ + 1), (-1 : ℝ) ^ i * p.coeff i := by
  conv_lhs => rw [poly_eq_sum_range_of_natDegree_le_aux hp]
  change evalRingHom (-1) _ = _
  simp only [map_sum, map_mul, map_pow, coe_evalRingHom, eval_C, eval_X, mul_comm]

private lemma coeff_X_sub_one_pow (k m : ℕ) :
    ((X - 1 : ℝ[X]) ^ k).coeff m = (-1 : ℝ) ^ (k - m) * (Nat.choose k m : ℝ) := by
  have hsub : (X - 1 : ℝ[X]) = X + (-1 : ℝ[X]) := sub_eq_add_neg X 1
  rw [hsub, add_pow, finsetSum_coeff]
  by_cases hm : m ≤ k
  · rw [Finset.sum_eq_single m]
    · have hpow : (-1 : ℝ[X]) ^ (k - m) = C ((-1 : ℝ) ^ (k - m)) := by simp
      rw [hpow, mul_assoc, ← C_eq_natCast, ← map_mul, mul_comm (X ^ m), coeff_C_mul_X_pow]
      simp [mul_comm]
    · intro b _ hbm
      have hpow : (-1 : ℝ[X]) ^ (k - b) = C ((-1 : ℝ) ^ (k - b)) := by simp
      rw [hpow, mul_assoc, ← C_eq_natCast, ← map_mul, mul_comm (X ^ b), coeff_C_mul_X_pow]
      simp [hbm.symm]
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm_mem
  · have hm_gt : k < m := Nat.lt_of_not_le hm
    rw [Nat.choose_eq_zero_of_lt hm_gt, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb_lt : b < m := (Finset.mem_range.mp hb).trans_le hm_gt
    have hpow : (-1 : ℝ[X]) ^ (k - b) = C ((-1 : ℝ) ^ (k - b)) := by simp
    rw [hpow, mul_assoc, ← C_eq_natCast, ← map_mul, mul_comm (X ^ b), coeff_C_mul_X_pow]
    simp [hb_lt.ne']

/-- Exact coefficient formula for the shifted derivative `p.derivative.comp (X - 1)` when
`p.natDegree ≤ ρ`. -/
theorem coeff_derivative_comp_X_sub_one {ρ : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ ρ) (m : ℕ) :
    (p.derivative.comp (X - 1)).coeff m =
      ∑ i ∈ Finset.Icc (m + 1) ρ,
        ((Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (i - m - 1) : ℝ))) *
          (-1 : ℝ) ^ (i - m - 1) * p.coeff i := by
  have hderiv : p.derivative =
      ∑ i ∈ Finset.range (ρ + 1), C ((i : ℝ) * p.coeff i) * X ^ (i - 1) := by
    conv_lhs => rw [poly_eq_sum_range_of_natDegree_le_aux hp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with _ | k
    · simp
    · simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
        Nat.add_sub_cancel, map_mul, map_natCast]
      ring
  have hcomp : p.derivative.comp (X - 1) =
      ∑ i ∈ Finset.range (ρ + 1), C ((i : ℝ) * p.coeff i) * (X - 1) ^ (i - 1) := by
    conv_lhs => rw [hderiv]
    simp [sum_comp, mul_comp, pow_comp]
  rw [hcomp, finsetSum_coeff]
  have hfilter : ∑ i ∈ Finset.range (ρ + 1),
      (C ((i : ℝ) * p.coeff i) * (X - 1) ^ (i - 1)).coeff m =
      ∑ i ∈ (Finset.range (ρ + 1)).filter (fun i ↦ m + 1 ≤ i),
        (C ((i : ℝ) * p.coeff i) * (X - 1) ^ (i - 1)).coeff m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (ρ + 1)) (fun i ↦ m + 1 ≤ i)]
    have h0 : ∑ i ∈ (Finset.range (ρ + 1)).filter (fun i ↦ ¬ m + 1 ≤ i),
        (C ((i : ℝ) * p.coeff i) * (X - 1) ^ (i - 1)).coeff m = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : i ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_not_le (Finset.mem_filter.mp hi).2)
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp
      · rw [coeff_C_mul, coeff_X_sub_one_pow,
          Nat.choose_eq_zero_of_lt (by omega : i - 1 < m)]
        simp
    rw [h0, add_zero]
  have hset : (Finset.range (ρ + 1)).filter (fun i ↦ m + 1 ≤ i) = Finset.Icc (m + 1) ρ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hfilter, hset]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : m + 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [coeff_C_mul, coeff_X_sub_one_pow]
  have hchoose : (i : ℝ) * (Nat.choose (i - 1) m : ℝ) =
      (Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (i - m - 1) : ℝ)) := by
    have hm_le : m ≤ i - 1 := by omega
    have hfac := Nat.choose_mul_factorial_mul_factorial hm_le
    have hsub : i - 1 - m = i - m - 1 := by omega
    rw [hsub] at hfac
    have hi_fac : i * Nat.factorial (i - 1) = Nat.factorial i := by
      rcases i with _ | k
      · omega
      · exact Nat.mul_factorial_pred (Nat.succ_ne_zero k)
    have hm_pos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hrem_pos : (0 : ℝ) < Nat.factorial (i - m - 1) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [eq_div_iff (mul_pos hm_pos hrem_pos).ne']
    have h1 : (Nat.choose (i - 1) m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (i - m - 1) : ℝ) = (Nat.factorial (i - 1) : ℝ) := by
      exact_mod_cast hfac
    calc ((i : ℝ) * (Nat.choose (i - 1) m : ℝ)) *
          ((Nat.factorial m : ℝ) * (Nat.factorial (i - m - 1) : ℝ))
        = (i : ℝ) * ((Nat.choose (i - 1) m : ℝ) * (Nat.factorial m : ℝ) *
            (Nat.factorial (i - m - 1) : ℝ)) := by ring
      _ = (i : ℝ) * (Nat.factorial (i - 1) : ℝ) := by rw [h1]
      _ = (Nat.factorial i : ℝ) := by exact_mod_cast hi_fac
  have hpow_eq : i - 1 - m = i - m - 1 := by omega
  rw [hpow_eq]
  calc (i : ℝ) * p.coeff i * ((-1 : ℝ) ^ (i - m - 1) * (Nat.choose (i - 1) m : ℝ))
      = ((i : ℝ) * (Nat.choose (i - 1) m : ℝ)) * (-1 : ℝ) ^ (i - m - 1) * p.coeff i := by ring
    _ = ((Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial (i - m - 1) : ℝ))) *
          (-1 : ℝ) ^ (i - m - 1) * p.coeff i := by rw [hchoose]

/-- **Repaired Hankel SDP characterization of `IsPolyKinship ρ p`** (`ρ ≥ 1`). -/
theorem isPolyKinship_iff_exists_posSemidef {ρ : ℕ} (hρ : 1 ≤ ρ) {p : ℝ[X]} :
    IsPolyKinship ρ p ↔
      p.natDegree ≤ ρ ∧ p.coeff 0 = 1 ∧
        (∑ i ∈ Finset.range (ρ + 1), (-1 : ℝ) ^ i * p.coeff i = 0) ∧
        ∃ (Y₁ : Matrix (Fin ((ρ - 1) / 2 + 1)) (Fin ((ρ - 1) / 2 + 1)) ℝ)
          (Y₂ : Matrix (Fin (ρ / 2)) (Fin (ρ / 2)) ℝ),
          Y₁.PosSemidef ∧ Y₂.PosSemidef ∧
            ∀ m ≤ ρ - 1,
              (∑ i ∈ Finset.Icc (m + 1) ρ,
                ((Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) *
                  (Nat.factorial (i - m - 1) : ℝ))) * (-1 : ℝ) ^ (i - m - 1) * p.coeff i) =
              (Y₁ * Optimization.SumOfSquares.hankelSelector ((ρ - 1) / 2 + 1) m).trace +
                if m = 0 then 0 else
                  (Y₂ * Optimization.SumOfSquares.hankelSelector (ρ / 2) (m - 1)).trace := by
  have hdim : (ρ - 1 + 1) / 2 = ρ / 2 := by omega
  have hdeg_q : ∀ (hp : p.natDegree ≤ ρ), (p.derivative.comp (X - 1)).natDegree ≤ ρ - 1 := by
    intro hp
    have hX1 : (X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_X_sub_C 1).le
    have hd : p.derivative.natDegree ≤ ρ - 1 :=
      (natDegree_derivative_le (p := p)).trans (Nat.sub_le_sub_right hp 1)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hd hX1).trans (by simp))
  rw [isPolyKinship_iff]
  constructor
  · rintro ⟨hp_deg, hp0, hp1, hderiv⟩
    have hq_nonneg : ∀ u ≥ (0 : ℝ), 0 ≤ (p.derivative.comp (X - 1)).eval u := by
      intro u hu
      rw [eval_comp, eval_sub, eval_X, eval_one]
      exact hderiv (u - 1) (by linarith)
    have hq_mem : p.derivative.comp (X - 1) ∈
        Optimization.SumOfSquares.halfLineSOSCone 0 (ρ - 1) :=
      Optimization.SumOfSquares.mem_halfLineSOSCone_iff.mpr ⟨hdeg_q hp_deg, hq_nonneg⟩
    obtain ⟨Y₁, Y₂', hY₁, hY₂', _, hcoeff⟩ :=
      (Optimization.SumOfSquares.mem_halfLineSOSCone_zero_iff_exists_posSemidef (ρ - 1)
        (p.derivative.comp (X - 1))).mp hq_mem
    let Y₂ : Matrix (Fin (ρ / 2)) (Fin (ρ / 2)) ℝ :=
      Y₂'.submatrix (finCongr hdim.symm) (finCongr hdim.symm)
    refine ⟨hp_deg, by rw [coeff_zero_eq_eval_zero, hp0],
      (poly_eval_neg_one_eq_sum hp_deg).symm.trans hp1,
      Y₁, Y₂, hY₁, hY₂'.submatrix _, fun m hm ↦ ?_⟩
    rw [← coeff_derivative_comp_X_sub_one hp_deg m, hcoeff m hm]
    congr 1
    split_ifs with hm0
    · rfl
    · exact (trace_submatrix_hankel_eq hdim Y₂' (m - 1)).symm
  · rintro ⟨hp_deg, hp0, hp1, Y₁, Y₂, hY₁, hY₂, hcoeff⟩
    let Y₂' : Matrix (Fin ((ρ - 1 + 1) / 2)) (Fin ((ρ - 1 + 1) / 2)) ℝ :=
      Y₂.submatrix (finCongr hdim) (finCongr hdim)
    have hq_mem : p.derivative.comp (X - 1) ∈
        Optimization.SumOfSquares.halfLineSOSCone 0 (ρ - 1) := by
      rw [Optimization.SumOfSquares.mem_halfLineSOSCone_zero_iff_exists_posSemidef]
      refine ⟨Y₁, Y₂', hY₁, hY₂.submatrix _, hdeg_q hp_deg, fun m hm ↦ ?_⟩
      rw [coeff_derivative_comp_X_sub_one hp_deg m, hcoeff m hm]
      congr 1
      split_ifs with hm0
      · rfl
      · exact (trace_submatrix_hankel_eq hdim.symm Y₂ (m - 1)).symm
    have hq_nonneg := (Optimization.SumOfSquares.mem_halfLineSOSCone_iff.mp hq_mem).2
    refine ⟨hp_deg, by rw [← coeff_zero_eq_eval_zero, hp0],
      (poly_eval_neg_one_eq_sum hp_deg).trans hp1, fun z hz ↦ ?_⟩
    simpa [eval_comp] using hq_nonneg (z + 1) (by linarith)

/-- Counterexample showing that at `ρ = 3`, constraining only `m ≤ ρ - 2` (`m = 0, 1`) in the
Hankel SDP admits polynomials failing `IsPolyKinship 3` and drives `polyKinshipObj` below any
real bound `B`. -/
theorem erratum_eq_sol_poly_kinship_omitted_top_constraint (B : ℝ) :
    ∃ (p : ℝ[X]) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ) (Y₂ : Matrix (Fin 1) (Fin 1) ℝ),
      p.natDegree ≤ 3 ∧ p.coeff 0 = 1 ∧
        (∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * p.coeff i = 0) ∧
        Y₁.PosSemidef ∧ Y₂.PosSemidef ∧
        (∀ m ≤ 3 - 2,
          (∑ i ∈ Finset.Icc (m + 1) 3,
            ((Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) *
              (Nat.factorial (i - m - 1) : ℝ))) * (-1 : ℝ) ^ (i - m - 1) * p.coeff i) =
          (Y₁ * Optimization.SumOfSquares.hankelSelector 2 m).trace +
            if m = 0 then 0 else (Y₂ * Optimization.SumOfSquares.hankelSelector 1 (m - 1)).trace) ∧
        ¬ IsPolyKinship 3 p ∧ polyKinshipObj p < B := by
  let t : ℝ := max 12 (12 * (1 - B))
  have ht12 : 12 ≤ t := le_max_left _ _
  let p : ℝ[X] := (X + 1) - C t * (X + 1) ^ 2 + C t * (X + 1) ^ 3
  let v : Fin 2 → ℝ := ![1, -t]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec v v
  let Y₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hp_deg : p.natDegree ≤ 3 := by
    dsimp [p]
    have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by simp
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
      (hX1.trans (by omega))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega)))))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))))
  have hp0 : p.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [p]
  have hp1 : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * p.coeff i = 0 := by
    rw [← poly_eval_neg_one_eq_sum hp_deg]; simp [p]
  have hY₁ : Y₁.PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
  have hq : p.derivative.comp (X - 1) = C (3 * t) * X ^ 2 - C (2 * t) * X + 1 := by
    have hderiv : p.derivative = 1 - C (2 * t) * (X + 1) + C (3 * t) * (X + 1) ^ 2 := by
      dsimp [p]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_pow, derivative_X, derivative_one, add_zero, mul_one]
      apply Polynomial.funext; intro w; simp; ring
    rw [hderiv]
    apply Polynomial.funext; intro z; simp; ring
  have hgram :
      Optimization.SumOfSquares.uniGramPoly Y₁ = 1 - C (2 * t) * X + C (t ^ 2) * X ^ 2 := by
    rw [Optimization.SumOfSquares.uniGramPoly_vecMulVec]
    apply Polynomial.funext; intro z
    simp [Fin.sum_univ_two, v]; ring
  have hmatch : ∀ m ≤ 3 - 2,
      (∑ i ∈ Finset.Icc (m + 1) 3,
        ((Nat.factorial i : ℝ) / ((Nat.factorial m : ℝ) *
          (Nat.factorial (i - m - 1) : ℝ))) * (-1 : ℝ) ^ (i - m - 1) * p.coeff i) =
      (Y₁ * Optimization.SumOfSquares.hankelSelector 2 m).trace +
        if m = 0 then 0 else (Y₂ * Optimization.SumOfSquares.hankelSelector 1 (m - 1)).trace := by
    intro m hm
    rw [← coeff_derivative_comp_X_sub_one hp_deg m, hq,
      ← Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul, hgram]
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · simp
    · have hc1 : (C 3 * C t * X ^ 2).coeff 1 = 0 := by rw [← C_mul, coeff_C_mul_X_pow]; simp
      have hc2 : (C t ^ 2 * X ^ 2).coeff 1 = 0 := by rw [← C_pow, coeff_C_mul_X_pow]; simp
      simp [Y₂, hc1, hc2]; ring
  have hnkin : ¬ IsPolyKinship 3 p := by
    intro hk
    have hval := hk.derivative_eval_nonneg (z := -2 / 3) (by norm_num)
    have hev : p.derivative.eval (-2 / 3) = 1 - t / 3 := by
      have := congrArg (fun q : ℝ[X] ↦ q.eval (1 / 3)) hq
      rw [eval_comp] at this
      simp only [eval_sub, eval_X, eval_one, show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num,
        eval_add, eval_mul, eval_C, eval_pow] at this
      linarith
    rw [hev] at hval
    linarith
  have hobj : polyKinshipObj p < B := by
    rw [polyKinshipObj_def]
    have hev : (fun z : ℝ ↦ p.eval z) =
        fun z : ℝ ↦ (z + 1) - t * (z + 1) ^ 2 + t * (z + 1) ^ 3 := by
      ext z; simp [p]
    rw [hev, intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ u - t * u ^ 2 + t * u ^ 3) 1]
    simp only [neg_add_cancel, zero_add]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ u) volume 0 1 := continuous_id.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ t * u ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u : ℝ ↦ t * u ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      integral_id, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have ht_b : 12 * (1 - B) ≤ t := le_max_right _ _
    norm_num at *
    linarith
  exact ⟨p, Y₁, Y₂, hp_deg, hp0, hp1, hY₁, Matrix.PosSemidef.zero, hmatch, hnkin, hobj⟩

/-- Counterexample showing that replacing `m!` by `k!` in the binomial denominator evaluates at
`ρ = 3, m = 2, k = 1` on `p = (X + 1)^3` to `6` instead of the shifted-derivative coefficient
`3`. -/
theorem erratum_eq_sol_poly_kinship_factorial_typo :
    let p : ℝ[X] := (X + 1) ^ 3
    let literalRHS (k m : ℕ) : ℝ :=
      ∑ i ∈ Finset.Icc (m + 1) 3,
        ((Nat.factorial i : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (i - m - 1) : ℝ))) *
          (-1 : ℝ) ^ (i - m - 1) * p.coeff i
    IsPolyKinship 3 p ∧ (p.derivative.comp (X - 1)).coeff 2 = 3 ∧ literalRHS 1 2 = 6 := by
  refine ⟨isPolyKinship_X_add_one_cube le_rfl, ?_, ?_⟩
  · have hd : ((X + 1 : ℝ[X]) ^ 3).derivative = C 3 * (X + 1) ^ 2 := by
      simp only [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one]
      apply Polynomial.funext; intro z; simp
    have hcomp : (((X + 1 : ℝ[X]) ^ 3).derivative).comp (X - 1) = C 3 * X ^ 2 := by
      rw [hd]
      simp only [mul_comp, C_comp, pow_comp, add_comp, X_comp, one_comp, sub_add_cancel]
    rw [hcomp]; simp
  · have hc3 : ((X + 1 : ℝ[X]) ^ 3).coeff 3 = 1 := by
      have hexp : (X + 1 : ℝ[X]) ^ 3 = X ^ 3 + C 3 * X ^ 2 + C 3 * X + 1 := by
        apply Polynomial.funext; intro z; simp; ring
      rw [hexp]; simp [coeff_one]
    simp [hc3]
    norm_num

/-- Counterexample showing that defining `H_{k,m}(i, j) = 1` for `i + j = m + 1` uniformly for
`k = 1, 2` makes the `m = 0` constraint infeasible for the valid degree-`2` kinship polynomial
`(1/2)(X + 1) + (1/2)(X + 1)^2` under both 0-based (`i.1 + j.1 = m + 1`) and 1-based
(`(i.1 + 1) + (j.1 + 1) = m + 1`) matrix indexing. -/
theorem erratum_eq_sol_poly_kinship_hankel_indexing :
    let zeroBasedShiftedHankel (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i.1 + j.1 = m + 1 then 1 else 0
    let oneBasedShiftedHankel (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if (i.1 + 1) + (j.1 + 1) = m + 1 then 1 else 0
    let p : ℝ[X] := C (1 / 2) * (X + 1) + C (1 / 2) * (X + 1) ^ 2
    IsPolyKinship 2 p ∧
      (p.derivative.comp (X - 1)).coeff 0 = 1 / 2 ∧
      (∀ (Y₁ Y₂ : Matrix (Fin 1) (Fin 1) ℝ),
        (Y₁ * zeroBasedShiftedHankel 1 0).trace +
          (Y₂ * zeroBasedShiftedHankel 1 0).trace ≠ 1 / 2) ∧
      (∀ (n₁ n₂ : ℕ) (Y₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (Y₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
        (Y₁ * oneBasedShiftedHankel n₁ 0).trace +
          (Y₂ * oneBasedShiftedHankel n₂ 0).trace ≠ 1 / 2) := by
  intro zeroBasedShiftedHankel oneBasedShiftedHankel p
  have hp_deg : p.natDegree ≤ 2 := by
    dsimp [p]
    refine (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by simp))))
  have hp_deriv : p.derivative = C (1 / 2) + (X + 1) := by
    dsimp [p]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_X, derivative_one, add_zero, mul_one]
    apply Polynomial.funext; intro z; simp
  have hp : IsPolyKinship 2 p := by
    refine ⟨hp_deg, by simp [p]; norm_num, by simp [p], fun z hz ↦ ?_⟩
    rw [hp_deriv]; simp only [eval_add, eval_C, eval_X, eval_one]; linarith
  have hcoeff : (p.derivative.comp (X - 1)).coeff 0 = 1 / 2 := by
    rw [hp_deriv]; simp
  have hzero0 : zeroBasedShiftedHankel 1 0 = 0 := by
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp [zeroBasedShiftedHankel]
  have hzero1 : ∀ n : ℕ, oneBasedShiftedHankel n 0 = 0 := fun n ↦ by
    ext i j
    have hij : (i.1 + 1) + (j.1 + 1) ≠ 0 + 1 := by omega
    simp [oneBasedShiftedHankel, hij]
  refine ⟨hp, hcoeff, fun Y₁ Y₂ ↦ by simp [hzero0], fun n₁ n₂ Y₁ Y₂ ↦ by simp [hzero1]⟩

/-- Counterexample showing that omitting the `m - 1` shift on the second Hankel selector `H₂`
makes the valid degree-`3` polynomial kinship `(X + 1)^2` infeasible at `ρ = 3`. -/
theorem erratum_eq_sol_poly_kinship_unshifted_H2 :
    let p : ℝ[X] := (X + 1) ^ 2
    IsPolyKinship 3 p ∧
      ¬ ∃ (Y₁ : Matrix (Fin 2) (Fin 2) ℝ) (Y₂ : Matrix (Fin 1) (Fin 1) ℝ),
        Y₁.PosSemidef ∧ Y₂.PosSemidef ∧
          ∀ m ≤ 2, (p.derivative.comp (X - 1)).coeff m =
            (Y₁ * Optimization.SumOfSquares.hankelSelector 2 m).trace +
              (Y₂ * Optimization.SumOfSquares.hankelSelector 1 m).trace := by
  refine ⟨isPolyKinship_X_add_one_sq (by norm_num), ?_⟩
  rintro ⟨Y₁, Y₂, hY₁, hY₂, hm⟩
  have hd : ((X + 1 : ℝ[X]) ^ 2).derivative = C 2 * (X + 1) := by
    simp only [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one]
    apply Polynomial.funext; intro z; simp
  have hcomp : (((X + 1 : ℝ[X]) ^ 2).derivative).comp (X - 1) = C 2 * X := by
    rw [hd]
    simp only [mul_comp, C_comp, add_comp, X_comp, one_comp, sub_add_cancel]
  have hm0 : (0 : ℝ) = (Y₁ * Optimization.SumOfSquares.hankelSelector 2 0).trace +
      (Y₂ * Optimization.SumOfSquares.hankelSelector 1 0).trace := by
    have h := hm 0 (by norm_num)
    rw [hcomp] at h
    simpa [coeff_C_mul_X] using h
  have hm1 : (2 : ℝ) = (Y₁ * Optimization.SumOfSquares.hankelSelector 2 1).trace +
      (Y₂ * Optimization.SumOfSquares.hankelSelector 1 1).trace := by
    have h := hm 1 (by norm_num)
    rw [hcomp] at h
    simpa [coeff_C_mul_X] using h
  rw [← Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul,
    ← Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul] at hm0 hm1
  have htr0 : (Optimization.SumOfSquares.uniGramPoly Y₁).coeff 0 = Y₁ 0 0 := by
    rw [Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have htr20 : (Optimization.SumOfSquares.uniGramPoly Y₂).coeff 0 = Y₂ 0 0 := by
    rw [Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul]
    simp [Matrix.trace, Matrix.mul_apply]
  have htr1 : (Optimization.SumOfSquares.uniGramPoly Y₁).coeff 1 = Y₁ 0 1 + Y₁ 1 0 := by
    rw [Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have htr21 : (Optimization.SumOfSquares.uniGramPoly Y₂).coeff 1 = 0 := by
    rw [Optimization.SumOfSquares.coeff_uniGramPoly_eq_trace_mul,
      Optimization.SumOfSquares.hankelSelector_eq_zero_of_lt (by norm_num),
      Matrix.mul_zero, Matrix.trace_zero]
  rw [htr0, htr20] at hm0
  rw [htr1, htr21, add_zero] at hm1
  have hY1_nn : 0 ≤ Y₁ 0 0 := by
    have := hY₁.dotProduct_mulVec_nonneg ![1, 0]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
  have hY2_nn : 0 ≤ Y₂ 0 0 := by
    have := hY₂.dotProduct_mulVec_nonneg ![1]
    simpa [dotProduct, Matrix.mulVec] using this
  have h00 : Y₁ 0 0 = 0 := by linarith
  have hsymm : Y₁ 1 0 = Y₁ 0 1 := by
    have := congrFun (congrFun hY₁.isHermitian 1) 0
    exact (by simpa [Matrix.conjTranspose_apply, star_trivial] using this : Y₁ 0 1 = Y₁ 1 0).symm
  rw [hsymm] at hm1
  have h01 : Y₁ 0 1 = 1 := by linarith
  have hpos : 0 ≤ dotProduct ![((Y₁ 1 1 + 1) / (-2) : ℝ), 1]
      (Y₁ *ᵥ ![((Y₁ 1 1 + 1) / (-2) : ℝ), 1]) :=
    hY₁.dotProduct_mulVec_nonneg ![((Y₁ 1 1 + 1) / (-2) : ℝ), 1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h00, hsymm, h01, zero_mul, zero_add] at hpos
  linarith

end HankelSDP

end Papers.arxiv_2107_12593
