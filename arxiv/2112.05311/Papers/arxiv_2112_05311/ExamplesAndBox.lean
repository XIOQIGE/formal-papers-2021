module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Tomohiro Sogabe, "Adaptive
   projected SOR algorithms for nonnegative quadratic programming", arXiv:2112.05311,
   https://arxiv.org/abs/2112.05311. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05311.Defs

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Remark Examples, Preconditioning, Exact Solutions, Box PSOR, and Errata Witnesses

Additional mathematical results, remarks, and compiled-source discrepancy counterexamples from
Yuto Miyatake and Tomohiro Sogabe, *"Adaptive projected SOR algorithms for nonnegative quadratic
programming"* (`arXiv:2112.05311`, 2021):

1. **Remark 1: naive post-projected SOR**:
   `naivePsor_example1_repaired` and `naivePsor_example1_three` analyze the `2 × 2` coupled example
   showing non-stationarity at the true minimizer, strict violation of energy dissipation, and
   convergence to an `ω`-dependent fixed point; `naivePsor_example2_stagnation` establishes the
   `3 × 3` symmetric positive definite example, unique optimal solution `![4 / 5, 0, 4 / 5]`,
   first iterate, and exact `2`-cycle stagnation at `ω = 19 / 10`.
2. **Preconditioning remark (Section 3.1)**:
   `nqpObj_preconditioned`, `posSemidef_congruence`, `posSemidef_congruence_iff`,
   `posDef_congruence`, `posDef_congruence_iff`, and `isQPPrimalOpt_preconditioned_iff` for
   nonsingular congruences `Mᵀ * A * M`.
3. **Exact-solution RHS construction (Section 4.1 / Appendix B) and `(P1) ↔ (P2)` range**:
   `isQPPrimalOpt_exact_rhs` (`b = A *ᵥ xHat - y` with `xHat, y ≥ 0`, `xHat ⬝ᵥ y = 0`),
   `exists_mulVec_eq_of_transpose_mul_self`, and `exists_nls_equiv_nqp_of_posSemidef_iff`
   characterizing when a positive semidefinite `(P1)` converts to `(P2)` (`b ∈ range (A *ᵥ ·)`).
4. **Box-constrained `[0, 1]` PSOR (Section 4.3)**:
   `boxFeasibleSet`, `convex_boxFeasibleSet`, `boxClamp`, `boxClamp_def`, `boxClamp_eq_projIcc`,
   `zero_le_boxClamp`, `boxClamp_le_one`, `boxClamp_eq_self_iff`, `boxPsorSingleStep`,
   `boxPsorStep`, `boxPsorStep_apply`, `boxPsorStep_mem`, `qpObj_boxPsorSingleStep_sub_le`,
   `qpObj_boxPsorStep_sub_le`, `nqpObj_boxPsorStep_le`, and `boxPsorStep_eq_self_iff_isMinOn`.
5. **Compiled-source discrepancy counterexamples**:
   `erratum_thm1_fixed_instance_converges_at_two`, `erratum_naive_example1_actual_rhs`,
   `erratum_thm2_spsd_empty_solution_diverges`, and `erratum_p1_to_p2_unbounded_counterexample`.

## Source correspondence

`draft_nqp.tex` (`arXiv:2112.05311`):

- L266–315 (`\label{naive:psor}`, Remark 1): `naivePsor_example1_repaired`,
  `naivePsor_example1_three`, `naivePsor_example2_stagnation`.
- L480–493 (Preconditioning Remark): `nqpObj_preconditioned`, `posSemidef_congruence`,
  `posSemidef_congruence_iff`, `posDef_congruence`, `posDef_congruence_iff`,
  `isQPPrimalOpt_preconditioned_iff`.
- L777–779, L1028–1038 (Exact solution RHS) and L159–160 (`(P1) ↔ (P2)` conversion):
  `isQPPrimalOpt_exact_rhs`, `exists_mulVec_eq_of_transpose_mul_self`,
  `exists_nls_equiv_nqp_of_posSemidef_iff`.
- L845 (Box-constrained `[0, 1]` PSOR): `boxFeasibleSet`, `boxClamp`, `boxClamp_eq_projIcc`,
  `boxPsorSingleStep`, `boxPsorStep`, `boxPsorStep_mem`, `qpObj_boxPsorSingleStep_sub_le`,
  `qpObj_boxPsorStep_sub_le`, `nqpObj_boxPsorStep_le`, `boxPsorStep_eq_self_iff_isMinOn`.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source statement discrepancies witnessed by
`erratum_thm1_fixed_instance_converges_at_two`, `erratum_naive_example1_actual_rhs`,
`erratum_thm2_spsd_empty_solution_diverges`, and `erratum_p1_to_p2_unbounded_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05311

open Filter Matrix Set
open scoped BigOperators Topology

/-! ### Remark 1: Naive Post-Projected SOR Examples -/

section NaivePSORExamples

private lemma naivePsorStep_apply {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    naivePsorStep A b ω x i = max (sorStep A b ω x i) 0 := rfl

private lemma filter_lt_0_fin2 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
private lemma filter_gt_0_fin2 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
private lemma filter_lt_1_fin2 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
private lemma filter_gt_1_fin2 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide

private lemma filter_lt_0_fin3 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
private lemma filter_gt_0_fin3 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
private lemma filter_lt_1_fin3 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
private lemma filter_gt_1_fin3 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
private lemma filter_lt_2_fin3 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
private lemma filter_gt_2_fin3 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide

private def ex1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![-1, 2]]

private lemma ex1Matrix_posDef : ex1Matrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ex1Matrix]
  · have hquad : star x ⬝ᵥ (ex1Matrix *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [ex1Matrix, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]

private lemma ex1_sorStep_apply (b x : Fin 2 → ℝ) (ω : ℝ) :
    sorStep ex1Matrix b ω x =
      ![(1 - ω) * x 0 + (ω / 2) * (b 0 + x 1),
        (1 - ω) * x 1 + (ω / 2) * (b 1 + ((1 - ω) * x 0 + (ω / 2) * (b 0 + x 1)))] := by
  have hs0 : sorStep ex1Matrix b ω x 0 =
      (1 - ω) * x 0 + (ω / 2) * (b 0 + x 1) := by
    rw [sorStep_apply, filter_lt_0_fin2, filter_gt_0_fin2]
    simp only [Finset.sum_empty, Finset.sum_singleton, sub_zero, ex1Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hs1 : sorStep ex1Matrix b ω x 1 =
      (1 - ω) * x 1 + (ω / 2) * (b 1 + ((1 - ω) * x 0 + (ω / 2) * (b 0 + x 1))) := by
    rw [sorStep_apply, filter_lt_1_fin2, filter_gt_1_fin2, Finset.sum_singleton,
      Finset.sum_empty, hs0]
    simp only [sub_zero, ex1Matrix, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  ext i; fin_cases i <;> simp [hs0, hs1]

private lemma ex1_scale_summary {c : ℝ} (hc : 0 < c) :
    let b : Fin 2 → ℝ := ![-c, c]
    let xStar : Fin 2 → ℝ := ![0, c / 2]
    (∀ x : Fin 2 → ℝ,
      Optimization.IsQPPrimalOpt ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ↔ x = xStar) ∧
      (∀ ω : ℝ, 0 < ω → naivePsorStep ex1Matrix b ω xStar ≠ xStar) ∧
      nqpObj ex1Matrix b xStar < nqpObj ex1Matrix b (naivePsorStep ex1Matrix b 1 xStar) ∧
      ∀ ω : ℝ, 0 < ω → ω < 2 →
        let xLim : Fin 2 → ℝ := ![0, c * (2 - ω) / (4 - ω)]
        (∀ x : Fin 2 → ℝ, naivePsorStep ex1Matrix b ω x = x ↔ x = xLim) ∧
        Tendsto (naivePsorIter ex1Matrix b ω xStar) atTop (𝓝 xLim) := by
  intro b xStar
  let lam : Fin 2 → ℝ := ![c / 2, 0]
  have hkkt : Optimization.IsQPKKT ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar lam := by
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.transpose_neg, Matrix.transpose_one,
      Pi.neg_apply, Pi.zero_apply, neg_nonpos, sub_zero, mul_neg, neg_eq_zero]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [xStar]; linarith
    · fin_cases i <;> simp [lam]; linarith
    · fin_cases i <;> simp [xStar, lam]
    · rw [funext_iff, Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ex1Matrix, Matrix.of_apply, b, xStar, lam, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> ring
  have hopt : Optimization.IsQPPrimalOpt ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 xStar :=
    Optimization.isQPPrimalOpt_of_isQPKKT ex1Matrix_posDef.posSemidef hkkt
  have huniq : ∀ x : Fin 2 → ℝ,
      Optimization.IsQPPrimalOpt ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ↔ x = xStar :=
    fun x ↦ ⟨fun hx ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef ex1Matrix_posDef hx hopt,
      fun hx ↦ hx ▸ hopt⟩
  have hstep_zero : ∀ ω y : ℝ, 0 < ω → ω < 2 → 0 ≤ y → y ≤ c →
      naivePsorStep ex1Matrix b ω ![0, y] =
        ![0, (1 - ω / 2) ^ 2 * y + c * ω * (2 - ω) / 4] := by
    intro ω y hω0 hω2 hy0 hyc
    have h0le : (ω / 2) * (-c + y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h1nn : 0 ≤ (1 - ω / 2) ^ 2 * y + c * ω * (2 - ω) / 4 :=
      add_nonneg (mul_nonneg (sq_nonneg _) hy0)
        (div_nonneg (mul_nonneg (mul_nonneg hc.le hω0.le) (by linarith)) (by norm_num))
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [naivePsorStep_apply, ex1_sorStep_apply]; simpa [b] using h0le
    · rw [naivePsorStep_apply, ex1_sorStep_apply]
      simp only [b, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      have hid : (1 - ω) * y + (ω / 2) * (c + (ω / 2) * (-c + y)) =
          (1 - ω / 2) ^ 2 * y + c * ω * (2 - ω) / 4 := by ring
      rw [hid, max_eq_left h1nn]
  have hnot_fix : ∀ ω : ℝ, 0 < ω → naivePsorStep ex1Matrix b ω xStar ≠ xStar := by
    intro ω hω0 hfix
    have h1 := congrFun hfix 1
    rw [naivePsorStep_apply, ex1_sorStep_apply] at h1
    simp only [xStar, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hs1 : (1 - ω) * (c / 2) + (ω / 2) * (c + ((1 - ω) * 0 + (ω / 2) * (-c + c / 2))) =
        c / 2 - c * ω ^ 2 / 8 := by ring
    have hlt : max (c / 2 - c * ω ^ 2 / 8) 0 < c / 2 :=
      max_lt (by nlinarith [sq_pos_of_pos hω0]) (by linarith)
    linarith [hs1 ▸ h1]
  have hincr :
      nqpObj ex1Matrix b xStar < nqpObj ex1Matrix b (naivePsorStep ex1Matrix b 1 xStar) := by
    have hstep1 : naivePsorStep ex1Matrix b 1 xStar = ![0, 3 * c / 8] := by
      rw [hstep_zero 1 (c / 2) one_pos (by norm_num) (by linarith) (by linarith)]
      ext i; fin_cases i
      · simp
      · simp; ring
    rw [nqpObj_def, nqpObj_def]
    refine Optimization.qpObj_lt_of_isQPPrimalOpt_of_posDef ex1Matrix_posDef hopt ?_ ?_
    · rw [Optimization.isQPFeasible_iff]
      intro i; rw [hstep1]
      fin_cases i
      · simp [mulVec, dotProduct]
      · simp [mulVec, dotProduct]; linarith
    · intro heq
      have h1 := congrFun heq 1
      rw [hstep1] at h1
      simp only [xStar, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linarith
  refine ⟨huniq, hnot_fix, hincr, fun ω hω0 hω2 ↦ ?_⟩
  let xLim : Fin 2 → ℝ := ![0, c * (2 - ω) / (4 - ω)]
  have h4ω : 4 - ω ≠ 0 := by linarith
  have hfixed_iff : ∀ x : Fin 2 → ℝ, naivePsorStep ex1Matrix b ω x = x ↔ x = xLim := by
    intro x
    constructor
    · intro hfix
      have hx0_nn : 0 ≤ x 0 := by
        rw [← congrFun hfix 0, naivePsorStep_apply]; exact le_max_right _ _
      have hx1_nn : 0 ≤ x 1 := by
        rw [← congrFun hfix 1, naivePsorStep_apply]; exact le_max_right _ _
      have h0eq := congrFun hfix 0
      have h1eq := congrFun hfix 1
      rw [naivePsorStep_apply, ex1_sorStep_apply] at h0eq h1eq
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0eq h1eq
      rcases eq_or_lt_of_le hx0_nn with hx0_0 | hx0_pos
      · have hx1_le : x 1 ≤ c := by
          have hle := le_max_left ((1 - ω) * x 0 + (ω / 2) * (-c + x 1)) 0
          rw [h0eq, ← hx0_0] at hle
          have hmul : (ω / 2) * (-c + x 1) ≤ 0 := by linarith
          have hadd : -c + x 1 ≤ 0 := nonpos_of_mul_nonpos_right hmul (by linarith)
          linarith
        have hx_eq : x = ![0, x 1] := by ext i; fin_cases i <;> [exact hx0_0.symm; rfl]
        have hstep_x : naivePsorStep ex1Matrix b ω x =
            ![0, (1 - ω / 2) ^ 2 * x 1 + c * ω * (2 - ω) / 4] := by
          conv_lhs => rw [hx_eq]
          exact hstep_zero ω (x 1) hω0 hω2 hx1_nn hx1_le
        have hx1_eq : x 1 = (1 - ω / 2) ^ 2 * x 1 + c * ω * (2 - ω) / 4 :=
          (congrFun (hstep_x.symm.trans hfix) 1).symm
        have hsolve : (ω * (4 - ω) / 4) * x 1 = c * ω * (2 - ω) / 4 := by linarith
        have hx1_val : x 1 = c * (2 - ω) / (4 - ω) := by
          have hden : ω * (4 - ω) / 4 ≠ 0 :=
            (div_pos (mul_pos hω0 (by linarith)) (by norm_num)).ne'
          field_simp [h4ω] at hsolve ⊢; linarith
        ext i; fin_cases i <;> [exact hx0_0.symm; exact hx1_val]
      · have hs0_eq : (1 - ω) * x 0 + (ω / 2) * (-c + x 1) = x 0 := by
          rcases lt_or_ge ((1 - ω) * x 0 + (ω / 2) * (-c + x 1)) 0 with hlt | hge
          · rw [max_eq_right hlt.le] at h0eq; linarith
          · rwa [max_eq_left hge] at h0eq
        have hx1_eq : x 1 = 2 * x 0 + c := by
          have hprod : ω * (x 0 - (-c + x 1) / 2) = 0 := by linarith
          have := (mul_eq_zero.mp hprod).resolve_left hω0.ne'
          linarith
        have hs1_eq : (1 - ω) * x 1 + (ω / 2) * (c + x 0) = x 1 := by
          have hsub : (1 - ω) * x 1 + (ω / 2) * (c + ((1 - ω) * x 0 + (ω / 2) * (-c + x 1))) =
              (1 - ω) * x 1 + (ω / 2) * (c + x 0) := by rw [hs0_eq]
          rw [hsub] at h1eq
          rcases lt_or_ge ((1 - ω) * x 1 + (ω / 2) * (c + x 0)) 0 with hlt | hge
          · rw [max_eq_right hlt.le] at h1eq; linarith
          · rwa [max_eq_left hge] at h1eq
        have hprod2 : ω * (x 1 - (c + x 0) / 2) = 0 := by linarith
        have := (mul_eq_zero.mp hprod2).resolve_left hω0.ne'
        linarith
    · rintro rfl
      have hy0 : 0 ≤ c * (2 - ω) / (4 - ω) :=
        div_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)
      have hyc : c * (2 - ω) / (4 - ω) ≤ c := by
        rw [div_le_iff₀ (by linarith : 0 < 4 - ω)]; nlinarith
      rw [hstep_zero ω (c * (2 - ω) / (4 - ω)) hω0 hω2 hy0 hyc]
      ext i; fin_cases i
      · simp [xLim]
      · simp [xLim]; field_simp [h4ω]; ring
  have hlim : Tendsto (naivePsorIter ex1Matrix b ω xStar) atTop (𝓝 xLim) := by
    let r : ℝ := (1 - ω / 2) ^ 2
    let yLim : ℝ := c * (2 - ω) / (4 - ω)
    have hr1 : r < 1 := by dsimp [r]; nlinarith
    have hinv : ∀ k : ℕ, 0 ≤ naivePsorIter ex1Matrix b ω xStar k 1 ∧
        naivePsorIter ex1Matrix b ω xStar k 1 ≤ c ∧
        naivePsorIter ex1Matrix b ω xStar k = ![0, yLim + r ^ k * (c / 2 - yLim)] := by
      intro k
      induction k with
      | zero =>
        refine ⟨by simp [xStar]; linarith, by simp [xStar]; linarith, ?_⟩
        ext i; fin_cases i <;> simp [xStar]
      | succ k ih =>
        obtain ⟨hk0, hkc, hkeq⟩ := ih
        rw [naivePsorIter_succ, hkeq]
        have hstep := hstep_zero ω (yLim + r ^ k * (c / 2 - yLim)) hω0 hω2
          (by simpa [hkeq] using hk0) (by simpa [hkeq] using hkc)
        have hrecur : (1 - ω / 2) ^ 2 * (yLim + r ^ k * (c / 2 - yLim)) +
            c * ω * (2 - ω) / 4 = yLim + r ^ (k + 1) * (c / 2 - yLim) := by
          have hfp : r * yLim + c * ω * (2 - ω) / 4 = yLim := by
            dsimp [r, yLim]; field_simp [h4ω]; ring
          calc (1 - ω / 2) ^ 2 * (yLim + r ^ k * (c / 2 - yLim)) + c * ω * (2 - ω) / 4
              = (r * yLim + c * ω * (2 - ω) / 4) + (r * r ^ k) * (c / 2 - yLim) := by
                dsimp [r]; ring
            _ = yLim + r ^ (k + 1) * (c / 2 - yLim) := by rw [hfp, pow_succ']
        rw [hstep, hrecur]
        have hnn : 0 ≤ yLim + r ^ (k + 1) * (c / 2 - yLim) := by
          rw [← hrecur]
          exact add_nonneg (mul_nonneg (sq_nonneg _) (by simpa [hkeq] using hk0))
            (div_nonneg (mul_nonneg (mul_nonneg hc.le hω0.le) (by linarith)) (by norm_num))
        have hlec : yLim + r ^ (k + 1) * (c / 2 - yLim) ≤ c := by
          rw [← hrecur]
          have hle1 : (1 - ω / 2) ^ 2 * (yLim + r ^ k * (c / 2 - yLim)) ≤
              (1 - ω / 2) ^ 2 * c :=
            mul_le_mul_of_nonneg_left (by simpa [hkeq] using hkc) (sq_nonneg _)
          nlinarith
        exact ⟨by simpa using hnn, by simpa using hlec, rfl⟩
    have hpow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hr1
    have h0 : Tendsto (fun k : ℕ ↦ naivePsorIter ex1Matrix b ω xStar k 0) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ naivePsorIter ex1Matrix b ω xStar k 0) = fun _ ↦ 0 := by
        ext k; rw [(hinv k).2.2]; rfl
      rw [heq]; exact tendsto_const_nhds
    have h1 : Tendsto (fun k : ℕ ↦ naivePsorIter ex1Matrix b ω xStar k 1) atTop (𝓝 yLim) := by
      have heq : (fun k : ℕ ↦ naivePsorIter ex1Matrix b ω xStar k 1) =
          fun k ↦ yLim + r ^ k * (c / 2 - yLim) := by
        ext k; rw [(hinv k).2.2]; rfl
      rw [heq]; simpa using tendsto_const_nhds.add (hpow.mul_const (c / 2 - yLim))
    rw [tendsto_pi_nhds]
    intro i; fin_cases i <;> [simpa [xLim] using h0; simpa [xLim, yLim] using h1]
  exact ⟨hfixed_iff, hlim⟩

/-- Repaired Remark 1 (`\label{naive:psor}`, Example 1): on `Matrix.of ![![2, -1], ![-1, 2]]`
and `b = ![-2, 2]`, `A` is positive definite, `xStar = ![0, 1]` is the unique primal minimizer,
`naivePsorStep A b ω` fails to fix `xStar` for every `ω > 0`, `naivePsorStep A b 1 xStar`
strictly increases `nqpObj A b`, and for `0 < ω < 2` the unique fixed point of
`naivePsorStep A b ω` on `nonnegOrthant (Fin 2)` is `![0, 2 * (2 - ω) / (4 - ω)]`, to which
`naivePsorIter A b ω xStar` converges. -/
theorem naivePsor_example1_repaired :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let b : Fin 2 → ℝ := ![-2, 2]
    let xStar : Fin 2 → ℝ := ![0, 1]
    A.PosDef ∧
      (∀ x : Fin 2 → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ↔
        x = xStar) ∧
      (∀ ω : ℝ, 0 < ω → naivePsorStep A b ω xStar ≠ xStar) ∧
      nqpObj A b xStar < nqpObj A b (naivePsorStep A b 1 xStar) ∧
      ∀ ω : ℝ, 0 < ω → ω < 2 →
        let xLim : Fin 2 → ℝ := ![0, 2 * (2 - ω) / (4 - ω)]
        (∀ x : Fin 2 → ℝ, x ∈ nonnegOrthant (Fin 2) →
          (naivePsorStep A b ω x = x ↔ x = xLim)) ∧
        Tendsto (naivePsorIter A b ω xStar) atTop (𝓝 xLim) := by
  have h := ex1_scale_summary (c := 2) (by norm_num)
  have hb : (![-2, 2] : Fin 2 → ℝ) = ![-(2 : ℝ), 2] := rfl
  have hx : (![0, 1] : Fin 2 → ℝ) = ![0, (2 : ℝ) / 2] := by norm_num
  refine ⟨ex1Matrix_posDef, ?_, ?_, ?_, ?_⟩
  · simpa [ex1Matrix, hb, hx] using h.1
  · simpa [ex1Matrix, hb, hx] using h.2.1
  · simpa [ex1Matrix, hb, hx] using h.2.2.1
  · intro ω hω0 hω2
    have hω := h.2.2.2 ω hω0 hω2
    exact ⟨fun x _ ↦ by simpa [ex1Matrix, hb] using hω.1 x,
      by simpa [ex1Matrix, hb, hx] using hω.2⟩

/-- Scaled Remark 1 variant with `b = ![-3, 3]`, matching the paper's
closed-form limit formula `![0, 3 * (2 - ω) / (4 - ω)]` for `0 < ω < 2`. -/
theorem naivePsor_example1_three :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let b : Fin 2 → ℝ := ![-3, 3]
    let xStar : Fin 2 → ℝ := ![0, 3 / 2]
    (∀ x : Fin 2 → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ↔
      x = xStar) ∧
      (∀ ω : ℝ, 0 < ω → naivePsorStep A b ω xStar ≠ xStar) ∧
      nqpObj A b xStar < nqpObj A b (naivePsorStep A b 1 xStar) ∧
      ∀ ω : ℝ, 0 < ω → ω < 2 →
        let xLim : Fin 2 → ℝ := ![0, 3 * (2 - ω) / (4 - ω)]
        (∀ x : Fin 2 → ℝ, x ∈ nonnegOrthant (Fin 2) →
          (naivePsorStep A b ω x = x ↔ x = xLim)) ∧
        Tendsto (naivePsorIter A b ω xStar) atTop (𝓝 xLim) := by
  have h := ex1_scale_summary (c := 3) (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, fun ω hω0 hω2 ↦
    ⟨fun x _ ↦ (h.2.2.2 ω hω0 hω2).1 x, (h.2.2.2 ω hω0 hω2).2⟩⟩

private noncomputable def ex2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, 1 / 2], ![-1, 2, -1], ![1 / 2, -1, 2]]

private lemma ex2Matrix_posDef : ex2Matrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ex2Matrix]
  · have hquad : star x ⬝ᵥ (ex2Matrix *ᵥ x) =
        (x 0 - x 1 + x 2 / 2) ^ 2 + x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 +
          (1 / 2 : ℝ) * (x 1 - x 2) ^ 2 + (5 / 4 : ℝ) * x 2 ^ 2 := by
      simp [ex2Matrix, dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_nonneg (x 0 - x 1 + x 2 / 2), sq_nonneg (x 1), sq_nonneg (x 1 - x 2),
        sq_nonneg (x 2), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (x 0 - x 1 + x 2 / 2), sq_nonneg (x 0), sq_nonneg (x 1 - x 2),
        sq_nonneg (x 2), sq_pos_of_ne_zero h1]
    · nlinarith [sq_nonneg (x 0 - x 1 + x 2 / 2), sq_nonneg (x 0), sq_nonneg (x 1),
        sq_nonneg (x 1 - x 2), sq_pos_of_ne_zero h2]

private lemma ex2_sorStep_eval (b x : Fin 3 → ℝ) (ω : ℝ) :
    let y₀ := (1 - ω) * x 0 + (ω / 2) * (b 0 - (-x 1 + (1 / 2 : ℝ) * x 2))
    let y₁ := (1 - ω) * x 1 + (ω / 2) * (b 1 - (-y₀ - x 2))
    let y₂ := (1 - ω) * x 2 + (ω / 2) * (b 2 - ((1 / 2 : ℝ) * y₀ - y₁))
    sorStep ex2Matrix b ω x = ![y₀, y₁, y₂] := by
  intro y₀ y₁ y₂
  have hs0 : sorStep ex2Matrix b ω x 0 = y₀ := by
    rw [sorStep_apply, filter_lt_0_fin3, filter_gt_0_fin3]
    simp only [Finset.sum_empty, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), sub_zero]
    norm_num [ex2Matrix]; dsimp [y₀]
  have hs1 : sorStep ex2Matrix b ω x 1 = y₁ := by
    rw [sorStep_apply, filter_lt_1_fin3, filter_gt_1_fin3, Finset.sum_singleton,
      Finset.sum_singleton, hs0]
    norm_num [ex2Matrix]; dsimp [y₁, y₀]; ring
  have hs2 : sorStep ex2Matrix b ω x 2 = y₂ := by
    rw [sorStep_apply, filter_lt_2_fin3, filter_gt_2_fin3,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_empty, sub_zero, hs0, hs1]
    norm_num [ex2Matrix]; dsimp [y₂, y₁, y₀]; ring
  ext i; fin_cases i <;> simp [hs0, hs1, hs2]

/-- Remark 1 (`\label{naive:psor}`, Example 2): for
`Matrix.of ![![2, -1, 1 / 2], ![-1, 2, -1], ![1 / 2, -1, 2]]` and `b = ![2, -2, 2]`, `A` is
positive definite, `xStar = ![4/5, 0, 4/5]` is the unique primal optimal solution,
`naivePsorIter A b ω 0 1` equals `![ω, 0, (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2)]` for
`0 < ω < 2`, and at `ω = 19 / 10` the trajectory enters an exact `2`-cycle alternating between `0`
and the step-`1` point, hence fails to converge. -/
theorem naivePsor_example2_stagnation :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2, -1, 1 / 2], ![-1, 2, -1], ![1 / 2, -1, 2]]
    let b : Fin 3 → ℝ := ![2, -2, 2]
    let xStar : Fin 3 → ℝ := ![4 / 5, 0, 4 / 5]
    A.PosDef ∧
      (∀ x : Fin 3 → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 x ↔
        x = xStar) ∧
      (∀ ω : ℝ, 0 < ω → ω < 2 →
        naivePsorIter A b ω 0 1 =
          ![ω, 0, (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2)]) ∧
      (∀ k : ℕ,
        naivePsorIter A b (19 / 10) 0 (2 * k) = 0 ∧
        naivePsorIter A b (19 / 10) 0 (2 * k + 1) =
          ![19 / 10, 0, (19 / 20) * (2 - 3 * (19 / 10) / 2 + (19 / 10) ^ 2 / 2)]) ∧
      ¬ ∃ L : Fin 3 → ℝ, Tendsto (naivePsorIter A b (19 / 10) 0) atTop (𝓝 L) := by
  let b : Fin 3 → ℝ := ![2, -2, 2]
  let xStar : Fin 3 → ℝ := ![4 / 5, 0, 4 / 5]
  let lam : Fin 3 → ℝ := ![0, 2 / 5, 0]
  have hkkt : Optimization.IsQPKKT ex2Matrix (-b) (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 xStar lam := by
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.transpose_neg, Matrix.transpose_one,
      Pi.neg_apply, Pi.zero_apply, neg_nonpos, sub_zero, mul_neg, neg_eq_zero]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [xStar] <;> norm_num
    · fin_cases i <;> [simp [lam]; (simp [lam]; norm_num); simp [lam]]
    · fin_cases i <;> simp [xStar, lam]
    · ext i; fin_cases i <;>
        (simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          b, xStar, lam]; simp [ex2Matrix]; norm_num)
  have hopt : Optimization.IsQPPrimalOpt ex2Matrix (-b) (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 xStar :=
    Optimization.isQPPrimalOpt_of_isQPKKT ex2Matrix_posDef.posSemidef hkkt
  have huniq : ∀ x : Fin 3 → ℝ,
      Optimization.IsQPPrimalOpt ex2Matrix (-b) (-1 : Matrix (Fin 3) (Fin 3) ℝ) 0 x ↔ x = xStar :=
    fun x ↦ ⟨fun hx ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef ex2Matrix_posDef hx hopt,
      fun hx ↦ hx ▸ hopt⟩
  have hstep0 : ∀ ω : ℝ, 0 < ω → ω < 2 →
      naivePsorIter ex2Matrix b ω 0 1 =
        ![ω, 0, (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2)] := by
    intro ω hω0 hω2
    rw [naivePsorIter_succ, naivePsorIter_zero]
    have hs := ex2_sorStep_eval b 0 ω
    dsimp only at hs
    have hb0 : b 0 = 2 := rfl
    have hb1 : b 1 = -2 := rfl
    have hb2 : b 2 = 2 := rfl
    have hstep_vec : sorStep ex2Matrix b ω 0 =
        ![ω, -(ω * (2 - ω) / 2), (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2)] := by
      rw [hs, hb0, hb1, hb2]
      simp only [Pi.zero_apply]
      congr 1; · ring
      congr 1; · ring
      congr 1; ring
    have h0 : sorStep ex2Matrix b ω 0 0 = ω := congrFun hstep_vec 0
    have h1 : sorStep ex2Matrix b ω 0 1 = -(ω * (2 - ω) / 2) := congrFun hstep_vec 1
    have h2 : sorStep ex2Matrix b ω 0 2 =
        (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2) := congrFun hstep_vec 2
    ext i; rw [naivePsorStep_apply]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · change max (sorStep ex2Matrix b ω 0 0) 0 = ω
      rw [h0]; simpa using hω0.le
    · change max (sorStep ex2Matrix b ω 0 1) 0 = 0
      rw [h1]
      exact max_eq_right
        (neg_nonpos.mpr (div_nonneg (mul_nonneg hω0.le (by linarith)) (by norm_num)))
    · change max (sorStep ex2Matrix b ω 0 2) 0 =
        (ω / 2) * (2 - 3 * ω / 2 + ω ^ 2 / 2)
      rw [h2]
      have hquad : 2 - 3 * ω / 2 + ω ^ 2 / 2 = (ω - 3 / 2) ^ 2 / 2 + 7 / 8 := by ring
      exact max_eq_left
        (mul_nonneg (by linarith) (by rw [hquad]; nlinarith [sq_nonneg (ω - 3 / 2)]))
    · omega
  let x₁ : Fin 3 → ℝ := ![19 / 10, 0, (19 / 20) * (2 - 3 * (19 / 10) / 2 + (19 / 10) ^ 2 / 2)]
  have hx₁ : naivePsorIter ex2Matrix b (19 / 10) 0 1 = x₁ := by
    simpa [x₁, (by norm_num : (19 / 10 : ℝ) / 2 = 19 / 20)] using
      hstep0 (19 / 10) (by norm_num) (by norm_num)
  have hstep_x₁ : naivePsorStep ex2Matrix b (19 / 10) x₁ = 0 := by
    have hs := ex2_sorStep_eval b x₁ (19 / 10)
    dsimp only at hs
    ext i; rw [naivePsorStep_apply, hs]; fin_cases i
    · simpa using (by norm_num [x₁, b] : (1 - 19 / 10) * x₁ 0 +
        (19 / 10 / 2) * (b 0 - (-x₁ 1 + 1 / 2 * x₁ 2)) ≤ 0)
    · simpa using (by norm_num [x₁, b] : (1 - 19 / 10) * x₁ 1 + (19 / 10 / 2) * (b 1 -
        (-((1 - 19 / 10) * x₁ 0 + (19 / 10 / 2) * (b 0 - (-x₁ 1 + 1 / 2 * x₁ 2))) - x₁ 2)) ≤ 0)
    · simpa using (by norm_num [x₁, b] : (1 - 19 / 10) * x₁ 2 + (19 / 10 / 2) * (b 2 -
        (1 / 2 * ((1 - 19 / 10) * x₁ 0 + (19 / 10 / 2) * (b 0 - (-x₁ 1 + 1 / 2 * x₁ 2))) -
        ((1 - 19 / 10) * x₁ 1 + (19 / 10 / 2) * (b 1 - (-((1 - 19 / 10) * x₁ 0 +
        (19 / 10 / 2) * (b 0 - (-x₁ 1 + 1 / 2 * x₁ 2))) - x₁ 2))))) ≤ 0)
  have hcycle : ∀ k : ℕ, naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k) = 0 ∧
      naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k + 1) = x₁ := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hx₁⟩
    | succ k ih =>
      have heven : naivePsorIter ex2Matrix b (19 / 10) 0 (2 * (k + 1)) = 0 := by
        rw [Nat.mul_succ, naivePsorIter_succ, ih.2, hstep_x₁]
      refine ⟨heven, ?_⟩
      rw [naivePsorIter_succ, heven]
      simpa [naivePsorIter_succ, naivePsorIter_zero] using hx₁
  have hdiv : ¬ ∃ L : Fin 3 → ℝ, Tendsto (naivePsorIter ex2Matrix b (19 / 10) 0) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    have hL0 : Tendsto (fun k : ℕ ↦ naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k) 0)
        atTop (𝓝 (L 0)) := (continuous_apply 0).continuousAt.tendsto.comp (hL.comp h2k)
    have hL1 : Tendsto (fun k : ℕ ↦ naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k + 1) 0)
        atTop (𝓝 (L 0)) := (continuous_apply 0).continuousAt.tendsto.comp (hL.comp h2k1)
    have hev : (fun k : ℕ ↦ naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k) 0) = fun _ ↦ 0 := by
      ext k; rw [(hcycle k).1]; rfl
    have hodd : (fun k : ℕ ↦ naivePsorIter ex2Matrix b (19 / 10) 0 (2 * k + 1) 0) =
        fun _ ↦ 19 / 10 := by
      ext k; rw [(hcycle k).2]; rfl
    rw [hev] at hL0; rw [hodd] at hL1
    have h0eq : L 0 = 0 := tendsto_nhds_unique hL0 tendsto_const_nhds
    have h1eq : L 0 = 19 / 10 := tendsto_nhds_unique hL1 tendsto_const_nhds
    norm_num [h0eq] at h1eq
  exact ⟨ex2Matrix_posDef, huniq, hstep0, hcycle, hdiv⟩

end NaivePSORExamples

/-! ### Preconditioning Remark -/

section Preconditioning

/-- Preconditioning identity for `nqpObj` under `x = M *ᵥ y`:
`nqpObj (Mᵀ * A * M) (Mᵀ *ᵥ b) y = nqpObj A b (M *ᵥ y)`. -/
theorem nqpObj_preconditioned {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (M : Matrix ι κ ℝ) (y : κ → ℝ) :
    nqpObj (Mᵀ * A * M) (Mᵀ *ᵥ b) y = nqpObj A b (M *ᵥ y) := by
  rw [nqpObj_eq, nqpObj_eq]
  have h1 : y ⬝ᵥ ((Mᵀ * A * M) *ᵥ y) = (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := by
    calc y ⬝ᵥ ((Mᵀ * A * M) *ᵥ y)
        = y ⬝ᵥ (Mᵀ *ᵥ (A *ᵥ (M *ᵥ y))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (y ᵥ* Mᵀ) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := Matrix.dotProduct_mulVec y Mᵀ (A *ᵥ (M *ᵥ y))
      _ = (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := by rw [Matrix.vecMul_transpose]
  have h2 : y ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ y) ⬝ᵥ b := by
    calc y ⬝ᵥ (Mᵀ *ᵥ b) = (y ᵥ* Mᵀ) ⬝ᵥ b := Matrix.dotProduct_mulVec y Mᵀ b
      _ = (M *ᵥ y) ⬝ᵥ b := by rw [Matrix.vecMul_transpose]
  rw [h1, h2]

/-- Congruence `Mᵀ * A * M` preserves positive semidefiniteness for any matrix `M`. -/
theorem posSemidef_congruence {ι κ : Type*} [Fintype ι] [Finite κ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (M : Matrix ι κ ℝ) :
    (Mᵀ * A * M).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same M

/-- Nonsingular congruence `Mᵀ * A * M` preserves positive semidefiniteness in both directions. -/
theorem posSemidef_congruence_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    (Mᵀ * A * M).PosSemidef ↔ A.PosSemidef := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := A) hU)

/-- Nonsingular congruence `Mᵀ * A * M` preserves positive definiteness (`IsUnit M.det`). -/
theorem posDef_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.PosDef) (hM : IsUnit M.det) :
    (Mᵀ * A * M).PosDef := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)

/-- Nonsingular congruence `Mᵀ * A * M` preserves positive definiteness in both directions. -/
theorem posDef_congruence_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hM : IsUnit M.det) :
    (Mᵀ * A * M).PosDef ↔ A.PosDef := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := A) hU)

/-- Preconditioning equivalence (Section 3.1 remark): for any nonsingular matrix `M`
(`IsUnit M.det`), `M *ᵥ y` is a global primal minimizer of `(P1)` iff `y` minimizes
`(1/2) yᵀ (Mᵀ A M) y - yᵀ (Mᵀ b)` subject to `M *ᵥ y ≥ 0`. -/
theorem isQPPrimalOpt_preconditioned_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (y : ι → ℝ) :
    Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 (M *ᵥ y) ↔
      Optimization.IsQPPrimalOpt (Mᵀ * A * M) (-(Mᵀ *ᵥ b)) (-M) 0 y := by
  have hfeas_iff : ∀ z : ι → ℝ,
      Optimization.IsQPFeasible (-1 : Matrix ι ι ℝ) 0 (M *ᵥ z) ↔
        Optimization.IsQPFeasible (-M) 0 z := fun z ↦ by
    simp only [Optimization.isQPFeasible_iff, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Pi.zero_apply]
  have hobj_eq : ∀ z : ι → ℝ,
      Optimization.qpObj (Mᵀ * A * M) (-(Mᵀ *ᵥ b)) z = Optimization.qpObj A (-b) (M *ᵥ z) :=
    fun z ↦ by simpa [nqpObj_def] using nqpObj_preconditioned A b M z
  rw [Optimization.isQPPrimalOpt_iff, Optimization.isQPPrimalOpt_iff]
  refine and_congr (hfeas_iff y) ⟨fun hmin z hz ↦ ?_, fun hmin q hq ↦ ?_⟩
  · rw [hobj_eq y, hobj_eq z]
    exact hmin (M *ᵥ z) ((hfeas_iff z).mpr hz)
  · let z : ι → ℝ := M⁻¹ *ᵥ q
    have hMz : M *ᵥ z = q := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    have hz : Optimization.IsQPFeasible (-M) 0 z := (hfeas_iff z).mp (hMz.symm ▸ hq)
    simpa [hobj_eq y, hobj_eq z, hMz] using hmin z hz

end Preconditioning

/-! ### Exact-Solution RHS Construction and `(P1) ↔ (P2)` Range Equivalence -/

section ExactRHSAndRange

/-- Section 4.1 / Appendix B exact-solution construction: when `A` is positive semidefinite,
`0 ≤ xHat`, `0 ≤ y`, and `xHat ⬝ᵥ y = 0`, setting `b := A *ᵥ xHat - y` makes `xHat` a global
primal optimal solution of `(P1)`. -/
theorem isQPPrimalOpt_exact_rhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {xHat y : ι → ℝ}
    (hx : ∀ i, 0 ≤ xHat i) (hy : ∀ i, 0 ≤ y i) (hxy : xHat ⬝ᵥ y = 0) :
    let b : ι → ℝ := A *ᵥ xHat - y
    Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xHat := by
  intro b
  refine Optimization.isQPPrimalOpt_of_isQPKKT hA (lam := y) ?_
  rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
  have hcomp_i : ∀ i : ι, xHat i * y i = 0 := by
    have hsum : ∑ i : ι, xHat i * y i = 0 := by simpa [dotProduct] using hxy
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hx j) (hy j)).mp hsum i (Finset.mem_univ i)
  refine ⟨fun i ↦ ?_, hy, fun i ↦ ?_, ?_⟩
  · simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
    exact hx i
  · simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, sub_zero,
      mul_neg, neg_eq_zero]
    rw [mul_comm]; exact hcomp_i i
  · ext i
    simp [b, Matrix.transpose_neg, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Whenever a symmetric positive semidefinite matrix `A` admits a rectangular factorization
`A = Cᵀ * C` and `b = Cᵀ *ᵥ d`, the vector `b` lies in `range (A *ᵥ ·)`. -/
theorem exists_mulVec_eq_of_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ) (C : Matrix κ ι ℝ) (d : κ → ℝ)
    (hCC : Cᵀ * C = A) (hCd : Cᵀ *ᵥ d = b) :
    ∃ u : ι → ℝ, A *ᵥ u = b := by
  classical
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have horth : ∀ z : ι → ℝ, A *ᵥ z = 0 → z ⬝ᵥ b = 0 := by
    intro z hz
    have hnorm : (C *ᵥ z) ⬝ᵥ (C *ᵥ z) = 0 := by
      calc (C *ᵥ z) ⬝ᵥ (C *ᵥ z) = (z ᵥ* Cᵀ) ⬝ᵥ (C *ᵥ z) := by rw [← Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ z)) := (Matrix.dotProduct_mulVec z Cᵀ (C *ᵥ z)).symm
        _ = z ⬝ᵥ ((Cᵀ * C) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ (A *ᵥ z) := by rw [hCC]
        _ = 0 := by rw [hz, dotProduct_zero]
    have hCz : C *ᵥ z = 0 := funext fun k ↦ by
      have hsum : ∑ k : κ, (C *ᵥ z) k ^ 2 = 0 := by simpa [dotProduct, sq] using hnorm
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg ((C *ᵥ z) j)).mp hsum k (Finset.mem_univ k))
    calc z ⬝ᵥ b = z ⬝ᵥ (Cᵀ *ᵥ d) := by rw [hCd]
      _ = (z ᵥ* Cᵀ) ⬝ᵥ d := Matrix.dotProduct_mulVec z Cᵀ d
      _ = (C *ᵥ z) ⬝ᵥ d := by rw [Matrix.vecMul_transpose]
      _ = 0 := by rw [hCz, zero_dotProduct]
  let c : ι → ℝ := Uᵀ *ᵥ b
  have hAU : ∀ v : ι → ℝ, A *ᵥ (U *ᵥ v) = U *ᵥ (Matrix.diagonal lam *ᵥ v) := fun v ↦ by
    calc A *ᵥ (U *ᵥ v) = (U * Matrix.diagonal lam * Uᵀ) *ᵥ (U *ᵥ v) := by rw [hspec]
      _ = ((U * Matrix.diagonal lam * Uᵀ) * U) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = ((U * Matrix.diagonal lam) * (Uᵀ * U)) *ᵥ v := by simp only [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal lam) *ᵥ v := by rw [hUtU, Matrix.mul_one]
      _ = U *ᵥ (Matrix.diagonal lam *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
  have hc_zero : ∀ i : ι, lam i = 0 → c i = 0 := by
    intro i hi
    let z : ι → ℝ := U *ᵥ Pi.single i 1
    have hdiag0 : Matrix.diagonal lam *ᵥ Pi.single i 1 = 0 := by
      ext j; by_cases hj : j = i <;> simp [Matrix.mulVec_diagonal, hj, hi]
    have hAz : A *ᵥ z = 0 := by dsimp [z]; rw [hAU, hdiag0, Matrix.mulVec_zero]
    have hcz : c i = z ⬝ᵥ b := by
      calc c i = Pi.single (M := fun _ : ι ↦ ℝ) i 1 ⬝ᵥ (Uᵀ *ᵥ b) := by simp [c]
        _ = (Pi.single i 1 ᵥ* Uᵀ) ⬝ᵥ b := Matrix.dotProduct_mulVec (Pi.single i 1) Uᵀ b
        _ = z ⬝ᵥ b := by rw [Matrix.vecMul_transpose]
    rw [hcz, horth z hAz]
  refine ⟨U *ᵥ (fun i ↦ if lam i = 0 then 0 else c i / lam i), ?_⟩
  calc A *ᵥ (U *ᵥ (fun i ↦ if lam i = 0 then 0 else c i / lam i))
      = U *ᵥ (Matrix.diagonal lam *ᵥ (fun i ↦ if lam i = 0 then 0 else c i / lam i)) := hAU _
    _ = U *ᵥ c := by
          congr 1; ext i; rw [Matrix.mulVec_diagonal]
          by_cases hi : lam i = 0
          · simp [hi, hc_zero i hi]
          · simp [hi, mul_div_cancel₀ _ hi]
    _ = (U * Uᵀ) *ᵥ b := by dsimp [c]; rw [Matrix.mulVec_mulVec]
    _ = b := by rw [hUU, Matrix.one_mulVec]

/-- Exact `(P1) ↔ (P2)` equivalence characterization for positive semidefinite `A`: `(P1)` with
data `(A, b)` converts to a square nonnegative constrained least squares problem `(P2)`
(`Cᵀ * C = A` and `Cᵀ *ᵥ d = b`) if and only if `b ∈ range (A *ᵥ ·)`. -/
theorem exists_nls_equiv_nqp_of_posSemidef_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ) :
    (∃ (C : Matrix ι ι ℝ) (d : ι → ℝ),
      Cᵀ * C = A ∧ Cᵀ *ᵥ d = b ∧
      (∀ y : ι → ℝ, nlsObj C d y = 2 * nqpObj A b y + d ⬝ᵥ d) ∧
      ∀ x : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x ↔
        (x ∈ nonnegOrthant ι ∧ IsMinOn (nlsObj C d) (nonnegOrthant ι) x)) ↔
      ∃ u : ι → ℝ, A *ᵥ u = b := by
  constructor
  · rintro ⟨C, d, hCC, hCd, _⟩
    exact exists_mulVec_eq_of_transpose_mul_self hA b C d hCC hCd
  · rintro ⟨u, hu⟩
    let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
    let Dsqrt : Matrix ι ι ℝ :=
      Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))
    let C : Matrix ι ι ℝ := Dsqrt * Uᵀ
    have hCC : Cᵀ * C = A := by
      have hDD : Dsqrt * Dsqrt = Matrix.diagonal hA.isHermitian.eigenvalues := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
      have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
          hA.isHermitian.spectral_theorem
      have hDt : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
      calc Cᵀ * C = (U * Dsqrtᵀ) * (Dsqrt * Uᵀ) := by
            dsimp [C]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = U * (Dsqrt * Dsqrt) * Uᵀ := by
            rw [hDt]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by rw [hDD]
        _ = A := hspec.symm
    let d : ι → ℝ := C *ᵥ u
    have hCd : Cᵀ *ᵥ d = b := by dsimp [d]; rw [Matrix.mulVec_mulVec, hCC, hu]
    refine ⟨C, d, hCC, hCd, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [nlsObj_eq_two_mul_nqpObj, hCC, hCd]
    · rw [isMinOn_nlsObj_iff_isQPPrimalOpt, hCC, hCd]

end ExactRHSAndRange

/-! ### Section 4.3: Box-Constrained `[0, 1]` Projected SOR -/

section BoxPSOR

/-- Box-constrained feasible set `{x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}` (Section 4.3). -/
def boxFeasibleSet (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional unfolding of `boxFeasibleSet`. -/
theorem boxFeasibleSet_def (ι : Type*) :
    boxFeasibleSet ι = {x : ι → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership characterization for `boxFeasibleSet`. -/
@[simp, grind =]
theorem mem_boxFeasibleSet_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ boxFeasibleSet ι ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- `boxFeasibleSet ι` is convex. -/
theorem convex_boxFeasibleSet (ι : Type*) : Convex ℝ (boxFeasibleSet ι) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
          (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = 1 := by linarith

/-- Scalar projection `t ↦ min (max t 0) 1` onto the unit interval `[0, 1]`. -/
def boxClamp (t : ℝ) : ℝ := min (max t 0) 1

/-- Definitional unfolding of `boxClamp`. -/
theorem boxClamp_def (t : ℝ) : boxClamp t = min (max t 0) 1 := rfl

/-- `boxClamp t` coincides with `Set.projIcc (0 : ℝ) 1 zero_le_one t`. -/
theorem boxClamp_eq_projIcc (t : ℝ) :
    boxClamp t = (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) := by
  rw [boxClamp_def, Set.coe_projIcc]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [max_eq_right ht0.le, min_eq_left zero_le_one,
      max_eq_left ((min_le_right 1 t).trans ht0.le)]
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [max_eq_left ht0, min_eq_left ht1, min_eq_right ht1, max_eq_right ht0]
    · rw [max_eq_left ht0, min_eq_right ht1.le, min_eq_left ht1.le, max_eq_right zero_le_one]

/-- Lower bound `0 ≤ boxClamp t`. -/
theorem zero_le_boxClamp (t : ℝ) : 0 ≤ boxClamp t :=
  le_min (le_max_right t 0) zero_le_one

/-- Upper bound `boxClamp t ≤ 1`. -/
theorem boxClamp_le_one (t : ℝ) : boxClamp t ≤ 1 :=
  min_le_right _ 1

/-- Fixed points of `boxClamp` are precisely `[0, 1]`. -/
@[simp]
theorem boxClamp_eq_self_iff {t : ℝ} : boxClamp t = t ↔ 0 ≤ t ∧ t ≤ 1 := by
  rw [boxClamp_def]
  constructor
  · intro h
    refine ⟨?_, h ▸ min_le_right _ 1⟩
    rw [← h]; exact le_min (le_max_right t 0) zero_le_one
  · rintro ⟨ht0, ht1⟩
    rw [max_eq_left ht0, min_eq_left ht1]

private lemma boxClamp_sub_mul_boxClamp_sub_nonpos {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (boxClamp t - y) * (boxClamp t - t) ≤ 0 := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hval : boxClamp t = 0 := by
      rw [boxClamp_def, max_eq_right ht0.le, min_eq_left zero_le_one]
    rw [hval, zero_sub, zero_sub, neg_mul_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hy0 ht0.le
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [boxClamp_eq_self_iff.mpr ⟨ht0, ht1⟩, sub_self, mul_zero]
    · have hval : boxClamp t = 1 := by
        rw [boxClamp_def, max_eq_left ht0, min_eq_right ht1.le]
      rw [hval]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) (sub_nonpos.mpr ht1.le)

private lemma boxClamp_sub_eq_self_iff {x g η : ℝ} (hη : 0 < η) :
    boxClamp (x - η * g) = x ↔ 0 ≤ x ∧ x ≤ 1 ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ g * (y - x) := by
  constructor
  · intro h
    refine ⟨h ▸ zero_le_boxClamp _, h ▸ boxClamp_le_one _, fun y hy0 hy1 ↦ ?_⟩
    have hprod := boxClamp_sub_mul_boxClamp_sub_nonpos (t := x - η * g) hy0 hy1
    rw [h] at hprod
    have hmul : 0 ≤ η * (g * (y - x)) := by
      have : -(η * (g * (y - x))) = (x - y) * (x - (x - η * g)) := by ring
      linarith
    exact nonneg_of_mul_nonneg_right hmul hη
  · rintro ⟨hx0, hx1, hvi⟩
    have hle0 : 0 ≤ g * (-x) := by simpa using hvi 0 le_rfl zero_le_one
    have hle1 : 0 ≤ g * (1 - x) := hvi 1 zero_le_one le_rfl
    rcases lt_trichotomy g 0 with hg | rfl | hg
    · have hx : x = 1 := le_antisymm hx1 (by nlinarith)
      have hgt : 1 < x - η * g := by rw [hx]; nlinarith [mul_neg_of_pos_of_neg hη hg]
      rw [boxClamp_def, max_eq_left (by linarith), min_eq_right hgt.le, hx]
    · rw [mul_zero, sub_zero]
      exact boxClamp_eq_self_iff.mpr ⟨hx0, hx1⟩
    · have hx : x = 0 := le_antisymm (by nlinarith) hx0
      have hlt : x - η * g < 0 := by rw [hx, zero_sub, neg_lt_zero]; exact mul_pos hη hg
      rw [boxClamp_def, max_eq_right hlt.le, min_eq_left zero_le_one, hx]

/-- Single coordinate `i` update of box-constrained `[0, 1]` PSOR. -/
noncomputable def boxPsorSingleStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) : ι → ℝ :=
  Function.update x i (boxClamp ((1 - ω) * x i + (ω / A i i) *
    (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)))

/-- Definitional formula for `boxPsorSingleStep`. -/
theorem boxPsorSingleStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    boxPsorSingleStep A b ω x i = Function.update x i (boxClamp ((1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j))) := rfl

@[simp, grind =]
theorem boxPsorSingleStep_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    boxPsorSingleStep A b ω x i i = boxClamp ((1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)) := by
  simp [boxPsorSingleStep_def]

@[simp, grind =]
theorem boxPsorSingleStep_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) {i j : ι} (hji : j ≠ i) :
    boxPsorSingleStep A b ω x i j = x j := by
  simp [boxPsorSingleStep_def, hji]

/-- Full forward sweep of box-constrained `[0, 1]` PSOR over `ι` in increasing order. -/
noncomputable def boxPsorStep {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) : ι → ℝ :=
  (Finset.univ.sort (· ≤ ·)).foldl (boxPsorSingleStep A b ω) x

/-- Definitional formula for `boxPsorStep`. -/
theorem boxPsorStep_def {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) :
    boxPsorStep A b ω x = (Finset.univ.sort (· ≤ ·)).foldl (boxPsorSingleStep A b ω) x := rfl

private lemma foldl_apply_of_not_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) {l : List ι} {j : ι} (hj : j ∉ l)
    (x : ι → ℝ) : (l.foldl (boxPsorSingleStep A b ω) x) j = x j := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [List.foldl_cons, ih hj.2, boxPsorSingleStep_apply_ne _ _ _ _ hj.1]

private lemma sum_erase_ite_lt_box {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (y x : ι → ℝ) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, A i j * (if j < i then y j else x j)) =
      (∑ j ∈ Finset.univ.filter (· < i), A i j * y j) +
        (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) := by
  have hunion : Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ne_iff_lt_or_gt]
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_filter]
    intro j _ hlt hgt
    exact lt_asymm hlt hgt
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [not_lt_of_gt (Finset.mem_filter.mp hj).2]

/-- Exact coordinatewise forward-sweep recurrence for `boxPsorStep`. -/
theorem boxPsorStep_apply {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) (i : ι) :
    boxPsorStep A b ω x i = boxClamp ((1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.filter (· < i), A i j * boxPsorStep A b ω x j -
        ∑ j ∈ Finset.univ.filter (i < ·), A i j * x j)) := by
  rw [boxPsorStep_def]
  let l : List ι := Finset.univ.sort (· ≤ ·)
  have hl : l.Pairwise (· < ·) := Finset.univ.sortedLT_sort.pairwise
  have hmem : ∀ j : ι, j ∈ l := fun j ↦ (Finset.mem_sort _).mpr (Finset.mem_univ j)
  obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem (hmem i)
  have h_pair := hl
  rw [hl_eq, List.pairwise_append] at h_pair
  obtain ⟨_, hl₂, hlt⟩ := h_pair
  have h_l₁_lt : ∀ j ∈ l₁, j < i := fun j hj ↦ hlt j hj i List.mem_cons_self
  have h_l₂_gt : ∀ j ∈ l₂, i < j := (List.pairwise_cons.mp hl₂).1
  have hi_l₁ : i ∉ l₁ := fun h ↦ lt_irrefl i (h_l₁_lt i h)
  have hi_l₂ : i ∉ l₂ := fun h ↦ lt_irrefl i (h_l₂_gt i h)
  set z := l₁.foldl (boxPsorSingleStep A b ω) x
  have h_fold : l.foldl (boxPsorSingleStep A b ω) x =
      l₂.foldl (boxPsorSingleStep A b ω) (boxPsorSingleStep A b ω z i) := by
    rw [hl_eq, List.foldl_append, List.foldl_cons]
  have hz_eq : z = fun j ↦ if j < i then (l.foldl (boxPsorSingleStep A b ω) x) j else x j := by
    ext j; rw [h_fold]
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [hji, ↓reduceIte]
      rw [foldl_apply_of_not_mem_box A b ω (fun h ↦ lt_asymm hji (h_l₂_gt j h)),
        boxPsorSingleStep_apply_ne _ _ _ _ hji.ne]
    · simp only [lt_irrefl, ↓reduceIte]
      exact foldl_apply_of_not_mem_box A b ω hi_l₁ x
    · simp only [not_lt_of_gt hij, ↓reduceIte]
      exact foldl_apply_of_not_mem_box A b ω (fun h ↦ lt_asymm hij (h_l₁_lt j h)) x
  conv_lhs =>
    rw [h_fold, foldl_apply_of_not_mem_box A b ω hi_l₂, hz_eq, boxPsorSingleStep_apply_self]
  simp only [lt_irrefl, ↓reduceIte, sum_erase_ite_lt_box, sub_add_eq_sub_sub]; rfl

/-- Every output of `boxPsorStep` lies in `boxFeasibleSet ι`. -/
theorem boxPsorStep_mem {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℝ) (x : ι → ℝ) :
    boxPsorStep A b ω x ∈ boxFeasibleSet ι := fun i ↦ by
  rw [boxPsorStep_apply]
  exact ⟨zero_le_boxClamp _, boxClamp_le_one _⟩

private lemma update_sub_self_eq_single {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι)
    (r : ℝ) : Function.update x i r - x = Pi.single i (r - x i) := by
  ext j; by_cases hj : j = i <;> simp [hj]

private lemma nqpObj_update_sub_eq_sor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b x : ι → ℝ) {i : ι} (hii : A i i ≠ 0)
    {ω : ℝ} (hω0 : ω ≠ 0) (v : ℝ) :
    let v_sor : ℝ := (1 - ω) * x i + (ω / A i i) *
      (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)
    nqpObj A b (Function.update x i v) - nqpObj A b x =
      -(A i i / ω) * (v_sor - x i) * (v - x i) + (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 := by
  dsimp only
  have hsub : Function.update x i v - x = Pi.single i (v - x i) :=
    update_sub_self_eq_single x i v
  have h1 : (-b + A *ᵥ x) ⬝ᵥ (Function.update x i v - x) =
      (A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i) * (v - x i) := by
    rw [hsub, dotProduct_single, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)]
    ring
  have h2 : (Function.update x i v - x) ⬝ᵥ (A *ᵥ (Function.update x i v - x)) =
      A i i * (v - x i) ^ 2 := by
    rw [hsub, single_dotProduct, Matrix.mulVec, dotProduct_single]; ring
  have hlin : A i i * x i + (∑ j ∈ Finset.univ.erase i, A i j * x j) - b i =
      -(A i i / ω) * ((1 - ω) * x i + (ω / A i i) *
        (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) - x i) := by
    field_simp [hii, hω0]; ring
  rw [nqpObj_def, nqpObj_def, Optimization.qpObj_sub_eq hA (-b) x (Function.update x i v),
    h1, h2, hlin]
  ring

/-- Coordinatewise energy dissipation inequality for a single box-constrained PSOR update when
`0 < A i i`, `0 < ω < 2`, and `0 ≤ x i ≤ 1`. -/
theorem qpObj_boxPsorSingleStep_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2)
    {x : ι → ℝ} {i : ι} (hii : 0 < A i i) (hx0 : 0 ≤ x i) (hx1 : x i ≤ 1) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (boxPsorSingleStep A b ω x i) - nqpObj A b x ≤
      -(A i i / h) * (boxPsorSingleStep A b ω x i i - x i) ^ 2 := by
  dsimp only
  have h2ω : 2 - ω ≠ 0 := (sub_pos.mpr hω2).ne'
  rw [boxPsorSingleStep_def, nqpObj_update_sub_eq_sor hA b x hii.ne' hω0.ne',
    Function.update_self, ← boxPsorSingleStep_apply_self]
  set v_sor : ℝ := (1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j)
  set v : ℝ := boxPsorSingleStep A b ω x i i
  have hv_def : v = boxClamp v_sor := by simp only [v, v_sor, boxPsorSingleStep_apply_self]
  have hrhs_eq : -(A i i / (2 * ω / (2 - ω))) * (v - x i) ^ 2 =
      A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 := by field_simp [hω0.ne', h2ω]; ring
  rw [hrhs_eq, ← sub_nonpos]
  have hdiff : -(A i i / ω) * (v_sor - x i) * (v - x i) + (1 / 2 : ℝ) * A i i * (v - x i) ^ 2 -
      A i i * (1 / 2 - 1 / ω) * (v - x i) ^ 2 = (A i i / ω) * ((v - x i) * (v - v_sor)) := by
    field_simp [hω0.ne']; ring
  rw [hdiff, hv_def]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hii.le hω0.le)
    (boxClamp_sub_mul_boxClamp_sub_nonpos hx0 hx1)

private lemma boxPsorStep_foldl_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (l : List ι) (hl : l.Nodup)
    {x : ι → ℝ} (hx : ∀ i ∈ l, 0 ≤ x i ∧ x i ≤ 1) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (l.foldl (boxPsorSingleStep A b ω) x) - nqpObj A b x ≤
      -(1 / h) * ∑ i ∈ l.toFinset, A i i *
        (l.foldl (boxPsorSingleStep A b ω) x i - x i) ^ 2 := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, ht⟩ := hl
    dsimp only
    let y := boxPsorSingleStep A b ω x a
    let z := t.foldl (boxPsorSingleStep A b ω) y
    have hfold : (a :: t).foldl (boxPsorSingleStep A b ω) x = z := rfl
    have hza : z a = y a := foldl_apply_of_not_mem_box A b ω ha y
    have hyi : ∀ i ∈ t, y i = x i := fun i hi ↦
      boxPsorSingleStep_apply_ne A b ω x (fun hia ↦ ha (hia ▸ hi))
    have hxa := hx a List.mem_cons_self
    have hstep1 := qpObj_boxPsorSingleStep_sub_le hA b hω0 hω2 (hdiag a) hxa.1 hxa.2
    dsimp only at hstep1
    have hstep2 := ih ht (x := y) fun i hi ↦ by
      rw [hyi i hi]; exact hx i (List.mem_cons_of_mem a hi)
    dsimp only at hstep2
    have hsum_congr : ∑ i ∈ t.toFinset, A i i * (z i - y i) ^ 2 =
        ∑ i ∈ t.toFinset, A i i * (z i - x i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyi i (List.mem_toFinset.mp hi)]
    have ha_fin : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
    rw [hfold, List.toFinset_cons, Finset.sum_insert ha_fin]
    calc nqpObj A b z - nqpObj A b x
        = (nqpObj A b z - nqpObj A b y) + (nqpObj A b y - nqpObj A b x) := by ring
      _ ≤ -(1 / (2 * ω / (2 - ω))) * ∑ i ∈ t.toFinset, A i i * (z i - y i) ^ 2 +
            -(A a a / (2 * ω / (2 - ω))) * (y a - x a) ^ 2 := add_le_add hstep2 hstep1
      _ = -(1 / (2 * ω / (2 - ω))) *
            (A a a * (z a - x a) ^ 2 + ∑ i ∈ t.toFinset, A i i * (z i - x i) ^ 2) := by
          rw [hsum_congr, hza]; ring

/-- Full-sweep energy dissipation inequality for box-constrained `[0, 1]` PSOR (`0 < ω < 2`). -/
theorem qpObj_boxPsorStep_sub_le {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ} (hx : x ∈ boxFeasibleSet ι) :
    let h : ℝ := 2 * ω / (2 - ω)
    nqpObj A b (boxPsorStep A b ω x) - nqpObj A b x ≤
      -(1 / h) * ∑ i : ι, A i i * (boxPsorStep A b ω x i - x i) ^ 2 := by
  have hfold := boxPsorStep_foldl_sub_le hA hdiag b hω0 hω2 (Finset.univ.sort (· ≤ ·))
    (Finset.univ.sort_nodup (· ≤ ·)) (fun i _ ↦ hx i)
  simpa [boxPsorStep_def, Finset.sort_toFinset] using hfold

/-- Monotonicity of `nqpObj A b` under `boxPsorStep A b ω` for `0 < ω < 2` and `x ∈ [0, 1]^ι`. -/
theorem nqpObj_boxPsorStep_le {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) {x : ι → ℝ} (hx : x ∈ boxFeasibleSet ι) :
    nqpObj A b (boxPsorStep A b ω x) ≤ nqpObj A b x := by
  have hsub := qpObj_boxPsorStep_sub_le hA hdiag b hω0 hω2 hx
  dsimp only at hsub
  have hh_pos : 0 < 2 * ω / (2 - ω) := div_pos (by linarith) (by linarith)
  have hrhs : -(1 / (2 * ω / (2 - ω))) *
      ∑ i : ι, A i i * (boxPsorStep A b ω x i - x i) ^ 2 ≤ 0 := by
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg (one_div_pos.mpr hh_pos).le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdiag i).le (sq_nonneg _))
  linarith

/-- Fixed points of `boxPsorStep A b ω` coincide with global minimizers of `nqpObj A b` on
`boxFeasibleSet ι` whenever `A` is positive semidefinite with positive diagonal and `0 < ω`. -/
theorem boxPsorStep_eq_self_iff_isMinOn {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    {ω : ℝ} (hω : 0 < ω) (x : ι → ℝ) :
    boxPsorStep A b ω x = x ↔
      x ∈ boxFeasibleSet ι ∧ IsMinOn (nqpObj A b) (boxFeasibleSet ι) x := by
  have hfixed_clamp : boxPsorStep A b ω x = x ↔
      ∀ i : ι, boxClamp (x i - (ω / A i i) * (A *ᵥ x - b) i) = x i := by
    have hgrad_eq : ∀ i : ι,
        (1 - ω) * x i + (ω / A i i) * (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) =
          x i - (ω / A i i) * (A *ᵥ x - b) i := by
      intro i
      have hAx : (A *ᵥ x) i = A i i * x i + ∑ j ∈ Finset.univ.erase i, A i j * x j := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
          (fun j ↦ A i j * x j) (Finset.mem_univ i)]
      rw [Pi.sub_apply, hAx]; field_simp [(hdiag i).ne']; ring
    constructor
    · intro hfix i
      have hi := congrFun hfix i
      rw [boxPsorStep_apply] at hi
      have hsum : (∑ j ∈ Finset.univ.filter (· < i), A i j * boxPsorStep A b ω x j) +
            (∑ j ∈ Finset.univ.filter (i < ·), A i j * x j) =
            ∑ j ∈ Finset.univ.erase i, A i j * x j := by
        have hfst : (∑ j ∈ Finset.univ.filter (· < i), A i j * boxPsorStep A b ω x j) =
            ∑ j ∈ Finset.univ.filter (· < i), A i j * x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hfix]
        rw [hfst]; simpa using (sum_erase_ite_lt_box A x x i).symm
      rw [sub_sub, hsum, hgrad_eq i] at hi
      exact hi
    · intro hclamp
      have hsingle : ∀ i : ι, boxPsorSingleStep A b ω x i = x := fun i ↦ by
        rw [boxPsorSingleStep_def, hgrad_eq i, hclamp i, Function.update_eq_self]
      rw [boxPsorStep_def]
      have hfold : ∀ l : List ι, l.foldl (boxPsorSingleStep A b ω) x = x := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a t ih => rw [List.foldl_cons, hsingle a, ih]
      exact hfold _
  have hclamp_vi : (∀ i : ι, boxClamp (x i - (ω / A i i) * (A *ᵥ x - b) i) = x i) ↔
      x ∈ boxFeasibleSet ι ∧ ∀ y ∈ boxFeasibleSet ι, 0 ≤ (A *ᵥ x - b) ⬝ᵥ (y - x) := by
    have hcoord (i : ι) := boxClamp_sub_eq_self_iff (x := x i) (g := (A *ᵥ x - b) i)
      (div_pos hω (hdiag i))
    constructor
    · intro hclamp
      refine ⟨fun i ↦ ⟨((hcoord i).mp (hclamp i)).1, ((hcoord i).mp (hclamp i)).2.1⟩, fun y hy ↦ ?_⟩
      exact Finset.sum_nonneg fun i _ ↦ ((hcoord i).mp (hclamp i)).2.2 (y i) (hy i).1 (hy i).2
    · rintro ⟨hx, hvi⟩ i
      refine (hcoord i).mpr ⟨(hx i).1, (hx i).2, fun y hy0 hy1 ↦ ?_⟩
      have hmem : Function.update x i y ∈ boxFeasibleSet ι := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [hy0, hy1]
        · simp [hj, (hx j).1, (hx j).2]
      have hdot := hvi (Function.update x i y) hmem
      rwa [update_sub_self_eq_single, dotProduct_single] at hdot
  have hvi_min : (x ∈ boxFeasibleSet ι ∧ ∀ y ∈ boxFeasibleSet ι, 0 ≤ (A *ᵥ x - b) ⬝ᵥ (y - x)) ↔
      x ∈ boxFeasibleSet ι ∧ IsMinOn (nqpObj A b) (boxFeasibleSet ι) x := by
    have hSymm : A.IsSymm := by
      ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hA.isHermitian.eq i) j
    have hgrad : -b + A *ᵥ x = A *ᵥ x - b := by ext i; simp [sub_eq_add_neg, add_comm]
    refine and_congr_right fun hx ↦ ⟨fun hvi y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
    · change nqpObj A b x ≤ nqpObj A b y
      have hsub := Optimization.qpObj_sub_eq hSymm (-b) x y
      have hquad : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (y - x)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - x)
      rw [← nqpObj_def, ← nqpObj_def, hgrad] at hsub
      linarith [hvi y hy]
    · by_contra hneg
      push Not at hneg
      set c : ℝ := -((A *ᵥ x - b) ⬝ᵥ (y - x))
      have hc : 0 < c := neg_pos.mpr hneg
      set q : ℝ := (y - x) ⬝ᵥ (A *ᵥ (y - x))
      have hq : 0 ≤ q := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - x)
      let t : ℝ := min 1 (c / (q + 1))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hc (by linarith))
      have hz_mem : (1 - t) • x + t • y ∈ boxFeasibleSet ι :=
        convex_boxFeasibleSet ι hx hy (by linarith [min_le_left 1 (c / (q + 1))]) ht0.le
          (by linarith)
      have hz_eq : (1 - t) • x + t • y = x + t • (y - x) := by ext i; simp; ring
      have hle : nqpObj A b x ≤ nqpObj A b ((1 - t) • x + t • y) := hmin hz_mem
      rw [hz_eq, nqpObj_def, nqpObj_def, Optimization.qpObj_add hSymm (-b) x (t • (y - x)),
        hgrad, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul] at hle
      simp only [smul_eq_mul] at hle
      have hlin : 0 ≤ -c + (1 / 2 : ℝ) * t * q := by
        have hpos_mul : 0 ≤ t * (-c + (1 / 2 : ℝ) * t * q) := by
          have : t * ((A *ᵥ x - b) ⬝ᵥ (y - x)) +
              (1 / 2 : ℝ) * (t * (t * ((y - x) ⬝ᵥ (A *ᵥ (y - x))))) =
              t * (-c + (1 / 2 : ℝ) * t * q) := by dsimp [c, q]; ring
          linarith
        exact nonneg_of_mul_nonneg_right hpos_mul ht0
      have htq : t * q ≤ c * q / (q + 1) := by
        calc t * q ≤ (c / (q + 1)) * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq
          _ = c * q / (q + 1) := by ring
      have hfrac : c * q / (q + 1) < c := by rw [div_lt_iff₀ (by linarith : 0 < q + 1)]; nlinarith
      linarith
  exact hfixed_clamp.trans (hclamp_vi.trans hvi_min)

end BoxPSOR

/-! ### Compiled-Source Discrepancy Counterexamples -/

section ErrataWitnesses

/-- Erratum witness for Theorem 1: for the fixed instance
`A = (1 : Matrix (Fin 1) (Fin 1) ℝ)` (`A.PosDef`), `b = 0`, and `x₀ = ![1]`, the PSOR iteration at
`ω = 2 ∉ (0, 2)` reaches the unique optimal solution `0` in one step and converges to `0`. Thus
the "only if" claim of Theorem 1 fails for fixed `(b, x₀)` and holds only when quantified over
initial guesses or data. -/
theorem erratum_thm1_fixed_instance_converges_at_two :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let x₀ : Fin 1 → ℝ := ![1]
    let ω : ℝ := 2
    A.PosDef ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 ≤ x₀ i) ∧
      (∀ x : Fin 1 → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 x ↔
        x = 0) ∧
      ¬ (0 < ω ∧ ω < 2) ∧
      (∀ k : ℕ, 1 ≤ k → psorIter A b ω x₀ k = 0) ∧
      Tendsto (psorIter A b ω x₀) atTop (𝓝 0) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 0
  let x₀ : Fin 1 → ℝ := ![1]
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rfl
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      have hq : star x ⬝ᵥ (A *ᵥ x) = x 0 ^ 2 := by simp [A, dotProduct, sq]
      rw [hq]; exact sq_pos_of_ne_zero hx0
  have hkkt : Optimization.IsQPKKT A (-b) (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 := by
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    exact ⟨fun i ↦ by simp, fun i ↦ le_rfl, fun i ↦ by simp, by simp [b]⟩
  have hopt0 : Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    Optimization.isQPPrimalOpt_of_isQPKKT hA.posSemidef hkkt
  have hstep : ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → psorStep A b 2 x = 0 := by
    intro x hx
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [psorStep_apply]
    have hlt : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by decide
    have hgt : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ := by decide
    rw [hlt, hgt]
    simp only [Finset.sum_empty, sub_zero, A, b, Matrix.one_apply_eq, Pi.zero_apply, div_one,
      mul_zero, add_zero]
    exact max_eq_right (by linarith)
  have htraj : ∀ k : ℕ, 1 ≤ k → psorIter A b 2 x₀ k = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · rw [psorIter_succ, psorIter_zero]
        exact hstep x₀ (by dsimp [x₀]; norm_num)
      · rw [psorIter_succ, ih (by omega)]
        exact hstep 0 le_rfl
  exact ⟨hA,
    fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp [Matrix.one_apply_eq],
    fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp,
    fun x ↦ ⟨fun hx ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef hA hx hopt0,
      fun hx ↦ by subst hx; exact hopt0⟩,
    by norm_num, htraj,
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ (htraj k hk).symm⟩)⟩

/-- Erratum witness for Remark 1 (`\label{naive:psor}`, Example 1): on
`Matrix.of ![![2, -1], ![-1, 2]]` with the printed right-hand side `b = ![1, 1]`, the unique
optimal solution is `![1, 1]` rather than `![0, 1]`, and `![1, 1]` is fixed by
`naivePsorIter A b ω` for every `ω : ℝ`. -/
theorem erratum_naive_example1_actual_rhs :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let b : Fin 2 → ℝ := ![1, 1]
    A.PosDef ∧
      Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 1] ∧
      ¬ Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![0, 1] ∧
      ∀ (ω : ℝ) (k : ℕ), naivePsorIter A b ω ![1, 1] k = ![1, 1] := by
  let b : Fin 2 → ℝ := ![1, 1]
  have hkkt : Optimization.IsQPKKT ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 1] 0 := by
    rw [Optimization.isQPKKT_iff, Optimization.isQPFeasible_iff]
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.transpose_neg, Matrix.transpose_one,
      Pi.neg_apply, Pi.zero_apply, neg_nonpos, sub_zero, mul_neg, neg_eq_zero]
    refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩
    · fin_cases i <;> simp
    · ext i; fin_cases i <;>
        (simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b];
          simp [ex1Matrix]; norm_num)
  have hopt :
      Optimization.IsQPPrimalOpt ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 1] :=
    Optimization.isQPPrimalOpt_of_isQPKKT ex1Matrix_posDef.posSemidef hkkt
  have hnot_opt :
      ¬ Optimization.IsQPPrimalOpt ex1Matrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![0, 1] := by
    intro h01
    have h0 := congrFun (Optimization.eq_of_isQPPrimalOpt_of_posDef ex1Matrix_posDef h01 hopt) 0
    simp at h0
  have hstep : ∀ ω : ℝ, naivePsorStep ex1Matrix b ω ![1, 1] = ![1, 1] := by
    intro ω
    have h0 : sorStep ex1Matrix b ω ![1, 1] 0 = 1 := by
      rw [ex1_sorStep_apply]; norm_num [b]
    have h1 : sorStep ex1Matrix b ω ![1, 1] 1 = 1 := by
      rw [ex1_sorStep_apply]; norm_num [b]
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [naivePsorStep_apply, h0]; norm_num
    · rw [naivePsorStep_apply, h1]; norm_num
  have hiter : ∀ (ω : ℝ) (k : ℕ), naivePsorIter ex1Matrix b ω ![1, 1] k = ![1, 1] := fun ω k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [naivePsorIter_succ, ih, hstep ω]
  exact ⟨ex1Matrix_posDef, hopt, hnot_opt, hiter⟩

private def spsdMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

private lemma spsdMatrix_posSemidef : spsdMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [spsdMatrix]
  · have hquad : star x ⬝ᵥ (spsdMatrix *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [spsdMatrix, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]; exact sq_nonneg _

private lemma spsdMatrix_diag_pos (i : Fin 2) : 0 < spsdMatrix i i := by
  fin_cases i <;> norm_num [spsdMatrix]

private lemma spsdMatrix_unbounded :
    ¬ BddBelow (nqpObj spsdMatrix ![1, 0] '' nonnegOrthant (Fin 2)) := by
  rintro ⟨M, hM⟩
  let t : ℝ := max 0 (1 - M)
  let x : Fin 2 → ℝ := fun _ ↦ t
  have hx : x ∈ nonnegOrthant (Fin 2) := fun _ ↦ le_max_left 0 (1 - M)
  have hobj : nqpObj spsdMatrix ![1, 0] x = -t := by
    rw [nqpObj_eq]
    simp [spsdMatrix, x, dotProduct, mulVec, Fin.sum_univ_two]
  have hle : M ≤ -t := hobj ▸ hM ⟨x, hx, rfl⟩
  linarith [le_max_right 0 (1 - M)]

/-- Erratum witness for Theorem 2: on `Matrix.of ![![1, -1], ![-1, 1]]`
(`A.PosSemidef` with positive diagonal entries) and `b = ![1, 0]`, the optimal solution set of
`(P1)` is empty, and PSOR at `ω = 1` from `x₀ = 0` produces `k ↦ (fun _ ↦ k)` and diverges.
Theorem 2 therefore requires nonemptiness of the optimal solution set `X*`. -/
theorem erratum_thm2_spsd_empty_solution_diverges :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let b : Fin 2 → ℝ := ![1, 0]
    A.PosSemidef ∧ (∀ i, 0 < A i i) ∧
      {x : Fin 2 → ℝ |
        Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x} = ∅ ∧
      (∀ k : ℕ, psorIter A b 1 0 k = fun _ ↦ (k : ℝ)) ∧
      ¬ ∃ L : Fin 2 → ℝ, Tendsto (psorIter A b 1 0) atTop (𝓝 L) := by
  let b : Fin 2 → ℝ := ![1, 0]
  have hempty : {x : Fin 2 → ℝ |
      Optimization.IsQPPrimalOpt spsdMatrix (-b) (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hx
    apply spsdMatrix_unbounded
    refine ⟨nqpObj spsdMatrix b x, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [nqpObj_def, nqpObj_def]
    refine hx.le_of_feasible (Optimization.isQPFeasible_iff.mpr fun i ↦ ?_)
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos]
    exact hy i
  have hstep : ∀ c : ℝ, 0 ≤ c →
      psorStep spsdMatrix b 1 (fun _ ↦ c) = fun _ ↦ c + 1 := by
    intro c hc
    have h0 : psorStep spsdMatrix b 1 (fun _ ↦ c) 0 = c + 1 := by
      rw [psorStep_apply, filter_lt_0_fin2, filter_gt_0_fin2]
      have hmax : max (1 + c) 0 = c + 1 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 + c)]; ring
      simpa [spsdMatrix, b] using hmax
    have h1 : psorStep spsdMatrix b 1 (fun _ ↦ c) 1 = c + 1 := by
      rw [psorStep_apply, filter_lt_1_fin2, filter_gt_1_fin2, Finset.sum_singleton,
        Finset.sum_empty, h0]
      simpa [spsdMatrix, b] using (max_eq_left (by linarith : (0 : ℝ) ≤ c + 1))
    rw [funext_iff, Fin.forall_fin_two]
    exact ⟨h0, h1⟩
  have htraj : ∀ k : ℕ, psorIter spsdMatrix b 1 0 k = fun _ ↦ (k : ℝ) := by
    intro k
    induction k with
    | zero => ext i; simp
    | succ k ih =>
      rw [psorIter_succ, ih, hstep (k : ℝ) (Nat.cast_nonneg k)]
      ext i; simp [Nat.cast_add]
  have hdiv : ¬ ∃ L : Fin 2 → ℝ, Tendsto (psorIter spsdMatrix b 1 0) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hcomp : Tendsto ((fun p : Fin 2 → ℝ ↦ p 0) ∘ psorIter spsdMatrix b 1 0)
        atTop (𝓝 (L 0)) := (continuous_apply 0).continuousAt.tendsto.comp hL
    have hEq : (fun p : Fin 2 → ℝ ↦ p 0) ∘ psorIter spsdMatrix b 1 0 =
        fun k : ℕ ↦ (k : ℝ) := funext fun k ↦ by simp [htraj k]
    have hL0 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop (𝓝 (L 0)) := hEq ▸ hcomp
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hL0.eventually (Iio_mem_nhds (lt_add_one (L 0))))
    obtain ⟨M, hM⟩ := exists_nat_gt (L 0 + 1)
    exact absurd (hN (max N M) (le_max_left N M))
      (not_lt.mpr (hM.le.trans (Nat.cast_le.mpr (le_max_right N M))))
  exact ⟨spsdMatrix_posSemidef, spsdMatrix_diag_pos, hempty, htraj, hdiv⟩

/-- Erratum witness for the `(P1) → (P2)` conversion claim (Section 1): on
`Matrix.of ![![1, -1], ![-1, 1]]` (`A.PosSemidef` with positive diagonal entries) and
`b = ![1, 0]`, `(P1)` is unbounded below on `nonnegOrthant (Fin 2)`, whereas every `(P2)`
least-squares problem `nlsObj C d` attains a global minimizer on `nonnegOrthant (Fin 2)`. -/
theorem erratum_p1_to_p2_unbounded_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let b : Fin 2 → ℝ := ![1, 0]
    A.PosSemidef ∧ (∀ i, 0 < A i i) ∧
      ¬ BddBelow (nqpObj A b '' nonnegOrthant (Fin 2)) ∧
      (∀ {κ : Type*} [Fintype κ] (C : Matrix κ (Fin 2) ℝ) (d : κ → ℝ),
        ∃ x ∈ nonnegOrthant (Fin 2), IsMinOn (nlsObj C d) (nonnegOrthant (Fin 2)) x) := by
  refine ⟨spsdMatrix_posSemidef, spsdMatrix_diag_pos, spsdMatrix_unbounded, ?_⟩
  intro κ _ C d
  have hfeas : ∃ x₀ : Fin 2 → ℝ, Optimization.IsQPFeasible (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x₀ :=
    ⟨0, by simp [Optimization.isQPFeasible_iff]⟩
  have hbdd : BddBelow (Optimization.qpObj (Cᵀ * C) (-(Cᵀ *ᵥ d)) ''
      Optimization.qpFeasibleSet (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
    refine ⟨-(1 / 2 : ℝ) * (d ⬝ᵥ d), ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hrel := nlsObj_eq_two_mul_nqpObj C d x
    have hnn := nlsObj_nonneg C d x
    rw [nqpObj_def] at hrel; linarith
  obtain ⟨x, hx⟩ :=
    Optimization.exists_isQPPrimalOpt_of_bddBelow (Cᵀ * C) (-(Cᵀ *ᵥ d)) (-1) 0 hfeas hbdd
  exact ⟨x, (isMinOn_nlsObj_iff_isQPPrimalOpt C d x).mpr hx⟩

end ErrataWitnesses

end Papers.arxiv_2112_05311
