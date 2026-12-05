module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan
   Sapir, Amir Sapir, "Iterative process of order 2 without inverting the derivative",
   arXiv:2105.05740, https://arxiv.org/abs/2105.05740. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2105_05740.CubicRoot

import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Kogan's Second-Order Derivative-Free-Inversion Iterative Process in Banach Spaces

Formalization under standard Lean axioms of the Banach-space iterative process and main
semilocal convergence theorem (Theorem 1) from Sections 1.1, 3.1, and the Appendix of Kogan,
Sapir, Sapir, Sapir, and Sapir (`arXiv:2105.05740`).

## Main declarations

- **Convergence region and iterative process**: `Papers.arxiv_2105_05740.koganRegion`,
  `Papers.arxiv_2105_05740.koganState`, `Papers.arxiv_2105_05740.koganIter`,
  `Papers.arxiv_2105_05740.koganInvApprox`.
- **Algebraic defect squaring and inductive majorization**:
  `Papers.arxiv_2105_05740.id_sub_fderiv_comp_koganInvApprox`,
  `Papers.arxiv_2105_05740.kogan_inductive_bounds`.
- **Main convergence theorems**: `Papers.arxiv_2105_05740.koganTheorem1`,
  `Papers.arxiv_2105_05740.koganTheorem1_self`.

## Source correspondence

- `IterativeProcessWithoutInverting_-_KoganSapir.tex`:
  - Operator equation and iterative process:
    `koganState`, `koganIter`, `koganInvApprox`.
  - Convergence domain: `koganRegion`.
  - Inductive estimates (`\label{norm x_k}`–`\label{norm x_k to x_0}`): `kogan_inductive_bounds`.
  - Main convergence theorem:
    `koganTheorem1`, `koganTheorem1_self`.

## Formalization Notes

- In `\eqref{inTheorem}` of Theorem 1, the error estimate is printed with an
  equality sign `=` rather than `≤` and without explicitly restricting to `n ≥ 1` (at `n = 0`,
  `2^n - 2` and `n - 1` are negative). The Appendix proof establishes the
  upper bound `≤` for all `n ≥ 1`, which is formalized in `koganTheorem1`.
-/

@[expose] public section

namespace Papers.arxiv_2105_05740

open Filter Metric
open scoped NNReal Topology

section Region

variable {X : Type*} [NormedAddCommGroup X]

/-- Closed ball `G = { x | ‖x - x₀‖ ≤ ((2 - a - a^2) / (2 * (1 - a - a^2))) * B * η }` from
`\eqref{denoteSN}`. -/
noncomputable def koganRegion (a B η : ℝ) (x₀ : X) : Set X :=
  Metric.closedBall x₀ (koganRadiusFactor a * B * η)

theorem koganRegion_def (a B η : ℝ) (x₀ : X) :
    koganRegion a B η x₀ = Metric.closedBall x₀ (koganRadiusFactor a * B * η) := rfl

@[simp, grind =]
theorem mem_koganRegion_iff {a B η : ℝ} {x₀ x : X} :
    x ∈ koganRegion a B η x₀ ↔ ‖x - x₀‖ ≤ koganRadiusFactor a * B * η := by
  rw [koganRegion_def, Metric.mem_closedBall, dist_eq_norm]

end Region

section Definitions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bundled state `(x_n, U_n)` of Kogan's iterative process (`\eqref{iter1new}`, `\eqref{detail1}`),
starting from `(x₀, U₀)`. -/
noncomputable def koganState (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) :
    ℕ → X × (Y →L[ℝ] X)
  | 0 => (x₀, U₀)
  | n + 1 =>
    let prev := koganState P x₀ U₀ n
    let xNext := prev.1 - prev.2 (P prev.1)
    let uNext := (2 • ContinuousLinearMap.id ℝ X - prev.2.comp (fderiv ℝ P xNext)).comp prev.2
    (xNext, uNext)

/-- State iterate `x_n` of Kogan's iterative process. -/
noncomputable def koganIter (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) : X :=
  (koganState P x₀ U₀ n).1

/-- Approximate inverse operator `U_n` of Kogan's iterative process. -/
noncomputable def koganInvApprox (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) : Y →L[ℝ] X :=
  (koganState P x₀ U₀ n).2

theorem koganIter_def (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    koganIter P x₀ U₀ n = (koganState P x₀ U₀ n).1 := rfl

theorem koganInvApprox_def (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    koganInvApprox P x₀ U₀ n = (koganState P x₀ U₀ n).2 := rfl

@[simp, grind =]
theorem koganIter_zero (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) :
    koganIter P x₀ U₀ 0 = x₀ := rfl

@[simp, grind =]
theorem koganInvApprox_zero (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) :
    koganInvApprox P x₀ U₀ 0 = U₀ := rfl

@[simp, grind =]
theorem koganIter_succ (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    koganIter P x₀ U₀ (n + 1) =
      koganIter P x₀ U₀ n - koganInvApprox P x₀ U₀ n (P (koganIter P x₀ U₀ n)) := rfl

@[simp, grind =]
theorem koganInvApprox_succ (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    koganInvApprox P x₀ U₀ (n + 1) =
      (2 • ContinuousLinearMap.id ℝ X -
        (koganInvApprox P x₀ U₀ n).comp (fderiv ℝ P (koganIter P x₀ U₀ (n + 1)))).comp
        (koganInvApprox P x₀ U₀ n) := rfl

/-- Right-factorization `U_{n+1} = U_n (I_Y + (I_Y - P'(x_{n+1}) U_n))` of the Schultz update. -/
theorem koganInvApprox_succ_eq_comp_add (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    koganInvApprox P x₀ U₀ (n + 1) =
      (koganInvApprox P x₀ U₀ n).comp
        (ContinuousLinearMap.id ℝ Y +
          (ContinuousLinearMap.id ℝ Y -
            (fderiv ℝ P (koganIter P x₀ U₀ (n + 1))).comp (koganInvApprox P x₀ U₀ n))) := by
  ext y
  simp only [koganInvApprox_succ, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, ContinuousLinearMap.id_apply, two_smul, map_add, map_sub]
  abel

/-- Quadratic defect identity `I - P'(x_{n+1}) U_{n+1} = (I - P'(x_{n+1}) U_n)^2`. -/
theorem id_sub_fderiv_comp_koganInvApprox (P : X → Y) (x₀ : X) (U₀ : Y →L[ℝ] X) (n : ℕ) :
    ContinuousLinearMap.id ℝ Y -
        (fderiv ℝ P (koganIter P x₀ U₀ (n + 1))).comp (koganInvApprox P x₀ U₀ (n + 1)) =
      (ContinuousLinearMap.id ℝ Y -
          (fderiv ℝ P (koganIter P x₀ U₀ (n + 1))).comp (koganInvApprox P x₀ U₀ n)).comp
        (ContinuousLinearMap.id ℝ Y -
          (fderiv ℝ P (koganIter P x₀ U₀ (n + 1))).comp (koganInvApprox P x₀ U₀ n)) := by
  ext y
  simp only [koganInvApprox_succ_eq_comp_add, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
  abel

end Definitions

section ConvergenceTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma kogan_taylor_step {P : X → Y} {x₀ : X} {R : ℝ} {K : ℝ≥0}
    (hP : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ P x)
    (hfderiv_lip : LipschitzOnWith K (fderiv ℝ P) (Metric.closedBall x₀ R))
    {xk x₁ : X} (hxk : xk ∈ Metric.closedBall x₀ R) (hx₁ : x₁ ∈ Metric.closedBall x₀ R)
    {Uk : Y →L[ℝ] X} (hstep : x₁ - xk = -Uk (P xk)) :
    ‖P x₁‖ ≤
      ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xk).comp Uk‖ * ‖P xk‖ +
        ((K : ℝ) / 2) * ‖x₁ - xk‖ ^ 2 := by
  have htaylor :=
    NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall x₀ R) (fun z hz ↦ (hP z hz).hasFDerivAt) hfderiv_lip hxk hx₁
  have hlin : P xk + fderiv ℝ P xk (x₁ - xk) =
      (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xk).comp Uk) (P xk) := by
    rw [hstep, map_neg]
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    abel
  have hdecomp : P x₁ = (P xk + fderiv ℝ P xk (x₁ - xk)) +
      (P x₁ - P xk - fderiv ℝ P xk (x₁ - xk)) := by abel
  calc
    ‖P x₁‖ = ‖(P xk + fderiv ℝ P xk (x₁ - xk)) +
        (P x₁ - P xk - fderiv ℝ P xk (x₁ - xk))‖ := by conv_lhs => rw [hdecomp]
    _ ≤ ‖P xk + fderiv ℝ P xk (x₁ - xk)‖ + ‖P x₁ - P xk - fderiv ℝ P xk (x₁ - xk)‖ :=
        norm_add_le _ _
    _ ≤ ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xk).comp Uk‖ * ‖P xk‖ +
          ((K : ℝ) / 2) * ‖x₁ - xk‖ ^ 2 := by
        rw [hlin]
        exact add_le_add (ContinuousLinearMap.le_opNorm _ _) htaylor

/-- Inductive majorization bounds `\eqref{norm x_k}`–`\eqref{norm x_k to x_0}` and domain
invariance `x_k ∈ G` for all `k ≥ 1`. -/
theorem kogan_inductive_bounds {P : X → Y} {x₀ : X} {U₀ : Y →L[ℝ] X} {a B η K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ Y)
    (hB : ‖U₀‖ ≤ B) (hη : ‖P x₀‖ ≤ η)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    ∀ k : ℕ, 1 ≤ k →
      koganIter P x₀ U₀ k ∈ koganRegion a B η x₀ ∧
      ‖koganIter P x₀ U₀ k - koganIter P x₀ U₀ (k - 1)‖ ≤
        koganAlpha h k * h ^ (2 ^ (k - 1) - 1) * B * η ∧
      ‖P (koganIter P x₀ U₀ k)‖ ≤ koganBeta h k * h ^ (2 ^ k - 1) * η ∧
      ‖ContinuousLinearMap.id ℝ Y -
          (fderiv ℝ P (koganIter P x₀ U₀ k)).comp (koganInvApprox P x₀ U₀ (k - 1))‖ ≤
        koganA h k * h ^ (2 ^ (k - 1)) ∧
      ‖koganInvApprox P x₀ U₀ k‖ ≤ koganC h k * B ∧
      ‖koganIter P x₀ U₀ k - x₀‖ ≤ koganGamma h k * B * η := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hrad_gt : 1 < koganRadiusFactor a := one_lt_koganRadiusFactor ha
  let R : ℝ := koganRadiusFactor a * B * η
  have hR0 : 0 ≤ R := by positivity
  have hx₀_mem : x₀ ∈ koganRegion a B η x₀ := by
    rw [koganRegion_def]; exact Metric.mem_closedBall_self hR0
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hP'' x₀ hx₀_mem)
  have hh0 : 0 ≤ h := by rw [hh_def]; positivity
  let Knn : ℝ≥0 := ⟨K, hK0⟩
  have hfderiv_lip : LipschitzOnWith Knn (fderiv ℝ P) (Metric.closedBall x₀ R) :=
    (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le hP' fun x hx ↦ hP'' x hx
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hx1_sub : koganIter P x₀ U₀ 1 - x₀ = -U₀ (P x₀) := by
      simp [koganIter_succ, sub_eq_add_neg]
    have hx1_norm : ‖koganIter P x₀ U₀ 1 - x₀‖ ≤ B * η := by
      rw [hx1_sub, norm_neg]
      exact (ContinuousLinearMap.le_opNorm U₀ (P x₀)).trans (mul_le_mul hB hη (norm_nonneg _) hB0)
    have hx1_mem : koganIter P x₀ U₀ 1 ∈ koganRegion a B η x₀ := by
      rw [mem_koganRegion_iff]
      have h1 : B * η ≤ koganRadiusFactor a * (B * η) :=
        le_mul_of_one_le_left (mul_nonneg hB0 hη0) hrad_gt.le
      linarith
    have hid0 : ContinuousLinearMap.id ℝ Y - (fderiv ℝ P x₀).comp U₀ = 0 :=
      sub_eq_zero.mpr hU₀_right.symm
    have hP1 : ‖P (koganIter P x₀ U₀ 1)‖ ≤ koganBeta h 1 * h ^ (2 ^ 1 - 1) * η := by
      have ht := kogan_taylor_step (R := R) hP hfderiv_lip hx₀_mem hx1_mem hx1_sub
      rw [hid0, norm_zero, zero_mul, zero_add] at ht
      have hsq : ‖koganIter P x₀ U₀ 1 - x₀‖ ^ 2 ≤ (B * η) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx1_norm 2
      have hcalc : (K / 2) * (B * η) ^ 2 = (1 / 2) * h * η := by rw [hh_def]; ring
      simpa [koganBeta_one] using
        ht.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq hcalc)
    have hdef1 : ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀‖ ≤
        koganA h 1 * h ^ (2 ^ (1 - 1)) := by
      have heq : ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀ =
          (fderiv ℝ P x₀ - fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀ := by
        rw [ContinuousLinearMap.sub_comp, hU₀_right]
      have hlip := hfderiv_lip.norm_sub_le hx₀_mem hx1_mem
      have hcalc : K * (B * η) * B = h := by rw [hh_def]; ring
      rw [heq]
      calc ‖(fderiv ℝ P x₀ - fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀‖
          ≤ ‖fderiv ℝ P x₀ - fderiv ℝ P (koganIter P x₀ U₀ 1)‖ * ‖U₀‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K * ‖x₀ - koganIter P x₀ U₀ 1‖) * B :=
            mul_le_mul hlip hB (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ = K * ‖koganIter P x₀ U₀ 1 - x₀‖ * B := by rw [norm_sub_rev]
        _ ≤ K * (B * η) * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1_norm hK0) hB0
        _ = koganA h 1 * h ^ (2 ^ (1 - 1)) := by simp [koganA_one, hcalc]
    have hU1 : ‖koganInvApprox P x₀ U₀ 1‖ ≤ koganC h 1 * B := by
      rw [koganInvApprox_succ_eq_comp_add, koganInvApprox_zero]
      have hdef1' :
          ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀‖ ≤ h := by
        simpa [koganA_one] using hdef1
      calc ‖U₀.comp (ContinuousLinearMap.id ℝ Y +
              (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀))‖
          ≤ ‖U₀‖ * ‖ContinuousLinearMap.id ℝ Y +
              (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * (‖ContinuousLinearMap.id ℝ Y‖ +
              ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P (koganIter P x₀ U₀ 1)).comp U₀‖) :=
            mul_le_mul hB (norm_add_le _ _) (norm_nonneg _) hB0
        _ ≤ B * (1 + h) :=
            mul_le_mul_of_nonneg_left (add_le_add ContinuousLinearMap.norm_id_le hdef1') hB0
        _ = koganC h 1 * B := by rw [koganC_one]; ring
    have hgam1 : ‖koganIter P x₀ U₀ 1 - x₀‖ ≤ koganGamma h 1 * B * η := by
      rw [koganGamma_one]; linarith
    refine ⟨hx1_mem, ?_, hP1, hdef1, hU1, hgam1⟩
    simpa [koganAlpha_one] using hx1_norm
  | succ m hm1 ih =>
    rcases ih with ⟨hxm_mem, _, hPm, hdef_m, hUm, hgamm⟩
    let xm := koganIter P x₀ U₀ m
    let xm1 := koganIter P x₀ U₀ (m + 1)
    let Um := koganInvApprox P x₀ U₀ m
    have hstep_sub : xm1 - xm = -Um (P xm) := by
      simp [xm1, xm, Um, koganIter_succ, sub_eq_add_neg]
    have hstep_norm : ‖xm1 - xm‖ ≤ koganAlpha h (m + 1) * h ^ (2 ^ m - 1) * B * η := by
      rw [hstep_sub, norm_neg, koganAlpha_succ_of_pos h hm1]
      calc ‖Um (P xm)‖ ≤ ‖Um‖ * ‖P xm‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (koganC h m * B) * (koganBeta h m * h ^ (2 ^ m - 1) * η) :=
            mul_le_mul hUm hPm (norm_nonneg _) (mul_nonneg (koganC_nonneg hh0 m) hB0)
        _ = (koganC h m * koganBeta h m) * h ^ (2 ^ m - 1) * B * η := by ring
    have hgam_succ : ‖xm1 - x₀‖ ≤ koganGamma h (m + 1) * B * η := by
      calc ‖xm1 - x₀‖ = ‖(xm1 - xm) + (xm - x₀)‖ := by abel_nf
        _ ≤ ‖xm1 - xm‖ + ‖xm - x₀‖ := norm_add_le _ _
        _ ≤ koganAlpha h (m + 1) * h ^ (2 ^ m - 1) * B * η + koganGamma h m * B * η :=
            add_le_add hstep_norm hgamm
        _ = (koganGamma h m + koganEps h (m + 1)) * B * η := by
            simp only [koganEps_apply, Nat.add_sub_cancel]; ring
        _ = koganGamma h (m + 1) * B * η := by rw [koganGamma_succ]
    have hxm1_mem : xm1 ∈ koganRegion a B η x₀ := by
      rw [mem_koganRegion_iff]
      exact hgam_succ.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (koganGamma_le_radiusFactor ha hh0 hha (m + 1)) hB0) hη0)
    have hdef_mm : ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um‖ ≤
        (koganA h m) ^ 2 * h ^ (2 ^ m) := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hdef_prev :
          ‖ContinuousLinearMap.id ℝ Y -
            (fderiv ℝ P (koganIter P x₀ U₀ (j + 1))).comp (koganInvApprox P x₀ U₀ j)‖ ≤
            koganA h (j + 1) * h ^ (2 ^ j) := by
        simpa using hdef_m
      have hid_sq := id_sub_fderiv_comp_koganInvApprox P x₀ U₀ j
      have hpow : (h ^ (2 ^ j)) ^ 2 = h ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, ← pow_succ]
      calc ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um‖
          = ‖(ContinuousLinearMap.id ℝ Y -
                (fderiv ℝ P (koganIter P x₀ U₀ (j + 1))).comp (koganInvApprox P x₀ U₀ j)).comp
              (ContinuousLinearMap.id ℝ Y -
                (fderiv ℝ P (koganIter P x₀ U₀ (j + 1))).comp (koganInvApprox P x₀ U₀ j))‖ := by
              rw [← hid_sq]
        _ ≤ ‖ContinuousLinearMap.id ℝ Y -
                (fderiv ℝ P (koganIter P x₀ U₀ (j + 1))).comp (koganInvApprox P x₀ U₀ j)‖ *
              ‖ContinuousLinearMap.id ℝ Y -
                (fderiv ℝ P (koganIter P x₀ U₀ (j + 1))).comp (koganInvApprox P x₀ U₀ j)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (koganA h (j + 1) * h ^ (2 ^ j)) * (koganA h (j + 1) * h ^ (2 ^ j)) :=
            mul_self_le_mul_self (norm_nonneg _) hdef_prev
        _ = (koganA h (j + 1)) ^ 2 * (h ^ (2 ^ j)) ^ 2 := by ring
        _ = (koganA h (j + 1)) ^ 2 * h ^ (2 ^ (j + 1)) := by rw [hpow]
    have hPm1 : ‖P xm1‖ ≤ koganBeta h (m + 1) * h ^ (2 ^ (m + 1) - 1) * η := by
      have ht := kogan_taylor_step (R := R) hP hfderiv_lip hxm_mem hxm1_mem hstep_sub
      have h1 : ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um‖ * ‖P xm‖ ≤
          (koganA h m) ^ 2 * koganBeta h m * h ^ (2 ^ (m + 1) - 1) * η := by
        have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
          have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ']; omega
        calc ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um‖ * ‖P xm‖
            ≤ ((koganA h m) ^ 2 * h ^ (2 ^ m)) *
                (koganBeta h m * h ^ (2 ^ m - 1) * η) :=
              mul_le_mul hdef_mm hPm (norm_nonneg _)
                (mul_nonneg (sq_nonneg _) (pow_nonneg hh0 _))
          _ = (koganA h m) ^ 2 * koganBeta h m * (h ^ (2 ^ m) * h ^ (2 ^ m - 1)) * η := by ring
          _ = (koganA h m) ^ 2 * koganBeta h m * h ^ (2 ^ (m + 1) - 1) * η := by
              rw [← pow_add, hexp]
      have h2 : (K / 2) * ‖xm1 - xm‖ ^ 2 ≤
          (1 / 2) * (koganAlpha h (m + 1)) ^ 2 * h ^ (2 ^ (m + 1) - 1) * η := by
        have hsq : ‖xm1 - xm‖ ^ 2 ≤ (koganAlpha h (m + 1) * h ^ (2 ^ m - 1) * B * η) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
        have hexp : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
          have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [pow_succ']; omega
        calc (K / 2) * ‖xm1 - xm‖ ^ 2
            ≤ (K / 2) * (koganAlpha h (m + 1) * h ^ (2 ^ m - 1) * B * η) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (1 / 2) * (koganAlpha h (m + 1)) ^ 2 *
                ((h ^ (2 ^ m - 1)) ^ 2 * (B ^ 2 * η * K)) * η := by ring
          _ = (1 / 2) * (koganAlpha h (m + 1)) ^ 2 *
                (h ^ (2 * (2 ^ m - 1)) * h ^ 1) * η := by
              rw [← hh_def, ← pow_mul, mul_comm (2 ^ m - 1) 2, pow_one]
          _ = (1 / 2) * (koganAlpha h (m + 1)) ^ 2 * h ^ (2 ^ (m + 1) - 1) * η := by
              rw [← pow_add, hexp]
      have hKnn : (Knn : ℝ) = K := rfl
      rw [hKnn] at ht
      rw [koganBeta_succ_of_pos h hm1]
      linarith
    have hdef_m1 : ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm1).comp Um‖ ≤
        koganA h (m + 1) * h ^ (2 ^ m) := by
      have heq : ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm1).comp Um =
          (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um) +
            (fderiv ℝ P xm - fderiv ℝ P xm1).comp Um := by
        rw [ContinuousLinearMap.sub_comp]
        abel
      have hlip : ‖fderiv ℝ P xm - fderiv ℝ P xm1‖ ≤ K * ‖xm - xm1‖ :=
        hfderiv_lip.norm_sub_le hxm_mem hxm1_mem
      have hterm2 : ‖(fderiv ℝ P xm - fderiv ℝ P xm1).comp Um‖ ≤
          koganAlpha h (m + 1) * koganC h m * h ^ (2 ^ m) := by
        have hexp : (2 ^ m - 1) + 1 = 2 ^ m := by
          have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
        calc ‖(fderiv ℝ P xm - fderiv ℝ P xm1).comp Um‖
            ≤ ‖fderiv ℝ P xm - fderiv ℝ P xm1‖ * ‖Um‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K * ‖xm - xm1‖) * (koganC h m * B) :=
              mul_le_mul hlip hUm (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
          _ = K * ‖xm1 - xm‖ * (koganC h m * B) := by rw [norm_sub_rev]
          _ ≤ K * (koganAlpha h (m + 1) * h ^ (2 ^ m - 1) * B * η) * (koganC h m * B) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_norm hK0)
                (mul_nonneg (koganC_nonneg hh0 m) hB0)
          _ = koganAlpha h (m + 1) * koganC h m * (h ^ (2 ^ m - 1) * (B ^ 2 * η * K)) := by ring
          _ = koganAlpha h (m + 1) * koganC h m * (h ^ (2 ^ m - 1) * h ^ 1) := by
              rw [← hh_def, pow_one]
          _ = koganAlpha h (m + 1) * koganC h m * h ^ (2 ^ m) := by rw [← pow_add, hexp]
      rw [heq, koganA_succ_of_pos h hm1]
      calc ‖(ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um) +
              (fderiv ℝ P xm - fderiv ℝ P xm1).comp Um‖
          ≤ ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm).comp Um‖ +
              ‖(fderiv ℝ P xm - fderiv ℝ P xm1).comp Um‖ := norm_add_le _ _
        _ ≤ (koganA h m) ^ 2 * h ^ (2 ^ m) +
              koganAlpha h (m + 1) * koganC h m * h ^ (2 ^ m) := add_le_add hdef_mm hterm2
        _ = ((koganA h m) ^ 2 + koganAlpha h (m + 1) * koganC h m) * h ^ (2 ^ m) := by ring
    have hUm1 : ‖koganInvApprox P x₀ U₀ (m + 1)‖ ≤ koganC h (m + 1) * B := by
      rw [koganInvApprox_succ_eq_comp_add, koganC_succ_of_pos h hm1]
      calc ‖Um.comp (ContinuousLinearMap.id ℝ Y +
              (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm1).comp Um))‖
          ≤ ‖Um‖ * ‖ContinuousLinearMap.id ℝ Y +
              (ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm1).comp Um)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (koganC h m * B) * (‖ContinuousLinearMap.id ℝ Y‖ +
              ‖ContinuousLinearMap.id ℝ Y - (fderiv ℝ P xm1).comp Um‖) :=
            mul_le_mul hUm (norm_add_le _ _) (norm_nonneg _)
              (mul_nonneg (koganC_nonneg hh0 m) hB0)
        _ ≤ (koganC h m * B) * (1 + koganA h (m + 1) * h ^ (2 ^ m)) :=
            mul_le_mul_of_nonneg_left (add_le_add ContinuousLinearMap.norm_id_le hdef_m1)
              (mul_nonneg (koganC_nonneg hh0 m) hB0)
        _ = koganC h m * (1 + koganA h (m + 1) * h ^ (2 ^ m)) * B := by ring
    simpa only [Nat.add_sub_cancel] using
      ⟨hxm1_mem, hstep_norm, hPm1, hdef_m1, hUm1, hgam_succ⟩

/-- Multi-step distance bound `\eqref{fundamental}` for `1 ≤ n`:
`‖x_{n+p} - x_n‖ ≤ (h (1 + h) / 2) * (S^{n-1} / (1 - S)) * (N₁ h)^{2^n - 2} * B * η`. -/
theorem kogan_norm_add_sub_le {P : X → Y} {x₀ : X} {U₀ : Y →L[ℝ] X} {a B η K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ Y)
    (hB : ‖U₀‖ ≤ B) (hη : ‖P x₀‖ ≤ η)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ‖koganIter P x₀ U₀ (n + p) - koganIter P x₀ U₀ n‖ ≤
      (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ n - 2) * B * η := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hrad0 : 0 ≤ koganRadiusFactor a * B * η :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (one_lt_koganRadiusFactor ha).le) hB0) hη0
  have hx₀_mem : x₀ ∈ koganRegion a B η x₀ := by
    rw [koganRegion_def]; exact Metric.mem_closedBall_self hrad0
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hP'' x₀ hx₀_mem)
  have hh0 : 0 ≤ h := by rw [hh_def]; positivity
  have hind := kogan_inductive_bounds ha hU₀_right hB hη hP hP' hP'' hh_def hha
  have htele : ∀ q : ℕ, ‖koganIter P x₀ U₀ (n + q) - koganIter P x₀ U₀ n‖ ≤
      (∑ k ∈ Finset.Icc (n + 1) (n + q), koganEps h k) * B * η := by
    intro q
    induction q with
    | zero =>
      have hemp : Finset.Icc (n + 1) (n + 0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hemp, Finset.sum_empty, Nat.add_zero, sub_self, norm_zero, zero_mul, zero_mul]
    | succ q ih =>
      have hIcc : Finset.Icc (n + 1) (n + (q + 1)) =
          insert (n + (q + 1)) (Finset.Icc (n + 1) (n + q)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep := (hind (n + (q + 1)) (by omega)).2.1
      rw [show n + (q + 1) - 1 = n + q by omega] at hstep
      calc ‖koganIter P x₀ U₀ (n + (q + 1)) - koganIter P x₀ U₀ n‖
          = ‖(koganIter P x₀ U₀ (n + q + 1) - koganIter P x₀ U₀ (n + q)) +
              (koganIter P x₀ U₀ (n + q) - koganIter P x₀ U₀ n)‖ := by abel_nf
        _ ≤ ‖koganIter P x₀ U₀ (n + q + 1) - koganIter P x₀ U₀ (n + q)‖ +
              ‖koganIter P x₀ U₀ (n + q) - koganIter P x₀ U₀ n‖ := norm_add_le _ _
        _ ≤ koganEps h (n + (q + 1)) * B * η +
              (∑ k ∈ Finset.Icc (n + 1) (n + q), koganEps h k) * B * η :=
            add_le_add hstep ih
        _ = (koganEps h (n + (q + 1)) +
              ∑ k ∈ Finset.Icc (n + 1) (n + q), koganEps h k) * B * η := by ring
        _ = (∑ k ∈ Finset.Icc (n + 1) (n + (q + 1)), koganEps h k) * B * η := by
            rw [hIcc, Finset.sum_insert (by simp)]
  have hsum := sum_koganEps_Icc_le ha hh0 hha hn p
  calc ‖koganIter P x₀ U₀ (n + p) - koganIter P x₀ U₀ n‖
      ≤ (∑ k ∈ Finset.Icc (n + 1) (n + p), koganEps h k) * B * η := htele p
    _ ≤ ((h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
          (koganN1 h * h) ^ (2 ^ n - 2)) * B * η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hB0) hη0
    _ = (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
          (koganN1 h * h) ^ (2 ^ n - 2) * B * η := by ring

/-- **Theorem 1 of Kogan, Sapir, Sapir, Sapir, and Sapir**:
Under the semilocal Kantorovich-type hypotheses `‖U₀‖ ≤ B`, `‖P(x₀)‖ ≤ η`, `‖P''(x)‖ ≤ K` on
`G = koganRegion a B η x₀`, and `h = B^2 η K ≤ a` (where `a^3 + 2 a^2 + 3 a - 2 = 0`), Kogan's
derivative-free-inversion process `x_{n+1} = x_n - U_n P(x_n)` converges to a root `xStar ∈ G`
of `P(x) = 0` with the doubly-exponential error estimate `\eqref{inTheorem}` for all `n ≥ 1`. -/
theorem koganTheorem1 [CompleteSpace X] {P : X → Y} {x₀ : X} {U₀ : Y →L[ℝ] X} {a B η K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ Y)
    (hB : ‖U₀‖ ≤ B) (hη : ‖P x₀‖ ≤ η)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    ∃ xStar ∈ koganRegion a B η x₀,
      P xStar = 0 ∧
      Filter.Tendsto (koganIter P x₀ U₀) Filter.atTop (nhds xStar) ∧
      (∀ n : ℕ, 1 ≤ n → ‖koganIter P x₀ U₀ n - xStar‖ ≤
        (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
          (koganN1 h * h) ^ (2 ^ n - 2) * B * η) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hrad0 : 0 ≤ koganRadiusFactor a * B * η :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (one_lt_koganRadiusFactor ha).le) hB0) hη0
  have hx₀_mem : x₀ ∈ koganRegion a B η x₀ := by
    rw [koganRegion_def]; exact Metric.mem_closedBall_self hrad0
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hP'' x₀ hx₀_mem)
  have hh0 : 0 ≤ h := by rw [hh_def]; positivity
  have hind := kogan_inductive_bounds ha hU₀_right hB hη hP hP' hP'' hh_def hha
  let x : ℕ → X := koganIter P x₀ U₀
  let E : ℕ → ℝ := fun n ↦
    (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
      (koganN1 h * h) ^ (2 ^ n - 2) * (B * η)
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) :=
    tendsto_koganErrorBound_zero ha hh0 hha (mul_nonneg hB0 hη0)
  have hdiff_E : ∀ n p : ℕ, 1 ≤ n → ‖x (n + p) - x n‖ ≤ E n := by
    intro n p hn
    simpa only [E, mul_assoc] using
      kogan_norm_add_sub_le ha hU₀_right hB hη hP hP' hP'' hh_def hha hn p
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      ((hE_lim.eventually (gt_mem_nhds hε)).and (Filter.eventually_ge_atTop 1)).exists
    have hbound : ∀ {u v : ℕ}, N ≤ u → u ≤ v → dist (x u) (x v) < ε := by
      intro u v hu huv
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le huv
      have hu1 : 1 ≤ u := hN.2.trans hu
      have hS0 : 0 ≤ koganS h := (koganS_pos hh0).le
      have hS1 : koganS h < 1 := koganS_lt_one h
      have h1S : 0 < 1 - koganS h := sub_pos.mpr hS1
      have hNh0 : 0 ≤ koganN1 h * h :=
        mul_nonneg (by linarith [koganN1_ge_three_halves hh0]) hh0
      have hNh1 : koganN1 h * h ≤ 1 := koganN1_mul_le_one ha hh0 hha
      have hE_mono : E u ≤ E N := by
        have hSpow : (koganS h) ^ (u - 1) ≤ (koganS h) ^ (N - 1) :=
          pow_le_pow_of_le_one hS0 hS1.le (by omega)
        have hNhpow : (koganN1 h * h) ^ (2 ^ u - 2) ≤ (koganN1 h * h) ^ (2 ^ N - 2) := by
          have hp : 2 ^ N ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
          exact pow_le_pow_of_le_one hNh0 hNh1 (by omega)
        dsimp only [E]
        have hpre : 0 ≤ h * (1 + h) / 2 := by positivity
        have hdiv : (koganS h) ^ (u - 1) / (1 - koganS h) ≤
            (koganS h) ^ (N - 1) / (1 - koganS h) :=
          div_le_div_of_nonneg_right hSpow h1S.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hdiv hpre) hNhpow
            (pow_nonneg hNh0 _) (by positivity))
          (mul_nonneg hB0 hη0)
      calc dist (x u) (x (u + p)) = ‖x (u + p) - x u‖ := by rw [dist_comm, dist_eq_norm]
        _ ≤ E u := hdiff_E u p hu1
        _ ≤ E N := hE_mono
        _ < ε := hN.1
    refine ⟨N, fun u hu v hv ↦ ?_⟩
    rcases le_total u v with huv | huv
    · exact hbound hu huv
    · rw [dist_comm]
      exact hbound hv huv
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_mem : xStar ∈ koganRegion a B η x₀ := by
    rw [mem_koganRegion_iff]
    have hlim_norm : Filter.Tendsto (fun k : ℕ ↦ ‖x k - x₀‖) Filter.atTop (nhds ‖xStar - x₀‖) :=
      (hx_lim.sub (tendsto_const_nhds (x := x₀))).norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_mem := (hind k hk).1
    rwa [mem_koganRegion_iff] at hk_mem
  have hP_lim : Filter.Tendsto (fun k : ℕ ↦ ‖P (x k)‖) Filter.atTop (nhds ‖P xStar‖) :=
    ((hP xStar hxStar_mem).continuousAt.tendsto.comp hx_lim).norm
  have hP_bound : ∀ᶠ k : ℕ in Filter.atTop,
      ‖P (x k)‖ ≤ (h ^ 2 * koganEps h k + (1 / 2) * h * (koganEps h k) ^ 2) * η := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hPk := (hind k (by omega : 1 ≤ k)).2.2.1
    have hβk := koganBeta_mul_pow_le ha hh0 hha hk
    calc ‖P (x k)‖ ≤ koganBeta h k * h ^ (2 ^ k - 1) * η := hPk
      _ ≤ (h ^ 2 * koganEps h k + (1 / 2) * h * (koganEps h k) ^ 2) * η :=
          mul_le_mul_of_nonneg_right hβk hη0
  have hε_lim : Filter.Tendsto (koganEps h) Filter.atTop (nhds 0) :=
    tendsto_koganEps_zero ha hh0 hha
  have hP_zero_lim : Filter.Tendsto
      (fun k : ℕ ↦ (h ^ 2 * koganEps h k + (1 / 2) * h * (koganEps h k) ^ 2) * η)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ h ^ 2 * koganEps h k) Filter.atTop (nhds 0) := by
      simpa using hε_lim.const_mul (h ^ 2)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2) * h * (koganEps h k) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (hε_lim.pow 2).const_mul ((1 / 2) * h)
    simpa using (h1.add h2).mul_const η
  have hP_norm_zero : Filter.Tendsto (fun k : ℕ ↦ ‖P (x k)‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP_zero_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hP_bound
  have hPxStar : P xStar = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hP_lim hP_norm_zero)
  have herr : ∀ n : ℕ, 1 ≤ n → ‖x n - xStar‖ ≤
      (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
        (koganN1 h * h) ^ (2 ^ n - 2) * B * η := by
    intro n hn
    have hx_shift : Filter.Tendsto (fun p : ℕ ↦ x (n + p)) Filter.atTop (nhds xStar) := by
      simpa only [Function.comp_def, Nat.add_comm] using hx_lim.comp (tendsto_add_atTop_nat n)
    have hlim_sub : Filter.Tendsto (fun p : ℕ ↦ ‖x (n + p) - x n‖)
        Filter.atTop (nhds ‖xStar - x n‖) :=
      (hx_shift.sub (tendsto_const_nhds (x := x n))).norm
    rw [norm_sub_rev]
    exact le_of_tendsto hlim_sub
      (Filter.Eventually.of_forall fun p ↦
        kogan_norm_add_sub_le ha hU₀_right hB hη hP hP' hP'' hh_def hha hn p)
  exact ⟨xStar, hxStar_mem, hPxStar, hx_lim, herr⟩

/-- Specialization of `koganTheorem1` to self-maps `P : X → X` on a real Banach space. -/
theorem koganTheorem1_self [CompleteSpace X] {P : X → X} {x₀ : X} {U₀ : X →L[ℝ] X} {a B η K h : ℝ}
    (ha : a ^ 3 + 2 * a ^ 2 + 3 * a - 2 = 0)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ X)
    (hB : ‖U₀‖ ≤ B) (hη : ‖P x₀‖ ≤ η)
    (hP : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ koganRegion a B η x₀, DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ koganRegion a B η x₀, ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh_def : h = B ^ 2 * η * K) (hha : h ≤ a) :
    ∃ xStar ∈ koganRegion a B η x₀,
      P xStar = 0 ∧
      Filter.Tendsto (koganIter P x₀ U₀) Filter.atTop (nhds xStar) ∧
      (∀ n : ℕ, 1 ≤ n → ‖koganIter P x₀ U₀ n - xStar‖ ≤
        (h * (1 + h) / 2) * ((koganS h) ^ (n - 1) / (1 - koganS h)) *
          (koganN1 h * h) ^ (2 ^ n - 2) * B * η) :=
  koganTheorem1 ha hU₀_right hB hη hP hP' hP'' hh_def hha

end ConvergenceTheorem

end Papers.arxiv_2105_05740
