module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Devon Troester, "A Multilevel
   Approach to Stochastic Trace Estimation", arXiv:2103.10516, https://arxiv.org/abs/2103.10516.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error Bounds for Multilevel Stochastic Trace Estimation

Formalization (under standard Lean axioms) of Section 4 (*Error bounds for multilevel methods*,
lines 198–252) of
Eric Hallman and Devon Troester, *A Multilevel Approach to Stochastic Trace Estimation*
(arXiv:2103.10516v1, `main.tex`), establishing unbiasedness, exact
Rademacher variance, finite-sample sub-gamma concentration, sample-allocation
$(\varepsilon, \delta)$ guarantees, and cost formulas for multilevel Rademacher trace estimators.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2103_10516`:

- **Block-diagonal multilevel matrix representation and norm identities**:
  - `Papers.arxiv_2103_10516.multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.multilevelBlockDiag_def`,
    `Papers.arxiv_2103_10516.multilevelBlockDiag_apply`,
    `Papers.arxiv_2103_10516.multilevelBlockDiag_zero_left`,
    `Papers.arxiv_2103_10516.multilevelBlockDiag_apply_diag`.
  - `Papers.arxiv_2103_10516.frobenius_norm_sq_multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.l2_opNorm_multilevelBlockDiag`.
- **Multilevel trace estimator, unbiasedness, and exact Rademacher variance**:
  - `Papers.arxiv_2103_10516.multilevelTraceEst`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_def`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_eq_sum_hutchinsonSampleEst`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_zero_levels`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_one_level`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_zero_matrix`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_sub_trace`.
  - `Papers.arxiv_2103_10516.integral_multilevelTraceEst_eq_trace_rademacher`,
    `Papers.arxiv_2103_10516.variance_multilevelTraceEst_rademacher_general`,
    `Papers.arxiv_2103_10516.variance_multilevelTraceEst_rademacher`.
- **Zero-diagonal Rademacher quadratic-form tail bounds**:
  - `Papers.arxiv_2103_10516.measureReal_abs_quadForm_ge_le_rademacher_zeroDiag_sharp`,
    `Papers.arxiv_2103_10516.measureReal_abs_quadForm_ge_le_cortinovisKressner`.
- **Multilevel tail bounds, sample allocation, cost formula, and non-vacuity**:
  - `Papers.arxiv_2103_10516.quadForm_multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.measureReal_abs_multilevelTraceEst_sub_trace_ge_le_sharp`,
    `Papers.arxiv_2103_10516.measureReal_abs_multilevelTraceEst_sub_trace_ge_le`, and
    `measureReal_abs_multilevelTraceEst_sub_trace_ge_eq_zero_of_offDiagPart_eq_zero`.
  - `Papers.arxiv_2103_10516.multilevelErrorProxy`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy_def`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy_zero_left`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy_zero_right`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy_nonneg`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy_pos_of_ne_zero`.
  - `Papers.arxiv_2103_10516.multilevelSampleMultiplier`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier_def`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier_zero_levels`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier_zero_matrices`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier_zero_costs`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier_nonneg`,
    `Papers.arxiv_2103_10516.measureReal_abs_multilevelTraceEst_sub_trace_ge_le_delta`.
  - `Papers.arxiv_2103_10516.sum_multilevelSampleAllocation_cost_eq`,
    `Papers.arxiv_2103_10516.sum_multilevelSampleAllocation_cost_one_level`,
    `Papers.arxiv_2103_10516.exists_nontrivial_multilevel_trace_error_bound_witness`.

## Source correspondence

- `main.tex` (arXiv:2103.10516v1), Section 4
  (`\label{sec:errbounds}`, lines 198–252):
  - Multilevel estimator `\label{eqn:multiEstimator2}` (lines 208–211):
    `Papers.arxiv_2103_10516.multilevelTraceEst`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_eq_sum_hutchinsonSampleEst`,
    `Papers.arxiv_2103_10516.multilevelTraceEst_sub_trace`,
    `Papers.arxiv_2103_10516.integral_multilevelTraceEst_eq_trace_rademacher`,
    `Papers.arxiv_2103_10516.variance_multilevelTraceEst_rademacher`.
  - Cortinovis–Kressner bound `\label{thm:kressner}`, `\label{eqn:kressnerBound}` (lines 212–217):
    `Papers.arxiv_2103_10516.measureReal_abs_quadForm_ge_le_cortinovisKressner` (plus sharpened
    constant `4` in
    `Papers.arxiv_2103_10516.measureReal_abs_quadForm_ge_le_rademacher_zeroDiag_sharp`).
  - Block-diagonal reduction (lines 235–239):
    `Papers.arxiv_2103_10516.multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.multilevelBlockDiag_apply_diag`,
    `Papers.arxiv_2103_10516.frobenius_norm_sq_multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.l2_opNorm_multilevelBlockDiag`,
    `Papers.arxiv_2103_10516.ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag`.
  - Main multilevel error bound `\label{thm:dethm}`, `\label{eqn:multiBound}`, `\label{eqn:demu}`
    (lines 220–241):
    `Papers.arxiv_2103_10516.measureReal_abs_multilevelTraceEst_sub_trace_ge_le`,
    `Papers.arxiv_2103_10516.multilevelErrorProxy`,
    `Papers.arxiv_2103_10516.multilevelSampleMultiplier`,
    `Papers.arxiv_2103_10516.measureReal_abs_multilevelTraceEst_sub_trace_ge_le_delta`.
  - Multilevel and single-level total cost formula (lines 243–248):
    `Papers.arxiv_2103_10516.sum_multilevelSampleAllocation_cost_eq`,
    `Papers.arxiv_2103_10516.sum_multilevelSampleAllocation_cost_one_level`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_10516

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Block-diagonal multilevel matrix and Frobenius / operator norm identities -/

private lemma frobenius_norm_sq_eq_sum_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖) ^ 2 = ∑ i : ι₁, ∑ j : ι₂, M i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

section BlockDiag

variable {d : Type*}

/-- Block-diagonal real matrix indexed by `(Σ k : Fin L, Fin (m k)) × d` whose `(k, i)`-th diagonal
`d × d` block equals `(m k : ℝ)⁻¹ • B k` and whose off-block entries vanish. -/
noncomputable def multilevelBlockDiag {L : ℕ} (B : Fin L → Matrix d d ℝ) (m : Fin L → ℕ) :
    Matrix ((Σ k : Fin L, Fin (m k)) × d) ((Σ k : Fin L, Fin (m k)) × d) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (m p.1.1 : ℝ)⁻¹ * B p.1.1 p.2 q.2 else 0

/-- Definitional unfolding of `Papers.arxiv_2103_10516.multilevelBlockDiag`. -/
lemma multilevelBlockDiag_def {L : ℕ} (B : Fin L → Matrix d d ℝ) (m : Fin L → ℕ) :
    multilevelBlockDiag B m =
      Matrix.of fun p q ↦ if p.1 = q.1 then (m p.1.1 : ℝ)⁻¹ * B p.1.1 p.2 q.2 else 0 := by rfl

@[simp, grind =]
lemma multilevelBlockDiag_apply {L : ℕ} (B : Fin L → Matrix d d ℝ) (m : Fin L → ℕ)
    (p q : (Σ k : Fin L, Fin (m k)) × d) :
    multilevelBlockDiag B m p q =
      if p.1 = q.1 then (m p.1.1 : ℝ)⁻¹ * B p.1.1 p.2 q.2 else 0 := by rfl

@[simp, grind =]
lemma multilevelBlockDiag_zero_left {L : ℕ} (m : Fin L → ℕ) :
    multilevelBlockDiag (0 : Fin L → Matrix d d ℝ) m = 0 := by
  ext p q; simp

/-- Every diagonal entry of `multilevelBlockDiag B m` vanishes whenever each block `B k` has zero
diagonal. -/
theorem multilevelBlockDiag_apply_diag {L : ℕ} {B : Fin L → Matrix d d ℝ}
    (hB : ∀ k i, B k i i = 0) (m : Fin L → ℕ) (p : (Σ k : Fin L, Fin (m k)) × d) :
    multilevelBlockDiag B m p p = 0 := by
  simp [hB]

/-- Squared Frobenius norm of `multilevelBlockDiag B m` for positive sample counts `0 < m k`:
`‖multilevelBlockDiag B m‖_F ^ 2 = ∑ k : Fin L, ‖B k‖_F ^ 2 / m k`. -/
theorem frobenius_norm_sq_multilevelBlockDiag [Fintype d] {L : ℕ} (B : Fin L → Matrix d d ℝ)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) :
    (open scoped Matrix.Norms.Frobenius in ‖multilevelBlockDiag B m‖) ^ 2 =
      ∑ k : Fin L, (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ) := by
  rw [frobenius_norm_sq_eq_sum_sq]
  simp_rw [Fintype.sum_prod_type]
  have hrow (s₁ : Σ k : Fin L, Fin (m k)) :
      (∑ i : d, ∑ s₂ : Σ k : Fin L, Fin (m k), ∑ j : d,
          multilevelBlockDiag B m (s₁, i) (s₂, j) ^ 2) =
        (m s₁.1 : ℝ)⁻¹ ^ 2 * (open scoped Matrix.Norms.Frobenius in ‖B s₁.1‖) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_eq_single s₁
      (fun s₂ _ hs₂ ↦ by simp [hs₂.symm])
      (fun h ↦ absurd (Finset.mem_univ s₁) h),
      frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_pow]
  simp_rw [hrow, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmk : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmk]

/-- Euclidean operator norm of `multilevelBlockDiag B m` for `L > 0` and positive sample counts
`0 < m k`: `‖multilevelBlockDiag B m‖_2 = max_{k : Fin L} ‖B k‖_2 / m k`. -/
theorem l2_opNorm_multilevelBlockDiag [Fintype d] [DecidableEq d] {L : ℕ} [NeZero L]
    (B : Fin L → Matrix d d ℝ) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) :
    (open scoped Matrix.Norms.L2Operator in ‖multilevelBlockDiag B m‖) =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
        (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  set M := multilevelBlockDiag B m
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin L ↦ ‖B k‖ / (m k : ℝ)
  have hS_nonneg : 0 ≤ S := by
    have hk₀ : (0 : Fin L) ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ 0
    exact (div_nonneg (norm_nonneg (B 0)) (Nat.cast_nonneg (m 0))).trans
      (Finset.le_sup' (fun k : Fin L ↦ ‖B k‖ / (m k : ℝ)) hk₀)
  have hcoord (v : EuclideanSpace ℝ ((Σ k : Fin L, Fin (m k)) × d))
      (s : Σ k : Fin L, Fin (m k)) (i : d) :
      (M.toEuclideanLin v).ofLp (s, i) =
        (m s.1 : ℝ)⁻¹ *
          ((B s.1).toEuclideanLin (WithLp.toLp 2 fun j : d ↦ v.ofLp (s, j))).ofLp i := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single s
      (fun s' _ hs' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [M, hs'.symm])
      (fun h ↦ absurd (Finset.mem_univ s) h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [M, mul_assoc]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun v ↦ ?_
    let u (s : Σ k : Fin L, Fin (m k)) : EuclideanSpace ℝ d :=
      WithLp.toLp 2 fun j : d ↦ v.ofLp (s, j)
    have hMv_sq : ‖M.toEuclideanLin v‖ ^ 2 =
        ∑ s : Σ k : Fin L, Fin (m k),
          ((m s.1 : ℝ)⁻¹ * ‖(B s.1).toEuclideanLin (u s)‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, hcoord v s i, u, mul_pow]
    have hblock (s : Σ k : Fin L, Fin (m k)) :
        ((m s.1 : ℝ)⁻¹ * ‖(B s.1).toEuclideanLin (u s)‖) ^ 2 ≤ S ^ 2 * ‖u s‖ ^ 2 := by
      have hmul : (m s.1 : ℝ)⁻¹ * ‖(B s.1).toEuclideanLin (u s)‖ ≤ S * ‖u s‖ := by
        calc (m s.1 : ℝ)⁻¹ * ‖(B s.1).toEuclideanLin (u s)‖
            ≤ (m s.1 : ℝ)⁻¹ * (‖B s.1‖ * ‖u s‖) :=
              mul_le_mul_of_nonneg_left ((B s.1).l2_opNorm_mulVec (u s)) (by positivity)
          _ = (‖B s.1‖ / (m s.1 : ℝ)) * ‖u s‖ := by ring
          _ ≤ S * ‖u s‖ := mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun k : Fin L ↦ ‖B k‖ / (m k : ℝ)) (Finset.mem_univ s.1))
              (norm_nonneg _)
      exact (pow_le_pow_left₀ (by positivity) hmul 2).trans_eq (mul_pow S ‖u s‖ 2)
    have hv_sq : ∑ s : Σ k : Fin L, Fin (m k), ‖u s‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
    have hsq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (S * ‖v‖) ^ 2 := by
      calc ‖M.toEuclideanLin v‖ ^ 2
          ≤ ∑ s : Σ k : Fin L, Fin (m k), S ^ 2 * ‖u s‖ ^ 2 := hMv_sq ▸ Finset.sum_le_sum fun s _ ↦
            hblock s
        _ = S ^ 2 * ∑ s : Σ k : Fin L, Fin (m k), ‖u s‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (S * ‖v‖) ^ 2 := by rw [hv_sq, mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS_nonneg (norm_nonneg v))).mp hsq
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    have hmk_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (hm k)
    rw [div_le_iff₀ hmk_pos, Matrix.l2_opNorm_def (B k)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    let s₀ : Σ k' : Fin L, Fin (m k') := ⟨k, ⟨0, hm k⟩⟩
    obtain ⟨v, hv_norm, hw_eq⟩ :
        ∃ v : EuclideanSpace ℝ ((Σ k' : Fin L, Fin (m k')) × d),
          ‖v‖ = ‖w‖ ∧ (WithLp.toLp 2 fun j : d ↦ v.ofLp (s₀, j)) = w := by
      let v₀ : EuclideanSpace ℝ ((Σ k' : Fin L, Fin (m k')) × d) :=
        WithLp.toLp 2 fun p ↦ if p.1 = s₀ then w.ofLp p.2 else 0
      refine ⟨v₀, ?_, by ext j; simp [v₀]⟩
      refine (sq_eq_sq₀ (norm_nonneg v₀) (norm_nonneg w)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_eq_single s₀
        (fun s _ hs ↦ Finset.sum_eq_zero fun j _ ↦ by simp [v₀, hs])
        (fun h ↦ absurd (Finset.mem_univ s₀) h), PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [v₀]
    have hcoord_s₀ (i : d) :
        (M.toEuclideanLin v).ofLp (s₀, i) = (m k : ℝ)⁻¹ * ((B k).toEuclideanLin w).ofLp i := by
      simpa only [hw_eq] using hcoord v s₀ i
    have hslice : ((m k : ℝ)⁻¹ * ‖(B k).toEuclideanLin w‖) ^ 2 ≤ ‖M.toEuclideanLin v‖ ^ 2 := by
      calc ((m k : ℝ)⁻¹ * ‖(B k).toEuclideanLin w‖) ^ 2
          = ∑ i : d, ((M.toEuclideanLin v).ofLp (s₀, i)) ^ 2 := by
            rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcoord_s₀ i, Real.norm_eq_abs, sq_abs, mul_pow]
        _ ≤ ∑ s : Σ k' : Fin L, Fin (m k'),
              ∑ i : d, ((M.toEuclideanLin v).ofLp (s, i)) ^ 2 :=
            Finset.single_le_sum
              (f := fun s : Σ k' : Fin L, Fin (m k') ↦
                ∑ i : d, ((M.toEuclideanLin v).ofLp (s, i)) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ s₀)
        _ = ‖M.toEuclideanLin v‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hMv_le : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def M]
      exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    set y : ℝ := ‖(B k).toEuclideanLin w‖
    have hle : (m k : ℝ)⁻¹ * y ≤ ‖M‖ * ‖w‖ := by
      have hnn : 0 ≤ (m k : ℝ)⁻¹ * y := mul_nonneg (inv_nonneg.mpr hmk_pos.le) (norm_nonneg _)
      have h1 : (m k : ℝ)⁻¹ * y ≤ ‖M.toEuclideanLin v‖ :=
        (sq_le_sq₀ hnn (norm_nonneg _)).mp hslice
      exact h1.trans (hMv_le.trans_eq (by rw [hv_norm]))
    change y ≤ ‖M‖ * (m k : ℝ) * ‖w‖
    calc y = (m k : ℝ) * ((m k : ℝ)⁻¹ * y) := by field_simp [hmk_pos.ne']
      _ ≤ (m k : ℝ) * (‖M‖ * ‖w‖) := mul_le_mul_of_nonneg_left hle hmk_pos.le
      _ = ‖M‖ * (m k : ℝ) * ‖w‖ := by ring

end BlockDiag

/-! ### 2. Multilevel trace estimator, moments, and Cortinovis–Kressner concentration -/

private lemma iIndepFun_curried {Ω ι d : Type*} [MeasurableSpace Ω] [Finite ι] [Finite d]
    {P : Measure Ω} {X : ι → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : ι × d ↦ X p.1 p.2) P)
    (hmeas : ∀ s j, AEMeasurable (X s j) P) :
    iIndepFun (fun s ω j ↦ X s j ω) P := by
  cases nonempty_fintype ι; cases nonempty_fintype d
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun s ↦ AEMeasurable.of_eval fun j ↦ hmeas s j)]
  let e : (ι × d → ℝ) ≃ᵐ (ι → d → ℝ) :=
    ⟨Equiv.curry ι d ℝ,
      measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (s, j),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun s : ι ↦ Measure.pi fun j : d ↦ P.map (X s j)).map e.symm =
      Measure.pi fun p : ι × d ↦ P.map (X p.1 p.2) := by
    have (s : ι) (j : d) : IsProbabilityMeasure (P.map (X s j)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas s j) .univ, Set.preimage_univ, measure_univ]⟩
    refine (Measure.pi_eq fun A hA ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hA), show e.symm ⁻¹' (Set.univ.pi A) =
      Set.univ.pi fun s : ι ↦ Set.univ.pi fun j : d ↦ A (s, j) by
        ext f; simp [e, Equiv.curry, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : ι × d ↦ P.map (X p.1 p.2) (A p)).symm
  rw [show P.map (fun ω s j ↦ X s j ω) = (P.map (fun (ω : Ω) (p : ι × d) ↦ X p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : ι × d) ↦ X p.1 p.2 ω) = Measure.pi fun p ↦ P.map (X p.1 p.2) from
      hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext s
  exact ((hindep.precomp (g := fun j ↦ (s, j))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun j ↦ hmeas s j).symm

section MultilevelEstimator

variable {Ω d : Type*}

/-- Multilevel stochastic trace estimator summing `L` levelwise sample averages of quadratic forms:
`∑ k : Fin L, (m k : ℝ)⁻¹ * ∑ i : Fin (m k), quadForm (A k) (z k i) ω`. -/
noncomputable def multilevelTraceEst [Fintype d] {L : ℕ} (A : Fin L → Matrix d d ℝ)
    (m : Fin L → ℕ) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin L, (m k : ℝ)⁻¹ * ∑ i : Fin (m k), quadForm (A k) (z k i) ω

/-- Definitional unfolding of `Papers.arxiv_2103_10516.multilevelTraceEst`. -/
lemma multilevelTraceEst_def [Fintype d] {L : ℕ} (A : Fin L → Matrix d d ℝ) (m : Fin L → ℕ)
    (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst A m z ω =
      ∑ k : Fin L, (m k : ℝ)⁻¹ * ∑ i : Fin (m k), quadForm (A k) (z k i) ω := by rfl

/-- Decomposition of `multilevelTraceEst` as the sum of `L` multi-sample Hutchinson estimators
`hutchinsonSampleEst (A k) (m k) (z k)`. -/
theorem multilevelTraceEst_eq_sum_hutchinsonSampleEst [Fintype d] {L : ℕ}
    (A : Fin L → Matrix d d ℝ) (m : Fin L → ℕ)
    (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst A m z ω = ∑ k : Fin L, hutchinsonSampleEst (A k) (m k) (z k) ω := by
  rw [multilevelTraceEst_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [hutchinsonSampleEst_def, hutchinsonEst_def]

@[simp, grind =]
lemma multilevelTraceEst_zero_levels [Fintype d] (A : Fin 0 → Matrix d d ℝ) (m : Fin 0 → ℕ)
    (z : (k : Fin 0) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst A m z ω = 0 := by
  simp [multilevelTraceEst_def]

@[simp, grind =]
lemma multilevelTraceEst_one_level [Fintype d] (A : Fin 1 → Matrix d d ℝ) (m : Fin 1 → ℕ)
    (z : (k : Fin 1) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst A m z ω = hutchinsonSampleEst (A 0) (m 0) (z 0) ω := by
  rw [multilevelTraceEst_eq_sum_hutchinsonSampleEst, Fin.sum_univ_one]

@[simp, grind =]
lemma multilevelTraceEst_zero_matrix [Fintype d] {L : ℕ} (m : Fin L → ℕ)
    (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst (0 : Fin L → Matrix d d ℝ) m z ω = 0 := by
  simp [multilevelTraceEst_def]

/-- Centered multilevel trace estimation error for a telescoping matrix sum `A_hat = ∑ k, A k`
with positive sample counts `0 < m k` at every level. -/
theorem multilevelTraceEst_sub_trace [Fintype d] {L : ℕ} {A_hat : Matrix d d ℝ}
    {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k) {m : Fin L → ℕ}
    (hm : ∀ k, 0 < m k) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    multilevelTraceEst A m z ω - A_hat.trace =
      ∑ k : Fin L, (m k : ℝ)⁻¹ * ∑ i : Fin (m k), (quadForm (A k) (z k i) ω - (A k).trace) := by
  rw [multilevelTraceEst_eq_sum_hutchinsonSampleEst, hsum, Matrix.trace_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hutchinsonSampleEst_sub_trace (A k) (hm k) (z k) ω]
  simp_rw [hutchinsonEst_def]

/-- Evaluating the quadratic form of `multilevelBlockDiag B m` on the flattened probing
vector `p ↦ z p.1.1 p.1.2 p.2` recovers `multilevelTraceEst B m z` identically. -/
theorem quadForm_multilevelBlockDiag [Fintype d] {L : ℕ} (B : Fin L → Matrix d d ℝ)
    (m : Fin L → ℕ) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    quadForm (multilevelBlockDiag B m)
        (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) ω =
      multilevelTraceEst B m z ω := by
  rw [quadForm_def, multilevelTraceEst_def]
  simp_rw [Fintype.sum_prod_type]
  have hblock (s₁ : Σ k : Fin L, Fin (m k)) :
      (∑ i : d, ∑ s₂ : Σ k : Fin L, Fin (m k), ∑ j : d,
          multilevelBlockDiag B m (s₁, i) (s₂, j) *
            z s₁.1 s₁.2 i ω * z s₂.1 s₂.2 j ω) =
        (m s₁.1 : ℝ)⁻¹ * quadForm (B s₁.1) (z s₁.1 s₁.2) ω := by
    rw [Finset.sum_comm, Finset.sum_eq_single s₁
      (fun s₂ _ hs₂ ↦ by simp [hs₂.symm])
      (fun h ↦ absurd (Finset.mem_univ s₁) h), quadForm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  simp_rw [hblock, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

end MultilevelEstimator

section MultilevelMoments

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] {P : Measure Ω}

private lemma integrable_quadForm_rademacher {z : d → Ω → ℝ}
    (hz : ∀ j, HasLaw (z j) TauCeti.Probability.rademacherMeasure P) (M : Matrix d d ℝ) :
    Integrable (quadForm M z) P := by
  by_cases hd : Nonempty d
  · obtain ⟨j₀⟩ := hd
    have : IsProbabilityMeasure P := (hz j₀).isProbabilityMeasure
    have hae := ae_all_iff.mpr fun j ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz j).map_eq
    have hmeas : AEMeasurable (quadForm M z) P := by
      rw [funext (quadForm_def M z)]
      exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          ((hz i).aemeasurable.const_mul (M i j)).mul (hz j).aemeasurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ i : d, ∑ j : d, |M i j|)
      (hae.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, quadForm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hi : |z i ω| = 1 := by rcases hω i with h | h <;> simp [h]
    have hj : |z j ω| = 1 := by rcases hω j with h | h <;> simp [h]
    simp [abs_mul, hi, hj]
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hzero : quadForm M z = 0 := by ext ω; simp [quadForm_def]
    rw [hzero]; exact integrable_zero Ω ℝ P

private lemma memLp_two_hutchinsonEst_rademacher {z : d → Ω → ℝ}
    (hz : ∀ j, HasLaw (z j) TauCeti.Probability.rademacherMeasure P) (M : Matrix d d ℝ) :
    MemLp (hutchinsonEst M z) 2 P := by
  by_cases hd : Nonempty d
  · obtain ⟨j₀⟩ := hd
    have : IsProbabilityMeasure P := (hz j₀).isProbabilityMeasure
    have hae := ae_all_iff.mpr fun j ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz j).map_eq
    have hmeas : AEMeasurable (hutchinsonEst M z) P := by
      rw [funext (hutchinsonEst_def M z)]
      exact (integrable_quadForm_rademacher hz M).aemeasurable
    refine MemLp.of_bound hmeas.aestronglyMeasurable (∑ i : d, ∑ j : d, |M i j|)
      (hae.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, hutchinsonEst_def, quadForm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hi : |z i ω| = 1 := by rcases hω i with h | h <;> simp [h]
    have hj : |z j ω| = 1 := by rcases hω j with h | h <;> simp [h]
    simp [abs_mul, hi, hj]
  · have : IsEmpty d := not_nonempty_iff.mp hd
    have hzero : hutchinsonEst M z = 0 := by ext ω; simp [hutchinsonEst_def, quadForm_def]
    rw [hzero]; exact MemLp.zero

/-- Unbiasedness of `multilevelTraceEst` for Rademacher probing vectors and `A_hat = ∑ k, A k`
with `0 < m k` at every level: `∫ ω, multilevelTraceEst A m z ω ∂P = A_hat.trace`. -/
theorem integral_multilevelTraceEst_eq_trace_rademacher {L : ℕ} {A_hat : Matrix d d ℝ}
    {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k) {m : Fin L → ℕ}
    (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, multilevelTraceEst A m z ω ∂P = A_hat.trace := by
  simp_rw [multilevelTraceEst_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_quadForm_rademacher (hz k i) (A k)).const_mul _,
    hsum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_quadForm_rademacher (hz k i) (A k)]
  have hsingle (i : Fin (m k)) : ∫ ω, quadForm (A k) (z k i) ω ∂P = (A k).trace := by
    simp_rw [← hutchinsonEst_def]
    exact integral_hutchinsonEst_eq_trace_rademacher (A k)
      (hindep.precomp (g := fun j : d ↦ (⟨k, i⟩, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hz k i)
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hm k).ne'), one_mul]

end MultilevelMoments

section MultilevelVariance

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d] {P : Measure Ω}

/-- Exact variance of `multilevelTraceEst` for arbitrary matrices `A : Fin L → Matrix d d ℝ`,
positive sample counts `0 < m k`, and mutually independent Rademacher entries. -/
theorem variance_multilevelTraceEst_rademacher_general {L : ℕ}
    (A : Fin L → Matrix d d ℝ) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    variance (multilevelTraceEst A m z) P =
      ∑ k : Fin L,
        (∑ i : d, ∑ j : d, (A k).offDiagPart i j *
          ((A k).offDiagPart i j + (A k).offDiagPart j i)) / (m k : ℝ) := by
  let Y : (Σ k : Fin L, Fin (m k)) → Ω → ℝ :=
    fun s ω ↦ (m s.1 : ℝ)⁻¹ * hutchinsonEst (A s.1) (z s.1 s.2) ω
  have hsum_eq : multilevelTraceEst A m z = ∑ s : Σ k : Fin L, Fin (m k), Y s := by
    ext ω
    simp only [Finset.sum_apply, Y, multilevelTraceEst_def, hutchinsonEst_def, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  have hind_Y : iIndepFun Y P := by
    have hcur := iIndepFun_curried (X := fun (s : Σ k : Fin L, Fin (m k)) j ↦ z s.1 s.2 j)
      hindep fun s j ↦ (hz s.1 s.2 j).aemeasurable
    have hY_eq : Y = fun s ω ↦ (m s.1 : ℝ)⁻¹ *
        ∑ i : d, ∑ j : d, A s.1 i j * z s.1 s.2 i ω * z s.1 s.2 j ω := by
      ext s ω; simp [Y, hutchinsonEst_def, quadForm_def]
    rw [hY_eq]
    exact hcur.comp
      (fun (s : Σ k : Fin L, Fin (m k)) (x : d → ℝ) ↦
        (m s.1 : ℝ)⁻¹ * ∑ i : d, ∑ j : d, A s.1 i j * x i * x j)
      fun _ ↦ by fun_prop
  have hmem (s : Σ k : Fin L, Fin (m k)) : MemLp (Y s) 2 P :=
    (memLp_two_hutchinsonEst_rademacher (hz s.1 s.2) (A s.1)).const_mul _
  rw [hsum_eq, IndepFun.variance_sum (fun s _ ↦ hmem s)
    (fun s₁ _ s₂ _ hs ↦ hind_Y.indepFun hs), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm (u : Fin (m k)) :
      variance (Y ⟨k, u⟩) P =
        (m k : ℝ)⁻¹ ^ 2 *
          ∑ i : d, ∑ j : d, (A k).offDiagPart i j *
            ((A k).offDiagPart i j + (A k).offDiagPart j i) := by
    dsimp [Y]
    rw [variance_const_mul, variance_hutchinsonEst_rademacher_general (A k)
      (hindep.precomp (g := fun j : d ↦ (⟨k, u⟩, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)) (hz k u)]
  simp_rw [hterm]
  have hmk : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmk]

/-- Exact variance of `multilevelTraceEst` for symmetric level matrices `(A k).IsSymm`, positive
sample counts `0 < m k`, and mutually independent Rademacher entries:
`variance (multilevelTraceEst A m z) P = ∑ k, (2 * ∑ i, ∑ j, (A k).offDiagPart i j ^ 2) / m k`. -/
theorem variance_multilevelTraceEst_rademacher {L : ℕ}
    {A : Fin L → Matrix d d ℝ} (hA : ∀ k, (A k).IsSymm) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    variance (multilevelTraceEst A m z) P =
      ∑ k : Fin L, (2 * ∑ i : d, ∑ j : d, (A k).offDiagPart i j ^ 2) / (m k : ℝ) := by
  rw [variance_multilevelTraceEst_rademacher_general A hm hindep hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.offDiagPart_apply_of_ne (A k) hij,
      Matrix.offDiagPart_apply_of_ne (A k) (Ne.symm hij),
      show A k j i = A k i j by simpa [Matrix.IsSymm] using congr_fun (congr_fun (hA k) i) j]
    ring

end MultilevelVariance

section CortinovisKressner

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d] {P : Measure Ω}

/-- Sharpened Rademacher quadratic-form concentration for any zero-diagonal matrix `A` (`A i i = 0`
for all `i`) and `ε ≥ 0`, achieving universal denominator constant `4`:
`P.real {ω | ε ≤ |quadForm A z ω|} ≤ 2 * exp (-ε ^ 2 / (4 * ‖A‖_F ^ 2 + 4 * ε * ‖A‖_2))`. -/
theorem measureReal_abs_quadForm_ge_le_rademacher_zeroDiag_sharp {z : d → Ω → ℝ}
    (hindep : iIndepFun z P) (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P)
    {A : Matrix d d ℝ} (hAdiag : ∀ i, A i i = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |quadForm A z ω|} ≤
      2 * Real.exp (-ε ^ 2 /
        (4 * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
          4 * ε * (open scoped Matrix.Norms.L2Operator in ‖A‖))) := by
  have htr : A.trace = 0 := by simp [Matrix.trace, Matrix.diag, hAdiag]
  have hoff : A.offDiagPart = A := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hAdiag]
    · simp [hij]
  have hfrob : (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 = ∑ i : d, ∑ j : d, A i j ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  have hraw := measureReal_abs_quadForm_sub_trace_ge_le_rademacher_sharp hindep hz A hε
  simp only [htr, sub_zero, hoff] at hraw
  refine hraw.trans_eq ?_
  rw [hfrob]
  congr 2
  ring

/-- **Cortinovis–Kressner concentration inequality** for Rademacher quadratic forms of nonzero
zero-diagonal matrices (`A ≠ 0`, `∀ i, A i i = 0`, `0 < ε`), generalizing the symmetric statement
to arbitrary real zero-diagonal matrices:
`P.real {ω | ε ≤ |quadForm A z ω|} ≤ 2 * exp (-ε ^ 2 / (8 * ‖A‖_F ^ 2 + 8 * ε * ‖A‖_2))`. -/
theorem measureReal_abs_quadForm_ge_le_cortinovisKressner {z : d → Ω → ℝ}
    (hindep : iIndepFun z P) (hz : ∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P)
    {A : Matrix d d ℝ} (hA0 : A ≠ 0) (hAdiag : ∀ i, A i i = 0) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |quadForm A z ω|} ≤
      2 * Real.exp (-ε ^ 2 /
        (8 * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
          8 * ε * (open scoped Matrix.Norms.L2Operator in ‖A‖))) := by
  have hop_pos : 0 < (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
    open scoped Matrix.Norms.L2Operator in
    exact (norm_pos_iff (a := A)).mpr hA0
  have hfrob_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 := sq_nonneg _
  have hden4_pos : 0 < 4 * (open scoped Matrix.Norms.Frobenius in ‖A‖) ^ 2 +
      4 * ε * (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
    have hmul : 0 < ε * (open scoped Matrix.Norms.L2Operator in ‖A‖) := mul_pos hε hop_pos
    linarith
  refine (measureReal_abs_quadForm_ge_le_rademacher_zeroDiag_sharp hindep hz hAdiag hε.le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg ε) hden4_pos (by linarith)

end CortinovisKressner

/-! ### 3. Multilevel trace estimation error bounds, sample allocation, and cost analysis -/

section MultilevelBounds

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d] {P : Measure Ω}

/-- Almost-everywhere reduction of the centered multilevel Rademacher trace estimation error
`multilevelTraceEst A m z - A_hat.trace` (`A_hat = ∑ k, A k`, `0 < m k`) to the single quadratic
form of `multilevelBlockDiag (fun k ↦ (A k).offDiagPart) m`. -/
theorem ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag {L : ℕ}
    {A_hat : Matrix d d ℝ} {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    (fun ω ↦ multilevelTraceEst A m z ω - A_hat.trace) =ᵐ[P]
      quadForm (multilevelBlockDiag (fun k ↦ (A k).offDiagPart) m)
        (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) := by
  have hae : ∀ᵐ ω ∂P, ∀ (k : Fin L) (i : Fin (m k)) (j : d),
      z k i j ω = 1 ∨ z k i j ω = -1 :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz k i j).map_eq
  filter_upwards [hae] with ω hω
  rw [quadForm_multilevelBlockDiag, multilevelTraceEst_sub_trace hsum hm z ω,
    multilevelTraceEst_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quadForm_eq_diag_add_offDiag (A k) (z k i) ω,
    show ∑ j : d, A k j j * z k i j ω ^ 2 = (A k).trace by
      simp only [Matrix.trace, Matrix.diag]
      exact Finset.sum_congr rfl fun j _ ↦ by rcases hω k i j with h | h <;> simp [h]]
  ring

/-- When every level matrix `A k` is diagonal (`(A k).offDiagPart = 0`), the multilevel Rademacher
trace estimator equals `A_hat.trace` almost everywhere, so any positive deviation `ε > 0` has
probability zero. -/
theorem measureReal_abs_multilevelTraceEst_sub_trace_ge_eq_zero_of_offDiagPart_eq_zero {L : ℕ}
    {A_hat : Matrix d d ℝ} {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k)
    (hoff : ∀ k, (A k).offDiagPart = 0) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} = 0 := by
  have hae := ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag hsum hm hz
  have hzero : (fun k : Fin L ↦ (A k).offDiagPart) = 0 := funext hoff
  have hset : ({ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hae] with ω hω
    simp only [mem_empty_iff_false, iff_false, not_le]
    change |multilevelTraceEst A m z ω - A_hat.trace| < ε
    rw [hω, hzero, multilevelBlockDiag_zero_left, quadForm_zero, abs_zero]
    exact hε
  rw [measureReal_congr hset, measureReal_empty]

/-- Sharpened multilevel Rademacher trace estimation tail bound (`L > 0`, `0 < m k`, `0 ≤ ε`) with
constant `4` in the denominator. -/
theorem measureReal_abs_multilevelTraceEst_sub_trace_ge_le_sharp {L : ℕ} [NeZero L]
    {A_hat : Matrix d d ℝ} {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} ≤
      2 * Real.exp ((-ε ^ 2 / 4) /
        ((∑ k : Fin L, (open scoped Matrix.Norms.Frobenius in ‖(A k).offDiagPart‖) ^ 2 /
            (m k : ℝ)) +
          ε * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
            (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ)))) := by
  let B_blk := multilevelBlockDiag (fun k ↦ (A k).offDiagPart) m
  let Z : (Σ k : Fin L, Fin (m k)) × d → Ω → ℝ := fun p ↦ z p.1.1 p.1.2 p.2
  have hae := ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag hsum hm hz
  have hcongr : P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} =
      P.real {ω | ε ≤ |quadForm B_blk Z ω|} :=
    measureReal_congr (hae.mono fun ω hω ↦ by simp [B_blk, Z, hω])
  rw [hcongr]
  have hbound := measureReal_abs_quadForm_ge_le_rademacher_zeroDiag_sharp hindep
    (fun p ↦ hz p.1.1 p.1.2 p.2)
    (multilevelBlockDiag_apply_diag (fun k i ↦ Matrix.offDiagPart_apply_diag (A k) i) m) hε
  refine hbound.trans_eq ?_
  rw [frobenius_norm_sq_multilevelBlockDiag (fun k ↦ (A k).offDiagPart) hm,
    l2_opNorm_multilevelBlockDiag (fun k ↦ (A k).offDiagPart) hm]
  congr 2
  rw [div_div]
  ring

/-- **Multilevel Rademacher trace estimation tail bound**: for any matrix sum
`A_hat = ∑ k : Fin L, A k` (`L > 0`), positive sample sizes `0 < m k`, mutually independent
Rademacher probing vectors `z`, and `0 < ε`, the tail probability `P(|Γ_m - tr(A_hat)| ≥ ε)` is
bounded via `measureReal_abs_quadForm_ge_le_cortinovisKressner` applied to
`multilevelBlockDiag (fun k ↦ (A k).offDiagPart) m`. -/
theorem measureReal_abs_multilevelTraceEst_sub_trace_ge_le {L : ℕ} [NeZero L]
    {A_hat : Matrix d d ℝ} {A : Fin L → Matrix d d ℝ} (hsum : A_hat = ∑ k : Fin L, A k)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} ≤
      2 * Real.exp ((-ε ^ 2 / 8) /
        ((∑ k : Fin L, (open scoped Matrix.Norms.Frobenius in ‖(A k).offDiagPart‖) ^ 2 /
            (m k : ℝ)) +
          ε * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
            (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ)))) := by
  let B_blk := multilevelBlockDiag (fun k ↦ (A k).offDiagPart) m
  let Z : (Σ k : Fin L, Fin (m k)) × d → Ω → ℝ := fun p ↦ z p.1.1 p.1.2 p.2
  have hae := ae_multilevelTraceEst_sub_trace_eq_quadForm_multilevelBlockDiag hsum hm hz
  have hcongr : P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} =
      P.real {ω | ε ≤ |quadForm B_blk Z ω|} :=
    measureReal_congr (hae.mono fun ω hω ↦ by simp [B_blk, Z, hω])
  rw [hcongr]
  by_cases hB0 : B_blk = 0
  · have hempty : ({ω | ε ≤ |quadForm B_blk Z ω|} : Set Ω) = ∅ := by
      ext ω; simp [hB0, not_le.mpr hε]
    rw [hempty, measureReal_empty]
    positivity
  · have hbound := measureReal_abs_quadForm_ge_le_cortinovisKressner hindep
      (fun p ↦ hz p.1.1 p.1.2 p.2) hB0
      (multilevelBlockDiag_apply_diag
        (fun k i ↦ Matrix.offDiagPart_apply_diag (A k) i) m) hε
    refine hbound.trans_eq ?_
    rw [frobenius_norm_sq_multilevelBlockDiag (fun k ↦ (A k).offDiagPart) hm,
      l2_opNorm_multilevelBlockDiag (fun k ↦ (A k).offDiagPart) hm]
    congr 2
    rw [div_div]
    ring

end MultilevelBounds

section SampleAllocation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Level error proxy `V_k = ‖B‖_F ^ 2 + ε * ‖B‖_2` governing finite-sample concentration of
level `k` in multilevel stochastic trace estimation. -/
noncomputable def multilevelErrorProxy (B : Matrix d d ℝ) (ε : ℝ) : ℝ :=
  (open scoped Matrix.Norms.Frobenius in ‖B‖) ^ 2 +
    ε * (open scoped Matrix.Norms.L2Operator in ‖B‖)

/-- Definitional unfolding of `Papers.arxiv_2103_10516.multilevelErrorProxy`. -/
lemma multilevelErrorProxy_def (B : Matrix d d ℝ) (ε : ℝ) :
    multilevelErrorProxy B ε =
      (open scoped Matrix.Norms.Frobenius in ‖B‖) ^ 2 +
        ε * (open scoped Matrix.Norms.L2Operator in ‖B‖) := by rfl

@[simp, grind =]
lemma multilevelErrorProxy_zero_left (ε : ℝ) :
    multilevelErrorProxy (0 : Matrix d d ℝ) ε = 0 := by
  rw [multilevelErrorProxy_def]
  have h1 : (open scoped Matrix.Norms.Frobenius in ‖(0 : Matrix d d ℝ)‖) = 0 := by
    open scoped Matrix.Norms.Frobenius in exact norm_zero
  have h2 : (open scoped Matrix.Norms.L2Operator in ‖(0 : Matrix d d ℝ)‖) = 0 := by
    open scoped Matrix.Norms.L2Operator in exact norm_zero
  rw [h1, h2]
  ring

@[simp, grind =]
lemma multilevelErrorProxy_zero_right (B : Matrix d d ℝ) :
    multilevelErrorProxy B 0 = (open scoped Matrix.Norms.Frobenius in ‖B‖) ^ 2 := by
  simp [multilevelErrorProxy_def]

/-- Nonnegativity of `multilevelErrorProxy B ε` for `ε ≥ 0`. -/
theorem multilevelErrorProxy_nonneg (B : Matrix d d ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ multilevelErrorProxy B ε := by
  rw [multilevelErrorProxy_def]
  have hop_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖B‖) :=
    open scoped Matrix.Norms.L2Operator in norm_nonneg B
  positivity

/-- Strict positivity of `multilevelErrorProxy B ε` for `B ≠ 0` and `ε ≥ 0`. -/
theorem multilevelErrorProxy_pos_of_ne_zero {B : Matrix d d ℝ} (hB : B ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < multilevelErrorProxy B ε := by
  rw [multilevelErrorProxy_def]
  have hfrob_pos : 0 < (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
    open scoped Matrix.Norms.Frobenius in exact (norm_pos_iff (a := B)).mpr hB
  have hop_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖B‖) :=
    open scoped Matrix.Norms.L2Operator in norm_nonneg B
  positivity

/-- Sample allocation multiplier `μ = 8 * ε⁻¹ ^ 2 * log (2 / δ) * ∑ k, √(V_k * C_k)` for multilevel
stochastic trace estimation at tolerance `ε` and failure probability `δ`. -/
noncomputable def multilevelSampleMultiplier {L : ℕ} (B : Fin L → Matrix d d ℝ) (C : Fin L → ℝ)
    (ε δ : ℝ) : ℝ :=
  8 * ε⁻¹ ^ 2 * Real.log (2 / δ) * ∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k)

/-- Definitional unfolding of `Papers.arxiv_2103_10516.multilevelSampleMultiplier`. -/
lemma multilevelSampleMultiplier_def {L : ℕ} (B : Fin L → Matrix d d ℝ) (C : Fin L → ℝ)
    (ε δ : ℝ) :
    multilevelSampleMultiplier B C ε δ =
      8 * ε⁻¹ ^ 2 * Real.log (2 / δ) *
        ∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k) := by rfl

@[simp, grind =]
lemma multilevelSampleMultiplier_zero_levels (B : Fin 0 → Matrix d d ℝ) (C : Fin 0 → ℝ)
    (ε δ : ℝ) : multilevelSampleMultiplier B C ε δ = 0 := by
  simp [multilevelSampleMultiplier_def]

@[simp, grind =]
lemma multilevelSampleMultiplier_zero_matrices {L : ℕ} (C : Fin L → ℝ) (ε δ : ℝ) :
    multilevelSampleMultiplier (0 : Fin L → Matrix d d ℝ) C ε δ = 0 := by
  simp [multilevelSampleMultiplier_def]

@[simp, grind =]
lemma multilevelSampleMultiplier_zero_costs {L : ℕ} (B : Fin L → Matrix d d ℝ) (ε δ : ℝ) :
    multilevelSampleMultiplier B (0 : Fin L → ℝ) ε δ = 0 := by
  simp [multilevelSampleMultiplier_def]

/-- Nonnegativity of `multilevelSampleMultiplier B C ε δ` when `0 < δ ≤ 2`. -/
theorem multilevelSampleMultiplier_nonneg {L : ℕ} (B : Fin L → Matrix d d ℝ) (C : Fin L → ℝ)
    (ε : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    0 ≤ multilevelSampleMultiplier B C ε δ := by
  rw [multilevelSampleMultiplier_def]
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have hsum : 0 ≤ ∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  positivity

end SampleAllocation

section SampleAllocationBound

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d] {P : Measure Ω}

/-- **Multilevel sample-allocation `(ε, δ)` error guarantee**: if `A_hat = ∑ k : Fin L, A k`
(`L > 0`), `0 < m k`, `0 < C k`, `0 < ε`, `0 < δ`, and every level sample size satisfies
`m k ≥ μ * √(V_k / C_k)` with `V_k = multilevelErrorProxy (A k).offDiagPart ε` and
`μ = multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C ε δ`, then
`P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} ≤ δ`. -/
theorem measureReal_abs_multilevelTraceEst_sub_trace_ge_le_delta
    {L : ℕ} [NeZero L] {A_hat : Matrix d d ℝ} {A : Fin L → Matrix d d ℝ}
    (hsum : A_hat = ∑ k : Fin L, A k) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {C : Fin L → ℝ} (hC : ∀ k, 0 < C k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : ∀ k : Fin L,
      multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C ε δ *
        √(multilevelErrorProxy (A k).offDiagPart ε / C k) ≤ (m k : ℝ)) :
    P.real {ω | ε ≤ |multilevelTraceEst A m z ω - A_hat.trace|} ≤ δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  · classical
    let B : Fin L → Matrix d d ℝ := fun k ↦ (A k).offDiagPart
    by_cases hB_all : ∀ k : Fin L, B k = 0
    · rw [measureReal_abs_multilevelTraceEst_sub_trace_ge_eq_zero_of_offDiagPart_eq_zero
        hsum hB_all hm hz hε]
      exact hδ.le
    · push Not at hB_all
      obtain ⟨k₀, hk₀⟩ := hB_all
      set V : Fin L → ℝ := fun k ↦ multilevelErrorProxy (B k) ε
      set S : ℝ := ∑ j : Fin L, √(V j * C j)
      set μ : ℝ := multilevelSampleMultiplier B C ε δ
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos ((one_lt_div hδ).mpr (by linarith))
      have hVk₀_pos : 0 < V k₀ := multilevelErrorProxy_pos_of_ne_zero hk₀ hε.le
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos hVk₀_pos (hC k₀)))
          (Finset.single_le_sum (f := fun j : Fin L ↦ √(V j * C j))
            (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k₀))
      have hμ_eq : μ = 8 * ε⁻¹ ^ 2 * Real.log (2 / δ) * S :=
        multilevelSampleMultiplier_def B C ε δ
      have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
      have hterm_le (k : Fin L) : V k / (m k : ℝ) ≤ √(V k * C k) / μ := by
        by_cases hBk : B k = 0
        · have hVk0 : V k = 0 := by simp [V, hBk]
          simp [hVk0]
        · have hVk : 0 < V k := multilevelErrorProxy_pos_of_ne_zero hBk hε.le
          have hCk : 0 < C k := hC k
          have hsqrt_pos : 0 < √(V k / C k) := Real.sqrt_pos.mpr (div_pos hVk hCk)
          have hprod : √(V k / C k) * √(V k * C k) = V k := by
            rw [← Real.sqrt_mul (div_nonneg hVk.le hCk.le),
              show V k / C k * (V k * C k) = V k ^ 2 by field_simp [hCk.ne'],
              Real.sqrt_sq hVk.le]
          calc V k / (m k : ℝ)
              ≤ V k / (μ * √(V k / C k)) :=
                div_le_div_of_nonneg_left hVk.le (mul_pos hμ_pos hsqrt_pos) (hm_ge k)
            _ = (√(V k / C k) * √(V k * C k)) / (μ * √(V k / C k)) := by rw [hprod]
            _ = √(V k * C k) / μ := by field_simp [hμ_pos.ne', hsqrt_pos.ne']
      set D₁ : ℝ :=
        (∑ k : Fin L, (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ)) +
          ε * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
            (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ))
      have hD₁_pos : 0 < D₁ := by
        have hfrob₀ : 0 < (open scoped Matrix.Norms.Frobenius in ‖B k₀‖) := by
          open scoped Matrix.Norms.Frobenius in exact (norm_pos_iff (a := B k₀)).mpr hk₀
        have hmk₀ : (0 : ℝ) < m k₀ := Nat.cast_pos.mpr (hm k₀)
        have hsum_pos : 0 < ∑ k : Fin L,
            (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ) :=
          lt_of_lt_of_le (div_pos (sq_pos_of_pos hfrob₀) hmk₀)
            (Finset.single_le_sum
              (f := fun k : Fin L ↦
                (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ))
              (fun k _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (Finset.mem_univ k₀))
        have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
            (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ)) := by
          have hop₀ : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖B k₀‖) :=
            open scoped Matrix.Norms.L2Operator in norm_nonneg (B k₀)
          exact (div_nonneg hop₀ (Nat.cast_nonneg _)).trans
            (Finset.le_sup' (fun k : Fin L ↦
              (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ)) (Finset.mem_univ k₀))
        dsimp [D₁]
        nlinarith
      have hsup_le_sum :
          Finset.univ.sup' Finset.univ_nonempty (fun k : Fin L ↦
              (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ)) ≤
            ∑ k : Fin L, (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ) :=
        Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
          Finset.single_le_sum
            (fun j _ ↦ div_nonneg
              (open scoped Matrix.Norms.L2Operator in norm_nonneg (B j)) (Nat.cast_nonneg _))
            (Finset.mem_univ k)
      have hD₁_le : D₁ ≤ ε ^ 2 / (8 * Real.log (2 / δ)) := by
        calc D₁ ≤ (∑ k : Fin L, (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ)) +
              ε * ∑ k : Fin L,
                (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ) := by
              dsimp [D₁]; gcongr
          _ = ∑ k : Fin L, V k / (m k : ℝ) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by
                dsimp [V]; rw [multilevelErrorProxy_def]; ring
          _ ≤ ∑ k : Fin L, √(V k * C k) / μ := Finset.sum_le_sum fun k _ ↦ hterm_le k
          _ = S / μ := (Finset.sum_div _ _ _).symm
          _ = ε ^ 2 / (8 * Real.log (2 / δ)) := by
              rw [hμ_eq]
              field_simp [hε.ne', hlog_pos.ne', hS_pos.ne']
      have hexp_le : 2 * Real.exp ((-ε ^ 2 / 8) / D₁) ≤ δ := by
        have hlog_le : Real.log (2 / δ) ≤ (ε ^ 2 / 8) / D₁ := by
          have h1 : (ε ^ 2 / 8) / (ε ^ 2 / (8 * Real.log (2 / δ))) ≤ (ε ^ 2 / 8) / D₁ :=
            div_le_div_of_nonneg_left (by positivity) hD₁_pos hD₁_le
          refine (le_of_eq ?_).trans h1
          field_simp [hε.ne', hlog_pos.ne']
        have hexp : Real.exp ((-ε ^ 2 / 8) / D₁) ≤ δ / 2 := by
          rw [show (-ε ^ 2 / 8) / D₁ = -((ε ^ 2 / 8) / D₁) by ring,
            Real.exp_neg, ← inv_div (2 : ℝ) δ]
          exact inv_anti₀ (div_pos two_pos hδ)
            ((Real.exp_log (div_pos two_pos hδ)).symm.trans_le (Real.exp_le_exp.mpr hlog_le))
        linarith
      exact (measureReal_abs_multilevelTraceEst_sub_trace_ge_le hsum hm hindep hz hε).trans hexp_le

end SampleAllocationBound

section SampleAllocationCost

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Continuous multilevel total-cost identity**: under positive per-sample level costs `0 < C k`,
the continuous sample allocation `m_k = μ * √(V_k / C_k)` has total cost
`∑ k, m_k * C_k = 8 * ε⁻¹ ^ 2 * log (2 / δ) * (∑ k, √(V_k * C_k)) ^ 2`. -/
theorem sum_multilevelSampleAllocation_cost_eq {L : ℕ} (B : Fin L → Matrix d d ℝ)
    {C : Fin L → ℝ} (hC : ∀ k, 0 < C k) (ε δ : ℝ) :
    ∑ k : Fin L,
        (multilevelSampleMultiplier B C ε δ * √(multilevelErrorProxy (B k) ε / C k)) * C k =
      8 * ε⁻¹ ^ 2 * Real.log (2 / δ) *
        (∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k)) ^ 2 := by
  have hsqrt_mul (k : Fin L) :
      √(multilevelErrorProxy (B k) ε / C k) * C k = √(multilevelErrorProxy (B k) ε * C k) := by
    have hCk : 0 < C k := hC k
    rcases le_or_gt 0 (multilevelErrorProxy (B k) ε) with hV | hV
    · calc √(multilevelErrorProxy (B k) ε / C k) * C k
          = √(multilevelErrorProxy (B k) ε / C k) * √(C k ^ 2) := by rw [Real.sqrt_sq hCk.le]
        _ = √((multilevelErrorProxy (B k) ε / C k) * C k ^ 2) :=
            (Real.sqrt_mul (div_nonneg hV hCk.le) (C k ^ 2)).symm
        _ = √(multilevelErrorProxy (B k) ε * C k) := by
            congr 1; field_simp [hCk.ne']
    · rw [Real.sqrt_eq_zero_of_nonpos (div_neg_of_neg_of_pos hV hCk).le,
        Real.sqrt_eq_zero_of_nonpos (mul_neg_of_neg_of_pos hV hCk).le, zero_mul]
  calc ∑ k : Fin L,
        (multilevelSampleMultiplier B C ε δ * √(multilevelErrorProxy (B k) ε / C k)) * C k
      = multilevelSampleMultiplier B C ε δ *
          ∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, hsqrt_mul k]
    _ = 8 * ε⁻¹ ^ 2 * Real.log (2 / δ) *
          (∑ k : Fin L, √(multilevelErrorProxy (B k) ε * C k)) ^ 2 := by
        rw [multilevelSampleMultiplier_def]
        ring

/-- **Single-level (`L = 1`) sample-allocation cost identity**: for `0 < C 0` and `0 ≤ ε`, the
single-level allocation cost simplifies to `8 * ε⁻¹ ^ 2 * log (2 / δ) * V_0 * C_0`. -/
theorem sum_multilevelSampleAllocation_cost_one_level (B : Fin 1 → Matrix d d ℝ)
    {C : Fin 1 → ℝ} (hC : ∀ k, 0 < C k) {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    ∑ k : Fin 1,
        (multilevelSampleMultiplier B C ε δ * √(multilevelErrorProxy (B k) ε / C k)) * C k =
      8 * ε⁻¹ ^ 2 * Real.log (2 / δ) * multilevelErrorProxy (B 0) ε * C 0 := by
  rw [sum_multilevelSampleAllocation_cost_eq B hC ε δ, Fin.sum_univ_one,
    Real.sq_sqrt (mul_nonneg (multilevelErrorProxy_nonneg (B 0) hε) (hC 0).le)]
  ring

end SampleAllocationCost

/-! ### 4. Joint intended-domain non-vacuity and strict multilevel cost-improvement witness -/

section NonVacuity

private def offDiagPair01 (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c else 0

private lemma frobenius_sq_offDiagPair01 (c : ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖offDiagPair01 c‖) ^ 2 = 2 * c ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, offDiagPair01,
    Matrix.of_apply]
  norm_num
  ring

private lemma l2_opNorm_offDiagPair01 {c : ℝ} (hc : 0 ≤ c) :
    (open scoped Matrix.Norms.L2Operator in ‖offDiagPair01 c‖) = c := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
    have hsq : ‖(offDiagPair01 c).toEuclideanLin v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, offDiagPair01, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      have hv2 : 0 ≤ v.ofLp 2 ^ 2 := sq_nonneg _
      have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
      norm_num
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg v))).mp hsq
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e₀, Pi.single_apply]
    have h1 : ‖(offDiagPair01 c).toEuclideanLin e₀‖ = c := by
      refine (sq_eq_sq₀ (norm_nonneg _) hc).mp ?_
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        offDiagPair01, Real.norm_eq_abs, sq_abs]
    have hle := (offDiagPair01 c).toEuclideanLin.toContinuousLinearMap.le_opNorm e₀
    change ‖(offDiagPair01 c).toEuclideanLin e₀‖ ≤ _ at hle
    rwa [h1, he₀, mul_one] at hle

/-- **Joint intended-domain non-vacuity and strict multilevel cost-reduction witness**:
there exist a two-level (`L = 2`) decomposition `A_hat = A 0 + A 1` of a nonzero symmetric `3 × 3`
matrix `A_hat` into symmetric matrices with nonzero off-diagonal parts `(A 0).offDiagPart ≠ 0` and
`(A 1).offDiagPart ≠ 0`, positive costs `C 0 = 1, C 1 = 16`, tolerance `ε = 1`, failure threshold
`δ = 1 / 4`, and positive integer sample counts `m : Fin 2 → ℕ` on the product Rademacher space
`P = Measure.pi fun _ : (Σ k : Fin 2, Fin (m k)) × Fin 3 ↦ TauCeti.Probability.rademacherMeasure`
such that all hypotheses and conclusions of both parts of the multilevel trace error theorem hold
simultaneously with a strictly positive exponential-bound denominator, while the multilevel cost
factor `(∑ k, √(V_k * C_k)) ^ 2` (and even the rounded integer sample cost `∑ k, m k * C k`) is
strictly smaller than the single-level fine-approximation cost `V_tot * C 1`. -/
theorem exists_nontrivial_multilevel_trace_error_bound_witness :
    ∃ (A_hat : Matrix (Fin 3) (Fin 3) ℝ) (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (C : Fin 2 → ℝ) (m : Fin 2 → ℕ),
      let P : Measure ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) :=
        Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
      let z : (k : Fin 2) → Fin (m k) → Fin 3 → ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) → ℝ :=
        fun k i j ω ↦ ω (⟨k, i⟩, j)
      IsProbabilityMeasure P ∧
        A_hat.IsSymm ∧ A_hat ≠ 0 ∧ (∀ k, (A k).IsSymm) ∧
        A_hat = (∑ k : Fin 2, A k) ∧
        (A 0).offDiagPart ≠ 0 ∧ (A 1).offDiagPart ≠ 0 ∧
        C 0 = 1 ∧ C 1 = 16 ∧ (∀ k, 0 < C k) ∧ (∀ k, 0 < m k) ∧
        iIndepFun (fun p : (Σ k : Fin 2, Fin (m k)) × Fin 3 ↦ z p.1.1 p.1.2 p.2) P ∧
        (∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) ∧
        (∀ k : Fin 2,
          multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C 1 (1 / 4) *
            √(multilevelErrorProxy (A k).offDiagPart 1 / C k) ≤ (m k : ℝ)) ∧
        0 < ((∑ k : Fin 2, (open scoped Matrix.Norms.Frobenius in ‖(A k).offDiagPart‖) ^ 2 /
              (m k : ℝ)) +
            1 * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
              (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ))) ∧
        ∫ ω, multilevelTraceEst A m z ω ∂P = A_hat.trace ∧
        P.real {ω | 1 ≤ |multilevelTraceEst A m z ω - A_hat.trace|} ≤ 1 / 4 ∧
        (∑ k : Fin 2, √(multilevelErrorProxy (A k).offDiagPart 1 * C k)) ^ 2 <
          multilevelErrorProxy A_hat.offDiagPart 1 * C 1 ∧
        (∑ k : Fin 2, (m k : ℝ) * C k) <
          8 * (1 : ℝ)⁻¹ ^ 2 * Real.log (2 / (1 / 4)) *
            multilevelErrorProxy A_hat.offDiagPart 1 * C 1 := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3] + offDiagPair01 4
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 1] + offDiagPair01 (1 / 2)
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![A₀, A₁]
  let A_hat : Matrix (Fin 3) (Fin 3) ℝ := A 0 + A 1
  let C : Fin 2 → ℝ := ![1, 16]
  let m : Fin 2 → ℕ := ![1440, 60]
  refine ⟨A_hat, A, C, m, ?_⟩
  let P : Measure ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) :=
    Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let z : (k : Fin 2) → Fin (m k) → Fin 3 → ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) → ℝ :=
    fun k i j ω ↦ ω (⟨k, i⟩, j)
  have hsymm_pair (c : ℝ) : (offDiagPair01 c).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, offDiagPair01, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hA₀_symm : A₀.IsSymm := (Matrix.isSymm_diagonal _).add (hsymm_pair 4)
  have hA₁_symm : A₁.IsSymm := (Matrix.isSymm_diagonal _).add (hsymm_pair (1 / 2))
  have hA_symm (k : Fin 2) : (A k).IsSymm := by
    fin_cases k
    · exact hA₀_symm
    · exact hA₁_symm
  have hAhat_symm : A_hat.IsSymm := hA₀_symm.add hA₁_symm
  have hAhat_sum : A_hat = ∑ k : Fin 2, A k := by simp [A_hat, Fin.sum_univ_two]
  have hAhat_ne : A_hat ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A_hat, A, A₀, A₁, offDiagPair01] at h00
  have hoff0 : (A 0).offDiagPart = offDiagPair01 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₀, offDiagPair01]
  have hoff1 : (A 1).offDiagPart = offDiagPair01 (1 / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₁, offDiagPair01]
  have hoff_hat : A_hat.offDiagPart = offDiagPair01 (9 / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A_hat, A, A₀, A₁, offDiagPair01] <;> norm_num
  have hoff0_ne : (A 0).offDiagPart ≠ 0 := by
    rw [hoff0]; intro h; have h01 := congr_fun (congr_fun h 0) 1
    simp [offDiagPair01] at h01
  have hoff1_ne : (A 1).offDiagPart ≠ 0 := by
    rw [hoff1]; intro h; have h01 := congr_fun (congr_fun h 0) 1
    simp [offDiagPair01] at h01
  have hC_pos (k : Fin 2) : 0 < C k := by fin_cases k <;> simp [C]
  have hm_pos (k : Fin 2) : 0 < m k := by fin_cases k <;> simp [m]
  have hind : iIndepFun (fun p : (Σ k : Fin 2, Fin (m k)) × Fin 3 ↦ z p.1.1 p.1.2 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (k : Fin 2) (i : Fin (m k)) (j : Fin 3) :
      HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P := by
    let idx : (Σ k' : Fin 2, Fin (m k')) × Fin 3 := (⟨k, i⟩, j)
    exact ⟨(measurable_pi_apply idx).aemeasurable, (measurePreserving_eval _ idx).map_eq⟩
  have hV0 : multilevelErrorProxy (A 0).offDiagPart 1 = 36 := by
    rw [multilevelErrorProxy_def, hoff0, frobenius_sq_offDiagPair01,
      l2_opNorm_offDiagPair01 (by norm_num)]
    norm_num
  have hV1 : multilevelErrorProxy (A 1).offDiagPart 1 = 1 := by
    rw [multilevelErrorProxy_def, hoff1, frobenius_sq_offDiagPair01,
      l2_opNorm_offDiagPair01 (by norm_num)]
    norm_num
  have hVhat : multilevelErrorProxy A_hat.offDiagPart 1 = 45 := by
    rw [multilevelErrorProxy_def, hoff_hat, frobenius_sq_offDiagPair01,
      l2_opNorm_offDiagPair01 (by norm_num)]
    norm_num
  have hsum_sqrt : ∑ k : Fin 2, √(multilevelErrorProxy (A k).offDiagPart 1 * C k) = 10 := by
    rw [Fin.sum_univ_two, hV0, hV1]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (36 : ℝ) * 1 = 6 ^ 2 by norm_num, show (1 : ℝ) * 16 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hlog8_le : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
    rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ zero_le_two h2_le_exp1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_le_log (by norm_num) h8_le_exp3).trans_eq (Real.log_exp 3)
  have hlog8_gt : 2 < Real.log (2 / (1 / 4 : ℝ)) := by
    rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
    have hexp1_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hexp2_lt : Real.exp 2 < 8 := by
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (272 / 100 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le two_ne_zero
        _ < 8 := by norm_num
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) hexp2_lt)
  have hμ_le : multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C 1 (1 / 4) ≤ 240 := by
    rw [multilevelSampleMultiplier_def, hsum_sqrt]
    nlinarith
  have hm_ge (k : Fin 2) :
      multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C 1 (1 / 4) *
        √(multilevelErrorProxy (A k).offDiagPart 1 / C k) ≤ (m k : ℝ) := by
    fin_cases k
    · change multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C 1 (1 / 4) *
          √(multilevelErrorProxy (A 0).offDiagPart 1 / C 0) ≤ (m 0 : ℝ)
      rw [hV0]
      simp only [C, m, Matrix.cons_val_zero]
      rw [show (36 : ℝ) / 1 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
      linarith
    · change multilevelSampleMultiplier (fun j ↦ (A j).offDiagPart) C 1 (1 / 4) *
          √(multilevelErrorProxy (A 1).offDiagPart 1 / C 1) ≤ (m 1 : ℝ)
      rw [hV1]
      simp only [C, m, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
      linarith
  have hden_pos :
      0 < ((∑ k : Fin 2, (open scoped Matrix.Norms.Frobenius in ‖(A k).offDiagPart‖) ^ 2 /
            (m k : ℝ)) +
          1 * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
            (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ))) := by
    have hf0 : (open scoped Matrix.Norms.Frobenius in ‖(A 0).offDiagPart‖) ^ 2 = 32 := by
      rw [hoff0, frobenius_sq_offDiagPair01]; norm_num
    have hf1 : (open scoped Matrix.Norms.Frobenius in ‖(A 1).offDiagPart‖) ^ 2 = 1 / 2 := by
      rw [hoff1, frobenius_sq_offDiagPair01]; norm_num
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
        (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ)) := by
      refine (div_nonneg (open scoped Matrix.Norms.L2Operator in norm_nonneg (A 0).offDiagPart)
        (Nat.cast_nonneg (m 0))).trans ?_
      exact Finset.le_sup' (fun k : Fin 2 ↦
        (open scoped Matrix.Norms.L2Operator in ‖(A k).offDiagPart‖) / (m k : ℝ))
        (Finset.mem_univ 0)
    rw [Fin.sum_univ_two, hf0, hf1]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    linarith
  refine ⟨inferInstance, hAhat_symm, hAhat_ne, hA_symm, hAhat_sum, hoff0_ne, hoff1_ne, rfl, rfl,
    hC_pos, hm_pos, hind, hlaw, hm_ge, hden_pos,
    integral_multilevelTraceEst_eq_trace_rademacher hAhat_sum hm_pos hind hlaw,
    measureReal_abs_multilevelTraceEst_sub_trace_ge_le_delta hAhat_sum hm_pos hind hlaw hC_pos
      zero_lt_one (by norm_num) hm_ge,
    by rw [hsum_sqrt, hVhat]; simp [C]; norm_num,
    by rw [Fin.sum_univ_two, hVhat]; simp only [C, m, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one]; norm_num; linarith⟩

end NonVacuity

end Papers.arxiv_2103_10516
