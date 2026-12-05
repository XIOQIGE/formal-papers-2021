module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.MinimumIUT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section IV: Online Inter-Update Time Estimation

Formalization of Section IV (`sec:OnlineTrig`, lines 539–647) of Omar J. Faqir and Eric C.
Kerrigan, *"Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
predictive control"* (`arXiv:2105.13799v1`), under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2105.13799v1`, Section IV
`\label{sec:OnlineTrig}`, lines 539–647):
- Collocation Triggering (`\label{th:CollTrig}`, `\label{eq:trig_CT}` repaired):
  `collocationSegBound`, `collocationActiveBound`, `collocationTriggerRHS`, `collocationTriggerIUT`,
  `measuredPredictionError_weightedNorm_le_collocationTriggerRHS`,
  `measuredPredictionError_le_delta_of_{lt,le}_collocationTriggerIUT` (`_one_le` variants).
- Quadrature Error Triggering (`\label{th:QET}`, `\label{eq:trig_QET}` repaired, line 642):
  `qetRHS`, `qetAbsRHS`, `qetIUT`, `qetAbsIUT`,
  `measuredPredictionError_weightedNorm_le_qet{,Abs}RHS`,
  `measuredPredictionError_le_delta_of_{lt,le}_qet{,Abs}IUT`, `minIUT{Rel,Abs}_le_qet{,Abs}IUT`.
- Witnesses and counterexamples live in
  `Papers.arxiv_2105_13799.OnlineTriggeringExamples`.

## Source discrepancies

See `Papers.arxiv_2105_13799.OnlineTriggeringExamples` and `README.md#formalization-notes`
for verified counterexamples covering: (1) the missing `(w_i + 1)` scaling factor in `th:CollTrig`
(`\label{eq:trig_CT}`) and `th:QET` (`\label{eq:trig_QET}`, lines 553, 581, 589, 598, 610); (2)
the coordinatewise vs. vector Lipschitz norm in `th:CollTrig` (lines 549, 553, 575); and (3)
omitting segmentwise time and input invariance (`f` non-autonomous or `u` varying on a mesh
segment) in `th:CollTrig` (`main.tex:548-603`, `counterexample_th2_time_and_input_variation`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

/-! ### 1. Collocation Triggering (`th:CollTrig`, eq. 20 repaired) -/

section CollocationTriggering

/-- Segmentwise collocation residual quadrature upper bound on mesh segment `k` using
derivative Lipschitz constant `Lderiv k` and state Lipschitz constant `Lx`. -/
noncomputable def collocationSegBound {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p Lx : ℝ) (k : Fin K) : ℝ :=
  ∫ ξ in mesh.leftNode k..mesh.rightNode k,
    (Lderiv k * |ξ - tCol k| + Lx * lpVecNorm p (xTilde (tCol k) - xTilde ξ))

/-- Pointwise evaluation of `collocationSegBound`. -/
@[simp, grind =] lemma collocationSegBound_apply {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p Lx : ℝ) (k : Fin K) :
    collocationSegBound mesh tCol Lderiv xTilde p Lx k = ∫ ξ in mesh.leftNode k..mesh.rightNode k,
      (Lderiv k * |ξ - tCol k| + Lx * lpVecNorm p (xTilde (tCol k) - xTilde ξ)) := rfl

/-- Weighted norm of the active-segment collocation error bound up to `t₀ + τ`. -/
noncomputable def collocationActiveBound {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx τ : ℝ) : ℝ :=
  weightedNorm p M (fun _ ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ),
    collocationSegBound mesh tCol Lderiv xTilde p Lx k)

/-- Pointwise evaluation of `collocationActiveBound`. -/
@[simp, grind =] lemma collocationActiveBound_apply {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx τ : ℝ) :
    collocationActiveBound mesh tCol Lderiv xTilde p M Lx τ = weightedNorm p M (fun _ ↦
      ∑ k ∈ mesh.activeSegs (t₀ + τ), collocationSegBound mesh tCol Lderiv xTilde p Lx k) := rfl

/-- Repaired right-hand side of Theorem 2 (`th:CollTrig`, eq. 20) bounding
`weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ))`. -/
noncomputable def collocationTriggerRHS {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) : ℝ :=
  (collocationActiveBound mesh tCol Lderiv xTilde p M Lx τ + diagRootInducedNorm p M *
    (2 * thetaHat + τ * vHat)) * Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ)

/-- Pointwise evaluation of `collocationTriggerRHS`. -/
@[simp, grind =] lemma collocationTriggerRHS_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ)
    (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ = (collocationActiveBound
      mesh tCol Lderiv xTilde p M Lx τ + diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
      Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ) := rfl

/-- Specialization of `collocationTriggerRHS` when all diagonal weights satisfy `1 ≤ M i`. -/
noncomputable def collocationTriggerRHS_one_le {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) : ℝ :=
  (collocationActiveBound mesh tCol Lderiv xTilde p M Lx τ + diagRootInducedNorm p M *
    (2 * thetaHat + τ * vHat)) * Real.exp (diagRootInducedNorm p M * Lx * τ)

/-- Pointwise evaluation of `collocationTriggerRHS_one_le`. -/
@[simp, grind =] lemma collocationTriggerRHS_one_le_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ)
    (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    collocationTriggerRHS_one_le mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ =
      (collocationActiveBound mesh tCol Lderiv xTilde p M Lx τ + diagRootInducedNorm p M *
        (2 * thetaHat + τ * vHat)) * Real.exp (diagRootInducedNorm p M * Lx * τ) := rfl

/-- Repaired Collocation Triggering inter-update time estimate `τ^CT` (`\label{eq:trig_CT}`). -/
noncomputable def collocationTriggerIUT {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) : ℝ :=
  sSup {τ | τ ∈ Icc 0 (t_f - t₀) ∧
    collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ ≤ Δ}

/-- Pointwise evaluation of `collocationTriggerIUT`. -/
@[simp, grind =] lemma collocationTriggerIUT_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ)
    (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    collocationTriggerIUT mesh tCol Lderiv xTilde p M Lx thetaHat vHat Δ = sSup {τ | τ ∈ Icc 0
      (t_f - t₀) ∧ collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ ≤ Δ} := rfl

/-- Collocation Triggering inter-update time estimate when `∀ i, 1 ≤ M i`. -/
noncomputable def collocationTriggerIUT_one_le {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) : ℝ :=
  sSup {τ | τ ∈ Icc 0 (t_f - t₀) ∧
    collocationTriggerRHS_one_le mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ ≤ Δ}

/-- Pointwise evaluation of `collocationTriggerIUT_one_le`. -/
@[simp, grind =] lemma collocationTriggerIUT_one_le_apply {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p : ℝ)
    (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    collocationTriggerIUT_one_le mesh tCol Lderiv xTilde p M Lx thetaHat vHat Δ = sSup {τ |
      τ ∈ Icc 0 (t_f - t₀) ∧
        collocationTriggerRHS_one_le mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ ≤ Δ} := rfl

/-- Derivative Lipschitz bound on a quadratic polynomial segment `P.degree ≤ 2`:
if `2 * |P.coeff 2| ≤ Lderiv`, then `|deriv P.eval ξ - deriv P.eval t_c| ≤ Lderiv * |ξ - t_c|`. -/
theorem deriv_lipschitz_of_quadratic_poly (P : Polynomial ℝ) (hdeg : P.degree ≤ 2)
    {Lderiv : ℝ} (hL : 2 * |P.coeff 2| ≤ Lderiv) (ξ t_c : ℝ) :
    |deriv (fun s ↦ P.eval s) ξ - deriv (fun s ↦ P.eval s) t_c| ≤ Lderiv * |ξ - t_c| := by
  have heval : (fun s : ℝ ↦ P.eval s) =
      fun s ↦ P.coeff 0 + P.coeff 1 * s + P.coeff 2 * s ^ 2 := funext fun s ↦ by
    have hsum : P = ∑ m ∈ Finset.range 3, Polynomial.C (P.coeff m) * Polynomial.X ^ m :=
      P.as_sum_support_C_mul_X_pow.trans (Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (by
        by_contra hge
        exact Polynomial.mem_support_iff.mp hm (Polynomial.coeff_eq_zero_of_degree_lt
          (hdeg.trans_lt (by exact_mod_cast (show 2 < m by omega)))))) fun m _ hm ↦ by
        rw [Polynomial.notMem_support_iff.mp hm, map_zero, zero_mul])
    rw [hsum]; simp [Finset.sum_range_succ, pow_two]
  have hderiv : ∀ s : ℝ, deriv (fun t ↦ P.eval t) s = P.coeff 1 + 2 * P.coeff 2 * s := fun s ↦ by
    rw [heval]
    exact (((hasDerivAt_const s (P.coeff 0)).add ((hasDerivAt_id s).const_mul
      (P.coeff 1))).congr_deriv (by simp)).add
      (((hasDerivAt_pow 2 s).const_mul (P.coeff 2)).congr_deriv (by ring)) |>.deriv
  rw [hderiv ξ, hderiv t_c, show P.coeff 1 + 2 * P.coeff 2 * ξ -
    (P.coeff 1 + 2 * P.coeff 2 * t_c) = (2 * P.coeff 2) * (ξ - t_c) by ring,
    abs_mul, abs_mul, abs_of_nonneg zero_le_two]
  exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)

private lemma continuous_weightedNorm_local {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (M : Fin n → ℝ) :
    Continuous (weightedNorm p M) :=
  Continuous.rpow_const (Finset.induction_on (Finset.univ : Finset (Fin n))
    (by simp [continuous_const]) fun i s his hs ↦ by
      simp_rw [Finset.sum_insert his]
      exact (continuous_const.mul ((continuous_abs.comp (continuous_apply i)).rpow_const
        (fun _ ↦ Or.inr (zero_le_one.trans hp)))).add hs)
    (fun _ ↦ Or.inr (one_div_nonneg.mpr (zero_le_one.trans hp)))
private lemma continuous_lpVecNorm_local {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpVecNorm (n := n) p) :=
  (funext fun y ↦ (lpVecNorm_def p y).trans (weightedNorm_def p _ y).symm :
    lpVecNorm (n := n) p = weightedNorm p (fun _ ↦ 1)) ▸
    continuous_weightedNorm_local hp (fun _ ↦ 1)
private noncomputable def segExtNode {K : ℕ} {t₀ t_f : ℝ} (m : Mesh K t₀ t_f) (j : ℕ) : ℝ :=
  if hj : j < K + 1 then m.nodes ⟨j, hj⟩ else t_f
private lemma segExtNode_of_lt {K : ℕ} {t₀ t_f : ℝ} (m : Mesh K t₀ t_f) {j : ℕ}
    (hj : j < K + 1) : segExtNode m j = m.nodes ⟨j, hj⟩ := dite_eq_left hj
private lemma intervalIntegrable_f_xTilde_of_seg {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p Lx : ℝ} (hp : 1 ≤ p) (hLx : 0 ≤ Lx) {deg : ℕ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {tCol : Fin K → ℝ} (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (htCol_mem : ∀ k : Fin K, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k))
    (hdyn_seg : ∀ k : Fin K, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k)))
    (hf : IsStateLipschitz p Lx f t₀ t_f) :
    ∀ i : Fin n, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f := by
  intro i; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hseg : ∀ k : Fin K, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume
      (mesh.leftNode k) (mesh.rightNode k) := fun k ↦ by
    have hg_cont : ContinuousOn (fun ξ ↦ f (tCol k) (xTilde ξ) (u (tCol k)) i)
        (Icc (mesh.leftNode k) (mesh.rightNode k)) := by
      rw [Metric.continuousOn_iff]; intro ξ hξ ε hε
      have hLx1 : 0 < Lx + 1 := by linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (((continuous_lpVecNorm_local hp).comp_continuousOn ((continuousOn_const
          (c := xTilde ξ)).sub (hxT.continuousOn.mono
            (mesh.Icc_seg_subset_Icc k)))).continuousWithinAt hξ) (ε / (Lx + 1)) (div_pos hε hLx1)
      refine ⟨δ, hδ_pos, fun η hη hdist ↦ ?_⟩
      have hnorm_lt : lpVecNorm p (xTilde ξ - xTilde η) < ε / (Lx + 1) := by
        have h := hδ hη hdist; simp only [Function.comp_apply, Pi.sub_apply] at h
        rwa [Real.dist_eq, sub_self, lpVecNorm_zero hp_pos, sub_zero,
          abs_of_nonneg (lpVecNorm_nonneg p _)] at h
      rw [Real.dist_eq]
      exact ((abs_coord_le_lpVecNorm hp_pos (f (tCol k) (xTilde η) (u (tCol k)) -
        f (tCol k) (xTilde ξ) (u (tCol k))) i).trans ((lpVecNorm_sub_comm p (xTilde η) (xTilde ξ)) ▸
          hf (tCol k) (mesh.Icc_seg_subset_Icc k (htCol_mem k)) (xTilde η) (xTilde ξ)
            (u (tCol k)))).trans_lt ((mul_le_mul_of_nonneg_left hnorm_lt.le hLx).trans_lt
              (by rw [mul_div_assoc', div_lt_iff₀ hLx1]; nlinarith))
    refine (hg_cont.intervalIntegrable_of_Icc (mesh.leftNode_le_rightNode k)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ τ ∂volume, τ ≠ mesh.rightNode k := MeasureTheory.ae_iff.mpr
      (by simp only [not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    filter_upwards [hne] with τ hτ_ne hτ_uIoc
    rw [uIoc_of_le (mesh.leftNode_le_rightNode k)] at hτ_uIoc
    exact congrFun (hdyn_seg k τ ⟨hτ_uIoc.1, lt_of_le_of_ne hτ_uIoc.2 hτ_ne⟩).symm i
  have hpref : ∀ N ≤ K, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume
      (segExtNode mesh 0) (segExtNode mesh N) := by
    intro N; induction N with
    | zero => exact fun _ ↦ IntervalIntegrable.refl
    | succ m ih => exact fun hm ↦ (ih (Nat.le_of_succ_le hm)).trans (
        (segExtNode_of_lt mesh (j := m) (by omega)).symm ▸ (segExtNode_of_lt mesh (j := m + 1)
          (by omega)).symm ▸ hseg ⟨m, Nat.lt_of_succ_le hm⟩)
  simpa [(segExtNode_of_lt mesh (Nat.zero_lt_succ K)).trans mesh.left_eq,
    (segExtNode_of_lt mesh (Nat.lt_succ_self K)).trans mesh.right_eq] using hpref K le_rfl
private lemma collocationSegBound_nonneg {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p Lx : ℝ)
    (hLx : 0 ≤ Lx) (hLderiv : ∀ k, 0 ≤ Lderiv k) (k : Fin K) :
    0 ≤ collocationSegBound mesh tCol Lderiv xTilde p Lx k :=
  (collocationSegBound_apply mesh tCol Lderiv xTilde p Lx k).symm ▸
    intervalIntegral.integral_nonneg (mesh.leftNode_le_rightNode k) fun _ _ ↦
      add_nonneg (mul_nonneg (hLderiv k) (abs_nonneg _)) (mul_nonneg hLx (lpVecNorm_nonneg p _))
private lemma Lderiv_nonneg_of_hyp {K n : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    (hderiv_lip : ∀ k : Fin K, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i : Fin n,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|) (k : Fin K) : 0 ≤ Lderiv k := by
  have hlt := mesh.leftNode_lt_rightNode k
  rw [Mesh.leftNode_apply, Mesh.rightNode_apply] at hlt
  let ξ₁ := (mesh.nodes k.castSucc + mesh.nodes k.succ) / 2
  let ξ₂ := (mesh.nodes k.castSucc + ξ₁) / 2
  have hξ₁ : ξ₁ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k) :=
    ⟨left_lt_add_div_two.mpr hlt, add_div_two_lt_right.mpr hlt⟩
  have hξ₂_lt : ξ₂ < ξ₁ := add_div_two_lt_right.mpr (left_lt_add_div_two.mpr hlt)
  obtain ⟨ξ, hξ_mem, hξ_ne⟩ : ∃ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ξ ≠ tCol k := by
    by_cases h1 : ξ₁ = tCol k
    · exact ⟨ξ₂, ⟨left_lt_add_div_two.mpr (left_lt_add_div_two.mpr hlt), hξ₂_lt.trans hξ₁.2⟩,
        fun h2 ↦ (ne_of_gt hξ₂_lt) (h1.trans h2.symm)⟩
    · exact ⟨ξ₁, hξ₁, h1⟩
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hderiv_lip k ξ hξ_mem 0))
    (abs_pos.mpr (sub_ne_zero.mpr hξ_ne))
private noncomputable def activeSegExpRHS {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (c : Fin K → Fin n → ℝ) (p : ℝ) (M : Fin n → ℝ) (R thetaHat vHat rate τ : ℝ) : ℝ :=
  (weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ), c k i) +
    R * (2 * thetaHat + τ * vHat)) * Real.exp (rate * τ)
private lemma activeSegExpRHS_zero {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (c : Fin K → Fin n → ℝ) {p : ℝ} (hp : 0 < p) (M : Fin n → ℝ) (R thetaHat vHat rate : ℝ) :
    activeSegExpRHS mesh c p M R thetaHat vHat rate 0 = R * (2 * thetaHat) := by
  have h0 : (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl; simp [activeSegExpRHS, h0, weightedNorm_zero hp]
private lemma activeSegExpRHS_monotoneOn {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {c : Fin K → Fin n → ℝ} (hc : ∀ k i, 0 ≤ c k i) {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ}
    (hM : ∀ i, 0 ≤ M i) {R thetaHat vHat rate : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ thetaHat)
    (hv : 0 ≤ vHat) (hrate : 0 ≤ rate) :
    MonotoneOn (activeSegExpRHS mesh c p M R thetaHat vHat rate) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ h12; rw [mem_Ici] at hτ₁ hτ₂
  have hnorm_le : weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ₁), c k i) ≤
      weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ₂), c k i) := by
    refine weightedNorm_mono_abs hp hM fun i ↦ ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hc k i),
      abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hc k i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (mesh.activeSegs_mono (add_le_add_right h12 t₀))
      fun k _ _ ↦ hc k i
  have hlin_le : R * (2 * thetaHat + τ₁ * vHat) ≤ R * (2 * thetaHat + τ₂ * vHat) := by gcongr
  exact mul_le_mul (add_le_add hnorm_le hlin_le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hrate)) (Real.exp_pos _).le
    ((add_nonneg (weightedNorm_nonneg p hM _) (mul_nonneg hR (add_nonneg (mul_nonneg zero_le_two
      hθ) (mul_nonneg hτ₁ hv)))).trans (add_le_add hnorm_le hlin_le))
private lemma activeSegExpRHS_le_delta_of_lt_sSup {K n : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {c : Fin K → Fin n → ℝ} (hc : ∀ k i, 0 ≤ c k i) {p : ℝ} (hp : 0 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i) {R thetaHat vHat rate Δ τ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hrate : 0 ≤ rate)
    (hτ : τ ∈ Ico 0 (sSup {s : ℝ | s ∈ Icc 0 (t_f - t₀) ∧
      activeSegExpRHS mesh c p M R thetaHat vHat rate s ≤ Δ})) :
    τ ∈ Icc 0 (t_f - t₀) ∧ activeSegExpRHS mesh c p M R thetaHat vHat rate τ ≤ Δ := by
  let S : Set ℝ := {s : ℝ | s ∈ Icc 0 (t_f - t₀) ∧
    activeSegExpRHS mesh c p M R thetaHat vHat rate s ≤ Δ}
  obtain ⟨τ', hτ'_mem, hτ_lt⟩ := exists_lt_of_lt_csSup (by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    linarith [hτ.1, hτ.2, (hemp ▸ Real.sSup_empty : sSup S = 0)] : S.Nonempty) hτ.2
  exact ⟨⟨hτ.1, hτ_lt.le.trans hτ'_mem.1.2⟩, (activeSegExpRHS_monotoneOn mesh hc hp hM hR hθ hv
    hrate (mem_Ici.mpr hτ.1) (mem_Ici.mpr hτ'_mem.1.1) hτ_lt.le).trans hτ'_mem.2⟩
private lemma activeSegExpRHS_le_delta_at_sSup {K n : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (c : Fin K → Fin n → ℝ) {p : ℝ} (hp : 0 < p) (M : Fin n → ℝ)
    (R thetaHat vHat rate Δ : ℝ) (hΔ : R * (2 * thetaHat) ≤ Δ) :
    let τStar := sSup {s : ℝ | s ∈ Icc 0 (t_f - t₀) ∧
      activeSegExpRHS mesh c p M R thetaHat vHat rate s ≤ Δ}
    τStar ∈ Icc 0 (t_f - t₀) ∧ activeSegExpRHS mesh c p M R thetaHat vHat rate τStar ≤ Δ := by
  intro τStar
  let S : Set ℝ := {s | s ∈ Icc 0 (t_f - t₀) ∧
    activeSegExpRHS mesh c p M R thetaHat vHat rate s ≤ Δ}
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, sub_nonneg.mpr mesh.left_le_right⟩,
    (activeSegExpRHS_zero mesh c hp M R thetaHat vHat rate).trans_le hΔ⟩
  have hτ_nonneg : 0 ≤ τStar := le_csSup ⟨t_f - t₀, fun _ hs ↦ hs.1.2⟩ h0_mem
  refine ⟨⟨hτ_nonneg, csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2⟩, ?_⟩
  rcases hτ_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, activeSegExpRHS_zero mesh c hp M R thetaHat vHat rate]; exact hΔ
  · let A : Finset (Fin K) := mesh.activeSegs (t₀ + τStar)
    let τLeft : ℝ := if hA : A.Nonempty then max 0 (A.sup' hA mesh.leftNode - t₀) else 0
    have hτLeft_lt : τLeft < τStar := by
      dsimp only [τLeft]; split_ifs with hA
      · exact max_lt hpos (sub_lt_iff_lt_add'.mpr
          ((Finset.sup'_lt_iff hA).mpr fun k hk ↦ mesh.mem_activeSegs_iff.mp hk))
      · exact hpos
    have hactive_eq : ∀ τ ∈ Ioc τLeft τStar, mesh.activeSegs (t₀ + τ) = A := fun τ hτ ↦
      Finset.Subset.antisymm (mesh.activeSegs_mono (add_le_add_right hτ.2 t₀)) fun k hk ↦
        mesh.mem_activeSegs_iff.mpr (by
          have hA_ne : A.Nonempty := ⟨k, hk⟩
          have hτLeft_ge : A.sup' hA_ne mesh.leftNode - t₀ ≤ τLeft := by
            dsimp only [τLeft]; rw [dite_eq_left hA_ne]; exact le_max_right _ _
          linarith [Finset.le_sup' mesh.leftNode hk, hτ.1, hτLeft_ge])
    let g : ℝ → ℝ := fun τ ↦ (weightedNorm p M (fun i ↦ ∑ k ∈ A, c k i) +
      R * (2 * thetaHat + τ * vHat)) * Real.exp (rate * τ)
    have hg_eq : ∀ τ ∈ Ioc τLeft τStar,
        activeSegExpRHS mesh c p M R thetaHat vHat rate τ = g τ := fun τ hτ ↦ by
      simp only [activeSegExpRHS, g, hactive_eq τ hτ]
    have hg_cont : Continuous g := (continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    rw [hg_eq τStar ⟨hτLeft_lt, le_rfl⟩]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
    obtain ⟨τ, hτ_S, hr_lt_τ⟩ :=
      exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (max_lt hτLeft_lt (sub_lt_self τStar hδ_pos))
    have hτ_le_star : τ ≤ τStar := le_csSup ⟨t_f - t₀, fun _ hs ↦ hs.1.2⟩ hτ_S
    have hg_diff : |g τ - g τStar| < ε := by
      simpa [Real.dist_eq] using hδ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ_le_star)]
        linarith [le_max_right τLeft (τStar - δ)] : dist τ τStar < δ)
    linarith [(hg_eq τ ⟨(le_max_left _ _).trans_lt hr_lt_τ, hτ_le_star⟩) ▸ hτ_S.2,
      neg_le_abs (g τ - g τStar)]
private lemma activeSegExpRHS_lt_sSup_spec {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {c : Fin K → Fin n → ℝ} (hc : ∀ k i, 0 ≤ c k i)
    {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {θ v : ℝ → (Fin n → ℝ)} {thetaHat vHat Lx Δ τ : ℝ} (hLx : 0 ≤ Lx)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hτ : τ ∈ Ico 0 (sSup {s | s ∈ Icc 0 (t_f - t₀) ∧ activeSegExpRHS mesh c p M
      (diagRootInducedNorm p M) thetaHat vHat
      ((diagRootInducedNorm p M / minRootWeight p M) * Lx) s ≤ Δ})) :
    τ ∈ Icc 0 (t_f - t₀) ∧ activeSegExpRHS mesh c p M (diagRootInducedNorm p M) thetaHat vHat
      ((diagRootInducedNorm p M / minRootWeight p M) * Lx) τ ≤ Δ :=
  activeSegExpRHS_le_delta_of_lt_sSup mesh hc (zero_lt_one.trans_le hp).le (fun i ↦ (hM i).le)
    (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
    ((lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right)))
    ((lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr mesh.left_le_right)))
    (mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
      (minRootWeight_nonneg p fun i ↦ (hM i).le)) hLx) hτ
private lemma weightedNorm_prefix_absLocalError_le {K n m deg : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u}
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    {τ : ℝ} (ht_mem : t₀ + τ ∈ Icc t₀ t_f) {b : Fin K → Fin n → ℝ} (hb_nn : ∀ k i, 0 ≤ b k i)
    (hb : ∀ k i, quadratureError mesh f xTilde u k i ≤ b k i) :
    weightedNorm p M (fun i ↦ ∫ ξ in t₀..t₀ + τ, |absLocalError f xTilde u ξ i|) ≤
      weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ), b k i) := by
  refine weightedNorm_mono_abs hp hM fun i ↦ ?_
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht_mem.1 fun _ _ ↦ abs_nonneg _),
    abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hb_nn k i)]
  exact (mesh.integral_prefix_le_sum_activeSegs ht_mem (fun _ _ ↦ abs_nonneg _)
    ((hxT.intervalIntegrable_deriv i).sub (hfxT_int i)).abs).trans (Finset.sum_le_sum fun k _ ↦
      by simpa only [quadratureError_apply, absLocalError_apply] using hb k i)

/-- **Theorem 2 (`th:CollTrig`, eq. 20 repaired): Collocation Triggering trajectory bound.**
For every `τ ∈ [0, t_f - t₀]`, `weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ))`
is bounded above by `collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ`. -/
theorem measuredPredictionError_weightedNorm_le_collocationTriggerRHS {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ u v} (tCol Lderiv : Fin K → ℝ) {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (htCol_mem : ∀ k : Fin K, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k))
    (htCol_eq : ∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) =
      f (tCol k) (xTilde (tCol k)) (u (tCol k)) i)
    (hderiv_lip : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|)
    (hdyn_seg : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k)))
    (hf : IsStateLipschitz p Lx f t₀ t_f) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ τ ∈ Icc 0 (t_f - t₀), weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤
      collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ := by
  intro τ hτ; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have hfxT_int := intervalIntegrable_f_xTilde_of_seg mesh hp hLx hxT htCol_mem hdyn_seg hf
  have ht_mem : t₀ + τ ∈ Icc t₀ t_f := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hgron := measuredPredictionError_weightedNorm_le_gronwall mesh hp hM_nn (mul_nonneg
    (div_nonneg (diagRootInducedNorm_nonneg p hM_nn) (minRootWeight_nonneg p hM_nn)) hLx) hx hxT
    hx₀ hθ hv (fun s hs x₁ x₂ ↦ weightedNorm_diff_lipschitz hp_pos hLx hM hf hs x₁ x₂ (u s))
    hfxT_int hfx_int (t₀ + τ) ht_mem
  have hseg_bound : ∀ k i,
      quadratureError mesh f xTilde u k i ≤ collocationSegBound mesh tCol Lderiv xTilde p Lx k := by
    intro k i; rw [quadratureError_apply, collocationSegBound_apply,
      intervalIntegral.integral_of_le (mesh.leftNode_le_rightNode k),
      intervalIntegral.integral_of_le (mesh.leftNode_le_rightNode k)]
    refine MeasureTheory.integral_mono_ae
      (((hxT.intervalIntegrable_deriv i).sub (hfxT_int i)).abs.mono_set
        (by rw [uIcc_of_le (mesh.leftNode_le_rightNode k), uIcc_of_le mesh.left_le_right]
            exact mesh.Icc_seg_subset_Icc k)).1
      (((continuous_const.mul (continuous_abs.comp (continuous_id.sub
        continuous_const))).continuousOn.add (continuousOn_const.mul
          ((continuous_lpVecNorm_local hp).comp_continuousOn (continuousOn_const.sub
            (hxT.continuousOn.mono (mesh.Icc_seg_subset_Icc k)))))).intervalIntegrable_of_Icc
        (mesh.leftNode_le_rightNode k)).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
      (MeasureTheory.ae_iff.mpr (by simp) : ∀ᵐ ξ ∂volume, ξ ≠ mesh.rightNode k)] with ξ h1 h2
    have hξ : ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k) := ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩
    rw [show absLocalError f xTilde u ξ i =
        (deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)) +
        (f (tCol k) (xTilde (tCol k)) (u (tCol k)) i - f (tCol k) (xTilde ξ) (u (tCol k)) i) by
      rw [absLocalError_apply, htCol_eq k i, congrFun (hdyn_seg k ξ hξ) i]; ring]
    exact (abs_add_le _ _).trans (add_le_add (hderiv_lip k ξ hξ i)
      ((abs_coord_le_lpVecNorm hp_pos _ i).trans (hf (tCol k) (mesh.Icc_seg_subset_Icc k
        (htCol_mem k)) (xTilde (tCol k)) (xTilde ξ) (u (tCol k)))))
  have hnorm_le := weightedNorm_prefix_absLocalError_le mesh hp_pos.le hM_nn hxT hfxT_int ht_mem
    (fun k _ ↦ collocationSegBound_nonneg mesh tCol Lderiv xTilde p Lx hLx
      (Lderiv_nonneg_of_hyp mesh tCol Lderiv xTilde hderiv_lip) k) hseg_bound
  rw [add_sub_cancel_left t₀ τ] at hgron
  rw [measuredPredictionError_apply, collocationTriggerRHS_apply, collocationActiveBound_apply]
  exact hgron.trans (mul_le_mul_of_nonneg_right (add_le_add_left hnorm_le _) (Real.exp_pos _).le)

/-- Specialization of `measuredPredictionError_weightedNorm_le_collocationTriggerRHS` when all
diagonal weights satisfy `1 ≤ M i`. -/
theorem measuredPredictionError_weightedNorm_le_collocationTriggerRHS_one_le
    {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p)
    {M : Fin n → ℝ} (hM : ∀ i, 1 ≤ M i) {deg : ℕ} {nodes : Finset ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    (tCol Lderiv : Fin K → ℝ) {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (htCol_mem : ∀ k : Fin K, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k))
    (htCol_eq : ∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) =
      f (tCol k) (xTilde (tCol k)) (u (tCol k)) i)
    (hderiv_lip : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|)
    (hdyn_seg : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k)))
    (hf : IsStateLipschitz p Lx f t₀ t_f) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ τ ∈ Icc 0 (t_f - t₀), weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤
      collocationTriggerRHS_one_le mesh tCol Lderiv xTilde p M Lx thetaHat vHat τ := by
  intro τ hτ; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_pos : ∀ i, 0 < M i := fun i ↦ zero_lt_one.trans_le (hM i)
  have hmin_ge : 1 ≤ minRootWeight p M := (minRootWeight_def p M).symm ▸
    Finset.le_inf' _ _ fun i _ ↦ by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one (hM i) (one_div_nonneg.mpr hp_pos.le)
  have hpre_nn : 0 ≤ collocationActiveBound mesh tCol Lderiv xTilde p M Lx τ +
      diagRootInducedNorm p M * (2 * thetaHat + τ * vHat) :=
    add_nonneg (weightedNorm_nonneg p (fun i ↦ (hM_pos i).le) _) (mul_nonneg
      (diagRootInducedNorm_nonneg p fun i ↦ (hM_pos i).le) (add_nonneg (mul_nonneg zero_le_two
        ((lpVecNorm_nonneg p (θ t₀)).trans (hθ t₀ (left_mem_Icc.mpr mesh.left_le_right))))
        (mul_nonneg hτ.1 ((lpVecNorm_nonneg p (v t₀)).trans (hv t₀ (left_mem_Icc.mpr
          mesh.left_le_right))))))
  refine (measuredPredictionError_weightedNorm_le_collocationTriggerRHS mesh hp hM_pos
    tCol Lderiv hLx hx hxT htCol_mem htCol_eq hderiv_lip hdyn_seg hf hx₀ hθ hv hfx_int τ hτ).trans
    ?_
  rw [collocationTriggerRHS_apply, collocationTriggerRHS_one_le_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (diagRootInducedNorm_nonneg p fun i ↦ (hM_pos i).le)
      hmin_ge) hLx) hτ.1)) hpre_nn

/-- Monotonicity of `collocationTriggerRHS` in the elapsed time `τ` over `[0, t_f - t₀]`. -/
theorem collocationTriggerRHS_monotoneOn {K n : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ))
    {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx) (hLderiv : ∀ k, 0 ≤ Lderiv k)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) :
    MonotoneOn (collocationTriggerRHS mesh tCol Lderiv xTilde p M Lx thetaHat vHat)
      (Icc 0 (t_f - t₀)) :=
  (activeSegExpRHS_monotoneOn mesh
    (fun k _ ↦ collocationSegBound_nonneg mesh tCol Lderiv xTilde p Lx hLx hLderiv k)
    hp (fun i ↦ (hM i).le) (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le) hθ hv
    (mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
      (minRootWeight_nonneg p fun i ↦ (hM i).le)) hLx)).mono Icc_subset_Ici_self

/-- Pre-trigger validity of `collocationTriggerIUT` (`τ^CT`): for all
`τ ∈ [0, collocationTriggerIUT ...)`,
`weightedNorm p M (measuredPredictionError ... (t₀ + τ)) ≤ Δ`. -/
theorem measuredPredictionError_le_delta_of_lt_collocationTriggerIUT {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ u v} (tCol Lderiv : Fin K → ℝ) {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (htCol_mem : ∀ k : Fin K, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k))
    (htCol_eq : ∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) =
      f (tCol k) (xTilde (tCol k)) (u (tCol k)) i)
    (hderiv_lip : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|)
    (hdyn_seg : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k)))
    (hf : IsStateLipschitz p Lx f t₀ t_f) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) {τ : ℝ}
    (hτ : τ ∈ Ico 0 (collocationTriggerIUT mesh tCol Lderiv xTilde p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ := by
  have hact := activeSegExpRHS_lt_sSup_spec mesh (fun k _ ↦ collocationSegBound_nonneg mesh
    tCol Lderiv xTilde p Lx hLx (Lderiv_nonneg_of_hyp mesh tCol Lderiv xTilde hderiv_lip) k)
    hp hM hLx hθ hv hτ
  exact (measuredPredictionError_weightedNorm_le_collocationTriggerRHS mesh hp hM tCol Lderiv
    hLx hx hxT htCol_mem htCol_eq hderiv_lip hdyn_seg hf hx₀ hθ hv hfx_int τ hact.1).trans hact.2

/-- Endpoint validity of `collocationTriggerIUT` (`τ^CT`): whenever
`2 * diagRootInducedNorm p M * thetaHat ≤ Δ`,
`weightedNorm p M (measuredPredictionError ... (t₀ + τ)) ≤ Δ`
holds on the closed interval `Icc 0 (collocationTriggerIUT ...)`. -/
theorem measuredPredictionError_le_delta_of_le_collocationTriggerIUT {K n m : ℕ} [NeZero n]
    {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {deg : ℕ} {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {x xTilde θ u v} (tCol Lderiv : Fin K → ℝ) {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx)
    (hx : IsPlantTrajectory f x u v t₀ t_f nodes) (hxT : IsPiecewisePolyOnMesh mesh deg xTilde)
    (htCol_mem : ∀ k : Fin K, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k))
    (htCol_eq : ∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) =
      f (tCol k) (xTilde (tCol k)) (u (tCol k)) i)
    (hderiv_lip : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|)
    (hdyn_seg : ∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k)))
    (hf : IsStateLipschitz p Lx f t₀ t_f) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : 2 * diagRootInducedNorm p M * thetaHat ≤ Δ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (collocationTriggerIUT mesh tCol Lderiv xTilde p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · have hact := activeSegExpRHS_le_delta_at_sSup mesh
      (fun k _ ↦ collocationSegBound mesh tCol Lderiv xTilde p Lx k) (zero_lt_one.trans_le hp)
      M (diagRootInducedNorm p M) thetaHat vHat ((diagRootInducedNorm p M / minRootWeight p M) *
        Lx) Δ (by linarith)
    exact (measuredPredictionError_weightedNorm_le_collocationTriggerRHS mesh hp hM tCol Lderiv
      hLx hx hxT htCol_mem htCol_eq hderiv_lip hdyn_seg hf hx₀ hθ hv hfx_int _ hact.1).trans
      hact.2
  · exact measuredPredictionError_le_delta_of_lt_collocationTriggerIUT mesh hp hM tCol Lderiv hLx
      hx hxT htCol_mem htCol_eq hderiv_lip hdyn_seg hf hx₀ hθ hv hfx_int ⟨hτ.1, hlt⟩

end CollocationTriggering

/-! ### 2. Quadrature Error Triggering (`th:QET`, eq. 28 repaired) and Comparison -/

section QuadratureErrorTriggering

/-- Repaired right-hand side of Theorem 3 (`th:QET`, eq. 28) using relative local error
`relLocalError` scaled by `relErrorScale mesh xTilde i + 1`. -/
noncomputable def qetRHS {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) : ℝ :=
  (weightedNorm p M (fun i ↦ (relErrorScale mesh xTilde i + 1) *
      ∑ k ∈ mesh.activeSegs (t₀ + τ), relLocalError mesh f xTilde u k i) +
    diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
    Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ)

/-- Pointwise evaluation of `qetRHS`. -/
@[simp, grind =] lemma qetRHS_apply {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    qetRHS mesh f xTilde u p M Lx thetaHat vHat τ = (weightedNorm p M (fun i ↦
      (relErrorScale mesh xTilde i + 1) * ∑ k ∈ mesh.activeSegs (t₀ + τ),
        relLocalError mesh f xTilde u k i) + diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
      Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ) := rfl
/-- Definitional unfolding of `qetRHS`. -/
lemma qetRHS_def {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    qetRHS mesh f xTilde u p M Lx thetaHat vHat τ = (weightedNorm p M (fun i ↦
      (relErrorScale mesh xTilde i + 1) * ∑ k ∈ mesh.activeSegs (t₀ + τ),
        relLocalError mesh f xTilde u k i) + diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
      Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ) := rfl

/-- Absolute local quadrature error variant of `qetRHS` (line 642 of `main.tex`). -/
noncomputable def qetAbsRHS {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) : ℝ :=
  (weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ),
      quadratureError mesh f xTilde u k i) + diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
    Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ)
/-- Pointwise evaluation of `qetAbsRHS`. -/
@[simp, grind =] lemma qetAbsRHS_apply {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ)
    (Lx thetaHat vHat τ : ℝ) :
    qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ = (weightedNorm p M (fun i ↦
      ∑ k ∈ mesh.activeSegs (t₀ + τ), quadratureError mesh f xTilde u k i) +
      diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
      Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ) := rfl
/-- Definitional unfolding of `qetAbsRHS`. -/
lemma qetAbsRHS_def {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ = (weightedNorm p M (fun i ↦
      ∑ k ∈ mesh.activeSegs (t₀ + τ), quadratureError mesh f xTilde u k i) +
      diagRootInducedNorm p M * (2 * thetaHat + τ * vHat)) *
      Real.exp ((diagRootInducedNorm p M / minRootWeight p M) * Lx * τ) := rfl

/-- Exact equality between `qetRHS` and `qetAbsRHS`. -/
theorem qetRHS_eq_qetAbsRHS {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat τ : ℝ) :
    qetRHS mesh f xTilde u p M Lx thetaHat vHat τ =
      qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ := by
  rw [qetRHS_apply, qetAbsRHS_apply, show (fun i ↦ (relErrorScale mesh xTilde i + 1) *
      ∑ k ∈ mesh.activeSegs (t₀ + τ), relLocalError mesh f xTilde u k i) =
      (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ), quadratureError mesh f xTilde u k i) from by
    ext i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [relLocalError_apply, mul_div_cancel₀ _ (relErrorScale_add_one_pos mesh xTilde i).ne']]

/-- Repaired Quadrature Error Triggering inter-update time estimate `τ^QET`
(`\label{eq:trig_QET}`). -/
noncomputable def qetIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) : ℝ :=
  sSup {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ}
/-- Pointwise evaluation of `qetIUT`. -/
@[simp, grind =] lemma qetIUT_apply {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ = sSup
      {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ} := rfl
/-- Definitional unfolding of `qetIUT`. -/
lemma qetIUT_def {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ = sSup
      {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ} := rfl

/-- Absolute local quadrature error variant of `qetIUT`. -/
noncomputable def qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) : ℝ :=
  sSup {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ}
/-- Pointwise evaluation of `qetAbsIUT`. -/
@[simp, grind =] lemma qetAbsIUT_apply {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ = sSup
      {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ} := rfl
/-- Definitional unfolding of `qetAbsIUT`. -/
lemma qetAbsIUT_def {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ = sSup
      {τ | τ ∈ Icc 0 (t_f - t₀) ∧ qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ ≤ Δ} := rfl

/-- Exact equality between `qetIUT` and `qetAbsIUT`. -/
theorem qetIUT_eq_qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (p : ℝ) (M : Fin n → ℝ) (Lx thetaHat vHat Δ : ℝ) :
    qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ =
      qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ := by
  simp only [qetIUT_apply, qetAbsIUT_apply, qetRHS_eq_qetAbsRHS]

/-- **Theorem 3 (`th:QET`, eq. 28 repaired): Quadrature Error Triggering trajectory bound.**
For every `τ ∈ [0, t_f - t₀]`, `weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ))`
is bounded above by `qetRHS mesh f xTilde u p M Lx thetaHat vHat τ`. -/
theorem measuredPredictionError_weightedNorm_le_qetRHS {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ τ ∈ Icc 0 (t_f - t₀), weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤
      qetRHS mesh f xTilde u p M Lx thetaHat vHat τ := by
  intro τ hτ; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  have ht_mem : t₀ + τ ∈ Icc t₀ t_f := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hgron := measuredPredictionError_weightedNorm_le_gronwall mesh hp hM_nn (mul_nonneg
    (div_nonneg (diagRootInducedNorm_nonneg p hM_nn) (minRootWeight_nonneg p hM_nn)) hLx) hx hxT
    hx₀ hθ hv (fun s hs x₁ x₂ ↦ weightedNorm_diff_lipschitz hp_pos hLx hM hf hs x₁ x₂ (u s))
    hfxT_int hfx_int (t₀ + τ) ht_mem
  have hnorm_le := weightedNorm_prefix_absLocalError_le mesh hp_pos.le hM_nn hxT hfxT_int ht_mem
    (quadratureError_nonneg mesh f xTilde u) fun _ _ ↦ le_rfl
  rw [add_sub_cancel_left t₀ τ] at hgron
  rw [qetRHS_eq_qetAbsRHS, qetAbsRHS_apply, measuredPredictionError_apply]
  exact hgron.trans (mul_le_mul_of_nonneg_right (add_le_add_left hnorm_le _) (Real.exp_pos _).le)

/-- Absolute local quadrature error version of `measuredPredictionError_weightedNorm_le_qetRHS`. -/
theorem measuredPredictionError_weightedNorm_le_qetAbsRHS {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) :
    ∀ τ ∈ Icc 0 (t_f - t₀), weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤
      qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ := fun τ hτ ↦
  (qetRHS_eq_qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ) ▸
    measuredPredictionError_weightedNorm_le_qetRHS mesh hp hM hLx hx hxT hx₀ hθ hv hf
      hfxT_int hfx_int τ hτ

/-- Monotonicity of `qetAbsRHS` in `τ` over `[0, t_f - t₀]`. -/
theorem qetAbsRHS_monotoneOn {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) :
    MonotoneOn (qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat) (Icc 0 (t_f - t₀)) :=
  (activeSegExpRHS_monotoneOn mesh (quadratureError_nonneg mesh f xTilde u) hp (fun i ↦ (hM i).le)
    (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le) hθ hv
    (mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
      (minRootWeight_nonneg p fun i ↦ (hM i).le)) hLx)).mono Icc_subset_Ici_self

/-- Monotonicity of `qetRHS` in `τ` over `[0, t_f - t₀]`. -/
theorem qetRHS_monotoneOn {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) {p : ℝ} (hp : 0 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {Lx thetaHat vHat : ℝ} (hLx : 0 ≤ Lx) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) :
    MonotoneOn (qetRHS mesh f xTilde u p M Lx thetaHat vHat) (Icc 0 (t_f - t₀)) :=
  (funext fun τ ↦ qetRHS_eq_qetAbsRHS mesh f xTilde u p M Lx thetaHat vHat τ :
      qetRHS mesh f xTilde u p M Lx thetaHat vHat = _) ▸
    qetAbsRHS_monotoneOn mesh f xTilde u hp hM hLx hθ hv

/-- Pre-trigger validity of `qetIUT` (`τ^QET`): for all `τ ∈ [0, qetIUT ...)`,
`weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ`. -/
theorem measuredPredictionError_le_delta_of_lt_qetIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) {τ : ℝ}
    (hτ : τ ∈ Ico 0 (qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ := by
  have hact := activeSegExpRHS_lt_sSup_spec mesh (quadratureError_nonneg mesh f xTilde u)
    hp hM hLx hθ hv (qetIUT_eq_qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ ▸ hτ)
  exact (measuredPredictionError_weightedNorm_le_qetAbsRHS mesh hp hM hLx hx hxT hx₀ hθ hv hf
    hfxT_int hfx_int τ hact.1).trans hact.2

/-- Endpoint validity of `qetIUT` (`τ^QET`): whenever `2 * diagRootInducedNorm p M * thetaHat ≤ Δ`,
`weightedNorm p M (measuredPredictionError ... (t₀ + τ)) ≤ Δ` holds on `Icc 0 (qetIUT ...)`. -/
theorem measuredPredictionError_le_delta_of_le_qetIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : 2 * diagRootInducedNorm p M * thetaHat ≤ Δ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ := by
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · have hact := activeSegExpRHS_le_delta_at_sSup mesh (quadratureError mesh f xTilde u)
      (zero_lt_one.trans_le hp) M (diagRootInducedNorm p M) thetaHat vHat
      ((diagRootInducedNorm p M / minRootWeight p M) * Lx) Δ (by linarith)
    exact (measuredPredictionError_weightedNorm_le_qetAbsRHS mesh hp hM hLx hx hxT hx₀ hθ hv hf
      hfxT_int hfx_int _ ((qetIUT_eq_qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ).symm ▸
        hact.1)).trans ((qetIUT_eq_qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ).symm ▸ hact.2)
  · exact measuredPredictionError_le_delta_of_lt_qetIUT mesh hp hM hLx hx hxT hx₀ hθ hv hf
      hfxT_int hfx_int ⟨hτ.1, hlt⟩

/-- Pre-trigger validity of `qetAbsIUT`. -/
theorem measuredPredictionError_le_delta_of_lt_qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f) {τ : ℝ}
    (hτ : τ ∈ Ico 0 (qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ :=
  measuredPredictionError_le_delta_of_lt_qetIUT mesh hp hM hLx hx hxT hx₀ hθ hv hf
    hfxT_int hfx_int (qetIUT_eq_qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ ▸ hτ)

/-- Endpoint validity of `qetAbsIUT` on `Icc 0 (qetAbsIUT ...)`. -/
theorem measuredPredictionError_le_delta_of_le_qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 1 ≤ p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i) {deg : ℕ}
    {nodes : Finset ℝ} {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x xTilde θ u v}
    {Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hx : IsPlantTrajectory f x u v t₀ t_f nodes)
    (hxT : IsPiecewisePolyOnMesh mesh deg xTilde) (hx₀ : xTilde t₀ = measuredState x θ t₀)
    (hθ : IsBoundedSignal p thetaHat θ t₀ t_f) (hv : IsBoundedSignal p vHat v t₀ t_f)
    (hf : IsStateLipschitz p Lx f t₀ t_f)
    (hfxT_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (xTilde τ) (u τ) i) volume t₀ t_f)
    (hfx_int : ∀ i, IntervalIntegrable (fun τ ↦ f τ (x τ) (u τ) i) volume t₀ t_f)
    (hΔ : 2 * diagRootInducedNorm p M * thetaHat ≤ Δ) {τ : ℝ}
    (hτ : τ ∈ Icc 0 (qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ)) :
    weightedNorm p M (measuredPredictionError xTilde x θ (t₀ + τ)) ≤ Δ :=
  measuredPredictionError_le_delta_of_le_qetIUT mesh hp hM hLx hx hxT hx₀ hθ hv hf
    hfxT_int hfx_int hΔ (qetIUT_eq_qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ ▸ hτ)

private lemma weightedNorm_activeSegs_quadrature_le {K n m : ℕ} {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 ≤ M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u etaHat} {σ h τ : ℝ}
    (hτ : 0 ≤ τ) (hqu : IsMeshQuasiUniform mesh σ h)
    (habs : AbsErrorBounded mesh f xTilde u etaHat) :
    weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ),
      quadratureError mesh f xTilde u k i) ≤ (τ / (σ * h) + 1) * weightedNorm p M etaHat := by
  have hqu' := (isMeshQuasiUniform_iff mesh σ h).mp hqu
  have hcoeff : 0 ≤ τ / (σ * h) + 1 :=
    add_nonneg (div_nonneg hτ (mul_pos hqu'.1 hqu'.2.1).le) zero_le_one
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp_rw [Finset.eq_empty_of_isEmpty (mesh.activeSegs (t₀ + τ)), Finset.sum_empty]
    rw [show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl, weightedNorm_zero hp M]
    exact mul_nonneg hcoeff (weightedNorm_nonneg p hM etaHat)
  · have heta : ∀ i : Fin n, 0 ≤ etaHat i := fun i ↦
      (quadratureError_nonneg mesh f xTilde u ⟨0, hK⟩ i).trans (habs ⟨0, hK⟩ i)
    have hmono : weightedNorm p M (fun i ↦ ∑ k ∈ mesh.activeSegs (t₀ + τ),
        quadratureError mesh f xTilde u k i) ≤ weightedNorm p M ((τ / (σ * h) + 1) • etaHat) := by
      refine weightedNorm_mono_abs hp.le hM fun i ↦ ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ quadratureError_nonneg mesh f xTilde u k i),
        Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg hcoeff (heta i))]
      exact ((Finset.sum_le_sum fun k _ ↦ habs k i).trans_eq (by simp [nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right ((add_sub_cancel_left t₀ τ) ▸
          hqu.activeSegs_card_le (le_add_of_nonneg_right hτ)) (heta i))
    rwa [weightedNorm_smul hp hM, abs_of_nonneg hcoeff] at hmono
private lemma min_sub_iut_le_sSup_of_bound {t₀ t_f W R σ h LxM thetaHat vHat Δ : ℝ}
    (hle : t₀ ≤ t_f) (hW : 0 ≤ W) (hR : 0 ≤ R) (hσ : 0 < σ) (hh : 0 < h) (hLxM : 0 ≤ LxM)
    (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat) (hΔ : W + 2 * R * thetaHat ≤ Δ) {F : ℝ → ℝ}
    (hF : ∀ τ ∈ Icc 0 (t_f - t₀), F τ ≤
      ((τ / (σ * h) + 1) * W + R * (2 * thetaHat + τ * vHat)) * Real.exp (LxM * τ)) :
    min (t_f - t₀) ((Δ - W - 2 * R * thetaHat) / (W / (σ * h) + LxM * Δ + R * vHat)) ≤
      sSup {τ | τ ∈ Icc 0 (t_f - t₀) ∧ F τ ≤ Δ} := by
  set D := W / (σ * h) + LxM * Δ + R * vHat
  set τ₀ := min (t_f - t₀) ((Δ - W - 2 * R * thetaHat) / D)
  have hΔ_nn : 0 ≤ Δ := by linarith [mul_nonneg (mul_nonneg zero_le_two hR) hθ]
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg (div_nonneg hW (mul_pos hσ hh).le)
    (mul_nonneg hLxM hΔ_nn)) (mul_nonneg hR hv)
  have hτ₀_nn : 0 ≤ τ₀ := le_min (sub_nonneg.mpr hle) (div_nonneg (by linarith) hD_nn)
  refine le_csSup ⟨t_f - t₀, fun _ hs ↦ hs.1.2⟩ ⟨⟨hτ₀_nn, min_le_left _ _⟩, ?_⟩
  have hpre : (τ₀ / (σ * h) + 1) * W + R * (2 * thetaHat + τ₀ * vHat) ≤ Δ * (1 - LxM * τ₀) := by
    rcases hD_nn.eq_or_lt with hD0 | hDpos
    · rw [show τ₀ = 0 from le_antisymm ((min_le_right _ _).trans_eq (by simp [← hD0])) hτ₀_nn]
      norm_num; linarith
    · have hmul : τ₀ * D ≤ Δ - W - 2 * R * thetaHat := (le_div_iff₀ hDpos).mp (min_le_right _ _)
      rw [show (τ₀ / (σ * h) + 1) * W + R * (2 * thetaHat + τ₀ * vHat) =
        W + 2 * R * thetaHat + τ₀ * (W / (σ * h) + R * vHat) by ring]
      nlinarith [show τ₀ * D = τ₀ * (W / (σ * h) + R * vHat) + τ₀ * LxM * Δ by dsimp [D]; ring]
  have hexp_le : (1 - LxM * τ₀) * Real.exp (LxM * τ₀) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(LxM * τ₀)))
      (Real.exp_pos (LxM * τ₀)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
  exact (hF τ₀ ⟨hτ₀_nn, min_le_left _ _⟩).trans ((mul_le_mul_of_nonneg_right hpre
    (Real.exp_pos _).le).trans (by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hexp_le hΔ_nn).trans_eq (mul_one Δ)))

/-- **Horizon-capped comparison (`th:QET` vs `th:MinIUTRel`):**
`min (t_f - t₀) (minIUTRel ...) ≤ qetIUT ...`. -/
theorem min_sub_minIUTRel_le_qetIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u epsHat wHat}
    {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hqu : IsMeshQuasiUniform mesh σ h)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat ≤ Δ) :
    min (t_f - t₀) (minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ) ≤
      qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ := by
  rw [minIUTRel_apply, qetIUT_eq_qetAbsIUT, qetAbsIUT_apply]
  exact min_sub_iut_le_sSup_of_bound mesh.left_le_right (weightedNorm_nonneg p
    (fun i ↦ (hM i).le) _) (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
    ((isMeshQuasiUniform_iff mesh σ h).mp hqu).1 ((isMeshQuasiUniform_iff mesh σ h).mp hqu).2.1
    (mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
      (minRootWeight_nonneg p fun i ↦ (hM i).le)) hLx) hθ hv hΔ fun τ hτ ↦
    qetAbsRHS_apply mesh f xTilde u p M Lx thetaHat vHat τ ▸ mul_le_mul_of_nonneg_right
      (add_le_add_left (weightedNorm_activeSegs_quadrature_le mesh hp (fun i ↦ (hM i).le) hτ.1
        hqu (hrel.absErrorBounded hw)) _) (Real.exp_pos _).le

/-- **Comparison between `minIUTRel` (`\underline{\tau}_u`) and `qetIUT` (`\tau^\text{QET}`):**
when `minIUTRel ... ≤ t_f - t₀`, `minIUTRel ... ≤ qetIUT ...`. -/
theorem minIUTRel_le_qetIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u epsHat wHat}
    {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hqu : IsMeshQuasiUniform mesh σ h)
    (hrel : RelErrorBounded mesh f xTilde u epsHat)
    (hw : ∀ i : Fin n, relErrorScale mesh xTilde i ≤ wHat i) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M (fun i ↦ (wHat i + 1) * epsHat i) +
      2 * diagRootInducedNorm p M * thetaHat ≤ Δ)
    (hle : minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ ≤ t_f - t₀) :
    minIUTRel p M epsHat wHat σ h Lx thetaHat vHat Δ ≤
      qetIUT mesh f xTilde u p M Lx thetaHat vHat Δ :=
  min_eq_right hle ▸ min_sub_minIUTRel_le_qetIUT mesh hp hM hLx hqu hrel hw hθ hv hΔ

/-- Horizon-capped comparison between `minIUTAbs` and `qetAbsIUT`. -/
theorem min_sub_minIUTAbs_le_qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ}
    (mesh : Mesh K t₀ t_f) {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u etaHat}
    {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hqu : IsMeshQuasiUniform mesh σ h)
    (habs : AbsErrorBounded mesh f xTilde u etaHat) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat ≤ Δ) :
    min (t_f - t₀) (minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ) ≤
      qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ := by
  rw [minIUTAbs_apply, qetAbsIUT_apply]
  exact min_sub_iut_le_sSup_of_bound mesh.left_le_right (weightedNorm_nonneg p
    (fun i ↦ (hM i).le) _) (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
    ((isMeshQuasiUniform_iff mesh σ h).mp hqu).1 ((isMeshQuasiUniform_iff mesh σ h).mp hqu).2.1
    (mul_nonneg (div_nonneg (diagRootInducedNorm_nonneg p fun i ↦ (hM i).le)
      (minRootWeight_nonneg p fun i ↦ (hM i).le)) hLx) hθ hv hΔ fun τ hτ ↦
    qetAbsRHS_apply mesh f xTilde u p M Lx thetaHat vHat τ ▸ mul_le_mul_of_nonneg_right
      (add_le_add_left (weightedNorm_activeSegs_quadrature_le mesh hp (fun i ↦ (hM i).le) hτ.1
        hqu habs) _) (Real.exp_pos _).le

/-- Comparison between `minIUTAbs` and `qetAbsIUT` when `minIUTAbs ... ≤ t_f - t₀`. -/
theorem minIUTAbs_le_qetAbsIUT {K n m : ℕ} [NeZero n] {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    {p : ℝ} (hp : 0 < p) {M : Fin n → ℝ} (hM : ∀ i, 0 < M i)
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde u etaHat}
    {σ h Lx thetaHat vHat Δ : ℝ} (hLx : 0 ≤ Lx) (hqu : IsMeshQuasiUniform mesh σ h)
    (habs : AbsErrorBounded mesh f xTilde u etaHat) (hθ : 0 ≤ thetaHat) (hv : 0 ≤ vHat)
    (hΔ : weightedNorm p M etaHat + 2 * diagRootInducedNorm p M * thetaHat ≤ Δ)
    (hle : minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ ≤ t_f - t₀) :
    minIUTAbs p M etaHat σ h Lx thetaHat vHat Δ ≤
      qetAbsIUT mesh f xTilde u p M Lx thetaHat vHat Δ :=
  min_eq_right hle ▸ min_sub_minIUTAbs_le_qetAbsIUT mesh hp hM hLx hqu habs hθ hv hΔ

end QuadratureErrorTriggering


end Papers.arxiv_2105_13799
