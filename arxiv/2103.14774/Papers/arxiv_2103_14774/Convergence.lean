module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, and
   C. Yalçın Kaya, "A Generalized Multivariable Newton Method", arXiv:2103.14774 (v1),
   https://arxiv.org/abs/2103.14774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14774.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convergence of the Multivariate Generalized Newton Method

Local quadratic convergence of the multivariable generalized Newton iteration
`x^{k+1} = s⁻¹(s(x^k) - J_s(x^k) [J_f(x^k)]⁻¹ f(x^k))` on `EuclideanSpace ℝ (Fin n)`, developed by
conjugating the iteration via `y^k = s(x^k)` to the classical multivariable Newton iteration for the
composite system `F := f ∘ s⁻¹`.

## Main declarations

- **Classical Newton step and sequence**:
  `newtonStep`, `newtonStep_eq_genNewtonStep_id`, `newtonSeq`, `newtonSeq_eq_fixedPointSeq`.
- **Conjugacy between generalized and classical Newton iterations**:
  `newtonStep_comp_localInv_eq`, `s_genNewtonStep_eq_newtonStep`,
  `s_genNewtonSeq_eq_newtonSeq`, `s_genNewtonSeq_eq_newtonSeq_of_mem_image`.
- **Local quadratic convergence of the classical multivariable Newton method**:
  `exists_ball_quadConv_newtonSeq`.
- **Local quadratic convergence of the transformed Newton sequence**:
  `transformedEta`, `quadConv_transformed_of_bounds`, `exists_quadConv_transformed`.
- **Local quadratic convergence of the generalized multivariable Newton method**:
  `gen_convergence_of_bounds`, `exists_ball_quadConv_genNewtonSeq`.

## Source correspondence

Anchored to `gnewton.tex` (`arXiv:2103.14774v1`, Section 3):
- `\label{eq_D}`: `newtonStep`, `newtonStep_eq_genNewtonStep_id`, `newtonSeq`,
  `newtonSeq_eq_fixedPointSeq`.
- `\label{lem:transformation}` & `\label{lem:composite}`: `newtonStep_comp_localInv_eq`,
  `s_genNewtonStep_eq_newtonStep`, `s_genNewtonSeq_eq_newtonSeq`,
  `s_genNewtonSeq_eq_newtonSeq_of_mem_image`.
- `\label{thm:quadconv}`: `exists_ball_quadConv_newtonSeq`.
- `\label{lem:QC}`: `transformedEta`, `quadConv_transformed_of_bounds`,
  `exists_quadConv_transformed`.
- `\label{thm:gen_convergence}`: `gen_convergence_of_bounds`, `exists_ball_quadConv_genNewtonSeq`.

## Formalization Notes

1. **Domain and convexity in `\label{lem:QC}`** (`arXiv:2103.14774v1`, Section 3, line 432): the
   statement writes `D := D_1` when applying `\label{thm:quadconv}` to `F := f ∘ s⁻¹` at
   `s(x^*)`, whereas `s(x^*)` need not lie in `D_1` and `D_2 = s(D_1)` need not be convex; the
   proof on line 453 selects an open ball `B(s(x^*), δ) ⊆ D_2`, which provides the open convex
   domain used in `quadConv_transformed_of_bounds` (see `counterexample_lem32_domain_and_convexity`
   in `Counterexamples.lean`).
2. **Local initialization in `\label{thm:gen_convergence}`** (`arXiv:2103.14774v1`, Section 3,
   lines 493–495): `\label{thm:gen_convergence}` leaves implicit that `x^0` is restricted to a
   neighborhood `B(x^*, δ) ⊆ D_1` so that `y^0 = s(x^0)` lies in the quadratic-convergence ball
   `B(s(x^*), ε)` from `\label{lem:QC}` (see `counterexample_thm32_needs_local_init` in
   `Counterexamples.lean`).
3. **Squared lower bi-Lipschitz factor in `\label{thm:gen_convergence}`** (`arXiv:2103.14774v1`,
   Section 3, line 525): bounding `‖s(x^k) - s(x^*)‖²` via `L_1 ‖s(x^k) - s(x^*)‖ ≤ ‖x^k - x^*‖`
   divides by `L_1²` rather than `L_1`, giving `(L_0 η) / L_1²` in `gen_convergence_of_bounds`
   (see `counterexample_thm32_missing_sq_L1` in `Counterexamples.lean`).
-/

public section

namespace Papers.arxiv_2103_14774

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff Matrix Matrix.Norms.L2Operator

/-! ### 1. Classical Multivariable Newton Step and Sequence -/

section ClassicalNewtonDefs
variable {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

/-- Single step `x - [J_F(x)]⁻¹ F(x)` of the classical multivariable Newton method on `ℝⁿ`. -/
noncomputable def newtonStep (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x)⁻¹ (F x)
theorem newtonStep_def : newtonStep F =
    fun x ↦ x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x)⁻¹ (F x) := by rfl
@[simp, grind =] theorem newtonStep_apply (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep F x = x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x)⁻¹ (F x) := by rfl

/-- The classical Newton step coincides with `genNewtonStep` for `s = id` and `D = Set.univ`. -/
theorem newtonStep_eq_genNewtonStep_id (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep F x = genNewtonStep F id Set.univ x := by
  rw [newtonStep_apply, genNewtonStep_id]

/-- Sequence `(x^k)_{k ∈ ℕ}` generated by `x^{k+1} = newtonStep F x^k` starting from `x₀`. -/
noncomputable def newtonSeq (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => newtonStep F (newtonSeq x₀ k)
@[simp, grind =] theorem newtonSeq_zero (x₀ : EuclideanSpace ℝ (Fin n)) :
    newtonSeq F x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem newtonSeq_succ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonSeq F x₀ (k + 1) = newtonStep F (newtonSeq F x₀ k) := by rfl
theorem newtonSeq_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    newtonSeq F x₀ = fun k ↦ (newtonStep F)^[k] x₀ := by
  funext k; induction k with
  | zero => simp only [newtonSeq_zero, Function.iterate_zero_apply]
  | succ k ih => simp only [newtonSeq_succ, ih, Function.iterate_succ_apply']

/-- `newtonSeq F x₀` is the fixed-point iteration `fixedPointSeq (newtonStep F) x₀`. -/
theorem newtonSeq_eq_fixedPointSeq (x₀ : EuclideanSpace ℝ (Fin n)) :
    newtonSeq F x₀ = fixedPointSeq (newtonStep F) x₀ := by
  rw [newtonSeq_def, fixedPointSeq_def]

end ClassicalNewtonDefs

/-! ### 2. Conjugacy Between Generalized and Classical Newton Iterations -/

section TransformationLemma
variable {n : ℕ} {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ : ℝ}

/-- At any `x ∈ B(xStar, r)`, the classical Newton step for `f ∘ s⁻¹` at `s x` equals the inner
update `s x - J_s(x) [J_f(x)]⁻¹ f(x)` of the generalized Newton step. -/
theorem newtonStep_comp_localInv_eq (h0 : AssumptionH0 f xStar r)
    (h1 : AssumptionH1 f xStar r γ₁) (h2 : AssumptionH2 s xStar r γ₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball xStar r) :
    newtonStep (f ∘ localInv s (Metric.ball xStar r)) (s x) =
      s x - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix s x * (jacobianMatrix f x)⁻¹) (f x) := by
  obtain ⟨_, _, hfC1⟩ := (assumptionH0_iff f xStar r).mp h0
  obtain ⟨_, hJf⟩ := (assumptionH1_iff f xStar r γ₁).mp h1
  obtain ⟨_, hsHomeo, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s (Metric.ball xStar r) _).mp hsHomeo
  rw [newtonStep_apply,
    jacobianMatrix_comp_localInv_inv Metric.isOpen_ball hsHomeo hfC1 hx (hJf x hx).1,
    Function.comp_apply, localInv_apply_image hbij.injOn hx]

/-- Stepwise conjugacy: whenever `x ∈ B(xStar, r)` and the inner update
`s x - J_s(x) [J_f(x)]⁻¹ f(x)` belongs to `s '' B(xStar, r)`, the generalized Newton step stays in
`B(xStar, r)` and `s` maps it to the classical Newton step for `f ∘ s⁻¹` at `s x`. -/
theorem s_genNewtonStep_eq_newtonStep (h0 : AssumptionH0 f xStar r)
    (h1 : AssumptionH1 f xStar r γ₁) (h2 : AssumptionH2 s xStar r γ₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball xStar r)
    (hmem : s x - Matrix.toEuclideanCLM (𝕜 := ℝ)
      (jacobianMatrix s x * (jacobianMatrix f x)⁻¹) (f x) ∈ s '' Metric.ball xStar r) :
    genNewtonStep f s (Metric.ball xStar r) x ∈ Metric.ball xStar r ∧
      s (genNewtonStep f s (Metric.ball xStar r) x) =
        newtonStep (f ∘ localInv s (Metric.ball xStar r)) (s x) := by
  refine ⟨by rw [genNewtonStep_apply]; exact localInv_mem hmem, ?_⟩
  rw [genNewtonStep_apply, apply_localInv hmem, newtonStep_comp_localInv_eq h0 h1 h2 hx]

/-- Sequence conjugacy from inner-step range membership: if `x₀ ∈ B(xStar, r)` and each inner
update along `genNewtonSeq` belongs to `s '' B(xStar, r)`, then `s (x^k)` equals the classical
Newton sequence `newtonSeq (f ∘ s⁻¹) (s x₀) k` and `x^k = s⁻¹(y^k)` for all `k`. -/
theorem s_genNewtonSeq_eq_newtonSeq (h0 : AssumptionH0 f xStar r)
    (h1 : AssumptionH1 f xStar r γ₁) (h2 : AssumptionH2 s xStar r γ₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball xStar r)
    (hstep : ∀ k, s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) -
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (jacobianMatrix s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) *
          (jacobianMatrix f (genNewtonSeq f s (Metric.ball xStar r) x₀ k))⁻¹)
        (f (genNewtonSeq f s (Metric.ball xStar r) x₀ k)) ∈ s '' Metric.ball xStar r) :
    ∀ k, genNewtonSeq f s (Metric.ball xStar r) x₀ k ∈ Metric.ball xStar r ∧
      s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) =
        newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k ∧
      genNewtonSeq f s (Metric.ball xStar r) x₀ k =
        localInv s (Metric.ball xStar r)
          (newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k) := by
  obtain ⟨_, hsHomeo, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s (Metric.ball xStar r) _).mp hsHomeo
  intro k; induction k with
  | zero =>
    simp only [genNewtonSeq_zero, newtonSeq_zero]
    exact ⟨hx₀, trivial, (localInv_apply_image hbij.injOn hx₀).symm⟩
  | succ k ih =>
    obtain ⟨hxk_mem, hsxk, _⟩ := ih
    obtain ⟨hx_next, hs_next⟩ := s_genNewtonStep_eq_newtonStep h0 h1 h2 hxk_mem (hstep k)
    simp only [genNewtonSeq_succ, newtonSeq_succ]
    refine ⟨hx_next, hs_next.trans (congrArg _ hsxk), ?_⟩
    rw [← hsxk, ← hs_next, localInv_apply_image hbij.injOn hx_next]

/-- Sequence conjugacy from transformed-sequence membership: if `x₀ ∈ B(xStar, r)` and every iterate
`newtonSeq (f ∘ s⁻¹) (s x₀) k` lies in `s '' B(xStar, r)`, then `genNewtonSeq` stays in
`B(xStar, r)` and satisfies `s (x^k) = y^k` and `x^k = s⁻¹(y^k)` for all `k`. -/
theorem s_genNewtonSeq_eq_newtonSeq_of_mem_image (h0 : AssumptionH0 f xStar r)
    (h1 : AssumptionH1 f xStar r γ₁) (h2 : AssumptionH2 s xStar r γ₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball xStar r)
    (hy : ∀ k, newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k ∈
      s '' Metric.ball xStar r) :
    ∀ k, genNewtonSeq f s (Metric.ball xStar r) x₀ k ∈ Metric.ball xStar r ∧
      s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) =
        newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k ∧
      genNewtonSeq f s (Metric.ball xStar r) x₀ k =
        localInv s (Metric.ball xStar r)
          (newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k) := by
  obtain ⟨_, hsHomeo, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s (Metric.ball xStar r) _).mp hsHomeo
  intro k; induction k with
  | zero =>
    simp only [genNewtonSeq_zero, newtonSeq_zero]
    exact ⟨hx₀, trivial, (localInv_apply_image hbij.injOn hx₀).symm⟩
  | succ k ih =>
    obtain ⟨hxk_mem, hsxk, _⟩ := ih
    have hmem : s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (jacobianMatrix s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) *
            (jacobianMatrix f (genNewtonSeq f s (Metric.ball xStar r) x₀ k))⁻¹)
          (f (genNewtonSeq f s (Metric.ball xStar r) x₀ k)) ∈ s '' Metric.ball xStar r := by
      rw [← newtonStep_comp_localInv_eq h0 h1 h2 hxk_mem, hsxk, ← newtonSeq_succ]; exact hy (k + 1)
    obtain ⟨hx_next, hs_next⟩ := s_genNewtonStep_eq_newtonStep h0 h1 h2 hxk_mem hmem
    simp only [genNewtonSeq_succ, newtonSeq_succ]
    refine ⟨hx_next, hs_next.trans (congrArg _ hsxk), ?_⟩
    rw [← hsxk, ← hs_next, localInv_apply_image hbij.injOn hx_next]

end TransformationLemma

/-! ### 3. Local Quadratic Convergence of the Classical Multivariable Newton Method -/

section ClassicalNewtonConvergence

private lemma isUnit_and_norm_inv_le_of_mul_sub_le {n : ℕ}
    {A₀ A : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hA₀ : IsUnit A₀) (hinv_le : ‖A₀⁻¹‖ ≤ β) (hpert : ‖A₀⁻¹ * (A₀ - A)‖ ≤ 1 / 2) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ 2 * β := by
  let U : Matrix (Fin n) (Fin n) ℝ := A₀⁻¹ * (A₀ - A)
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hU_lt : ‖e U‖ < 1 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; linarith
  let uMat : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    Units.map e.symm.toMulEquiv.toMonoidHom (Units.oneSub (e U) hU_lt)
  have h1U : IsUnit (1 - U) := ⟨uMat, by
    change e.symm (1 - e U) = 1 - U; rw [← map_one e, ← map_sub e, e.symm_apply_apply]⟩
  have hd₀ : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀
  have hd1U : IsUnit (1 - U).det := (Matrix.isUnit_iff_isUnit_det (1 - U)).mp h1U
  have h1U_eq : 1 - U = A₀⁻¹ * A := by
    calc 1 - U = A₀⁻¹ * A₀ - A₀⁻¹ * (A₀ - A) := by rw [Matrix.nonsing_inv_mul A₀ hd₀]
      _ = A₀⁻¹ * A := by rw [← Matrix.mul_sub, sub_sub_cancel]
  have hA_eq : A = A₀ * (1 - U) := by
    rw [h1U_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A₀ hd₀, Matrix.one_mul]
  let B : Matrix (Fin n) (Fin n) ℝ := (1 - U)⁻¹
  have hB_id : B = 1 + U * B := by
    have hmul : (1 - U) * B = 1 := Matrix.mul_nonsing_inv (1 - U) hd1U
    calc B = 1 + (B - (1 - U) * B) := by rw [hmul]; abel
      _ = 1 + U * B := by rw [Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
  have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hUB_le : ‖U * B‖ ≤ (1 / 2) * ‖B‖ :=
    (norm_mul_le U B).trans (mul_le_mul_of_nonneg_right hpert (norm_nonneg B))
  have hB_le : ‖B‖ ≤ 2 := by
    have htri : ‖B‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖U * B‖ := by
      conv_lhs => rw [hB_id]
      exact norm_add_le 1 (U * B)
    linarith
  have hA_inv : A⁻¹ = B * A₀⁻¹ := Matrix.inv_eq_right_inv (by
    calc A * (B * A₀⁻¹) = A₀ * ((1 - U) * B) * A₀⁻¹ := by
          conv_lhs => rw [hA_eq]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv (1 - U) hd1U, Matrix.mul_one, Matrix.mul_nonsing_inv A₀ hd₀])
  refine ⟨hA_eq ▸ hA₀.mul h1U, ?_⟩
  rw [hA_inv]
  exact (norm_mul_le B A₀⁻¹).trans (mul_le_mul hB_le hinv_le (norm_nonneg _) zero_le_two)

private lemma norm_jacobian_sub_apply_le_half_lip {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {xTilde x : EuclideanSpace ℝ (Fin n)} {δ γ : ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hFC1 : IsC1On F D) (hδ : 0 < δ)
    (hball : Metric.ball xTilde δ ⊆ D)
    (hLip : IsLipschitzOn γ (jacobianMatrix F) (Metric.ball xTilde δ))
    (hx : x ∈ Metric.ball xTilde δ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x) (x - xTilde) - (F x - F xTilde)‖ ≤
      (γ / 2) * ‖x - xTilde‖ ^ 2 := by
  obtain ⟨hγ, hLip_bd⟩ := (isLipschitzOn_iff γ (jacobianMatrix F) _).mp hLip
  have hdF : DifferentiableOn ℝ F D := ((isC1On_iff_continuousOn_jacobianMatrix hD_open).mp hFC1).1
  let Jx := Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x)
  let v := Jx (x - xTilde) - (F x - F xTilde)
  by_cases hv0 : ‖v‖ = 0
  · change ‖v‖ ≤ (γ / 2) * ‖x - xTilde‖ ^ 2; rw [hv0]; positivity
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  let w : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹ : ℝ) • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv0]
  have hwv : ⟪w, v⟫_ℝ = ‖v‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hv0]
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xTilde + t • (x - xTilde)
  have hxTilde_ball : xTilde ∈ Metric.ball xTilde δ := Metric.mem_ball_self hδ
  have hx_dist : ‖x - xTilde‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
  have hc_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ Metric.ball xTilde δ ∧ c t ∈ D := fun t ht ↦ by
    have hct_ball : c t ∈ Metric.ball xTilde δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : c t - xTilde = t • (x - xTilde) := add_sub_cancel_left xTilde _
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by rwa [one_mul])
    have hct_conv : c t = (1 - t) • xTilde + t • x := by
      change xTilde + t • (x - xTilde) = (1 - t) • xTilde + t • x
      rw [sub_smul, one_smul, smul_sub]; abel
    exact ⟨hct_ball, hct_conv ▸ hD_conv (hball hxTilde_ball) (hball hx)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
  let ψ : ℝ → ℝ := fun t ↦ ⟪w, t • Jx (x - xTilde) - (F (c t) - F xTilde)⟫_ℝ
  let Θ : ℝ → ℝ := fun t ↦ γ * ‖x - xTilde‖ ^ 2 * (t - t ^ 2 / 2)
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      ⟪w, Jx (x - xTilde) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F (c t)) (x - xTilde)⟫_ℝ t := by
    intro t ht
    have hd_ct : DifferentiableAt ℝ F (c t) :=
      hdF.differentiableAt (hD_open.mem_nhds (hc_mem t ht).2)
    have hc_deriv : HasDerivAt c (x - xTilde) t := by
      change HasDerivAt (fun s ↦ xTilde + s • (x - xTilde)) (x - xTilde) t
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - xTilde)).const_add xTilde
    have hFc_deriv : HasDerivAt (fun s ↦ F (c s))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F (c t)) (x - xTilde)) t := by
      have hf := hd_ct.hasFDerivAt.comp_hasDerivAt t hc_deriv
      rwa [← toEuclideanCLM_jacobianMatrix hd_ct] at hf
    have hlin_deriv : HasDerivAt (fun s : ℝ ↦ s • Jx (x - xTilde)) (Jx (x - xTilde)) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (Jx (x - xTilde))
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const t w).inner ℝ (hlin_deriv.fun_sub (hFc_deriv.sub_const (F xTilde)))
  have hΘ_deriv : ∀ t : ℝ, HasDerivAt Θ (γ * ‖x - xTilde‖ ^ 2 * (1 - t)) t := fun t ↦
    ((hasDerivAt_id' t).fun_sub
      (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by norm_num))).const_mul _
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪w, Jx (x - xTilde) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F (c t)) (x - xTilde)⟫_ℝ ≤
        γ * ‖x - xTilde‖ ^ 2 * (1 - t) := fun t ht ↦ by
    let Δ := Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x - jacobianMatrix F (c t))
    have hΔ_eq : Jx (x - xTilde) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F (c t)) (x - xTilde) = Δ (x - xTilde) := by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x) (x - xTilde) - _ = _
      rw [← sub_apply, ← map_sub]
    have hx_sub_ct : x - c t = (1 - t) • (x - xTilde) := by
      change x - (xTilde + t • (x - xTilde)) = (1 - t) • (x - xTilde)
      rw [sub_smul, one_smul]; abel
    have hnorm_x_ct : ‖x - c t‖ = (1 - t) * ‖x - xTilde‖ := by
      rw [hx_sub_ct, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hΔ_eq]
    calc ⟪w, Δ (x - xTilde)⟫_ℝ ≤ ‖w‖ * ‖Δ (x - xTilde)‖ :=
          (Real.le_norm_self _).trans (norm_inner_le_norm w _)
      _ ≤ 1 * (‖Δ‖ * ‖x - xTilde‖) := by
          rw [hw_norm]; exact mul_le_mul_of_nonneg_left (Δ.le_opNorm _) zero_le_one
      _ = ‖jacobianMatrix F x - jacobianMatrix F (c t)‖ * ‖x - xTilde‖ := by
          rw [one_mul, Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (γ * ‖x - c t‖) * ‖x - xTilde‖ :=
          mul_le_mul_of_nonneg_right (hLip_bd x hx (c t) (hc_mem t ht).1) (norm_nonneg _)
      _ = γ * ‖x - xTilde‖ ^ 2 * (1 - t) := by rw [hnorm_x_ct]; ring
  let Φ : ℝ → ℝ := fun t ↦ Θ t - ψ t
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := fun t ht ↦
    ((hΘ_deriv t).fun_sub (hψ_deriv t ht)).continuousAt.continuousWithinAt
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ γ * ‖x - xTilde‖ ^ 2 * (1 - t) -
        ⟪w, Jx (x - xTilde) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F (c t)) (x - xTilde)⟫_ℝ)
      (convex_Icc 0 1) hΦ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact ((hΘ_deriv t).fun_sub (hψ_deriv t ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt
    · rw [interior_Icc] at ht; exact sub_nonneg.mpr (hderiv_le t ⟨ht.1.le, ht.2.le⟩)
  have h01 : Θ 0 - ψ 0 ≤ Θ 1 - ψ 1 :=
    hΦ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hψ0 : ψ 0 = 0 := by
    change ⟪w, (0 : ℝ) • Jx (x - xTilde) -
      (F (xTilde + (0 : ℝ) • (x - xTilde)) - F xTilde)⟫_ℝ = 0
    rw [zero_smul, zero_smul, add_zero, sub_self, sub_zero, inner_zero_right]
  have hψ1 : ψ 1 = ‖v‖ := by
    change ⟪w, (1 : ℝ) • Jx (x - xTilde) -
      (F (xTilde + (1 : ℝ) • (x - xTilde)) - F xTilde)⟫_ℝ = ‖v‖
    rw [one_smul, one_smul, add_sub_cancel]; exact hwv
  have hΘ0 : Θ 0 = 0 := by change γ * ‖x - xTilde‖ ^ 2 * (0 - 0 ^ 2 / 2) = 0; ring
  have hΘ1 : Θ 1 = (γ / 2) * ‖x - xTilde‖ ^ 2 := by
    change γ * ‖x - xTilde‖ ^ 2 * (1 - 1 ^ 2 / 2) = (γ / 2) * ‖x - xTilde‖ ^ 2; ring
  rw [hΘ0, hψ0, sub_zero, hΘ1, hψ1, sub_nonneg] at h01
  exact h01

/-- Local well-definedness and quadratic convergence of the classical multivariable Newton method:
under open convex regularity `F ∈ C¹(D)`, `F xTilde = 0`, `B(xTilde, δ) ⊆ D`, invertibility of
`J_F(xTilde)` with `‖[J_F(xTilde)]⁻¹‖ ≤ β`, and `J_F ∈ Lip_γ(B(xTilde, δ))`, there exists
`ε > 0` (`ε ≤ δ`) such that for every `x₀ ∈ B(xTilde, ε)`, `newtonSeq F x₀` stays in
`B(xTilde, ε)` with nonsingular Jacobians, converges to `xTilde`, and satisfies
`‖x^{k+1} - xTilde‖ ≤ β * γ * ‖x^k - xTilde‖²` for all `k`. -/
theorem exists_ball_quadConv_newtonSeq {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {xTilde : EuclideanSpace ℝ (Fin n)} {δ β γ : ℝ}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D) (hFC1 : IsC1On F D)
    (hFx : F xTilde = 0) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ)
    (hball : Metric.ball xTilde δ ⊆ D) (hunit : IsUnit (jacobianMatrix F xTilde))
    (hinv_le : ‖(jacobianMatrix F xTilde)⁻¹‖ ≤ β)
    (hLip : IsLipschitzOn γ (jacobianMatrix F) (Metric.ball xTilde δ)) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ x₀ ∈ Metric.ball xTilde ε,
      (∀ k, newtonSeq F x₀ k ∈ Metric.ball xTilde ε ∧
        IsUnit (jacobianMatrix F (newtonSeq F x₀ k))) ∧
      (∀ k, ‖newtonSeq F x₀ (k + 1) - xTilde‖ ≤
        β * γ * ‖newtonSeq F x₀ k - xTilde‖ ^ 2) ∧
      Filter.Tendsto (newtonSeq F x₀) Filter.atTop (𝓝 xTilde) := by
  let ε : ℝ := min δ (1 / (2 * β * γ))
  have hβγ : 0 < β * γ := mul_pos hβ hγ
  have hε : 0 < ε := lt_min hδ (div_pos one_pos (mul_pos (mul_pos zero_lt_two hβ) hγ))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε_bound : ε ≤ 1 / (2 * β * γ) := min_le_right _ _
  have hxTilde_δ : xTilde ∈ Metric.ball xTilde δ := Metric.mem_ball_self hδ
  obtain ⟨_, hLip_bd⟩ := (isLipschitzOn_iff γ (jacobianMatrix F) _).mp hLip
  have hstep_prop : ∀ x ∈ Metric.ball xTilde ε, IsUnit (jacobianMatrix F x) ∧
      ‖newtonStep F x - xTilde‖ ≤ β * γ * ‖x - xTilde‖ ^ 2 ∧
      ‖newtonStep F x - xTilde‖ ≤ (1 / 2) * ‖x - xTilde‖ ∧
      newtonStep F x ∈ Metric.ball xTilde ε := by
    intro x hx
    have hx_δ : x ∈ Metric.ball xTilde δ := Metric.ball_subset_ball hεδ hx
    have hx_dist : ‖x - xTilde‖ < ε := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
    let A₀ := jacobianMatrix F xTilde; let A := jacobianMatrix F x
    have hpert : ‖A₀⁻¹ * (A₀ - A)‖ ≤ 1 / 2 := by
      calc ‖A₀⁻¹ * (A₀ - A)‖ ≤ ‖A₀⁻¹‖ * ‖A₀ - A‖ := norm_mul_le _ _
        _ ≤ β * (γ * ‖xTilde - x‖) :=
            mul_le_mul hinv_le (hLip_bd xTilde hxTilde_δ x hx_δ) (norm_nonneg _) hβ.le
        _ = (β * γ) * ‖x - xTilde‖ := by rw [norm_sub_rev]; ring
        _ ≤ (β * γ) * (1 / (2 * β * γ)) :=
            mul_le_mul_of_nonneg_left (hx_dist.le.trans hε_bound) hβγ.le
        _ = 1 / 2 := by field_simp [hβ.ne', hγ.ne']
    obtain ⟨hA_unit, hA_inv_le⟩ := isUnit_and_norm_inv_le_of_mul_sub_le hunit hinv_le hpert
    have hdA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    have hstep_eq : newtonStep F x - xTilde = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - xTilde) - (F x - F xTilde)) := by
      have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - xTilde)) = x - xTilde := by
        change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A⁻¹) *
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)) (x - xTilde) = x - xTilde
        rw [← map_mul, Matrix.nonsing_inv_mul A hdA, map_one, one_apply_eq_self]
      rw [newtonStep_apply, map_sub, hid, hFx, sub_zero]; abel
    have hrem := norm_jacobian_sub_apply_le_half_lip hD_open hD_conv hFC1 hδ hball hLip hx_δ
    have hquad : ‖newtonStep F x - xTilde‖ ≤ β * γ * ‖x - xTilde‖ ^ 2 := by
      rw [hstep_eq]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - xTilde) - (F x - F xTilde))‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - xTilde) - (F x - F xTilde)‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).le_opNorm _
        _ = ‖A⁻¹‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - xTilde) - (F x - F xTilde)‖ := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (2 * β) * ((γ / 2) * ‖x - xTilde‖ ^ 2) :=
            mul_le_mul hA_inv_le hrem (norm_nonneg _) (by positivity)
        _ = β * γ * ‖x - xTilde‖ ^ 2 := by ring
    have hhalf : ‖newtonStep F x - xTilde‖ ≤ (1 / 2) * ‖x - xTilde‖ := by
      calc ‖newtonStep F x - xTilde‖ ≤ ((β * γ) * ‖x - xTilde‖) * ‖x - xTilde‖ := by
            linarith [hquad, show β * γ * ‖x - xTilde‖ ^ 2 = ((β * γ) * ‖x - xTilde‖) * ‖x - xTilde‖
              by ring]
        _ ≤ ((β * γ) * (1 / (2 * β * γ))) * ‖x - xTilde‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hx_dist.le.trans hε_bound) hβγ.le) (norm_nonneg _)
        _ = (1 / 2) * ‖x - xTilde‖ := by field_simp [hβ.ne', hγ.ne']
    exact ⟨hA_unit, hquad, hhalf, by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_nonneg (x - xTilde)]⟩
  refine ⟨ε, hε, hεδ, fun x₀ hx₀ ↦ ?_⟩
  have hmem_all : ∀ k, newtonSeq F x₀ k ∈ Metric.ball xTilde ε := fun k ↦ by
    induction k with
    | zero => simpa only [newtonSeq_zero] using hx₀
    | succ k ih => simpa only [newtonSeq_succ] using (hstep_prop _ ih).2.2.2
  have hpow : ∀ k, ‖newtonSeq F x₀ k - xTilde‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - xTilde‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [newtonSeq_succ]
      calc ‖newtonStep F (newtonSeq F x₀ k) - xTilde‖
          ≤ (1 / 2) * ‖newtonSeq F x₀ k - xTilde‖ := (hstep_prop _ (hmem_all k)).2.2.1
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖x₀ - xTilde‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x₀ - xTilde‖ := by ring
  have htend : Filter.Tendsto (newtonSeq F x₀) Filter.atTop (𝓝 xTilde) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
          ‖x₀ - xTilde‖)
  exact ⟨fun k ↦ ⟨hmem_all k, (hstep_prop _ (hmem_all k)).1⟩,
    fun k ↦ by simpa only [newtonSeq_succ] using (hstep_prop _ (hmem_all k)).2.1, htend⟩

end ClassicalNewtonConvergence

/-! ### 4. Local Quadratic Convergence of the Transformed Newton Sequence -/

section TransformedNewtonConvergence

/-- Explicit quadratic-convergence constant `η := γ₁ * γ₂ * L₀ * (M₁ * β₂ / L₁ + M₂ * β₁)` for
the classical Newton iteration applied to `f ∘ s⁻¹`. -/
noncomputable def transformedEta (γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ : ℝ) : ℝ :=
  γ₁ * γ₂ * L₀ * (M₁ * β₂ / L₁ + M₂ * β₁)
theorem transformedEta_def (γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ : ℝ) :
    transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ = γ₁ * γ₂ * L₀ * (M₁ * β₂ / L₁ + M₂ * β₁) := by rfl

/-- Given `GenNewtonAssumptions`, uniform positive bounds `M₁, M₂` on `‖J_f‖` and `‖(J_s)⁻¹‖`
over `B(xStar, r)`, and bi-Lipschitz constants `L₁, L₀ > 0` for `s⁻¹` on a ball
`B(s xStar, ε_b) ⊆ s '' B(xStar, r)`, the composite map `F := f ∘ s⁻¹` satisfies all hypotheses of
classical Newton quadratic convergence on `B(s xStar, ε_b)` with `β = γ₁ * γ₂` and
`γ = L₀ * (M₁ * β₂ / L₁ + M₂ * β₁)`, yielding a ball `B(s xStar, ε)` (`ε ≤ ε_b`) of quadratic
convergence with constant `transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁`. -/
theorem quadConv_transformed_of_bounds {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ M₁ M₂ ε_b L₀ L₁ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM_bd : ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧ ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂)
    (hε_b : 0 < ε_b) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hsub : Metric.ball (s xStar) ε_b ⊆ s '' Metric.ball xStar r)
    (hbilip : ∀ z ∈ Metric.ball (s xStar) ε_b, ∀ z' ∈ Metric.ball (s xStar) ε_b,
      L₁ * ‖z - z'‖ ≤
          ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ∧
        ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ≤
          L₀ * ‖z - z'‖) :
    let F := f ∘ localInv s (Metric.ball xStar r)
    IsC1On F (Metric.ball (s xStar) ε_b) ∧ F (s xStar) = 0 ∧
      IsUnit (jacobianMatrix F (s xStar)) ∧ ‖(jacobianMatrix F (s xStar))⁻¹‖ ≤ γ₁ * γ₂ ∧
      IsLipschitzOn (L₀ * (M₁ * β₂ / L₁ + M₂ * β₁))
        (jacobianMatrix F) (Metric.ball (s xStar) ε_b) ∧
      ∃ ε > 0, ε ≤ ε_b ∧ ∀ y₀ ∈ Metric.ball (s xStar) ε,
        (∀ k, newtonSeq F y₀ k ∈ Metric.ball (s xStar) ε ∧
          IsUnit (jacobianMatrix F (newtonSeq F y₀ k))) ∧
        (∀ k, ‖newtonSeq F y₀ (k + 1) - s xStar‖ ≤
          transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ * ‖newtonSeq F y₀ k - s xStar‖ ^ 2) ∧
        Filter.Tendsto (newtonSeq F y₀) Filter.atTop (𝓝 (s xStar)) := by
  obtain ⟨h0, h1, h2, h3⟩ := (genNewtonAssumptions_iff f s xStar r γ₁ γ₂ β₁ β₂).mp h
  obtain ⟨hr, hfxStar, hfC1⟩ := (assumptionH0_iff f xStar r).mp h0
  obtain ⟨hγ₁, hJf⟩ := (assumptionH1_iff f xStar r γ₁).mp h1
  obtain ⟨hγ₂, hsHomeo, hJs_bd⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hLip₁, hLip₂⟩ := (assumptionH3_iff f s xStar r β₁ β₂).mp h3
  obtain ⟨hβ₁, hJf_lip⟩ := (isLipschitzOn_iff β₁ (jacobianMatrix f) _).mp hLip₁
  obtain ⟨hβ₂, hsInv_lip⟩ :=
    (isLipschitzOn_iff β₂ (jacobianMatrix (localInv s (Metric.ball xStar r))) _).mp hLip₂
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s (Metric.ball xStar r) _).mp hsHomeo
  let D₁ := Metric.ball xStar r; let sInv := localInv s D₁; let F := f ∘ sInv
  have hxStar : xStar ∈ D₁ := Metric.mem_ball_self hr
  have hFC1_im : IsC1On F (s '' D₁) := isC1On_comp_localInv Metric.isOpen_ball hsHomeo hfC1
  have hFC1_ball : IsC1On F (Metric.ball (s xStar) ε_b) :=
    (isC1On_iff _ _).mpr fun y hy ↦ (isC1On_iff F (s '' D₁)).mp hFC1_im y (hsub hy)
  have hFsx : F (s xStar) = 0 := by
    change f (localInv s D₁ (s xStar)) = 0; rw [localInv_apply_image hbij.injOn hxStar, hfxStar]
  have hJF_unit : IsUnit (jacobianMatrix F (s xStar)) :=
    isUnit_jacobianMatrix_comp_localInv Metric.isOpen_ball hsHomeo hfC1 hxStar (hJf xStar hxStar).1
  have hJF_inv_le : ‖(jacobianMatrix F (s xStar))⁻¹‖ ≤ γ₁ * γ₂ := by
    rw [jacobianMatrix_comp_localInv_inv Metric.isOpen_ball hsHomeo hfC1 hxStar
      (hJf xStar hxStar).1]
    calc ‖jacobianMatrix s xStar * (jacobianMatrix f xStar)⁻¹‖
        ≤ ‖jacobianMatrix s xStar‖ * ‖(jacobianMatrix f xStar)⁻¹‖ := norm_mul_le _ _
      _ ≤ γ₂ * γ₁ := mul_le_mul (hJs_bd xStar hxStar) (hJf xStar hxStar).2 (norm_nonneg _) hγ₂.le
      _ = γ₁ * γ₂ := mul_comm γ₂ γ₁
  let Mbar : ℝ := M₁ * β₂ / L₁ + M₂ * β₁
  have hMbar_pos : 0 < Mbar := by positivity
  have hγ_pos : 0 < L₀ * Mbar := mul_pos hL₀ hMbar_pos
  have hJF_lip : IsLipschitzOn (L₀ * Mbar) (jacobianMatrix F) (Metric.ball (s xStar) ε_b) := by
    rw [isLipschitzOn_iff]; refine ⟨hγ_pos, fun z hz z' hz' ↦ ?_⟩
    have hz_im : z ∈ s '' D₁ := hsub hz; have hz'_im : z' ∈ s '' D₁ := hsub hz'
    let x := sInv z; let x' := sInv z'
    have hx_mem : x ∈ D₁ := localInv_mem hz_im; have hx'_mem : x' ∈ D₁ := localInv_mem hz'_im
    have hsx : s x = z := apply_localInv hz_im; have hsx' : s x' = z' := apply_localInv hz'_im
    obtain ⟨hlow_zz', hup_zz'⟩ := hbilip z hz z' hz'
    have hzz'_le : ‖z - z'‖ ≤ ‖x - x'‖ / L₁ := (le_div_iff₀' hL₁).mpr hlow_zz'
    have hJF_z : jacobianMatrix F z = jacobianMatrix f x * (jacobianMatrix s x)⁻¹ := by
      rw [← hsx]; exact jacobianMatrix_comp_localInv Metric.isOpen_ball hsHomeo hfC1 hx_mem
    have hJF_z' : jacobianMatrix F z' = jacobianMatrix f x' * (jacobianMatrix s x')⁻¹ := by
      rw [← hsx']; exact jacobianMatrix_comp_localInv Metric.isOpen_ball hsHomeo hfC1 hx'_mem
    have hJs_inv : (jacobianMatrix s x)⁻¹ = jacobianMatrix sInv z := by
      rw [hsHomeo.jacobianMatrix_inv Metric.isOpen_ball hx_mem, hsx]
    have hJs_inv' : (jacobianMatrix s x')⁻¹ = jacobianMatrix sInv z' := by
      rw [hsHomeo.jacobianMatrix_inv Metric.isOpen_ball hx'_mem, hsx']
    have htel : jacobianMatrix F z - jacobianMatrix F z' =
        jacobianMatrix f x * (jacobianMatrix sInv z - jacobianMatrix sInv z') +
          (jacobianMatrix f x - jacobianMatrix f x') * (jacobianMatrix s x')⁻¹ := by
      rw [hJF_z, hJF_z', hJs_inv, Matrix.mul_sub, Matrix.sub_mul, ← hJs_inv']; abel
    have hterm1 : ‖jacobianMatrix f x * (jacobianMatrix sInv z - jacobianMatrix sInv z')‖ ≤
        (M₁ * β₂ / L₁) * ‖x - x'‖ := by
      calc ‖jacobianMatrix f x * (jacobianMatrix sInv z - jacobianMatrix sInv z')‖
          ≤ M₁ * (β₂ * ‖z - z'‖) := (norm_mul_le _ _).trans
              (mul_le_mul (hM_bd x hx_mem).1 (hsInv_lip z hz_im z' hz'_im) (norm_nonneg _) hM₁.le)
        _ ≤ M₁ * (β₂ * (‖x - x'‖ / L₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzz'_le hβ₂.le) hM₁.le
        _ = (M₁ * β₂ / L₁) * ‖x - x'‖ := by ring
    have hterm2 : ‖(jacobianMatrix f x - jacobianMatrix f x') * (jacobianMatrix s x')⁻¹‖ ≤
        (M₂ * β₁) * ‖x - x'‖ := by
      calc ‖(jacobianMatrix f x - jacobianMatrix f x') * (jacobianMatrix s x')⁻¹‖
          ≤ (β₁ * ‖x - x'‖) * M₂ := (norm_mul_le _ _).trans
              (mul_le_mul (hJf_lip x hx_mem x' hx'_mem) (hM_bd x' hx'_mem).2
                (norm_nonneg _) (by positivity))
        _ = (M₂ * β₁) * ‖x - x'‖ := by ring
    calc ‖jacobianMatrix F z - jacobianMatrix F z'‖
        ≤ (M₁ * β₂ / L₁) * ‖x - x'‖ + (M₂ * β₁) * ‖x - x'‖ := by
          rw [htel]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = Mbar * ‖x - x'‖ := by dsimp [Mbar]; ring
      _ ≤ Mbar * (L₀ * ‖z - z'‖) := mul_le_mul_of_nonneg_left hup_zz' hMbar_pos.le
      _ = (L₀ * Mbar) * ‖z - z'‖ := by ring
  obtain ⟨ε, hε, hε_le, hquad⟩ := exists_ball_quadConv_newtonSeq
    Metric.isOpen_ball (convex_ball (s xStar) ε_b) hFC1_ball hFsx hε_b (mul_pos hγ₁ hγ₂) hγ_pos
    Subset.rfl hJF_unit hJF_inv_le hJF_lip
  have heta_eq : (γ₁ * γ₂) * (L₀ * Mbar) = transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ := by
    rw [transformedEta_def]; dsimp [Mbar]; ring
  refine ⟨hFC1_ball, hFsx, hJF_unit, hJF_inv_le, hJF_lip, ε, hε, hε_le, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨hmem_u, hq, htend⟩ := hquad y₀ hy₀
  exact ⟨hmem_u, fun k ↦ heta_eq ▸ hq k, htend⟩

/-- Under `GenNewtonAssumptions`, there exist positive Jacobian bounds `M₁, M₂ > 0`, bi-Lipschitz
constants `L₀, L₁ > 0`, and a radius `ε > 0` with `B(s xStar, ε) ⊆ s '' B(xStar, r)` on which
every transformed Newton sequence `newtonSeq (f ∘ s⁻¹) y₀` (`y₀ ∈ B(s xStar, ε)`) is well defined,
converges to `s xStar`, and satisfies quadratic error decay with constant
`transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁`. -/
theorem exists_quadConv_transformed {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∃ L₀ > 0, ∃ L₁ > 0, ∃ ε > 0,
      (∀ x ∈ Metric.ball xStar r,
        ‖jacobianMatrix f x‖ ≤ M₁ ∧ ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂) ∧
      Metric.ball (s xStar) ε ⊆ s '' Metric.ball xStar r ∧
      (∀ z ∈ Metric.ball (s xStar) ε, ∀ z' ∈ Metric.ball (s xStar) ε,
        L₁ * ‖z - z'‖ ≤
            ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ∧
          ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ≤
            L₀ * ‖z - z'‖) ∧
      ∀ y₀ ∈ Metric.ball (s xStar) ε,
        (∀ k, newtonSeq (f ∘ localInv s (Metric.ball xStar r)) y₀ k ∈ Metric.ball (s xStar) ε ∧
          IsUnit (jacobianMatrix (f ∘ localInv s (Metric.ball xStar r))
            (newtonSeq (f ∘ localInv s (Metric.ball xStar r)) y₀ k))) ∧
        (∀ k, ‖newtonSeq (f ∘ localInv s (Metric.ball xStar r)) y₀ (k + 1) - s xStar‖ ≤
          transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ *
            ‖newtonSeq (f ∘ localInv s (Metric.ball xStar r)) y₀ k - s xStar‖ ^ 2) ∧
        Filter.Tendsto (newtonSeq (f ∘ localInv s (Metric.ball xStar r)) y₀)
          Filter.atTop (𝓝 (s xStar)) := by
  obtain ⟨M₁, hM₁, M₂, hM₂, hM_raw⟩ := exists_jacobian_norm_bounds h
  have hM_bd : ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧ ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂ :=
    fun x hx ↦ ⟨(hM_raw x hx).1, (hM_raw x hx).2.2⟩
  obtain ⟨ε_b, hε_b, L₀, hL₀, L₁, hL₁, hsub, hbilip, _⟩ := exists_localInv_bilipschitz_ball h
  obtain ⟨_, _, _, _, _, ε, hε, hε_le, hconv⟩ :=
    quadConv_transformed_of_bounds h hM₁ hM₂ hM_bd hε_b hL₀ hL₁ hsub hbilip
  have hball_sub : Metric.ball (s xStar) ε ⊆ Metric.ball (s xStar) ε_b :=
    Metric.ball_subset_ball hε_le
  exact ⟨M₁, hM₁, M₂, hM₂, L₀, hL₀, L₁, hL₁, ε, hε, hM_bd, hball_sub.trans hsub,
    fun z hz z' hz' ↦ hbilip z (hball_sub hz) z' (hball_sub hz'), hconv⟩

end TransformedNewtonConvergence

/-! ### 5. Local Quadratic Convergence of the Generalized Multivariable Newton Method -/

section GeneralizedNewtonConvergence

/-- Local well-definedness and quadratic convergence of the generalized multivariable Newton method
with explicit constant `(L₀ * transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁) / L₁ ^ 2` under
`GenNewtonAssumptions`, uniform Jacobian bounds `M₁, M₂ > 0`, and bi-Lipschitz constants
`L₁, L₀ > 0` for `s⁻¹` on `B(s xStar, ε_b) ⊆ s '' B(xStar, r)`. -/
theorem gen_convergence_of_bounds {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ M₁ M₂ ε_b L₀ L₁ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM_bd : ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧ ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂)
    (hε_b : 0 < ε_b) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hsub : Metric.ball (s xStar) ε_b ⊆ s '' Metric.ball xStar r)
    (hbilip : ∀ z ∈ Metric.ball (s xStar) ε_b, ∀ z' ∈ Metric.ball (s xStar) ε_b,
      L₁ * ‖z - z'‖ ≤
          ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ∧
        ‖localInv s (Metric.ball xStar r) z - localInv s (Metric.ball xStar r) z'‖ ≤
          L₀ * ‖z - z'‖) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k, genNewtonSeq f s (Metric.ball xStar r) x₀ k ∈ Metric.ball xStar r ∧
        IsUnit (jacobianMatrix f (genNewtonSeq f s (Metric.ball xStar r) x₀ k)) ∧
        IsUnit (jacobianMatrix s (genNewtonSeq f s (Metric.ball xStar r) x₀ k))) ∧
      (∀ k, s (genNewtonSeq f s (Metric.ball xStar r) x₀ k) =
        newtonSeq (f ∘ localInv s (Metric.ball xStar r)) (s x₀) k) ∧
      Filter.Tendsto (genNewtonSeq f s (Metric.ball xStar r) x₀) Filter.atTop (𝓝 xStar) ∧
      ∀ k, ‖genNewtonSeq f s (Metric.ball xStar r) x₀ (k + 1) - xStar‖ ≤
        (L₀ * transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ / L₁ ^ 2) *
          ‖genNewtonSeq f s (Metric.ball xStar r) x₀ k - xStar‖ ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := (genNewtonAssumptions_iff f s xStar r γ₁ γ₂ β₁ β₂).mp h
  obtain ⟨hr, _, _⟩ := (assumptionH0_iff f xStar r).mp h0
  obtain ⟨hγ₁, hJf⟩ := (assumptionH1_iff f xStar r γ₁).mp h1
  obtain ⟨hγ₂, hsHomeo, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hLip₁, hLip₂⟩ := (assumptionH3_iff f s xStar r β₁ β₂).mp h3
  obtain ⟨hβ₁, _⟩ := (isLipschitzOn_iff β₁ (jacobianMatrix f) _).mp hLip₁
  obtain ⟨hβ₂, _⟩ :=
    (isLipschitzOn_iff β₂ (jacobianMatrix (localInv s (Metric.ball xStar r))) _).mp hLip₂
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff s (Metric.ball xStar r) _).mp hsHomeo
  obtain ⟨_, hs_lip⟩ := (isLipschitzOn_iff γ₂ s _).mp h2.isLipschitzOn
  obtain ⟨_, _, _, _, _, ε, hε, hε_le, hquad⟩ :=
    quadConv_transformed_of_bounds h hM₁ hM₂ hM_bd hε_b hL₀ hL₁ hsub hbilip
  let D₁ := Metric.ball xStar r; let F := f ∘ localInv s D₁
  let η := transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁
  have hη_pos : 0 < η := by
    change 0 < transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁; rw [transformedEta_def]; positivity
  let δ := min r (ε / γ₂)
  have hδ : 0 < δ := lt_min hr (div_pos hε hγ₂); have hδr : δ ≤ r := min_le_left _ _
  have hxStar_D₁ : xStar ∈ D₁ := Metric.mem_ball_self hr
  have hsxStar_εb : s xStar ∈ Metric.ball (s xStar) ε_b := Metric.mem_ball_self hε_b
  refine ⟨δ, hδ, hδr, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_D₁ : x₀ ∈ D₁ := Metric.ball_subset_ball hδr hx₀
  have hx₀_dist : ‖x₀ - xStar‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hx₀
  have hsx₀_ε : s x₀ ∈ Metric.ball (s xStar) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖s x₀ - s xStar‖ ≤ γ₂ * ‖x₀ - xStar‖ := hs_lip x₀ hx₀_D₁ xStar hxStar_D₁
      _ < γ₂ * (ε / γ₂) := mul_lt_mul_of_pos_left (hx₀_dist.trans_le (min_le_right _ _)) hγ₂
      _ = ε := mul_div_cancel₀ ε hγ₂.ne'
  obtain ⟨hy_mem_u, hy_quad, hy_tend⟩ := hquad (s x₀) hsx₀_ε
  have hy_εb : ∀ k, newtonSeq F (s x₀) k ∈ Metric.ball (s xStar) ε_b :=
    fun k ↦ Metric.ball_subset_ball hε_le (hy_mem_u k).1
  have hconj := s_genNewtonSeq_eq_newtonSeq_of_mem_image h0 h1 h2 hx₀_D₁ fun k ↦ hsub (hy_εb k)
  let xSeq := genNewtonSeq f s D₁ x₀; let ySeq := newtonSeq F (s x₀)
  have hxStar_inv : localInv s D₁ (s xStar) = xStar := localInv_apply_image hbij.injOn hxStar_D₁
  have hx_bound_y : ∀ k, ‖xSeq k - xStar‖ ≤ L₀ * ‖ySeq k - s xStar‖ := fun k ↦ by
    have hlhs : xSeq k - xStar = localInv s D₁ (ySeq k) - localInv s D₁ (s xStar) := by
      rw [hxStar_inv]; exact congrArg (· - xStar) (hconj k).2.2
    rw [hlhs]; exact (hbilip (ySeq k) (hy_εb k) (s xStar) hsxStar_εb).2
  have htend_x : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hx_bound_y (by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hy_tend).const_mul L₀)
  refine ⟨fun k ↦ ⟨(hconj k).1, (hJf (xSeq k) (hconj k).1).1,
    hsHomeo.isUnit_jacobianMatrix Metric.isOpen_ball (hconj k).1⟩,
    fun k ↦ (hconj k).2.1, htend_x, fun k ↦ ?_⟩
  have hy_le_x : ‖ySeq k - s xStar‖ ≤ ‖xSeq k - xStar‖ / L₁ := by
    rw [le_div_iff₀' hL₁]
    calc L₁ * ‖ySeq k - s xStar‖
        ≤ ‖localInv s D₁ (ySeq k) - localInv s D₁ (s xStar)‖ :=
          (hbilip (ySeq k) (hy_εb k) (s xStar) hsxStar_εb).1
      _ = ‖xSeq k - xStar‖ := by
          change _ = ‖genNewtonSeq f s D₁ x₀ k - xStar‖; rw [← (hconj k).2.2, hxStar_inv]
  have hy_sq_le : ‖ySeq k - s xStar‖ ^ 2 ≤ ‖xSeq k - xStar‖ ^ 2 / L₁ ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy_le_x 2
  calc ‖xSeq (k + 1) - xStar‖
      ≤ (L₀ * η) * ‖ySeq k - s xStar‖ ^ 2 := by
        linarith [hx_bound_y (k + 1), mul_le_mul_of_nonneg_left (hy_quad k) hL₀.le]
    _ ≤ (L₀ * η) * (‖xSeq k - xStar‖ ^ 2 / L₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hy_sq_le (mul_pos hL₀ hη_pos).le
    _ = (L₀ * η / L₁ ^ 2) * ‖xSeq k - xStar‖ ^ 2 := by ring

/-- Local well-definedness and quadratic convergence of the generalized multivariable Newton
method under `GenNewtonAssumptions` alone: there exist a neighborhood radius `δ > 0` (`δ ≤ r`)
and a quadratic error constant `C > 0` such that for every `x₀ ∈ B(xStar, δ)`, the sequence
`genNewtonSeq f s (B(xStar, r)) x₀` remains in `B(xStar, r)` with nonsingular Jacobians `J_f` and
`J_s`, satisfies `‖x^{k+1} - xStar‖ ≤ C * ‖x^k - xStar‖²` for all `k`, and converges to `xStar`. -/
theorem exists_ball_quadConv_genNewtonSeq {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {r γ₁ γ₂ β₁ β₂ : ℝ}
    (h : GenNewtonAssumptions f s xStar r γ₁ γ₂ β₁ β₂) :
    ∃ δ > 0, ∃ C > 0, δ ≤ r ∧ ∀ x₀ ∈ Metric.ball xStar δ,
      (∀ k, genNewtonSeq f s (Metric.ball xStar r) x₀ k ∈ Metric.ball xStar r ∧
        IsUnit (jacobianMatrix f (genNewtonSeq f s (Metric.ball xStar r) x₀ k)) ∧
        IsUnit (jacobianMatrix s (genNewtonSeq f s (Metric.ball xStar r) x₀ k))) ∧
      (∀ k, ‖genNewtonSeq f s (Metric.ball xStar r) x₀ (k + 1) - xStar‖ ≤
        C * ‖genNewtonSeq f s (Metric.ball xStar r) x₀ k - xStar‖ ^ 2) ∧
      Filter.Tendsto (genNewtonSeq f s (Metric.ball xStar r) x₀) Filter.atTop (𝓝 xStar) := by
  obtain ⟨_, h1, h2, h3⟩ := (genNewtonAssumptions_iff f s xStar r γ₁ γ₂ β₁ β₂).mp h
  obtain ⟨hγ₁, _⟩ := (assumptionH1_iff f xStar r γ₁).mp h1
  obtain ⟨hγ₂, _⟩ := (assumptionH2_iff s xStar r γ₂).mp h2
  obtain ⟨hLip₁, hLip₂⟩ := (assumptionH3_iff f s xStar r β₁ β₂).mp h3
  obtain ⟨hβ₁, _⟩ := (isLipschitzOn_iff β₁ (jacobianMatrix f) _).mp hLip₁
  obtain ⟨hβ₂, _⟩ :=
    (isLipschitzOn_iff β₂ (jacobianMatrix (localInv s (Metric.ball xStar r))) _).mp hLip₂
  obtain ⟨M₁, hM₁, M₂, hM₂, hM_raw⟩ := exists_jacobian_norm_bounds h
  have hM_bd : ∀ x ∈ Metric.ball xStar r,
      ‖jacobianMatrix f x‖ ≤ M₁ ∧ ‖(jacobianMatrix s x)⁻¹‖ ≤ M₂ :=
    fun x hx ↦ ⟨(hM_raw x hx).1, (hM_raw x hx).2.2⟩
  obtain ⟨ε_b, hε_b, L₀, hL₀, L₁, hL₁, hsub, hbilip, _⟩ := exists_localInv_bilipschitz_ball h
  obtain ⟨δ, hδ, hδr, hconv⟩ :=
    gen_convergence_of_bounds h hM₁ hM₂ hM_bd hε_b hL₀ hL₁ hsub hbilip
  let C := L₀ * transformedEta γ₁ γ₂ L₀ M₁ M₂ β₁ β₂ L₁ / L₁ ^ 2
  have hC : 0 < C := by dsimp [C]; rw [transformedEta_def]; positivity
  refine ⟨δ, hδ, C, hC, hδr, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hwd, _, htend, hquad⟩ := hconv x₀ hx₀
  exact ⟨hwd, hquad, htend⟩

end GeneralizedNewtonConvergence

end Papers.arxiv_2103_14774
