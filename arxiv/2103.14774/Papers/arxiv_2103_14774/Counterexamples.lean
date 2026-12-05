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

public import Papers.arxiv_2103_14774.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Nonlinear Exponential Benchmark and Two-Dimensional Counterexamples

Intended-domain nonlinear verification (`s ≠ id`) for the generalized multivariable Newton
assumptions `(H_0)`–`(H_3)` using coordinatewise exponential coordinate transformations, together
with four two-dimensional counterexamples on `EuclideanSpace ℝ (Fin 2)` documenting the exact
domain, initialization, bi-Lipschitz exponent, and asymptotic error ratio hypotheses in
`arXiv:2103.14774v1` (see `README.md#formalization-notes`).

## Main declarations

- **Nonlinear exponential generalized-Newton benchmark**:
  `exists_nonlinear_exp_genNewtonAssumptions`.
- **Two-dimensional counterexamples**:
  `counterexample_lem32_domain_and_convexity`, `counterexample_thm32_needs_local_init`,
  `counterexample_thm32_missing_sq_L1`, `counterexample_prop41_oscillating_ratio`.

## Source correspondence

Anchored to `gnewton.tex` (`arXiv:2103.14774v1`):
- Main assumptions `(H_0)`–`(H_3)` and exponential transformations (`\label{sec:NE}`, Section 5.2):
  `exists_nonlinear_exp_genNewtonAssumptions`.
- `\label{lem:QC}` (Section 3, line 432 — domain `D := D_1` vs. open ball inside `s(D_1)` and
  non-convexity of `s(D_1)`): `counterexample_lem32_domain_and_convexity`.
- `\label{thm:gen_convergence}` (Section 3, lines 493–495 — local initialization neighborhood
  inside `D_1`): `counterexample_thm32_needs_local_init`.
- `\label{thm:gen_convergence}` (Section 3, line 525 — squared lower bi-Lipschitz denominator
  `L_1 ^ 2`): `counterexample_thm32_missing_sq_L1`.
- `\label{prop:multivarLambdaProof}` (Section 4, lines 541–551 — existence of a finite asymptotic
  error constant `λ` vs. oscillating quadratic error ratios):
  `counterexample_prop41_oscillating_ratio`.
-/

public section

namespace Papers.arxiv_2103_14774

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff Matrix Matrix.Norms.L2Operator

/-! ### 1. Two-Dimensional Coordinate and Diagonal-Matrix Helpers -/

section Helpers2D

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private lemma vec2_ofLp_zero (a b : ℝ) : (vec2 a b).ofLp 0 = a := by
  simp [vec2, EuclideanSpace.single]
private lemma vec2_ofLp_one (a b : ℝ) : (vec2 a b).ofLp 1 = b := by
  simp [vec2, EuclideanSpace.single]

private noncomputable def decoupled2 (g₀ g₁ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vec2 (g₀ (x.ofLp 0)) (g₁ (x.ofLp 1))
private lemma decoupled2_ofLp_zero (g₀ g₁ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (decoupled2 g₀ g₁ x).ofLp 0 = g₀ (x.ofLp 0) := vec2_ofLp_zero _ _
private lemma decoupled2_ofLp_one (g₀ g₁ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (decoupled2 g₀ g₁ x).ofLp 1 = g₁ (x.ofLp 1) := vec2_ofLp_one _ _
private lemma decoupled2_smul_single_zero {g₀ g₁ : ℝ → ℝ} (hg₁ : g₁ 0 = 0) (t : ℝ) :
    decoupled2 g₀ g₁ (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      g₀ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [decoupled2, vec2, EuclideanSpace.single, hg₁]

private lemma abs_ofLp_le_norm_fin2 (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v.ofLp i| ≤ ‖v‖ := by
  have hsq : ∀ j : Fin 2, (v.ofLp j) ^ 2 ≤ ‖v‖ ^ 2 := Fin.forall_fin_two.mpr
    ⟨by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (v.ofLp 1)],
     by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (v.ofLp 0)]⟩
  exact (sq_le_sq.mp (hsq i)).trans_eq (abs_of_nonneg (norm_nonneg v))
private lemma abs_sub_ofLp_le_norm_fin2 (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply] using abs_ofLp_le_norm_fin2 (x - y) i

private lemma norm_single_smul_fin2 (i : Fin 2) (t : ℝ) :
    ‖t • EuclideanSpace.single i (1 : ℝ)‖ = |t| := by
  have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp [EuclideanSpace.single])
  rw [norm_smul, Real.norm_eq_abs, hei, mul_one]
private lemma smul_single_zero_ofLp_zero (t : ℝ) :
    (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = t := by simp [EuclideanSpace.single]

private lemma toEuclideanCLM_diagonal_ofLp (d : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v).ofLp i = d i * v.ofLp i :=
  by rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]; fin_cases i <;> simp
private lemma toEuclideanCLM_diagonal_smul_single_zero (d : Fin 2 → ℝ) (c : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
      (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        (d 0 * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; rw [toEuclideanCLM_diagonal_ofLp]; fin_cases i <;> simp [EuclideanSpace.single]
private lemma sub_diagonal_fin2 (d₁ d₂ : Fin 2 → ℝ) :
    Matrix.diagonal d₁ - Matrix.diagonal d₂ = Matrix.diagonal (fun i ↦ d₁ i - d₂ i) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma contDiffAt_decoupled2 {g₀ g₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg₀ : ContDiffAt ℝ 1 g₀ (x.ofLp 0)) (hg₁ : ContDiffAt ℝ 1 g₁ (x.ofLp 1)) :
    ContDiffAt ℝ 1 (decoupled2 g₀ g₁) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : ContDiffAt ℝ 1 (g₀ ∘ p₀) x := hg₀.comp x p₀.contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 1 (g₁ ∘ p₁) x := hg₁.comp x p₁.contDiff.contDiffAt
  exact (hp0.smul contDiffAt_const).add (hp1.smul contDiffAt_const)

private lemma jacobianMatrix_decoupled2 {g₀ g₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {d₀ d₁ : ℝ} (hg₀ : HasDerivAt g₀ d₀ (x.ofLp 0)) (hg₁ : HasDerivAt g₁ d₁ (x.ofLp 1)) :
    jacobianMatrix (decoupled2 g₀ g₁) x =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then d₀ else d₁) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  ext i j; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have hc0 : coordFun (decoupled2 g₀ g₁) 0 = g₀ ∘ p₀ := by
      funext y; rw [coordFun_apply, Function.comp_apply, decoupled2_ofLp_zero]; rfl
    rw [jacobianMatrix_apply, hc0, (hg₀.comp_hasFDerivAt x p₀.hasFDerivAt).fderiv]
    fin_cases j <;> simp [p₀, EuclideanSpace.single]
  · have hc1 : coordFun (decoupled2 g₀ g₁) 1 = g₁ ∘ p₁ := by
      funext y; rw [coordFun_apply, Function.comp_apply, decoupled2_ofLp_one]; rfl
    rw [jacobianMatrix_apply, hc1, (hg₁.comp_hasFDerivAt x p₁.hasFDerivAt).fderiv]
    fin_cases j <;> simp [p₁, EuclideanSpace.single]

private lemma norm_diagonal_fin2_le (d : Fin 2 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hd0 : |d 0| ≤ M) (hd1 : |d 1| ≤ M) : ‖Matrix.diagonal d‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    toEuclideanCLM_diagonal_ofLp, toEuclideanCLM_diagonal_ofLp]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]
  have h0 : (d 0) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
  have h1 : (d 1) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  calc (d 0) ^ 2 * (v.ofLp 0) ^ 2 + (d 1) ^ 2 * (v.ofLp 1) ^ 2
      ≤ M ^ 2 * (v.ofLp 0) ^ 2 + M ^ 2 * (v.ofLp 1) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right h0 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    _ = M ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) := by ring

private lemma isUnit_and_inv_diagonal_fin2 {d : Fin 2 → ℝ} (hd0 : d 0 ≠ 0) (hd1 : d 1 ≠ 0) :
    IsUnit (Matrix.diagonal d) ∧ (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ d i * (d i)⁻¹) = fun _ ↦ 1 := by
      funext i; fin_cases i <;> exact mul_inv_cancel₀ ‹_›
    rw [h1, Matrix.diagonal_one]
  exact ⟨⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), hmul, mul_eq_one_comm.mp hmul⟩,
    rfl⟩, Matrix.inv_eq_right_inv hmul⟩

private lemma jacobianMatrix_smul_id (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y) x =
      Matrix.diagonal (fun _ : Fin 2 ↦ c) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • y) =
      decoupled2 (fun t ↦ c * t) (fun t ↦ c * t) := by
    funext y; ext i; fin_cases i <;> simp [decoupled2, vec2, EuclideanSpace.single]
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ c * u) c t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  rw [heq, jacobianMatrix_decoupled2 (hd _) (hd _)]; congr 1; funext _; simp

end Helpers2D

/-! ### 2. Nonlinear Exponential Generalized-Newton Benchmark -/

section NonlinearExpBenchmark

/-- Nonlinear intended-domain verification of the standing generalized Newton assumptions
(`arXiv:2103.14774v1`, Section 2, lines 319–335, and Section 5.2, lines 908–925): the quadratic
system `f(x₀, x₁) = (x₀ + x₀² / 2, x₁ + x₁² / 2)` paired with the non-identity coordinatewise
exponential homeomorphism `s(x₀, x₁) = (exp x₀, exp x₁)` satisfies `s ≠ id` and
`GenNewtonAssumptions f s 0 (1 / 4) γ₁ γ₂ β₁ β₂` on `B(0, 1 / 4)`. -/
theorem exists_nonlinear_exp_genNewtonAssumptions :
    ∃ (f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γ₁ γ₂ β₁ β₂ : ℝ),
      (∀ x i, (f x).ofLp i = x.ofLp i + (x.ofLp i) ^ 2 / 2) ∧
      (∀ x i, (s x).ofLp i = Real.exp (x.ofLp i)) ∧
      s ≠ id ∧ GenNewtonAssumptions f s 0 (1 / 4) γ₁ γ₂ β₁ β₂ := by
  let q : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := decoupled2 q q
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := decoupled2 Real.exp Real.exp
  let sInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := decoupled2 Real.log Real.log
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 4)
  have hf_coord : ∀ x i, (f x).ofLp i = x.ofLp i + (x.ofLp i) ^ 2 / 2 := fun x i ↦ by
    fin_cases i <;> simp [f, q, decoupled2_ofLp_zero, decoupled2_ofLp_one]
  have hs_coord : ∀ x i, (s x).ofLp i = Real.exp (x.ofLp i) := fun x i ↦ by
    fin_cases i <;> simp [s, decoupled2_ofLp_zero, decoupled2_ofLp_one]
  have hsInv_coord : ∀ y i, (sInv y).ofLp i = Real.log (y.ofLp i) := fun y i ↦ by
    fin_cases i <;> simp [sInv, decoupled2_ofLp_zero, decoupled2_ofLp_one]
  have hs_ne_id : s ≠ id := fun h ↦ by
    have h0 := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → _ ↦ (g 0).ofLp 0) h
    simp [hs_coord] at h0
  have hexp_lo : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp_hi : Real.exp (1 / 4) ≤ 4 / 3 := by
    have hmul : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 4)]
  have hs_bounds : ∀ x ∈ D₁, ∀ i : Fin 2, 3 / 4 < (s x).ofLp i ∧ (s x).ofLp i < 2 :=
    fun x hx i ↦ by
      have hx_norm : ‖x‖ < 1 / 4 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
      obtain ⟨hlo, hhi⟩ := abs_lt.mp ((abs_ofLp_le_norm_fin2 x i).trans_lt hx_norm)
      rw [hs_coord]
      exact ⟨hexp_lo.trans_lt (Real.exp_lt_exp.mpr hlo),
        (Real.exp_lt_exp.mpr hhi).trans_le (hexp_hi.trans (by norm_num))⟩
  have hy_lo : ∀ y ∈ s '' D₁, ∀ i : Fin 2, 3 / 4 < y.ofLp i := by
    rintro _ ⟨x, hx, rfl⟩ i; exact (hs_bounds x hx i).1
  have hs_left : Set.LeftInvOn sInv s D₁ := fun x _ ↦ by
    ext i; rw [hsInv_coord, hs_coord, Real.log_exp]
  have hsHomeo : IsC1HomeomorphOn s D₁ (s '' D₁) := by
    rw [isC1HomeomorphOn_iff]
    refine ⟨hs_left.injOn.bijOn_image, (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_decoupled2
        Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt,
      sInv, hs_left, fun _ ⟨x, hx, heq⟩ ↦ by rw [← heq, hs_left hx],
      (isC1On_iff _ _).mpr fun y hy ↦ contDiffAt_decoupled2
        (Real.contDiffAt_log.mpr (by linarith [hy_lo y hy 0]))
        (Real.contDiffAt_log.mpr (by linarith [hy_lo y hy 1]))⟩
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (1 + t) t := fun t ↦
    (hasDerivAt_id' t).add (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring))
  have hJf_eq : ∀ x, jacobianMatrix f x = Matrix.diagonal (fun i : Fin 2 ↦ 1 + x.ofLp i) :=
    fun x ↦ by
      rw [jacobianMatrix_decoupled2 (hq_deriv (x.ofLp 0)) (hq_deriv (x.ofLp 1))]
      congr 1; funext i; fin_cases i <;> rfl
  have hJs_eq : ∀ x, jacobianMatrix s x = Matrix.diagonal (fun i : Fin 2 ↦ Real.exp (x.ofLp i)) :=
    fun x ↦ by
      rw [jacobianMatrix_decoupled2 (Real.hasDerivAt_exp (x.ofLp 0))
        (Real.hasDerivAt_exp (x.ofLp 1))]; congr 1; funext i; fin_cases i <;> rfl
  have hJsInv_eq : ∀ y ∈ s '' D₁,
      jacobianMatrix (localInv s D₁) y = Matrix.diagonal (fun i : Fin 2 ↦ (y.ofLp i)⁻¹) := by
    intro y hy
    have hev : localInv s D₁ =ᶠ[𝓝 y] sInv := by
      filter_upwards [(hsHomeo.isOpen_image Metric.isOpen_ball).mem_nhds hy] with z hz
        using localInv_eq_of_leftInvOn hs_left hz
    rw [jacobianMatrix_congr_of_eventuallyEq hev, jacobianMatrix_decoupled2
      (Real.hasDerivAt_log (by linarith [hy_lo y hy 0]))
      (Real.hasDerivAt_log (by linarith [hy_lo y hy 1]))]; congr 1; funext i; fin_cases i <;> rfl
  refine ⟨f, s, 4 / 3, 2, 1, 2, hf_coord, hs_coord, hs_ne_id, ?_⟩
  rw [genNewtonAssumptions_iff, assumptionH0_iff, assumptionH1_iff, assumptionH2_iff,
    assumptionH3_iff, isLipschitzOn_iff, isLipschitzOn_iff]
  have hq_c1 : ∀ t : ℝ, ContDiffAt ℝ 1 q t := fun _ ↦
    contDiffAt_fun_id.add ((contDiffAt_fun_id.pow 2).div_const 2)
  refine ⟨⟨by norm_num, by ext i; rw [hf_coord]; simp,
      (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_decoupled2 (hq_c1 _) (hq_c1 _)⟩,
    ⟨by norm_num, fun x hx ↦ ?_⟩, ⟨by norm_num, hsHomeo, fun x hx ↦ ?_⟩,
    ⟨⟨by norm_num, fun x _ x' _ ↦ ?_⟩, ⟨by norm_num, fun y hy z hz ↦ ?_⟩⟩⟩
  · have hx_norm : ‖x‖ < 1 / 4 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
    have hd_lo : ∀ i : Fin 2, 3 / 4 < 1 + x.ofLp i := fun i ↦ by
      linarith [(abs_lt.mp ((abs_ofLp_le_norm_fin2 x i).trans_lt hx_norm)).1]
    have hinv_bd : ∀ i : Fin 2, |(1 + x.ofLp i)⁻¹| ≤ 4 / 3 := fun i ↦ by
      rw [abs_of_pos (inv_pos.mpr (by linarith [hd_lo i]))]
      exact (inv_le_comm₀ (by linarith [hd_lo i]) (by norm_num)).mpr (by linarith [hd_lo i])
    obtain ⟨hunit, hinv⟩ := isUnit_and_inv_diagonal_fin2 (d := fun i : Fin 2 ↦ 1 + x.ofLp i)
      (by linarith [hd_lo 0]) (by linarith [hd_lo 1])
    rw [hJf_eq x]; exact ⟨hunit, hinv ▸ norm_diagonal_fin2_le _ (by norm_num) (hinv_bd 0)
      (hinv_bd 1)⟩
  · have hexp_bd : ∀ i : Fin 2, |Real.exp (x.ofLp i)| ≤ 2 := fun i ↦ by
      rw [abs_of_pos (Real.exp_pos _), ← hs_coord x i]; exact (hs_bounds x hx i).2.le
    rw [hJs_eq x]; exact norm_diagonal_fin2_le _ (by norm_num) (hexp_bd 0) (hexp_bd 1)
  · rw [hJf_eq x, hJf_eq x', sub_diagonal_fin2, one_mul]
    refine norm_diagonal_fin2_le _ (norm_nonneg _) ?_ ?_ <;>
      simpa only [add_sub_add_left_eq_sub] using abs_sub_ofLp_le_norm_fin2 x x' _
  · rw [hJsInv_eq y hy, hJsInv_eq z hz, sub_diagonal_fin2]
    have hentry : ∀ i : Fin 2, |(y.ofLp i)⁻¹ - (z.ofLp i)⁻¹| ≤ 2 * ‖y - z‖ := fun i ↦ by
      have hyi := hy_lo y hy i; have hzi := hy_lo z hz i
      have hyz_pos : 0 < y.ofLp i * z.ofLp i := by positivity
      have hsub : (y.ofLp i)⁻¹ - (z.ofLp i)⁻¹ = (z.ofLp i - y.ofLp i) / (y.ofLp i * z.ofLp i) := by
        field_simp [hyi.ne', hzi.ne']
      rw [hsub, abs_div, abs_of_pos hyz_pos, abs_sub_comm, div_le_iff₀ hyz_pos]
      have hprod : 9 / 16 < y.ofLp i * z.ofLp i := by nlinarith
      calc |y.ofLp i - z.ofLp i|
          ≤ 2 * |y.ofLp i - z.ofLp i| * (y.ofLp i * z.ofLp i) := by
            nlinarith [abs_nonneg (y.ofLp i - z.ofLp i)]
        _ ≤ 2 * ‖y - z‖ * (y.ofLp i * z.ofLp i) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sub_ofLp_le_norm_fin2 y z i) zero_le_two) hyz_pos.le
    exact norm_diagonal_fin2_le _ (by positivity) (hentry 0) (hentry 1)

end NonlinearExpBenchmark

/-! ### 3. Counterexamples to Literal Source Statement Details -/

section ErrataCounterexamples

/-- Two-variable counterexample showing that in the transformed quadratic-convergence lemma
(`arXiv:2103.14774v1`, Section 3, line 432), the classical Newton domain for `F := f ∘ s⁻¹` at
`s xStar` cannot literally be taken to be `D := D₁ = B(xStar, r)` nor `D₂ = s '' D₁`: for `f = id`
and the polynomial diffeomorphism `s(x₀, x₁) = (x₀ + 1, x₁ + 4 x₀²)` on `D₁ = B(0, 2 / 5)`, all
standing assumptions `(H_0)`–`(H_3)` hold, yet no open ball around `s 0 = (1, 0)` is contained in
`D₁` and the image `s '' D₁` is not convex. -/
theorem counterexample_lem32_domain_and_convexity :
    ∃ (f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (γ₁ γ₂ β₁ β₂ : ℝ),
      GenNewtonAssumptions f s 0 (2 / 5) γ₁ γ₂ β₁ β₂ ∧
      (∀ δ > 0, ¬ (Metric.ball (s 0) δ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / 5))) ∧
      ¬ Convex ℝ (s '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / 5)) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ vec2 (p₀ x + 1) (p₁ x + 4 * (p₀ x) ^ 2)
  let sInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ vec2 (p₀ y - 1) (p₁ y - 4 * (p₀ y - 1) ^ 2)
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 / 5)
  have hs0 : ∀ x, (s x).ofLp 0 = x.ofLp 0 + 1 := fun _ ↦ vec2_ofLp_zero _ _
  have hs1 : ∀ x, (s x).ofLp 1 = x.ofLp 1 + 4 * (x.ofLp 0) ^ 2 := fun _ ↦ vec2_ofLp_one _ _
  have hsInv0 : ∀ y, (sInv y).ofLp 0 = y.ofLp 0 - 1 := fun _ ↦ vec2_ofLp_zero _ _
  have hsInv1 : ∀ y, (sInv y).ofLp 1 = y.ofLp 1 - 4 * (y.ofLp 0 - 1) ^ 2 :=
    fun _ ↦ vec2_ofLp_one _ _
  have hleft_all : ∀ x, sInv (s x) = x := fun x ↦ by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hsInv0, hsInv1, hs0, hs1] <;> ring
  have hright_all : ∀ y, s (sInv y) = y := fun y ↦ by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hs0, hs1, hsInv0, hsInv1] <;> ring
  have hs_cd : ContDiff ℝ 1 s :=
    ((p₀.contDiff.add contDiff_const).smul contDiff_const).add
      ((p₁.contDiff.add (contDiff_const.mul (p₀.contDiff.pow 2))).smul contDiff_const)
  have hsInv_cd : ContDiff ℝ 1 sInv :=
    ((p₀.contDiff.sub contDiff_const).smul contDiff_const).add ((p₁.contDiff.sub
      (contDiff_const.mul ((p₀.contDiff.sub contDiff_const).pow 2))).smul contDiff_const)
  have hsHomeo : IsC1HomeomorphOn s D₁ (s '' D₁) := by
    rw [isC1HomeomorphOn_iff]
    have hleft : Set.LeftInvOn sInv s D₁ := fun x _ ↦ hleft_all x
    exact ⟨hleft.injOn.bijOn_image, (isC1On_iff _ _).mpr fun _ _ ↦ hs_cd.contDiffAt,
      sInv, hleft, fun y _ ↦ hright_all y, (isC1On_iff _ _).mpr fun _ _ ↦ hsInv_cd.contDiffAt⟩
  have hJs_eq : ∀ x, jacobianMatrix s x = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 8 * x.ofLp 0 else 1)) :=
    fun x ↦ by
      ext i j; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · have hc0 : coordFun s 0 = (fun t : ℝ ↦ t + 1) ∘ p₀ := by
          funext z; rw [coordFun_apply, Function.comp_apply, hs0]; rfl
        rw [jacobianMatrix_apply, hc0,
          (((hasDerivAt_id' (p₀ x)).add_const 1).comp_hasFDerivAt x p₀.hasFDerivAt).fderiv]
        fin_cases j <;> simp [p₀, EuclideanSpace.single]
      · have hd1 : HasFDerivAt (coordFun s 1) (p₁ + (8 * x.ofLp 0) • p₀) x := by
          have hc1 : coordFun s 1 = fun z ↦ p₁ z + (fun t : ℝ ↦ 4 * t ^ 2) (p₀ z) := by
            funext z; rw [coordFun_apply, hs1]; rfl
          have hq : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * x.ofLp 0) (p₀ x) :=
            ((hasDerivAt_pow 2 (p₀ x)).const_mul 4).congr_deriv
              (by change 4 * (2 * (x.ofLp 0) ^ 1) = 8 * x.ofLp 0; ring)
          rw [hc1]; exact p₁.hasFDerivAt.fun_add (hq.comp_hasFDerivAt x p₀.hasFDerivAt)
        rw [jacobianMatrix_apply, hd1.fderiv]; fin_cases j <;> simp [p₀, p₁, EuclideanSpace.single]
  have hJsInv_eq : ∀ y, jacobianMatrix sInv y = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -8 * (y.ofLp 0 - 1) else 1)) :=
    fun y ↦ by
      ext i j; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · have hc0 : coordFun sInv 0 = (fun t : ℝ ↦ t - 1) ∘ p₀ := by
          funext z; rw [coordFun_apply, Function.comp_apply, hsInv0]; rfl
        rw [jacobianMatrix_apply, hc0,
          (((hasDerivAt_id' (p₀ y)).sub_const 1).comp_hasFDerivAt y p₀.hasFDerivAt).fderiv]
        fin_cases j <;> simp [p₀, EuclideanSpace.single]
      · have hd1 : HasFDerivAt (coordFun sInv 1) (p₁ - (8 * (y.ofLp 0 - 1)) • p₀) y := by
          have hc1 : coordFun sInv 1 = fun z ↦ p₁ z - (fun t : ℝ ↦ 4 * (t - 1) ^ 2) (p₀ z) := by
            funext z; rw [coordFun_apply, hsInv1]; rfl
          have hq : HasDerivAt (fun t : ℝ ↦ 4 * (t - 1) ^ 2) (8 * (y.ofLp 0 - 1)) (p₀ y) :=
            ((((hasDerivAt_id' (p₀ y)).sub_const 1).pow 2).const_mul 4).congr_deriv
              (by change 4 * (2 * (y.ofLp 0 - 1) ^ 1 * 1) = 8 * (y.ofLp 0 - 1); ring)
          rw [hc1]; exact p₁.hasFDerivAt.fun_sub (hq.comp_hasFDerivAt y p₀.hasFDerivAt)
        rw [jacobianMatrix_apply, hd1.fderiv]; fin_cases j <;> simp [p₀, p₁, EuclideanSpace.single]
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]; exact ContinuousLinearMap.norm_id_le
  have hAssump : GenNewtonAssumptions id s 0 (2 / 5) 1 8 1 16 := by
    rw [genNewtonAssumptions_iff, assumptionH0_iff, assumptionH1_iff, assumptionH2_iff,
      assumptionH3_iff, isLipschitzOn_iff, isLipschitzOn_iff]
    refine ⟨⟨by norm_num, rfl, (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_id⟩,
      ⟨zero_lt_one, fun _ _ ↦ by rw [jacobianMatrix_id, inv_one]; exact ⟨isUnit_one, hnorm1⟩⟩,
      ⟨by norm_num, hsHomeo, fun x hx ↦ ?_⟩,
      ⟨⟨zero_lt_one, fun _ _ _ _ ↦ by
        rw [jacobianMatrix_id, jacobianMatrix_id, sub_self, norm_zero]; positivity⟩,
       ⟨by norm_num, fun y hy z hz ↦ ?_⟩⟩⟩
    · have hx_norm : ‖x‖ < 2 / 5 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
      have hx0 : |x.ofLp 0| < 2 / 5 := (abs_ofLp_le_norm_fin2 x 0).trans_lt hx_norm
      refine (Matrix.l2_opNorm_le_card_mul_of_entry_le (ε := 4) (by norm_num) fun i j ↦ ?_).trans_eq
        (by norm_num)
      rw [hJs_eq x]; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.zero_eta,
        Fin.mk_one, one_ne_zero, ↓reduceIte, Real.norm_eq_abs] <;> first | (norm_num; done) |
        (rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]; linarith)
    · have hOpen : IsOpen (s '' D₁) := hsHomeo.isOpen_image Metric.isOpen_ball
      have hloc : ∀ w ∈ s '' D₁, jacobianMatrix (localInv s D₁) w = jacobianMatrix sInv w :=
        fun w hw ↦ jacobianMatrix_congr_of_eventuallyEq (by
          filter_upwards [hOpen.mem_nhds hw] with u hu
            using localInv_eq_of_leftInvOn (fun x _ ↦ hleft_all x) hu)
      rw [hloc y hy, hloc z hz]
      refine (Matrix.l2_opNorm_le_card_mul_of_entry_le (ε := 8 * ‖y - z‖) (by positivity)
        fun i j ↦ ?_).trans_eq (by simp only [Fintype.card_fin, Nat.cast_ofNat]; ring)
      rw [hJsInv_eq y, hJsInv_eq z]; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero,
          ↓reduceIte, sub_self, norm_zero, Real.norm_eq_abs] <;> first | positivity |
        (rw [show -8 * (y.ofLp 0 - 1) - -8 * (z.ofLp 0 - 1) = -8 * (y.ofLp 0 - z.ofLp 0) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
         exact mul_le_mul_of_nonneg_left (abs_sub_ofLp_le_norm_fin2 y z 0) (by norm_num))
  refine ⟨id, s, 1, 8, 1, 16, hAssump, fun δ hδ hsub ↦ ?_, fun hconv ↦ ?_⟩
  · have hs0_norm : ‖s 0‖ < 2 / 5 := by
      simpa only [D₁, Metric.mem_ball, dist_zero_right] using hsub (Metric.mem_ball_self hδ)
    have hval : |(s 0).ofLp 0| = 1 := by simp [hs0]
    linarith [abs_ofLp_le_norm_fin2 (s 0) 0]
  · let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let pPos : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀
    let pNeg : EuclideanSpace ℝ (Fin 2) := (-1 / 3 : ℝ) • e₀
    have hpPos : pPos ∈ D₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_single_smul_fin2]; norm_num
    have hpNeg : pNeg ∈ D₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_single_smul_fin2]; norm_num
    obtain ⟨x, hx, hxm⟩ := hconv (Set.mem_image_of_mem s hpPos) (Set.mem_image_of_mem s hpNeg)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hx1 : x.ofLp 1 = 4 / 9 := by
      rw [show x = sInv ((1 / 2 : ℝ) • s pPos + (1 / 2 : ℝ) • s pNeg) by rw [← hxm, hleft_all],
        hsInv1]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, hs1, pPos, pNeg, e₀,
        EuclideanSpace.single]; norm_num
    have hx_norm : ‖x‖ < 2 / 5 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
    have h1 := abs_ofLp_le_norm_fin2 x 1; rw [hx1] at h1; norm_num at h1; linarith

/-- Two-variable counterexample showing that generalized Newton convergence
(`arXiv:2103.14774v1`, Section 3, lines 493–495) requires restricting `x₀` to a sufficiently small
neighborhood inside `D₁ = B(xStar, r)`: for `f(x₀, x₁) = (x₀ - 5 x₀³, x₁)` and `s = id` on
`D₁ = B(0, 1 / 4)`, all standing assumptions `(H_0)`–`(H_3)` hold, yet `x₀ = (1 / 5, 0) ∈ D₁`
generates a period-2 sequence oscillating between `(1 / 5, 0)` and `(-1 / 5, 0)` inside `D₁` and
does not converge to `0`. -/
theorem counterexample_thm32_needs_local_init :
    ∃ (f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      GenNewtonAssumptions f s 0 (1 / 4) 16 1 8 1 ∧
      x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ∧
      (∀ k, genNewtonSeq f s (Metric.ball 0 (1 / 4)) x₀ k ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) ∧
      ¬ Filter.Tendsto (genNewtonSeq f s (Metric.ball 0 (1 / 4)) x₀) Filter.atTop (𝓝 0) := by
  let f := decoupled2 (fun t ↦ t - 5 * t ^ 3) id
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 4)
  have hJf_eq : ∀ x, jacobianMatrix f x =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 - 15 * (x.ofLp 0) ^ 2 else 1) := fun x ↦
    jacobianMatrix_decoupled2 ((hasDerivAt_id' (x.ofLp 0)).fun_sub
      (((hasDerivAt_pow 3 (x.ofLp 0)).const_mul (5 : ℝ)).congr_deriv (by ring)))
      (hasDerivAt_id (x.ofLp 1))
  have hJsInv_id : ∀ y ∈ (id : EuclideanSpace ℝ (Fin 2) → _) '' D₁,
      jacobianMatrix (localInv id D₁) y = 1 := fun y hy ↦ by
    rw [Set.image_id] at hy
    have hev : localInv id D₁ =ᶠ[𝓝 y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        using localInv_apply_image (Set.injOn_id D₁) hz
    rw [jacobianMatrix_congr_of_eventuallyEq hev, jacobianMatrix_id]
  have hAssump : GenNewtonAssumptions f id 0 (1 / 4) 16 1 8 1 := by
    rw [genNewtonAssumptions_iff, assumptionH0_iff, assumptionH1_iff, assumptionH2_iff,
      assumptionH3_iff, isLipschitzOn_iff, isLipschitzOn_iff]
    refine ⟨⟨by norm_num, by ext i; fin_cases i <;> simp [f, decoupled2, vec2,
      EuclideanSpace.single], (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_decoupled2
        (contDiffAt_fun_id.sub (contDiffAt_const.mul (contDiffAt_fun_id.pow 3))) contDiffAt_id⟩,
      ⟨by norm_num, fun x hx ↦ ?_⟩, ⟨by norm_num, ?_, fun _ _ ↦ by
        rw [jacobianMatrix_id, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
        exact ContinuousLinearMap.norm_id_le⟩,
      ⟨⟨by norm_num, fun x hx x' hx' ↦ ?_⟩, ⟨by norm_num, fun y hy y' hy' ↦ by
        rw [hJsInv_id y hy, hJsInv_id y' hy', sub_self, norm_zero]; positivity⟩⟩⟩
    · have hx_norm : ‖x‖ < 1 / 4 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
      have hx0_sq : (x.ofLp 0) ^ 2 < 1 / 16 := by
        rw [← sq_abs]; exact (pow_lt_pow_left₀ ((abs_ofLp_le_norm_fin2 x 0).trans_lt hx_norm)
          (abs_nonneg _) two_ne_zero).trans_eq (by norm_num)
      obtain ⟨hunit, hinv⟩ := isUnit_and_inv_diagonal_fin2
        (d := fun i : Fin 2 ↦ if i = 0 then 1 - 15 * (x.ofLp 0) ^ 2 else 1)
        (by simp [(by linarith : 1 - 15 * (x.ofLp 0) ^ 2 ≠ 0)]) (by simp)
      rw [hJf_eq x]; refine ⟨hunit, hinv ▸ norm_diagonal_fin2_le _ (by norm_num) ?_ (by norm_num)⟩
      simp only [↓reduceIte]; rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    · rw [isC1HomeomorphOn_iff]
      refine ⟨by rw [Set.image_id]; exact Set.bijOn_id D₁, ?_, id, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, ?_⟩ <;> (rw [isC1On_iff]; exact fun _ _ ↦ contDiffAt_id)
    · have hx_norm : ‖x‖ < 1 / 4 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
      have hx'_norm : ‖x'‖ < 1 / 4 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx'
      have hsum_abs : |x.ofLp 0 + x'.ofLp 0| ≤ 1 / 2 := by
        linarith [abs_add_le (x.ofLp 0) (x'.ofLp 0), (abs_ofLp_le_norm_fin2 x 0).trans_lt hx_norm,
          (abs_ofLp_le_norm_fin2 x' 0).trans_lt hx'_norm]
      rw [hJf_eq x, hJf_eq x', sub_diagonal_fin2]
      refine norm_diagonal_fin2_le _ (by positivity) ?_
        (by simp only [one_ne_zero, ↓reduceIte, sub_self, abs_zero]; positivity)
      simp only [↓reduceIte]
      rw [show (1 - 15 * (x.ofLp 0) ^ 2) - (1 - 15 * (x'.ofLp 0) ^ 2) =
          -15 * (x.ofLp 0 + x'.ofLp 0) * (x.ofLp 0 - x'.ofLp 0) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum_abs (by norm_num))
        (abs_sub_ofLp_le_norm_fin2 x x' 0) (abs_nonneg _) (by positivity)).trans
        (by linarith [norm_nonneg (x - x')])
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hstep_cycle : ∀ t : ℝ, t ^ 2 = 1 / 25 →
      genNewtonStep f id D₁ (t • e₀) = (-t) • e₀ := fun t ht2 ↦ by
    let p := t • e₀
    have hfp : f p = (4 / 5 * t) • e₀ := by
      rw [show f p = (t - 5 * t ^ 3) • e₀ from decoupled2_smul_single_zero rfl t]
      congr 1; rw [show t - 5 * t ^ 3 = t * (1 - 5 * t ^ 2) by ring, ht2]; ring
    have hJp_inv : (jacobianMatrix f p)⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) else 1) := by
      rw [hJf_eq p, smul_single_zero_ofLp_zero, ht2]
      have hd_eq : (fun i : Fin 2 ↦ if i = 0 then 1 - 15 * (1 / 25 : ℝ) else 1) =
          fun i : Fin 2 ↦ if i = 0 then (2 / 5 : ℝ) else 1 := by funext i; fin_cases i <;> norm_num
      rw [hd_eq, (isUnit_and_inv_diagonal_fin2 (by norm_num) (by norm_num)).2]
      congr 1; funext i; fin_cases i <;> norm_num
    have hinner_eq : p - Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix f p)⁻¹ (f p) = (-t) • e₀ :=
      by change t • e₀ - _ = _; rw [hJp_inv, hfp, toEuclideanCLM_diagonal_smul_single_zero,
          ← sub_smul]; congr 1; simp only [↓reduceIte]; ring
    have hneg_mem : (-t) • e₀ ∈ D₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_single_smul_fin2, abs_neg]
      linarith [(sq_eq_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 1 / 5)).mp
        (by rw [sq_abs, ht2]; norm_num)]
    rw [genNewtonStep_apply, jacobianMatrix_id, Matrix.one_mul, id_eq, hinner_eq]
    exact localInv_apply_image (Set.injOn_id D₁) hneg_mem
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 5 : ℝ) • e₀
  have hseq_alt : ∀ k, genNewtonSeq f id D₁ x₀ k = ((-1 : ℝ) ^ k * (1 / 5)) • e₀ := fun k ↦ by
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [genNewtonSeq_succ, ih, hstep_cycle _ (by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num)]; congr 1; ring
  have hnorm_seq : ∀ k, ‖genNewtonSeq f id D₁ x₀ k‖ = 1 / 5 := fun k ↦ by
    rw [hseq_alt k, norm_single_smul_fin2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
  have hmem_all : ∀ k, genNewtonSeq f id D₁ x₀ k ∈ D₁ := fun k ↦ by
    rw [Metric.mem_ball, dist_zero_right, hnorm_seq k]; norm_num
  refine ⟨f, id, x₀, hAssump, by simpa only [genNewtonSeq_zero] using hmem_all 0,
    hmem_all, fun htend ↦ ?_⟩
  have hnorm_zero : Filter.Tendsto (fun k ↦ ‖genNewtonSeq f id D₁ x₀ k‖) Filter.atTop (𝓝 0) := by
    simpa only [norm_zero] using htend.norm
  have hconst : Filter.Tendsto (fun k ↦ ‖genNewtonSeq f id D₁ x₀ k‖) Filter.atTop (𝓝 (1 / 5 : ℝ)) :=
    by simpa only [hnorm_seq] using tendsto_const_nhds
  linarith [tendsto_nhds_unique hnorm_zero hconst]

/-- Two-variable counterexample showing that the un-squared factor `(L₀ * η) / L₁` in the proof of
generalized Newton convergence (`arXiv:2103.14774v1`, Section 3, line 525) is strictly smaller
than required when `L₁ < 1`: for `f(x₀, x₁) = (x₀ - x₀², x₁)` and `s(x) = 4 x` on
`B(0, 1 / 8)`, all standing assumptions `(H_0)`–`(H_3)`, uniform Jacobian bounds `M₁ = 5 / 4`,
`M₂ = 1 / 4`, and bi-Lipschitz constants `L₀ = L₁ = 1 / 4` on `B(s 0, 1 / 2) = s '' B(0, 1 / 8)`
hold, yet every neighborhood `B(0, δ)` contains `x₀ ≠ 0` violating the un-squared bound
`‖x¹ - 0‖ ≤ ((L₀ * η) / L₁) * ‖x⁰ - 0‖²`. -/
theorem counterexample_thm32_missing_sq_L1 :
    ∃ (f s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      GenNewtonAssumptions f s 0 (1 / 8) (4 / 3) 4 2 (1 / 100) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8),
        ‖jacobianMatrix f x‖ ≤ 5 / 4 ∧
          ‖jacobianMatrix (localInv s (Metric.ball 0 (1 / 8))) (s x)‖ =
            ‖(jacobianMatrix s x)⁻¹‖ ∧
          ‖(jacobianMatrix s x)⁻¹‖ ≤ 1 / 4) ∧
      Metric.ball (s 0) (1 / 2) ⊆ s '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8) ∧
      (∀ z ∈ Metric.ball (s 0) (1 / 2), ∀ z' ∈ Metric.ball (s 0) (1 / 2),
        (1 / 4 : ℝ) * ‖z - z'‖ ≤
            ‖localInv s (Metric.ball 0 (1 / 8)) z - localInv s (Metric.ball 0 (1 / 8)) z'‖ ∧
          ‖localInv s (Metric.ball 0 (1 / 8)) z - localInv s (Metric.ball 0 (1 / 8)) z'‖ ≤
            (1 / 4 : ℝ) * ‖z - z'‖) ∧
      ∀ δ > 0, ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ, x₀ ≠ 0 ∧
        (1 / 4 * transformedEta (4 / 3) 4 (1 / 4) (5 / 4) (1 / 4) 2 (1 / 100) (1 / 4) / (1 / 4)) *
          ‖x₀ - 0‖ ^ 2 < ‖genNewtonSeq f s (Metric.ball 0 (1 / 8)) x₀ 1 - 0‖ := by
  let f := decoupled2 (fun t ↦ t - t ^ 2) id
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (4 : ℝ) • x
  let sInvLin : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (1 / 4 : ℝ) • y
  let D₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 8)
  have hs_left : Set.LeftInvOn sInvLin s D₁ := fun x _ ↦ by
    change (1 / 4 : ℝ) • (4 : ℝ) • x = x; rw [smul_smul]; norm_num
  have hs_im : s '' D₁ = Metric.ball 0 (1 / 2) := by
    ext y; simp only [Set.mem_image, D₁, Metric.mem_ball, dist_zero_right]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨sInvLin y, ?_, ?_⟩⟩
    · rw [← hxy, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
    · change (4 : ℝ) • (1 / 4 : ℝ) • y = y; rw [smul_smul]; norm_num
  have hlocalInv_eq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      localInv s D₁ y = sInvLin y := fun y hy ↦ localInv_eq_of_leftInvOn hs_left (hs_im.symm ▸ hy)
  have hJf_eq : ∀ x, jacobianMatrix f x =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 - 2 * x.ofLp 0 else 1) := fun x ↦
    jacobianMatrix_decoupled2 ((hasDerivAt_id' (x.ofLp 0)).fun_sub
      ((hasDerivAt_pow 2 (x.ofLp 0)).congr_deriv (by ring))) (hasDerivAt_id (x.ofLp 1))
  have hJs_eq : ∀ x, jacobianMatrix s x = Matrix.diagonal (fun _ : Fin 2 ↦ (4 : ℝ)) :=
    jacobianMatrix_smul_id 4
  have hJs_inv : ∀ x, (jacobianMatrix s x)⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) :=
    fun x ↦ by rw [hJs_eq x, (isUnit_and_inv_diagonal_fin2 (by norm_num) (by norm_num)).2]; congr 1
               funext _; norm_num
  have hJsInv_eq : ∀ y ∈ s '' D₁,
      jacobianMatrix (localInv s D₁) y = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) := by
    intro y hy; rw [hs_im] at hy
    refine (jacobianMatrix_congr_of_eventuallyEq ?_).trans (jacobianMatrix_smul_id (1 / 4) y)
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hlocalInv_eq z hz
  have hf_bounds : ∀ x ∈ D₁, IsUnit (jacobianMatrix f x) ∧
      ‖(jacobianMatrix f x)⁻¹‖ ≤ 4 / 3 ∧ ‖jacobianMatrix f x‖ ≤ 5 / 4 := fun x hx ↦ by
    have hx_norm : ‖x‖ < 1 / 8 := by simpa only [D₁, Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨hx0_lo, hx0_hi⟩ := abs_lt.mp ((abs_ofLp_le_norm_fin2 x 0).trans_lt hx_norm)
    obtain ⟨hunit, hinv⟩ := isUnit_and_inv_diagonal_fin2
      (d := fun i : Fin 2 ↦ if i = 0 then 1 - 2 * x.ofLp 0 else 1)
      (by simp [(by linarith : 1 - 2 * x.ofLp 0 ≠ 0)]) (by simp)
    rw [hJf_eq x]; refine ⟨hunit, hinv ▸ norm_diagonal_fin2_le _ (by norm_num) ?_ (by norm_num),
      norm_diagonal_fin2_le _ (by norm_num) ?_ (by norm_num)⟩
    · simp only [↓reduceIte]; rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    · simp only [↓reduceIte]; rw [abs_of_pos (by linarith)]; linarith
  have hsHomeo : IsC1HomeomorphOn s D₁ (s '' D₁) := by
    rw [isC1HomeomorphOn_iff]
    refine ⟨hs_left.injOn.bijOn_image,
      (isC1On_iff _ _).mpr fun _ _ ↦ (contDiffAt_const (c := (4 : ℝ))).smul contDiffAt_fun_id,
      sInvLin, hs_left, ?_,
      (isC1On_iff _ _).mpr fun _ _ ↦ (contDiffAt_const (c := (1 / 4 : ℝ))).smul contDiffAt_fun_id⟩
    rintro _ ⟨x, _, rfl⟩; change (4 : ℝ) • (1 / 4 : ℝ) • (4 : ℝ) • x = (4 : ℝ) • x
    rw [smul_smul]; norm_num
  have hAssump : GenNewtonAssumptions f s 0 (1 / 8) (4 / 3) 4 2 (1 / 100) := by
    rw [genNewtonAssumptions_iff, assumptionH0_iff, assumptionH1_iff, assumptionH2_iff,
      assumptionH3_iff, isLipschitzOn_iff, isLipschitzOn_iff]
    refine ⟨⟨by norm_num, by ext i; fin_cases i <;> simp [f, decoupled2, vec2,
      EuclideanSpace.single], (isC1On_iff _ _).mpr fun _ _ ↦ contDiffAt_decoupled2
        (contDiffAt_fun_id.sub (contDiffAt_fun_id.pow 2)) contDiffAt_id⟩,
      ⟨by norm_num, fun x hx ↦ ⟨(hf_bounds x hx).1, (hf_bounds x hx).2.1⟩⟩,
      ⟨by norm_num, hsHomeo, fun x _ ↦ by
        rw [hJs_eq x]; exact norm_diagonal_fin2_le _ (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨⟨by norm_num, fun x _ x' _ ↦ ?_⟩, ⟨by norm_num, fun y hy y' hy' ↦ by
        rw [hJsInv_eq y hy, hJsInv_eq y' hy', sub_self, norm_zero]; positivity⟩⟩⟩
    rw [hJf_eq x, hJf_eq x', sub_diagonal_fin2]
    refine norm_diagonal_fin2_le _ (mul_nonneg zero_le_two (norm_nonneg _)) ?_
      (by simp only [one_ne_zero, ↓reduceIte, sub_self, abs_zero]; positivity)
    simp only [↓reduceIte]
    rw [show (1 - 2 * x.ofLp 0) - (1 - 2 * x'.ofLp 0) = -2 * (x.ofLp 0 - x'.ofLp 0) by ring,
      abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (abs_sub_ofLp_le_norm_fin2 x x' 0) zero_le_two
  refine ⟨f, s, hAssump, fun x hx ↦ ⟨(hf_bounds x hx).2.2,
      by rw [← hsHomeo.jacobianMatrix_inv Metric.isOpen_ball hx],
      by rw [hJs_inv x]; exact norm_diagonal_fin2_le _ (by norm_num) (by norm_num) (by norm_num)⟩,
    by rw [show s 0 = 0 from smul_zero 4, hs_im], ?_, fun δ hδ ↦ ?_⟩
  · rw [show s 0 = 0 from smul_zero 4]; intro z hz z' hz'
    rw [hlocalInv_eq z hz, hlocalInv_eq z' hz']
    have hnorm_eq : ‖sInvLin z - sInvLin z'‖ = (1 / 4 : ℝ) * ‖z - z'‖ := by
      change ‖(1 / 4 : ℝ) • z - (1 / 4 : ℝ) • z'‖ = _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [hnorm_eq]; exact ⟨le_rfl, le_rfl⟩
  · let t : ℝ := min (δ / 2) (1 / 16)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_le16 : t ≤ 1 / 16 := min_le_right _ _
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ); let x₀ := t • e₀
    have hx₀_norm : ‖x₀‖ = t := by rw [norm_single_smul_fin2, abs_of_pos ht_pos]
    have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx₀_norm; linarith
    have hd_pos : 0 < 1 - 2 * t := by linarith
    have hJinv_x₀ : (jacobianMatrix f x₀)⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 - 2 * t)⁻¹ else 1) := by
      rw [hJf_eq x₀, smul_single_zero_ofLp_zero,
        (isUnit_and_inv_diagonal_fin2 (by simp [hd_pos.ne']) (by simp)).2]
      congr 1; funext i; fin_cases i <;> simp
    let u := s x₀ - Matrix.toEuclideanCLM (𝕜 := ℝ)
      (jacobianMatrix s x₀ * (jacobianMatrix f x₀)⁻¹) (f x₀)
    have hu_eq : u = (-4 * t ^ 2 / (1 - 2 * t)) • e₀ := by
      change (4 : ℝ) • (t • e₀) - Matrix.toEuclideanCLM (𝕜 := ℝ)
        (jacobianMatrix s x₀ * (jacobianMatrix f x₀)⁻¹) (f x₀) = _
      rw [hJs_eq x₀, hJinv_x₀, Matrix.diagonal_mul_diagonal,
        show f x₀ = (t - t ^ 2) • e₀ from decoupled2_smul_single_zero rfl t,
        toEuclideanCLM_diagonal_smul_single_zero, smul_smul, ← sub_smul]
      congr 1; simp only [↓reduceIte]
      calc 4 * t - 4 * (1 - 2 * t)⁻¹ * (t - t ^ 2)
          = (4 * t * (1 - 2 * t) - 4 * (t - t ^ 2)) * (1 - 2 * t)⁻¹ := by
            rw [sub_mul, mul_assoc (4 * t), mul_inv_cancel₀ hd_pos.ne', mul_one]; ring
        _ = -4 * t ^ 2 / (1 - 2 * t) := by rw [div_eq_mul_inv]; ring
    have hu_ball : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right, hu_eq, norm_single_smul_fin2, abs_div,
        abs_of_pos hd_pos, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (sq_nonneg t), div_lt_iff₀ hd_pos]
      linarith [(pow_le_pow_left₀ ht_pos.le ht_le16 2).trans_eq
        (by norm_num : (1 / 16 : ℝ) ^ 2 = 1 / 256)]
    have hx₁_eq : genNewtonSeq f s D₁ x₀ 1 = (-t ^ 2 / (1 - 2 * t)) • e₀ := by
      rw [genNewtonSeq_succ, genNewtonSeq_zero, genNewtonStep_apply]
      change localInv s D₁ u = _; rw [hlocalInv_eq u hu_ball, hu_eq]
      change (1 / 4 : ℝ) • (-4 * t ^ 2 / (1 - 2 * t)) • e₀ = _
      rw [smul_smul]; congr 1; field_simp [hd_pos.ne']
    have hx₁_norm : ‖genNewtonSeq f s D₁ x₀ 1 - 0‖ = t ^ 2 / (1 - 2 * t) := by
      rw [sub_zero, hx₁_eq, norm_single_smul_fin2, abs_div, abs_neg,
        abs_of_nonneg (sq_nonneg t), abs_of_pos hd_pos]
    have heta_val : 1 / 4 * transformedEta (4 / 3) 4 (1 / 4) (5 / 4) (1 / 4) 2 (1 / 100) (1 / 4) /
        (1 / 4) = 11 / 15 := by rw [transformedEta_def]; norm_num
    refine ⟨x₀, hx₀_ball, hx₀_ne, ?_⟩
    rw [heta_val, sub_zero, hx₀_norm, hx₁_norm, lt_div_iff₀ hd_pos]
    nlinarith [sq_pos_of_pos ht_pos]

/-- Two-variable counterexample showing that in the multivariable asymptotic error-constant
representation (`arXiv:2103.14774v1`, Section 4, lines 541–551), smoothness `g ∈ C²`, fixed-point
condition `g xStar = xStar`, and vanishing Jacobian `J_g(xStar) = 0` do not by themselves imply the
existence of a finite limit `λ = lim_{k → ∞} ‖x^{k+1} - xStar‖ / ‖x^k - xStar‖²`: for
`g(x₀, x₁) = (x₁², 2 x₀²)` at `xStar = 0`, every ball `B(0, δ)` contains an initial point `x₀`
whose nonzero iterates converge to `0` while `‖x^{k+1}‖ / ‖x^k‖²` alternates between `2` and `1`. -/
theorem counterexample_prop41_oscillating_ratio :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 g ∧ g 0 = 0 ∧ jacobianMatrix g 0 = 0 ∧
      ∀ δ > 0, ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
        Filter.Tendsto (fixedPointSeq g x₀) Filter.atTop (𝓝 0) ∧
        (∀ k, fixedPointSeq g x₀ k ≠ 0) ∧
        (∀ lam : ℝ, ¬ HasQuadraticErrorConstant (fixedPointSeq g x₀) 0 lam) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ((p₁ x) ^ 2) • e₀ + (2 * (p₀ x) ^ 2) • e₁
  have hg_cd : ContDiff ℝ 2 g := ((p₁.contDiff.pow 2).smul contDiff_const).add
    ((contDiff_const.mul (p₀.contDiff.pow 2)).smul contDiff_const)
  have hg_zero : g 0 = 0 := by
    ext i; fin_cases i <;> simp [g, p₀, p₁, e₀, e₁, EuclideanSpace.single]
  have hJg_zero : jacobianMatrix g 0 = 0 := by
    ext i j; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hc0 : coordFun g 0 = (fun t : ℝ ↦ t ^ 2) ∘ p₁ := by
        funext x; simp [coordFun_apply, g, p₀, p₁, e₀, e₁, EuclideanSpace.single]
      have hd0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 (p₁ 0) := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      rw [jacobianMatrix_apply, hc0, (hd0.comp_hasFDerivAt 0 p₁.hasFDerivAt).fderiv]; simp
    · have hc1 : coordFun g 1 = (fun t : ℝ ↦ 2 * t ^ 2) ∘ p₀ := by
        funext x; simp [coordFun_apply, g, p₀, p₁, e₀, e₁, EuclideanSpace.single]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) 0 (p₀ 0) := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 2
      rw [jacobianMatrix_apply, hc1, (hd1.comp_hasFDerivAt 0 p₀.hasFDerivAt).fderiv]; simp
  have hg_e₀ : ∀ c : ℝ, g (c • e₀) = (2 * c ^ 2) • e₁ := fun c ↦ by
    ext i; fin_cases i <;> simp [g, p₀, p₁, e₀, e₁, EuclideanSpace.single]
  have hg_e₁ : ∀ c : ℝ, g (c • e₁) = (c ^ 2) • e₀ := fun c ↦ by
    ext i; fin_cases i <;> simp [g, p₀, p₁, e₀, e₁, EuclideanSpace.single]
  refine ⟨g, hg_cd, hg_zero, hJg_zero, fun δ hδ ↦ ?_⟩
  let t : ℝ := min (δ / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht_le4 : t ≤ 1 / 4 := min_le_right _ _
  let x₀ : EuclideanSpace ℝ (Fin 2) := t • e₀
  have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_single_smul_fin2, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  let a : ℕ → ℝ := Nat.rec t fun _ u ↦ 4 * u ^ 4
  have ha_zero : a 0 = t := rfl
  have ha_succ : ∀ m, a (m + 1) = 4 * (a m) ^ 4 := fun _ ↦ rfl
  have ha_bounds : ∀ m, 0 < a m ∧ a m ≤ (1 / 2 : ℝ) ^ m * t ∧ a m ≤ 1 / 4 := fun m ↦ by
    induction m with
    | zero => exact ⟨ht_pos, by simp [ha_zero], ht_le4⟩
    | succ m ih =>
      obtain ⟨hpos, hpow, hle4⟩ := ih
      have h3 : (a m) ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hpos.le hle4 3).trans_eq (by norm_num)
      have hstep : a (m + 1) ≤ (1 / 2) * a m := by
        rw [ha_succ, show 4 * (a m) ^ 4 = (4 * (a m) ^ 3) * a m by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
      refine ⟨by rw [ha_succ]; positivity, ?_, by linarith⟩
      exact (hstep.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))).trans_eq (by ring)
  have hseq_pair : ∀ m, fixedPointSeq g x₀ (2 * m) = a m • e₀ ∧
      fixedPointSeq g x₀ (2 * m + 1) = (2 * (a m) ^ 2) • e₁ := fun m ↦ by
    induction m with
    | zero => simp [ha_zero, x₀, hg_e₀]
    | succ m ih =>
      have heven : fixedPointSeq g x₀ (2 * (m + 1)) = a (m + 1) • e₀ := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, fixedPointSeq_succ, ih.2, hg_e₁, ha_succ]
        congr 1; ring
      exact ⟨heven, by rw [fixedPointSeq_succ, heven, hg_e₀]⟩
  have hnorm_pos_and_le : ∀ k, 0 < ‖fixedPointSeq g x₀ k‖ ∧
      ‖fixedPointSeq g x₀ k - 0‖ ≤ (1 / 2 : ℝ) ^ (k / 2) := fun k ↦ by
    obtain ⟨hpos, hpow, hle4⟩ := ha_bounds (k / 2)
    have ham_le : a (k / 2) ≤ (1 / 2 : ℝ) ^ (k / 2) :=
      hpow.trans (mul_le_of_le_one_right (by positivity) (ht_le4.trans (by norm_num)))
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : 2 * m / 2 = m := by omega
      rw [hm] at hpos ham_le ⊢
      rw [sub_zero, (hseq_pair m).1, norm_single_smul_fin2, abs_of_pos hpos]; exact ⟨hpos, ham_le⟩
    · have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hpos hle4 ham_le ⊢
      have h2pos : 0 < 2 * (a m) ^ 2 := by positivity
      rw [sub_zero, (hseq_pair m).2, norm_single_smul_fin2, abs_of_pos h2pos]
      exact ⟨h2pos, (by nlinarith : 2 * (a m) ^ 2 ≤ (1 / 2 : ℝ) ^ m)⟩
  have htend_zero : Filter.Tendsto (fixedPointSeq g x₀) Filter.atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hnorm_pos_and_le k).2)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by omega⟩))
  have hne_zero : ∀ k, fixedPointSeq g x₀ k ≠ 0 := fun k hk0 ↦ by
    have hp := (hnorm_pos_and_le k).1; rw [hk0, norm_zero] at hp; linarith
  refine ⟨x₀, hx₀_ball, htend_zero, hne_zero, fun lam hquad ↦ ?_⟩
  obtain ⟨_, _, _, hlim⟩ := (hasQuadraticErrorConstant_iff _ _ _).mp hquad
  have hr_even : ((fun k ↦ ‖fixedPointSeq g x₀ (k + 1) - 0‖ / ‖fixedPointSeq g x₀ k - 0‖ ^ 2) ∘
      fun m : ℕ ↦ 2 * m) = fun _ ↦ (2 : ℝ) := funext fun m ↦ by
    have ham_pos := (ha_bounds m).1; change _ / _ = _
    rw [sub_zero, sub_zero, (hseq_pair m).1, (hseq_pair m).2, norm_single_smul_fin2,
      norm_single_smul_fin2, abs_of_pos (by positivity : 0 < 2 * (a m) ^ 2), abs_of_pos ham_pos]
    field_simp [ham_pos.ne']
  have hr_odd : ((fun k ↦ ‖fixedPointSeq g x₀ (k + 1) - 0‖ / ‖fixedPointSeq g x₀ k - 0‖ ^ 2) ∘
      fun m : ℕ ↦ 2 * m + 1) = fun _ ↦ (1 : ℝ) := funext fun m ↦ by
    have ham_pos := (ha_bounds m).1; change _ / _ = _
    rw [sub_zero, sub_zero, show (2 * m + 1) + 1 = 2 * (m + 1) by omega,
      (hseq_pair (m + 1)).1, (hseq_pair m).2, ha_succ, norm_single_smul_fin2,
      norm_single_smul_fin2, abs_of_pos (by positivity : 0 < 4 * (a m) ^ 4),
      abs_of_pos (by positivity : 0 < 2 * (a m) ^ 2)]
    field_simp [ham_pos.ne']; ring
  have h2 := hlim.comp (Filter.tendsto_atTop_atTop (f := fun m : ℕ ↦ 2 * m) |>.mpr
    fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have h1 := hlim.comp (Filter.tendsto_atTop_atTop (f := fun m : ℕ ↦ 2 * m + 1) |>.mpr
    fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  rw [hr_even] at h2; rw [hr_odd] at h1
  linarith [tendsto_nhds_unique h2 tendsto_const_nhds, tendsto_nhds_unique h1 tendsto_const_nhds]

end ErrataCounterexamples

end Papers.arxiv_2103_14774
