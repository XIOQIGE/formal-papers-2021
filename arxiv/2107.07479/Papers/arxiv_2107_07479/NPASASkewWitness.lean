module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.GlobalConvergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Deterministic Outer Witness for Coupled Modified-PASA + NPASA (`skewBoxNLP`)

Concrete smooth compact box-constrained nonlinear program `skewBoxNLP` on `[0, 1]^2` verifying
joint satisfiability of all hypotheses of `NPASACoupledRun.ofInitial` while deterministically
eliminating `.innerStall`: along any feasible point `1 / 4 ≤ x_1 ≤ 1 / 2`, and the linear gradient
term `∂f/∂x_1 = x_1 + 10` bounds `(G1)`/`(G2)` subproblem stationary points away from `h(x) = 0`,
forcing `NPASACoupledRun.ofInitial` from `x_0 = (0, 0)` to return `.outer T` with `0 < E_1(T_0)`,
`(H1)` on every Phase 1 call, `(H2)` (`HasLICQ`) at every subsequential limit point, and
`liminf_{k → ∞} E_1 = 0` under standard Lean axioms.

## Main declarations

- `skewBoxNLP`, `skewBoxNLP_def`: concrete $C^\infty$ box-constrained nonlinear program on
  `[0, 1]^2` with objective `f(x) = (1 / 2)(x_0 + 1 / 2)^2 + (1 / 2)x_1^2 + 10 x_1` and equality
  constraint `h(x) = [x_0^2 / 4 + x_1 - 1 / 2]`.
- `exists_outer_npasaCoupledRun_skewBoxNLP`: deterministic `.outer T` non-vacuity theorem proving
  `NPASACoupledRun.ofInitial ... = .outer T`, `HasLICQ` on `skewBoxNLP.feasibleSet`,
  strict-complementarity / SOSC at its KKT point `((1, 1 / 4), [-41 / 4], [29 / 8, 0, 0, 0])`,
  `(H1)`, `(H2)`, and `liminf_{k → ∞} E_1 = 0`.
-/

public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

section SkewWitness

private def skewVec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]

/-- Smooth box-constrained nonlinear program on `Ω = [0, 1]²` (`n = 2, ℓ = 1, m = 4`) with
objective `f(x) = (1/2)(x₀ + 1/2)² + (1/2)x₁² + 10 x₁` and equality constraint
`h(x) = [x₀²/4 + x₁ - 1/2]`. Along any feasible point `1/4 ≤ x₁ ≤ 1/2`, keeping `(G1)`/`(G2)`
subproblem stationary points bounded away from `h = 0` so `NPASACoupledRun.ofInitial` never stalls
in Phase 1 and deterministically returns an infinite `.outer T` trace. -/
def skewBoxNLP : NLProblem 2 1 4 where
  f x := (1 / 2 : ℝ) * (x 0 + 1 / 2) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 10 * x 1
  h x := WithLp.toLp 2 ![x 0 ^ 2 / 4 + x 1 - 1 / 2]
  A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
  b := WithLp.toLp 2 ![1, 1, 0, 0]

/-- Definitional unfolding of `skewBoxNLP`. -/
theorem skewBoxNLP_def :
    skewBoxNLP =
      { f := fun x ↦ (1 / 2 : ℝ) * (x 0 + 1 / 2) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 10 * x 1
        h := fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 / 4 + x 1 - 1 / 2]
        A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
        b := WithLp.toLp 2 ![1, 1, 0, 0] } := by rfl

private lemma skewBoxNLP_r_apply (x : EuclideanSpace ℝ (Fin 2)) :
    skewBoxNLP.r x = WithLp.toLp 2 ![x 0 - 1, x 1 - 1, -x 0, -x 1] := by
  ext j; rw [NLProblem.r_apply]
  fin_cases j <;> simp [skewBoxNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_skewBoxNLP_omega_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ skewBoxNLP.omega ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [NLProblem.mem_omega_iff, skewBoxNLP_r_apply]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> dsimp <;> linarith

private lemma skewBoxNLP_omega_nonempty : skewBoxNLP.omega.Nonempty :=
  ⟨skewVec2 1 (1 / 4), (mem_skewBoxNLP_omega_iff _).2 <| by dsimp [skewVec2]; norm_num⟩

private lemma isCompact_skewBoxNLP_omega : IsCompact skewBoxNLP.omega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    skewBoxNLP.isClosed_omega fun x hx ↦ ?_
  obtain ⟨h0, h1, h2, h3⟩ := (mem_skewBoxNLP_omega_iff x).1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).1 hsq

private lemma contDiff_skewBoxNLP_f : ContDiff ℝ ⊤ skewBoxNLP.f := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : skewBoxNLP.f = fun x ↦
      (1 / 2 : ℝ) * ((c₀ x + 1 / 2) * (c₀ x + 1 / 2)) +
        (1 / 2 : ℝ) * (c₁ x * c₁ x) + 10 * c₁ x :=
    funext fun x ↦ by dsimp [skewBoxNLP, c₀, c₁]; ring
  rw [heq]
  have hc0a : ContDiff ℝ ⊤ (fun x ↦ c₀ x + (1 / 2 : ℝ)) := c₀.contDiff.add contDiff_const
  exact ((contDiff_const.mul (hc0a.mul hc0a)).add
    (contDiff_const.mul (c₁.contDiff.mul c₁.contDiff))).add (contDiff_const.mul c₁.contDiff)

private lemma contDiff_skewBoxNLP_h : ContDiff ℝ ⊤ skewBoxNLP.h := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : skewBoxNLP.h = fun x ↦
      ((1 / 4 : ℝ) * (c₀ x * c₀ x) + c₁ x - 1 / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [skewBoxNLP, c₀, c₁, sq]; ring
  rw [heq]
  exact (((contDiff_const.mul (c₀.contDiff.mul c₀.contDiff)).add c₁.contDiff).sub
    contDiff_const).smul contDiff_const

private lemma gradient_skewBoxNLP_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ skewBoxNLP.f x = skewVec2 (x 0 + 1 / 2) (x 1 + 10) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hadd₀ : HasFDerivAt (fun y ↦ c₀ y + 1 / 2) c₀ x := c₀.hasFDerivAt.add_const (1 / 2 : ℝ)
  have hfd := (((hadd₀.mul hadd₀).const_mul (1 / 2 : ℝ)).add
    ((c₁.hasFDerivAt.mul c₁.hasFDerivAt).const_mul (1 / 2 : ℝ))).add
    (c₁.hasFDerivAt.const_mul (10 : ℝ))
  have hfd_f : HasFDerivAt skewBoxNLP.f _ x :=
    hfd.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [skewBoxNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd_f.congr_fderiv ?_)).gradient
  ext dx
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  dsimp [skewVec2, c₀, c₁]; ring

private lemma gradient_skewBoxNLP_hComp0 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (skewBoxNLP.hComp 0) x = skewVec2 (x 0 / 2) 1 := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd₀ : HasFDerivAt c₀ c₀ x := c₀.hasFDerivAt
  have hfd₁ : HasFDerivAt c₁ c₁ x := c₁.hasFDerivAt
  have hfd := (((hfd₀.mul hfd₀).const_mul (1 / 4 : ℝ)).add hfd₁).sub_const (1 / 2 : ℝ)
  have hfd_h : HasFDerivAt (skewBoxNLP.hComp 0) _ x :=
    hfd.congr_of_eventuallyEq (.of_forall fun y ↦ by
      rw [NLProblem.hComp_apply]; dsimp [skewBoxNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd_h.congr_fderiv ?_)).gradient
  ext dx
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  dsimp [skewVec2, c₀, c₁]; ring

private lemma lagrangianGradX_skewBoxNLP (x : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) (μ : EuclideanSpace ℝ (Fin 4)) :
    skewBoxNLP.lagrangianGradX x lam μ =
      skewVec2 ((x 0 + 1 / 2) + (x 0 / 2) * lam 0 + (μ 0 - μ 2))
        ((x 1 + 10) + lam 0 + (μ 1 - μ 3)) := by
  have hf_diff : Differentiable ℝ skewBoxNLP.f :=
    (contDiff_skewBoxNLP_f.of_le (by simp)).differentiable one_ne_zero
  have hh_diff : Differentiable ℝ skewBoxNLP.h :=
    (contDiff_skewBoxNLP_h.of_le (by simp)).differentiable one_ne_zero
  rw [skewBoxNLP.lagrangianGradX_eq lam μ (hf_diff x) (hh_diff x)]
  ext j
  rw [gradient_skewBoxNLP_f, skewBoxNLP.jacobianHTranspose_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    gradient_skewBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases j <;>
    (dsimp [skewBoxNLP, skewVec2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

private lemma hasLICQ_skewBoxNLP_of_feasible {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ skewBoxNLP.feasibleSet) : skewBoxNLP.HasLICQ x := by
  obtain ⟨hω, hh0⟩ := (skewBoxNLP.mem_feasibleSet_iff).1 hx
  obtain ⟨hx0_nn, hx0_le1, _, _⟩ := (mem_skewBoxNLP_omega_iff x).1 hω
  have hcurve : x 0 ^ 2 / 4 + x 1 - 1 / 2 = 0 := by
    simpa [skewBoxNLP] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hh0
  have hx0_sq : x 0 ^ 2 ≤ 1 := by nlinarith
  have hx1_ge : 1 / 4 ≤ x 1 := by linarith
  have hx1_le : x 1 ≤ 1 / 2 := by nlinarith [sq_nonneg (x 0)]
  have h1_inact : (1 : Fin 4) ∉ skewBoxNLP.activeSet x := by
    rw [skewBoxNLP.mem_activeSet_iff, skewBoxNLP_r_apply]; dsimp; linarith
  have h3_inact : (3 : Fin 4) ∉ skewBoxNLP.activeSet x := by
    rw [skewBoxNLP.mem_activeSet_iff, skewBoxNLP_r_apply]; dsimp; linarith
  rw [skewBoxNLP.hasLICQ_iff_forall_eq_zero]
  intro lam μ hsupp hcomb
  have hμ1 : μ 1 = 0 := hsupp 1 h1_inact
  have hμ3 : μ 3 = 0 := hsupp 3 h3_inact
  have hcomb0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
  have hcomb1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
  rw [skewBoxNLP.jacobianHTranspose_def] at hcomb0 hcomb1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    gradient_skewBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, hμ1, hμ3] at hcomb0 hcomb1
  dsimp [skewBoxNLP, skewVec2] at hcomb0 hcomb1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb0 hcomb1
  have hlam0 : lam 0 = 0 := by linarith
  rw [hlam0, zero_mul, zero_add] at hcomb0
  have hμ02 : μ 0 = μ 2 := by linarith
  by_cases hx0_zero : x 0 = 0
  · have h0_inact : (0 : Fin 4) ∉ skewBoxNLP.activeSet x := by
      rw [skewBoxNLP.mem_activeSet_iff, skewBoxNLP_r_apply]; dsimp; linarith
    have hμ0 : μ 0 = 0 := hsupp 0 h0_inact
    have hμ2 : μ 2 = 0 := by linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; exact hlam0
    · ext j; fin_cases j <;> assumption
  · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hx0_zero)
    have h2_inact : (2 : Fin 4) ∉ skewBoxNLP.activeSet x := by
      rw [skewBoxNLP.mem_activeSet_iff, skewBoxNLP_r_apply]; dsimp; linarith
    have hμ2 : μ 2 = 0 := hsupp 2 h2_inact
    have hμ0 : μ 0 = 0 := by linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; exact hlam0
    · ext j; fin_cases j <;> assumption

private lemma skewBoxNLP_no_inner_stall {hne : skewBoxNLP.omega.Nonempty}
    {ν : EuclideanSpace ℝ (Fin 1)} {q θ : ℝ} (hν : ‖ν‖ ≤ 1) (hq : 1 ≤ q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (Tsub : ModifiedPASATrace skewBoxNLP hne ν q)
    (hG1G2 : Tsub.SubproblemG1G2) :
    ∃ i : ℕ, 1 ≤ i ∧
      skewBoxNLP.errorMult0 (Tsub.u i) (ν + (2 * q) • skewBoxNLP.h (Tsub.u i))
        (skewBoxNLP.pasaMultiplier hne q ν (Tsub.u i) 1) ≤ θ * skewBoxNLP.errorCon (Tsub.u i) := by
  obtain ⟨Lmin, dMax, κ, hG1, hG2⟩ := hG1G2
  let δh : ℝ := min (1 / 8 : ℝ) (1 / (2 * q))
  have hδh_pos : 0 < δh := lt_min (by norm_num) (div_pos one_pos (by linarith))
  have hδh_le1 : δh ≤ 1 / 8 := min_le_left _ _
  have hδh_le2 : δh ≤ 1 / (2 * q) := min_le_right _ _
  have hτ_pos : 0 < θ * δh ^ 2 := mul_pos hθ0 (sq_pos_of_pos hδh_pos)
  obtain ⟨i, hi_lt, hi1⟩ :=
    ((Tsub.frequently_errorMult0_lt hG1 hG2 hτ_pos).and_eventually (eventually_ge_atTop 1)).exists
  let u := Tsub.u i
  let μ := skewBoxNLP.pasaMultiplier hne q ν u 1
  have hu_ω : u ∈ skewBoxNLP.omega := Tsub.mem_omega hG1 hG2 hi1
  obtain ⟨hu0_nn, hu0_le1, hu1_nn, hu1_le1⟩ := (mem_skewBoxNLP_omega_iff u).1 hu_ω
  have hν_sq : (ν 0) ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg ν) zero_le_one).2 hν
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow] at h
  have hν_bds : -1 ≤ ν 0 ∧ ν 0 ≤ 1 := abs_le.1 (by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; exact hν_sq)
  have hτ_lt_half : θ * δh ^ 2 < 1 / 2 := by
    have hsq : δh ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hδh_pos.le hδh_le1 2
    nlinarith
  have hh_gt : δh < ‖skewBoxNLP.h u‖ := by
    by_contra hle
    push Not at hle
    let h₀ : ℝ := u 0 ^ 2 / 4 + u 1 - 1 / 2
    have hh_eq : ‖skewBoxNLP.h u‖ = |h₀| := by
      have hsq : ‖skewBoxNLP.h u‖ ^ 2 = |h₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]; rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
    rw [hh_eq] at hle
    have hh0_bds : -δh ≤ h₀ ∧ h₀ ≤ δh := abs_le.1 hle
    have h2qh_ge : -1 ≤ 2 * q * h₀ := by
      have hmul : 2 * q * |h₀| ≤ 2 * q * δh :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have hprod : 2 * q * δh ≤ 2 * q * (1 / (2 * q)) :=
        mul_le_mul_of_nonneg_left hδh_le2 (by positivity)
      have h1 : 2 * q * (1 / (2 * q)) = 1 := by field_simp [(by linarith : (0 : ℝ) < q).ne']
      have habs : |2 * q * h₀| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * q)]
        exact hmul.trans (hprod.trans_eq h1)
      linarith [(abs_le.1 habs).1]
    have hu0_sq : u 0 ^ 2 ≤ 1 := by nlinarith
    have hu1_ge : 1 / 8 ≤ u 1 := by dsimp [h₀] at hh0_bds; linarith
    have hμ1 : 0 ≤ μ 1 := skewBoxNLP.pasaMultiplier_nonneg hne q ν u 1 1
    have hμ3 : 0 ≤ μ 3 := skewBoxNLP.pasaMultiplier_nonneg hne q ν u 1 3
    have hμ0 : 0 ≤ μ 0 := skewBoxNLP.pasaMultiplier_nonneg hne q ν u 1 0
    have hμ2 : 0 ≤ μ 2 := skewBoxNLP.pasaMultiplier_nonneg hne q ν u 1 2
    have hem_ge : (1 / 2 : ℝ) ≤ skewBoxNLP.errorMult0 u (ν + (2 * q) • skewBoxNLP.h u) μ := by
      rw [NLProblem.errorMult0_def, lagrangianGradX_skewBoxNLP, skewBoxNLP_r_apply,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      dsimp [skewBoxNLP, skewVec2]
      change _ ≤ (u 0 + 1 / 2 + u 0 / 2 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2)) ^ 2 +
          (u 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3)) ^ 2 -
          ((u 0 - 1) * μ 0 + (u 1 - 1) * μ 1 + -u 0 * μ 2 + -u 1 * μ 3)
      let g₀ := u 0 + 1 / 2 + u 0 / 2 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2)
      let g₁ := u 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3)
      have h_eq : (u 0 + 1 / 2 + u 0 / 2 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2)) ^ 2 +
          (u 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3)) ^ 2 -
          ((u 0 - 1) * μ 0 + (u 1 - 1) * μ 1 + -u 0 * μ 2 + -u 1 * μ 3) =
          g₀ ^ 2 + g₁ ^ 2 + μ 0 * (1 - u 0) + μ 1 * (1 - u 1) + μ 2 * u 0 + μ 3 * u 1 := by
        dsimp [g₀, g₁]; ring
      rw [h_eq]
      have hr0_nn : 0 ≤ μ 0 * (1 - u 0) := mul_nonneg hμ0 (by linarith)
      have hr1_nn : 0 ≤ μ 1 * (1 - u 1) := mul_nonneg hμ1 (by linarith)
      have hr2_nn : 0 ≤ μ 2 * u 0 := mul_nonneg hμ2 hu0_nn
      have hr3_nn : 0 ≤ μ 3 * u 1 := mul_nonneg hμ3 hu1_nn
      have hcore : 1 / 2 ≤ g₁ ^ 2 + μ 3 * u 1 := by
        by_cases hg₁ : 4 ≤ g₁
        · have h16 : 16 ≤ g₁ ^ 2 := by nlinarith only [hg₁]
          linarith only [h16, hr3_nn]
        · push Not at hg₁
          have hg₁_def : g₁ = u 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3) := rfl
          have hμ3_ge : 4 ≤ μ 3 := by linarith only [hg₁, hg₁_def, hu1_ge, hν_bds.1, h2qh_ge, hμ1]
          have hmul3 : 1 / 2 ≤ μ 3 * u 1 := by nlinarith only [hμ3_ge, hu1_ge]
          linarith only [hmul3, sq_nonneg g₁]
      linarith only [hcore, sq_nonneg g₀, hr0_nn, hr1_nn, hr2_nn, hr3_nn]
    linarith only [hi_lt, hτ_lt_half, hem_ge]
  have hec_gt : δh ^ 2 < skewBoxNLP.errorCon u := by
    rw [skewBoxNLP.errorCon_def]
    exact pow_lt_pow_left₀ hh_gt hδh_pos.le two_ne_zero
  exact ⟨i, hi1, (hi_lt.trans (mul_lt_mul_of_pos_left hec_gt hθ0)).le⟩

private lemma norm_h_le_div_q_of_globalStep_skewBoxNLP
    {x : EuclideanSpace ℝ (Fin 2)} {ν : EuclideanSpace ℝ (Fin 1)}
    {μ : EuclideanSpace ℝ (Fin 4)} {q : ℝ}
    (hx : x ∈ skewBoxNLP.omega) (hν : ‖ν‖ ≤ 1) (hq : 0 < q)
    (hD : (x, ν + (2 * q) • skewBoxNLP.h x, μ) ∈ skewBoxNLP.domainD0)
    (hem : skewBoxNLP.errorMult0 x (ν + (2 * q) • skewBoxNLP.h x) μ ≤
      (1 / 2) * skewBoxNLP.errorCon x) :
    ‖skewBoxNLP.h x‖ ≤ 7 / q := by
  obtain ⟨hx0_nn, hx0_le1, hx1_nn, hx1_le1⟩ := (mem_skewBoxNLP_omega_iff x).1 hx
  have hμ0 : 0 ≤ μ 0 := hD.2 0
  have hμ1 : 0 ≤ μ 1 := hD.2 1
  have hμ2 : 0 ≤ μ 2 := hD.2 2
  have hμ3 : 0 ≤ μ 3 := hD.2 3
  have hν_sq : (ν 0) ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg ν) zero_le_one).2 hν
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow] at h
  have hν_bds : -1 ≤ ν 0 ∧ ν 0 ≤ 1 := abs_le.1 (by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; exact hν_sq)
  let h₀ : ℝ := x 0 ^ 2 / 4 + x 1 - 1 / 2
  have hh_norm_sq : ‖skewBoxNLP.h x‖ ^ 2 = h₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; rfl
  have hh_norm : ‖skewBoxNLP.h x‖ = |h₀| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [hh_norm_sq, sq_abs])
  have hx0_sq : x 0 ^ 2 ≤ 1 := by nlinarith
  have hh0_bds : -1 ≤ h₀ ∧ h₀ ≤ 1 := ⟨by dsimp [h₀]; linarith [sq_nonneg (x 0)],
    by dsimp [h₀]; linarith⟩
  have hec_le : skewBoxNLP.errorCon x ≤ 1 := by
    rw [skewBoxNLP.errorCon_def, hh_norm_sq, ← sq_abs]
    simpa using (sq_le_sq₀ (abs_nonneg h₀) zero_le_one).2 (abs_le.2 hh0_bds)
  have hem_le : skewBoxNLP.errorMult0 x (ν + (2 * q) • skewBoxNLP.h x) μ ≤ 1 / 2 := by linarith
  rw [NLProblem.errorMult0_def, lagrangianGradX_skewBoxNLP, skewBoxNLP_r_apply,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] at hem_le
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hem_le
  dsimp [skewBoxNLP, skewVec2] at hem_le
  change (x 0 + 1 / 2 + x 0 / 2 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2)) ^ 2 +
      (x 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3)) ^ 2 -
      ((x 0 - 1) * μ 0 + (x 1 - 1) * μ 1 + -x 0 * μ 2 + -x 1 * μ 3) ≤ 1 / 2 at hem_le
  generalize hg₀ : x 0 + 1 / 2 + x 0 / 2 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2) = g₀ at hem_le
  generalize hg₁ : x 1 + 10 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3) = g₁ at hem_le
  have hr_eq : (g₀ ^ 2 + g₁ ^ 2) -
      ((x 0 - 1) * μ 0 + (x 1 - 1) * μ 1 + -x 0 * μ 2 + -x 1 * μ 3) =
      g₀ ^ 2 + g₁ ^ 2 + μ 0 * (1 - x 0) + μ 1 * (1 - x 1) + μ 2 * x 0 + μ 3 * x 1 := by ring
  rw [hr_eq] at hem_le
  have hr0_nn : 0 ≤ μ 0 * (1 - x 0) := mul_nonneg hμ0 (by linarith)
  have hr1_nn : 0 ≤ μ 1 * (1 - x 1) := mul_nonneg hμ1 (by linarith)
  have hr2_nn : 0 ≤ μ 2 * x 0 := mul_nonneg hμ2 hx0_nn
  have hr3_nn : 0 ≤ μ 3 * x 1 := mul_nonneg hμ3 hx1_nn
  have hg1_sq : g₁ ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg g₀]
  have hg1_bds : -1 ≤ g₁ ∧ g₁ ≤ 1 := abs_le.1 (by
    simpa [one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).1 (by rwa [sq_abs]))
  have hμ1_prod : μ 1 * (1 - x 1) ≤ 1 / 2 := by linarith [sq_nonneg g₀, sq_nonneg g₁]
  have hμ3_prod : μ 3 * x 1 ≤ 1 / 2 := by linarith [sq_nonneg g₀, sq_nonneg g₁]
  have hq_abs : q * |h₀| ≤ 7 := by
    by_cases hh_nn : 0 ≤ h₀
    · exfalso
      have hx1_ge : 1 / 4 ≤ x 1 := by dsimp [h₀] at hh_nn; linarith
      have hμ3_le : μ 3 ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hx1_ge hμ3
        linarith
      have hqh_nn : 0 ≤ 2 * q * h₀ := mul_nonneg (mul_nonneg two_pos.le hq.le) hh_nn
      linarith
    · push Not at hh_nn
      rw [abs_of_neg hh_nn]
      have hx1_lt : x 1 < 1 / 2 := by dsimp [h₀] at hh_nn; linarith [sq_nonneg (x 0)]
      have h1mx : (1 / 2 : ℝ) ≤ 1 - x 1 := by linarith
      have hμ1_le : μ 1 ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h1mx hμ1
        linarith
      linarith
  rw [hh_norm, le_div_iff₀' hq]
  exact hq_abs

/-- **Deterministic `.outer` coupled Modified-PASA + NPASA witness**: on the $C^\infty$ compact
program `skewBoxNLP` (`Ω = [0, 1]²`), `NPASACoupledRun.ofInitial` starting from `x₀ = (0, 0)`
eliminates `.innerStall` unconditionally (`skewBoxNLP_no_inner_stall`) and returns an infinite outer
trace `T : NPASATrace skewBoxNLP hne` (`∀ k, T.phase (k + 1) = .phaseOne`) satisfying
`0 < E_1(T.x 0, T.lam 0, T.μ 0)`, `(H1)`, `(H2)` (`HasLICQ` at every cluster point), and
`liminf_{k → ∞} E_1(T.x k, T.lam k, T.μ k) = 0`. -/
theorem exists_outer_npasaCoupledRun_skewBoxNLP :
    ∃ (hne : skewBoxNLP.omega.Nonempty) (T : NPASATrace skewBoxNLP hne),
      IsCompact skewBoxNLP.omega ∧ ContDiff ℝ ⊤ skewBoxNLP.f ∧ ContDiff ℝ ⊤ skewBoxNLP.h ∧
      (∀ x ∈ skewBoxNLP.feasibleSet, skewBoxNLP.HasLICQ x) ∧
      (∃ xStar lamStar μStar,
        skewBoxNLP.IsKKT xStar lamStar μStar ∧
        skewBoxNLP.HasLICQ xStar ∧
        skewBoxNLP.HasStrictComplementarity xStar lamStar μStar ∧
        skewBoxNLP.HasSOSC xStar lamStar μStar) ∧
      0 < skewBoxNLP.error1 (T.x 0) (T.lam 0) (T.μ 0) ∧
      (∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2) ∧
      (∀ xStar ∈ skewBoxNLP.omega, MapClusterPt xStar atTop T.x →
        skewBoxNLP.HasLICQ xStar) ∧
      (∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : x₀ ∈ skewBoxNLP.omega)
        (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Icc (1 / 2 : ℝ) 2),
        NPASACoupledRun.ofInitial skewBoxNLP hne x₀ hx₀ 0 0 (θ := 1 / 2) (φ := 2) (lamBar := 1)
          (q₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl 1 le_rfl α
          (by norm_num) hα (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) = .outer T) ∧
      Filter.liminf (fun k ↦ skewBoxNLP.error1 (T.x k) (T.lam k) (T.μ k)) atTop = 0 := by
  let hne : skewBoxNLP.omega.Nonempty := skewBoxNLP_omega_nonempty
  have hcomp : IsCompact skewBoxNLP.omega := isCompact_skewBoxNLP_omega
  have hf_top := contDiff_skewBoxNLP_f
  have hh_top := contDiff_skewBoxNLP_h
  have hf_diff : Differentiable ℝ skewBoxNLP.f :=
    (hf_top.of_le (by simp)).differentiable one_ne_zero
  have hh_diff : Differentiable ℝ skewBoxNLP.h :=
    (hh_top.of_le (by simp)).differentiable one_ne_zero
  have hf_c1 : ∀ z ∈ skewBoxNLP.omega, ContDiffAt ℝ 1 skewBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c1 : ∀ z ∈ skewBoxNLP.omega, ContDiffAt ℝ 1 skewBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  have hf_c2 : ∀ z ∈ skewBoxNLP.omega, ContDiffAt ℝ 2 skewBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ skewBoxNLP.omega, ContDiffAt ℝ 2 skewBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  let xStar : EuclideanSpace ℝ (Fin 2) := skewVec2 1 (1 / 4)
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-41 / 4]
  let μStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![29 / 8, 0, 0, 0]
  have hxStar_ω : xStar ∈ skewBoxNLP.omega :=
    (mem_skewBoxNLP_omega_iff xStar).2 (by dsimp [xStar, skewVec2]; norm_num)
  have hhStar0 : skewBoxNLP.h xStar = 0 := by
    ext i; fin_cases i; dsimp [skewBoxNLP, xStar, skewVec2]; norm_num
  have hxStar_feas : xStar ∈ skewBoxNLP.feasibleSet :=
    (skewBoxNLP.mem_feasibleSet_iff).2 ⟨hxStar_ω, hhStar0⟩
  have hkkt : skewBoxNLP.IsKKT xStar lamStar μStar := by
    rw [skewBoxNLP.isKKT_iff, skewBoxNLP.lagrangianGradX_eq lamStar μStar (hf_diff xStar)
      (hh_diff xStar)]
    refine ⟨?_, hhStar0, hxStar_ω, ?_, ?_⟩
    · ext j
      rw [gradient_skewBoxNLP_f, skewBoxNLP.jacobianHTranspose_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_skewBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases j <;> (dsimp [skewBoxNLP, xStar, lamStar, μStar, skewVec2]; norm_num)
    · intro j; fin_cases j <;> (dsimp [μStar]; norm_num)
    · intro j
      rw [skewBoxNLP_r_apply]
      fin_cases j <;> (dsimp [xStar, μStar, skewVec2]; norm_num)
  have hscs : skewBoxNLP.HasStrictComplementarity xStar lamStar μStar := by
    rw [skewBoxNLP.hasStrictComplementarity_iff]
    refine ⟨hkkt, fun j ↦ ?_⟩
    rw [skewBoxNLP_r_apply]
    fin_cases j <;> (dsimp [xStar, μStar, skewVec2]; norm_num)
  have hsosc : skewBoxNLP.HasSOSC xStar lamStar μStar := by
    rw [skewBoxNLP.hasSOSC_iff]
    intro w hw hw_ne
    exfalso
    obtain ⟨hw_h, hw_pos, _⟩ := (skewBoxNLP.mem_criticalCone_iff).1 hw
    have hw0 := hw_h 0
    rw [gradient_skewBoxNLP_hComp0, EuclideanSpace.inner_eq_star_dotProduct] at hw0
    simp only [star_trivial, dotProduct, Fin.sum_univ_two] at hw0
    have hact0 : (0 : Fin 4) ∈ skewBoxNLP.activeSet xStar := by
      rw [skewBoxNLP.mem_activeSet_iff, skewBoxNLP_r_apply]
      dsimp [xStar, skewVec2]; norm_num
    have hμ0_pos : 0 < μStar 0 := by dsimp [μStar]; norm_num
    have hw0_pos := hw_pos 0 hact0 hμ0_pos
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw0_pos
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, NLProblem.row_apply] at hw0_pos
    dsimp [skewBoxNLP, xStar, skewVec2] at hw0 hw0_pos
    have hw0z : w 0 = 0 := by linarith
    have hw1z : w 1 = 0 := by linarith
    apply hw_ne
    ext j; fin_cases j <;> simp [hw0z, hw1z]
  let x₀ : EuclideanSpace ℝ (Fin 2) := skewVec2 0 0
  have hx₀_om : x₀ ∈ skewBoxNLP.omega :=
    (mem_skewBoxNLP_omega_iff x₀).2 (by dsimp [x₀, skewVec2]; norm_num)
  let αFn : ℕ → ℝ := fun _ ↦ 1
  have hα_mem : ∀ i, αFn i ∈ Icc (1 / 2 : ℝ) 2 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let R := NPASACoupledRun.ofInitial skewBoxNLP hne x₀ hx₀_om 0 0
    (θ := 1 / 2) (φ := 2) (lamBar := 1) (q₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl 1 le_rfl αFn (by norm_num) hα_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨_, hspec⟩ := NPASACoupledRun.ofInitial_spec skewBoxNLP hne x₀ hx₀_om 0 0
    (θ := 1 / 2) (φ := 2) (lamBar := 1) (q₀ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl 1 le_rfl αFn (by norm_num) hα_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rcases hR : R with T | ⟨ν, q, Tsub, hno⟩
  · have hspec' := hspec
    have hR' := hR
    dsimp only [R] at hR'
    rw [hR'] at hspec'
    obtain ⟨hx0_eq, hlam0_eq, hμ0_eq, _, hθ_eq, _, hlamBar_eq, hph_all⟩ := hspec'
    have herr0_pos : 0 < skewBoxNLP.error1 (T.x 0) (T.lam 0) (T.μ 0) := by
      rw [hx0_eq, hlam0_eq, hμ0_eq]
      have hh0_pos : 0 < skewBoxNLP.errorCon x₀ := by
        rw [skewBoxNLP.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        dsimp [skewBoxNLP, x₀, skewVec2]; norm_num
      have hsq_pos : 0 < skewBoxNLP.error1 x₀ 0 0 ^ 2 := by
        rw [skewBoxNLP.error1_sq_eq]; linarith [skewBoxNLP.errorMult1_nonneg x₀ 0 0]
      have hnn := skewBoxNLP.error1_nonneg x₀ 0 0
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ by rw [h0] at hsq_pos; norm_num at hsq_pos)
    have hH1_T : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2 :=
      fun k h ↦ (ModifiedPASATrace.subproblemG1G2_iff _).2 <|
        skewBoxNLP.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp
          ((T.subOne k h).u 1) _ _ (T.subOne k h).αMin (T.subOne k h).αMax hf_c2 hh_c2
    have hinf1 : T.phaseOneSet.Infinite :=
      Set.infinite_of_forall_exists_gt fun M ↦
        ⟨M + 1, (NPASATrace.mem_phaseOneSet_iff T).2 ⟨Nat.succ_pos M, hph_all M⟩,
          Nat.lt_succ_self M⟩
    have hq_top : Tendsto T.q atTop atTop := T.tendsto_q_atTop_of_infinite_phaseOne hinf1
    have hh_tend0 : Tendsto (fun k ↦ skewBoxNLP.h (T.x (k + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : Tendsto (fun k ↦ (7 : ℝ) / T.q (k + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hq_top.comp (tendsto_add_atTop_nat 1))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hub
      have hν_le : ‖globalStepSafeguard 1 (T.lam k)‖ ≤ 1 := by
        simpa using norm_globalStepSafeguard_le zero_le_one (T.lam k)
      have hD_k : (T.x (k + 1), globalStepSafeguard 1 (T.lam k) +
          (2 * T.q (k + 1)) • skewBoxNLP.h (T.x (k + 1)), T.μ (k + 1)) ∈
          skewBoxNLP.domainD0 := by
        rw [← NLProblem.globalStepLam_def, ← hlamBar_eq, T.hμ_one k (hph_all k)]
        exact skewBoxNLP.globalStep_mem_domainD0 hne T.lamBar (T.q (k + 1)) (T.lam k)
          (T.mem_omega hH1_T (k + 1))
      have hem_k : skewBoxNLP.errorMult0 (T.x (k + 1))
          (globalStepSafeguard 1 (T.lam k) +
            (2 * T.q (k + 1)) • skewBoxNLP.h (T.x (k + 1))) (T.μ (k + 1)) ≤
          (1 / 2) * skewBoxNLP.errorCon (T.x (k + 1)) := by
        have hem := T.hem_one k (hph_all k)
        rw [T.hlam_one k (hph_all k), NLProblem.globalStepLam_def, hlamBar_eq, hθ_eq] at hem
        exact hem
      exact norm_h_le_div_q_of_globalStep_skewBoxNLP (T.mem_omega hH1_T (k + 1)) hν_le
        (T.q_pos (k + 1)) hD_k hem_k
    have hh_tend_all : Tendsto (fun k ↦ skewBoxNLP.h (T.x k)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).1 hh_tend0
    have hH2_T : ∀ xLim ∈ skewBoxNLP.omega, MapClusterPt xLim atTop T.x →
        skewBoxNLP.HasLICQ xLim := by
      intro xLim hxLim hcl
      have hh_zero : skewBoxNLP.h xLim = 0 := by
        by_contra hne0
        have hpos : 0 < ‖skewBoxNLP.h xLim‖ := norm_pos_iff.2 hne0
        let ε : ℝ := ‖skewBoxNLP.h xLim‖ / 2
        have hε_pos : 0 < ε := half_pos hpos
        have hU : skewBoxNLP.h ⁻¹' Metric.ball (skewBoxNLP.h xLim) ε ∈ 𝓝 xLim :=
          hh_top.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε_pos)
        have hfreq := (mapClusterPt_iff_frequently.1 hcl) _ hU
        have hev : ∀ᶠ k in atTop, ‖skewBoxNLP.h (T.x k)‖ < ε :=
          hh_tend_all.norm.eventually (Iio_mem_nhds (by simpa using hε_pos))
        obtain ⟨k, hkU, hkN⟩ := (hfreq.and_eventually hev).exists
        have hdist : ‖skewBoxNLP.h (T.x k) - skewBoxNLP.h xLim‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hkU
        have htri : ‖skewBoxNLP.h xLim‖ ≤
            ‖skewBoxNLP.h (T.x k)‖ + ‖skewBoxNLP.h (T.x k) - skewBoxNLP.h xLim‖ := by
          simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (skewBoxNLP.h xLim)
            (skewBoxNLP.h (T.x k))
        dsimp [ε] at hdist hkN; linarith
      exact hasLICQ_skewBoxNLP_of_feasible ((skewBoxNLP.mem_feasibleSet_iff).2 ⟨hxLim, hh_zero⟩)
    exact ⟨hne, T, hcomp, hf_top, hh_top, fun _ hx ↦ hasLICQ_skewBoxNLP_of_feasible hx,
      ⟨xStar, lamStar, μStar, hkkt, hasLICQ_skewBoxNLP_of_feasible hxStar_feas, hscs, hsosc⟩,
      herr0_pos, hH1_T, hH2_T, ⟨x₀, hx₀_om, αFn, hα_mem, hR⟩,
      (T.liminf_error1_eq_zero hcomp hf_c1 hh_c1 hH1_T hH2_T).2.2⟩
  · exfalso
    have hspec' := hspec
    have hR' := hR
    dsimp only [R] at hR'
    rw [hR'] at hspec'
    obtain ⟨_, hq1, ⟨lamPrev, rfl⟩, _, hθ1_eq⟩ := hspec'
    have hν_le : ‖globalStepSafeguard 1 lamPrev‖ ≤ 1 := by
      simpa using norm_globalStepSafeguard_le zero_le_one lamPrev
    have hG1G2 : Tsub.SubproblemG1G2 := (ModifiedPASATrace.subproblemG1G2_iff _).2 <|
      skewBoxNLP.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp (Tsub.u 1) _ q
        Tsub.αMin Tsub.αMax hf_c2 hh_c2
    obtain ⟨i, hi1, hle⟩ := skewBoxNLP_no_inner_stall hν_le hq1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) Tsub hG1G2
    have hlt := hno i hi1
    rw [hθ1_eq] at hlt
    linarith

end SkewWitness

end Papers.arxiv_2107_07479
