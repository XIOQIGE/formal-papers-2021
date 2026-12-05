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
# Intended-Domain Joint Non-Vacuity Witnesses for NPASA

Concrete nonlinearly constrained $C^\infty$ optimization problem `nonlinearBoxNLP` on the compact
unit box `[0, 1]^2`, verifying joint satisfiability of all hypotheses of the error-bound,
smoothness, Phase One `(G1)`/`(G2)`, Local Step (`LocalStepTrace`), outer `NPASATrace`, and
coupled Modified-PASA + NPASA (`NPASACoupledRun`) global convergence theorems in Diffenderfer and
Hager (`arXiv:2107.07479v1`) under standard Lean axioms. (A second program `skewBoxNLP` whose
geometry eliminates `.innerStall` deterministically is formalized in `NPASASkewWitness`.)

## Main declarations

- `nonlinearBoxNLP`, `nonlinearBoxNLP_def`: concrete $C^\infty$ nonlinear program on `[0, 1]^2`
  with objective `f(x) = (1 / 2)(x_0 - 1 / 2)^2 + (1 / 2)x_1^2 + x_1` and nonlinear equality
  constraint `h(x) = [x_0^2 + x_1 - 1 / 4]`.
- `exists_npasaTrace_nonlinearBoxNLP`: joint non-vacuity witness establishing compactness and
  nonemptiness of `Ω = [0, 1]^2`, $C^\infty$ data, `HasLICQ` on the entire feasible set, a KKT
  solution satisfying `HasStrictComplementarity` and `HasSOSC`, and an explicit infinite
  `NPASATrace` (with concrete `ModifiedPASATrace.ofInitial` subproblem traces) starting from
  infeasible `x_0 = (0, 0)` satisfying `(H1)`, `(H2)`, and `liminf_{k → ∞} E_1 = 0`.
- `exists_localStepTrace_nonlinearBoxNLP`: explicit nontrivial `LocalStepTrace` (`kC = 1`, `kM = 1`)
  on `nonlinearBoxNLP` starting from `x = (0, 3 / 4)` with `w 1 ≠ w 0` and `z 1 ≠ z 0`.
- `exists_npasaCoupledRun_nonlinearBoxNLP`: explicit coupled two-level Modified-PASA + NPASA run
  `NPASACoupledRun.ofInitial` on `nonlinearBoxNLP` from `x_0 = (0, 0)` satisfying non-stationarity,
  `(H1)`, `(H2)`, and `liminf_{k → ∞} E_1 = 0`.
-/

public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### Intended-Domain Joint Non-Vacuity Program on `[0, 1]²` -/

section NonVacuityProgram

private def boxVec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]

/-- Smooth nonlinearly constrained optimization problem on the compact unit box `Ω = [0, 1]²`
(`n = 2, ℓ = 1, m = 4`) with objective `f(x) = (1/2)(x₀ - 1/2)² + (1/2)x₁² + x₁` and nonlinear
equality constraint `h(x) = [x₀² + x₁ - 1/4]`, attaining its unique KKT solution at
`x^* = (1/2, 0)` with `λ^* = [0]` and `μ^* = [0, 0, 0, 1]`. -/
def nonlinearBoxNLP : NLProblem 2 1 4 where
  f x := (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + x 1
  h x := WithLp.toLp 2 ![x 0 ^ 2 + x 1 - 1 / 4]
  A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
  b := WithLp.toLp 2 ![1, 1, 0, 0]

/-- Definitional unfolding of `nonlinearBoxNLP`. -/
theorem nonlinearBoxNLP_def :
    nonlinearBoxNLP =
      { f := fun x ↦ (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + x 1
        h := fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 + x 1 - 1 / 4]
        A := Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
        b := WithLp.toLp 2 ![1, 1, 0, 0] } := by rfl

private lemma nonlinearBoxNLP_r_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearBoxNLP.r x = WithLp.toLp 2 ![x 0 - 1, x 1 - 1, -x 0, -x 1] := by
  ext j; rw [NLProblem.r_apply]
  fin_cases j <;> simp [nonlinearBoxNLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_nonlinearBoxNLP_omega_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nonlinearBoxNLP.omega ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [NLProblem.mem_omega_iff, nonlinearBoxNLP_r_apply]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩ j; fin_cases j <;> dsimp <;> linarith

private lemma nonlinearBoxNLP_omega_nonempty : nonlinearBoxNLP.omega.Nonempty :=
  ⟨boxVec2 (1 / 2) 0, (mem_nonlinearBoxNLP_omega_iff _).2 <| by dsimp [boxVec2]; norm_num⟩

private lemma isCompact_nonlinearBoxNLP_omega : IsCompact nonlinearBoxNLP.omega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    nonlinearBoxNLP.isClosed_omega fun x hx ↦ ?_
  obtain ⟨h0, h1, h2, h3⟩ := (mem_nonlinearBoxNLP_omega_iff x).1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).1 hsq

private lemma contDiff_nonlinearBoxNLP_f : ContDiff ℝ ⊤ nonlinearBoxNLP.f := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : nonlinearBoxNLP.f = fun x ↦
      (1 / 2 : ℝ) * ((c₀ x - 1 / 2) * (c₀ x - 1 / 2)) + (1 / 2 : ℝ) * (c₁ x * c₁ x) + c₁ x :=
    funext fun x ↦ by dsimp [nonlinearBoxNLP, c₀, c₁]; ring
  rw [heq]
  have hc0s : ContDiff ℝ ⊤ (fun x ↦ c₀ x - (1 / 2 : ℝ)) := c₀.contDiff.sub contDiff_const
  exact ((contDiff_const.mul (hc0s.mul hc0s)).add
    (contDiff_const.mul (c₁.contDiff.mul c₁.contDiff))).add c₁.contDiff

private lemma contDiff_nonlinearBoxNLP_h : ContDiff ℝ ⊤ nonlinearBoxNLP.h := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : nonlinearBoxNLP.h = fun x ↦
      (c₀ x * c₀ x + c₁ x - 1 / 4) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [nonlinearBoxNLP, c₀, c₁, sq]
  rw [heq]
  exact (((c₀.contDiff.mul c₀.contDiff).add c₁.contDiff).sub contDiff_const).smul contDiff_const

private lemma gradient_nonlinearBoxNLP_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ nonlinearBoxNLP.f x = boxVec2 (x 0 - 1 / 2) (x 1 + 1) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd₀ : HasFDerivAt c₀ c₀ x := c₀.hasFDerivAt
  have hfd₁ : HasFDerivAt c₁ c₁ x := c₁.hasFDerivAt
  have hsub₀ : HasFDerivAt (fun y ↦ c₀ y - 1 / 2) c₀ x := hfd₀.sub_const (1 / 2 : ℝ)
  have hfd := (((hsub₀.mul hsub₀).const_mul (1 / 2 : ℝ)).add
    ((hfd₁.mul hfd₁).const_mul (1 / 2 : ℝ))).add hfd₁
  have hfd_f : HasFDerivAt nonlinearBoxNLP.f _ x :=
    hfd.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp [nonlinearBoxNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd_f.congr_fderiv ?_)).gradient
  ext dx
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  dsimp [boxVec2, c₀, c₁]; ring

private lemma gradient_nonlinearBoxNLP_hComp0 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nonlinearBoxNLP.hComp 0) x = boxVec2 (2 * x 0) 1 := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd₀ : HasFDerivAt c₀ c₀ x := c₀.hasFDerivAt
  have hfd₁ : HasFDerivAt c₁ c₁ x := c₁.hasFDerivAt
  have hfd := ((hfd₀.mul hfd₀).add hfd₁).sub_const (1 / 4 : ℝ)
  have hfd_h : HasFDerivAt (nonlinearBoxNLP.hComp 0) _ x :=
    hfd.congr_of_eventuallyEq (.of_forall fun y ↦ by
      rw [NLProblem.hComp_apply]; dsimp [nonlinearBoxNLP, c₀, c₁]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd_h.congr_fderiv ?_)).gradient
  ext dx
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  dsimp [boxVec2, c₀, c₁]; ring

private lemma hasLICQ_nonlinearBoxNLP_of_feasible {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonlinearBoxNLP.feasibleSet) : nonlinearBoxNLP.HasLICQ x := by
  obtain ⟨hω, hh0⟩ := (nonlinearBoxNLP.mem_feasibleSet_iff).1 hx
  obtain ⟨hx0_nn, _, _, _⟩ := (mem_nonlinearBoxNLP_omega_iff x).1 hω
  have hcurve : x 0 ^ 2 + x 1 - 1 / 4 = 0 := by
    simpa [nonlinearBoxNLP] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hh0
  have hx0_lt1 : x 0 < 1 := by
    have hx1_nn : 0 ≤ x 1 := ((mem_nonlinearBoxNLP_omega_iff x).1 hω).2.2.1
    nlinarith
  have hx1_lt1 : x 1 < 1 := by nlinarith [sq_nonneg (x 0)]
  have h0_inact : (0 : Fin 4) ∉ nonlinearBoxNLP.activeSet x := by
    rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]; dsimp; linarith
  have h1_inact : (1 : Fin 4) ∉ nonlinearBoxNLP.activeSet x := by
    rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]; dsimp; linarith
  rw [nonlinearBoxNLP.hasLICQ_iff_forall_eq_zero]
  intro lam μ hsupp hcomb
  have hμ0 : μ 0 = 0 := hsupp 0 h0_inact
  have hμ1 : μ 1 = 0 := hsupp 1 h1_inact
  have hgrad := gradient_nonlinearBoxNLP_hComp0 x
  have hcomb0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomb
  have hcomb1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcomb
  rw [nonlinearBoxNLP.jacobianHTranspose_def] at hcomb0 hcomb1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hgrad,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, hμ0, hμ1] at hcomb0 hcomb1
  dsimp [nonlinearBoxNLP, boxVec2] at hcomb0 hcomb1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcomb0 hcomb1
  by_cases hx0_zero : x 0 = 0
  · have hx1_pos : x 1 = 1 / 4 := by nlinarith
    have h3_inact : (3 : Fin 4) ∉ nonlinearBoxNLP.activeSet x := by
      rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]; dsimp; linarith
    have hμ3 : μ 3 = 0 := hsupp 3 h3_inact
    have hlam0 : lam 0 = 0 := by linarith
    have hμ2 : μ 2 = 0 := by rw [hx0_zero] at hcomb0; linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; exact hlam0
    · ext j; fin_cases j <;> assumption
  · have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hx0_zero)
    have h2_inact : (2 : Fin 4) ∉ nonlinearBoxNLP.activeSet x := by
      rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]; dsimp; linarith
    have hμ2 : μ 2 = 0 := hsupp 2 h2_inact
    have hlam0 : lam 0 = 0 := by nlinarith
    have hμ3 : μ 3 = 0 := by linarith
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; exact hlam0
    · ext j; fin_cases j <;> assumption

private lemma differentiable_nonlinearBoxNLP_f : Differentiable ℝ nonlinearBoxNLP.f :=
  (contDiff_nonlinearBoxNLP_f.of_le (by simp)).differentiable one_ne_zero

private lemma differentiable_nonlinearBoxNLP_h : Differentiable ℝ nonlinearBoxNLP.h :=
  (contDiff_nonlinearBoxNLP_h.of_le (by simp)).differentiable one_ne_zero

private lemma jacobianH_nonlinearBoxNLP_apply (x dx : EuclideanSpace ℝ (Fin 2)) :
    nonlinearBoxNLP.jacobianH x dx 0 = 2 * x 0 * dx 0 + dx 1 := by
  rw [nonlinearBoxNLP.jacobianH_apply (differentiable_nonlinearBoxNLP_h x) dx 0,
    gradient_nonlinearBoxNLP_hComp0, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]
  dsimp [boxVec2]; ring

private lemma lagrangianGradX_nonlinearBoxNLP (x : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) (μ : EuclideanSpace ℝ (Fin 4)) :
    nonlinearBoxNLP.lagrangianGradX x lam μ =
      boxVec2 ((x 0 - 1 / 2) + 2 * x 0 * lam 0 + (μ 0 - μ 2))
        ((x 1 + 1) + lam 0 + (μ 1 - μ 3)) := by
  rw [nonlinearBoxNLP.lagrangianGradX_eq lam μ (differentiable_nonlinearBoxNLP_f x)
    (differentiable_nonlinearBoxNLP_h x)]
  ext j
  rw [gradient_nonlinearBoxNLP_f, nonlinearBoxNLP.jacobianHTranspose_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    gradient_nonlinearBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases j <;>
    (dsimp [nonlinearBoxNLP, boxVec2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

/-- **Intended-domain joint non-vacuity theorem**: the $C^\infty$ nonlinearly constrained box
program `nonlinearBoxNLP` on `[0, 1]²` simultaneously admits:
1. Compact nonempty polyhedron `Ω = [0, 1]²` and $C^\infty$ objective and nonlinear equality
   constraint;
2. A KKT solution `(x^*, λ^*, μ^*) = ((1/2, 0), [0], [0, 0, 0, 1])` satisfying `HasLICQ`,
   `HasStrictComplementarity`, and `HasSOSC` (jointly inhabiting the hypotheses of the local error
   bounds and smoothness theorems);
3. `HasLICQ` at every feasible point of `nonlinearBoxNLP`; and
4. An explicit infinite `NPASATrace` (embedding concrete `ModifiedPASATrace.ofInitial` subproblem
   traces) starting from the infeasible point `x_0 = (0, 0)` (with `E_1(x_0, λ_0, μ_0) > 0`) that
   satisfies `(H1)` at every Phase 1 step, `(H2)` at every subsequential limit point, and
   `liminf_{k → ∞} E_1(x_k, λ_k, μ_k) = 0`. -/
theorem exists_npasaTrace_nonlinearBoxNLP :
    ∃ (hne : nonlinearBoxNLP.omega.Nonempty),
      IsCompact nonlinearBoxNLP.omega ∧
      ContDiff ℝ ⊤ nonlinearBoxNLP.f ∧
      ContDiff ℝ ⊤ nonlinearBoxNLP.h ∧
      (∀ x ∈ nonlinearBoxNLP.feasibleSet, nonlinearBoxNLP.HasLICQ x) ∧
      (∃ xStar lamStar μStar,
        nonlinearBoxNLP.IsKKT xStar lamStar μStar ∧
        nonlinearBoxNLP.HasLICQ xStar ∧
        nonlinearBoxNLP.HasStrictComplementarity xStar lamStar μStar ∧
        nonlinearBoxNLP.HasSOSC xStar lamStar μStar) ∧
      (∃ T : NPASATrace nonlinearBoxNLP hne,
        0 < nonlinearBoxNLP.error1 (T.x 0) (T.lam 0) (T.μ 0) ∧
        (∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2) ∧
        (∀ xStar ∈ nonlinearBoxNLP.omega, MapClusterPt xStar atTop T.x →
          nonlinearBoxNLP.HasLICQ xStar) ∧
        Filter.liminf (fun k ↦ nonlinearBoxNLP.error1 (T.x k) (T.lam k) (T.μ k)) atTop = 0) := by
  let hne := nonlinearBoxNLP_omega_nonempty
  have hcomp := isCompact_nonlinearBoxNLP_omega
  have hf_top := contDiff_nonlinearBoxNLP_f
  have hh_top := contDiff_nonlinearBoxNLP_h
  have hf_diff : Differentiable ℝ nonlinearBoxNLP.f :=
    (hf_top.of_le (by simp)).differentiable one_ne_zero
  have hh_diff : Differentiable ℝ nonlinearBoxNLP.h :=
    (hh_top.of_le (by simp)).differentiable one_ne_zero
  have hf_c1 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 1 nonlinearBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c1 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 1 nonlinearBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  have hf_c2 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 2 nonlinearBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 2 nonlinearBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  let xStar : EuclideanSpace ℝ (Fin 2) := boxVec2 (1 / 2) 0
  let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let μStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
  have hxStar_ω : xStar ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff xStar).2 (by dsimp [xStar, boxVec2]; norm_num)
  have hhStar0 : nonlinearBoxNLP.h xStar = 0 := by
    ext i; fin_cases i; dsimp [nonlinearBoxNLP, xStar, boxVec2]; norm_num
  have hxStar_feas : xStar ∈ nonlinearBoxNLP.feasibleSet :=
    (nonlinearBoxNLP.mem_feasibleSet_iff).2 ⟨hxStar_ω, hhStar0⟩
  have hkkt : nonlinearBoxNLP.IsKKT xStar lamStar μStar := by
    rw [nonlinearBoxNLP.isKKT_iff, nonlinearBoxNLP.lagrangianGradX_eq lamStar μStar
      (hf_diff xStar) (hh_diff xStar)]
    refine ⟨?_, hhStar0, hxStar_ω, ?_, ?_⟩
    · ext j
      rw [gradient_nonlinearBoxNLP_f, nonlinearBoxNLP.jacobianHTranspose_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_nonlinearBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases j <;> (dsimp [nonlinearBoxNLP, xStar, lamStar, μStar, boxVec2]; norm_num)
    · intro j; fin_cases j <;> (dsimp [μStar]; norm_num)
    · intro j
      rw [nonlinearBoxNLP_r_apply]
      fin_cases j <;> (dsimp [xStar, μStar, boxVec2]; norm_num)
  have hscs : nonlinearBoxNLP.HasStrictComplementarity xStar lamStar μStar := by
    rw [nonlinearBoxNLP.hasStrictComplementarity_iff]
    refine ⟨hkkt, fun j ↦ ?_⟩
    rw [nonlinearBoxNLP_r_apply]
    fin_cases j <;> (dsimp [xStar, μStar, boxVec2]; norm_num)
  have hsosc : nonlinearBoxNLP.HasSOSC xStar lamStar μStar := by
    rw [nonlinearBoxNLP.hasSOSC_iff]
    intro w hw hw_ne
    exfalso
    obtain ⟨hw_h, hw_pos, _⟩ := (nonlinearBoxNLP.mem_criticalCone_iff).1 hw
    have hw0 := hw_h 0
    rw [gradient_nonlinearBoxNLP_hComp0, EuclideanSpace.inner_eq_star_dotProduct] at hw0
    simp only [star_trivial, dotProduct, Fin.sum_univ_two] at hw0
    have hact3 : (3 : Fin 4) ∈ nonlinearBoxNLP.activeSet xStar := by
      rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]
      dsimp [xStar, boxVec2]; norm_num
    have hμ3_pos : 0 < μStar 3 := by dsimp [μStar]; norm_num
    have hw3 := hw_pos 3 hact3 hμ3_pos
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw3
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, NLProblem.row_apply] at hw3
    dsimp [nonlinearBoxNLP, xStar, boxVec2] at hw0 hw3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw3
    have hw1z : w 1 = 0 := by linarith
    have hw0z : w 0 = 0 := by linarith
    apply hw_ne
    ext j; fin_cases j
    · simp [hw0z]
    · simp [hw1z]
  let x₀ : EuclideanSpace ℝ (Fin 2) := boxVec2 0 0
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  let μ₀ : EuclideanSpace ℝ (Fin 4) := 0
  have hx₀_ω : x₀ ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff x₀).2 (by dsimp [x₀, boxVec2]; norm_num)
  have herr1_star : nonlinearBoxNLP.error1 xStar 0 μStar = 0 := by
    have hlam0 : lamStar = 0 := by ext i; fin_cases i; simp [lamStar]
    rw [nonlinearBoxNLP.error1_eq_zero_iff, ← hlam0]
    exact hkkt
  have herr0_sq : 1 < nonlinearBoxNLP.error1 x₀ lam₀ μ₀ ^ 2 := by
    rw [nonlinearBoxNLP.error1_sq_eq, nonlinearBoxNLP.errorCon_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    have hgrad_x0 : nonlinearBoxNLP.lagrangianGradX x₀ lam₀ μ₀ = boxVec2 (-1 / 2) 1 := by
      rw [nonlinearBoxNLP.lagrangianGradX_eq lam₀ μ₀ (hf_diff x₀) (hh_diff x₀)]
      ext j
      rw [gradient_nonlinearBoxNLP_f, nonlinearBoxNLP.jacobianHTranspose_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_nonlinearBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      fin_cases j <;> (dsimp [nonlinearBoxNLP, x₀, lam₀, μ₀, boxVec2]; norm_num)
    have hem1_ge : (5 / 4 : ℝ) ≤ nonlinearBoxNLP.errorMult1 x₀ lam₀ μ₀ := by
      rw [nonlinearBoxNLP.errorMult1_def, hgrad_x0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcm := sq_nonneg ‖compMin (-nonlinearBoxNLP.r x₀) μ₀‖
      have hsum : (boxVec2 (-(1 / 2 : ℝ)) 1 0) ^ 2 + (boxVec2 (-(1 / 2 : ℝ)) 1 1) ^ 2 = 5 / 4 := by
        dsimp [boxVec2]; norm_num
      linarith
    have hh0 : (nonlinearBoxNLP.h x₀ 0) ^ 2 = 1 / 16 := by
      dsimp [nonlinearBoxNLP, x₀, boxVec2]; norm_num
    linarith
  have herr0_gt1 : 1 < nonlinearBoxNLP.error1 x₀ lam₀ μ₀ := by
    have hnn := nonlinearBoxNLP.error1_nonneg x₀ lam₀ μ₀
    nlinarith
  have herr0_pos : 0 < nonlinearBoxNLP.error1 x₀ lam₀ μ₀ := zero_lt_one.trans herr0_gt1
  let αFn : ℕ → ℝ := fun _ ↦ 1
  have hα_mem : ∀ i, αFn i ∈ Icc (1 / 2 : ℝ) 1 := fun _ ↦ ⟨by norm_num, le_rfl⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ Nat.casesOn k x₀ fun _ ↦ xStar
  let μSeq : ℕ → EuclideanSpace ℝ (Fin 4) := fun k ↦ Nat.casesOn k μ₀ fun _ ↦ μStar
  let eSeq : ℕ → ℝ := fun k ↦ Nat.casesOn k (nonlinearBoxNLP.error1 x₀ lam₀ μ₀) fun _ ↦ 0
  let qSeq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hsaf0 : globalStepSafeguard (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext j; fin_cases j; simp
  let mkSub (k : ℕ) := ModifiedPASATrace.ofInitial nonlinearBoxNLP hne
    (globalStepSafeguard (1 : ℝ) 0) (qSeq (k + 1)) (xSeq k) 1 le_rfl αFn (by norm_num)
    hα_mem (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  let exitFn : ℕ → ℕ := fun k ↦ Nat.casesOn k 2 fun _ ↦ 1
  have hsub0_u2 : (mkSub 0).u 2 = xStar := by
    have hu1 : (mkSub 0).u 1 = x₀ := by
      dsimp only [mkSub]
      rw [ModifiedPASATrace.ofInitial_u_one]
      exact GameTheory.hilbertProjection_eq_self hne nonlinearBoxNLP.isClosed_omega.isComplete
        nonlinearBoxNLP.convex_omega hx₀_ω
    have hgrad_L2 : ∇ (fun z ↦ nonlinearBoxNLP.augLagrangian 2 z 0) x₀ = boxVec2 (-1 / 2) 0 := by
      rw [nonlinearBoxNLP.gradient_augLagrangian 2 0 (hf_diff x₀) (hh_diff x₀),
        gradient_nonlinearBoxNLP_f, nonlinearBoxNLP.jacobianHTranspose_def]
      ext j
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_nonlinearBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j <;> (dsimp [nonlinearBoxNLP, x₀, boxVec2]; norm_num)
    have hproj_x0 : nonlinearBoxNLP.pasaProj hne 2 0 x₀ 1 = xStar := by
      rw [nonlinearBoxNLP.pasaProj_def, eq_comm,
        GameTheory.eq_hilbertProjection_iff hne nonlinearBoxNLP.isClosed_omega.isComplete
          nonlinearBoxNLP.convex_omega]
      refine ⟨hxStar_ω, fun w _ ↦ ?_⟩
      have hsub :
          x₀ - (1 : ℝ) • ∇ (fun z ↦ nonlinearBoxNLP.augLagrangian 2 z 0) x₀ - xStar = 0 := by
        rw [hgrad_L2]
        ext j; fin_cases j <;> (dsimp [x₀, xStar, boxVec2]; norm_num)
      rw [hsub, inner_zero_left]
    have hle_pasa : nonlinearBoxNLP.pasaLocalError 2 0 x₀ = 0 := by
      rw [nonlinearBoxNLP.pasaLocalError_eq_zero_iff]
      intro d hd
      have ha2 : (2 : Fin 4) ∈ nonlinearBoxNLP.activeSet x₀ := by
        rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]
        dsimp [x₀, boxVec2]; norm_num
      have ha3 : (3 : Fin 4) ∈ nonlinearBoxNLP.activeSet x₀ := by
        rw [nonlinearBoxNLP.mem_activeSet_iff, nonlinearBoxNLP_r_apply]
        dsimp [x₀, boxVec2]; norm_num
      have hd2 := (nonlinearBoxNLP.mem_activeNullspace_iff).1 hd 2 ha2
      have hd3 := (nonlinearBoxNLP.mem_activeNullspace_iff).1 hd 3 ha3
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hd2 hd3
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, NLProblem.row_apply] at hd2 hd3
      dsimp [nonlinearBoxNLP] at hd2 hd3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd2 hd3
      have hd0 : d 0 = 0 := by linarith
      have hd1 : d 1 = 0 := by linarith
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, hd0, hd1]
    have hph1 : (mkSub 0).phase 1 = .phaseOne := by
      have hnot : ¬ (mkSub 0).θ 1 * nonlinearBoxNLP.errorMult0 ((mkSub 0).u 1)
          (globalStepSafeguard 1 0 + (2 * qSeq 1) • nonlinearBoxNLP.h ((mkSub 0).u 1))
          (nonlinearBoxNLP.pasaMultiplier hne (qSeq 1) (globalStepSafeguard 1 0)
            ((mkSub 0).u 1) 1) ≤
          nonlinearBoxNLP.pasaLocalError (qSeq 1) (globalStepSafeguard 1 0) ((mkSub 0).u 1) := by
        have hθ1 : (mkSub 0).θ 1 = 1 / 2 := ModifiedPASATrace.ofInitial_θ_one _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _
        have hq1 : qSeq 1 = 2 := by dsimp [qSeq]; norm_num
        rw [hθ1, hu1, hsaf0, hq1, hle_pasa]
        have hnorm_sq : ‖nonlinearBoxNLP.pasaProj hne 2 0 x₀ 1 - x₀‖ ^ 2 = 1 / 4 := by
          rw [hproj_x0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          dsimp [x₀, xStar, boxVec2]; norm_num
        have hm := nonlinearBoxNLP.norm_pasaProj_sub_sq_le_errorMult0 hne 2 0 hx₀_ω
          (hf_diff x₀) (hh_diff x₀)
        rw [hnorm_sq] at hm
        linarith
      change @ite PASAPhase ((mkSub 0).θ 1 * nonlinearBoxNLP.errorMult0 ((mkSub 0).u 1)
            (globalStepSafeguard 1 0 + (2 * qSeq 1) • nonlinearBoxNLP.h ((mkSub 0).u 1))
            (nonlinearBoxNLP.pasaMultiplier hne (qSeq 1) (globalStepSafeguard 1 0)
              ((mkSub 0).u 1) 1) ≤
          nonlinearBoxNLP.pasaLocalError (qSeq 1) (globalStepSafeguard 1 0) ((mkSub 0).u 1))
        (Classical.propDecidable _) .phaseTwo .phaseOne = .phaseOne
      exact ite_eq_right (fun h ↦ absurd h hnot)
    have hstep := (mkSub 0).hstep_one 1 le_rfl hph1
    have hstep' : (mkSub 0).u 2 =
        x₀ + ((1 / 2 : ℝ) ^ ngpaBacktrackExp nonlinearBoxNLP hne 0 2
          (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl (1 / 2) (1 / 2) 1 0) •
          (nonlinearBoxNLP.pasaProj hne 2 0 x₀ 1 - x₀) := by
      have hq1 : qSeq (0 + 1) = 2 := by dsimp [qSeq]; norm_num
      have hstep0 : (mkSub 0).u 2 =
          x₀ + ((1 / 2 : ℝ) ^ ngpaBacktrackExp nonlinearBoxNLP hne (globalStepSafeguard 1 0)
            (qSeq (0 + 1)) (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl (1 / 2) (1 / 2) 1 0) •
            (nonlinearBoxNLP.pasaProj hne (qSeq (0 + 1)) (globalStepSafeguard 1 0) x₀ 1 - x₀) := by
        have h1 : (mkSub 0).u (1 + 1) =
            (mkSub 0).u 1 + ((1 / 2 : ℝ) ^ ngpaBacktrackExp nonlinearBoxNLP hne
              (globalStepSafeguard 1 0) (qSeq (0 + 1)) (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl
              (1 / 2) (1 / 2) 1 0) •
              (nonlinearBoxNLP.pasaProj hne (qSeq (0 + 1)) (globalStepSafeguard 1 0)
                ((mkSub 0).u 1) 1 - (mkSub 0).u 1) := hstep
        rw [hu1] at h1
        exact h1
      have h_exp : ngpaBacktrackExp nonlinearBoxNLP hne (globalStepSafeguard 1 0) (qSeq (0 + 1))
            (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl (1 / 2) (1 / 2) 1 0 =
          ngpaBacktrackExp nonlinearBoxNLP hne 0 2
            (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl (1 / 2) (1 / 2) 1 0 :=
        congrArg₂ (fun ν q ↦ ngpaBacktrackExp nonlinearBoxNLP hne ν q
          (fun j ↦ (mkSub 0).u (j + 1)) 1 le_rfl (1 / 2) (1 / 2) 1 0) hsaf0 hq1
      have h_proj : nonlinearBoxNLP.pasaProj hne (qSeq (0 + 1)) (globalStepSafeguard 1 0) x₀ 1 =
          nonlinearBoxNLP.pasaProj hne 2 0 x₀ 1 :=
        congrArg₂ (fun ν q ↦ nonlinearBoxNLP.pasaProj hne q ν x₀ 1) hsaf0 hq1
      rw [h_exp, h_proj] at hstep0
      exact hstep0
    have hexp0 : ngpaBacktrackExp nonlinearBoxNLP hne 0 2 (fun j ↦ (mkSub 0).u (j + 1))
        1 le_rfl (1 / 2) (1 / 2) 1 0 = 0 := by
      rw [ngpaBacktrackExp_def, ngpaRefVal_one]
      refine Optimization.backtrackArmijoExp_eq_zero ?_
      have hu01 : (mkSub 0).u (0 + 1) = x₀ := hu1
      rw [hu01, ngpaLineObj_of_ne_zero _ _ _ _ one_ne_zero, ngpaLineObj_zero, hproj_x0,
        one_smul, add_sub_cancel, hgrad_L2, NLProblem.augLagrangian_apply,
        NLProblem.augLagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs]
      dsimp [nonlinearBoxNLP, x₀, xStar, boxVec2]; norm_num
    rw [hstep', hexp0, pow_zero, one_smul, hproj_x0, add_sub_cancel]
  have hlam_star : ∀ q : ℝ, nonlinearBoxNLP.globalStepLam 1 q 0 xStar = 0 := fun q ↦ by
    rw [NLProblem.globalStepLam_def, hsaf0, hhStar0, smul_zero, add_zero]
  have hμ_star : ∀ q : ℝ, nonlinearBoxNLP.globalStepMu hne 1 q 0 xStar = μStar := fun q ↦ by
    rw [NLProblem.globalStepMu_def, hsaf0]
    have hgrad_star : ∇ (fun z ↦ nonlinearBoxNLP.augLagrangian q z 0) xStar = boxVec2 0 1 := by
      rw [nonlinearBoxNLP.gradient_augLagrangian q 0 (hf_diff xStar) (hh_diff xStar),
        gradient_nonlinearBoxNLP_f, nonlinearBoxNLP.jacobianHTranspose_def]
      ext j
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        gradient_nonlinearBoxNLP_hComp0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases j <;> (dsimp [nonlinearBoxNLP, xStar, boxVec2]; norm_num)
    have hproj_star : nonlinearBoxNLP.pasaProj hne q 0 xStar 1 = xStar := by
      rw [nonlinearBoxNLP.pasaProj_def, eq_comm,
        GameTheory.eq_hilbertProjection_iff hne nonlinearBoxNLP.isClosed_omega.isComplete
          nonlinearBoxNLP.convex_omega]
      refine ⟨hxStar_ω, fun w hw ↦ ?_⟩
      obtain ⟨_, _, hw1_nn, _⟩ := (mem_nonlinearBoxNLP_omega_iff w).1 hw
      rw [hgrad_star, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      dsimp [xStar, boxVec2]; nlinarith
    let μ := nonlinearBoxNLP.pasaMultiplier hne q 0 xStar 1
    have hcs0 := nonlinearBoxNLP.pasaMultiplier_compl_slackness hne q 0 xStar 1 0
    have hcs1 := nonlinearBoxNLP.pasaMultiplier_compl_slackness hne q 0 xStar 1 1
    have hcs2 := nonlinearBoxNLP.pasaMultiplier_compl_slackness hne q 0 xStar 1 2
    rw [hproj_star, nonlinearBoxNLP_r_apply] at hcs0 hcs1 hcs2
    dsimp [xStar, boxVec2] at hcs0 hcs1 hcs2
    have hμ0 : μ 0 = 0 := (mul_eq_zero.1 hcs0).resolve_right (by norm_num)
    have hμ1 : μ 1 = 0 := (mul_eq_zero.1 hcs1).resolve_right (by norm_num)
    have hμ2 : μ 2 = 0 := (mul_eq_zero.1 hcs2).resolve_right (by norm_num)
    have hst := nonlinearBoxNLP.pasaMultiplier_stationarity hne q 0 xStar 1
    have hst1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
    change (nonlinearBoxNLP.pasaProj hne q 0 xStar 1 - xStar +
      (1 : ℝ) • ∇ (fun z ↦ nonlinearBoxNLP.augLagrangian q z 0) xStar +
      WithLp.toLp 2 (nonlinearBoxNLP.Aᵀ *ᵥ μ.ofLp)) 1 = 0 at hst1
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hproj_star, hgrad_star] at hst1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hμ1] at hst1
    dsimp [nonlinearBoxNLP, boxVec2] at hst1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hst1
    have hμ3 : μ 3 = 1 := by linarith
    ext j; fin_cases j <;> simp [μ, μStar, hμ0, hμ1, hμ2, hμ3]
  have hem0_star : nonlinearBoxNLP.errorMult0 xStar 0 μStar = 0 := by
    rw [nonlinearBoxNLP.errorMult0_def, lagrangianGradX_nonlinearBoxNLP, nonlinearBoxNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
    dsimp [xStar, μStar, boxVec2]; norm_num
  let T : NPASATrace nonlinearBoxNLP hne :=
    { θ := 1 / 2, φ := 2, lamBar := 1
      x := xSeq, lam := fun _ ↦ 0, μ := μSeq, q := qSeq, e := eSeq
      phase := fun _ ↦ .phaseOne
      hθ0 := by norm_num, hθ1 := by norm_num, hφ1 := by norm_num, hlamBar := by norm_num
      hx0 := hx₀_ω, hq0 := by dsimp [qSeq]; norm_num, he0 := rfl
      he_step := fun k ↦ by
        cases k with
        | zero =>
          change 0 = min (nonlinearBoxNLP.error1 xStar 0 μStar) (nonlinearBoxNLP.error1 x₀ 0 0)
          rw [herr1_star, min_eq_left (nonlinearBoxNLP.error1_nonneg x₀ 0 0)]
        | succ k =>
          change 0 = min (nonlinearBoxNLP.error1 xStar 0 μStar) 0
          rw [herr1_star, min_self]
      hq_one := fun k _ ↦ by
        cases k with
        | zero =>
          dsimp [qSeq, eSeq]
          have hinv : (nonlinearBoxNLP.error1 x₀ 0 0)⁻¹ < 2 := by
            have h1 : (nonlinearBoxNLP.error1 x₀ 0 0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ herr0_gt1
            linarith
          rw [pow_one, pow_zero, mul_one, max_eq_left hinv.le]
        | succ k =>
          dsimp [qSeq, eSeq]
          rw [_root_.inv_zero, max_eq_left (by norm_num), pow_succ']
      subOne := fun k _ ↦ mkSub k
      hsubOne_init := fun _ _ ↦ rfl
      hsubOne_θ := fun _ _ ↦ rfl
      exitOne := fun k _ ↦ exitFn k
      hexitOne_ge := fun k _ ↦ by cases k <;> simp [exitFn]
      hexitOne := fun k _ ↦ by
        have hux : (mkSub k).u (exitFn k) = xStar := by
          cases k with
          | zero => exact hsub0_u2
          | succ k =>
            change (mkSub (k + 1)).u 1 = xStar
            dsimp only [mkSub]
            rw [ModifiedPASATrace.ofInitial_u_one]
            exact GameTheory.hilbertProjection_eq_self hne nonlinearBoxNLP.isClosed_omega.isComplete
              nonlinearBoxNLP.convex_omega hxStar_ω
        dsimp only
        rw [hux, hlam_star, hμ_star, hem0_star]
        exact mul_nonneg (by norm_num) (nonlinearBoxNLP.errorCon_nonneg xStar)
      hstep_one := fun k _ ↦ by
        have hux : (mkSub k).u (exitFn k) = xStar := by
          cases k with
          | zero => exact hsub0_u2
          | succ k =>
            change (mkSub (k + 1)).u 1 = xStar
            dsimp only [mkSub]
            rw [ModifiedPASATrace.ofInitial_u_one]
            exact GameTheory.hilbertProjection_eq_self hne nonlinearBoxNLP.isClosed_omega.isComplete
              nonlinearBoxNLP.convex_omega hxStar_ω
        dsimp only
        rw [hux, hlam_star, hμ_star]
        exact ⟨rfl, rfl, rfl⟩
      hq_two := fun _ h ↦ by cases h
      kCTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
      kMTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
      subTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
      hsubTwo_θ := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
      hacceptTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
      hstep_two := fun _ h ↦ False.elim (NPASAPhase.noConfusion h) }
  have hH1_T : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2 :=
    fun k _ ↦ (ModifiedPASATrace.subproblemG1G2_iff _).2 <|
      nonlinearBoxNLP.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp
        ((T.subOne k rfl).u 1) _ _ (1 / 2) 1 hf_c2 hh_c2
  have hH2_T : ∀ xLim ∈ nonlinearBoxNLP.omega, MapClusterPt xLim atTop T.x →
      nonlinearBoxNLP.HasLICQ xLim := by
    intro xLim _ hcl
    have hev : ∀ᶠ k in atTop, T.x k = xStar := Filter.eventually_atTop.2 ⟨1, fun k hk ↦ by
      cases k with | zero => omega | succ _ => rfl⟩
    have heq : xLim = xStar := by
      by_contra hne0
      exact absurd ((mapClusterPt_iff_frequently.1 hcl) _
        (isClosed_singleton.isOpen_compl.mem_nhds hne0))
        (not_frequently.2 (hev.mono fun _ h ↦ not_not.2 h))
    rw [heq]
    exact hasLICQ_nonlinearBoxNLP_of_feasible hxStar_feas
  exact ⟨hne, hcomp, hf_top, hh_top, fun _ hx ↦ hasLICQ_nonlinearBoxNLP_of_feasible hx,
    ⟨xStar, lamStar, μStar, hkkt, hasLICQ_nonlinearBoxNLP_of_feasible hxStar_feas, hscs, hsosc⟩,
    ⟨T, herr0_pos, hH1_T, hH2_T, (T.liminf_error1_eq_zero hcomp hf_c1 hh_c1 hH1_T hH2_T).2.2⟩⟩

/-- **Intended-domain `LocalStepTrace` witness (`kC = 1`, `kM = 1`)**: starting at the infeasible
point `x = (0, 3 / 4) ∈ [0, 1]²` with `(λ, μ) = (0, 0)`, `nonlinearBoxNLP` admits an explicit
two-stage `LocalStepTrace` executing one nontrivial perturbed-Newton Constraint Step (`w 0 =
(0, 3 / 4) → w 1 = (0, 7 / 20)`) and one nontrivial Multiplier Step (`z 0 = (0, 7 / 20) → z 1 =
(1, 7 / 20)`) satisfying all subproblem optimality, Armijo contraction, linear multiplier-error
decrease, and balanced termination conditions. -/
theorem exists_localStepTrace_nonlinearBoxNLP :
    ∃ (hne : nonlinearBoxNLP.omega.Nonempty)
      (L : LocalStepTrace nonlinearBoxNLP hne (WithLp.toLp 2 ![0, 3 / 4]) 0 0 1 1),
      L.w 1 ≠ L.w 0 ∧ L.z 1 ≠ L.z 0 ∧
      (L.zOut, L.νOut, L.ηOut) ∈ nonlinearBoxNLP.domainD0 ∧
      nonlinearBoxNLP.errorMult1 L.zOut L.νOut L.ηOut ≤
        L.δ * nonlinearBoxNLP.errorMult1 (L.z 0) (L.ν 0) (L.η' 0) := by
  let hne := nonlinearBoxNLP_omega_nonempty
  let xIn : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 4]
  let w₁ : EuclideanSpace ℝ (Fin 2) := boxVec2 0 (7 / 20)
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 5]
  let z₁ : EuclideanSpace ℝ (Fin 2) := boxVec2 1 (7 / 20)
  have hxIn_om : xIn ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff xIn).2 (by dsimp [xIn]; norm_num)
  have hw₁_om : w₁ ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff w₁).2 (by dsimp [w₁, boxVec2]; norm_num)
  have hz₁_om : z₁ ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff z₁).2 (by dsimp [z₁, boxVec2]; norm_num)
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw1_feas : (w₁, y₁) ∈ nonlinearBoxNLP.constraintStepFeasibleSet xIn 4 := by
    rw [nonlinearBoxNLP.mem_constraintStepFeasibleSet_iff]
    refine ⟨?_, hw₁_om⟩
    ext i; fin_cases i
    simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply]
    rw [jacobianH_nonlinearBoxNLP_apply, PiLp.sub_apply, PiLp.sub_apply, hsqrt4, smul_eq_mul]
    dsimp [nonlinearBoxNLP, xIn, w₁, y₁, boxVec2]; norm_num
  have hsol_eq : (nonlinearBoxNLP.wBarNext hne xIn 4, nonlinearBoxNLP.yNext hne xIn 4) =
      (w₁, y₁) := by
    let sol := (nonlinearBoxNLP.wBarNext hne xIn 4, nonlinearBoxNLP.yNext hne xIn 4)
    have hsol_mem : sol ∈ nonlinearBoxNLP.constraintStepFeasibleSet xIn 4 :=
      nonlinearBoxNLP.constraintStepSol_mem_feasibleSet hne xIn (by norm_num)
    have hlin0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      ((nonlinearBoxNLP.mem_constraintStepFeasibleSet_iff).1 hsol_mem).1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hsqrt4,
      jacobianH_nonlinearBoxNLP_apply, PiLp.sub_apply] at hlin0
    dsimp [nonlinearBoxNLP, xIn] at hlin0
    have hle : ‖w₁ - xIn‖ ^ 2 + ‖y₁‖ ^ 2 ≤ ‖sol.1 - xIn‖ ^ 2 + ‖sol.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq (sol.1 - xIn), EuclideanSpace.norm_sq_eq sol.2,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp [xIn, w₁, y₁, boxVec2]
      nlinarith [sq_nonneg (sol.1 0), sq_nonneg (sol.2 0 + 1 / 5)]
    exact ((nonlinearBoxNLP.isMinOn_constraintStepSol hne xIn (by norm_num : (0 : ℝ) < 4)).2
      (w₁, y₁) hw1_feas hle).symm
  have hwBar : nonlinearBoxNLP.wBarNext hne xIn 4 = w₁ := congr_arg Prod.fst hsol_eq
  have hyNext : nonlinearBoxNLP.yNext hne xIn 4 = y₁ := congr_arg Prod.snd hsol_eq
  have hy_norm : ‖y₁‖ = 1 / 5 := by
    have hsq : ‖y₁‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]; dsimp [y₁]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg y₁) (by norm_num)).1 hsq
  have hh_xIn_sq : ‖nonlinearBoxNLP.h xIn‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; dsimp [nonlinearBoxNLP, xIn]; norm_num
  have hh_xIn : ‖nonlinearBoxNLP.h xIn‖ = 1 / 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by rw [hh_xIn_sq]; norm_num)
  have hh_w1_sq : ‖nonlinearBoxNLP.h w₁‖ ^ 2 = 1 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; dsimp [nonlinearBoxNLP, w₁, boxVec2]; norm_num
  have hh_w1 : ‖nonlinearBoxNLP.h w₁‖ = 1 / 10 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by rw [hh_w1_sq]; norm_num)
  have hem1_in : 3 ≤ nonlinearBoxNLP.errorMult1 xIn 0 0 := by
    rw [nonlinearBoxNLP.errorMult1_def, lagrangianGradX_nonlinearBoxNLP,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
    have hcm : 0 ≤ ‖compMin (-nonlinearBoxNLP.r xIn) 0‖ ^ 2 := sq_nonneg _
    dsimp [xIn, boxVec2]; nlinarith
  let γ₀ : ℝ := 1 / 10000
  let ν₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-13500 / 10001]
  let η₀ : EuclideanSpace ℝ (Fin 4) := 0
  have h2a_0 : (ν₀, η₀) ∈ nonlinearBoxNLP.step2aSet w₁ γ₀ := by
    rw [nonlinearBoxNLP.mem_step2aSet_iff]
    refine ⟨zero_mem_posOrthant 4, fun ⟨ν, η⟩ hη ↦ ?_⟩
    have hη0 := mem_posOrthant_iff.1 hη 0
    have hη1 := mem_posOrthant_iff.1 hη 1
    have hη2 := mem_posOrthant_iff.1 hη 2
    have hη3 := mem_posOrthant_iff.1 hη 3
    simp only [NLProblem.step2aObj_apply, NLProblem.errorMult0_def,
      lagrangianGradX_nonlinearBoxNLP, nonlinearBoxNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_four,
      Real.norm_eq_abs, sq_abs]
    dsimp [w₁, ν₀, η₀, γ₀, boxVec2]
    nlinarith [sq_nonneg (η 0 - η 2), sq_nonneg ((ν 0 + 13500 / 10001) + (η 1 - η 3)),
      sq_nonneg (ν 0 + 13500 / 10001), sq_nonneg (η 0), sq_nonneg (η 1),
      sq_nonneg (η 2), sq_nonneg (η 3)]
  obtain ⟨η'₀, h2b_0⟩ := nonlinearBoxNLP.nonempty_step2bSet w₁ ν₀
    (differentiable_nonlinearBoxNLP_f w₁) (differentiable_nonlinearBoxNLP_h w₁)
  have hem1_z0 : 1 / 16 ≤ nonlinearBoxNLP.errorMult1 w₁ ν₀ η'₀ := by
    have hpos := mem_posOrthant_iff.1 ((nonlinearBoxNLP.mem_step2bSet_iff).1 h2b_0).1
    have h0_nn : 0 ≤ η'₀ 0 := hpos 0
    have h2_nn : 0 ≤ η'₀ 2 := hpos 2
    rw [nonlinearBoxNLP.errorMult1_def, lagrangianGradX_nonlinearBoxNLP,
      nonlinearBoxNLP_r_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
    dsimp [w₁, boxVec2]
    by_cases hq : (1 / 4 : ℝ) ≤ η'₀ 0
    · have hm : (1 / 4 : ℝ) ≤ min (- -1) (η'₀ 0) := le_min (by norm_num) hq
      have hmsq : (1 / 16 : ℝ) ≤ min (- -1) (η'₀ 0) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (0 - 1 / 2 + 2 * 0 * ν₀ 0 + (η'₀ 0 - η'₀ 2)),
        sq_nonneg (7 / 20 + 1 + ν₀ 0 + (η'₀ 1 - η'₀ 3)),
        sq_nonneg (min (- -(13 / 20 : ℝ)) (η'₀ 1)),
        sq_nonneg (min (- -(0 : ℝ)) (η'₀ 2)),
        sq_nonneg (min (- -(7 / 20 : ℝ)) (η'₀ 3))]
    · have hgsq : (1 / 16 : ℝ) ≤ (0 - 1 / 2 + 2 * 0 * ν₀ 0 + (η'₀ 0 - η'₀ 2)) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg (7 / 20 + 1 + ν₀ 0 + (η'₀ 1 - η'₀ 3)),
        sq_nonneg (min (- -1) (η'₀ 0)),
        sq_nonneg (min (- -(13 / 20 : ℝ)) (η'₀ 1)),
        sq_nonneg (min (- -(0 : ℝ)) (η'₀ 2)),
        sq_nonneg (min (- -(7 / 20 : ℝ)) (η'₀ 3))]
  have h2c_0 : z₁ ∈ nonlinearBoxNLP.step2cSet w₁ ν₀ (1 / 10) := by
    rw [nonlinearBoxNLP.mem_step2cSet_iff]
    refine ⟨(nonlinearBoxNLP.mem_step2cConstraint_iff).2 ⟨hz₁_om, ?_⟩, fun u hu ↦ ?_⟩
    · ext i; fin_cases i
      simp only [Fin.zero_eta, PiLp.zero_apply]
      rw [jacobianH_nonlinearBoxNLP_apply, PiLp.sub_apply, PiLp.sub_apply]
      dsimp [z₁, w₁, boxVec2]; norm_num
    · obtain ⟨hu_om, hu_jac⟩ := (nonlinearBoxNLP.mem_step2cConstraint_iff).1 hu
      obtain ⟨hu0_nn, hu0_le1, _, _⟩ := (mem_nonlinearBoxNLP_omega_iff u).1 hu_om
      have hjac0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hu_jac
      rw [jacobianH_nonlinearBoxNLP_apply, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.zero_apply] at hjac0
      dsimp [w₁, boxVec2] at hjac0
      have hu1 : u 1 = 7 / 20 := by linarith
      simp only [NLProblem.penalizedLagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp [nonlinearBoxNLP, z₁, w₁, ν₀, boxVec2]
      rw [hu1]
      have ht2 : u 0 ^ 2 ≤ 1 := by nlinarith
      have ht3 : u 0 ^ 3 ≤ 1 := by nlinarith
      have hfac : 0 ≤ (1 - u 0) *
          (124999 / 100010 + (74994 / 100010) * u 0 - (1 / 10) * u 0 ^ 2 - (1 / 10) * u 0 ^ 3) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : (1 / 2 * (u 0 - 1 / 2) ^ 2 + 1 / 2 * (7 / 20) ^ 2 + 7 / 20 +
            (u 0 ^ 2 + 7 / 20 - 1 / 4) * (-13500 / 10001) +
            1 / 10 * (u 0 ^ 2 + 7 / 20 - 1 / 4 - (0 ^ 2 + 7 / 20 - 1 / 4)) ^ 2) -
          (1 / 2 * (1 - 1 / 2) ^ 2 + 1 / 2 * (7 / 20) ^ 2 + 7 / 20 +
            (1 ^ 2 + 7 / 20 - 1 / 4) * (-13500 / 10001) +
            1 / 10 * (1 ^ 2 + 7 / 20 - 1 / 4 - (0 ^ 2 + 7 / 20 - 1 / 4)) ^ 2) =
          (1 - u 0) * (124999 / 100010 + (74994 / 100010) * u 0 -
            (1 / 10) * u 0 ^ 2 - (1 / 10) * u 0 ^ 3) := by ring
      linarith
  obtain ⟨⟨ν₁, η₁⟩, h2a_1⟩ :=
    (nonlinearBoxNLP.existsUnique_mem_step2aSet hz₁_om (by norm_num : 0 < γ₀)
      (differentiable_nonlinearBoxNLP_f z₁) (differentiable_nonlinearBoxNLP_h z₁)).exists
  obtain ⟨η'₁, h2b_1⟩ := nonlinearBoxNLP.nonempty_step2bSet z₁ ν₁
    (differentiable_nonlinearBoxNLP_f z₁) (differentiable_nonlinearBoxNLP_h z₁)
  have hem1_z1 : nonlinearBoxNLP.errorMult1 z₁ ν₁ η'₁ ≤ 1 / 1000 := by
    let νTest : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-27 / 20]
    let ηTest : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![11 / 5, 0, 0, 0]
    have hηTest_pos : ηTest ∈ posOrthant 4 := by
      rw [mem_posOrthant_iff]; intro j; fin_cases j <;> (dsimp [ηTest]; norm_num)
    have hη1_pos : η₁ ∈ posOrthant 4 := ((nonlinearBoxNLP.mem_step2aSet_iff).1 h2a_1).1
    have hD0_1 : (z₁, ν₁, η₁) ∈ nonlinearBoxNLP.domainD0 :=
      ⟨hz₁_om, mem_posOrthant_iff.1 hη1_pos⟩
    have hle1 : nonlinearBoxNLP.errorMult1 z₁ ν₁ η'₁ ≤
        nonlinearBoxNLP.errorMult1 z₁ ν₁ η₁ :=
      ((nonlinearBoxNLP.mem_step2bSet_iff).1 h2b_1).2 η₁ hη1_pos
    have hle2 : nonlinearBoxNLP.errorMult1 z₁ ν₁ η₁ ≤
        nonlinearBoxNLP.errorMult0 z₁ ν₁ η₁ :=
      nonlinearBoxNLP.errorMult1_le_errorMult0 hD0_1
    have hle3 : nonlinearBoxNLP.errorMult0 z₁ ν₁ η₁ ≤
        nonlinearBoxNLP.step2aObj z₁ γ₀ (ν₁, η₁) := by
      rw [NLProblem.step2aObj_apply]
      have hreg : 0 ≤ γ₀ * (‖ν₁‖ ^ 2 + ‖η₁‖ ^ 2) := by dsimp [γ₀]; positivity
      linarith
    have hle4 : nonlinearBoxNLP.step2aObj z₁ γ₀ (ν₁, η₁) ≤
        nonlinearBoxNLP.step2aObj z₁ γ₀ (νTest, ηTest) :=
      ((nonlinearBoxNLP.mem_step2aSet_iff).1 h2a_1).2 (νTest, ηTest) hηTest_pos
    have hle5 : nonlinearBoxNLP.step2aObj z₁ γ₀ (νTest, ηTest) ≤ 1 / 1000 := by
      simp only [NLProblem.step2aObj_apply, NLProblem.errorMult0_def,
        lagrangianGradX_nonlinearBoxNLP, nonlinearBoxNLP_r_apply,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_four,
        Real.norm_eq_abs, sq_abs]
      dsimp [z₁, νTest, ηTest, γ₀, boxVec2]; norm_num
    linarith
  let L : LocalStepTrace nonlinearBoxNLP hne xIn 0 0 1 1 :=
    { θ := 1 / 2, α := 1 / 2, β := 1, σ := 1 / 2, τ := 1 / 2, δ := 1 / 2, γ := γ₀
      hθ0 := by norm_num, hθ1 := by norm_num, hα0 := by norm_num, hα1 := by norm_num
      hβ := by norm_num, hσ0 := by norm_num, hσ1 := by norm_num
      hτ0 := by norm_num, hτ1 := by norm_num, hδ0 := by norm_num, hδ1 := by norm_num
      hγ := by dsimp [γ₀]; norm_num
      hx := hxIn_om
      w := ![xIn, w₁]
      pC := ![4]
      armijoExp := ![0]
      hw0 := rfl
      hpC := fun i ↦ by
        fin_cases i
        change max ((1 : ℝ) ^ 2) (‖nonlinearBoxNLP.h xIn‖ ^ 2)⁻¹ ≤ 4
        rw [hh_xIn_sq]; norm_num
      hα_step := fun i ↦ by
        fin_cases i
        change (1 / 2 : ℝ) ≤ 1 - ‖nonlinearBoxNLP.yNext hne xIn 4‖
        rw [hyNext, hy_norm]; norm_num
      harmijo := fun i ↦ by
        fin_cases i
        change nonlinearBoxNLP.ConstraintArmijo xIn (nonlinearBoxNLP.wBarNext hne xIn 4)
          (1 - ‖nonlinearBoxNLP.yNext hne xIn 4‖) (1 / 2) ((1 / 2 : ℝ) ^ (0 : ℕ))
        rw [nonlinearBoxNLP.constraintArmijo_iff, hwBar, hyNext, hy_norm, pow_zero, one_smul,
          add_sub_cancel, hh_w1, hh_xIn]
        norm_num
      hw_succ := fun i ↦ by
        fin_cases i
        change w₁ = xIn + ((1 / 2 : ℝ) ^ (0 : ℕ)) • (nonlinearBoxNLP.wBarNext hne xIn 4 - xIn)
        rw [hwBar, pow_zero, one_smul, add_sub_cancel]
      hw_end := by
        change nonlinearBoxNLP.errorCon w₁ ≤ (1 / 2) * nonlinearBoxNLP.errorMult1 xIn 0 0
        rw [nonlinearBoxNLP.errorCon_def, hh_w1_sq]; linarith
      z := ![w₁, z₁]
      ν := ![ν₀, ν₁]
      η := ![η₀, η₁]
      η' := ![η'₀, η'₁]
      pM := ![1 / 10]
      hz0 := rfl
      h2a := fun j ↦ by fin_cases j; exacts [h2a_0, h2a_1]
      h2b := fun j ↦ by fin_cases j; exacts [h2b_0, h2b_1]
      h2c := fun j ↦ by fin_cases j; exact h2c_0
      hmult_dec := fun j ↦ by
        fin_cases j
        change nonlinearBoxNLP.errorMult1 z₁ ν₁ η'₁ ≤ (1 / 2) * nonlinearBoxNLP.errorMult1 w₁ ν₀ η'₀
        linarith
      hz_end := by
        change nonlinearBoxNLP.errorMult1 z₁ ν₁ η'₁ ≤ (1 / 2) * nonlinearBoxNLP.errorCon w₁
        rw [nonlinearBoxNLP.errorCon_def, hh_w1_sq]; linarith }
  refine ⟨hne, L, ?_, ?_, L.out_mem_domainD0, ?_⟩
  · change w₁ ≠ xIn
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    dsimp [w₁, xIn, boxVec2] at h1; norm_num at h1
  · change z₁ ≠ w₁
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    dsimp [z₁, w₁, boxVec2] at h0; norm_num at h0
  · have hpow := L.errorMult1_out_le_pow
    rwa [pow_one] at hpow

private lemma norm_h_le_div_q_of_globalStep_nonlinearBoxNLP
    {x : EuclideanSpace ℝ (Fin 2)} {ν : EuclideanSpace ℝ (Fin 1)}
    {μ : EuclideanSpace ℝ (Fin 4)} {q : ℝ}
    (hx : x ∈ nonlinearBoxNLP.omega) (hν : ‖ν‖ ≤ 1) (hq : 0 < q)
    (hD : (x, ν + (2 * q) • nonlinearBoxNLP.h x, μ) ∈ nonlinearBoxNLP.domainD0)
    (hem : nonlinearBoxNLP.errorMult0 x (ν + (2 * q) • nonlinearBoxNLP.h x) μ ≤
      (1 / 2) * nonlinearBoxNLP.errorCon x) :
    ‖nonlinearBoxNLP.h x‖ ≤ 18 / q := by
  obtain ⟨hx0_nn, hx0_le1, hx1_nn, hx1_le1⟩ := (mem_nonlinearBoxNLP_omega_iff x).1 hx
  have hμ0 : 0 ≤ μ 0 := hD.2 0
  have hμ1 : 0 ≤ μ 1 := hD.2 1
  have hμ2 : 0 ≤ μ 2 := hD.2 2
  have hμ3 : 0 ≤ μ 3 := hD.2 3
  have hν_sq : (ν 0) ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg ν) zero_le_one).2 hν
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow] at h
  have hν_bds : -1 ≤ ν 0 ∧ ν 0 ≤ 1 := abs_le.1 (by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]; exact hν_sq)
  let h₀ : ℝ := x 0 ^ 2 + x 1 - 1 / 4
  have hh_norm_sq : ‖nonlinearBoxNLP.h x‖ ^ 2 = h₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  have hh_norm : ‖nonlinearBoxNLP.h x‖ = |h₀| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [hh_norm_sq, sq_abs])
  have hx0_sq_le1 : x 0 ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ hx0_nn zero_le_one).2 hx0_le1
    simpa using h
  have hh0_bds : -2 ≤ h₀ ∧ h₀ ≤ 2 := ⟨by dsimp [h₀]; linarith [sq_nonneg (x 0)],
    by dsimp [h₀]; linarith⟩
  have hh0_sq_le : h₀ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg h₀) (by norm_num)).2 (abs_le.2 hh0_bds)
  have hec_le : nonlinearBoxNLP.errorCon x ≤ 4 := by
    rw [nonlinearBoxNLP.errorCon_def, hh_norm_sq]; linarith
  have hem_le : nonlinearBoxNLP.errorMult0 x (ν + (2 * q) • nonlinearBoxNLP.h x) μ ≤ 2 := by
    linarith
  rw [NLProblem.errorMult0_def, lagrangianGradX_nonlinearBoxNLP, nonlinearBoxNLP_r_apply,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_four] at hem_le
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at hem_le
  dsimp [nonlinearBoxNLP, boxVec2] at hem_le
  change (x 0 - 1 / 2 + 2 * x 0 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2)) ^ 2 +
      (x 1 + 1 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3)) ^ 2 -
      ((x 0 - 1) * μ 0 + (x 1 - 1) * μ 1 + -x 0 * μ 2 + -x 1 * μ 3) ≤ 2 at hem_le
  generalize hg₀ : x 0 - 1 / 2 + 2 * x 0 * (ν 0 + 2 * q * h₀) + (μ 0 - μ 2) = g₀ at hem_le
  generalize hg₁ : x 1 + 1 + (ν 0 + 2 * q * h₀) + (μ 1 - μ 3) = g₁ at hem_le
  have hr_eq : (g₀ ^ 2 + g₁ ^ 2) -
      ((x 0 - 1) * μ 0 + (x 1 - 1) * μ 1 + -x 0 * μ 2 + -x 1 * μ 3) =
      g₀ ^ 2 + g₁ ^ 2 + μ 0 * (1 - x 0) + μ 1 * (1 - x 1) + μ 2 * x 0 + μ 3 * x 1 := by ring
  rw [hr_eq] at hem_le
  have hr0_nn : 0 ≤ μ 0 * (1 - x 0) := mul_nonneg hμ0 (by linarith)
  have hr1_nn : 0 ≤ μ 1 * (1 - x 1) := mul_nonneg hμ1 (by linarith)
  have hr2_nn : 0 ≤ μ 2 * x 0 := mul_nonneg hμ2 hx0_nn
  have hr3_nn : 0 ≤ μ 3 * x 1 := mul_nonneg hμ3 hx1_nn
  have hg0_sq : g₀ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith [sq_nonneg g₁]
  have hg1_sq : g₁ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith [sq_nonneg g₀]
  have hg0_bds : -2 ≤ g₀ ∧ g₀ ≤ 2 := abs_le.1 (by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_abs]; exact hg0_sq)
  have hg1_bds : -2 ≤ g₁ ∧ g₁ ≤ 2 := abs_le.1 (by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), sq_abs]; exact hg1_sq)
  have hμ1_prod : μ 1 * (1 - x 1) ≤ 2 := by linarith [sq_nonneg g₀, sq_nonneg g₁]
  have hμ2_prod : μ 2 * x 0 ≤ 2 := by linarith [sq_nonneg g₀, sq_nonneg g₁]
  have hμ3_prod : μ 3 * x 1 ≤ 2 := by linarith [sq_nonneg g₀, sq_nonneg g₁]
  have hq_abs : q * |h₀| ≤ 18 := by
    by_cases hh_nn : 0 ≤ h₀
    · rw [abs_of_nonneg hh_nn]
      by_cases hx1_ge : (1 / 8 : ℝ) ≤ x 1
      · have hμ3_le : μ 3 ≤ 16 := by
          have hm := mul_le_mul_of_nonneg_left hx1_ge hμ3
          linarith
        linarith
      · have hx0_sq_ge : (1 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 := by dsimp [h₀] at hh_nn; linarith
        have hx0_ge : (1 / 4 : ℝ) ≤ x 0 :=
          (sq_le_sq₀ (by norm_num) hx0_nn).1 hx0_sq_ge
        have hμ2_le : μ 2 ≤ 8 := by
          have hm := mul_le_mul_of_nonneg_left hx0_ge hμ2
          linarith
        have h1 : -x 0 ≤ x 0 * ν 0 := by
          simpa using mul_le_mul_of_nonneg_left hν_bds.1 hx0_nn
        have h2 : q * h₀ ≤ 4 * q * x 0 * h₀ := by
          have hqh_nn : 0 ≤ q * h₀ := mul_nonneg hq.le hh_nn
          have hm := mul_le_mul_of_nonneg_left hx0_ge hqh_nn
          linarith
        have hg0_exp : x 0 - 1 / 2 + 2 * (x 0 * ν 0) + 4 * q * x 0 * h₀ + μ 0 - μ 2 = g₀ := by
          rw [← hg₀]; ring
        linarith
    · push Not at hh_nn
      rw [abs_of_neg hh_nn]
      have hx1_lt : x 1 < 1 / 4 := by dsimp [h₀] at hh_nn; linarith [sq_nonneg (x 0)]
      have h1mx : (3 / 4 : ℝ) ≤ 1 - x 1 := by linarith
      have hμ1_le : μ 1 ≤ 8 / 3 := by
        have hm := mul_le_mul_of_nonneg_left h1mx hμ1
        linarith
      linarith
  rw [hh_norm, le_div_iff₀' hq]
  exact hq_abs

/-- **Intended-domain coupled Modified-PASA + NPASA non-vacuity witness**: starting from the
infeasible point `x₀ = (0, 0) ∈ [0, 1]²` and executing `NPASACoupledRun.ofInitial`,
`nonlinearBoxNLP` admits a coupled run `R : NPASACoupledRun nonlinearBoxNLP hne` whose initial
iterate lies in `domainD0` with `0 < E_1`, satisfies `(H1)` (`SubproblemG1G2`) and `(H2)`, and
satisfies `liminf_{k → ∞} E_1((R.stream k)) = 0`. -/
theorem exists_npasaCoupledRun_nonlinearBoxNLP :
    ∃ (hne : nonlinearBoxNLP.omega.Nonempty) (R : NPASACoupledRun nonlinearBoxNLP hne),
      R.stream 0 ∈ nonlinearBoxNLP.domainD0 ∧
      0 < nonlinearBoxNLP.error1 (R.stream 0).1 (R.stream 0).2.1 (R.stream 0).2.2 ∧
      (match R with
        | .outer T => ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2
        | .innerStall _ _ Tsub _ => Tsub.SubproblemG1G2) ∧
      (match R with
        | .outer T => ∀ xStar ∈ nonlinearBoxNLP.omega, MapClusterPt xStar atTop T.x →
            nonlinearBoxNLP.HasLICQ xStar
        | .innerStall _ _ _ _ => True) ∧
      Filter.liminf (fun k ↦
        nonlinearBoxNLP.error1 (R.stream k).1 (R.stream k).2.1 (R.stream k).2.2) atTop = 0 := by
  let hne := nonlinearBoxNLP_omega_nonempty
  have hcomp := isCompact_nonlinearBoxNLP_omega
  have hf_top := contDiff_nonlinearBoxNLP_f
  have hh_top := contDiff_nonlinearBoxNLP_h
  have hf_c1 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 1 nonlinearBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c1 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 1 nonlinearBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  have hf_c2 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 2 nonlinearBoxNLP.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ nonlinearBoxNLP.omega, ContDiffAt ℝ 2 nonlinearBoxNLP.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  let x₀ : EuclideanSpace ℝ (Fin 2) := boxVec2 0 0
  have hx₀_om : x₀ ∈ nonlinearBoxNLP.omega :=
    (mem_nonlinearBoxNLP_omega_iff x₀).2 (by dsimp [x₀, boxVec2]; norm_num)
  let αFn : ℕ → ℝ := fun _ ↦ 1
  have hα_mem : ∀ i, αFn i ∈ Icc (1 / 2 : ℝ) 2 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let R := NPASACoupledRun.ofInitial nonlinearBoxNLP hne x₀ hx₀_om 0 0
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) (le_rfl : (1 : ℝ) ≤ 1) 1 le_rfl αFn (by norm_num) hα_mem
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨hstream_om, hspec⟩ := NPASACoupledRun.ofInitial_spec nonlinearBoxNLP hne x₀ hx₀_om 0 0
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) (le_rfl : (1 : ℝ) ≤ 1) 1 le_rfl αFn (by norm_num) hα_mem
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rcases hR : R with T | ⟨ν, q, Tsub, hno⟩
  · have hspec' := hspec
    have hR' := hR
    dsimp only [R] at hR'
    rw [hR'] at hspec'
    obtain ⟨hx0_eq, hlam0_eq, hμ0_eq, _, hθ_eq, _, hlamBar_eq, hph_all⟩ := hspec'
    have hD0_0 : R.stream 0 ∈ nonlinearBoxNLP.domainD0 := by
      rw [hR, NPASACoupledRun.stream_outer, hx0_eq, hlam0_eq, hμ0_eq]
      exact ⟨hx₀_om, fun _ ↦ le_rfl⟩
    have herr0_pos : 0 < nonlinearBoxNLP.error1 (R.stream 0).1 (R.stream 0).2.1
        (R.stream 0).2.2 := by
      rw [hR, NPASACoupledRun.stream_outer, hx0_eq, hlam0_eq, hμ0_eq]
      have hh0_pos : 0 < nonlinearBoxNLP.errorCon x₀ := by
        rw [nonlinearBoxNLP.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        dsimp [nonlinearBoxNLP, x₀, boxVec2]; norm_num
      have hsq_pos : 0 < nonlinearBoxNLP.error1 x₀ 0 0 ^ 2 := by
        rw [nonlinearBoxNLP.error1_sq_eq]; linarith [nonlinearBoxNLP.errorMult1_nonneg x₀ 0 0]
      have hnn := nonlinearBoxNLP.error1_nonneg x₀ 0 0
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ by rw [h0] at hsq_pos; norm_num at hsq_pos)
    have hH1_T : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2 :=
      fun k h ↦ (ModifiedPASATrace.subproblemG1G2_iff _).2 <|
        nonlinearBoxNLP.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp
          ((T.subOne k h).u 1) _ _ (T.subOne k h).αMin (T.subOne k h).αMax hf_c2 hh_c2
    have hinf1 : T.phaseOneSet.Infinite :=
      Set.infinite_of_forall_exists_gt fun M ↦
        ⟨M + 1, (NPASATrace.mem_phaseOneSet_iff T).2 ⟨Nat.succ_pos M, hph_all M⟩,
          Nat.lt_succ_self M⟩
    have hq_top : Tendsto T.q atTop atTop := T.tendsto_q_atTop_of_infinite_phaseOne hinf1
    have hh_tend0 : Tendsto (fun k ↦ nonlinearBoxNLP.h (T.x (k + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hub : Tendsto (fun k ↦ (18 : ℝ) / T.q (k + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hq_top.comp (tendsto_add_atTop_nat 1))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hub
      have hν_le : ‖globalStepSafeguard 1 (T.lam k)‖ ≤ 1 := by
        simpa using norm_globalStepSafeguard_le zero_le_one (T.lam k)
      have hD_k : (T.x (k + 1), globalStepSafeguard 1 (T.lam k) +
          (2 * T.q (k + 1)) • nonlinearBoxNLP.h (T.x (k + 1)), T.μ (k + 1)) ∈
          nonlinearBoxNLP.domainD0 := by
        rw [← NLProblem.globalStepLam_def, ← hlamBar_eq, T.hμ_one k (hph_all k)]
        exact nonlinearBoxNLP.globalStep_mem_domainD0 hne T.lamBar (T.q (k + 1)) (T.lam k)
          (T.mem_omega hH1_T (k + 1))
      have hem_k : nonlinearBoxNLP.errorMult0 (T.x (k + 1))
          (globalStepSafeguard 1 (T.lam k) +
            (2 * T.q (k + 1)) • nonlinearBoxNLP.h (T.x (k + 1))) (T.μ (k + 1)) ≤
          (1 / 2) * nonlinearBoxNLP.errorCon (T.x (k + 1)) := by
        have hem := T.hem_one k (hph_all k)
        rw [T.hlam_one k (hph_all k), NLProblem.globalStepLam_def, hlamBar_eq, hθ_eq] at hem
        exact hem
      exact norm_h_le_div_q_of_globalStep_nonlinearBoxNLP (T.mem_omega hH1_T (k + 1)) hν_le
        (T.q_pos (k + 1)) hD_k hem_k
    have hh_tend_all : Tendsto (fun k ↦ nonlinearBoxNLP.h (T.x k)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).1 hh_tend0
    have hH2_T : ∀ xLim ∈ nonlinearBoxNLP.omega, MapClusterPt xLim atTop T.x →
        nonlinearBoxNLP.HasLICQ xLim := by
      intro xLim hxLim hcl
      have hh_zero : nonlinearBoxNLP.h xLim = 0 := by
        by_contra hne0
        have hpos : 0 < ‖nonlinearBoxNLP.h xLim‖ := norm_pos_iff.2 hne0
        let ε : ℝ := ‖nonlinearBoxNLP.h xLim‖ / 2
        have hε_pos : 0 < ε := half_pos hpos
        have hU : nonlinearBoxNLP.h ⁻¹' Metric.ball (nonlinearBoxNLP.h xLim) ε ∈ 𝓝 xLim :=
          hh_top.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε_pos)
        have hfreq := (mapClusterPt_iff_frequently.1 hcl) _ hU
        have hev : ∀ᶠ k in atTop, ‖nonlinearBoxNLP.h (T.x k)‖ < ε :=
          hh_tend_all.norm.eventually (Iio_mem_nhds (by simpa using hε_pos))
        obtain ⟨k, hkU, hkN⟩ := (hfreq.and_eventually hev).exists
        have hdist : ‖nonlinearBoxNLP.h (T.x k) - nonlinearBoxNLP.h xLim‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hkU
        have htri : ‖nonlinearBoxNLP.h xLim‖ ≤
            ‖nonlinearBoxNLP.h (T.x k)‖ + ‖nonlinearBoxNLP.h (T.x k) - nonlinearBoxNLP.h xLim‖ := by
          simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (nonlinearBoxNLP.h xLim)
            (nonlinearBoxNLP.h (T.x k))
        dsimp [ε] at hdist hkN; linarith
      exact hasLICQ_nonlinearBoxNLP_of_feasible
        ((nonlinearBoxNLP.mem_feasibleSet_iff).2 ⟨hxLim, hh_zero⟩)
    refine ⟨hne, .outer T, ?_, ?_, hH1_T, hH2_T, ?_⟩
    · rwa [← hR]
    · rwa [← hR]
    · have hlim := NPASACoupledRun.liminf_error1_eq_zero (.outer T) hcomp hf_c1 hh_c1 hH1_T hH2_T
      exact hlim
  · have hspec' := hspec
    have hR' := hR
    dsimp only [R] at hR'
    rw [hR'] at hspec'
    obtain ⟨_, _, _, _, hθ1_eq⟩ := hspec'
    have hD0_0 : R.stream 0 ∈ nonlinearBoxNLP.domainD0 := by
      rw [hR, NPASACoupledRun.stream_innerStall]
      have hu1_om : Tsub.u 1 ∈ nonlinearBoxNLP.omega := by
        have h0 := hstream_om 0
        rwa [hR', NPASACoupledRun.stream_innerStall] at h0
      exact nonlinearBoxNLP.pasaMultiplier_one_mem_domainD0 hne q ν _ hu1_om
    have herr0_pos : 0 < nonlinearBoxNLP.error1 (R.stream 0).1 (R.stream 0).2.1
        (R.stream 0).2.2 := by
      have hpos := nonlinearBoxNLP.error1_nonneg (R.stream 0).1 (R.stream 0).2.1 (R.stream 0).2.2
      refine lt_of_le_of_ne hpos (Ne.symm fun h0 ↦ ?_)
      have hkkt := (nonlinearBoxNLP.error1_eq_zero_iff _ _ _).1 h0
      have he0 := (nonlinearBoxNLP.error0_eq_zero_iff hD0_0).2 hkkt
      have hsq0 : nonlinearBoxNLP.error0 (R.stream 0).1 (R.stream 0).2.1 (R.stream 0).2.2 ^ 2 =
          0 := by rw [he0]; ring
      rw [hR, NPASACoupledRun.stream_innerStall] at hsq0 hD0_0
      rw [nonlinearBoxNLP.error0_sq_eq hD0_0] at hsq0
      have hlt1 := hno 1 le_rfl
      rw [hθ1_eq] at hlt1
      have hec_nn := nonlinearBoxNLP.errorCon_nonneg (Tsub.u 1)
      linarith
    have hH1_sub : Tsub.SubproblemG1G2 := (ModifiedPASATrace.subproblemG1G2_iff _).2 <|
      nonlinearBoxNLP.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp (Tsub.u 1) ν q
        Tsub.αMin Tsub.αMax hf_c2 hh_c2
    refine ⟨hne, .innerStall ν q Tsub hno, ?_, ?_, hH1_sub, trivial, ?_⟩
    · rwa [← hR]
    · rwa [← hR]
    · exact NPASACoupledRun.liminf_error1_eq_zero (.innerStall ν q Tsub hno) hcomp hf_c1 hh_c1
        hH1_sub trivial

end NonVacuityProgram

end Papers.arxiv_2107_07479
