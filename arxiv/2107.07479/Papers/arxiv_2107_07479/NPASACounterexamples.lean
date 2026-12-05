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
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples to Literal Algorithm 3 (NPASA) Stopping, Branching, and Penalty Rules

Formalization of two explicit smooth compact box-constrained counterexamples refuting the literal
text of Algorithm 3 (`\label{alg:npasa}`, `global-npasa.tex`, lines 187–207) relative to the proof
of Theorem 6.1 (`\label{thm:npasa-global-conv}`, `global-convergence.tex`, lines 3–7, 9–14 and
compiled proof lines 17–32, 49–99), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `not_npasa_literal_penalty_stagnation`: on the $C^\infty$ 1D program `stagnationNLP`
   (`Ω = [-5, 5]`, `f(x) = -x₀²`, `h(x) = [x₀]`), updating `q_k ← max{φ, e_{k-1}⁻¹} q_{k-1}` only
   upon entering Phase 1 (`k = 0`, `line 187`) and keeping `q_{k+1} = q_k` inside Phase 1 (`k ≥ 1`,
   `line 190`) yields an infinite Phase 1 trajectory where every step runs
   `ModifiedPASATrace.ofInitial` to its earliest `E_{m,0} ≤ θ E_c` exit (`u_2 = x_{k+1}`), both
   literal `while E_{m,1}(x_k, λ_k, μ(x_k, 1)) > ε` (`line 188`, `9 / 49 ≤ E_{m,1}` for `0 ≤ ε <
   9 / 49`) and non-branching `θ E_c(x_k) < E_{m,1}(x_{k+1}, λ_{k+1}, μ_{k+1})` (`line 192`) hold
   for every `k`, `(H1)` holds on every subproblem, `(H2)` (`HasLICQ`) holds at every cluster point
   (`±1 ∈ (-5, 5)`), yet `q_k ≡ 2` and `liminf E_1 = Real.sqrt 5 / 2 > 0`.
2. `not_npasa_literal_branch_and_penalty`: on `intervalNLP 2 1` (`Ω = [0, 2]`, `f(x) = x₀`,
   `h(x) = [x₀ - 1]`), refutes (a) premature stopping under `while E_{m,1} > ε`
   (`global-npasa.tex:188, 198`) at the infeasible point `x₁ = [3 / 4]` (`E_{m,1} = 0 ≤ ε` for all
   `ε ≥ 0` while `E_1 = 1 / 4`), (b) failure of the lagged Phase 1→2 branching test
   `E_{m,1}(x_k) ≤ θ E_c(x_{k-1})` (`global-npasa.tex:192`) when starting from feasible `x₀ = [1]`
   with `ModifiedPASATrace.ofInitial` exiting at `u₄ = [25 / 32]` (`E_{m,0}(x₁) ≤ θ E_c(x₁)` while
   `E_{m,1}(x₁) > θ E_c(x₀) = 0`), and (c) strict divergence `E_{m,1} ≤ θ E_c < E_{m,0}` when `x`
   is strictly interior to `Ω` (`x = [1 / 4]`) while `pasaProj ... 1` hits a boundary face.
-/

public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-- Smooth 1D box-constrained nonlinear program on `Ω = [0, b₀]` (`n = 1, ℓ = 1, m = 2`) with
objective `f(x) = x₀` and linear equality constraint `h(x) = [x₀ - c]`. -/
@[expose] def intervalNLP (b₀ c : ℝ) : NLProblem 1 1 2 where
  f x := x 0
  h x := WithLp.toLp 2 ![x 0 - c]
  A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
  b := WithLp.toLp 2 ![b₀, (0 : ℝ)]

/-- Definitional unfolding of `intervalNLP`. -/
theorem intervalNLP_def (b₀ c : ℝ) :
    intervalNLP b₀ c =
      { f := fun x ↦ x 0
        h := fun x ↦ WithLp.toLp 2 ![x 0 - c]
        A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
        b := WithLp.toLp 2 ![b₀, (0 : ℝ)] } := rfl

section IntervalNLPHelpers

private def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]

private lemma vec1_apply (t : ℝ) : (vec1 t) 0 = t := rfl

private lemma intervalNLP_r_apply (b₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (intervalNLP b₀ c).r x = WithLp.toLp 2 ![x 0 - b₀, -x 0] := by
  ext j; rw [NLProblem.r_apply]
  fin_cases j <;> simp [intervalNLP, Matrix.mulVec, dotProduct]

private lemma mem_intervalNLP_omega_iff (b₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ (intervalNLP b₀ c).omega ↔ 0 ≤ x 0 ∧ x 0 ≤ b₀ := by
  rw [NLProblem.mem_omega_iff, intervalNLP_r_apply, Fin.forall_fin_two]
  dsimp
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma intervalNLP_omega_nonempty {b₀ c : ℝ} (hb : 0 ≤ b₀) :
    (intervalNLP b₀ c).omega.Nonempty :=
  ⟨vec1 0, (mem_intervalNLP_omega_iff b₀ c _).2 ⟨le_rfl, hb⟩⟩

private lemma isCompact_intervalNLP_omega (b₀ c : ℝ) : IsCompact (intervalNLP b₀ c).omega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max |b₀| 1)).of_isClosed_subset
    (intervalNLP b₀ c).isClosed_omega fun x hx ↦ ?_
  obtain ⟨h0, hb⟩ := (mem_intervalNLP_omega_iff b₀ c x).1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
  have habs : |x 0| ≤ |b₀| := abs_le.2 ⟨by linarith [abs_nonneg b₀], hb.trans (le_abs_self b₀)⟩
  exact hnorm ▸ habs.trans (le_max_left _ _)

private lemma contDiff_intervalNLP_f (b₀ c : ℝ) : ContDiff ℝ ⊤ (intervalNLP b₀ c).f := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : (intervalNLP b₀ c).f = fun x ↦ c₀ x := funext fun _ ↦ rfl
  exact heq ▸ c₀.contDiff

private lemma contDiff_intervalNLP_h (b₀ c : ℝ) : ContDiff ℝ ⊤ (intervalNLP b₀ c).h := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : (intervalNLP b₀ c).h =
      fun x ↦ (c₀ x - c) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [intervalNLP, c₀]
  rw [heq]
  exact (c₀.contDiff.sub contDiff_const).smul contDiff_const

private lemma diff_intervalNLP_f (b₀ c : ℝ) : Differentiable ℝ (intervalNLP b₀ c).f :=
  ((contDiff_intervalNLP_f b₀ c).of_le (by simp)).differentiable one_ne_zero

private lemma diff_intervalNLP_h (b₀ c : ℝ) : Differentiable ℝ (intervalNLP b₀ c).h :=
  ((contDiff_intervalNLP_h b₀ c).of_le (by simp)).differentiable one_ne_zero

private lemma gradient_intervalNLP_f (b₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (intervalNLP b₀ c).f x = vec1 1 := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt (intervalNLP b₀ c).f c₀ x := c₀.hasFDerivAt
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)).gradient
  ext dx
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, vec1, c₀]

private lemma gradient_intervalNLP_hComp0 (b₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ ((intervalNLP b₀ c).hComp 0) x = vec1 1 := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd0 : HasFDerivAt (fun y ↦ c₀ y - c) c₀ x := c₀.hasFDerivAt.sub_const c
  have hfd : HasFDerivAt ((intervalNLP b₀ c).hComp 0) c₀ x :=
    hfd0.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)).gradient
  ext dx
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, vec1, c₀]

private lemma gradient_intervalNLP_augLagrangian (b₀ c q : ℝ)
    (ν x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z ↦ (intervalNLP b₀ c).augLagrangian q z ν) x =
      vec1 (1 + ν 0 + 2 * q * (x 0 - c)) := by
  rw [NLProblem.gradient_augLagrangian (intervalNLP b₀ c) q ν
      (diff_intervalNLP_f b₀ c x) (diff_intervalNLP_h b₀ c x),
    gradient_intervalNLP_f, NLProblem.jacobianHTranspose_def]
  ext j; fin_cases j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [gradient_intervalNLP_hComp0]
  dsimp [intervalNLP, vec1]; ring

private lemma lagrangianGradX_intervalNLP (b₀ c : ℝ) (x lam : EuclideanSpace ℝ (Fin 1))
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (intervalNLP b₀ c).lagrangianGradX x lam μ = vec1 (1 + lam 0 + (μ 0 - μ 1)) := by
  rw [NLProblem.lagrangianGradX_eq (intervalNLP b₀ c) lam μ
      (diff_intervalNLP_f b₀ c x) (diff_intervalNLP_h b₀ c x),
    gradient_intervalNLP_f, NLProblem.jacobianHTranspose_def]
  ext j; fin_cases j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [gradient_intervalNLP_hComp0]
  dsimp [intervalNLP, vec1]; ring

private lemma hasLICQ_intervalNLP_of_Ioo {b₀ c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < x 0) (hxb : x 0 < b₀) : (intervalNLP b₀ c).HasLICQ x := by
  let P := intervalNLP b₀ c
  have h0 : (0 : Fin 2) ∉ P.activeSet x := by
    rw [P.mem_activeSet_iff, intervalNLP_r_apply]; dsimp; linarith
  have h1 : (1 : Fin 2) ∉ P.activeSet x := by
    rw [P.mem_activeSet_iff, intervalNLP_r_apply]; dsimp; linarith
  rw [P.hasLICQ_iff_forall_eq_zero]
  intro lam μ hsupp hcomb
  have hμ0 : μ 0 = 0 := hsupp 0 h0
  have hμ1 : μ 1 = 0 := hsupp 1 h1
  have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcomb
  rw [NLProblem.jacobianHTranspose_def] at hc0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hμ0, hμ1] at hc0
  rw [gradient_intervalNLP_hComp0] at hc0
  dsimp [P, intervalNLP, vec1] at hc0
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i; dsimp; linarith
  · ext j; fin_cases j <;> assumption

private lemma pasaProj_intervalNLP_eq {b₀ c q α : ℝ} {hne : (intervalNLP b₀ c).omega.Nonempty}
    {ν x : EuclideanSpace ℝ (Fin 1)}
    (hmem : vec1 (x 0 - α * (1 + ν 0 + 2 * q * (x 0 - c))) ∈ (intervalNLP b₀ c).omega) :
    (intervalNLP b₀ c).pasaProj hne q ν x α =
      vec1 (x 0 - α * (1 + ν 0 + 2 * q * (x 0 - c))) := by
  let P := intervalNLP b₀ c
  rw [P.pasaProj_def, eq_comm,
    GameTheory.eq_hilbertProjection_iff hne P.isClosed_omega.isComplete P.convex_omega]
  refine ⟨hmem, fun w _ ↦ ?_⟩
  have hsub : x - α • ∇ (fun z ↦ P.augLagrangian q z ν) x -
      vec1 (x 0 - α * (1 + ν 0 + 2 * q * (x 0 - c))) = 0 := by
    rw [gradient_intervalNLP_augLagrangian]
    ext j; fin_cases j; simp [vec1]
  rw [hsub, inner_zero_left]

private lemma pasaProj_intervalNLP_eq_zero {b₀ c q α : ℝ} (hb : 0 ≤ b₀)
    {hne : (intervalNLP b₀ c).omega.Nonempty} {ν x : EuclideanSpace ℝ (Fin 1)}
    (hle : x 0 - α * (1 + ν 0 + 2 * q * (x 0 - c)) ≤ 0) :
    (intervalNLP b₀ c).pasaProj hne q ν x α = vec1 0 := by
  let P := intervalNLP b₀ c
  rw [P.pasaProj_def, eq_comm,
    GameTheory.eq_hilbertProjection_iff hne P.isClosed_omega.isComplete P.convex_omega]
  refine ⟨(mem_intervalNLP_omega_iff b₀ c _).2 ⟨le_rfl, hb⟩, fun w hw ↦ ?_⟩
  have hw0 : 0 ≤ w 0 := ((mem_intervalNLP_omega_iff b₀ c w).1 hw).1
  rw [gradient_intervalNLP_augLagrangian, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, vec1_apply]
  nlinarith

private lemma pasaMultiplier_intervalNLP_eq_zero {b₀ c q : ℝ}
    {hne : (intervalNLP b₀ c).omega.Nonempty} {ν x : EuclideanSpace ℝ (Fin 1)}
    (hy0 : 0 < ((intervalNLP b₀ c).pasaProj hne q ν x 1) 0)
    (hyb : ((intervalNLP b₀ c).pasaProj hne q ν x 1) 0 < b₀) :
    (intervalNLP b₀ c).pasaMultiplier hne q ν x 1 = 0 := by
  let P := intervalNLP b₀ c
  have hcs0 := P.pasaMultiplier_compl_slackness hne q ν x 1 0
  have hcs1 := P.pasaMultiplier_compl_slackness hne q ν x 1 1
  rw [intervalNLP_r_apply] at hcs0 hcs1
  dsimp at hcs0 hcs1
  have hr0 : (P.pasaProj hne q ν x 1) 0 - b₀ ≠ 0 := by linarith
  have hr1 : -(P.pasaProj hne q ν x 1) 0 ≠ 0 := by linarith
  ext j; fin_cases j
  · exact (mul_eq_zero.1 hcs0).resolve_right hr0
  · exact (mul_eq_zero.1 hcs1).resolve_right hr1

private lemma activeNullspace_intervalNLP_Ioo {b₀ c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : 0 < x 0) (hxb : x 0 < b₀) :
    (intervalNLP b₀ c).activeNullspace x = ⊤ := by
  let P := intervalNLP b₀ c
  rw [eq_top_iff]
  intro d _ j hj
  rw [P.mem_activeSet_iff, intervalNLP_r_apply] at hj
  fin_cases j <;> dsimp at hj <;> linarith

private lemma pasaLocalError_intervalNLP_Ioo {b₀ c q : ℝ} (ν : EuclideanSpace ℝ (Fin 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0) (hxb : x 0 < b₀) :
    (intervalNLP b₀ c).pasaLocalError q ν x = |1 + ν 0 + 2 * q * (x 0 - c)| := by
  let P := intervalNLP b₀ c
  rw [P.pasaLocalError_def, activeNullspace_intervalNLP_Ioo hx0 hxb,
    Submodule.starProjection_top, ContinuousLinearMap.id_apply,
    gradient_intervalNLP_augLagrangian]
  have hsq : ‖vec1 (1 + ν 0 + 2 * q * (x 0 - c))‖ ^ 2 = |1 + ν 0 + 2 * q * (x 0 - c)| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, vec1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma activeFaceDir_intervalNLP_Ioo {b₀ c q : ℝ} (ν : EuclideanSpace ℝ (Fin 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx0 : 0 < x 0) (hxb : x 0 < b₀) :
    (intervalNLP b₀ c).activeFaceDir q ν x = vec1 (-(1 + ν 0 + 2 * q * (x 0 - c))) := by
  let P := intervalNLP b₀ c
  rw [P.activeFaceDir_def, activeNullspace_intervalNLP_Ioo hx0 hxb,
    Submodule.starProjection_top, ContinuousLinearMap.id_apply,
    gradient_intervalNLP_augLagrangian]
  ext j; fin_cases j; simp [vec1]

private lemma backtrackArmijoExp_eq {φ : ℝ → ℝ} {β σ D : ℝ} {j : ℕ}
    (hj : φ (β ^ j) ≤ φ 0 + σ * β ^ j * D)
    (hmin : ∀ k < j, φ 0 + σ * β ^ k * D < φ (β ^ k)) :
    Optimization.backtrackArmijoExp φ β σ D = j := by
  rw [Optimization.backtrackArmijoExp_def, dite_eq_left ⟨j, hj⟩]
  exact (Nat.find_eq_iff ⟨j, hj⟩).2 ⟨hj, fun k hk ↦ not_le.2 (hmin k hk)⟩

private lemma ofInitial_u_succ_of_phaseTwo {n ℓ m : ℕ} (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ θ : ℝ}
    (hαMin : 0 < αMin) (hα : ∀ i, α i ∈ Icc αMin αMax) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ) (k : ℕ) :
    let u := (ModifiedPASATrace.ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0).u
    θ * P.errorMult0 (u (k + 1)) (ν + (2 * q) • P.h (u (k + 1)))
        (P.pasaMultiplier hne q ν (u (k + 1)) 1) ≤ P.pasaLocalError q ν (u (k + 1)) →
      u (k + 2) = P.activeFaceStep q ν η δ (u (k + 1)) := by
  intro u htwo
  let T := ModifiedPASATrace.ofInitial P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0
  have hθ : T.θ (k + 1) = θ :=
    ModifiedPASATrace.ofInitial_θ_eq P hne ν q u₀ M hM α hαMin hα hη0 hη1 hδ0 hδ1 hθ0 (k + 1)
  have hisTwo : T.θ (k + 1) * P.errorMult0 (T.u (k + 1)) (ν + (2 * q) • P.h (T.u (k + 1)))
      (P.pasaMultiplier hne q ν (T.u (k + 1)) 1) ≤ P.pasaLocalError q ν (T.u (k + 1)) := by
    rw [hθ]; exact htwo
  have hstep : T.u (k + 2) =
      (@ite (ℕ → EuclideanSpace ℝ (Fin n) × ℝ)
        (T.θ (k + 1) * P.errorMult0 (T.u (k + 1)) (ν + (2 * q) • P.h (T.u (k + 1)))
            (P.pasaMultiplier hne q ν (T.u (k + 1)) 1) ≤
          P.pasaLocalError q ν (T.u (k + 1)))
        (Classical.propDecidable _)
        (Function.update _ (k + 1) (P.activeFaceStep q ν η δ (T.u (k + 1)), T.θ (k + 1)))
        _ (k + 1)).1 := rfl
  change T.u (k + 2) = P.activeFaceStep q ν η δ (T.u (k + 1))
  rw [hstep]
  simp only [hisTwo, ↓reduceIte, Function.update_self]

private lemma intervalNLP_two_one_activeFaceStep_gen {η x₀ : ℝ} (j : ℕ)
    (hx_gt : 3 / 4 < x₀) (hx_le : x₀ ≤ 1)
    (hj : (2 * η ^ j - 1 / 2) * η ^ j ≤ 0)
    (hmin : ∀ k < j, 0 < (2 * η ^ k - 1 / 2) * η ^ k) :
    (intervalNLP 2 1).activeFaceStep 2 0 η (1 / 2) (vec1 x₀) =
      vec1 (x₀ - η ^ j * (4 * x₀ - 3)) := by
  let P := intervalNLP 2 1
  let x := vec1 x₀
  have hx0 : 0 < x 0 := by dsimp [x, vec1]; linarith
  have hxb : x 0 < 2 := by dsimp [x, vec1]; linarith
  have hg : 1 + (0 : EuclideanSpace ℝ (Fin 1)) 0 + 2 * 2 * (x 0 - 1) = 4 * x₀ - 3 := by
    dsimp [x, vec1]; ring
  have hg_pos : 0 < 4 * x₀ - 3 := by linarith
  have he_pos : P.pasaLocalError 2 0 x ≠ 0 := by
    rw [pasaLocalError_intervalNLP_Ioo _ hx0 hxb, hg, abs_of_pos hg_pos]
    exact hg_pos.ne'
  have hd_eq : P.activeFaceDir 2 0 x = vec1 (-(4 * x₀ - 3)) := by
    rw [activeFaceDir_intervalNLP_Ioo _ hx0 hxb, hg]
  have htBar : P.activeFaceStepMax x (P.activeFaceDir 2 0 x) = 1 := by
    refine le_antisymm (P.activeFaceStepMax_le_one x _) ?_
    rw [P.activeFaceStepMax_def, Finset.le_min'_iff]
    intro t ht
    rw [NLProblem.mem_activeFaceCandFinset_iff] at ht
    rcases ht with rfl | ⟨i, -, hcond, rfl⟩
    · exact le_rfl
    · fin_cases i
      · dsimp at hcond
        have h0 : ⟪P.row 0, P.activeFaceDir 2 0 x⟫_ℝ = -(4 * x₀ - 3) := by
          rw [hd_eq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, P, intervalNLP, vec1]
        linarith
      · change 1 ≤ (-P.r x 1) / ⟪P.row 1, P.activeFaceDir 2 0 x⟫_ℝ
        have hden : ⟪P.row 1, P.activeFaceDir 2 0 x⟫_ℝ = 4 * x₀ - 3 := by
          rw [hd_eq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, P, intervalNLP, vec1]
        have hnum : -P.r x 1 = x₀ := by rw [intervalNLP_r_apply]; dsimp [x, vec1]; ring
        rw [hnum, hden, one_le_div hg_pos]; linarith
  rw [P.activeFaceStep_armijo_eq 2 0 η (1 / 2) x he_pos
    (by rw [htBar]; exact fun h ↦ lt_irrefl (1 : ℝ) h.1), htBar]
  have hD : 1 * ⟪∇ (fun z ↦ P.augLagrangian 2 z 0) x, P.activeFaceDir 2 0 x⟫_ℝ =
      -((4 * x₀ - 3) ^ 2) := by
    rw [one_mul, gradient_intervalNLP_augLagrangian, hd_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, vec1_apply]
    rw [hg]; ring
  have hφ_eq : ∀ s : ℝ,
      P.augLagrangian 2 (x + (1 * s) • P.activeFaceDir 2 0 x) 0 -
        (P.augLagrangian 2 x 0 + (1 / 2) * s *
          (1 * ⟪∇ (fun z ↦ P.augLagrangian 2 z 0) x, P.activeFaceDir 2 0 x⟫_ℝ)) =
        (2 * s - 1 / 2) * s * (4 * x₀ - 3) ^ 2 := fun s ↦ by
    rw [hD, NLProblem.augLagrangian_apply, NLProblem.augLagrangian_apply, hd_eq]
    simp only [inner_zero_left, add_zero, one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    dsimp [P, intervalNLP, x, vec1]; ring
  have hexp : Optimization.backtrackArmijoExp
      (fun s ↦ P.augLagrangian 2 (x + (1 * s) • P.activeFaceDir 2 0 x) 0) η (1 / 2)
      (1 * ⟪∇ (fun z ↦ P.augLagrangian 2 z 0) x, P.activeFaceDir 2 0 x⟫_ℝ) = j := by
    refine backtrackArmijoExp_eq ?_ (fun k hk ↦ ?_)
    · have hkj := hφ_eq (η ^ j)
      have hle : (2 * η ^ j - 1 / 2) * η ^ j * (4 * x₀ - 3) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hj (sq_nonneg _)
      simp only [mul_zero, zero_smul, add_zero] at hkj ⊢; linarith
    · have hk0 := hφ_eq (η ^ k)
      have hpos : 0 < (2 * η ^ k - 1 / 2) * η ^ k * (4 * x₀ - 3) ^ 2 :=
        mul_pos (hmin k hk) (sq_pos_of_pos hg_pos)
      simp only [mul_zero, zero_smul, add_zero] at hk0 ⊢; linarith
  rw [hexp, hd_eq, one_mul]
  ext i; fin_cases i; simp [x, vec1]; ring

private lemma intervalNLP_two_one_activeFaceStep {η x₀ : ℝ}
    (hη0 : 0 < η) (_hη1 : η < 1) (hx_gt : 3 / 4 < x₀) (hx_le : x₀ ≤ 1)
    (hs1 : η ≤ 1 / 4) :
    (intervalNLP 2 1).activeFaceStep 2 0 η (1 / 2) (vec1 x₀) =
      vec1 (x₀ - η * (4 * x₀ - 3)) := by
  simpa only [pow_one] using
    intervalNLP_two_one_activeFaceStep_gen 1 hx_gt hx_le
      (by rw [pow_one]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
      (fun k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.1 hk; norm_num)

private lemma intervalNLP_two_one_activeFaceStep_half (x₀ : ℝ)
    (hx_gt : 3 / 4 < x₀) (hx_le : x₀ ≤ 1) :
    (intervalNLP 2 1).activeFaceStep 2 0 (1 / 2) (1 / 2) (vec1 x₀) =
      vec1 (x₀ - (1 / 4) * (4 * x₀ - 3)) := by
  simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
    intervalNLP_two_one_activeFaceStep_gen (η := 1 / 2) 2 hx_gt hx_le (by norm_num)
      (fun k hk ↦ by interval_cases k <;> norm_num)

end IntervalNLPHelpers

/-! ### 1. Penalty-Update Stagnation Counterexample (`stagnationNLP`) -/

/-- Smooth 1D box-constrained nonlinear program on `Ω = [-5, 5]` (`n = 1, ℓ = 1, m = 2`) with
nonconvex objective `f(x) = -x₀²` and linear equality constraint `h(x) = [x₀]`. -/
@[expose] def stagnationNLP : NLProblem 1 1 2 where
  f x := -(x 0) ^ 2
  h x := WithLp.toLp 2 ![x 0]
  A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
  b := WithLp.toLp 2 ![(5 : ℝ), (5 : ℝ)]

/-- Definitional unfolding of `stagnationNLP`. -/
theorem stagnationNLP_def :
    stagnationNLP =
      { f := fun x ↦ -(x 0) ^ 2
        h := fun x ↦ WithLp.toLp 2 ![x 0]
        A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
        b := WithLp.toLp 2 ![(5 : ℝ), (5 : ℝ)] } := rfl

section StagnationNLPHelpers

private def aSeq (k : ℕ) : ℝ := 1 - (1 / 4 : ℝ) * (1 / 7 : ℝ) ^ k

private lemma aSeq_zero : aSeq 0 = 3 / 4 := by
  dsimp [aSeq]; norm_num

private lemma aSeq_succ (k : ℕ) : aSeq (k + 1) = (aSeq k + 6) / 7 := by
  dsimp [aSeq]; rw [pow_succ']; ring

private lemma aSeq_ge (k : ℕ) : 3 / 4 ≤ aSeq k := by
  dsimp [aSeq]
  have hpow : (1 / 7 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma aSeq_ge_one (k : ℕ) : 27 / 28 ≤ aSeq (k + 1) := by
  dsimp [aSeq]
  have hpow : (1 / 7 : ℝ) ^ (k + 1) ≤ 1 / 7 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  linarith

private lemma aSeq_lt_one (k : ℕ) : aSeq k < 1 := by
  dsimp [aSeq]
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (1 / 7 : ℝ) ^ k := by positivity
  linarith

private lemma tendsto_aSeq : Tendsto aSeq atTop (𝓝 1) := by
  have hpow : Tendsto (fun k ↦ (1 / 7 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k ↦ (1 : ℝ) - (1 / 4 : ℝ) * (1 / 7 : ℝ) ^ k) atTop
      (𝓝 ((1 : ℝ) - (1 / 4 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  rw [mul_zero, sub_zero] at hlim
  exact hlim

private lemma stagnationNLP_r_apply (x : EuclideanSpace ℝ (Fin 1)) :
    stagnationNLP.r x = WithLp.toLp 2 ![x 0 - 5, -x 0 - 5] := by
  ext j; rw [NLProblem.r_apply]
  fin_cases j <;> simp [stagnationNLP, Matrix.mulVec, dotProduct]

private lemma mem_stagnationNLP_omega_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ stagnationNLP.omega ↔ -5 ≤ x 0 ∧ x 0 ≤ 5 := by
  rw [NLProblem.mem_omega_iff, stagnationNLP_r_apply, Fin.forall_fin_two]
  dsimp
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h5⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma stagnationNLP_omega_nonempty : stagnationNLP.omega.Nonempty :=
  ⟨vec1 0, (mem_stagnationNLP_omega_iff _).2 (by dsimp [vec1]; norm_num)⟩

private lemma isCompact_stagnationNLP_omega : IsCompact stagnationNLP.omega := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 5).of_isClosed_subset
    stagnationNLP.isClosed_omega fun x hx ↦ ?_
  obtain ⟨h0, h5⟩ := (mem_stagnationNLP_omega_iff x).1 hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
  have habs : |x 0| ≤ 5 := abs_le.2 ⟨h0, h5⟩
  exact hnorm ▸ habs

private lemma contDiff_stagnationNLP_f : ContDiff ℝ ⊤ stagnationNLP.f := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : stagnationNLP.f = fun x ↦ -((c₀ x) ^ 2) := funext fun _ ↦ rfl
  rw [heq]
  exact (c₀.contDiff.pow 2).neg

private lemma contDiff_stagnationNLP_h : ContDiff ℝ ⊤ stagnationNLP.h := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : stagnationNLP.h =
      fun x ↦ c₀ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [stagnationNLP, c₀]
  rw [heq]
  exact c₀.contDiff.smul contDiff_const

private lemma diff_stagnationNLP_f : Differentiable ℝ stagnationNLP.f :=
  (contDiff_stagnationNLP_f.of_le (by simp)).differentiable one_ne_zero

private lemma diff_stagnationNLP_h : Differentiable ℝ stagnationNLP.h :=
  (contDiff_stagnationNLP_h.of_le (by simp)).differentiable one_ne_zero

private lemma gradient_stagnationNLP_f (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ stagnationNLP.f x = vec1 (-2 * x 0) := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt stagnationNLP.f (-((2 • c₀ x ^ (2 - 1)) • c₀)) x :=
    (c₀.hasFDerivAt.pow 2).neg
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)).gradient
  ext dx
  simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_one, vec1_apply, c₀]
  norm_num; ring

private lemma gradient_stagnationNLP_hComp0 (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (stagnationNLP.hComp 0) x = vec1 1 := by
  let c₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt (stagnationNLP.hComp 0) c₀ x :=
    c₀.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine (hasGradientAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)).gradient
  ext dx
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, vec1, c₀]

private lemma gradient_stagnationNLP_augLagrangian (q : ℝ) (ν x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z ↦ stagnationNLP.augLagrangian q z ν) x =
      vec1 (-2 * x 0 + ν 0 + 2 * q * x 0) := by
  rw [NLProblem.gradient_augLagrangian stagnationNLP q ν
      (diff_stagnationNLP_f x) (diff_stagnationNLP_h x),
    gradient_stagnationNLP_f, NLProblem.jacobianHTranspose_def]
  ext j; fin_cases j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [gradient_stagnationNLP_hComp0]
  dsimp [stagnationNLP, vec1]; ring

private lemma lagrangianGradX_stagnationNLP (x lam : EuclideanSpace ℝ (Fin 1))
    (μ : EuclideanSpace ℝ (Fin 2)) :
    stagnationNLP.lagrangianGradX x lam μ = vec1 (-2 * x 0 + lam 0 + (μ 0 - μ 1)) := by
  rw [NLProblem.lagrangianGradX_eq stagnationNLP lam μ
      (diff_stagnationNLP_f x) (diff_stagnationNLP_h x),
    gradient_stagnationNLP_f, NLProblem.jacobianHTranspose_def]
  ext j; fin_cases j
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [gradient_stagnationNLP_hComp0]
  dsimp [stagnationNLP, vec1]; ring

private lemma hasLICQ_stagnationNLP_of_Ioo {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : -5 < x 0) (hx1 : x 0 < 5) : stagnationNLP.HasLICQ x := by
  have h0 : (0 : Fin 2) ∉ stagnationNLP.activeSet x := by
    rw [stagnationNLP.mem_activeSet_iff, stagnationNLP_r_apply]; dsimp; linarith
  have h1 : (1 : Fin 2) ∉ stagnationNLP.activeSet x := by
    rw [stagnationNLP.mem_activeSet_iff, stagnationNLP_r_apply]; dsimp; linarith
  rw [stagnationNLP.hasLICQ_iff_forall_eq_zero]
  intro lam μ hsupp hcomb
  have hμ0 : μ 0 = 0 := hsupp 0 h0
  have hμ1 : μ 1 = 0 := hsupp 1 h1
  have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcomb
  rw [NLProblem.jacobianHTranspose_def] at hc0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hμ0, hμ1] at hc0
  rw [gradient_stagnationNLP_hComp0] at hc0
  dsimp [stagnationNLP, vec1] at hc0
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i; dsimp; linarith
  · ext j; fin_cases j <;> assumption

private lemma pasaProj_stagnationNLP_eq {q α : ℝ} {hne : stagnationNLP.omega.Nonempty}
    {ν x : EuclideanSpace ℝ (Fin 1)}
    (hmem : vec1 (x 0 - α * (-2 * x 0 + ν 0 + 2 * q * x 0)) ∈ stagnationNLP.omega) :
    stagnationNLP.pasaProj hne q ν x α =
      vec1 (x 0 - α * (-2 * x 0 + ν 0 + 2 * q * x 0)) := by
  rw [stagnationNLP.pasaProj_def, eq_comm,
    GameTheory.eq_hilbertProjection_iff hne stagnationNLP.isClosed_omega.isComplete
      stagnationNLP.convex_omega]
  refine ⟨hmem, fun w _ ↦ ?_⟩
  have hsub : x - α • ∇ (fun z ↦ stagnationNLP.augLagrangian q z ν) x -
      vec1 (x 0 - α * (-2 * x 0 + ν 0 + 2 * q * x 0)) = 0 := by
    rw [gradient_stagnationNLP_augLagrangian]
    ext j; fin_cases j; simp [vec1]
  rw [hsub, inner_zero_left]

private lemma pasaMultiplier_stagnationNLP_eq_zero {q : ℝ} {hne : stagnationNLP.omega.Nonempty}
    {ν x : EuclideanSpace ℝ (Fin 1)} (hy0 : -5 < (stagnationNLP.pasaProj hne q ν x 1) 0)
    (hy1 : (stagnationNLP.pasaProj hne q ν x 1) 0 < 5) :
    stagnationNLP.pasaMultiplier hne q ν x 1 = 0 := by
  have hcs0 := stagnationNLP.pasaMultiplier_compl_slackness hne q ν x 1 0
  have hcs1 := stagnationNLP.pasaMultiplier_compl_slackness hne q ν x 1 1
  rw [stagnationNLP_r_apply] at hcs0 hcs1
  dsimp at hcs0 hcs1
  have hr0 : (stagnationNLP.pasaProj hne q ν x 1) 0 - 5 ≠ 0 := by linarith
  have hr1 : -(stagnationNLP.pasaProj hne q ν x 1) 0 - 5 ≠ 0 := by linarith
  ext j; fin_cases j
  · exact (mul_eq_zero.1 hcs0).resolve_right hr0
  · exact (mul_eq_zero.1 hcs1).resolve_right hr1

private lemma pasaMultiplier_stagnationNLP_q2 {hne : stagnationNLP.omega.Nonempty}
    {ν x : EuclideanSpace ℝ (Fin 1)} (hlo : -5 < -x 0 - ν 0) (hhi : -x 0 - ν 0 < 5) :
    stagnationNLP.pasaMultiplier hne 2 ν x 1 = 0 := by
  have heq : x 0 - 1 * (-2 * x 0 + ν 0 + 2 * 2 * x 0) = -x 0 - ν 0 := by ring
  have hmem : vec1 (x 0 - 1 * (-2 * x 0 + ν 0 + 2 * 2 * x 0)) ∈ stagnationNLP.omega := by
    rw [heq]; exact (mem_stagnationNLP_omega_iff _).2 (by dsimp [vec1]; constructor <;> linarith)
  have hproj :=
    pasaProj_stagnationNLP_eq (q := 2) (α := 1) (hne := hne) (ν := ν) (x := x) hmem
  exact pasaMultiplier_stagnationNLP_eq_zero
    (by rw [hproj, heq]; dsimp [vec1]; exact hlo)
    (by rw [hproj, heq]; dsimp [vec1]; exact hhi)

private lemma activeNullspace_stagnationNLP_Ioo {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : -5 < x 0) (hx1 : x 0 < 5) :
    stagnationNLP.activeNullspace x = ⊤ := by
  rw [eq_top_iff]
  intro d _ j hj
  rw [stagnationNLP.mem_activeSet_iff, stagnationNLP_r_apply] at hj
  fin_cases j <;> dsimp at hj <;> linarith

private lemma pasaLocalError_stagnationNLP_Ioo {q : ℝ} (ν : EuclideanSpace ℝ (Fin 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx0 : -5 < x 0) (hx1 : x 0 < 5) :
    stagnationNLP.pasaLocalError q ν x = |-2 * x 0 + ν 0 + 2 * q * x 0| := by
  rw [stagnationNLP.pasaLocalError_def, activeNullspace_stagnationNLP_Ioo hx0 hx1,
    Submodule.starProjection_top, ContinuousLinearMap.id_apply,
    gradient_stagnationNLP_augLagrangian]
  have hsq : ‖vec1 (-2 * x 0 + ν 0 + 2 * q * x 0)‖ ^ 2 =
      |-2 * x 0 + ν 0 + 2 * q * x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, vec1_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma activeFaceDir_stagnationNLP_Ioo {q : ℝ} (ν : EuclideanSpace ℝ (Fin 1))
    {x : EuclideanSpace ℝ (Fin 1)} (hx0 : -5 < x 0) (hx1 : x 0 < 5) :
    stagnationNLP.activeFaceDir q ν x = vec1 (-(-2 * x 0 + ν 0 + 2 * q * x 0)) := by
  rw [stagnationNLP.activeFaceDir_def, activeNullspace_stagnationNLP_Ioo hx0 hx1,
    Submodule.starProjection_top, ContinuousLinearMap.id_apply,
    gradient_stagnationNLP_augLagrangian]
  ext j; fin_cases j; simp [vec1]

private lemma stagnationNLP_activeFaceStep {s a : ℝ} (hs : s = 1 ∨ s = -1)
    (ha0 : 3 / 4 ≤ a) (ha1 : a < 1) :
    stagnationNLP.activeFaceStep 2 (vec1 (s * (3 / 2))) (4 / 7) (1 / 4) (vec1 (s * a)) =
      vec1 (-s * ((a + 6) / 7)) := by
  let x := vec1 (s * a)
  let ν := vec1 (s * (3 / 2))
  let g := s * (2 * a + 3 / 2)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hxa : -1 < x 0 ∧ x 0 < 1 := by
    rcases hs with rfl | rfl <;> dsimp [x, vec1] <;> constructor <;> linarith
  have hx0 : -5 < x 0 := by linarith
  have hx1 : x 0 < 5 := by linarith
  have hg_eq : -2 * x 0 + ν 0 + 2 * 2 * x 0 = g := by dsimp [x, ν, g, vec1]; ring
  have hg_abs : |g| = 2 * a + 3 / 2 := by
    dsimp [g]; rw [abs_mul, habs_s, one_mul, abs_of_pos (by linarith)]
  have hg_sq : g ^ 2 = (2 * a + 3 / 2) ^ 2 := by
    dsimp [g]; rw [mul_pow, show s ^ 2 = 1 by nlinarith [hs2], one_mul]
  have he_pos : stagnationNLP.pasaLocalError 2 ν x ≠ 0 := by
    rw [pasaLocalError_stagnationNLP_Ioo ν hx0 hx1, hg_eq, hg_abs]; linarith
  have hd_eq : stagnationNLP.activeFaceDir 2 ν x = vec1 (-g) := by
    rw [activeFaceDir_stagnationNLP_Ioo ν hx0 hx1, hg_eq]
  have htBar : stagnationNLP.activeFaceStepMax x (stagnationNLP.activeFaceDir 2 ν x) = 1 := by
    refine le_antisymm (stagnationNLP.activeFaceStepMax_le_one x _) ?_
    rw [stagnationNLP.activeFaceStepMax_def, Finset.le_min'_iff]
    intro t ht
    rw [NLProblem.mem_activeFaceCandFinset_iff] at ht
    rcases ht with rfl | ⟨j, -, hcond, rfl⟩
    · exact le_rfl
    · fin_cases j
      · change 1 ≤ (-stagnationNLP.r x 0) /
          ⟪stagnationNLP.row 0, stagnationNLP.activeFaceDir 2 ν x⟫_ℝ
        have hden : ⟪stagnationNLP.row 0, stagnationNLP.activeFaceDir 2 ν x⟫_ℝ = -g := by
          rw [hd_eq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, stagnationNLP, vec1]
        have hden_pos : 0 < -g := hden ▸ hcond
        have hnum : -stagnationNLP.r x 0 = 5 - x 0 := by
          rw [stagnationNLP_r_apply]; dsimp; ring
        have hbd : -g ≤ |g| := neg_le_abs g
        rw [hnum, hden, one_le_div hden_pos]; linarith
      · change 1 ≤ (-stagnationNLP.r x 1) /
          ⟪stagnationNLP.row 1, stagnationNLP.activeFaceDir 2 ν x⟫_ℝ
        have hden : ⟪stagnationNLP.row 1, stagnationNLP.activeFaceDir 2 ν x⟫_ℝ = g := by
          rw [hd_eq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, stagnationNLP, vec1]
        have hden_pos : 0 < g := hden ▸ hcond
        have hnum : -stagnationNLP.r x 1 = 5 + x 0 := by
          rw [stagnationNLP_r_apply]; dsimp; ring
        have hbd : g ≤ |g| := le_abs_self g
        rw [hnum, hden, one_le_div hden_pos]; linarith
  rw [stagnationNLP.activeFaceStep_armijo_eq 2 ν (4 / 7) (1 / 4) x he_pos
    (by rw [htBar]; exact fun h ↦ lt_irrefl (1 : ℝ) h.1), htBar]
  have hD : 1 * ⟪∇ (fun z ↦ stagnationNLP.augLagrangian 2 z ν) x,
      stagnationNLP.activeFaceDir 2 ν x⟫_ℝ = -(g ^ 2) := by
    rw [one_mul, gradient_stagnationNLP_augLagrangian, hd_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, vec1_apply]
    rw [hg_eq]; ring
  have hφ_eq : ∀ t : ℝ,
      stagnationNLP.augLagrangian 2 (x + (1 * t) • stagnationNLP.activeFaceDir 2 ν x) ν -
        (stagnationNLP.augLagrangian 2 x ν + (1 / 4) * t *
          (1 * ⟪∇ (fun z ↦ stagnationNLP.augLagrangian 2 z ν) x,
            stagnationNLP.activeFaceDir 2 ν x⟫_ℝ)) =
        t * (t - 3 / 4) * g ^ 2 := fun t ↦ by
    rw [hD, NLProblem.augLagrangian_apply, NLProblem.augLagrangian_apply, hd_eq]
    simp only [one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    dsimp [stagnationNLP, x, ν, g, vec1]; ring
  have hexp : Optimization.backtrackArmijoExp
      (fun t ↦ stagnationNLP.augLagrangian 2
        (x + (1 * t) • stagnationNLP.activeFaceDir 2 ν x) ν) (4 / 7) (1 / 4)
      (1 * ⟪∇ (fun z ↦ stagnationNLP.augLagrangian 2 z ν) x,
        stagnationNLP.activeFaceDir 2 ν x⟫_ℝ) = 1 := by
    refine backtrackArmijoExp_eq ?_ (fun k hk ↦ ?_)
    · have hk1 := hφ_eq ((4 / 7 : ℝ) ^ 1)
      rw [pow_one] at hk1 ⊢
      have hle : (4 / 7 : ℝ) * (4 / 7 - 3 / 4) * g ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
      simp only [mul_zero, zero_smul, add_zero] at hk1 ⊢
      linarith
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      have hk0 := hφ_eq ((4 / 7 : ℝ) ^ 0)
      rw [pow_zero] at hk0 ⊢
      have hg_pos : 0 < g ^ 2 := by rw [hg_sq]; positivity
      have hpos : 0 < (1 : ℝ) * (1 - 3 / 4) * g ^ 2 := by positivity
      simp only [mul_zero, zero_smul, add_zero] at hk0 ⊢
      linarith
  rw [hexp, hd_eq, one_mul, pow_one]
  ext j; fin_cases j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, g, vec1]
  dsimp; ring

end StagnationNLPHelpers

/-- **Counterexample 1 (Phase-1 penalty stagnation under literal Algorithm 3,
`global-npasa.tex:187, 188, 190, 192`)**: on the smooth compact 1D problem `stagnationNLP`
(`Ω = [-5, 5]`, `f(x) = -x₀²`, `h(x) = [x₀]`), updating `q₁ = max{φ, e₀⁻¹} q₀` upon entering
Phase 1 (`k = 0`) and keeping `q_{k+1} = q_k` inside Phase 1 (`k ≥ 1`) violates
`liminf_{k → ∞} E_1 = 0` even though every Phase 1 step runs `ModifiedPASATrace.ofInitial` to its
earliest `E_{m,0} ≤ θ E_c` exit (`u_2 = x_{k+1}`), literal line 188 (`while E_{m,1}(x_k, λ_k,
μ(x_k, 1)) > ε`, here `≥ 9 / 49`) keeps running for every `0 ≤ ε < 9 / 49`, literal line 192
(`E_{m,1}(x_{k+1}, λ_{k+1}, μ_{k+1}) ≤ θ E_c(x_k)`) never branches to Phase 2, `(H1)` holds on
every subproblem, and `(H2)` (`HasLICQ`) holds at every cluster point (`±1 ∈ (-5, 5)`), giving
`q_k ≡ 2` and `liminf_{k → ∞} E_1 = Real.sqrt 5 / 2 > 0`. -/
theorem not_npasa_literal_penalty_stagnation :
    ∃ (hne : stagnationNLP.omega.Nonempty),
      IsCompact stagnationNLP.omega ∧
      ContDiff ℝ ⊤ stagnationNLP.f ∧
      ContDiff ℝ ⊤ stagnationNLP.h ∧
      (∀ x ∈ stagnationNLP.feasibleSet, stagnationNLP.HasLICQ x) ∧
      ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (lam : ℕ → EuclideanSpace ℝ (Fin 1))
        (μ : ℕ → EuclideanSpace ℝ (Fin 2)) (q e : ℕ → ℝ)
        (sub : ∀ k, ModifiedPASATrace stagnationNLP hne
          (globalStepSafeguard (3 / 2) (lam k)) (q (k + 1)))
        (exitOne : ℕ → ℕ),
        x 0 ∈ stagnationNLP.omega ∧ 1 ≤ q 0 ∧
        0 < stagnationNLP.error1 (x 0) (lam 0) (μ 0) ∧
        e 0 = stagnationNLP.error1 (x 0) (lam 0) (μ 0) ∧
        (∀ k, e (k + 1) =
          min (stagnationNLP.error1 (x (k + 1)) (lam (k + 1)) (μ (k + 1))) (e k)) ∧
        q 1 = max (2 : ℝ) (e 0)⁻¹ * q 0 ∧
        (∀ k ≥ 1, q (k + 1) = q k) ∧
        (∀ k, (sub k).u 0 = x k) ∧
        (∀ k, (sub k).θ 1 = 1 / 4) ∧
        (∀ k, 1 ≤ exitOne k) ∧
        (∀ k, (1 / 4) * stagnationNLP.errorCon ((sub k).u 1) <
          stagnationNLP.errorMult0 ((sub k).u 1)
            (globalStepSafeguard (3 / 2) (lam k) +
              (2 * q (k + 1)) • stagnationNLP.h ((sub k).u 1))
            (stagnationNLP.pasaMultiplier hne (q (k + 1))
              (globalStepSafeguard (3 / 2) (lam k)) ((sub k).u 1) 1)) ∧
        (∀ k, x (k + 1) = (sub k).u (exitOne k) ∧
          lam (k + 1) = stagnationNLP.globalStepLam (3 / 2) (q (k + 1)) (lam k)
            ((sub k).u (exitOne k)) ∧
          μ (k + 1) = stagnationNLP.globalStepMu hne (3 / 2) (q (k + 1)) (lam k)
            ((sub k).u (exitOne k))) ∧
        (∀ k, (x (k + 1), lam (k + 1), μ (k + 1)) ∈ stagnationNLP.domainD0) ∧
        (∀ k, stagnationNLP.errorMult0 (x (k + 1)) (lam (k + 1)) (μ (k + 1)) ≤
          (1 / 4) * stagnationNLP.errorCon (x (k + 1))) ∧
        (∀ k, (sub k).SubproblemG1G2) ∧
        (∀ xLim ∈ stagnationNLP.omega,
          MapClusterPt xLim atTop x → stagnationNLP.HasLICQ xLim) ∧
        (∀ k, 9 / 49 ≤ stagnationNLP.errorMult1 (x k) (lam k)
          (stagnationNLP.pasaMultiplier hne (q (k + 1))
            (globalStepSafeguard (3 / 2) (lam k)) (x k) 1)) ∧
        (∀ k, 9 / 49 ≤ stagnationNLP.errorMult1 (x k) (lam k) (μ k)) ∧
        (∀ k, (1 / 4) * stagnationNLP.errorCon (x k) <
          stagnationNLP.errorMult1 (x (k + 1)) (lam (k + 1)) (μ (k + 1))) ∧
        (∀ k ≥ 1, q k = 2) ∧
        Filter.liminf (fun k ↦ stagnationNLP.error1 (x k) (lam k) (μ k)) atTop =
          Real.sqrt 5 / 2 := by
  let P := stagnationNLP
  let hne : P.omega.Nonempty := stagnationNLP_omega_nonempty
  have hcomp := isCompact_stagnationNLP_omega
  have hf_top := contDiff_stagnationNLP_f
  have hh_top := contDiff_stagnationNLP_h
  have hf_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  have hlicq_feas : ∀ x ∈ P.feasibleSet, P.HasLICQ x := by
    intro x hx
    obtain ⟨_, hh0⟩ := (P.mem_feasibleSet_iff).1 hx
    have hx0 : x 0 = 0 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hh0
      dsimp [P, stagnationNLP] at h; exact h
    exact hasLICQ_stagnationNLP_of_Ioo (by linarith) (by linarith)
  have hsign_pow : ∀ k : ℕ, (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow
  have hsq_pow : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rcases hsign_pow k with h | h <;> rw [h] <;> norm_num
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ vec1 ((-1 : ℝ) ^ k * aSeq k)
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    Nat.casesOn k (vec1 (5 / 2)) fun m ↦ vec1 ((-1 : ℝ) ^ (m + 1) * (4 * aSeq (m + 1) - 3 / 2))
  let μ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let q : ℕ → ℝ := fun k ↦ Nat.casesOn k 1 fun _ ↦ 2
  let e : ℕ → ℝ := fun k ↦
    Nat.rec (P.error1 (x 0) (lam 0) (μ 0))
      (fun n prev ↦ min (P.error1 (x (n + 1)) (lam (n + 1)) (μ (n + 1))) prev) k
  have hx_Ioo : ∀ k, -1 < (x k) 0 ∧ (x k) 0 < 1 := fun k ↦ by
    have ha0 : 0 < aSeq k := by linarith [aSeq_ge k]
    have ha1 := aSeq_lt_one k
    rcases hsign_pow k with hk | hk <;> dsimp [x, vec1] <;> rw [hk] <;> constructor <;> linarith
  have hx_om : ∀ k, x k ∈ P.omega := fun k ↦
    (mem_stagnationNLP_omega_iff _).2 ⟨by linarith [(hx_Ioo k).1], by linarith [(hx_Ioo k).2]⟩
  have herr0_sq : P.error1 (x 0) (lam 0) (μ 0) ^ 2 = (5 / 4 : ℝ) ^ 2 := by
    rw [P.error1_sq_eq, P.errorMult1_def, P.errorCon_def, lagrangianGradX_stagnationNLP,
      stagnationNLP_r_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
    dsimp [P, stagnationNLP, x, lam, μ, vec1]
    rw [pow_zero, one_mul, aSeq_zero]; norm_num
  have herr0_eq : P.error1 (x 0) (lam 0) (μ 0) = 5 / 4 := by
    have hnn := P.error1_nonneg (x 0) (lam 0) (μ 0)
    nlinarith [herr0_sq]
  have herr0_pos : 0 < P.error1 (x 0) (lam 0) (μ 0) := by rw [herr0_eq]; norm_num
  have hmax0 : max (2 : ℝ) (P.error1 (x 0) (lam 0) (μ 0))⁻¹ * 1 = 2 := by
    rw [herr0_eq, mul_one, max_eq_left (by norm_num)]
  have hν_eq : ∀ k, globalStepSafeguard (3 / 2) (lam k) = vec1 ((-1 : ℝ) ^ k * (3 / 2)) :=
    fun k ↦ by
      ext j; fin_cases j
      rw [globalStepSafeguard_apply]
      cases k with
      | zero => dsimp [lam, vec1]; norm_num
      | succ m =>
        have hgt : (3 / 2 : ℝ) < 4 * aSeq (m + 1) - 3 / 2 := by linarith [aSeq_ge_one m]
        dsimp [lam, vec1]
        rcases hsign_pow (m + 1) with hk | hk <;> rw [hk]
        · rw [one_mul, min_eq_left hgt.le, max_eq_right (by norm_num), one_mul]
        · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]; norm_num
  have hpasaMul_q2 : ∀ k, P.pasaMultiplier hne 2 (vec1 ((-1 : ℝ) ^ k * (3 / 2))) (x k) 1 = 0 :=
    fun k ↦ by
      have hval : -(x k) 0 - (vec1 ((-1 : ℝ) ^ k * (3 / 2))) 0 =
          (-1 : ℝ) ^ k * (-aSeq k - 3 / 2) := by dsimp [x, vec1]; ring
      have ha0 := aSeq_ge k; have ha1 := aSeq_lt_one k
      refine pasaMultiplier_stagnationNLP_q2 ?_ ?_ <;> rw [hval] <;>
        (rcases hsign_pow k with hk | hk <;> rw [hk] <;> linarith)
  let αFn : ℕ → ℝ := fun _ ↦ 1
  have hα_mem : ∀ i, αFn i ∈ Icc (1 : ℝ) 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  let sub : ∀ k, ModifiedPASATrace P hne (globalStepSafeguard (3 / 2) (lam k)) (q (k + 1)) :=
    fun k ↦ ModifiedPASATrace.ofInitial P hne (globalStepSafeguard (3 / 2) (lam k)) (q (k + 1))
      (x k) 1 le_rfl αFn zero_lt_one hα_mem (by norm_num : (0 : ℝ) < 4 / 7) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
  let exitOne : ℕ → ℕ := fun _ ↦ 2
  have hu1 : ∀ k, (sub k).u 1 = x k := fun k ↦ by
    dsimp only [sub]
    rw [ModifiedPASATrace.ofInitial_u_one]
    exact GameTheory.hilbertProjection_eq_self hne P.isClosed_omega.isComplete P.convex_omega
      (hx_om k)
  have hem0_at_xk : ∀ k,
      P.errorMult0 (x k) (globalStepSafeguard (3 / 2) (lam k) + (2 * q (k + 1)) • P.h (x k))
        (P.pasaMultiplier hne (q (k + 1)) (globalStepSafeguard (3 / 2) (lam k)) (x k) 1) =
        (2 * aSeq k + 3 / 2) ^ 2 := fun k ↦ by
    have hqk : q (k + 1) = 2 := rfl
    rw [hν_eq k, hqk, hpasaMul_q2 k, P.errorMult0_def, lagrangianGradX_stagnationNLP,
      stagnationNLP_r_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    dsimp [P, stagnationNLP, x, vec1]
    rw [show ((-2 : ℝ) * ((-1 : ℝ) ^ k * aSeq k) +
        ((-1 : ℝ) ^ k * (3 / 2) + 2 * 2 * ((-1 : ℝ) ^ k * aSeq k)) + (0 - 0)) ^ 2 =
        ((-1 : ℝ) ^ k) ^ 2 * (2 * aSeq k + 3 / 2) ^ 2 by ring, hsq_pow k, one_mul]
    ring
  have hpasaErr_at_xk : ∀ k,
      P.pasaLocalError (q (k + 1)) (globalStepSafeguard (3 / 2) (lam k)) (x k) =
        2 * aSeq k + 3 / 2 := fun k ↦ by
    have hqk : q (k + 1) = 2 := rfl
    rw [hν_eq k, hqk, pasaLocalError_stagnationNLP_Ioo _ (by linarith [(hx_Ioo k).1])
      (by linarith [(hx_Ioo k).2])]
    dsimp [x, vec1]
    rw [show -2 * ((-1 : ℝ) ^ k * aSeq k) + (-1 : ℝ) ^ k * (3 / 2) +
        2 * 2 * ((-1 : ℝ) ^ k * aSeq k) = (-1 : ℝ) ^ k * (2 * aSeq k + 3 / 2) by ring, abs_mul]
    have habs_s : |(-1 : ℝ) ^ k| = 1 := by rcases hsign_pow k with h | h <;> rw [h] <;> norm_num
    rw [habs_s, one_mul, abs_of_pos (by linarith [aSeq_ge k])]
  have hu2 : ∀ k, (sub k).u 2 = x (k + 1) := fun k ↦ by
    have htwo : (1 / 4 : ℝ) * P.errorMult0 ((sub k).u 1)
        (globalStepSafeguard (3 / 2) (lam k) + (2 * q (k + 1)) • P.h ((sub k).u 1))
        (P.pasaMultiplier hne (q (k + 1)) (globalStepSafeguard (3 / 2) (lam k))
          ((sub k).u 1) 1) ≤
        P.pasaLocalError (q (k + 1)) (globalStepSafeguard (3 / 2) (lam k)) ((sub k).u 1) := by
      rw [hu1 k, hem0_at_xk k, hpasaErr_at_xk k]
      nlinarith [aSeq_ge k, aSeq_lt_one k]
    have hstep := ofInitial_u_succ_of_phaseTwo P hne (globalStepSafeguard (3 / 2) (lam k))
      (q (k + 1)) (x k) 1 le_rfl αFn zero_lt_one hα_mem (by norm_num : (0 : ℝ) < 4 / 7)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
      0 htwo
    have hqk : q (k + 1) = 2 := rfl
    rw [hstep, hu1 k, hν_eq k, hqk]
    dsimp only [x]
    rw [stagnationNLP_activeFaceStep (hsign_pow k) (aSeq_ge k) (aSeq_lt_one k), aSeq_succ]
    ext j; fin_cases j; dsimp [vec1]; rw [pow_succ']; ring
  have hlam_eq : ∀ k, P.globalStepLam (3 / 2) (q (k + 1)) (lam k) (x (k + 1)) = lam (k + 1) :=
    fun k ↦ by
      have hqk : q (k + 1) = 2 := rfl
      rw [NLProblem.globalStepLam_def, hν_eq k, hqk]
      ext j; fin_cases j
      dsimp [P, stagnationNLP, x, lam, vec1]
      rw [pow_succ']; ring
  have hμ_eq : ∀ k,
      P.globalStepMu hne (3 / 2) (q (k + 1)) (lam k) (x (k + 1)) = μ (k + 1) := fun k ↦ by
    have hqk : q (k + 1) = 2 := rfl
    rw [NLProblem.globalStepMu_def, hν_eq k, hqk]
    have hval : -(x (k + 1)) 0 - (vec1 ((-1 : ℝ) ^ k * (3 / 2))) 0 =
        (-1 : ℝ) ^ (k + 1) * (3 / 2 - aSeq (k + 1)) := by
      dsimp [x, vec1]; rw [pow_succ']; ring
    have ha0 := aSeq_ge (k + 1); have ha1 := aSeq_lt_one (k + 1)
    refine pasaMultiplier_stagnationNLP_q2 ?_ ?_ <;> rw [hval] <;>
      (rcases hsign_pow (k + 1) with hk | hk <;> rw [hk] <;> linarith)
  have hem0_succ : ∀ k,
      P.errorMult0 (x (k + 1)) (lam (k + 1)) (μ (k + 1)) = (2 * aSeq (k + 1) - 3 / 2) ^ 2 :=
    fun k ↦ by
      rw [P.errorMult0_def, lagrangianGradX_stagnationNLP, stagnationNLP_r_apply,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs]
      dsimp [x, lam, μ, vec1]
      rw [show (-2 * ((-1 : ℝ) ^ (k + 1) * aSeq (k + 1)) +
          (-1 : ℝ) ^ (k + 1) * (4 * aSeq (k + 1) - 3 / 2) + (0 - 0)) ^ 2 =
          ((-1 : ℝ) ^ (k + 1)) ^ 2 * (2 * aSeq (k + 1) - 3 / 2) ^ 2 by ring,
        hsq_pow (k + 1), one_mul]
      ring
  have hem1_succ : ∀ k,
      P.errorMult1 (x (k + 1)) (lam (k + 1)) (μ (k + 1)) = (2 * aSeq (k + 1) - 3 / 2) ^ 2 :=
    fun k ↦ by
      rw [P.errorMult1_def, lagrangianGradX_stagnationNLP, stagnationNLP_r_apply,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
      dsimp [x, lam, μ, vec1]
      have hx0 := hx_Ioo (k + 1)
      dsimp [x, vec1] at hx0
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      rw [show (-2 * ((-1 : ℝ) ^ (k + 1) * aSeq (k + 1)) +
          (-1 : ℝ) ^ (k + 1) * (4 * aSeq (k + 1) - 3 / 2) + (0 - 0)) ^ 2 =
          ((-1 : ℝ) ^ (k + 1)) ^ 2 * (2 * aSeq (k + 1) - 3 / 2) ^ 2 by ring,
        hsq_pow (k + 1), one_mul]
      ring
  have hec_eq : ∀ k, P.errorCon (x k) = aSeq k ^ 2 := fun k ↦ by
    rw [P.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp [P, stagnationNLP, x, vec1]
    rw [mul_pow, hsq_pow k, one_mul]
  have hem1_at_zero : P.errorMult1 (x 0) (lam 0) (μ 0) = 1 := by
    rw [P.errorMult1_def, lagrangianGradX_stagnationNLP, stagnationNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
    dsimp [x, lam, μ, vec1]; rw [pow_zero, one_mul, aSeq_zero]; norm_num
  have hH1 : ∀ k, (sub k).SubproblemG1G2 := fun k ↦ by
    rw [ModifiedPASATrace.subproblemG1G2_iff]
    exact P.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp ((sub k).u 1) _ _
      1 1 hf_c2 hh_c2
  have hH2 : ∀ xLim ∈ P.omega, MapClusterPt xLim atTop x → P.HasLICQ xLim := by
    intro xLim _ hcl
    let S : Set (EuclideanSpace ℝ (Fin 1)) := (EuclideanSpace.proj 0) ⁻¹' Icc (-1) 1
    have hS_closed : IsClosed S :=
      isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hmemS : xLim ∈ S := by
      by_contra hnot
      have hfreq := (mapClusterPt_iff_frequently.1 hcl) _ (hS_closed.isOpen_compl.mem_nhds hnot)
      obtain ⟨k, hk⟩ := hfreq.exists
      exact hk ⟨(hx_Ioo k).1.le, (hx_Ioo k).2.le⟩
    change -1 ≤ xLim 0 ∧ xLim 0 ≤ 1 at hmemS
    exact hasLICQ_stagnationNLP_of_Ioo (by linarith [hmemS.1]) (by linarith [hmemS.2])
  have hliminf : Filter.liminf (fun k ↦ P.error1 (x k) (lam k) (μ k)) atTop = Real.sqrt 5 / 2 := by
    have herr_succ : ∀ k, P.error1 (x (k + 1)) (lam (k + 1)) (μ (k + 1)) =
        Real.sqrt ((2 * aSeq (k + 1) - 3 / 2) ^ 2 + aSeq (k + 1) ^ 2) := fun k ↦ by
      rw [← Real.sqrt_sq (P.error1_nonneg _ _ _), P.error1_sq_eq, hem1_succ k, hec_eq (k + 1)]
    have ht_sqrt : Tendsto (fun k ↦ Real.sqrt ((2 * aSeq k - 3 / 2) ^ 2 + aSeq k ^ 2))
        atTop (𝓝 (Real.sqrt 5 / 2)) := by
      have hsq_lim : Tendsto (fun k ↦ (2 * aSeq k - 3 / 2) ^ 2 + aSeq k ^ 2)
          atTop (𝓝 ((2 * (1 : ℝ) - 3 / 2) ^ 2 + (1 : ℝ) ^ 2)) :=
        (((tendsto_const_nhds.mul tendsto_aSeq).sub tendsto_const_nhds).pow 2).add
          (tendsto_aSeq.pow 2)
      have hlim_eq : Real.sqrt ((2 * (1 : ℝ) - 3 / 2) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
        rw [show (2 * (1 : ℝ) - 3 / 2) ^ 2 + (1 : ℝ) ^ 2 = 5 / 2 ^ 2 by norm_num,
          Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
      exact hlim_eq ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim)
    have ht_all : Tendsto (fun k ↦ P.error1 (x k) (lam k) (μ k)) atTop (𝓝 (Real.sqrt 5 / 2)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine ((tendsto_add_atTop_iff_nat 1).2 ht_sqrt).congr fun k ↦ (herr_succ k).symm
    exact ht_all.liminf_eq
  refine ⟨hne, hcomp, hf_top, hh_top, hlicq_feas, x, lam, μ, q, e, sub, exitOne,
    hx_om 0, le_rfl, herr0_pos, rfl, fun _ ↦ rfl, hmax0.symm, fun k hk ↦ ?_,
    fun _ ↦ rfl, fun k ↦ ModifiedPASATrace.ofInitial_θ_one P hne _ _ _ 1 le_rfl αFn
      zero_lt_one hα_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun _ ↦ by norm_num, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, hH1, hH2,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_, hliminf⟩
  · cases k with | zero => omega | succ _ => rfl
  · rw [hu1 k, hem0_at_xk k, hec_eq k]
    have ha0 := aSeq_ge k; have ha1 := aSeq_lt_one k
    nlinarith [sq_nonneg (aSeq k)]
  · refine ⟨(hu2 k).symm, ?_, ?_⟩
    · change lam (k + 1) = P.globalStepLam (3 / 2) (q (k + 1)) (lam k) ((sub k).u 2)
      rw [hu2 k, hlam_eq k]
    · change μ (k + 1) = P.globalStepMu hne (3 / 2) (q (k + 1)) (lam k) ((sub k).u 2)
      rw [hu2 k, hμ_eq k]
  · change (x (k + 1), lam (k + 1), μ (k + 1)) ∈ P.domainD0
    rw [← hlam_eq k, ← hμ_eq k]
    exact P.globalStep_mem_domainD0 hne (3 / 2) (q (k + 1)) (lam k) (hx_om (k + 1))
  · rw [hem0_succ k, hec_eq (k + 1)]
    have ha1 := aSeq_lt_one (k + 1); have ha0 := aSeq_ge (k + 1)
    nlinarith [sq_nonneg (1 - aSeq (k + 1))]
  · have hqk : q (k + 1) = 2 := rfl
    rw [hν_eq k, hqk, hpasaMul_q2 k]
    cases k with
    | zero => rw [hem1_at_zero]; norm_num
    | succ m =>
      change 9 / 49 ≤ P.errorMult1 (x (m + 1)) (lam (m + 1)) (μ (m + 1))
      rw [hem1_succ m]
      nlinarith [aSeq_ge_one m]
  · cases k with
    | zero => rw [hem1_at_zero]; norm_num
    | succ m => rw [hem1_succ m]; nlinarith [aSeq_ge_one m]
  · rw [hec_eq k, hem1_succ k, aSeq_succ]
    have ha1 := aSeq_lt_one k; have ha0 := aSeq_ge k
    nlinarith [sq_nonneg (1 - aSeq k)]
  · cases k with | zero => omega | succ _ => rfl

/-! ### 2. Stopping, Branching & Boundary-Projection Counterexample (`intervalNLP 2 1`) -/

private lemma branch_part_a_aux (hne : (intervalNLP 2 1).omega.Nonempty)
    (hαMin : (0 : ℝ) < 1 / 4) (hα : ∀ i, (fun _ : ℕ ↦ (1 : ℝ)) i ∈ Icc (1 / 4 : ℝ) 1)
    (hη0 : (0 : ℝ) < 1 / 2) (hη1 : (1 / 2 : ℝ) < 1)
    (hδ0 : (0 : ℝ) < 1 / 2) (hδ1 : (1 / 2 : ℝ) < 1)
    (hθ0 : (0 : ℝ) < 1 / 2) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ν₀ : EuclideanSpace ℝ (Fin 1) := 0
    let T := ModifiedPASATrace.ofInitial (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0
    let x₁ := T.u 2
    let lam₁ := (intervalNLP 2 1).globalStepLam 1 2 0 x₁
    let μ₁ := (intervalNLP 2 1).globalStepMu hne 1 2 0 x₁
    x₀ ∈ (intervalNLP 2 1).feasibleSet ∧ T.SubproblemG1G2 ∧
    x₁ ∈ (intervalNLP 2 1).omega ∧ x₁ = WithLp.toLp 2 ![3 / 4] ∧
    IsMinOn (fun z ↦ (intervalNLP 2 1).augLagrangian 2 z ν₀) (intervalNLP 2 1).omega x₁ ∧
    (intervalNLP 2 1).HasLICQ x₁ ∧ x₁ ∉ (intervalNLP 2 1).feasibleSet ∧
    (intervalNLP 2 1).errorMult0 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₁ ∧
    (∀ ε : ℝ, 0 ≤ ε →
      (intervalNLP 2 1).errorMult1 x₁ lam₁ ((intervalNLP 2 1).pasaMultiplier hne 2 ν₀ x₁ 1) ≤
        ε) ∧
    (intervalNLP 2 1).error1 x₁ lam₁ μ₁ = 1 / 4 := by
  let P := intervalNLP 2 1
  have hcomp := isCompact_intervalNLP_omega 2 1
  have hf_top := contDiff_intervalNLP_f 2 1
  have hh_top := contDiff_intervalNLP_h 2 1
  have hf_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  intro x₀ ν₀ T x₁ lam₁ μ₁
  have hx₀_om : x₀ ∈ P.omega :=
    (mem_intervalNLP_omega_iff 2 1 _).2 (by dsimp [x₀]; norm_num)
  have hx₀_feas : x₀ ∈ P.feasibleSet := (P.mem_feasibleSet_iff).2 ⟨hx₀_om, by
    ext j; fin_cases j; dsimp [P, intervalNLP, x₀]; norm_num⟩
  have hu1 : T.u 1 = x₀ := by
    dsimp only [T]
    rw [ModifiedPASATrace.ofInitial_u_one]
    exact GameTheory.hilbertProjection_eq_self hne P.isClosed_omega.isComplete P.convex_omega
      hx₀_om
  have htwo1 : (1 / 2 : ℝ) * P.errorMult0 (T.u 1) (ν₀ + (2 * 2 : ℝ) • P.h (T.u 1))
      (P.pasaMultiplier hne 2 ν₀ (T.u 1) 1) ≤ P.pasaLocalError 2 ν₀ (T.u 1) := by
    rw [hu1]
    have hproj : P.pasaProj hne 2 ν₀ x₀ 1 = vec1 0 := by
      refine pasaProj_intervalNLP_eq_zero (by norm_num) ?_
      dsimp [x₀, ν₀, vec1]; norm_num
    rw [P.errorMult0_pasaMultiplier_one_eq hne 2 ν₀ (diff_intervalNLP_f 2 1 x₀)
        (diff_intervalNLP_h 2 1 x₀),
      hproj, gradient_intervalNLP_augLagrangian,
      pasaLocalError_intervalNLP_Ioo _ (by dsimp [x₀]; norm_num) (by dsimp [x₀]; norm_num),
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply]
    dsimp [P, intervalNLP, x₀, ν₀, vec1]; norm_num
  have hu2 : x₁ = vec1 (3 / 4) := by
    have hstep := ofInitial_u_succ_of_phaseTwo P hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1) hαMin hα
      hη0 hη1 hδ0 hδ1 hθ0 0 htwo1
    change x₁ = P.activeFaceStep 2 ν₀ (1 / 2) (1 / 2) (T.u 1) at hstep
    rw [hstep, hu1]
    have heq : vec1 (3 / 4) = vec1 ((1 : ℝ) - (1 / 4) * (4 * 1 - 3)) := by
      ext j; fin_cases j; dsimp [vec1]; norm_num
    rw [heq]
    exact intervalNLP_two_one_activeFaceStep_half 1 (by norm_num) le_rfl
  have hG1G2 : T.SubproblemG1G2 := by
    rw [ModifiedPASATrace.subproblemG1G2_iff]
    exact P.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp (T.u 1) _ _
      (1 / 4) 1 hf_c2 hh_c2
  have hx₁_om : x₁ ∈ P.omega := by
    rw [hu2]; exact (mem_intervalNLP_omega_iff 2 1 _).2 (by dsimp [vec1]; norm_num)
  have hmin : IsMinOn (fun z ↦ P.augLagrangian 2 z ν₀) P.omega x₁ := by
    intro z hz
    change P.augLagrangian 2 x₁ ν₀ ≤ P.augLagrangian 2 z ν₀
    rw [hu2, NLProblem.augLagrangian_apply, NLProblem.augLagrangian_apply,
      show ν₀ = 0 from rfl]
    simp only [inner_zero_left, add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    dsimp [P, intervalNLP, vec1]
    nlinarith [sq_nonneg (z 0 - 3 / 4)]
  have hμ₁ : μ₁ = 0 := by
    change P.globalStepMu hne 1 2 0 x₁ = 0
    rw [NLProblem.globalStepMu_def, hu2]
    have hsaf0 : globalStepSafeguard (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext j; fin_cases j; simp
    have hproj : P.pasaProj hne 2 0 (vec1 (3 / 4)) 1 = vec1 (3 / 4) := by
      refine (pasaProj_intervalNLP_eq ?_).trans ?_
      · refine (mem_intervalNLP_omega_iff 2 1 _).2 ?_
        dsimp [vec1]; norm_num
      · ext j; fin_cases j; simp [vec1]; norm_num
    rw [hsaf0]
    refine pasaMultiplier_intervalNLP_eq_zero ?_ ?_ <;> (rw [hproj]; dsimp [vec1]; norm_num)
  have hlam₁ : lam₁ = vec1 (-1) := by
    change P.globalStepLam 1 2 0 x₁ = vec1 (-1)
    rw [NLProblem.globalStepLam_def, hu2]
    ext j; fin_cases j
    simp [P, intervalNLP, vec1]; norm_num
  have he0 : P.errorMult0 x₁ lam₁ μ₁ = 0 := by
    rw [hlam₁, hμ₁, hu2, P.errorMult0_def, lagrangianGradX_intervalNLP, intervalNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, PiLp.zero_apply,
      Real.norm_eq_abs, sq_abs]
    dsimp [vec1]; norm_num
  have herr1 : P.error1 x₁ lam₁ μ₁ = 1 / 4 := by
    have hsq : P.error1 x₁ lam₁ μ₁ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [P.error1_sq_eq, hlam₁, hμ₁, hu2, P.errorMult1_def, P.errorCon_def,
        lagrangianGradX_intervalNLP, intervalNLP_r_apply, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [compMin_apply, PiLp.neg_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, vec1]; norm_num
    have hnn := P.error1_nonneg x₁ lam₁ μ₁
    nlinarith
  have hem1_stop : ∀ ε : ℝ, 0 ≤ ε →
      P.errorMult1 x₁ lam₁ (P.pasaMultiplier hne 2 ν₀ x₁ 1) ≤ ε := fun ε hε ↦ by
    have hν0_eq : globalStepSafeguard (1 : ℝ) 0 = ν₀ := by
      ext j; fin_cases j; simp [ν₀]
    have hμ_eq : P.pasaMultiplier hne 2 ν₀ x₁ 1 = μ₁ := by
      change P.pasaMultiplier hne 2 ν₀ x₁ 1 = P.globalStepMu hne 1 2 0 x₁
      rw [NLProblem.globalStepMu_def, hν0_eq]
    rw [hμ_eq]
    have hle := P.errorMult1_le_errorMult0 (x := x₁) (lam := lam₁) (μ := μ₁)
      ⟨hx₁_om, by rw [hμ₁]; intro _; exact le_rfl⟩
    linarith
  refine ⟨hx₀_feas, hG1G2, hx₁_om, hu2, hmin, ?_, ?_, ?_, hem1_stop, herr1⟩
  · rw [hu2]
    exact hasLICQ_intervalNLP_of_Ioo (by dsimp [vec1]; norm_num) (by dsimp [vec1]; norm_num)
  · intro hfeas
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      ((P.mem_feasibleSet_iff).1 hfeas).2
    rw [hu2] at h; dsimp [P, intervalNLP, vec1] at h; norm_num at h
  · rw [he0]; exact mul_nonneg (by norm_num) (P.errorCon_nonneg _)

private lemma branch_part_b_aux (hne : (intervalNLP 2 1).omega.Nonempty)
    (hαMin : (0 : ℝ) < 1 / 4) (hα : ∀ i, (fun _ : ℕ ↦ (1 : ℝ)) i ∈ Icc (1 / 4 : ℝ) 1)
    (hη0 : (0 : ℝ) < 1 / 8) (hη1 : (1 / 8 : ℝ) < 1)
    (hδ0 : (0 : ℝ) < 1 / 2) (hδ1 : (1 / 2 : ℝ) < 1)
    (hθ0 : (0 : ℝ) < 1 / 2) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ν₀ : EuclideanSpace ℝ (Fin 1) := 0
    let T := ModifiedPASATrace.ofInitial (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0
    let x₁ := T.u 4
    let lam₁ := (intervalNLP 2 1).globalStepLam 1 2 0 x₁
    let μ₁ := (intervalNLP 2 1).globalStepMu hne 1 2 0 x₁
    T.SubproblemG1G2 ∧ x₁ = WithLp.toLp 2 ![25 / 32] ∧ (intervalNLP 2 1).HasLICQ x₁ ∧
    (∀ i, 1 ≤ i → i < 4 → (1 / 2 : ℝ) * (intervalNLP 2 1).errorCon (T.u i) <
      (intervalNLP 2 1).errorMult0 (T.u i) (ν₀ + (2 * 2 : ℝ) • (intervalNLP 2 1).h (T.u i))
        ((intervalNLP 2 1).pasaMultiplier hne 2 ν₀ (T.u i) 1)) ∧
    (intervalNLP 2 1).errorMult0 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₁ ∧
    0 < (intervalNLP 2 1).errorMult1 x₁ lam₁ μ₁ ∧
    ¬ (intervalNLP 2 1).errorMult1 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₀ ∧
    0 < (intervalNLP 2 1).error1 x₁ lam₁ μ₁ := by
  let P := intervalNLP 2 1
  have hcomp := isCompact_intervalNLP_omega 2 1
  have hf_top := contDiff_intervalNLP_f 2 1
  have hh_top := contDiff_intervalNLP_h 2 1
  have hf_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.f z :=
    fun z _ ↦ (hf_top.of_le (by simp)).contDiffAt
  have hh_c2 : ∀ z ∈ P.omega, ContDiffAt ℝ 2 P.h z :=
    fun z _ ↦ (hh_top.of_le (by simp)).contDiffAt
  intro x₀ ν₀ T x₁ lam₁ μ₁
  have hx₀_om : x₀ ∈ P.omega :=
    (mem_intervalNLP_omega_iff 2 1 _).2 (by dsimp [x₀]; norm_num)
  have hu1 : T.u 1 = vec1 1 := by
    dsimp only [T]
    rw [ModifiedPASATrace.ofInitial_u_one]
    exact GameTheory.hilbertProjection_eq_self hne P.isClosed_omega.isComplete P.convex_omega
      hx₀_om
  have h_em_eval : ∀ t : ℝ, 3 / 4 < t → t ≤ 1 →
      P.errorMult0 (vec1 t) (ν₀ + (2 * 2 : ℝ) • P.h (vec1 t))
        (P.pasaMultiplier hne 2 ν₀ (vec1 t) 1) = (4 * t - 3) ^ 2 := fun t ht_gt ht_le ↦ by
    have hproj : P.pasaProj hne 2 ν₀ (vec1 t) 1 = vec1 (3 - 3 * t) := by
      refine (pasaProj_intervalNLP_eq ?_).trans ?_
      · refine (mem_intervalNLP_omega_iff 2 1 _).2 ?_
        dsimp [ν₀, vec1]; constructor <;> linarith
      · ext j; fin_cases j; dsimp [ν₀, vec1]; ring
    rw [P.errorMult0_pasaMultiplier_one_eq hne 2 ν₀ (diff_intervalNLP_f 2 1 (vec1 t))
        (diff_intervalNLP_h 2 1 (vec1 t)),
      hproj, gradient_intervalNLP_augLagrangian, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply]
    dsimp [ν₀, vec1]; ring
  have hstep_rec : ∀ t : ℝ, 3 / 4 < t → t ≤ 1 →
      (1 / 2 : ℝ) * P.errorMult0 (vec1 t) (ν₀ + (2 * 2 : ℝ) • P.h (vec1 t))
        (P.pasaMultiplier hne 2 ν₀ (vec1 t) 1) ≤ P.pasaLocalError 2 ν₀ (vec1 t) ∧
      P.activeFaceStep 2 ν₀ (1 / 8) (1 / 2) (vec1 t) = vec1 ((t + 3 / 4) / 2) := by
    intro t ht_gt ht_le
    have he_pasa : P.pasaLocalError 2 ν₀ (vec1 t) = 4 * t - 3 := by
      rw [pasaLocalError_intervalNLP_Ioo _ (by dsimp [vec1]; linarith)
        (by dsimp [vec1]; linarith)]
      dsimp [ν₀, vec1]
      rw [show (1 : ℝ) + 0 + 2 * 2 * (t - 1) = 4 * t - 3 by ring, abs_of_pos (by linarith)]
    have htwo_t : (1 / 2 : ℝ) * P.errorMult0 (vec1 t) (ν₀ + (2 * 2 : ℝ) • P.h (vec1 t))
        (P.pasaMultiplier hne 2 ν₀ (vec1 t) 1) ≤ P.pasaLocalError 2 ν₀ (vec1 t) := by
      rw [h_em_eval t ht_gt ht_le, he_pasa]
      nlinarith [sq_nonneg (4 * t - 3)]
    have haf : P.activeFaceStep 2 ν₀ (1 / 8) (1 / 2) (vec1 t) = vec1 ((t + 3 / 4) / 2) := by
      have hstep := intervalNLP_two_one_activeFaceStep hη0 hη1 ht_gt ht_le (by norm_num)
      refine hstep.trans ?_
      ext j; fin_cases j; simp [vec1]; ring
    exact ⟨htwo_t, haf⟩
  have hu2 : T.u 2 = vec1 (7 / 8) := by
    have h1 := hstep_rec 1 (by norm_num) le_rfl
    have hs := ofInitial_u_succ_of_phaseTwo (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0 0 (hu1 ▸ h1.1)
    dsimp only [T]
    rw [hs, hu1, h1.2]; ext j; fin_cases j; dsimp [vec1]; norm_num
  have hu3 : T.u 3 = vec1 (13 / 16) := by
    have h2 := hstep_rec (7 / 8) (by norm_num) (by norm_num)
    have hs := ofInitial_u_succ_of_phaseTwo (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0 1 (hu2 ▸ h2.1)
    dsimp only [T]
    rw [hs, hu2, h2.2]; ext j; fin_cases j; dsimp [vec1]; norm_num
  have hu4 : x₁ = vec1 (25 / 32) := by
    have h3 := hstep_rec (13 / 16) (by norm_num) (by norm_num)
    have hs := ofInitial_u_succ_of_phaseTwo (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0 2 (hu3 ▸ h3.1)
    dsimp only [x₁, T]
    change (ModifiedPASATrace.ofInitial (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
      hαMin hα hη0 hη1 hδ0 hδ1 hθ0).u (2 + 2) = _
    rw [hs, show (2 : ℕ) + 1 = 3 from rfl, hu3, h3.2]
    ext j; fin_cases j; dsimp [vec1]; norm_num
  have hG1G2 : T.SubproblemG1G2 := by
    rw [ModifiedPASATrace.subproblemG1G2_iff]
    exact P.hasBoundG1_and_hasLipschitzGradG2_of_isCompact hne hcomp (T.u 1) _ _
      (1 / 4) 1 hf_c2 hh_c2
  have hno13 : ∀ i, 1 ≤ i → i < 4 →
      (1 / 2 : ℝ) * P.errorCon (T.u i) <
        P.errorMult0 (T.u i) (ν₀ + (2 * 2 : ℝ) • P.h (T.u i))
          (P.pasaMultiplier hne 2 ν₀ (T.u i) 1) := by
    intro i hi1 hi4
    interval_cases i
    · rw [hu1, h_em_eval 1 (by norm_num) le_rfl, P.errorCon_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, vec1]; norm_num
    · rw [hu2, h_em_eval (7 / 8) (by norm_num) (by norm_num), P.errorCon_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, vec1]; norm_num
    · rw [hu3, h_em_eval (13 / 16) (by norm_num) (by norm_num), P.errorCon_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, vec1]; norm_num
  have hlam₁ : lam₁ = vec1 (-7 / 8) := by
    change P.globalStepLam 1 2 0 x₁ = vec1 (-7 / 8)
    rw [NLProblem.globalStepLam_def, hu4]
    ext j; fin_cases j
    simp [P, intervalNLP, vec1]; norm_num
  have hμ₁ : μ₁ = 0 := by
    change P.globalStepMu hne 1 2 0 x₁ = 0
    rw [NLProblem.globalStepMu_def, hu4]
    have hsaf0 : globalStepSafeguard (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext j; fin_cases j; simp
    have hproj : P.pasaProj hne 2 0 (vec1 (25 / 32)) 1 = vec1 (21 / 32) := by
      refine (pasaProj_intervalNLP_eq ?_).trans ?_
      · refine (mem_intervalNLP_omega_iff 2 1 _).2 ?_
        dsimp [vec1]; norm_num
      · ext j; fin_cases j; simp [vec1]; norm_num
    rw [hsaf0]
    refine pasaMultiplier_intervalNLP_eq_zero ?_ ?_ <;> (rw [hproj]; dsimp [vec1]; norm_num)
  have hec0 : P.errorCon x₀ = 0 := by
    rw [P.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp [P, intervalNLP, x₀]; norm_num
  have hec4 : P.errorCon x₁ = 49 / 1024 := by
    rw [hu4, P.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp [P, intervalNLP, vec1]; norm_num
  have hem0_4 : P.errorMult0 x₁ lam₁ μ₁ = 1 / 64 := by
    rw [hlam₁, hμ₁, hu4, P.errorMult0_def, lagrangianGradX_intervalNLP, intervalNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, PiLp.zero_apply,
      Real.norm_eq_abs, sq_abs]
    dsimp [vec1]; norm_num
  have hem1_4 : P.errorMult1 x₁ lam₁ μ₁ = 1 / 64 := by
    rw [hlam₁, hμ₁, hu4, P.errorMult1_def, lagrangianGradX_intervalNLP, intervalNLP_r_apply,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [compMin_apply, PiLp.neg_apply, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
    dsimp [vec1]; norm_num
  have herr1_pos : 0 < P.error1 x₁ lam₁ μ₁ := by
    have hsq : 0 < P.error1 x₁ lam₁ μ₁ ^ 2 := by
      rw [P.error1_sq_eq, hem1_4, hec4]; norm_num
    have hnn := P.error1_nonneg x₁ lam₁ μ₁
    exact lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ by rw [h0] at hsq; norm_num at hsq)
  refine ⟨hG1G2, hu4, ?_, hno13, ?_, ?_, ?_, herr1_pos⟩
  · rw [hu4]
    exact hasLICQ_intervalNLP_of_Ioo (by dsimp [vec1]; norm_num) (by dsimp [vec1]; norm_num)
  · rw [hem0_4, hec4]; norm_num
  · rw [hem1_4]; norm_num
  · rw [hem1_4, hec0]; norm_num

/-! ### 2. Stopping, Branching & Boundary-Projection Counterexample (`intervalNLP 2 1`) -/

/-- **Counterexample 2 (Literal Algorithm 3 stopping & Phase 1→2 branching rules,
`global-npasa.tex:188, 192, 198`)**: on the smooth compact 1D problem `intervalNLP 2 1`
(`Ω = [0, 2]`, `f(x) = x₀`, `h(x) = [x₀ - 1]`), starting from feasible `x₀ = [1]` with
`λ₀ = 0`, `μ₀ = 0`, `q₁ = 2`, `θ = 1 / 2`:
1. Running `ModifiedPASATrace.ofInitial` with `η = 1 / 2, δ = 1 / 2, α ≡ 1` reaches the exact
   augmented-Lagrangian minimizer `x₁ = [3 / 4]` at `i = 2` where `E_{m,0} = 0 ≤ θ E_c`, yet
   `E_{m,1}(x₁, λ₁, μ(x₁, 1)) = 0 ≤ ε` halts the literal `while E_{m,1} > ε` loops (`lines 188,
   198`) for every `ε ≥ 0` while `E_1(x₁, λ₁, μ₁) = 1 / 4 > 0`;
2. Running `ModifiedPASATrace.ofInitial` with `η = 1 / 8, δ = 1 / 2, α ≡ 1` exits cleanly at the
   first Modified-PASA branching iterate `i = 4` (`x₁' = [25 / 32]`) where `0 < E_{m,0} ≤ θ E_c`,
   yet `0 < E_{m,1}(x₁', λ₁', μ₁') = 1 / 64` fails literal line 192's lagged branching test
   `E_{m,1}(x₁', λ₁', μ₁') ≤ θ E_c(x₀) = 0`; and
3. At the strictly interior point `x = [1 / 4] ∈ (0, 2)` with `q = 1, ν = [3 / 2], θ = 1 / 3`,
   `pasaProj ... 1 = [0]` hits the boundary, yielding
   `E_{m,1} = 1 / 8 ≤ θ E_c < 1 / 4 = E_{m,0}`. -/
theorem not_npasa_literal_branch_and_penalty :
    ∃ (hne : (intervalNLP 2 1).omega.Nonempty),
      IsCompact (intervalNLP 2 1).omega ∧
      ContDiff ℝ ⊤ (intervalNLP 2 1).f ∧
      ContDiff ℝ ⊤ (intervalNLP 2 1).h ∧
      (∀ x ∈ (intervalNLP 2 1).feasibleSet, (intervalNLP 2 1).HasLICQ x) ∧
      -- (a) Premature termination under `while E_{m,1} > ε` (`lines 188, 198`)
      (let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
       let ν₀ : EuclideanSpace ℝ (Fin 1) := 0
       let T := ModifiedPASATrace.ofInitial (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
         (by norm_num : (0 : ℝ) < 1 / 4) (fun _ ↦ ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1), le_rfl⟩)
         (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
         (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
       let x₁ := T.u 2
       let lam₁ := (intervalNLP 2 1).globalStepLam 1 2 0 x₁
       let μ₁ := (intervalNLP 2 1).globalStepMu hne 1 2 0 x₁
       x₀ ∈ (intervalNLP 2 1).feasibleSet ∧ T.SubproblemG1G2 ∧
       x₁ ∈ (intervalNLP 2 1).omega ∧ x₁ = WithLp.toLp 2 ![3 / 4] ∧
       IsMinOn (fun z ↦ (intervalNLP 2 1).augLagrangian 2 z ν₀) (intervalNLP 2 1).omega x₁ ∧
       (intervalNLP 2 1).HasLICQ x₁ ∧ x₁ ∉ (intervalNLP 2 1).feasibleSet ∧
       (intervalNLP 2 1).errorMult0 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₁ ∧
       (∀ ε : ℝ, 0 ≤ ε →
         (intervalNLP 2 1).errorMult1 x₁ lam₁ ((intervalNLP 2 1).pasaMultiplier hne 2 ν₀ x₁ 1) ≤
           ε) ∧
       (intervalNLP 2 1).error1 x₁ lam₁ μ₁ = 1 / 4) ∧
      -- (b) Failure of literal lagged branching `E_{m,1}(x₁) ≤ θ E_c(x₀)` (`line 192`)
      (let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
       let ν₀ : EuclideanSpace ℝ (Fin 1) := 0
       let T := ModifiedPASATrace.ofInitial (intervalNLP 2 1) hne ν₀ 2 x₀ 1 le_rfl (fun _ ↦ 1)
         (by norm_num : (0 : ℝ) < 1 / 4) (fun _ ↦ ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1), le_rfl⟩)
         (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
         (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
       let x₁ := T.u 4
       let lam₁ := (intervalNLP 2 1).globalStepLam 1 2 0 x₁
       let μ₁ := (intervalNLP 2 1).globalStepMu hne 1 2 0 x₁
       T.SubproblemG1G2 ∧ x₁ = WithLp.toLp 2 ![25 / 32] ∧ (intervalNLP 2 1).HasLICQ x₁ ∧
       (∀ i, 1 ≤ i → i < 4 → (1 / 2 : ℝ) * (intervalNLP 2 1).errorCon (T.u i) <
         (intervalNLP 2 1).errorMult0 (T.u i) (ν₀ + (2 * 2 : ℝ) • (intervalNLP 2 1).h (T.u i))
           ((intervalNLP 2 1).pasaMultiplier hne 2 ν₀ (T.u i) 1)) ∧
       (intervalNLP 2 1).errorMult0 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₁ ∧
       0 < (intervalNLP 2 1).errorMult1 x₁ lam₁ μ₁ ∧
       ¬ (intervalNLP 2 1).errorMult1 x₁ lam₁ μ₁ ≤ (1 / 2) * (intervalNLP 2 1).errorCon x₀ ∧
       0 < (intervalNLP 2 1).error1 x₁ lam₁ μ₁) ∧
      -- (c) Interior-boundary `E_{m,1}` vs `E_{m,0}` divergence (`line 192`)
      (let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 4]
       let ν : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 2]
       let lam := ν + (2 * (1 : ℝ)) • (intervalNLP 2 1).h x
       let μ := (intervalNLP 2 1).pasaMultiplier hne 1 ν x 1
       0 < x 0 ∧ x 0 < 2 ∧ (intervalNLP 2 1).HasLICQ x ∧
       (intervalNLP 2 1).pasaProj hne 1 ν x 1 = WithLp.toLp 2 ![0] ∧
       (intervalNLP 2 1).errorMult1 x lam μ ≤ (1 / 3) * (intervalNLP 2 1).errorCon x ∧
       (1 / 3) * (intervalNLP 2 1).errorCon x < (intervalNLP 2 1).errorMult0 x lam μ) := by
  let P := intervalNLP 2 1
  let hne : P.omega.Nonempty := intervalNLP_omega_nonempty (by norm_num)
  have hcomp := isCompact_intervalNLP_omega 2 1
  have hf_top := contDiff_intervalNLP_f 2 1
  have hh_top := contDiff_intervalNLP_h 2 1
  have hlicq_feas : ∀ x ∈ P.feasibleSet, P.HasLICQ x := by
    intro x hx
    obtain ⟨_, hh0⟩ := (P.mem_feasibleSet_iff).1 hx
    have hx0 : x 0 = 1 := by
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hh0
      dsimp [P, intervalNLP] at h; linarith
    exact hasLICQ_intervalNLP_of_Ioo (by linarith) (by linarith)
  refine ⟨hne, hcomp, hf_top, hh_top, hlicq_feas, ?_, ?_, ?_⟩
  · exact branch_part_a_aux hne (by norm_num) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact branch_part_b_aux hne (by norm_num) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    let x := vec1 (1 / 4)
    let ν := vec1 (3 / 2)
    let lam := ν + (2 * (1 : ℝ)) • P.h x
    let μ := P.pasaMultiplier hne 1 ν x 1
    have hproj : P.pasaProj hne 1 ν x 1 = vec1 0 := by
      refine pasaProj_intervalNLP_eq_zero (by norm_num) ?_
      dsimp [x, ν, vec1]; norm_num
    have hμ : μ = WithLp.toLp 2 ![0, 3 / 4] := by
      have hcs0 := P.pasaMultiplier_compl_slackness hne 1 ν x 1 0
      have hst := P.pasaMultiplier_stationarity hne 1 ν x 1
      change μ 0 * P.r (P.pasaProj hne 1 ν x 1) 0 = 0 at hcs0
      rw [hproj, intervalNLP_r_apply] at hcs0
      dsimp [vec1] at hcs0
      have hμ0 : μ 0 = 0 := (mul_eq_zero.1 hcs0).resolve_right (by norm_num)
      have hst0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hst
      change (P.pasaProj hne 1 ν x 1 - x + (1 : ℝ) • ∇ (fun z ↦ P.augLagrangian 1 z ν) x +
        WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) 0 = 0 at hst0
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hproj, gradient_intervalNLP_augLagrangian] at hst0
      dsimp [P, intervalNLP, x, ν, vec1, Matrix.mulVec, dotProduct] at hst0
      simp only [Fin.sum_univ_two, hμ0] at hst0
      dsimp only [Function.swap] at hst0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hst0
      have hμ1 : μ 1 = 3 / 4 := by linarith
      ext j; fin_cases j <;> simp [hμ0, hμ1]
    have hem1 : P.errorMult1 x lam μ = 1 / 8 := by
      rw [P.errorMult1_def, lagrangianGradX_intervalNLP, intervalNLP_r_apply, hμ,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, x, ν, lam, vec1]; norm_num
    have hem0 : P.errorMult0 x lam μ = 1 / 4 := by
      rw [P.errorMult0_def, lagrangianGradX_intervalNLP, intervalNLP_r_apply, hμ,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs]
      dsimp [P, intervalNLP, x, ν, lam, vec1]; norm_num
    have hec : P.errorCon x = 9 / 16 := by
      rw [P.errorCon_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [P, intervalNLP, x, vec1]; norm_num
    refine ⟨by dsimp [x, vec1]; norm_num, by dsimp [x, vec1]; norm_num,
      hasLICQ_intervalNLP_of_Ioo (by dsimp [x, vec1]; norm_num) (by dsimp [x, vec1]; norm_num),
      hproj, ?_, ?_⟩
    · change P.errorMult1 x lam μ ≤ (1 / 3) * P.errorCon x
      rw [hem1, hec]; norm_num
    · change (1 / 3) * P.errorCon x < P.errorMult0 x lam μ
      rw [hem0, hec]; norm_num

end Papers.arxiv_2107_07479
