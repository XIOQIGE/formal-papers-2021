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

public import Papers.arxiv_2107_07479.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of Squared and Unsquared Error Estimators

Regularity analysis and sharpness counterexamples for the squared and unsquared error estimators
$E_0$ and $E_1$ of Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under standard Lean axioms.

## Main declarations

- **Smoothness of $E_{m,0} + E_c$ and $E_0^2$**: `NLProblem.contDiffAt_error0_sq_expr`,
  `NLProblem.contDiffOn_errorMult0_add_errorCon`, `NLProblem.contDiffOn_error0_sq` ($C^t$
  regularity of $E_{m,0} + E_c$ and $E_0^2$ under $C^{t+1}$ problem data $f, h$).
- **Non-differentiability witness for $E_1$ at an SCS KKT point**:
  `not_differentiableAt_error1_of_scs_witness` (compact-polyhedral $C^\infty$ nonlinear program
  satisfying nonemptiness and compactness of $\Omega$, local minimality, LICQ, strict
  complementarity, and SOSC at $x^* = 0$, for which $E_1$ is not differentiable at
  $(x^*, \lambda^*, \mu^*)$).
- **Sharpness of $C^{t+1}$ regularity ($C^2 \not\implies C^2$)**:
  `not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two` (compact-polyhedral $C^2$ nonlinear
  program satisfying nonemptiness and compactness of $\Omega$, local minimality, LICQ, strict
  complementarity, and SOSC at $(x^*, \lambda^*, \mu^*)$, for which $E_1^2$ is not $C^2$ at
  $(x^*, \lambda^*, \mu^*)$, $E_1$ fails to be $C^2$ at non-KKT points arbitrarily close to
  $(x^*, \lambda^*, \mu^*)$, and $E_0^2$ is not $C^2$ on any open primal neighborhood intersected
  with $\mathcal{D}_0$).
- **Smoothness of $E_1^2$ and off-KKT smoothness of $E_1$ under strict complementarity**:
  `NLProblem.contDiffAt_one_error1_sq_of_scs`, `NLProblem.contDiffAt_two_error1_sq_of_scs`,
  `NLProblem.contDiffAt_one_error1_of_scs_of_ne_kkt`,
  `NLProblem.contDiffAt_two_error1_of_scs_of_ne_kkt` ($C^1$ and $C^2$ regularity of $E_1^2$ at a
  strict-complementarity KKT point under $C^2$ and $C^3$ data respectively, and local $C^1$ and
  $C^2$ regularity of $E_1$ on the non-KKT locus in a neighborhood of $(x^*, \lambda^*, \mu^*)$).

## Source correspondence

- `\label{sec:Error-Estimators}` (Section 2, $C^t$ regularity of $E_0^2$) & `\label{lem:E1diff}`
  (Lemma 2.4): `NLProblem.contDiffOn_errorMult0_add_errorCon`, `NLProblem.contDiffOn_error0_sq`,
  `NLProblem.contDiffAt_error0_sq_expr`, `not_differentiableAt_error1_of_scs_witness`,
  `not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two`,
  `NLProblem.contDiffAt_one_error1_sq_of_scs`, `NLProblem.contDiffAt_two_error1_sq_of_scs`,
  `NLProblem.contDiffAt_one_error1_of_scs_of_ne_kkt`,
  `NLProblem.contDiffAt_two_error1_of_scs_of_ne_kkt`.

## Mathematical clarifications

- Under $f, h \in C^2$ in `\label{lem:E1diff}`, the unsquared estimator $E_1$ is not
  differentiable at a strict-complementarity KKT point
  (`not_differentiableAt_error1_of_scs_witness`), and because $\nabla_x \mathcal{L}$ already
  differentiates $(f, h)$ once, $C^2$ problem data yields $C^1$ (not $C^2$) regularity for $E_0^2$,
  $E_1^2$, and off-KKT $E_1$ (`not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two`),
  whereas $E_1^2$ is $C^1$ under $C^2$ data (`NLProblem.contDiffAt_one_error1_sq_of_scs`) and $C^2$
  under $C^3$ data (`NLProblem.contDiffAt_two_error1_sq_of_scs`), with matching off-KKT regularity
  for $E_1$.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

section ErrorSmoothness

variable {n ℓ m : ℕ}

private lemma contDiffAt_lagrangianGradX {t : ℕ} (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ (t + 1) P.f x) (hh : ContDiffAt ℝ (t + 1) P.h x) :
    ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.lagrangianGradX p.1 p.2.1 p.2.2) (x, lam, μ) := by
  have hne_inf : ((t + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ P.f y :=
    (hf.eventually hne_inf).mono fun _ h ↦ h.differentiableAt (by simp)
  have hh_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ P.h y :=
    (hh.eventually hne_inf).mono fun _ h ↦ h.differentiableAt (by simp)
  have hfst : ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ p.1) (x, lam, μ) := continuousAt_fst
  have hrew : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ P.lagrangianGradX p.1 p.2.1 p.2.2) =ᶠ[𝓝 (x, lam, μ)]
      fun p ↦ ∇ P.f p.1 + P.jacobianHTranspose p.1 p.2.1 +
        WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.2.ofLp) := by
    filter_upwards [hfst.eventually hf_ev, hfst.eventually hh_ev] with p hpf hph
    exact P.lagrangianGradX_eq p.2.1 p.2.2 hpf hph
  refine ContDiffAt.congr_of_eventuallyEq ?_ hrew
  have hcd_fst : ContDiffAt ℝ t
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x, lam, μ) :=
    contDiff_fst.contDiffAt
  have hgf : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ ∇ P.f p.1) (x, lam, μ) := by
    have h1 : ContDiffAt ℝ t (fderiv ℝ P.f) x := hf.fderiv_right (m := t) (le_refl _)
    have h2 : ContDiffAt ℝ t (∇ P.f) x :=
      ContDiffAt.comp x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
          ).contDiff.contDiffAt h1
    change ContDiffAt ℝ t ((∇ P.f) ∘ Prod.fst) (x, lam, μ)
    exact h2.comp (x, lam, μ) hcd_fst
  have hgh : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ P.jacobianHTranspose p.1 p.2.1) (x, lam, μ) := by
    simp only [NLProblem.jacobianHTranspose_def]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hproj : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ p.2.1 i) (x, lam, μ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
    have h1 : ContDiffAt ℝ t (fderiv ℝ (P.hComp i)) x :=
      (P.contDiffAt_h_iff.1 hh i).fderiv_right (m := t) (le_refl _)
    have h2 : ContDiffAt ℝ t (∇ (P.hComp i)) x :=
      ContDiffAt.comp x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
          ).contDiff.contDiffAt h1
    have h2p : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ ∇ (P.hComp i) p.1) (x, lam, μ) := by
      change ContDiffAt ℝ t ((∇ (P.hComp i)) ∘ Prod.fst) (x, lam, μ)
      exact h2.comp (x, lam, μ) hcd_fst
    exact hproj.smul h2p
  have hgA : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.2.ofLp)) (x, lam, μ) := by
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (P.Aᵀ *ᵥ v.ofLp)
          map_add' := fun v₁ v₂ ↦ by rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
          map_smul' := fun c v ↦ by
            rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, RingHom.id_apply] }
    exact (L.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact (hgf.add hgh).add hgA

/-- Local pointwise smoothness: if $f, h \in C^{t+1}$ at $x$, then $E_{m,0} + E_c$ (which agrees
with $E_0^2$ on $D_0$) is $C^t$ at $(x, \lambda, \mu)$. -/
theorem NLProblem.contDiffAt_error0_sq_expr {t : ℕ} (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ (t + 1) P.f x) (hh : ContDiffAt ℝ (t + 1) P.h x) :
    ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.errorMult0 p.1 p.2.1 p.2.2 + P.errorCon p.1) (x, lam, μ) := by
  have hcd_fst : ContDiffAt ℝ t
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x, lam, μ) :=
    contDiff_fst.contDiffAt
  have h1 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2) (x, lam, μ) :=
    (contDiffAt_lagrangianGradX P hf hh).norm_sq ℝ
  have h2 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ⟪p.2.2, P.r p.1⟫_ℝ) (x, lam, μ) := by
    have hμ : ContDiffAt ℝ t
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          p.2.2) (x, lam, μ) :=
      (contDiff_snd.comp contDiff_snd).contDiffAt
    have hr : ContDiffAt ℝ t
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          P.r p.1) (x, lam, μ) :=
      ((P.contDiff_r (k := t)).comp contDiff_fst).contDiffAt
    exact hμ.inner ℝ hr
  have h3 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ‖P.h p.1‖ ^ 2) (x, lam, μ) := by
    have hhp : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ P.h p.1) (x, lam, μ) := by
      change ContDiffAt ℝ t (P.h ∘ Prod.fst) (x, lam, μ)
      exact (hh.of_le (by exact_mod_cast Nat.le_add_right t 1)).comp (x, lam, μ) hcd_fst
    exact hhp.norm_sq ℝ
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ P.errorMult0 p.1 p.2.1 p.2.2 + P.errorCon p.1) =
      fun p ↦ (‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2 - ⟪p.2.2, P.r p.1⟫_ℝ) + ‖P.h p.1‖ ^ 2 := by
    ext p; rw [P.errorMult0_def, P.errorCon_def]
  rw [heq]
  exact (h1.sub h2).add h3

/-- For $t \ge 0$, if $f$ and $h$ are $C^{t+1}$ on an open set $U$, then $E_{m,0} + E_c$ is $C^t$
on $U \times \mathbb{R}^\ell \times \mathbb{R}^m$. -/
theorem NLProblem.contDiffOn_errorMult0_add_errorCon {t : ℕ} (P : NLProblem n ℓ m)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (t + 1) P.f U) (hh : ContDiffOn ℝ (t + 1) P.h U) :
    ContDiffOn ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.errorMult0 p.1 p.2.1 p.2.2 + P.errorCon p.1)
      (U ×ˢ Set.univ) := by
  rw [(hU.prod isOpen_univ).contDiffOn_iff]
  rintro ⟨x, lam, μ⟩ ⟨hx, _⟩
  exact P.contDiffAt_error0_sq_expr (hf.contDiffAt (hU.mem_nhds hx))
    (hh.contDiffAt (hU.mem_nhds hx))

/-- If $f$ and $h$ are $C^{t+1}$ on an open set $U$, then $E_0^2$ is $C^t$ on
$(U \times \mathbb{R}^\ell \times \mathbb{R}^m) \cap D_0$ (matching $E_{m,0} + E_c$ on
`domainD0`). -/
theorem NLProblem.contDiffOn_error0_sq {t : ℕ} (P : NLProblem n ℓ m)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (t + 1) P.f U) (hh : ContDiffOn ℝ (t + 1) P.h U) :
    ContDiffOn ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error0 p.1 p.2.1 p.2.2 ^ 2)
      ((U ×ˢ Set.univ) ∩ P.domainD0) := by
  have hcd := P.contDiffOn_errorMult0_add_errorCon hU hf hh
  refine (hcd.mono Set.inter_subset_left).congr fun p hp ↦ ?_
  exact P.error0_sq_eq hp.2

/-- **Non-differentiability counterexample for `E_1` at a strict-complementarity KKT point**: on
the compact interval $\Omega = [-1, 1]$, there exists a $C^\infty$ 1-variable nonlinear program
satisfying nonemptiness and compactness of $\Omega$, local minimality on the feasible set, LICQ,
strict complementarity, and SOSC at $(x^*, \lambda^*, \mu^*) = (0, 0, 0)$ for which the unsquared
estimator $E_1$ is not differentiable at $(x^*, \lambda^*, \mu^*)$. -/
theorem not_differentiableAt_error1_of_scs_witness :
    ∃ (P : NLProblem 1 0 2) (xStar : EuclideanSpace ℝ (Fin 1))
      (lamStar : EuclideanSpace ℝ (Fin 0)) (μStar : EuclideanSpace ℝ (Fin 2)),
      P.omega.Nonempty ∧ IsCompact P.omega ∧
      IsLocalMinOn P.f P.feasibleSet xStar ∧
      ContDiff ℝ ⊤ P.f ∧ ContDiff ℝ ⊤ P.h ∧
      P.HasLICQ xStar ∧ P.HasStrictComplementarity xStar lamStar μStar ∧
      P.HasSOSC xStar lamStar μStar ∧
      ¬ DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2) ↦
          P.error1 p.1 p.2.1 p.2.2) (xStar, lamStar, μStar) := by
  let P : NLProblem 1 0 2 :=
    { f := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2
      h := fun _ ↦ 0
      A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
      b := WithLp.toLp 2 ![(1 : ℝ), 1] }
  have hf_cd : ContDiff ℝ ⊤ P.f :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)
  have hh_cd : ContDiff ℝ ⊤ P.h := contDiff_const
  have hr0 : ∀ i : Fin 2, P.r 0 i = -1 := fun i ↦ by
    fin_cases i <;> simp [NLProblem.r_apply, P, Matrix.mulVec, dotProduct]
  have h0_omega : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.omega := by
    rw [NLProblem.mem_omega_iff]
    intro i; rw [hr0 i]; norm_num
  have homega_ne : P.omega.Nonempty := ⟨0, h0_omega⟩
  have homega_compact : IsCompact P.omega := by
    have hsub : P.omega ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      intro x hx
      rw [NLProblem.mem_omega_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hx0 : x 0 ≤ 1 := by
        have h := hx 0
        simpa [NLProblem.r_apply, P, Matrix.mulVec, dotProduct] using h
      have hx1 : -x 0 ≤ 1 := by
        have h := hx 1
        simpa [NLProblem.r_apply, P, Matrix.mulVec, dotProduct] using h
      have habs : |x 0| ≤ 1 := abs_le.2 ⟨by linarith, hx0⟩
      nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
    exact Metric.isCompact_of_isClosed_isBounded P.isClosed_omega
      (isBounded_closedBall.subset hsub)
  have hmin : IsLocalMinOn P.f P.feasibleSet 0 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun y _ ↦ ?_
    change (1 / 2 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 ≤ (1 / 2 : ℝ) * y 0 ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ P.f x = EuclideanSpace.single (0 : Fin 1) (x 0) := fun x ↦ by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2)
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).pow 2
      simpa [nsmul_eq_mul, pow_one] using h0
    have hfd : HasFDerivAt P.f (x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      convert hp.const_mul (1 / 2 : ℝ) using 1
      ext v; simp; ring
    have hgr : HasGradientAt P.f (EuclideanSpace.single (0 : Fin 1) (x 0)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v; simp [EuclideanSpace.inner_single_left]
    exact hgr.gradient
  have hkkt : P.IsKKT 0 0 0 := by
    rw [NLProblem.isKKT_iff]
    refine ⟨?_, rfl, h0_omega, fun _ ↦ le_rfl, fun _ ↦ by simp⟩
    rw [P.lagrangianGradX_eq 0 0
      (hf_cd.differentiable (by simp) 0) (hh_cd.differentiable (by simp) 0),
      hgrad_f 0]
    ext i; fin_cases i; simp [NLProblem.jacobianHTranspose_def]
  have hlicq : P.HasLICQ 0 := by
    classical
    rw [NLProblem.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro c _ k
    rcases k with i | j
    · exact Fin.elim0 i
    · have hj : P.r 0 j.1 = 0 := (P.mem_activeSet_iff).1 j.2
      rw [hr0 j.1] at hj
      norm_num at hj
  have hscs : P.HasStrictComplementarity 0 0 0 := by
    rw [P.hasStrictComplementarity_iff_lt_or_pos hkkt]
    intro i; left; rw [hr0 i]; norm_num
  have hsosc : P.HasSOSC 0 0 0 := by
    rw [NLProblem.hasSOSC_iff]
    intro w _ hw
    have heq : (fun y ↦ P.lagrangian y 0 0) = P.f := by
      ext y; simp [NLProblem.lagrangian_apply]
    have hfd : fderiv ℝ P.f = fun y ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace.single (0 : Fin 1) (y 0)) := by
      ext y v
      have hgr := (hf_cd.differentiable (by simp) y).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, hgrad_f y] at hgr
      rw [hgr.fderiv]
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap.comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun v : EuclideanSpace ℝ (Fin 1) ↦
              EuclideanSpace.single (0 : Fin 1) (v 0)
            map_add' := fun u v ↦ by ext i; fin_cases i; simp
            map_smul' := fun c v ↦ by ext i; fin_cases i; simp })
    have hfd_eq : (fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single (0 : Fin 1) (y 0))) = L := by
      ext y v; rfl
    have hfd2 : fderiv ℝ (fderiv ℝ P.f) 0 = L := by
      rw [hfd, hfd_eq]
      exact L.fderiv
    rw [heq, hfd2]
    change 0 < (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) (w 0))) w
    simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, ← sq]
    have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by ext i; fin_cases i; exact h0)
    exact sq_pos_of_ne_zero hw0
  refine ⟨P, 0, 0, 0, homega_ne, homega_compact, hmin, hf_cd, hh_cd, hlicq, hscs, hsosc,
    fun hdiff ↦ ?_⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (WithLp.toLp 2 ![t], 0, 0)
  have hg0 : g 0 = (0, 0, 0) := by
    refine Prod.ext ?_ rfl
    ext i; fin_cases i; rfl
  have hg_diff : DifferentiableAt ℝ g 0 := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun t ↦ WithLp.toLp 2 ![t]
          map_add' := fun a b ↦ by ext i; fin_cases i; simp
          map_smul' := fun c a ↦ by ext i; fin_cases i; simp }
    exact L.differentiableAt.prodMk (differentiableAt_const (0, 0))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ P.error1 (g t).1 (g t).2.1 (g t).2.2) 0 :=
    DifferentiableAt.comp (g := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) ×
      EuclideanSpace ℝ (Fin 2) ↦ P.error1 p.1 p.2.1 p.2.2) 0 (hg0.symm ▸ hdiff) hg_diff
  have hev_abs : (fun t : ℝ ↦ P.error1 (g t).1 (g t).2.1 (g t).2.2) =ᶠ[𝓝 0] fun t ↦ |t| := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have htb := abs_lt.1 ht
    have hgrad_t : P.lagrangianGradX (g t).1 0 0 = WithLp.toLp 2 ![t] := by
      rw [P.lagrangianGradX_eq 0 0 (hf_cd.differentiable (by simp) _)
        (hh_cd.differentiable (by simp) _), hgrad_f]
      ext i; fin_cases i
      simp [NLProblem.jacobianHTranspose_def, g]
    have hcm_t : compMin (-P.r (g t).1) 0 = 0 := by
      ext i
      have hr_lt : P.r (g t).1 i < 0 := by
        fin_cases i
        · change P.r (g t).1 0 < 0
          have hval : P.r (g t).1 0 = t - 1 := by
            simp [NLProblem.r_apply, P, g, Matrix.mulVec, dotProduct]
          rw [hval]; linarith [htb.2]
        · change P.r (g t).1 1 < 0
          have hval : P.r (g t).1 1 = -t - 1 := by
            simp [NLProblem.r_apply, P, g, Matrix.mulVec, dotProduct]
          rw [hval]; linarith [htb.1]
      have hneg_pos : 0 ≤ -P.r (g t).1 i := by linarith
      rw [compMin_apply, PiLp.neg_apply, PiLp.zero_apply, min_eq_right hneg_pos]
    rw [NLProblem.error1_def, hgrad_t, hcm_t]
    have hh0 : P.h (g t).1 = 0 := rfl
    rw [hh0, norm_zero, norm_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq_eq_abs,
      EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have habs_diff : DifferentiableAt ℝ abs (0 : ℝ) := hcomp.congr_of_eventuallyEq hev_abs.symm
  have hd := habs_diff.hasDerivAt
  have hpos : HasDerivWithinAt abs 1 (Ioi (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt (s := Ioi (0 : ℝ))).congr
      (fun x hx ↦ abs_of_pos hx) abs_zero
  have hneg : HasDerivWithinAt abs (-1) (Iio (0 : ℝ)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).neg).hasDerivWithinAt (s := Iio (0 : ℝ))).congr
      (fun x hx ↦ abs_of_neg hx) (by simp)
  have hd1 := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd.hasDerivWithinAt hpos)
  have hd2 := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq hd.hasDerivWithinAt hneg)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd1 hd2
  linarith only [hd1, hd2]

private def halfSignedSq (t : ℝ) : ℝ := (1 / 2 : ℝ) * t * |t|

private def sixthAbsCube (t : ℝ) : ℝ := (1 / 6 : ℝ) * t ^ 2 * |t|

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ abs (0 : ℝ) := by
  intro habs_diff
  have hd := habs_diff.hasDerivAt
  have hpos : HasDerivWithinAt abs 1 (Ioi (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt (s := Ioi (0 : ℝ))).congr
      (fun x hx ↦ abs_of_pos hx) abs_zero
  have hneg : HasDerivWithinAt abs (-1) (Iio (0 : ℝ)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).neg).hasDerivWithinAt (s := Iio (0 : ℝ))).congr
      (fun x hx ↦ abs_of_neg hx) (by simp)
  have hd1 := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd.hasDerivWithinAt hpos)
  have hd2 := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq hd.hasDerivWithinAt hneg)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd1 hd2
  linarith only [hd1, hd2]

private lemma hasDerivAt_halfSignedSq (t : ℝ) : HasDerivAt halfSignedSq |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : halfSignedSq =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      dsimp [halfSignedSq]; rw [abs_of_neg hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) |t| t := by
      convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)) using 1
      rw [abs_of_neg ht]; ring
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [halfSignedSq, zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos two_pos hc)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    nlinarith [abs_nonneg s]
  · have hev : halfSignedSq =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      dsimp [halfSignedSq]; rw [abs_of_pos hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) |t| t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      rw [abs_of_pos ht]; ring
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_sixthAbsCube (t : ℝ) : HasDerivAt sixthAbsCube (halfSignedSq t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : sixthAbsCube =ᶠ[𝓝 t] fun s ↦ -(1 / 6 : ℝ) * s ^ 3 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      dsimp [sixthAbsCube]; rw [abs_of_neg hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -(1 / 6 : ℝ) * s ^ 3) (halfSignedSq t) t := by
      convert (hasDerivAt_pow 3 t).const_mul (-(1 / 6 : ℝ)) using 1
      dsimp [halfSignedSq]; rw [abs_of_neg ht]; ring
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [sixthAbsCube, halfSignedSq, zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hr : 0 < min (1 : ℝ) (6 * c) := lt_min zero_lt_one (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hs1 : |s| ≤ 1 := hs.le.trans (min_le_left _ _)
    have hs6 : |s| ≤ 6 * c := hs.le.trans (min_le_right _ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_abs,
      show |(1 / 6 : ℝ)| = 1 / 6 by norm_num]
    have hsq_le : |s| ^ 2 ≤ 6 * c := by nlinarith [abs_nonneg s]
    nlinarith [abs_nonneg s]
  · have hev : sixthAbsCube =ᶠ[𝓝 t] fun s ↦ (1 / 6 : ℝ) * s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      dsimp [sixthAbsCube]; rw [abs_of_pos hs]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 6 : ℝ) * s ^ 3) (halfSignedSq t) t := by
      convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1
      dsimp [halfSignedSq]; rw [abs_of_pos ht]; ring
    exact hd.congr_of_eventuallyEq hev

private lemma not_contDiffAt_two_halfSignedSq : ¬ ContDiffAt ℝ 2 halfSignedSq 0 := by
  intro hcd
  have hd1 : ContDiffAt ℝ 1 (deriv halfSignedSq) 0 := hcd.derivWithin (m := 1) (by norm_num)
  have hder_eq : deriv halfSignedSq = abs := funext fun t ↦ (hasDerivAt_halfSignedSq t).deriv
  rw [hder_eq] at hd1
  exact not_differentiableAt_abs_zero (hd1.differentiableAt one_ne_zero)

private lemma contDiff_two_sixthAbsCube : ContDiff ℝ 2 sixthAbsCube := by
  have hc1 : ContDiff ℝ 1 halfSignedSq := by
    change ContDiff ℝ ((0 : ℕ∞) + 1) halfSignedSq
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_halfSignedSq t).differentiableAt, by simp, ?_⟩
    have hd : deriv halfSignedSq = abs := funext fun t ↦ (hasDerivAt_halfSignedSq t).deriv
    rw [hd]; exact contDiff_zero.2 continuous_abs
  change ContDiff ℝ ((1 : ℕ∞) + 1) sixthAbsCube
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_sixthAbsCube t).differentiableAt, by simp, ?_⟩
  have hd : deriv sixthAbsCube = halfSignedSq := funext fun t ↦ (hasDerivAt_sixthAbsCube t).deriv
  rwa [hd]

/-- **Sharpness counterexample ($C^2$ data does not yield $C^2$ error estimators)**: on the compact
interval $\Omega = [-1, 1]$, there exists a $C^2$ nonlinear program (`f ∈ C^2`, `h ∈ C^∞`)
satisfying nonemptiness and compactness of $\Omega$, local minimality on the feasible set, LICQ,
strict complementarity, and SOSC at $(x^*, \lambda^*, \mu^*) = (0, 0, 0)$ such that:
1. $E_1^2$ is not $C^2$ at $(x^*, \lambda^*, \mu^*)$;
2. Every neighborhood of $(x^*, \lambda^*, \mu^*)$ contains a non-KKT point where $E_1$ is not
   $C^2$; and
3. For every open set $U$ containing $x^*$, $E_0^2$ is not $C^2$ on
   $(U \times \mathbb{R}^\ell \times \mathbb{R}^m) \cap \mathcal{D}_0$. -/
theorem not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two :
    ∃ (P : NLProblem 1 1 2) (xStar : EuclideanSpace ℝ (Fin 1))
      (lamStar : EuclideanSpace ℝ (Fin 1)) (μStar : EuclideanSpace ℝ (Fin 2)),
      P.omega.Nonempty ∧ IsCompact P.omega ∧
      IsLocalMinOn P.f P.feasibleSet xStar ∧
      ContDiff ℝ 2 P.f ∧ ContDiff ℝ ⊤ P.h ∧
      P.HasLICQ xStar ∧ P.HasStrictComplementarity xStar lamStar μStar ∧
      P.HasSOSC xStar lamStar μStar ∧
      ¬ ContDiffAt ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          P.error1 p.1 p.2.1 p.2.2 ^ 2) (xStar, lamStar, μStar) ∧
      (∀ N ∈ 𝓝 (xStar, lamStar, μStar), ∃ p ∈ N,
        ¬ P.IsKKT p.1 p.2.1 p.2.2 ∧
        ¬ ContDiffAt ℝ 2
          (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
            P.error1 q.1 q.2.1 q.2.2) p) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → xStar ∈ U →
        ¬ ContDiffOn ℝ 2
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
            P.error0 p.1 p.2.1 p.2.2 ^ 2)
          ((U ×ˢ Set.univ) ∩ P.domainD0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  let P : NLProblem 1 1 2 :=
    { f := fun x ↦ sixthAbsCube (x 0)
      h := fun x ↦ (x 0) • e₀
      A := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
      b := WithLp.toLp 2 ![(1 : ℝ), 1] }
  have hf_cd : ContDiff ℝ 2 P.f :=
    contDiff_two_sixthAbsCube.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
  have hh_cd : ContDiff ℝ ⊤ P.h :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).smul contDiff_const
  have hr0 : ∀ i : Fin 2, P.r 0 i = -1 := fun i ↦ by
    fin_cases i <;> simp [NLProblem.r_apply, P, Matrix.mulVec, dotProduct]
  have h0_omega : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.omega := by
    rw [NLProblem.mem_omega_iff]; intro i; rw [hr0 i]; norm_num
  have homega_ne : P.omega.Nonempty := ⟨0, h0_omega⟩
  have homega_compact : IsCompact P.omega := by
    have hsub : P.omega ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      intro x hx
      rw [NLProblem.mem_omega_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hx0 : x 0 ≤ 1 := by simpa [NLProblem.r_apply, P, Matrix.mulVec, dotProduct] using hx 0
      have hx1 : -x 0 ≤ 1 := by simpa [NLProblem.r_apply, P, Matrix.mulVec, dotProduct] using hx 1
      have habs : |x 0| ≤ 1 := abs_le.2 ⟨by linarith, hx0⟩
      nlinarith [abs_nonneg (x 0), sq_abs (x 0)]
    exact Metric.isCompact_of_isClosed_isBounded P.isClosed_omega
      (isBounded_closedBall.subset hsub)
  have hmin : IsLocalMinOn P.f P.feasibleSet 0 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy0 : y 0 = 0 := by
      have hh := (P.mem_feasibleSet_iff.1 hy).2
      simpa [P, e₀] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hh
    change sixthAbsCube 0 ≤ sixthAbsCube (y 0)
    rw [hy0]
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ P.f x = halfSignedSq (x 0) • e₀ := fun x ↦ by
    have hfd : HasFDerivAt P.f
        (halfSignedSq (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      have hcomp := (hasDerivAt_sixthAbsCube (x 0)).hasFDerivAt.comp x
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x))
      exact hcomp.congr_fderiv (by ext v; simp [mul_comm])
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    convert hfd using 1
    ext v; simp [e₀, EuclideanSpace.inner_single_left]
  have hgrad_h0 : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ (P.hComp 0) x = e₀ := fun x ↦ by
    have hfd : HasFDerivAt (P.hComp 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
      have heq : P.hComp 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext y; simp [NLProblem.hComp_apply, P, e₀]
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
    convert hfd using 1
    ext v; simp [e₀, EuclideanSpace.inner_single_left]
  have hkkt : P.IsKKT 0 0 0 := by
    rw [NLProblem.isKKT_iff]
    refine ⟨?_, by ext i; fin_cases i; simp [P, e₀], h0_omega, fun _ ↦ le_rfl, fun _ ↦ by simp⟩
    rw [P.lagrangianGradX_eq 0 0
      (hf_cd.differentiable (by norm_num) 0) (hh_cd.differentiable (by simp) 0), hgrad_f 0]
    ext i; fin_cases i
    simp [NLProblem.jacobianHTranspose_def, halfSignedSq, e₀]
  have hlicq : P.HasLICQ 0 := by
    classical
    rw [NLProblem.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro c hc k
    rcases k with i | j
    · fin_cases i
      have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
      have hempty : IsEmpty {j : Fin 2 // j ∈ P.activeSet 0} :=
        ⟨fun j ↦ by
          have hj := P.mem_activeSet_iff.1 j.2
          rw [hr0 j.1] at hj; norm_num at hj⟩
      simpa [Fintype.sum_sum_type, hgrad_h0 0, e₀] using hc0
    · have hj : P.r 0 j.1 = 0 := P.mem_activeSet_iff.1 j.2
      rw [hr0 j.1] at hj; norm_num at hj
  have hscs : P.HasStrictComplementarity 0 0 0 := by
    rw [P.hasStrictComplementarity_iff_lt_or_pos hkkt]
    intro i; left; rw [hr0 i]; norm_num
  have hsosc : P.HasSOSC 0 0 0 := by
    rw [NLProblem.hasSOSC_iff]
    intro w hw hw_ne
    exfalso
    have hw0 := (P.mem_criticalCone_iff.1 hw).1 0
    rw [hgrad_h0 0] at hw0
    have hw_zero : w 0 = 0 := by simpa [e₀, EuclideanSpace.inner_single_left] using hw0
    exact hw_ne (by ext i; fin_cases i; exact hw_zero)
  let curve (ε t : ℝ) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    (t • e₀, ε • e₀, 0)
  have hcurve_cd (ε : ℝ) : ContDiff ℝ ⊤ (curve ε) := by
    refine ContDiff.prodMk (contDiff_id.smul contDiff_const) contDiff_const
  have hcurve_D0 (ε : ℝ) {t : ℝ} (ht : |t| < 1 / 2) : curve ε t ∈ P.domainD0 := by
    rw [NLProblem.mem_domainD0_iff]
    refine ⟨P.mem_omega_iff.2 fun j ↦ ?_, fun _ ↦ le_rfl⟩
    have htb := abs_lt.1 ht
    fin_cases j <;> simp [NLProblem.r_apply, P, e₀, Matrix.mulVec, dotProduct] <;> linarith
  have hcurve_err1_sq (ε : ℝ) {t : ℝ} (ht : |t| < 1 / 2) :
      P.error1 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2 =
        2 * ε * halfSignedSq t + (ε ^ 2 + t ^ 2 + (1 / 4 : ℝ) * t ^ 4) := by
    have htb := abs_lt.1 ht
    have hcm : compMin (-P.r (curve ε t).1) 0 = 0 := by
      ext j
      have hr_lt : P.r (curve ε t).1 j < 0 := by
        fin_cases j <;> simp [NLProblem.r_apply, P, curve, e₀, Matrix.mulVec, dotProduct] <;>
          linarith
      rw [compMin_apply, PiLp.neg_apply, PiLp.zero_apply, min_eq_right (by linarith)]
    have hgrad_L : P.lagrangianGradX (curve ε t).1 (curve ε t).2.1 0 =
        (halfSignedSq t + ε) • e₀ := by
      rw [P.lagrangianGradX_eq _ 0 (hf_cd.differentiable (by norm_num) _)
        (hh_cd.differentiable (by simp) _), hgrad_f]
      ext i; fin_cases i
      simp [NLProblem.jacobianHTranspose_def, hgrad_h0, curve, e₀]
    have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀]
    rw [P.error1_sq_eq, P.errorMult1_def, P.errorCon_def, hcm, norm_zero, hgrad_L]
    have hh_val : P.h (curve ε t).1 = t • e₀ := by
      ext i; fin_cases i; simp [P, curve, e₀]
    rw [hh_val, norm_smul, norm_smul, hnorm_e0, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have hsq_half : halfSignedSq t ^ 2 = (1 / 4 : ℝ) * t ^ 4 := by
      dsimp [halfSignedSq]
      calc ((1 / 2 : ℝ) * t * |t|) ^ 2 = (1 / 4 : ℝ) * t ^ 2 * |t| ^ 2 := by ring
        _ = (1 / 4 : ℝ) * t ^ 2 * t ^ 2 := by rw [sq_abs]
        _ = (1 / 4 : ℝ) * t ^ 4 := by ring
    nlinarith [hsq_half]
  have hcurve_err0_sq (ε : ℝ) {t : ℝ} (ht : |t| < 1 / 2) :
      P.error0 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2 =
        P.error1 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2 := by
    rw [P.error0_sq_eq (hcurve_D0 ε ht), P.error1_sq_eq, P.errorMult0_def, P.errorMult1_def]
    have hcm : compMin (-P.r (curve ε t).1) 0 = 0 := by
      ext j
      have htb := abs_lt.1 ht
      have hr_lt : P.r (curve ε t).1 j < 0 := by
        fin_cases j <;> simp [NLProblem.r_apply, P, curve, e₀, Matrix.mulVec, dotProduct] <;>
          linarith
      rw [compMin_apply, PiLp.neg_apply, PiLp.zero_apply, min_eq_right (by linarith)]
    simp [curve, hcm]
  have hnot_c2_curve {ε : ℝ} (hε : 0 < ε)
      (hcd : ContDiffAt ℝ 2 (fun t : ℝ ↦
        P.error1 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2) 0) : False := by
    have hev : (fun t : ℝ ↦ P.error1 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2) =ᶠ[𝓝 0]
        fun t ↦ 2 * ε * halfSignedSq t + (ε ^ 2 + t ^ 2 + (1 / 4 : ℝ) * t ^ 4) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact hcurve_err1_sq ε ht
    have hsum_cd : ContDiffAt ℝ 2
        (fun t : ℝ ↦ 2 * ε * halfSignedSq t + (ε ^ 2 + t ^ 2 + (1 / 4 : ℝ) * t ^ 4)) 0 :=
      hcd.congr_of_eventuallyEq hev.symm
    have hpoly_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ ε ^ 2 + t ^ 2 + (1 / 4 : ℝ) * t ^ 4) 0 :=
      ((contDiff_const.add (contDiff_id.pow 2)).add
        (contDiff_const.mul (contDiff_id.pow 4))).contDiffAt
    have hscaled := (hsum_cd.sub hpoly_cd).const_smul (2 * ε)⁻¹
    have hhalf_cd : ContDiffAt ℝ 2 halfSignedSq 0 := by
      refine hscaled.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hε.ne']
      ring
    exact not_contDiffAt_two_halfSignedSq hhalf_cd
  have hnot_e1_ne_kkt : ∀ N ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2))),
      ∃ p ∈ N, ¬ P.IsKKT p.1 p.2.1 p.2.2 ∧
        ¬ ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ P.error1 q.1 q.2.1 q.2.2) p := by
    intro N hN
    have hcont : Continuous (fun ε : ℝ ↦ curve ε 0) :=
      continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const)
    have h0 : curve 0 0 = (0, 0, 0) := by simp [curve]
    have hev_N : ∀ᶠ ε : ℝ in 𝓝 0, curve ε 0 ∈ N := (h0 ▸ hcont.tendsto 0).eventually hN
    obtain ⟨r, hr_pos, hrN⟩ := Metric.eventually_nhds_iff.1 hev_N
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    have hεN : curve ε 0 ∈ N := by
      apply hrN
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
      dsimp [ε]; linarith
    refine ⟨curve ε 0, hεN, ?_, ?_⟩
    · intro hkkt_p
      have he0 := (P.error1_eq_zero_iff _ _ _).2 hkkt_p
      have hsq := hcurve_err1_sq ε (t := 0) (by norm_num)
      rw [he0] at hsq
      simp [halfSignedSq] at hsq
      nlinarith [sq_pos_of_pos hε_pos]
    · intro hcd_p
      have hsq_p : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ P.error1 q.1 q.2.1 q.2.2 ^ 2) (curve ε 0) := hcd_p.pow 2
      have hcomp : ContDiffAt ℝ 2 (fun t : ℝ ↦
          P.error1 (curve ε t).1 (curve ε t).2.1 (curve ε t).2.2 ^ 2) 0 :=
        hsq_p.comp 0 ((hcurve_cd ε).of_le (by simp)).contDiffAt
      exact hnot_c2_curve hε_pos hcomp
  have hnot_e1_sq : ¬ ContDiffAt ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
        P.error1 p.1 p.2.1 p.2.2 ^ 2) (0, 0, 0) := by
    intro hcd0
    have hev_c2 : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2))),
        ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ P.error1 q.1 q.2.1 q.2.2 ^ 2) p :=
      hcd0.eventually (by simp)
    obtain ⟨p, hp_c2, hp_not_kkt, hp_not_e1⟩ := hnot_e1_ne_kkt _ hev_c2
    have hp_c2' : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.error1 q.1 q.2.1 q.2.2 ^ 2) p := hp_c2
    have hne0 : P.error1 p.1 p.2.1 p.2.2 ^ 2 ≠ 0 := fun h0 ↦
      hp_not_kkt ((P.error1_eq_zero_iff _ _ _).1 (sq_eq_zero_iff.1 h0))
    have he1_c2 : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 2) ↦ P.error1 q.1 q.2.1 q.2.2) p := by
      simpa only [Real.sqrt_sq (P.error1_nonneg _ _ _)] using hp_c2'.sqrt hne0
    exact hp_not_e1 he1_c2
  have hnot_e0_sq : ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → 0 ∈ U →
      ¬ ContDiffOn ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
          P.error0 p.1 p.2.1 p.2.2 ^ 2)
        ((U ×ˢ Set.univ) ∩ P.domainD0) := by
    intro U hU h0U hcd_on
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hmaps : Set.MapsTo (curve 1) (Ioo (-δ) δ) ((U ×ˢ Set.univ) ∩ P.domainD0) := by
      intro t ht
      have habs_δ : |t| < δ := abs_lt.2 ht
      have habs_half : |t| < 1 / 2 := habs_δ.trans_le ((min_le_right _ _).trans (by norm_num))
      refine ⟨⟨hrU ?_, trivial⟩, hcurve_D0 1 habs_half⟩
      rw [Metric.mem_ball, dist_zero_right]
      change ‖t • e₀‖ < r
      rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs]
      exact habs_δ.trans_le ((min_le_left _ _).trans (by linarith))
    have hcomp_on : ContDiffOn ℝ 2
        (fun t : ℝ ↦ P.error0 (curve 1 t).1 (curve 1 t).2.1 (curve 1 t).2.2 ^ 2)
        (Ioo (-δ) δ) :=
      hcd_on.comp (((hcurve_cd 1).of_le (by simp)).contDiffOn) hmaps
    have hcd_at0 : ContDiffAt ℝ 2
        (fun t : ℝ ↦ P.error0 (curve 1 t).1 (curve 1 t).2.1 (curve 1 t).2.2 ^ 2) 0 :=
      hcomp_on.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ_pos⟩)
    have hev_eq : (fun t : ℝ ↦ P.error0 (curve 1 t).1 (curve 1 t).2.1 (curve 1 t).2.2 ^ 2) =ᶠ[𝓝 0]
        fun t ↦ P.error1 (curve 1 t).1 (curve 1 t).2.1 (curve 1 t).2.2 ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact hcurve_err0_sq 1 ht
    exact hnot_c2_curve zero_lt_one (hcd_at0.congr_of_eventuallyEq hev_eq.symm)
  exact ⟨P, 0, 0, 0, homega_ne, homega_compact, hmin, hf_cd, hh_cd, hlicq, hscs, hsosc,
    hnot_e1_sq, hnot_e1_ne_kkt, hnot_e0_sq⟩

private lemma contDiffAt_error1_sq_of_scs_aux {t : ℕ} (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ (t + 1) P.f xStar) (hh : ContDiffAt ℝ (t + 1) P.h xStar)
    (hscs : P.HasStrictComplementarity xStar lamStar μStar) :
    ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error1 p.1 p.2.1 p.2.2 ^ 2) (xStar, lamStar, μStar) := by
  have hkkt := (P.hasStrictComplementarity_iff xStar lamStar μStar).1 hscs |>.1
  have hne := (P.hasStrictComplementarity_iff_neg_r_ne_mu hkkt).1 hscs
  have hcd_fst : ContDiffAt ℝ t
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (xStar, lamStar, μStar) :=
    contDiff_fst.contDiffAt
  have h1 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2) (xStar, lamStar, μStar) :=
    (contDiffAt_lagrangianGradX P hf hh).norm_sq ℝ
  have h2 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ‖P.h p.1‖ ^ 2) (xStar, lamStar, μStar) := by
    have hhp : ContDiffAt ℝ t (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ P.h p.1) (xStar, lamStar, μStar) := by
      change ContDiffAt ℝ t (P.h ∘ Prod.fst) (xStar, lamStar, μStar)
      exact (hh.of_le (by exact_mod_cast Nat.le_add_right t 1)).comp (xStar, lamStar, μStar)
        hcd_fst
    exact hhp.norm_sq ℝ
  have h3 : ContDiffAt ℝ t
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        ‖compMin (-P.r p.1) p.2.2‖ ^ 2) (xStar, lamStar, μStar) := by
    have hnorm_sq_eq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
        EuclideanSpace ℝ (Fin m) ↦ ‖compMin (-P.r p.1) p.2.2‖ ^ 2) =
        fun p ↦ ∑ i : Fin m, (min (-P.r p.1 i) (p.2.2 i)) ^ 2 := by
      ext p
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq_eq]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hcont_r : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          -P.r p.1 i) (xStar, lamStar, μStar) :=
      ((P.contDiff_r_comp i (k := 0)).continuous.neg.comp continuous_fst).continuousAt
    have hcont_mu : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          p.2.2 i) (xStar, lamStar, μStar) :=
      ((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_snd)).continuousAt
    have hr_cd : ContDiffAt ℝ t
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          -P.r p.1 i) (xStar, lamStar, μStar) :=
      (((P.contDiff_r_comp i (k := t)).neg).comp contDiff_fst).contDiffAt
    have hmu_cd : ContDiffAt ℝ t
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          p.2.2 i) (xStar, lamStar, μStar) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt
    rcases (hne i).lt_or_gt with hlt | hgt
    · have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
          EuclideanSpace ℝ (Fin m) in 𝓝 (xStar, lamStar, μStar), -P.r p.1 i < p.2.2 i :=
        hcont_r.eventually_lt hcont_mu hlt
      refine (hr_cd.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp
      rw [min_eq_left hp.le]
    · have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
          EuclideanSpace ℝ (Fin m) in 𝓝 (xStar, lamStar, μStar), p.2.2 i < -P.r p.1 i :=
        hcont_mu.eventually_lt hcont_r hgt
      refine (hmu_cd.pow 2).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p hp
      rw [min_eq_right hp.le]
  have hrew : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) ↦ P.error1 p.1 p.2.1 p.2.2 ^ 2) =
      fun p ↦ (‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2 + ‖compMin (-P.r p.1) p.2.2‖ ^ 2) +
        ‖P.h p.1‖ ^ 2 := by
    ext p; rw [P.error1_sq_eq, P.errorMult1_def, P.errorCon_def]
  rw [hrew]
  exact (h1.add h3).add h2

/-- **$C^1$ regularity of $E_1^2$ under $C^2$ data and strict complementarity**: at any point
satisfying strict complementarity with $f, h \in C^2$, the squared estimator $E_1^2$ is $C^1$ at
`(xStar, lamStar, μStar)`. -/
theorem NLProblem.contDiffAt_one_error1_sq_of_scs (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hscs : P.HasStrictComplementarity xStar lamStar μStar) :
    ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error1 p.1 p.2.1 p.2.2 ^ 2) (xStar, lamStar, μStar) :=
  contDiffAt_error1_sq_of_scs_aux (t := 1) P hf hh hscs

/-- **$C^2$ regularity of $E_1^2$ under $C^3$ data and strict complementarity**: at any point
satisfying strict complementarity with $f, h \in C^3$, the squared estimator $E_1^2$ is $C^2$ at
`(xStar, lamStar, μStar)`. -/
theorem NLProblem.contDiffAt_two_error1_sq_of_scs (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 P.f xStar) (hh : ContDiffAt ℝ 3 P.h xStar)
    (hscs : P.HasStrictComplementarity xStar lamStar μStar) :
    ContDiffAt ℝ 2
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error1 p.1 p.2.1 p.2.2 ^ 2) (xStar, lamStar, μStar) :=
  contDiffAt_error1_sq_of_scs_aux (t := 2) P hf hh hscs

/-- **$C^1$ regularity of $E_1$ off the KKT locus under $C^2$ data**: if `(xStar, lamStar, μStar)`
satisfies strict complementarity and $f, h \in C^2$ at `xStar`, then there exists a neighborhood
`N ∈ 𝓝 (xStar, lamStar, μStar)` such that at every non-KKT point `p ∈ N`, `E_1` is $C^1$ at `p`.
-/
theorem NLProblem.contDiffAt_one_error1_of_scs_of_ne_kkt (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hscs : P.HasStrictComplementarity xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∀ p ∈ N, ¬ P.IsKKT p.1 p.2.1 p.2.2 →
      ContDiffAt ℝ 1
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          P.error1 q.1 q.2.1 q.2.2) p := by
  have hsq := P.contDiffAt_one_error1_sq_of_scs hf hh hscs
  refine ⟨_, hsq.eventually (by simp), fun p hp hkkt ↦ ?_⟩
  have hsq_p : ContDiffAt ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error1 q.1 q.2.1 q.2.2 ^ 2) p := hp
  have hne0 : P.error1 p.1 p.2.1 p.2.2 ^ 2 ≠ 0 := by
    intro h0
    exact hkkt ((P.error1_eq_zero_iff p.1 p.2.1 p.2.2).1 (sq_eq_zero_iff.1 h0))
  have hsqrt := hsq_p.sqrt hne0
  simpa only [Real.sqrt_sq (P.error1_nonneg _ _ _)] using hsqrt

/-- **$C^2$ regularity of $E_1$ off the KKT locus under $C^3$ data**: if `(xStar, lamStar, μStar)`
satisfies strict complementarity and $f, h \in C^3$ at `xStar`, then there exists a neighborhood
`N ∈ 𝓝 (xStar, lamStar, μStar)` such that at every non-KKT point `p ∈ N`, `E_1` is $C^2$ at `p`.
-/
theorem NLProblem.contDiffAt_two_error1_of_scs_of_ne_kkt (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 3 P.f xStar) (hh : ContDiffAt ℝ 3 P.h xStar)
    (hscs : P.HasStrictComplementarity xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∀ p ∈ N, ¬ P.IsKKT p.1 p.2.1 p.2.2 →
      ContDiffAt ℝ 2
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          P.error1 q.1 q.2.1 q.2.2) p := by
  have hsq := P.contDiffAt_two_error1_sq_of_scs hf hh hscs
  refine ⟨_, hsq.eventually (by simp), fun p hp hkkt ↦ ?_⟩
  have hsq_p : ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
        P.error1 q.1 q.2.1 q.2.2 ^ 2) p := hp
  have hne0 : P.error1 p.1 p.2.1 p.2.2 ^ 2 ≠ 0 := by
    intro h0
    exact hkkt ((P.error1_eq_zero_iff p.1 p.2.1 p.2.2).1 (sq_eq_zero_iff.1 h0))
  have hsqrt := hsq_p.sqrt hne0
  simpa only [Real.sqrt_sq (P.error1_nonneg _ _ _)] using hsqrt

end ErrorSmoothness

end Papers.arxiv_2107_07479
end
