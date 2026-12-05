module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Youngdae Kim, Michel
   Schanen, François Pacaud, Mihai Anitescu, "A Globally Convergent Distributed Jacobi Scheme
   for Block-Structured Nonconvex Constrained Optimization Problems", arXiv:2112.09027,
   https://arxiv.org/abs/2112.09027. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ParametricSensitivity
public import Papers.arxiv_2112_09027.AdaptiveTuning

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Local Convergence Preliminaries: Lagrangians, Assumptions (A5)–(A9), and Perturbed Sensitivity

Foundational setup and sensitivity lemmas from `algorithm.tex` (§2.3) and `local_convergence.tex`
(Appendix B, Lemmas 5 & 6, and Remark 2):

1. **Equality-constrained block problems and full Lagrangians**: `BlockEqMult`, `PrimalSlackVec`,
   `DualPerturbVec`, `PerturbParamVec`, `FullEqIdx`, `BlockEqProblem`, `cGradMul`,
   `BlockEqProblem.fullLagrangian` (Eq. 13), `BlockEqProblem.penalizedLagrangian` (Eq. 14),
   `BlockEqProblem.constraintJacobian`, Assumptions (A5)–(A9), KKT multiplier existence/uniqueness,
   and Remark 2 (`posDef_proximal_dominates_gram`).
2. **Perturbed NLP $S(p, d)$ and sensitivity (Lemmas 5 & 6)**: `BlockEqProblem.perturbedNLP`,
   sign-bridged KKT/LICQ/SSOSC equivalences, `BlockEqProblem.exists_perturbed_nlp_sensitivity`
   (Lemma 5), `BlockEqProblem.existsUnique_subproblem_mult`, and
   `BlockEqProblem.iterates_eq_perturbed_sensitivity` (Lemma 6).

## Source correspondence

- Equations (13)–(14) & Assumptions (A5)–(A9) (`algorithm.tex:101-134`):
  `BlockEqProblem.fullLagrangian`, `BlockEqProblem.penalizedLagrangian`,
  `BlockEqProblem.HasEqualityConstraints`, `BlockEqProblem.HasPenalizedLICQ`,
  `BlockEqProblem.HasPenalizedSSOSC`, `BlockEqProblem.HasSubproblemLICQ`,
  `BlockEqProblem.HasRegularSubproblemSelection`.
- Remark 2 (`algorithm.tex:141-143`): `posDef_proximal_dominates_gram`.
- Lemma 5 (`\label{lemma:nlp_sensitivity}`, `local_convergence.tex:25-43`):
  `BlockEqProblem.exists_perturbed_nlp_sensitivity`.
- Lemma 6 (`\label{lemma:iterates_and_nlp_perturbed}`, `local_convergence.tex:51-56`):
  `BlockEqProblem.iterates_eq_perturbed_sensitivity`.

## Formalization notes

Lemma 6 relies on the repaired $+\rho A_t^\top \Delta z^k$ sign in `BlockProblem.dualPerturbX`
(Equation (15b), `algorithm.tex:153`); see `ErrataWitnesses.lean` for a counterexample to the
printed $-\rho A_t^\top \Delta z^k$ sign.
-/

public section

namespace Papers.arxiv_2112_09027

open Filter Set Optimization
open scoped Topology BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Equality-Constrained Block Problems, Full Lagrangians, and Assumptions (A5)–(A9) -/

section EqualityAssumptions

/-- Block equality-multiplier space $\mathbb{R}^{r_1} \times \cdots \times \mathbb{R}^{r_T}$ with
$\ell^2$ Euclidean structure. -/
abbrev BlockEqMult {T : ℕ} (r : Fin T → ℕ) : Type :=
  PiLp 2 (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (r t)))

/-- Joint primal-slack Euclidean space $\mathbb{R}^n \times \mathbb{R}^m$ for $(x, z)$. -/
abbrev PrimalSlackVec {T : ℕ} (n : Fin T → ℕ) (m : ℕ) : Type :=
  WithLp 2 (BlockVec n × DualVec m)

/-- Joint dual-perturbation Euclidean space $\mathbb{R}^n \times \mathbb{R}^m$ for
$d = (d_1, \dots, d_T, d_z)$. -/
abbrev DualPerturbVec {T : ℕ} (n : Fin T → ℕ) (m : ℕ) : Type :=
  WithLp 2 (BlockVec n × DualVec m)

/-- Joint perturbation parameter space $\mathbb{R}^m \times (\mathbb{R}^n \times \mathbb{R}^m)$
for $(p, d)$ with $\ell^2$ Euclidean norm. -/
abbrev PerturbParamVec {T : ℕ} (n : Fin T → ℕ) (m : ℕ) : Type :=
  WithLp 2 (DualVec m × DualPerturbVec n m)

theorem primalSlackVec_ext {T : ℕ} {n : Fin T → ℕ} {m : ℕ} {u v : PrimalSlackVec n m}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  congr_arg (WithLp.toLp 2) (Prod.ext h1 h2)

theorem perturbParamVec_ext {T : ℕ} {n : Fin T → ℕ} {m : ℕ} {u v : PerturbParamVec n m}
    (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  congr_arg (WithLp.toLp 2) (Prod.ext h1 h2)

/-- Combined equality-constraint index type
$(\bigsqcup_t \mathrm{Fin}\, r_t) \sqcup \mathrm{Fin}\, m$ for $c_t(x_t) = 0$ and
$A x + z - b = p$. -/
abbrev FullEqIdx (T : ℕ) (r : Fin T → ℕ) (m : ℕ) : Type :=
  (Σ t : Fin T, Fin (r t)) ⊕ Fin m

/-- Adjoint Jacobian action $\nabla c_t(x_t)\, \mu_t = (\mathrm{D} c_t(x_t))^*\, \mu_t$ on Euclidean
spaces. -/
@[expose] def cGradMul {d q : ℕ}
    (c_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (x_t : EuclideanSpace ℝ (Fin d)) (μ_t : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ c_t x_t)) μ_t

/-- Definitional unfolding of `cGradMul`. -/
theorem cGradMul_def {d q : ℕ}
    (c_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (x_t : EuclideanSpace ℝ (Fin d)) (μ_t : EuclideanSpace ℝ (Fin q)) :
    cGradMul c_t x_t μ_t = (ContinuousLinearMap.adjoint (fderiv ℝ c_t x_t)) μ_t :=
  rfl

/-- Hilbert adjoint identity $\langle \nabla c_t(x_t)\,\mu_t, v\rangle =
\langle \mu_t, \mathrm{D} c_t(x_t)\, v\rangle$. -/
theorem inner_cGradMul_left {d q : ℕ}
    (c_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q))
    (x_t v : EuclideanSpace ℝ (Fin d)) (μ_t : EuclideanSpace ℝ (Fin q)) :
    ⟪cGradMul c_t x_t μ_t, v⟫_ℝ = ⟪μ_t, fderiv ℝ c_t x_t v⟫_ℝ := by
  rw [cGradMul_def, ContinuousLinearMap.adjoint_inner_left]

/-- Block-structured optimization problem equipped with explicit algebraic equality-constraint maps
$c_t : \mathbb{R}^{n_t} \to \mathbb{R}^{r_t}$ (`algorithm.tex:108-109`). -/
@[ext]
structure BlockEqProblem (T : ℕ) (n r : Fin T → ℕ) (m : ℕ) extends BlockProblem T n m where
  /-- Equality-constraint map $c_t : \mathbb{R}^{n_t} \to \mathbb{R}^{r_t}$ for block $t$. -/
  c : ∀ t : Fin T, EuclideanSpace ℝ (Fin (n t)) → EuclideanSpace ℝ (Fin (r t))

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- Full Lagrangian $\Lambda(x, \mu, \lambda) = \sum_t [f_t(x_t) + \mu_t^\top c_t(x_t)] +
\lambda^\top [A x - b]$ of the original problem (1) (Equation (13), `algorithm.tex:102`). -/
@[expose] def BlockEqProblem.fullLagrangian (E : BlockEqProblem T n r m)
    (x : BlockVec n) (μ : BlockEqMult r) (lam : DualVec m) : ℝ :=
  (∑ t : Fin T, (E.f t (x t) + ⟪μ t, E.c t (x t)⟫_ℝ)) + ⟪lam, E.couplingMap x - E.b⟫_ℝ

/-- Definitional unfolding of `BlockEqProblem.fullLagrangian`. -/
theorem BlockEqProblem.fullLagrangian_def (E : BlockEqProblem T n r m) :
    E.fullLagrangian = fun x μ lam ↦
      (∑ t : Fin T, (E.f t (x t) + ⟪μ t, E.c t (x t)⟫_ℝ)) + ⟪lam, E.couplingMap x - E.b⟫_ℝ :=
  rfl

/-- Evaluation formula for `BlockEqProblem.fullLagrangian`. -/
@[simp]
theorem BlockEqProblem.fullLagrangian_apply (E : BlockEqProblem T n r m)
    (x : BlockVec n) (μ : BlockEqMult r) (lam : DualVec m) :
    E.fullLagrangian x μ lam =
      (∑ t : Fin T, (E.f t (x t) + ⟪μ t, E.c t (x t)⟫_ℝ)) + ⟪lam, E.couplingMap x - E.b⟫_ℝ :=
  rfl

/-- Full Lagrangian $\Lambda_\theta(x, z, \mu, \lambda) = \Lambda(x, \mu, \lambda) +
\frac{\theta}{2}\|z\|^2 + \lambda^\top z$ of the quadratic-penalty problem (2) (Equation (14),
`algorithm.tex:103`). -/
@[expose] def BlockEqProblem.penalizedLagrangian (E : BlockEqProblem T n r m) (θ : ℝ)
    (x : BlockVec n) (z : DualVec m) (μ : BlockEqMult r) (lam : DualVec m) : ℝ :=
  E.fullLagrangian x μ lam + (θ / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ

/-- Definitional unfolding of `BlockEqProblem.penalizedLagrangian`. -/
theorem BlockEqProblem.penalizedLagrangian_def (E : BlockEqProblem T n r m) (θ : ℝ) :
    E.penalizedLagrangian θ = fun x z μ lam ↦
      E.fullLagrangian x μ lam + (θ / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ :=
  rfl

/-- Evaluation formula for `BlockEqProblem.penalizedLagrangian`. -/
@[simp]
theorem BlockEqProblem.penalizedLagrangian_apply (E : BlockEqProblem T n r m) (θ : ℝ)
    (x : BlockVec n) (z : DualVec m) (μ : BlockEqMult r) (lam : DualVec m) :
    E.penalizedLagrangian θ x z μ lam =
      E.fullLagrangian x μ lam + (θ / 2) * ‖z‖ ^ 2 + ⟪lam, z⟫_ℝ :=
  rfl

/-- Block-diagonal equality Jacobian
$\nabla c(x)^\top : w_x \mapsto (\mathrm{D} c_t(x_t)\, w_{x, t})_t$
(`algorithm.tex:117-122`). -/
@[expose] def BlockEqProblem.blockEqJacobian (E : BlockEqProblem T n r m) (x : BlockVec n) :
    BlockVec n →L[ℝ] BlockEqMult r :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (r t)))).symm
    |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun t ↦ (fderiv ℝ (E.c t) (x t)).comp (PiLp.proj 2 _ t))

@[simp]
theorem BlockEqProblem.blockEqJacobian_apply (E : BlockEqProblem T n r m) (x w : BlockVec n)
    (t : Fin T) :
    E.blockEqJacobian x w t = fderiv ℝ (E.c t) (x t) (w t) := by
  simp [BlockEqProblem.blockEqJacobian]

/-- Full constraint Jacobian $J(x) = [\nabla c(x)^\top; A]$ of problem (1)
(`algorithm.tex:113-116`). -/
@[expose] def BlockEqProblem.constraintJacobian (E : BlockEqProblem T n r m) (x : BlockVec n) :
    BlockVec n →L[ℝ] WithLp 2 (BlockEqMult r × DualVec m) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockEqMult r) (DualVec m)).symm
    |>.toContinuousLinearMap.comp ((E.blockEqJacobian x).prod E.couplingMap)

@[simp]
theorem BlockEqProblem.constraintJacobian_fst (E : BlockEqProblem T n r m) (x w : BlockVec n) :
    (E.constraintJacobian x w).fst = E.blockEqJacobian x w := rfl

@[simp]
theorem BlockEqProblem.constraintJacobian_snd (E : BlockEqProblem T n r m) (x w : BlockVec n) :
    (E.constraintJacobian x w).snd = E.couplingMap w := rfl

/-- **Assumption (A5)** (`\label{assume:equality_constraints}`, `algorithm.tex:108-109`):
$X_t = \{x_t \mid c_t(x_t) = 0\}$ with $c_t \in C^2$ for all $t \in [T]$. -/
@[expose] def BlockEqProblem.HasEqualityConstraints (E : BlockEqProblem T n r m) : Prop :=
  (∀ t, E.X t = {x_t | E.c t x_t = 0}) ∧ ∀ t, ContDiff ℝ 2 (E.c t)

theorem BlockEqProblem.hasEqualityConstraints_def (E : BlockEqProblem T n r m) :
    E.HasEqualityConstraints =
      ((∀ t, E.X t = {x_t | E.c t x_t = 0}) ∧ ∀ t, ContDiff ℝ 2 (E.c t)) := rfl

@[simp]
theorem BlockEqProblem.hasEqualityConstraints_iff (E : BlockEqProblem T n r m) :
    E.HasEqualityConstraints ↔
      (∀ t, E.X t = {x_t | E.c t x_t = 0}) ∧ ∀ t, ContDiff ℝ 2 (E.c t) := Iff.rfl

/-- **Assumption (A6)** at a given $\theta > 0$ (`\label{assume:licq}`, `algorithm.tex:110-122`):
$(x^*, z^*)$ is a feasible local minimizer of the quadratic-penalty problem (2) and the constraint
Jacobian $J(x^*)$ of problem (1) has full row rank (is surjective). -/
@[expose] def BlockEqProblem.HasPenalizedLICQ (E : BlockEqProblem T n r m) (θ : ℝ)
    (xStar : BlockVec n) (zStar : DualVec m) : Prop :=
  (∀ t, xStar t ∈ E.X t) ∧
    E.couplingMap xStar + zStar = E.b ∧
    IsLocalMinOn (fun xz : PrimalSlackVec n m ↦
        (∑ t : Fin T, E.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2)
      {xz : PrimalSlackVec n m | (∀ t, xz.fst t ∈ E.X t) ∧ E.couplingMap xz.fst + xz.snd = E.b}
      (WithLp.toLp 2 (xStar, zStar)) ∧
    Function.Surjective (E.constraintJacobian xStar)

theorem BlockEqProblem.hasPenalizedLICQ_def (E : BlockEqProblem T n r m) (θ : ℝ)
    (xStar : BlockVec n) (zStar : DualVec m) :
    E.HasPenalizedLICQ θ xStar zStar =
      ((∀ t, xStar t ∈ E.X t) ∧
        E.couplingMap xStar + zStar = E.b ∧
        IsLocalMinOn (fun xz : PrimalSlackVec n m ↦
            (∑ t : Fin T, E.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2)
          {xz : PrimalSlackVec n m | (∀ t, xz.fst t ∈ E.X t) ∧ E.couplingMap xz.fst + xz.snd = E.b}
          (WithLp.toLp 2 (xStar, zStar)) ∧
        Function.Surjective (E.constraintJacobian xStar)) := rfl

/-- Surjectivity of $J(x^*)$ implies surjectivity of each block equality Jacobian
$\mathrm{D} c_t(x_t^*)$. -/
theorem BlockEqProblem.surjective_fderiv_c_of_surjective_constraintJacobian
    (E : BlockEqProblem T n r m) {xStar : BlockVec n}
    (hJ : Function.Surjective (E.constraintJacobian xStar)) (t : Fin T) :
    Function.Surjective (fderiv ℝ (E.c t) (xStar t)) := by
  intro v
  classical
  let μ : BlockEqMult r := WithLp.toLp 2 fun s ↦ if h : s = t then h ▸ v else 0
  obtain ⟨w, hw⟩ := hJ (WithLp.toLp 2 (μ, 0))
  refine ⟨w t, ?_⟩
  have h1 := congr_arg (fun q : BlockEqMult r ↦ q t) (congr_arg WithLp.fst hw)
  simpa [μ] using h1

/-- **Assumption (A7)** at a given $\theta > 0$ (`\label{assume:sosc}`, `algorithm.tex:124-130`):
$(\mu^*, \lambda^*)$ are optimal KKT multipliers for $(x^*, z^*)$ in problem (2) satisfying the
second-order sufficient condition
$w_x^\top \nabla^2_{xx} \Lambda_\theta(x^*, z^*, \mu^*, \lambda^*) w_x + \theta \|w_z\|^2 > 0$
for all nonzero $(w_x, w_z)$ with $\nabla c(x^*)^\top w_x = 0$ and $A w_x + w_z = 0$. -/
@[expose] def BlockEqProblem.HasPenalizedSSOSC (E : BlockEqProblem T n r m) (θ : ℝ)
    (xStar : BlockVec n) (zStar : DualVec m) (muStar : BlockEqMult r) (lamStar : DualVec m) :
    Prop :=
  (∀ t, gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (muStar t) +
      adjointMulVec (E.A t) lamStar = 0) ∧
    θ • zStar + lamStar = 0 ∧
    ∀ (w_x : BlockVec n) (w_z : DualVec m),
      (∀ t, fderiv ℝ (E.c t) (xStar t) (w_x t) = 0) →
      E.couplingMap w_x + w_z = 0 →
      (w_x ≠ 0 ∨ w_z ≠ 0) →
      0 < fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar w_x w_x +
        θ * ‖w_z‖ ^ 2

theorem BlockEqProblem.hasPenalizedSSOSC_def (E : BlockEqProblem T n r m) (θ : ℝ)
    (xStar : BlockVec n) (zStar : DualVec m) (muStar : BlockEqMult r) (lamStar : DualVec m) :
    E.HasPenalizedSSOSC θ xStar zStar muStar lamStar =
      ((∀ t, gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (muStar t) +
          adjointMulVec (E.A t) lamStar = 0) ∧
        θ • zStar + lamStar = 0 ∧
        ∀ (w_x : BlockVec n) (w_z : DualVec m),
          (∀ t, fderiv ℝ (E.c t) (xStar t) (w_x t) = 0) →
          E.couplingMap w_x + w_z = 0 →
          (w_x ≠ 0 ∨ w_z ≠ 0) →
          0 < fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar w_x w_x +
            θ * ‖w_z‖ ^ 2) := rfl

/-- **Assumption (A8)** (`\label{assume:licq:subproblem}`, `algorithm.tex:131`):
for all $k \ge 1$ and $t \in [T]$, $\nabla c_t(x_t^k)^\top$ has full row rank (is surjective). -/
@[expose] def BlockEqProblem.HasSubproblemLICQ (E : BlockEqProblem T n r m)
    (seq : ℕ → BlockIterate T n m) : Prop :=
  ∀ k ≥ 1, ∀ t : Fin T, Function.Surjective (fderiv ℝ (E.c t) ((seq k).x t))

theorem BlockEqProblem.hasSubproblemLICQ_def (E : BlockEqProblem T n r m)
    (seq : ℕ → BlockIterate T n m) :
    E.HasSubproblemLICQ seq =
      (∀ k ≥ 1, ∀ t : Fin T, Function.Surjective (fderiv ℝ (E.c t) ((seq k).x t))) := rfl

/-- **Assumption (A9)** (`\label{assume:subproblem:regular}`, `algorithm.tex:133`):
for all $k = j + 1 \ge 1$ and $t \in [T]$, $x_t^k$ is a local minimizer of the $x_t$-subproblem (4a)
closest to $x_t^{k-1}$ when $A_t$ has full column rank (is injective) and closest to $x_t^*$
otherwise. -/
@[expose] def BlockEqProblem.HasRegularSubproblemSelection (E : BlockEqProblem T n r m)
    (ρ τ_x : ℝ) (xStar : BlockVec n) (seq : ℕ → BlockIterate T n m) : Prop :=
  ∀ (j : ℕ) (t : Fin T),
    let anchor : EuclideanSpace ℝ (Fin (n t)) :=
      @ite _ (Function.Injective (E.A t).toEuclideanLin) (Classical.propDecidable _)
        ((seq j).x t) (xStar t)
    ∀ y ∈ E.X t,
      IsLocalMinOn (fun x_t ↦ E.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam x_t +
          (τ_x / 2) * ‖(E.A t).toEuclideanLin (x_t - (seq j).x t)‖ ^ 2)
        (E.X t) y →
      ‖(seq (j + 1)).x t - anchor‖ ≤ ‖y - anchor‖

theorem BlockEqProblem.hasRegularSubproblemSelection_def (E : BlockEqProblem T n r m)
    (ρ τ_x : ℝ) (xStar : BlockVec n) (seq : ℕ → BlockIterate T n m) :
    E.HasRegularSubproblemSelection ρ τ_x xStar seq =
      (∀ (j : ℕ) (t : Fin T),
        let anchor : EuclideanSpace ℝ (Fin (n t)) :=
          @ite _ (Function.Injective (E.A t).toEuclideanLin) (Classical.propDecidable _)
            ((seq j).x t) (xStar t)
        ∀ y ∈ E.X t,
          IsLocalMinOn (fun x_t ↦ E.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam x_t +
              (τ_x / 2) * ‖(E.A t).toEuclideanLin (x_t - (seq j).x t)‖ ^ 2)
            (E.X t) y →
          ‖(seq (j + 1)).x t - anchor‖ ≤ ‖y - anchor‖) := rfl

/-- Injectivity of `A.toEuclideanLin` is equivalent to linear independence of the columns of `A`
(full column rank). -/
theorem injective_toEuclideanLin_iff_linearIndependent_cols {d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) :
    Function.Injective A.toEuclideanLin ↔
      LinearIndependent ℝ (fun j : Fin d ↦ fun i : Fin m ↦ A i j) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hinj c hc j
    have hv : A.toEuclideanLin (WithLp.toLp 2 c) = 0 := by
      ext i
      have hi := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      change ∑ k : Fin d, A i k * c k = 0
      simpa [mul_comm] using hi
    exact congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w j) (hinj (WithLp.toLp 2 c) hv)
  · intro hli v hv
    have hc : ∑ j : Fin d, v j • (fun i : Fin m ↦ A i j) = 0 := by
      ext i
      have hi : ∑ j : Fin d, A i j * v.ofLp j = 0 := congr_arg (fun w : DualVec m ↦ w i) hv
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hi
    ext j; exact hli v.ofLp hc j

/-- **Remark 2** (`algorithm.tex:141-143`): any positive-definite proximal weight matrix
$P_t \succeq A_t^\top A_t$ defines a coercive quadratic form (`∃ γ > 0, γ ‖v‖^2 ≤ ⟪v, P_t v⟫`),
has full column rank (`Function.Injective P_t.toEuclideanLin`), and dominates the seminorm
$\|A_t v\|^2$. -/
theorem posDef_proximal_dominates_gram {d : ℕ} (A_t : Matrix (Fin m) (Fin d) ℝ)
    (P_t : Matrix (Fin d) (Fin d) ℝ) (hP_pos : P_t.PosDef)
    (hdom : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖A_t.toEuclideanLin v‖ ^ 2 ≤ ⟪v, P_t.toEuclideanLin v⟫_ℝ) :
    Function.Injective P_t.toEuclideanLin ∧
      ∃ γ > 0, ∀ v : EuclideanSpace ℝ (Fin d),
        ‖A_t.toEuclideanLin v‖ ^ 2 ≤ ⟪v, P_t.toEuclideanLin v⟫_ℝ ∧
          γ * ‖v‖ ^ 2 ≤ ⟪v, P_t.toEuclideanLin v⟫_ℝ := by
  have hpos_v : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪v, P_t.toEuclideanLin v⟫_ℝ := by
    intro v hv
    have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun h0 i)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hP_pos.dotProduct_mulVec_pos hv'
  have hinj : Function.Injective P_t.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have hp := hpos_v v hne
    rw [LinearMap.mem_ker.1 hv, inner_zero_right] at hp
    exact lt_irrefl 0 hp
  refine ⟨hinj, ?_⟩
  by_cases hd : d = 0
  · refine ⟨1, one_pos, fun v ↦ ⟨hdom v, ?_⟩⟩
    have hv0 : v = 0 := by subst hd; ext i; exact Fin.elim0 i
    simp [hv0]
  · let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp [S]⟩
    have hcont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, P_t.toEuclideanLin v⟫_ℝ) S :=
      (continuous_id.inner P_t.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn
    obtain ⟨vMin, hvMin_S, hvMin_le⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hcont
    have hvMin_ne : vMin ≠ 0 := by
      intro h0
      change vMin ∈ Metric.sphere 0 1 at hvMin_S
      rw [Metric.mem_sphere, h0, dist_self] at hvMin_S
      norm_num at hvMin_S
    let γ : ℝ := ⟪vMin, P_t.toEuclideanLin vMin⟫_ℝ
    refine ⟨γ, hpos_v vMin hvMin_ne, fun v ↦ ⟨hdom v, ?_⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let u := ‖v‖⁻¹ • v
      have hu_S : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hge : γ ≤ ⟪u, P_t.toEuclideanLin u⟫_ℝ := hvMin_le hu_S
      have hsc : ⟪u, P_t.toEuclideanLin u⟫_ℝ = ‖v‖⁻¹ ^ 2 * ⟪v, P_t.toEuclideanLin v⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      rw [hsc] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg ‖v‖)
      have h1 : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * ⟪v, P_t.toEuclideanLin v⟫_ℝ) =
          ⟪v, P_t.toEuclideanLin v⟫_ℝ := by field_simp [hnorm_pos.ne']
      rw [h1, mul_comm] at hmul
      exact hmul

end EqualityAssumptions

/-! ### 2. Perturbed Nonlinear Program $S(p, d)$ and Sensitivity (Lemmas 5 & 6) -/

section PerturbedNLPAndSensitivity

variable {T : ℕ} {n r : Fin T → ℕ} {m : ℕ}

/-- Continuous linear projection $(x, z) \mapsto x$ on `PrimalSlackVec n m`. -/
@[expose] def fstSlackCLM : PrimalSlackVec n m →L[ℝ] BlockVec n :=
  (ContinuousLinearMap.fst ℝ (BlockVec n) (DualVec m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockVec n) (DualVec m)).toContinuousLinearMap

@[simp]
theorem fstSlackCLM_apply (xz : PrimalSlackVec n m) : fstSlackCLM xz = xz.fst := rfl

/-- Continuous linear projection $(x, z) \mapsto z$ on `PrimalSlackVec n m`. -/
@[expose] def sndSlackCLM : PrimalSlackVec n m →L[ℝ] DualVec m :=
  (ContinuousLinearMap.snd ℝ (BlockVec n) (DualVec m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (BlockVec n) (DualVec m)).toContinuousLinearMap

@[simp]
theorem sndSlackCLM_apply (xz : PrimalSlackVec n m) : sndSlackCLM xz = xz.snd := rfl

/-- Continuous linear projection $(x, z) \mapsto x_t$ on `PrimalSlackVec n m`. -/
@[expose] def blockSlackCLM (t : Fin T) :
    PrimalSlackVec n m →L[ℝ] EuclideanSpace ℝ (Fin (n t)) :=
  (PiLp.proj 2 (fun s : Fin T ↦ EuclideanSpace ℝ (Fin (n s))) t).comp fstSlackCLM

@[simp]
theorem blockSlackCLM_apply (t : Fin T) (xz : PrimalSlackVec n m) :
    blockSlackCLM t xz = xz.fst t := rfl

/-- Continuous linear coupling map $(x, z) \mapsto A x + z$ on `PrimalSlackVec n m`. -/
@[expose] def BlockEqProblem.coupSlackCLM (E : BlockEqProblem T n r m) :
    PrimalSlackVec n m →L[ℝ] DualVec m :=
  E.couplingMap.comp fstSlackCLM + sndSlackCLM

@[simp]
theorem BlockEqProblem.coupSlackCLM_apply (E : BlockEqProblem T n r m) (xz : PrimalSlackVec n m) :
    E.coupSlackCLM xz = E.couplingMap xz.fst + xz.snd := rfl

/-- Unperturbed objective $f_0(x, z) = \sum_t f_t(x_t) + \frac{\theta}{2}\|z\|^2$ of $S(0, 0)$. -/
@[expose] def BlockEqProblem.basePenalizedObj (E : BlockEqProblem T n r m) (θ : ℝ)
    (xz : PrimalSlackVec n m) : ℝ :=
  (∑ t : Fin T, E.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2

@[simp]
theorem BlockEqProblem.basePenalizedObj_apply (E : BlockEqProblem T n r m) (θ : ℝ)
    (xz : PrimalSlackVec n m) :
    E.basePenalizedObj θ xz = (∑ t : Fin T, E.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2 := rfl

/-- Unperturbed scalar equality constraints of $S(0, 0)$ indexed by `FullEqIdx T r m`. -/
@[expose] def BlockEqProblem.baseEqCon (E : BlockEqProblem T n r m) :
    FullEqIdx T r m → PrimalSlackVec n m → ℝ
  | Sum.inl ti => fun xz ↦ E.c ti.1 (xz.fst ti.1) ti.2
  | Sum.inr j => fun xz ↦ (E.couplingMap xz.fst + xz.snd - E.b) j

@[simp]
theorem BlockEqProblem.baseEqCon_inl (E : BlockEqProblem T n r m)
    (ti : Σ t : Fin T, Fin (r t)) (xz : PrimalSlackVec n m) :
    E.baseEqCon (Sum.inl ti) xz = E.c ti.1 (xz.fst ti.1) ti.2 := rfl

@[simp]
theorem BlockEqProblem.baseEqCon_inr (E : BlockEqProblem T n r m) (j : Fin m)
    (xz : PrimalSlackVec n m) :
    E.baseEqCon (Sum.inr j) xz = (E.couplingMap xz.fst + xz.snd - E.b) j := rfl

/-- Embedding of a coupling right-hand-side perturbation $p \in \mathbb{R}^m$ into
`FullEqIdx T r m → ℝ` (zero on block constraints $c_t$, $p_j$ on coupling row $j$). -/
@[expose] def packPrimalPerturb (p : DualVec m) : FullEqIdx T r m → ℝ
  | Sum.inl _ => 0
  | Sum.inr j => p j

@[simp]
theorem packPrimalPerturb_inl (p : DualVec m) (ti : Σ t : Fin T, Fin (r t)) :
    packPrimalPerturb p (Sum.inl ti) = 0 := rfl

@[simp]
theorem packPrimalPerturb_inr (T : ℕ) (r : Fin T → ℕ) (p : DualVec m) (j : Fin m) :
    packPrimalPerturb (T := T) (r := r) p (Sum.inr j) = p j := rfl

@[simp]
theorem packPrimalPerturb_zero (idx : FullEqIdx T r m) : packPrimalPerturb 0 idx = 0 := by
  rcases idx with _ | j <;> simp

/-- Sign-bridged packing of $(\mu, \lambda)$ into `NonlinearProgram` multipliers
`FullEqIdx T r m → ℝ`, negating $(\mu, \lambda)$ so `obj - ∑ ν_k eqCon_k` matches the paper's
`obj + μᵀ c + λᵀ (Ax + z - b)` convention. -/
@[expose] def packFullMult (μ : BlockEqMult r) (lam : DualVec m) : FullEqIdx T r m → ℝ
  | Sum.inl ti => -(μ ti.1 ti.2)
  | Sum.inr j => -(lam j)

@[simp]
theorem packFullMult_inl (μ : BlockEqMult r) (lam : DualVec m) (ti : Σ t : Fin T, Fin (r t)) :
    packFullMult μ lam (Sum.inl ti) = -(μ ti.1 ti.2) := rfl

@[simp]
theorem packFullMult_inr (μ : BlockEqMult r) (lam : DualVec m) (j : Fin m) :
    packFullMult μ lam (Sum.inr j) = -(lam j) := rfl

/-- Inverse extraction of $\mu \in \mathbb{R}^r$ from `FullEqIdx T r m → ℝ`. -/
@[expose] def unpackMultMu (ν : FullEqIdx T r m → ℝ) : BlockEqMult r :=
  WithLp.toLp 2 fun t ↦ WithLp.toLp 2 fun i ↦ -(ν (Sum.inl ⟨t, i⟩))

/-- Inverse extraction of $\lambda \in \mathbb{R}^m$ from `FullEqIdx T r m → ℝ`. -/
@[expose] def unpackMultLam (ν : FullEqIdx T r m → ℝ) : DualVec m :=
  WithLp.toLp 2 fun j ↦ -(ν (Sum.inr j))

@[simp]
theorem unpack_packFullMult (μ : BlockEqMult r) (lam : DualVec m) :
    unpackMultMu (packFullMult μ lam) = μ ∧ unpackMultLam (packFullMult μ lam) = lam := by
  refine ⟨?_, ?_⟩
  · ext t i; simp [unpackMultMu]
  · ext j; simp [unpackMultLam]

@[simp]
theorem pack_unpackFullMult (ν : FullEqIdx T r m → ℝ) :
    packFullMult (unpackMultMu ν) (unpackMultLam ν) = ν := by
  ext idx; rcases idx with ⟨t, i⟩ | j <;> simp [unpackMultMu, unpackMultLam]

/-- Perturbed nonlinear program $S(p, d)$ (`\label{eq:nlp_perturbed}`,
`local_convergence.tex:9-15`) expressed as an `Optimization.NonlinearProgram`. -/
@[expose] def BlockEqProblem.perturbedNLP (E : BlockEqProblem T n r m) (θ : ℝ)
    (p : DualVec m) (d : DualPerturbVec n m) :
    NonlinearProgram (PrimalSlackVec n m) (FullEqIdx T r m) Empty where
  obj := fun xz ↦ E.basePenalizedObj θ xz - ⟪d, xz⟫_ℝ
  eqCon := fun idx xz ↦ E.baseEqCon idx xz - packPrimalPerturb p idx
  ineqCon := isEmptyElim

@[simp]
theorem BlockEqProblem.perturbedNLP_obj (E : BlockEqProblem T n r m) (θ : ℝ)
    (p : DualVec m) (d : DualPerturbVec n m) (xz : PrimalSlackVec n m) :
    (E.perturbedNLP θ p d).obj xz = E.basePenalizedObj θ xz - ⟪d, xz⟫_ℝ := rfl

@[simp]
theorem BlockEqProblem.perturbedNLP_eqCon (E : BlockEqProblem T n r m) (θ : ℝ)
    (p : DualVec m) (d : DualPerturbVec n m) (idx : FullEqIdx T r m) (xz : PrimalSlackVec n m) :
    (E.perturbedNLP θ p d).eqCon idx xz = E.baseEqCon idx xz - packPrimalPerturb p idx := rfl

/-- Inner product decomposition on `DualPerturbVec n m` / `PrimalSlackVec n m` matching the
objective of $S(p, d)$ in `local_convergence.tex:11`. -/
theorem BlockEqProblem.perturbedNLP_obj_apply (E : BlockEqProblem T n r m) (θ : ℝ)
    (p : DualVec m) (d : DualPerturbVec n m) (xz : PrimalSlackVec n m) :
    (E.perturbedNLP θ p d).obj xz =
      (∑ t : Fin T, (E.f t (xz.fst t) - ⟪d.fst t, xz.fst t⟫_ℝ)) +
        (θ / 2) * ‖xz.snd‖ ^ 2 - ⟪d.snd, xz.snd⟫_ℝ := by
  have hinn : ⟪d, xz⟫_ℝ = (∑ t : Fin T, ⟪d.fst t, xz.fst t⟫_ℝ) + ⟪d.snd, xz.snd⟫_ℝ := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]; rfl
  simp only [BlockEqProblem.perturbedNLP, BlockEqProblem.basePenalizedObj_apply, hinn,
    Finset.sum_sub_distrib]
  ring

/-- Feasibility in `E.perturbedNLP θ p d` coincides with $c_t(x_t) = 0$ ($\forall t$) and
$A x + z = b + p$. -/
theorem BlockEqProblem.perturbedNLP_isFeasible_iff (E : BlockEqProblem T n r m)
    (hEq : E.HasEqualityConstraints) (θ : ℝ) (p : DualVec m) (d : DualPerturbVec n m)
    (xz : PrimalSlackVec n m) :
    (E.perturbedNLP θ p d).IsFeasible xz ↔
      (∀ t, xz.fst t ∈ E.X t) ∧ E.couplingMap xz.fst + xz.snd = E.b + p := by
  rw [NonlinearProgram.isFeasible_iff]
  simp only [hEq.1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcon, _⟩
    refine ⟨fun t ↦ ?_, ?_⟩
    · ext i; simpa [BlockEqProblem.perturbedNLP, BlockEqProblem.baseEqCon, packPrimalPerturb]
        using hcon (Sum.inl ⟨t, i⟩)
    · ext j
      have hj := hcon (Sum.inr j)
      simp only [BlockEqProblem.perturbedNLP, BlockEqProblem.baseEqCon, packPrimalPerturb,
        PiLp.add_apply, PiLp.sub_apply] at hj ⊢
      linarith
  · rintro ⟨hx, hcoup⟩
    refine ⟨fun idx ↦ ?_, isEmptyElim⟩
    rcases idx with ⟨t, i⟩ | j
    · have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin (r t)) ↦ v i) (hx t)
      simpa [BlockEqProblem.perturbedNLP, BlockEqProblem.baseEqCon, packPrimalPerturb] using hi
    · have hj := congr_arg (fun v : DualVec m ↦ v j) hcoup
      simp only [BlockEqProblem.perturbedNLP, BlockEqProblem.baseEqCon, packPrimalPerturb,
        PiLp.add_apply, PiLp.sub_apply] at hj ⊢
      linarith

/-- Exact Lagrangian identity: at $(p, d) = (0, 0)$, the `NonlinearProgram` Lagrangian at
`packFullMult μ lam` equals `E.penalizedLagrangian θ x z μ lam`. -/
theorem BlockEqProblem.perturbedNLP_zero_lagrangian_eq (E : BlockEqProblem T n r m) (θ : ℝ)
    (xz : PrimalSlackVec n m) (μ : BlockEqMult r) (lam : DualVec m) :
    (E.perturbedNLP θ 0 0).lagrangian xz (packFullMult μ lam) isEmptyElim =
      E.penalizedLagrangian θ xz.fst xz.snd μ lam := by
  rw [NonlinearProgram.lagrangian_apply]
  simp only [BlockEqProblem.perturbedNLP, packPrimalPerturb_zero, Fintype.sum_empty, sub_zero,
    inner_zero_left, Fintype.sum_sum_type, Fintype.sum_sigma, packFullMult,
    BlockEqProblem.baseEqCon]
  have hmu : ∑ t : Fin T, ∑ i : Fin (r t), -(μ t i) * E.c t (xz.fst t) i =
      -∑ t : Fin T, ⟪μ t, E.c t (xz.fst t)⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlam : ∑ j : Fin m, -(lam j) * (E.couplingMap xz.fst + xz.snd - E.b) j =
      -⟪lam, E.couplingMap xz.fst + xz.snd - E.b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlam_split : ⟪lam, E.couplingMap xz.fst + xz.snd - E.b⟫_ℝ =
      ⟪lam, E.couplingMap xz.fst - E.b⟫_ℝ + ⟪lam, xz.snd⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  rw [hmu, hlam, BlockEqProblem.basePenalizedObj_apply, BlockEqProblem.penalizedLagrangian_apply,
    BlockEqProblem.fullLagrangian_apply, hlam_split, Finset.sum_add_distrib]
  ring

private lemma contDiff_norm_sq_hilbert {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n_ord : WithTop ℕ∞} :
    ContDiff ℝ n_ord (fun v : V ↦ ‖v‖ ^ 2) := by
  have heq : (fun v : V ↦ ‖v‖ ^ 2) =
      ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun v ↦ (v, v)) := by
    ext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [heq]
  exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).contDiff).comp
    (contDiff_id.prodMk contDiff_id)

private lemma hasFDerivAt_half_norm_sq_hilbert {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (θ : ℝ) (z : V) :
    HasFDerivAt (fun v : V ↦ (θ / 2) * ‖v‖ ^ 2) (innerSL ℝ (θ • z)) z := by
  have hbi := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).hasFDerivAt (z, z)
  have hid : HasFDerivAt (fun v : V ↦ (v, v))
      ((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)) z :=
    (ContinuousLinearMap.id ℝ V).hasFDerivAt.prodMk (ContinuousLinearMap.id ℝ V).hasFDerivAt
  have heq : (fun v : V ↦ ‖v‖ ^ 2) =
      ((fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) ∘ fun v ↦ (v, v)) := by
    ext v; exact (real_inner_self_eq_norm_sq v).symm
  have hsq : HasFDerivAt (fun v : V ↦ ‖v‖ ^ 2) (innerSL ℝ ((2 : ℝ) • z)) z := by
    rw [heq]
    refine (HasFDerivAt.comp (f := fun v : V ↦ (v, v)) z hbi hid).congr_fderiv ?_
    ext w
    change ⟪z, w⟫_ℝ + ⟪w, z⟫_ℝ = ⟪(2 : ℝ) • z, w⟫_ℝ
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm w z]; ring
  exact (hsq.const_mul (θ / 2)).congr_fderiv (by
    ext w
    change (θ / 2) * ⟪(2 : ℝ) • z, w⟫_ℝ = ⟪θ • z, w⟫_ℝ
    simp only [inner_smul_left, RCLike.conj_to_real]; ring)

/-- Smoothness ($C^2$) of `basePenalizedObj` and `baseEqCon` under `(A2)` and `(A5)`. -/
theorem BlockEqProblem.contDiff_basePenalizedObj_and_eqCon (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hc : ∀ t, ContDiff ℝ 2 (E.c t)) (θ : ℝ) :
    ContDiff ℝ 2 (E.basePenalizedObj θ) ∧ ∀ idx, ContDiff ℝ 2 (E.baseEqCon idx) := by
  refine ⟨?_, fun idx ↦ ?_⟩
  · have hsum : ContDiff ℝ 2 (fun xz : PrimalSlackVec n m ↦ ∑ t : Fin T, E.f t (xz.fst t)) := by
      suffices ∀ s : Finset (Fin T),
          ContDiff ℝ 2 (fun xz : PrimalSlackVec n m ↦ ∑ t ∈ s, E.f t (xz.fst t)) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert t s hts ih =>
          simp only [Finset.sum_insert hts]
          exact ((hf t).comp (blockSlackCLM t).contDiff).add ih
    exact hsum.add (contDiff_const.mul (contDiff_norm_sq_hilbert.comp sndSlackCLM.contDiff))
  · rcases idx with ⟨t, i⟩ | j
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).contDiff.comp
        ((hc t).comp (blockSlackCLM t).contDiff)
    · change ContDiff ℝ 2 (fun xz : PrimalSlackVec n m ↦
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) (E.coupSlackCLM xz) - E.b j)
      exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp
        E.coupSlackCLM).contDiff.sub contDiff_const

private lemma hasFDerivAt_basePenalizedObj (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (θ : ℝ) (xz : PrimalSlackVec n m) :
    HasFDerivAt (E.basePenalizedObj θ)
      (innerSL ℝ (WithLp.toLp 2
        (WithLp.toLp 2 (fun t ↦ gradient (E.f t) (xz.fst t)), θ • xz.snd))) xz := by
  have hsum : HasFDerivAt (fun y : PrimalSlackVec n m ↦ ∑ t : Fin T, E.f t (y.fst t))
      (∑ t : Fin T, (innerSL ℝ (gradient (E.f t) (xz.fst t))).comp (blockSlackCLM t)) xz := by
    refine HasFDerivAt.fun_sum fun t _ ↦ ?_
    have hg : HasFDerivAt (E.f t) (innerSL ℝ (gradient (E.f t) (xz.fst t))) (xz.fst t) :=
      (((hf t).differentiable (by norm_num) (xz.fst t)).hasGradientAt.hasFDerivAt).congr_fderiv
        (by ext v; rfl)
    exact hg.comp xz (blockSlackCLM t).hasFDerivAt
  have hz : HasFDerivAt (fun y : PrimalSlackVec n m ↦ (θ / 2) * ‖y.snd‖ ^ 2)
      ((innerSL ℝ (θ • xz.snd)).comp sndSlackCLM) xz :=
    (hasFDerivAt_half_norm_sq_hilbert θ xz.snd).comp xz sndSlackCLM.hasFDerivAt
  refine (hsum.fun_add hz).congr_fderiv ?_
  ext w
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, blockSlackCLM_apply,
    sndSlackCLM_apply]
  change (∑ t : Fin T, ⟪gradient (E.f t) (xz.fst t), w.fst t⟫_ℝ) + ⟪θ • xz.snd, w.snd⟫_ℝ =
    ⟪WithLp.toLp 2 (WithLp.toLp 2 (fun t ↦ gradient (E.f t) (xz.fst t)), θ • xz.snd), w⟫_ℝ
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]; rfl

private lemma fderiv_baseEqCon_sum (E : BlockEqProblem T n r m)
    (hc : ∀ t, ContDiff ℝ 2 (E.c t)) (xz : PrimalSlackVec n m)
    (μ : BlockEqMult r) (lam : DualVec m) :
    (∑ idx : FullEqIdx T r m, (packFullMult μ lam idx) • fderiv ℝ (E.baseEqCon idx) xz) =
      -innerSL ℝ (WithLp.toLp 2
        (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam),
          lam)) := by
  have h_inl : ∀ (t : Fin T) (i : Fin (r t)),
      fderiv ℝ (E.baseEqCon (Sum.inl ⟨t, i⟩)) xz =
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).comp
          (fderiv ℝ (E.c t) (xz.fst t))).comp (blockSlackCLM t) := fun t i ↦ by
    have hcd : DifferentiableAt ℝ (E.c t) (xz.fst t) := (hc t).differentiable (by norm_num) _
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).hasFDerivAt.comp (xz.fst t)
      hcd.hasFDerivAt).comp xz (blockSlackCLM t).hasFDerivAt).fderiv
  have h_inr : ∀ j : Fin m,
      fderiv ℝ (E.baseEqCon (Sum.inr j)) xz =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp E.coupSlackCLM := fun j ↦ by
    change fderiv ℝ (fun y : PrimalSlackVec n m ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) (E.coupSlackCLM y) - E.b j) xz = _
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp E.coupSlackCLM).hasFDerivAt.sub_const
      (E.b j)).fderiv
  ext w
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, add_apply, sum_apply, smul_apply,
    smul_eq_mul, neg_apply, packFullMult, h_inl, h_inr, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, blockSlackCLM_apply, BlockEqProblem.coupSlackCLM_apply]
  change (∑ x : Fin T, ∑ x_1 : Fin (r x), -(μ x x_1) * (fderiv ℝ (E.c x) (xz.fst x) (w.fst x)) x_1)
      + (∑ x : Fin m, -(lam x) * (E.couplingMap w.fst + w.snd) x) =
    -⟪WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam),
        lam), w⟫_ℝ
  have h1 : ∑ t : Fin T, ∑ i : Fin (r t), -(μ t i) * (fderiv ℝ (E.c t) (xz.fst t) (w.fst t)) i =
      -∑ t : Fin T, ⟪cGradMul (E.c t) (xz.fst t) (μ t), w.fst t⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_cGradMul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j : Fin m, -(lam j) * (E.couplingMap w.fst + w.snd) j =
      -(∑ t : Fin T, ⟪adjointMulVec (E.A t) lam, w.fst t⟫_ℝ) - ⟪lam, w.snd⟫_ℝ := by
    have hip : ∑ j : Fin m, -(lam j) * (E.couplingMap w.fst + w.snd) j =
        -⟪lam, E.couplingMap w.fst + w.snd⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hip, inner_add_right, BlockProblem.couplingMap_apply, inner_sum]
    have hsum_adj : ∑ t : Fin T, ⟪lam, (E.A t).toEuclideanLin (w.fst t)⟫_ℝ =
        ∑ t : Fin T, ⟪adjointMulVec (E.A t) lam, w.fst t⟫_ℝ :=
      Finset.sum_congr rfl fun t _ ↦ (inner_adjointMulVec_left (E.A t) lam (w.fst t)).symm
    rw [hsum_adj]; ring
  have hrhs : ⟪WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam),
        lam), w⟫_ℝ =
      (∑ t : Fin T, ⟪cGradMul (E.c t) (xz.fst t) (μ t), w.fst t⟫_ℝ) +
        (∑ t : Fin T, ⟪adjointMulVec (E.A t) lam, w.fst t⟫_ℝ) + ⟪lam, w.snd⟫_ℝ := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply]
    have hsplit : ∑ t : Fin T,
          ⟪cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam, w.fst t⟫_ℝ =
        (∑ t : Fin T, ⟪cGradMul (E.c t) (xz.fst t) (μ t), w.fst t⟫_ℝ) +
          (∑ t : Fin T, ⟪adjointMulVec (E.A t) lam, w.fst t⟫_ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ inner_add_left _ _ _
    exact congr_arg (· + ⟪lam, w.snd⟫_ℝ) hsplit
  rw [h1, h2, hrhs]; ring

/-- Equivalence between `IsKKTPoint` of `E.perturbedNLP θ p d` at `packFullMult μ lam` and the
explicit primal-dual KKT equations of $S(p, d)$ (`local_convergence.tex:69-79`). -/
theorem BlockEqProblem.perturbedNLP_isKKTPoint_iff (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) (θ : ℝ)
    (p : DualVec m) (d : DualPerturbVec n m) (xz : PrimalSlackVec n m)
    (μ : BlockEqMult r) (lam : DualVec m) :
    (E.perturbedNLP θ p d).IsKKTPoint xz (packFullMult μ lam) isEmptyElim ↔
      (∀ t, xz.fst t ∈ E.X t) ∧
      E.couplingMap xz.fst + xz.snd = E.b + p ∧
      (∀ t, gradient (E.f t) (xz.fst t) + cGradMul (E.c t) (xz.fst t) (μ t) +
        adjointMulVec (E.A t) lam - d.fst t = 0) ∧
      θ • xz.snd + lam - d.snd = 0 := by
  rw [NonlinearProgram.isKKTPoint_iff, E.perturbedNLP_isFeasible_iff hEq]
  have hd_obj : fderiv ℝ (E.perturbedNLP θ p d).obj xz =
      innerSL ℝ (WithLp.toLp 2
        (WithLp.toLp 2 (fun t ↦ gradient (E.f t) (xz.fst t) - d.fst t),
          θ • xz.snd - d.snd)) := by
    have hbase := hasFDerivAt_basePenalizedObj E hf θ xz
    have htilt : HasFDerivAt (fun y : PrimalSlackVec n m ↦ ⟪d, y⟫_ℝ) (innerSL ℝ d) xz :=
      (innerSL ℝ d).hasFDerivAt
    refine ((hbase.fun_sub htilt).congr_fderiv ?_).fderiv
    ext w
    change ⟪WithLp.toLp 2 (WithLp.toLp 2 (fun t ↦ gradient (E.f t) (xz.fst t)), θ • xz.snd),
        w⟫_ℝ - ⟪d, w⟫_ℝ = _
    rw [← inner_sub_left]; congr 1
  have hd_con : (∑ idx : FullEqIdx T r m,
        (packFullMult μ lam idx) • fderiv ℝ ((E.perturbedNLP θ p d).eqCon idx) xz) =
      (∑ idx : FullEqIdx T r m, (packFullMult μ lam idx) • fderiv ℝ (E.baseEqCon idx) xz) := by
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    congr 1
    have hcd := ((E.contDiff_basePenalizedObj_and_eqCon hf hEq.2 θ).2 idx).differentiable
      (by norm_num) xz
    exact (hcd.hasFDerivAt.sub_const (packPrimalPerturb p idx)).fderiv
  rw [hd_obj, hd_con, fderiv_baseEqCon_sum E hEq.2 xz μ lam, sub_neg_eq_add, ← map_add]
  let gradVec : PrimalSlackVec n m :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ gradient (E.f t) (xz.fst t) - d.fst t), θ • xz.snd - d.snd) +
    WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam), lam)
  have hinj : innerSL ℝ gradVec = 0 ↔ gradVec = 0 := by
    simpa [map_zero] using (innerSL_inj (𝕜 := ℝ) (x := gradVec) (y := (0 : PrimalSlackVec n m)))
  simp only [Fintype.sum_empty, sub_zero]
  constructor
  · rintro ⟨⟨hx, hcoup⟩, _, _, hstat⟩
    have hg0 : gradVec = 0 := hinj.1 hstat
    refine ⟨hx, hcoup, fun t ↦ ?_, ?_⟩
    · have ht : (gradient (E.f t) (xz.fst t) - d.fst t) +
          (cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam) = 0 :=
        congr_arg (fun q : BlockVec n ↦ q t) (congr_arg WithLp.fst hg0)
      abel_nf at ht ⊢; exact ht
    · have hz : (θ • xz.snd - d.snd) + lam = 0 := congr_arg WithLp.snd hg0
      abel_nf at hz ⊢; exact hz
  · rintro ⟨hx, hcoup, hstat_x, hstat_z⟩
    refine ⟨⟨hx, hcoup⟩, isEmptyElim, isEmptyElim, hinj.2 ?_⟩
    refine primalSlackVec_ext ?_ ?_
    · ext t i
      have ht : (gradient (E.f t) (xz.fst t) - d.fst t) +
          (cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam) = 0 := by
        calc (gradient (E.f t) (xz.fst t) - d.fst t) +
              (cGradMul (E.c t) (xz.fst t) (μ t) + adjointMulVec (E.A t) lam)
            = gradient (E.f t) (xz.fst t) + cGradMul (E.c t) (xz.fst t) (μ t) +
                adjointMulVec (E.A t) lam - d.fst t := by abel
          _ = 0 := hstat_x t
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin (n t)) ↦ v i) ht
    · calc (θ • xz.snd - d.snd) + lam
          = θ • xz.snd + lam - d.snd := by abel
        _ = 0 := hstat_z

/-- Surjectivity of each block Jacobian $\mathrm{D} c_t(x_t^*)$ (in particular Assumption (A6))
implies `HasLICQ` of $S(0, 0)$ at $(x^*, z^*)$. -/
theorem BlockEqProblem.perturbedNLP_zero_hasLICQ (E : BlockEqProblem T n r m)
    (hEq : E.HasEqualityConstraints) (θ : ℝ) {xStar : BlockVec n} (zStar : DualVec m)
    (hsurj_c : ∀ t, Function.Surjective (fderiv ℝ (E.c t) (xStar t))) :
    (E.perturbedNLP θ 0 0).HasLICQ (WithLp.toLp 2 (xStar, zStar)) := by
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro ν _ _ hsum
  simp only [Fintype.sum_empty, add_zero] at hsum
  have hd_con : (∑ idx : FullEqIdx T r m, ν idx • fderiv ℝ ((E.perturbedNLP θ 0 0).eqCon idx)
        xzStar) =
      (∑ idx : FullEqIdx T r m,
        (packFullMult (unpackMultMu ν) (unpackMultLam ν) idx) •
          fderiv ℝ (E.baseEqCon idx) xzStar) := by
    rw [pack_unpackFullMult]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    congr 1
    ext y; simp only [BlockEqProblem.perturbedNLP, packPrimalPerturb_zero, sub_zero]
  rw [hd_con, fderiv_baseEqCon_sum E hEq.2 xzStar] at hsum
  have hzero_vec : WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xStar t) (unpackMultMu ν t) +
        adjointMulVec (E.A t) (unpackMultLam ν)), unpackMultLam ν) = 0 := by
    have h0 : innerSL ℝ (WithLp.toLp 2
        (WithLp.toLp 2 (fun t ↦ cGradMul (E.c t) (xStar t) (unpackMultMu ν t) +
          adjointMulVec (E.A t) (unpackMultLam ν)), unpackMultLam ν)) = 0 :=
      neg_eq_zero.1 hsum
    exact (innerSL_inj (𝕜 := ℝ)).1 (h0.trans (map_zero (innerSL ℝ)).symm)
  have hlam0 : unpackMultLam ν = 0 := congr_arg WithLp.snd hzero_vec
  have hmu0 : unpackMultMu ν = 0 := by
    ext t i
    have ht := congr_arg (fun q : BlockVec n ↦ q t) (congr_arg WithLp.fst hzero_vec)
    simp only [hlam0, map_zero, add_zero] at ht
    change cGradMul (E.c t) (xStar t) (unpackMultMu ν t) = 0 at ht
    have hall : ∀ u : EuclideanSpace ℝ (Fin (r t)), ⟪unpackMultMu ν t, u⟫_ℝ = 0 := fun u ↦ by
      obtain ⟨w, rfl⟩ := hsurj_c t u
      rw [← inner_cGradMul_left, ht, inner_zero_left]
    have hself := hall (unpackMultMu ν t)
    rw [real_inner_self_eq_norm_sq] at hself
    have hn0 : unpackMultMu ν t = 0 :=
      norm_eq_zero.1 (by nlinarith [norm_nonneg (unpackMultMu ν t)])
    simp [hn0]
  refine ⟨?_, funext isEmptyElim⟩
  rw [← pack_unpackFullMult ν, hmu0, hlam0]
  ext idx; rcases idx with ⟨t, i⟩ | j <;> simp [packFullMult]

/-- Under Assumptions (A2), (A5), and (A6), there exist unique KKT multipliers $(\mu^*, \lambda^*)$
for problem (2) at $(x^*, z^*)$. -/
theorem BlockEqProblem.existsUnique_penalized_kkt_of_hasPenalizedLICQ (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} (hA6 : E.HasPenalizedLICQ θ xStar zStar) :
    ∃! p : BlockEqMult r × DualVec m,
      (∀ t, gradient (E.f t) (xStar t) + cGradMul (E.c t) (xStar t) (p.1 t) +
        adjointMulVec (E.A t) p.2 = 0) ∧
      θ • zStar + p.2 = 0 := by
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  have hlicq := E.perturbedNLP_zero_hasLICQ hEq θ zStar
    (E.surjective_fderiv_c_of_surjective_constraintJacobian hA6.2.2.2)
  have hfeas : (E.perturbedNLP θ 0 0).IsFeasible xzStar :=
    (E.perturbedNLP_isFeasible_iff hEq θ 0 0 xzStar).2 ⟨hA6.1, by rw [add_zero]; exact hA6.2.1⟩
  have hmin :
      IsLocalMinOn (E.perturbedNLP θ 0 0).obj (E.perturbedNLP θ 0 0).feasibleSet xzStar := by
    have hset : (E.perturbedNLP θ 0 0).feasibleSet =
        {xz : PrimalSlackVec n m | (∀ t, xz.fst t ∈ E.X t) ∧
          E.couplingMap xz.fst + xz.snd = E.b} := by
      ext xz
      rw [NonlinearProgram.mem_feasibleSet_iff, E.perturbedNLP_isFeasible_iff hEq, add_zero]
      rfl
    have hobj : (E.perturbedNLP θ 0 0).obj =
        fun xz : PrimalSlackVec n m ↦ (∑ t, E.f t (xz.fst t)) + (θ / 2) * ‖xz.snd‖ ^ 2 := by
      ext xz; simp [BlockEqProblem.perturbedNLP, BlockEqProblem.basePenalizedObj_apply]
    rw [hset, hobj]; exact hA6.2.2.1
  have hcd := E.contDiff_basePenalizedObj_and_eqCon hf hEq.2 θ
  have hO_cd : ContDiffAt ℝ 1 (E.perturbedNLP θ 0 0).obj xzStar := by
    have hobj : (E.perturbedNLP θ 0 0).obj = E.basePenalizedObj θ := by
      ext xz; simp [BlockEqProblem.perturbedNLP]
    rw [hobj]; exact (hcd.1.contDiffAt).of_le one_le_two
  have hE_cd : ∀ idx, ContDiffAt ℝ 1 ((E.perturbedNLP θ 0 0).eqCon idx) xzStar := fun idx ↦ by
    have heq : (E.perturbedNLP θ 0 0).eqCon idx = E.baseEqCon idx := by
      ext xz; simp only [BlockEqProblem.perturbedNLP, packPrimalPerturb_zero, sub_zero]
    rw [heq]; exact ((hcd.2 idx).contDiffAt).of_le one_le_two
  obtain ⟨⟨ν, lam_empty⟩, hkk, huniq⟩ :=
    (E.perturbedNLP θ 0 0).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hfeas hmin (hO_cd.differentiableAt one_ne_zero) hE_cd isEmptyElim hlicq
  have hle_eq : lam_empty = isEmptyElim := funext isEmptyElim
  rw [hle_eq, ← pack_unpackFullMult ν, E.perturbedNLP_isKKTPoint_iff hf hEq] at hkk
  refine ⟨(unpackMultMu ν, unpackMultLam ν), ⟨fun t ↦ by
      have ht := hkk.2.2.1 t
      change _ - 0 = 0 at ht
      rwa [sub_zero] at ht,
    by
      have hz := hkk.2.2.2
      change _ - 0 = 0 at hz
      rwa [sub_zero] at hz⟩, ?_⟩
  rintro ⟨μ', lam'⟩ ⟨hx', hz'⟩
  have hkk' : (E.perturbedNLP θ 0 0).IsKKTPoint xzStar (packFullMult μ' lam') isEmptyElim :=
    (E.perturbedNLP_isKKTPoint_iff hf hEq θ 0 0 xzStar μ' lam').2
      ⟨hA6.1, by rw [add_zero]; exact hA6.2.1,
        fun t ↦ by change _ - 0 = 0; rw [sub_zero]; exact hx' t,
        by change _ - 0 = 0; rw [sub_zero]; exact hz'⟩
  have heq_pair := huniq (packFullMult μ' lam', isEmptyElim) hkk'
  have hν_eq : packFullMult μ' lam' = ν := congr_arg Prod.fst heq_pair
  rw [← hν_eq]
  simp

/-- Assumption (A7) (`HasPenalizedSSOSC`) implies `NonlinearProgram.HasSSOSC` of $S(0, 0)$ at
$(x^*, z^*)$ with multiplier `packFullMult muStar lamStar`. -/
theorem BlockEqProblem.perturbedNLP_zero_hasSSOSC (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) :
    (E.perturbedNLP θ 0 0).HasSSOSC (WithLp.toLp 2 (xStar, zStar))
      (packFullMult muStar lamStar) isEmptyElim := by
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  intro w hw_ker hw_ne
  rw [NonlinearProgram.mem_activeKernel_iff] at hw_ker
  have hwc : ∀ t, fderiv ℝ (E.c t) (xStar t) (w.fst t) = 0 := fun t ↦ by
    ext i
    have hi := hw_ker.1 (Sum.inl ⟨t, i⟩)
    have hcd : DifferentiableAt ℝ (E.c t) (xStar t) := (hEq.2 t).differentiable (by norm_num) _
    have hfd : fderiv ℝ ((E.perturbedNLP θ 0 0).eqCon (Sum.inl ⟨t, i⟩)) xzStar =
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).comp
          (fderiv ℝ (E.c t) (xStar t))).comp (blockSlackCLM t) := by
      change fderiv ℝ (fun y : PrimalSlackVec n m ↦ E.c t (y.fst t) i - 0) xzStar = _
      simp only [sub_zero]
      exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).hasFDerivAt.comp (xStar t)
        hcd.hasFDerivAt).comp xzStar (blockSlackCLM t).hasFDerivAt).fderiv
    rw [hfd] at hi
    simpa using hi
  have hwcoup : E.couplingMap w.fst + w.snd = 0 := by
    ext j
    have hj := hw_ker.1 (Sum.inr j)
    have hfd : fderiv ℝ ((E.perturbedNLP θ 0 0).eqCon (Sum.inr j)) xzStar =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp E.coupSlackCLM := by
      change fderiv ℝ (fun y : PrimalSlackVec n m ↦
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j) (E.coupSlackCLM y) - E.b j - 0) xzStar = _
      simp only [sub_zero]
      exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp
        E.coupSlackCLM).hasFDerivAt.sub_const (E.b j)).fderiv
    rw [hfd] at hj
    simpa using hj
  have hw_or : w.fst ≠ 0 ∨ w.snd ≠ 0 := by
    by_contra h0; push Not at h0
    apply hw_ne; exact primalSlackVec_ext h0.1 h0.2
  have hpos := hA7.2.2 w.fst w.snd hwc hwcoup hw_or
  -- Identify `lagrangianSecondDeriv` with `D^2_{xx} fullLagrangian + θ ‖w_z‖^2`
  have hlag_eq : (fun xz : PrimalSlackVec n m ↦
        (E.perturbedNLP θ 0 0).lagrangian xz (packFullMult muStar lamStar) isEmptyElim) =
      fun xz : PrimalSlackVec n m ↦
        E.fullLagrangian xz.fst muStar lamStar + (θ / 2) * ‖xz.snd‖ ^ 2 + ⟪lamStar, xz.snd⟫_ℝ := by
    ext xz; exact E.perturbedNLP_zero_lagrangian_eq θ xz muStar lamStar
  rw [NonlinearProgram.lagrangianSecondDeriv_def, hlag_eq]
  have hfull_cd : ContDiff ℝ 2 (fun x : BlockVec n ↦ E.fullLagrangian x muStar lamStar) := by
    have hsum : ContDiff ℝ 2 (fun x : BlockVec n ↦
        ∑ t : Fin T, (E.f t (x t) + ⟪muStar t, E.c t (x t)⟫_ℝ)) := by
      suffices ∀ s : Finset (Fin T), ContDiff ℝ 2 (fun x : BlockVec n ↦
          ∑ t ∈ s, (E.f t (x t) + ⟪muStar t, E.c t (x t)⟫_ℝ)) from this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert t s hts ih =>
          simp only [Finset.sum_insert hts]
          let pr_t := PiLp.proj (𝕜 := ℝ) 2 (fun u : Fin T ↦ EuclideanSpace ℝ (Fin (n u))) t
          have hft : ContDiff ℝ 2 (fun x : BlockVec n ↦ E.f t (x t)) := (hf t).comp pr_t.contDiff
          have hct : ContDiff ℝ 2 (fun x : BlockVec n ↦ ⟪muStar t, E.c t (x t)⟫_ℝ) :=
            (innerSL ℝ (muStar t)).contDiff.comp ((hEq.2 t).comp pr_t.contDiff)
          exact (hft.add hct).add ih
    exact hsum.add ((innerSL ℝ lamStar).contDiff.comp (E.couplingMap.contDiff.sub contDiff_const))
  have h1_d : (fderiv ℝ (fun y : PrimalSlackVec n m ↦
        E.fullLagrangian y.fst muStar lamStar + (θ / 2) * ‖y.snd‖ ^ 2 + ⟪lamStar, y.snd⟫_ℝ)) =
      fun xz : PrimalSlackVec n m ↦
        (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar) xz.fst).comp fstSlackCLM +
          (innerSL ℝ (θ • xz.snd)).comp sndSlackCLM +
          (innerSL ℝ lamStar).comp sndSlackCLM := by
    ext xz u
    have ha : HasFDerivAt (fun y : PrimalSlackVec n m ↦ E.fullLagrangian y.fst muStar lamStar)
        ((fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar) xz.fst).comp fstSlackCLM) xz :=
      ((hfull_cd.differentiable (by norm_num) xz.fst).hasFDerivAt).comp xz fstSlackCLM.hasFDerivAt
    have hb : HasFDerivAt (fun y : PrimalSlackVec n m ↦ (θ / 2) * ‖y.snd‖ ^ 2)
        ((innerSL ℝ (θ • xz.snd)).comp sndSlackCLM) xz :=
      (hasFDerivAt_half_norm_sq_hilbert θ xz.snd).comp xz sndSlackCLM.hasFDerivAt
    have hc_lin : HasFDerivAt (fun y : PrimalSlackVec n m ↦ ⟪lamStar, y.snd⟫_ℝ)
        ((innerSL ℝ lamStar).comp sndSlackCLM) xz :=
      ((innerSL ℝ lamStar).comp sndSlackCLM).hasFDerivAt
    rw [((ha.fun_add hb).fun_add hc_lin).fderiv]
  rw [h1_d]
  dsimp only
  let compCLM : StrongDual ℝ (BlockVec n) →L[ℝ] StrongDual ℝ (PrimalSlackVec n m) :=
    ContinuousLinearMap.compL ℝ (PrimalSlackVec n m) (BlockVec n) ℝ |>.flip fstSlackCLM
  have h2a : HasFDerivAt (fun xz : PrimalSlackVec n m ↦
        (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar) xz.fst).comp fstSlackCLM)
      (compCLM.comp ((fderiv ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar).comp
        fstSlackCLM)) xzStar := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ E.fullLagrangian x muStar lamStar)) xStar :=
      (hfull_cd.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    exact compCLM.hasFDerivAt.comp xzStar (hd2.hasFDerivAt.comp xzStar fstSlackCLM.hasFDerivAt)
  let zCLM : PrimalSlackVec n m →L[ℝ] StrongDual ℝ (PrimalSlackVec n m) :=
    ((ContinuousLinearMap.compL ℝ (PrimalSlackVec n m) (DualVec m) ℝ).flip sndSlackCLM).comp
      ((innerSL ℝ).comp (θ • sndSlackCLM))
  have h2b : HasFDerivAt (fun xz : PrimalSlackVec n m ↦ (innerSL ℝ (θ • xz.snd)).comp sndSlackCLM)
      zCLM xzStar := zCLM.hasFDerivAt
  have h2c : HasFDerivAt
      (fun _ : PrimalSlackVec n m ↦ (innerSL ℝ lamStar).comp (sndSlackCLM (n := n)))
      (0 : PrimalSlackVec n m →L[ℝ] StrongDual ℝ (PrimalSlackVec n m)) xzStar :=
    hasFDerivAt_const _ xzStar
  have h2_eq := (((h2a.fun_add h2b).fun_add h2c).congr_fderiv (add_zero _)).fderiv
  rw [h2_eq]
  simp only [add_apply, ContinuousLinearMap.comp_apply, fstSlackCLM_apply, compCLM, zCLM,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    smul_apply, sndSlackCLM_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  exact hpos

/-- Joint $C^2$ smoothness of the uncurried objective and equality constraints of $S(p, d)$. -/
theorem BlockEqProblem.contDiff_perturbedNLP (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hc : ∀ t, ContDiff ℝ 2 (E.c t)) (θ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry
      (fun pd : PerturbParamVec n m ↦ fun xz : PrimalSlackVec n m ↦
        (E.perturbedNLP θ pd.fst pd.snd).obj xz)) ∧
    ∀ idx, ContDiff ℝ 2 (Function.uncurry
      (fun pd : PerturbParamVec n m ↦ fun xz : PrimalSlackVec n m ↦
        (E.perturbedNLP θ pd.fst pd.snd).eqCon idx xz)) := by
  have hbase_cd := E.contDiff_basePenalizedObj_and_eqCon hf hc θ
  let pdSndCLM : PerturbParamVec n m →L[ℝ] DualPerturbVec n m :=
    (ContinuousLinearMap.snd ℝ (DualVec m) (DualPerturbVec n m)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (DualVec m) (DualPerturbVec n m)).toContinuousLinearMap
  let pdFstCLM : PerturbParamVec n m →L[ℝ] DualVec m :=
    (ContinuousLinearMap.fst ℝ (DualVec m) (DualPerturbVec n m)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (DualVec m) (DualPerturbVec n m)).toContinuousLinearMap
  refine ⟨?_, fun idx ↦ ?_⟩
  · have h1 : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
        E.basePenalizedObj θ q.2) := hbase_cd.1.comp contDiff_snd
    have h2 : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
        ⟪pdSndCLM q.1, q.2⟫_ℝ) := by
      have hexp : (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦ ⟪pdSndCLM q.1, q.2⟫_ℝ) =
          fun q ↦ (∑ t : Fin T, ⟪(pdSndCLM q.1).fst t, q.2.fst t⟫_ℝ) +
            ⟪(pdSndCLM q.1).snd, q.2.snd⟫_ℝ := by
        ext q; rw [WithLp.prod_inner_apply, PiLp.inner_apply]; rfl
      rw [hexp]
      have hsum_t : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
          ∑ t : Fin T, ⟪(pdSndCLM q.1).fst t, q.2.fst t⟫_ℝ) := by
        suffices ∀ s : Finset (Fin T),
            ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
              ∑ t ∈ s, ⟪(pdSndCLM q.1).fst t, q.2.fst t⟫_ℝ) from this Finset.univ
        intro s; induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | insert t s hts ih =>
            simp only [Finset.sum_insert hts]
            have hl : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
                (pdSndCLM q.1).fst t) :=
              ((blockSlackCLM t).comp pdSndCLM).contDiff.comp contDiff_fst
            have hr : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
                q.2.fst t) := (blockSlackCLM t).contDiff.comp contDiff_snd
            exact (((isBoundedBilinearMap_inner (𝕜 := ℝ)
              (E := EuclideanSpace ℝ (Fin (n t)))).contDiff).comp (hl.prodMk hr)).add ih
      have hz_t : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
          ⟪(pdSndCLM q.1).snd, q.2.snd⟫_ℝ) :=
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := DualVec m)).contDiff).comp
          (((sndSlackCLM.comp pdSndCLM).contDiff.comp contDiff_fst).prodMk
            (sndSlackCLM.contDiff.comp contDiff_snd))
      exact hsum_t.add hz_t
    exact h1.sub h2
  · have h1 : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
        E.baseEqCon idx q.2) := (hbase_cd.2 idx).comp contDiff_snd
    have h2 : ContDiff ℝ 2 (fun q : PerturbParamVec n m × PrimalSlackVec n m ↦
        packPrimalPerturb (pdFstCLM q.1) idx) := by
      rcases idx with _ | j
      · simpa [packPrimalPerturb] using contDiff_const
      · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) j).comp
          pdFstCLM).contDiff.comp contDiff_fst
    exact h1.sub h2

/-- **Lemma 5: Parametric sensitivity of $S(p, d)$** (`\label{lemma:nlp_sensitivity}`,
`local_convergence.tex:25-43`): under Assumptions (A2) and (A5)–(A7), there exist $\varepsilon_1,
\varepsilon_2, r_{\mathrm{opt}} > 0$ and $C^1$ maps $\hat x, \hat z, \hat\mu, \hat\lambda$ on
$B_{\varepsilon_1}(0)$ sending $(0, 0)$ to $(x^*, z^*, \mu^*, \lambda^*)$, satisfying KKT, LICQ,
SSOSC, and strict local optimality on $B_{r_{\mathrm{opt}}}((x^*, z^*))$ for $S(p, d)$, with local
KKT uniqueness in $B_{\varepsilon_2}((x^*, z^*, \mu^*, \lambda^*))$. -/
theorem BlockEqProblem.exists_perturbed_nlp_sensitivity (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints) {θ : ℝ}
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    (hA6 : E.HasPenalizedLICQ θ xStar zStar)
    (hA7 : E.HasPenalizedSSOSC θ xStar zStar muStar lamStar) :
    ∃ (ε₁ ε₂ r_opt : ℝ), 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < r_opt ∧
      ∃ (xHat : PerturbParamVec n m → BlockVec n)
        (zHat : PerturbParamVec n m → DualVec m)
        (muHat : PerturbParamVec n m → BlockEqMult r)
        (lamHat : PerturbParamVec n m → DualVec m),
        ContDiffOn ℝ 1 xHat (Metric.ball 0 ε₁) ∧
        ContDiffOn ℝ 1 zHat (Metric.ball 0 ε₁) ∧
        ContDiffOn ℝ 1 muHat (Metric.ball 0 ε₁) ∧
        ContDiffOn ℝ 1 lamHat (Metric.ball 0 ε₁) ∧
        xHat 0 = xStar ∧ zHat 0 = zStar ∧ muHat 0 = muStar ∧ lamHat 0 = lamStar ∧
        (∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁,
          let xz := WithLp.toLp 2 (xHat pd, zHat pd)
          xz ∈ Metric.ball (WithLp.toLp 2 (xStar, zStar)) r_opt ∧
          (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint xz
            (packFullMult (muHat pd) (lamHat pd)) isEmptyElim ∧
          (E.perturbedNLP θ pd.fst pd.snd).HasLICQ xz ∧
          (E.perturbedNLP θ pd.fst pd.snd).HasSSOSC xz
            (packFullMult (muHat pd) (lamHat pd)) isEmptyElim ∧
          (∀ y ∈ Metric.ball (WithLp.toLp 2 (xStar, zStar)) r_opt,
            (E.perturbedNLP θ pd.fst pd.snd).IsFeasible y →
              (E.perturbedNLP θ pd.fst pd.snd).obj xz ≤
                (E.perturbedNLP θ pd.fst pd.snd).obj y) ∧
          IsStrictLocalMinOn (E.perturbedNLP θ pd.fst pd.snd).obj
            (E.perturbedNLP θ pd.fst pd.snd).feasibleSet xz) ∧
        (∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁,
          ∀ (xBar : BlockVec n) (zBar : DualVec m) (muBar : BlockEqMult r) (lamBar : DualVec m),
            (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint (WithLp.toLp 2 (xBar, zBar))
              (packFullMult muBar lamBar) isEmptyElim →
            ‖xBar - xStar‖ < ε₂ → ‖zBar - zStar‖ < ε₂ →
            ‖muBar - muStar‖ < ε₂ → ‖lamBar - lamStar‖ < ε₂ →
            xBar = xHat pd ∧ zBar = zHat pd ∧ muBar = muHat pd ∧ lamBar = lamHat pd) := by
  let xzStar : PrimalSlackVec n m := WithLp.toLp 2 (xStar, zStar)
  let νStar : FullEqIdx T r m → ℝ := packFullMult muStar lamStar
  let objP : PerturbParamVec n m → PrimalSlackVec n m → ℝ :=
    fun pd xz ↦ (E.perturbedNLP θ pd.fst pd.snd).obj xz
  let eqP : PerturbParamVec n m → FullEqIdx T r m → PrimalSlackVec n m → ℝ :=
    fun pd idx xz ↦ (E.perturbedNLP θ pd.fst pd.snd).eqCon idx xz
  obtain ⟨hObj_cd, hEq_cd⟩ := E.contDiff_perturbedNLP hf hEq.2 θ
  have hkkt₀ : (E.perturbedNLP θ 0 0).IsKKTPoint xzStar νStar isEmptyElim :=
    (E.perturbedNLP_isKKTPoint_iff hf hEq θ 0 0 xzStar muStar lamStar).2
      ⟨hA6.1, by rw [add_zero]; exact hA6.2.1,
        fun t ↦ by change _ - 0 = 0; rw [sub_zero]; exact hA7.1 t,
        by change _ - 0 = 0; rw [sub_zero]; exact hA7.2.1⟩
  have hlicq₀ : (E.perturbedNLP θ 0 0).HasLICQ xzStar :=
    E.perturbedNLP_zero_hasLICQ hEq θ zStar
      (E.surjective_fderiv_c_of_surjective_constraintJacobian hA6.2.2.2)
  have hssosc₀ : (E.perturbedNLP θ 0 0).HasSSOSC xzStar νStar isEmptyElim :=
    E.perturbedNLP_zero_hasSSOSC hf hEq hA7
  obtain ⟨ε₁, hε₁, ε₂_raw, hε₂_raw, r_opt, hr_opt, xzHat, νHat, hcd_xz, hcd_ν,
      hxz0, hν0, hprops, huniq⟩ :=
    Optimization.exists_parametric_contDiff_localMinOn_of_licq_ssosc
      objP eqP 0 xzStar νStar hObj_cd.contDiffAt (fun idx ↦ (hEq_cd idx).contDiffAt)
      hkkt₀ hlicq₀ hssosc₀
  let unpackMuCLM : (FullEqIdx T r m → ℝ) →L[ℝ] BlockEqMult r :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (r t)))).symm
      |>.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun t ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (r t) ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦
            -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullEqIdx T r m ↦ ℝ)
              (Sum.inl ⟨t, i⟩))))
  let unpackLamCLM : (FullEqIdx T r m → ℝ) →L[ℝ] DualVec m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullEqIdx T r m ↦ ℝ) (Sum.inr j)))
  have hunpackMu_eq : ∀ ν, unpackMuCLM ν = unpackMultMu ν := fun ν ↦ by
    ext t i; simp [unpackMuCLM, unpackMultMu]
  have hunpackLam_eq : ∀ ν, unpackLamCLM ν = unpackMultLam ν := fun ν ↦ by
    ext j; simp [unpackLamCLM, unpackMultLam]
  let xHat : PerturbParamVec n m → BlockVec n := fun pd ↦ fstSlackCLM (xzHat pd)
  let zHat : PerturbParamVec n m → DualVec m := fun pd ↦ sndSlackCLM (xzHat pd)
  let muHat : PerturbParamVec n m → BlockEqMult r := fun pd ↦ unpackMuCLM (νHat pd)
  let lamHat : PerturbParamVec n m → DualVec m := fun pd ↦ unpackLamCLM (νHat pd)
  let ε₂ : ℝ := ε₂_raw / 2
  have hε₂ : 0 < ε₂ := half_pos hε₂_raw
  refine ⟨ε₁, ε₂, r_opt, hε₁, hε₂, hr_opt, xHat, zHat, muHat, lamHat,
    fstSlackCLM.contDiff.comp_contDiffOn hcd_xz,
    sndSlackCLM.contDiff.comp_contDiffOn hcd_xz,
    unpackMuCLM.contDiff.comp_contDiffOn hcd_ν,
    unpackLamCLM.contDiff.comp_contDiffOn hcd_ν,
    by simp [xHat, hxz0, xzStar], by simp [zHat, hxz0, xzStar],
    by
      rw [show muHat 0 = unpackMuCLM (νHat 0) from rfl, hν0, hunpackMu_eq]
      exact (unpack_packFullMult _ _).1,
    by
      rw [show lamHat 0 = unpackLamCLM (νHat 0) from rfl, hν0, hunpackLam_eq]
      exact (unpack_packFullMult _ _).2,
    fun pd hpd ↦ ?_, fun pd hpd xBar zBar muBar lamBar hkkt_b hxb hzb hmub hlamb ↦ ?_⟩
  · have hxz_eta : WithLp.toLp 2 (xHat pd, zHat pd) = xzHat pd := rfl
    have hν_eta : packFullMult (muHat pd) (lamHat pd) = νHat pd := by
      change packFullMult (unpackMuCLM (νHat pd)) (unpackLamCLM (νHat pd)) = νHat pd
      rw [hunpackMu_eq, hunpackLam_eq, pack_unpackFullMult]
    rw [hxz_eta, hν_eta]
    obtain ⟨hb_opt, hkkt_p, hlicq_p, hssosc_p, hmin_p, hstrict_p⟩ := hprops pd hpd
    refine ⟨hb_opt, hkkt_p, hlicq_p, hssosc_p, hmin_p,
      ⟨(NonlinearProgram.mem_feasibleSet_iff _).2 hkkt_p.1, ?_⟩⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hb_opt] with y hy hyf hyne
    exact hstrict_p y hy ((NonlinearProgram.mem_feasibleSet_iff _).1 hyf) hyne
  · dsimp only [ε₂] at hxb hzb hmub hlamb hε₂
    have hdist_xz : dist (WithLp.toLp 2 (xBar, zBar)) xzStar < ε₂_raw := by
      rw [dist_eq_norm]
      have hnsq : ‖WithLp.toLp 2 (xBar, zBar) - xzStar‖ ^ 2 =
          ‖xBar - xStar‖ ^ 2 + ‖zBar - zStar‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      have hsq_lt : ‖WithLp.toLp 2 (xBar, zBar) - xzStar‖ ^ 2 < ε₂_raw ^ 2 := by
        rw [hnsq]
        have hx2 : ‖xBar - xStar‖ ^ 2 ≤ (ε₂_raw / 2) ^ 2 := by
          have := mul_self_le_mul_self (norm_nonneg _) hxb.le; nlinarith
        have hz2 : ‖zBar - zStar‖ ^ 2 ≤ (ε₂_raw / 2) ^ 2 := by
          have := mul_self_le_mul_self (norm_nonneg _) hzb.le; nlinarith
        nlinarith [sq_pos_of_pos hε₂_raw]
      nlinarith [norm_nonneg (WithLp.toLp 2 (xBar, zBar) - xzStar)]
    have hdist_ν : dist (packFullMult muBar lamBar) νStar < ε₂_raw := by
      rw [dist_eq_norm]
      have hle : ‖packFullMult muBar lamBar - νStar‖ ≤ ε₂_raw / 2 := by
        refine (pi_norm_le_iff_of_nonneg hε₂.le).2 fun idx ↦ ?_
        rcases idx with ⟨t, i⟩ | j
        · simp only [Pi.sub_apply, packFullMult, νStar, neg_sub_neg]
          rw [norm_sub_rev]
          calc ‖muBar t i - muStar t i‖
              ≤ ‖muBar t - muStar t‖ := PiLp.norm_apply_le (muBar t - muStar t) i
            _ ≤ ‖muBar - muStar‖ := PiLp.norm_apply_le (muBar - muStar) t
            _ ≤ ε₂_raw / 2 := hmub.le
        · simp only [Pi.sub_apply, packFullMult, νStar, neg_sub_neg]
          rw [norm_sub_rev]
          exact (PiLp.norm_apply_le (lamBar - lamStar) j).trans hlamb.le
      linarith [half_lt_self hε₂_raw]
    have hdist_prod : dist (WithLp.toLp 2 (xBar, zBar), packFullMult muBar lamBar)
        (xzStar, νStar) < ε₂_raw := by
      rw [Prod.dist_eq]; exact max_lt hdist_xz hdist_ν
    obtain ⟨hxz_eq, hν_eq⟩ := huniq pd hpd (WithLp.toLp 2 (xBar, zBar))
      (packFullMult muBar lamBar) hkkt_b hdist_prod
    have hmu_eq : muBar = muHat pd := by
      have h := congr_arg unpackMuCLM hν_eq
      rw [hunpackMu_eq, (unpack_packFullMult muBar lamBar).1] at h; exact h
    have hlam_eq : lamBar = lamHat pd := by
      have h := congr_arg unpackLamCLM hν_eq
      rw [hunpackLam_eq, (unpack_packFullMult muBar lamBar).2] at h; exact h
    exact ⟨congr_arg fstSlackCLM hxz_eq, congr_arg sndSlackCLM hxz_eq, hmu_eq, hlam_eq⟩

/-- Under Assumptions (A2), (A5), and (A8), for every $k \ge 1$ and $t \in [T]$ there exists a
unique optimal Lagrange multiplier $\mu_t^k$ for the $x_t$-subproblem (4a) satisfying the KKT
stationarity equation (`local_convergence.tex:4, 60-66`). -/
theorem BlockEqProblem.existsUnique_subproblem_mult (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints)
    {ρ θ τ_x τ_z : ℝ} {seq : ℕ → BlockIterate T n m}
    (hseq : E.IsJacobiSeq ρ θ τ_x τ_z seq) (hA8 : E.HasSubproblemLICQ seq)
    {k : ℕ} (hk : 1 ≤ k) (t : Fin T) :
    ∃! μ_t : EuclideanSpace ℝ (Fin (r t)),
      gradient (E.f t) ((seq k).x t) + cGradMul (E.c t) ((seq k).x t) μ_t +
        adjointMulVec (E.A t) (seq k).lam -
        E.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k) = 0 := by
  rcases k with _ | j
  · omega
  let x_tk := (seq (j + 1)).x t
  let subObj : EuclideanSpace ℝ (Fin (n t)) → ℝ := fun y ↦
    E.blockAugLag ρ t (seq j).x (seq j).z (seq j).lam y +
      (τ_x / 2) * ‖(E.A t).toEuclideanLin (y - (seq j).x t)‖ ^ 2
  let P_sub : NonlinearProgram (EuclideanSpace ℝ (Fin (n t))) (Fin (r t)) Empty :=
    ⟨subObj, fun i y ↦ E.c t y i, isEmptyElim⟩
  have hsurj : Function.Surjective (fderiv ℝ (E.c t) x_tk) := hA8 (j + 1) (by omega) t
  have hcd_c : DifferentiableAt ℝ (E.c t) x_tk := (hEq.2 t).differentiable (by norm_num) x_tk
  have hfderiv_ci : ∀ i : Fin (r t), fderiv ℝ (P_sub.eqCon i) x_tk =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).comp (fderiv ℝ (E.c t) x_tk) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).hasFDerivAt.comp
      x_tk hcd_c.hasFDerivAt).fderiv
  have hsum_ci : ∀ ν : Fin (r t) → ℝ,
      (∑ i : Fin (r t), ν i • fderiv ℝ (P_sub.eqCon i) x_tk) =
        innerSL ℝ (cGradMul (E.c t) x_tk (WithLp.toLp 2 ν)) := fun ν ↦ by
    ext v
    simp only [sum_apply, smul_apply, smul_eq_mul,
      hfderiv_ci, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    change ∑ i : Fin (r t), ν i * (fderiv ℝ (E.c t) x_tk v) i =
      ⟪cGradMul (E.c t) x_tk (WithLp.toLp 2 ν), v⟫_ℝ
    rw [inner_cGradMul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlicq_sub : P_sub.HasLICQ x_tk := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro ν _ _ hsum
    simp only [Fintype.sum_empty, add_zero, hsum_ci] at hsum
    have hcg0 : cGradMul (E.c t) x_tk (WithLp.toLp 2 ν) = 0 :=
      (innerSL_inj (𝕜 := ℝ)).1 (hsum.trans (map_zero (innerSL ℝ)).symm)
    have hν0 : WithLp.toLp 2 ν = 0 := by
      have hall : ∀ u, ⟪WithLp.toLp 2 ν, u⟫_ℝ = 0 := fun u ↦ by
        obtain ⟨w, rfl⟩ := hsurj u
        rw [← inner_cGradMul_left, hcg0, inner_zero_left]
      have hs := hall (WithLp.toLp 2 ν)
      rw [real_inner_self_eq_norm_sq] at hs
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (WithLp.toLp 2 ν)])
    exact ⟨funext fun i ↦ congr_arg (fun q : EuclideanSpace ℝ (Fin (r t)) ↦ q i) hν0,
      funext isEmptyElim⟩
  have hset_eq : P_sub.feasibleSet = E.X t := by
    ext y
    simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff, P_sub,
      hEq.1 t, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by ext i; exact h.1 i, fun h ↦ ⟨fun i ↦ congr_arg (fun q ↦ q i) h, isEmptyElim⟩⟩
  have hmin_sub : IsLocalMinOn P_sub.obj P_sub.feasibleSet x_tk := by
    rw [hset_eq]; exact (hseq.step j).isLocalMinOn t
  have hfd_sub := E.hasFDerivAt_subproblemObj (hf t) ρ τ_x (seq j) x_tk
  -- Rewrite the subproblem gradient into `∇ f_t + A_tᵀ λ^{j+1} - d_t^{j+1}`
  have hstep := hseq.step j
  have hf_tk : P_sub.IsFeasible x_tk := by
    rw [← NonlinearProgram.mem_feasibleSet_iff, hset_eq]; exact hstep.mem_X t
  have hgrad_rewrite : gradient (E.f t) x_tk + adjointMulVec (E.A t) (seq j).lam +
      ρ • adjointMulVec (E.A t)
        ((E.A t).toEuclideanLin x_tk + E.couplingMapExcept t (seq j).x + (seq j).z - E.b) +
      τ_x • adjointMulVec (E.A t) ((E.A t).toEuclideanLin (x_tk - (seq j).x t)) =
      gradient (E.f t) x_tk + adjointMulVec (E.A t) (seq (j + 1)).lam -
        E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1)) := by
    have hlam_prev : (seq j).lam =
        (seq (j + 1)).lam - ρ • (E.couplingMap (seq (j + 1)).x + (seq (j + 1)).z - E.b) := by
      rw [hstep.lam_eq, add_sub_cancel_right]
    have hcoup_split : E.couplingMap (seq (j + 1)).x =
        (E.A t).toEuclideanLin x_tk + E.couplingMapExcept t (seq (j + 1)).x :=
      (E.add_couplingMapExcept t (seq (j + 1)).x).symm
    have hexcept_sub : E.couplingMapExcept t (deltaX seq (j + 1)) =
        E.couplingMapExcept t (seq (j + 1)).x - E.couplingMapExcept t (seq j).x := by
      simp [deltaX_succ, map_sub]
    have hvec_eq : (seq j).lam + ρ • ((E.A t).toEuclideanLin x_tk +
          E.couplingMapExcept t (seq j).x + (seq j).z - E.b) =
        (seq (j + 1)).lam - ρ • E.couplingMapExcept t (deltaX seq (j + 1)) -
          ρ • deltaZ θ τ_z seq (j + 1) := by
      rw [hlam_prev, hcoup_split, hexcept_sub, deltaZ_succ]
      ext l; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hadj_eq : adjointMulVec (E.A t) (seq j).lam + ρ • adjointMulVec (E.A t)
          ((E.A t).toEuclideanLin x_tk + E.couplingMapExcept t (seq j).x + (seq j).z - E.b) =
        adjointMulVec (E.A t) (seq (j + 1)).lam -
          ρ • adjointMulVec (E.A t) (E.couplingMapExcept t (deltaX seq (j + 1))) -
          ρ • adjointMulVec (E.A t) (deltaZ θ τ_z seq (j + 1)) := by
      rw [← map_smul, ← map_add, hvec_eq, map_sub, map_sub, map_smul, map_smul]
    simp only [BlockProblem.dualPerturbX_apply, deltaX_succ, PiLp.sub_apply, x_tk] at hadj_eq ⊢
    rw [add_assoc (gradient _ _), hadj_eq]
    abel_nf
  obtain ⟨⟨ν, lam_e⟩, hkkt_sub, huniq_sub⟩ :=
    P_sub.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hf_tk hmin_sub hfd_sub.differentiableAt
      (fun i ↦ (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (r t) ↦ ℝ) i).contDiff.comp
        (hEq.2 t)).contDiffAt).of_le one_le_two)
      isEmptyElim hlicq_sub
  have hkkt_iff : ∀ μ_t : EuclideanSpace ℝ (Fin (r t)),
      P_sub.IsKKTPoint x_tk (fun i ↦ -(μ_t i)) isEmptyElim ↔
        gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t +
          adjointMulVec (E.A t) (seq (j + 1)).lam -
          E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1)) = 0 := by
    intro μ_t
    rw [NonlinearProgram.isKKTPoint_iff]
    have hfd_eq : fderiv ℝ P_sub.obj x_tk = innerSL ℝ (gradient (E.f t) x_tk +
        adjointMulVec (E.A t) (seq (j + 1)).lam -
        E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))) := by
      rw [hfd_sub.fderiv, hgrad_rewrite]
    have hc_neg : (∑ i : Fin (r t), (-(μ_t i)) • fderiv ℝ (P_sub.eqCon i) x_tk) =
        -innerSL ℝ (cGradMul (E.c t) x_tk μ_t) := by
      rw [hsum_ci (fun i ↦ -(μ_t i))]
      have hneg : WithLp.toLp 2 (fun i ↦ -(μ_t i)) = -μ_t := by ext i; rfl
      rw [hneg, cGradMul_def, map_neg, map_neg]; rfl
    simp only [hf_tk, true_and, Fintype.sum_empty, sub_zero, hfd_eq, hc_neg, sub_neg_eq_add,
      ← map_add]
    constructor
    · rintro ⟨_, _, h0⟩
      have hv : (gradient (E.f t) x_tk + adjointMulVec (E.A t) (seq (j + 1)).lam -
          E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))) +
          cGradMul (E.c t) x_tk μ_t = 0 :=
        (innerSL_inj (𝕜 := ℝ)).1 (h0.trans (map_zero (innerSL ℝ)).symm)
      calc gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t +
            adjointMulVec (E.A t) (seq (j + 1)).lam -
            E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))
          = (gradient (E.f t) x_tk + adjointMulVec (E.A t) (seq (j + 1)).lam -
              E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))) +
              cGradMul (E.c t) x_tk μ_t := by abel
        _ = 0 := hv
    · intro h0
      refine ⟨isEmptyElim, isEmptyElim, ?_⟩
      have hv : (gradient (E.f t) x_tk + adjointMulVec (E.A t) (seq (j + 1)).lam -
          E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1))) +
          cGradMul (E.c t) x_tk μ_t = 0 := by
        calc _ = gradient (E.f t) x_tk + cGradMul (E.c t) x_tk μ_t +
            adjointMulVec (E.A t) (seq (j + 1)).lam -
            E.dualPerturbX ρ τ_x t (deltaX seq (j + 1)) (deltaZ θ τ_z seq (j + 1)) := by abel
          _ = 0 := h0
      rw [hv, map_zero]
  let μ_sol : EuclideanSpace ℝ (Fin (r t)) := WithLp.toLp 2 (fun i ↦ -(ν i))
  have hν_eq : (fun i ↦ -(μ_sol i)) = ν := by ext i; simp [μ_sol]
  have hle_eq : lam_e = isEmptyElim := funext isEmptyElim
  rw [← hν_eq, hle_eq, hkkt_iff] at hkkt_sub
  refine ⟨μ_sol, hkkt_sub, fun μ' hμ' ↦ ?_⟩
  have hk' := (hkkt_iff μ').2 hμ'
  have heq := congr_arg Prod.fst (huniq_sub (fun i ↦ -(μ' i), isEmptyElim) hk')
  ext i
  have hi := congr_fun heq i
  dsimp [μ_sol] at hi ⊢; linarith

/-- Assemble the full dual perturbation $d^k = ((d_1^k, \dots, d_T^k), d_z^k)$ at iteration $k$
(`algorithm.tex:153-154`). -/
@[expose] def BlockProblem.dualPerturb (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) (k : ℕ) : DualPerturbVec n m :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun t ↦ P.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k)),
      dualPerturbZ τ_z (deltaZ θ τ_z seq k))

theorem BlockProblem.dualPerturb_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.dualPerturb ρ θ τ_x τ_z seq = fun k ↦ WithLp.toLp 2
      (WithLp.toLp 2 (fun t ↦ P.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k)),
        dualPerturbZ τ_z (deltaZ θ τ_z seq k)) := rfl

/-- Joint perturbation parameter $(p^k, d^k)$ at iteration $k$ (`algorithm.tex:152-154`). -/
@[expose] def BlockProblem.perturbParam (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) (k : ℕ) : PerturbParamVec n m :=
  WithLp.toLp 2 (P.primalPerturb (seq k), P.dualPerturb ρ θ τ_x τ_z seq k)

theorem BlockProblem.perturbParam_def (P : BlockProblem T n m) (ρ θ τ_x τ_z : ℝ)
    (seq : ℕ → BlockIterate T n m) :
    P.perturbParam ρ θ τ_x τ_z seq = fun k ↦
      WithLp.toLp 2 (P.primalPerturb (seq k), P.dualPerturb ρ θ τ_x τ_z seq k) := rfl

/-- **Lemma 6: Iterates coincide with the perturbed NLP sensitivity trajectory**
(`\label{lemma:iterates_and_nlp_perturbed}`, `local_convergence.tex:51-56`): whenever
$(p^k, d^k) \in B_{\varepsilon_1}(0)$ and $(x^k, z^k, \mu^k, \lambda^k)$ lies within $\varepsilon_2$
of $(x^*, z^*, \mu^*, \lambda^*)$, we have
$(\hat x(p^k, d^k), \hat z(p^k, d^k), \hat\mu(p^k, d^k), \hat\lambda(p^k, d^k)) =
(x^k, z^k, \mu^k, \lambda^k)$. -/
theorem BlockEqProblem.iterates_eq_perturbed_sensitivity (E : BlockEqProblem T n r m)
    (hf : ∀ t, ContDiff ℝ 2 (E.f t)) (hEq : E.HasEqualityConstraints)
    {ρ θ τ_x τ_z : ℝ} (hτz : τ_z ≠ 0) (hdenom : τ_z + ρ + θ ≠ 0)
    {seq : ℕ → BlockIterate T n m} (hseq : E.IsJacobiSeq ρ θ τ_x τ_z seq)
    {xStar : BlockVec n} {zStar : DualVec m} {muStar : BlockEqMult r} {lamStar : DualVec m}
    {ε₁ ε₂ : ℝ}
    {xHat : PerturbParamVec n m → BlockVec n} {zHat : PerturbParamVec n m → DualVec m}
    {muHat : PerturbParamVec n m → BlockEqMult r} {lamHat : PerturbParamVec n m → DualVec m}
    (huniq : ∀ pd ∈ Metric.ball (0 : PerturbParamVec n m) ε₁,
      ∀ (xBar : BlockVec n) (zBar : DualVec m) (muBar : BlockEqMult r) (lamBar : DualVec m),
        (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint (WithLp.toLp 2 (xBar, zBar))
          (packFullMult muBar lamBar) isEmptyElim →
        ‖xBar - xStar‖ < ε₂ → ‖zBar - zStar‖ < ε₂ →
        ‖muBar - muStar‖ < ε₂ → ‖lamBar - lamStar‖ < ε₂ →
        xBar = xHat pd ∧ zBar = zHat pd ∧ muBar = muHat pd ∧ lamBar = lamHat pd)
    {k : ℕ} {μ_k : BlockEqMult r}
    (hμ_k : ∀ t, gradient (E.f t) ((seq k).x t) + cGradMul (E.c t) ((seq k).x t) (μ_k t) +
      adjointMulVec (E.A t) (seq k).lam -
      E.dualPerturbX ρ τ_x t (deltaX seq k) (deltaZ θ τ_z seq k) = 0)
    (hpd_ball : E.perturbParam ρ θ τ_x τ_z seq k ∈ Metric.ball (0 : PerturbParamVec n m) ε₁)
    (hx_ball : ‖(seq k).x - xStar‖ < ε₂) (hz_ball : ‖(seq k).z - zStar‖ < ε₂)
    (hmu_ball : ‖μ_k - muStar‖ < ε₂) (hlam_ball : ‖(seq k).lam - lamStar‖ < ε₂) :
    let pd := E.perturbParam ρ θ τ_x τ_z seq k
    xHat pd = (seq k).x ∧ zHat pd = (seq k).z ∧ muHat pd = μ_k ∧ lamHat pd = (seq k).lam := by
  intro pd
  have hkkt_k : (E.perturbedNLP θ pd.fst pd.snd).IsKKTPoint
      (WithLp.toLp 2 ((seq k).x, (seq k).z)) (packFullMult μ_k (seq k).lam) isEmptyElim := by
    rw [E.perturbedNLP_isKKTPoint_iff hf hEq]
    refine ⟨hseq.mem_X k, ?_, fun t ↦ hμ_k t, ?_⟩
    · change E.couplingMap (seq k).x + (seq k).z = E.b + E.primalPerturb (seq k)
      rw [BlockProblem.primalPerturb_apply]
      abel
    · have hlam_rel := E.lam_eq_neg_theta_z_sub_tauZ_deltaZ hτz hdenom hseq k
      change θ • (seq k).z + (seq k).lam - dualPerturbZ τ_z (deltaZ θ τ_z seq k) = 0
      rw [dualPerturbZ_apply, hlam_rel]
      abel
  obtain ⟨hx, hz, hmu, hlam⟩ :=
    huniq pd hpd_ball (seq k).x (seq k).z μ_k (seq k).lam hkkt_k hx_ball hz_ball hmu_ball hlam_ball
  exact ⟨hx.symm, hz.symm, hmu.symm, hlam.symm⟩

end PerturbedNLPAndSensitivity

end

end Papers.arxiv_2112_09027

end
