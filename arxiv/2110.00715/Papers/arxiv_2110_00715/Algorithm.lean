module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00715.Model
public import Papers.arxiv_2110_00715.SmoothGrad
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Algorithmic Unrolling Method, Backtracking Line Search, and Inner-Loop Descent

This module formalizes the two-candidate descent algorithm with backtracking line search and
adaptive smoothing continuation, together with its finite backtracking termination, uniform
step-size lower bound, fixed-$\varepsilon$ inner-loop convergence and iteration-complexity
bounds, and monotone Lyapunov potential decay, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_00715.isMinOn_gradDescentSubproblem`,
  `Papers.arxiv_2110_00715.gradDescent_opt_ineq`: optimality of the quadratic gradient-descent
  subproblem.
- `Papers.arxiv_2110_00715.ArmijoQuadCond`, `Papers.arxiv_2110_00715.backtrackExp`,
  `Papers.arxiv_2110_00715.backtrackStepSize`,
  `Papers.arxiv_2110_00715.min_le_backtrackStepSize`: quadratic sufficient-decrease condition,
  backtracking line search, finite termination, and uniform positive lower bound on accepted
  step sizes.
- `Papers.arxiv_2110_00715.proxApproxCand`, `Papers.arxiv_2110_00715.AcceptProxCand`,
  `Papers.arxiv_2110_00715.alg1InnerNext`, `Papers.arxiv_2110_00715.alg1FixedEpsSeq`,
  `Papers.arxiv_2110_00715.alg1Step`, `Papers.arxiv_2110_00715.alg1Seq`: concrete fixed- and
  adaptive-$\varepsilon$ unrolled optimization sequences.
- `Papers.arxiv_2110_00715.innerDescentConst`,
  `Papers.arxiv_2110_00715.sq_norm_gradient_le_of_step`,
  `Papers.arxiv_2110_00715.sum_sq_norm_gradient_le_of_steps`,
  `Papers.arxiv_2110_00715.finite_and_ncard_setOf_norm_gradient_ge`,
  `Papers.arxiv_2110_00715.lem_inner_tendsto_zero`,
  `Papers.arxiv_2110_00715.lem_inner_ncard_le`,
  `Papers.arxiv_2110_00715.lem_inner_exists_first_lt`,
  `Papers.arxiv_2110_00715.alg1FixedEpsSeq_tendsto_zero`,
  `Papers.arxiv_2110_00715.alg1FixedEpsSeq_ncard_le`,
  `Papers.arxiv_2110_00715.alg1FixedEpsSeq_exists_first_lt`: fixed-$\varepsilon$ convergence
  $\|\nabla \phi_\varepsilon(x_t)\| \to 0$ and repaired finite cardinality and first-hitting-time
  bounds with the sharp $\eta^{-2}$ factor and $\kappa m \varepsilon$ smoothing gap.
- `Papers.arxiv_2110_00715.alg1InnerNext_smoothedObj_le`,
  `Papers.arxiv_2110_00715.alg1Seq_lyapunov_decay`,
  `Papers.arxiv_2110_00715.alg1Seq_lyapunov_le_init`,
  `Papers.arxiv_2110_00715.alg1Seq_totalObj_le_init`,
  `Papers.arxiv_2110_00715.alg1Seq_phi_add_eps_decay`: monotone decay of the Lyapunov potential
  $\phi_{\varepsilon_t}(x_t) + \kappa m \varepsilon_t$ (and $\phi_{\varepsilon_t}(x_t) +
  \varepsilon_t$ when $\kappa m \le 1$).

## Source correspondence

Formalizes the algorithm and descent lemmas from `arXiv:2110.00715v1`
(`template.tex`):
- Section 3.1, equations `grad_dst`, `vt+1` (lines 393–400), and Algorithm 1 (`alg:lda`,
  lines 416–440).
- Appendix A, Lemma `lem:inner` (lines 1060–1150): optimality condition `eq:opt`, backtracking
  termination, monotone decrease `eq:dec`, squared-gradient telescoping `eq:grad_phi_bound_2`,
  `eq:sum`, `eq:sum_`, Part (1) $\|\nabla \phi_\varepsilon(x_t)\| \to 0$, and repaired Part (2)
  cardinality and first-hitting-time bounds.
- Appendix A, repaired Lemma `lem:phi_decay` (lines 1152–1179).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_00715

/-! ### 1. Quadratic gradient-descent subproblem and backtracking line search -/

section Backtracking

section Subproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global minimality of the gradient-descent step $x - \alpha g$ for the quadratic model
$z \mapsto \langle g, z - x \rangle + \frac{1}{2\alpha} \|z - x\|^2$. -/
theorem isMinOn_gradDescentSubproblem {α : ℝ} (hα : 0 < α) (g x : E) :
    IsMinOn (fun z : E ↦ ⟪g, z - x⟫_ℝ + (1 / (2 * α)) * ‖z - x‖ ^ 2)
      Set.univ (x - α • g) := by
  intro z _
  change ⟪g, (x - α • g) - x⟫_ℝ + (1 / (2 * α)) * ‖(x - α • g) - x‖ ^ 2 ≤
    ⟪g, z - x⟫_ℝ + (1 / (2 * α)) * ‖z - x‖ ^ 2
  have hvx : (x - α • g) - x = -(α • g) := by abel
  have hlhs :
      ⟪g, (x - α • g) - x⟫_ℝ + (1 / (2 * α)) * ‖(x - α • g) - x‖ ^ 2 = -(α / 2) * ‖g‖ ^ 2 := by
    rw [hvx, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg hα.le]
    field_simp [hα.ne']
    ring
  have hsq : ‖(z - x) + α • g‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * α * ⟪g, z - x⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg hα.le]
    ring
  have hnn : 0 ≤ (1 / (2 * α)) * ‖(z - x) + α • g‖ ^ 2 := by positivity
  have hrhs :
      (1 / (2 * α)) * ‖(z - x) + α • g‖ ^ 2 =
        ⟪g, z - x⟫_ℝ + (1 / (2 * α)) * ‖z - x‖ ^ 2 + (α / 2) * ‖g‖ ^ 2 := by
    rw [hsq]
    field_simp [hα.ne']
    ring
  linarith

/-- First-order optimality inequality for the gradient-descent step $v = x - \alpha g$:
$\langle g, v - x \rangle + \frac{1}{2\alpha} \|v - x\|^2 \le 0$. -/
theorem gradDescent_opt_ineq {α : ℝ} (hα : 0 < α) (g x : E) :
    let v := x - α • g
    ⟪g, v - x⟫_ℝ + (1 / (2 * α)) * ‖v - x‖ ^ 2 ≤ 0 := by
  have hmin :
      ⟪g, (x - α • g) - x⟫_ℝ + (1 / (2 * α)) * ‖(x - α • g) - x‖ ^ 2 ≤
        ⟪g, x - x⟫_ℝ + (1 / (2 * α)) * ‖x - x‖ ^ 2 :=
    isMinOn_gradDescentSubproblem hα g x (Set.mem_univ x)
  simpa only [sub_self, inner_zero_right, norm_zero, sq, mul_zero, add_zero] using hmin

end Subproblem

section Armijo

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Quadratic sufficient-decrease condition
$\varphi(v) - \varphi(x) \le -\frac{1}{a} \|v - x\|^2$. -/
def ArmijoQuadCond (φ : E → ℝ) (a : ℝ) (x v : E) : Prop :=
  φ v - φ x ≤ -(1 / a) * ‖v - x‖ ^ 2

/-- Definitional unfolding of `ArmijoQuadCond`. -/
theorem armijoQuadCond_def (φ : E → ℝ) (a : ℝ) (x : E) :
    ArmijoQuadCond φ a x = fun v ↦ φ v - φ x ≤ -(1 / a) * ‖v - x‖ ^ 2 := rfl

/-- Characterization of `ArmijoQuadCond`. -/
@[simp, grind =]
theorem armijoQuadCond_iff (φ : E → ℝ) (a : ℝ) (x v : E) :
    ArmijoQuadCond φ a x v ↔ φ v - φ x ≤ -(1 / a) * ‖v - x‖ ^ 2 := Iff.rfl

/-- The quadratic sufficient-decrease condition with $a > 0$ implies non-increase
$\varphi(v) \le \varphi(x)$. -/
theorem armijoQuadCond_le {φ : E → ℝ} {a : ℝ} {x v : E} (ha : 0 < a)
    (h : ArmijoQuadCond φ a x v) : φ v ≤ φ x := by
  rw [armijoQuadCond_iff] at h
  have hnn : 0 ≤ (1 / a) * ‖v - x‖ ^ 2 := by positivity
  linarith

end Armijo

section LineSearch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step descent bound along a gradient step $v = x - \alpha \nabla \varphi(x)$ for a
differentiable objective with $L$-Lipschitz gradient. -/
theorem descent_of_gradStep {φ : E → ℝ} {L α : ℝ} (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hα : 0 < α) (x : E) :
    let v := x - α • gradient φ x
    φ v - φ x ≤ -(1 / (2 * α) - L / 2) * ‖v - x‖ ^ 2 := by
  intro v
  have hdesc := descent_lemma_of_lipschitz_gradient hφ hL x v
  have hopt := gradDescent_opt_ineq hα (gradient φ x) x
  linarith

/-- Any positive step size $\alpha \le (2/a + L)^{-1}$ satisfies the quadratic sufficient-decrease
condition for a differentiable function with $L$-Lipschitz gradient ($L \ge 0$). -/
theorem armijoQuadCond_of_le_threshold {φ : E → ℝ} {L a α : ℝ} (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (ha : 0 < a) (hα : 0 < α) (hα_le : α ≤ 1 / (2 / a + L)) (x : E) :
    ArmijoQuadCond φ a x (x - α • gradient φ x) := by
  rw [armijoQuadCond_iff]
  have hden : 0 < 2 / a + L := by positivity
  have hmul : α * (2 / a + L) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hα_le hden.le
    rwa [one_div_mul_cancel hden.ne'] at h1
  have hcoeff : 1 / a ≤ 1 / (2 * α) - L / 2 := by
    have h2 : 2 / a + L ≤ 1 / α := (le_div_iff₀ hα).2 (by linarith)
    have h3 : (2 / a + L) / 2 ≤ (1 / α) / 2 := by linarith
    have heq1 : (2 / a + L) / 2 = 1 / a + L / 2 := by ring
    have heq2 : (1 / α) / 2 = 1 / (2 * α) := by ring
    linarith
  exact (descent_of_gradStep hφ hL hα x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Finite termination of geometric backtracking line search: for $0 < \rho < 1$ and
$\alpha_{\mathrm{init}} > 0$, some exponent $k \in \mathbb{N}$ satisfies the quadratic
sufficient-decrease condition. -/
theorem exists_backtrack_exp {φ : E → ℝ} {L a ρ α_init : ℝ} (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α_init) (x : E) :
    ∃ k : ℕ, ArmijoQuadCond φ a x (x - (ρ ^ k * α_init) • gradient φ x) := by
  have hden : 0 < 2 / a + L := by positivity
  have hthresh : 0 < (1 / (2 / a + L)) / α_init := by positivity
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hthresh)).exists
  exact ⟨k, armijoQuadCond_of_le_threshold hφ hL hL0 ha (by positivity)
    ((lt_div_iff₀ hα0).1 hk).le x⟩

/-- Smallest backtracking exponent $k \in \mathbb{N}$ such that $\rho^k \alpha_{\mathrm{init}}$
satisfies the quadratic sufficient-decrease condition, defaulting to $0$ if none exists. -/
noncomputable def backtrackExp (φ : E → ℝ) (a ρ α_init : ℝ) (x : E) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ArmijoQuadCond φ a x (x - (ρ ^ k * α_init) • gradient φ x)
    then Nat.find h else 0

/-- Definitional unfolding of `backtrackExp`. -/
theorem backtrackExp_def (φ : E → ℝ) (a ρ α_init : ℝ) :
    backtrackExp φ a ρ α_init = fun x ↦ by
      classical
      exact if h : ∃ k : ℕ, ArmijoQuadCond φ a x (x - (ρ ^ k * α_init) • gradient φ x)
        then Nat.find h else 0 := rfl

/-- Whenever a valid backtracking exponent exists, `backtrackExp` achieves the quadratic
sufficient-decrease condition. -/
theorem backtrackExp_spec {φ : E → ℝ} {a ρ α_init : ℝ} {x : E}
    (h : ∃ k : ℕ, ArmijoQuadCond φ a x (x - (ρ ^ k * α_init) • gradient φ x)) :
    ArmijoQuadCond φ a x
      (x - (ρ ^ backtrackExp φ a ρ α_init x * α_init) • gradient φ x) := by
  classical
  rw [backtrackExp_def]
  dsimp only
  split_ifs
  exact Nat.find_spec h

/-- Any exponent strictly smaller than `backtrackExp` fails the quadratic sufficient-decrease
condition. -/
theorem backtrackExp_min {φ : E → ℝ} {a ρ α_init : ℝ} {x : E} {k : ℕ}
    (hk : k < backtrackExp φ a ρ α_init x) :
    ¬ ArmijoQuadCond φ a x (x - (ρ ^ k * α_init) • gradient φ x) := by
  classical
  rw [backtrackExp_def] at hk
  dsimp only at hk
  split_ifs at hk with h'
  · exact Nat.find_min h' hk
  · exact (Nat.not_lt_zero k hk).elim

/-- The step size $\rho^k \alpha_{\mathrm{init}}$ selected by geometric backtracking. -/
noncomputable def backtrackStepSize (φ : E → ℝ) (a ρ α_init : ℝ) (x : E) : ℝ :=
  ρ ^ backtrackExp φ a ρ α_init x * α_init

/-- Definitional unfolding of `backtrackStepSize`. -/
theorem backtrackStepSize_def (φ : E → ℝ) (a ρ α_init : ℝ) :
    backtrackStepSize φ a ρ α_init =
      fun x ↦ ρ ^ backtrackExp φ a ρ α_init x * α_init := rfl

/-- Evaluation rule for `backtrackStepSize`. -/
@[simp, grind =]
theorem backtrackStepSize_apply (φ : E → ℝ) (a ρ α_init : ℝ) (x : E) :
    backtrackStepSize φ a ρ α_init x = ρ ^ backtrackExp φ a ρ α_init x * α_init := rfl

/-- Positivity of `backtrackStepSize` when $\rho > 0$ and $\alpha_{\mathrm{init}} > 0$. -/
theorem backtrackStepSize_pos (φ : E → ℝ) (a : ℝ) {ρ α_init : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α_init) (x : E) :
    0 < backtrackStepSize φ a ρ α_init x := by
  rw [backtrackStepSize_apply]
  positivity

/-- Upper bound `backtrackStepSize φ a ρ α_init x ≤ α_init` for $0 \le \rho \le 1$ and
$0 \le \alpha_{\mathrm{init}}$. -/
theorem backtrackStepSize_le (φ : E → ℝ) (a : ℝ) {ρ α_init : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α_init) (x : E) :
    backtrackStepSize φ a ρ α_init x ≤ α_init := by
  rw [backtrackStepSize_apply]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1) hα).trans_eq (one_mul _)

/-- Under Lipschitz gradient continuity, the step size `backtrackStepSize` satisfies the
quadratic sufficient-decrease condition. -/
theorem armijoQuadCond_backtrackStepSize {φ : E → ℝ} {L a ρ α_init : ℝ}
    (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α_init) (x : E) :
    ArmijoQuadCond φ a x (x - backtrackStepSize φ a ρ α_init x • gradient φ x) := by
  rw [backtrackStepSize_apply]
  exact backtrackExp_spec (exists_backtrack_exp hφ hL hL0 ha hρ0 hρ1 hα0 x)

/-- Uniform positive lower bound on the backtracking step size:
$\min(\alpha_{\mathrm{init}}, \rho / (2/a + L)) \le \alpha_{\mathrm{bt}}(x)$. -/
theorem min_le_backtrackStepSize {φ : E → ℝ} {L a ρ α_init : ℝ} (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (ha : 0 < a) (hρ0 : 0 < ρ) (hα0 : 0 < α_init) (x : E) :
    min α_init (ρ / (2 / a + L)) ≤ backtrackStepSize φ a ρ α_init x := by
  rw [backtrackStepSize_apply]
  cases hk : backtrackExp φ a ρ α_init x with
  | zero =>
    simpa only [pow_zero, one_mul] using min_le_left α_init (ρ / (2 / a + L))
  | succ n =>
    have hfail := backtrackExp_min (by omega : n < backtrackExp φ a ρ α_init x)
    have hgt : 1 / (2 / a + L) < ρ ^ n * α_init := by
      by_contra hle
      push Not at hle
      exact hfail (armijoQuadCond_of_le_threshold hφ hL hL0 ha (by positivity) hle x)
    have hmul := mul_lt_mul_of_pos_left hgt hρ0
    have hle_step : ρ / (2 / a + L) ≤ ρ ^ (n + 1) * α_init := by
      have hl : ρ * (1 / (2 / a + L)) = ρ / (2 / a + L) := by ring
      have hr : ρ * (ρ ^ n * α_init) = ρ ^ (n + 1) * α_init := by rw [pow_succ']; ring
      linarith
    exact (min_le_right α_init (ρ / (2 / a + L))).trans hle_step

end LineSearch

end Backtracking

/-! ### 2. Concrete two-candidate algorithm with adaptive smoothing -/

section ConcreteAlgorithm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SeminormedAddCommGroup F]

/-- Linearized proximal-mapping candidate iterate
$z = x - \alpha \nabla f(x)$, $u = z - \tau \kappa \nabla r_\varepsilon(z)$. -/
noncomputable def proxApproxCand {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ ε α τ : ℝ) (x : E) : E :=
  let z := x - α • gradient f x
  z - (τ * κ) • gradient (smoothedFeatureReg g ε) z

/-- Definitional unfolding of `proxApproxCand`. -/
theorem proxApproxCand_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ ε α τ : ℝ) :
    proxApproxCand f g κ ε α τ = fun x ↦
      let z := x - α • gradient f x
      z - (τ * κ) • gradient (smoothedFeatureReg g ε) z := rfl

/-- Evaluation rule for `proxApproxCand`. -/
@[simp, grind =]
theorem proxApproxCand_apply {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ ε α τ : ℝ) (x : E) :
    proxApproxCand f g κ ε α τ x =
      let z := x - α • gradient f x
      z - (τ * κ) • gradient (smoothedFeatureReg g ε) z := rfl

/-- Acceptance predicate for the linearized proximal candidate:
$\|\nabla \phi_\varepsilon(x)\| \le a \|u - x\|$ and
$\phi_\varepsilon(u) - \phi_\varepsilon(x) \le -\frac{1}{a} \|u - x\|^2$. -/
def AcceptProxCand {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ a ε α τ : ℝ) (x : E) : Prop :=
  let u := proxApproxCand f g κ ε α τ x
  ‖gradient (smoothedObj f g κ ε) x‖ ≤ a * ‖u - x‖ ∧
    ArmijoQuadCond (smoothedObj f g κ ε) a x u

/-- Definitional unfolding of `AcceptProxCand`. -/
theorem acceptProxCand_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ a ε α τ : ℝ) :
    AcceptProxCand f g κ a ε α τ = fun x ↦
      let u := proxApproxCand f g κ ε α τ x
      ‖gradient (smoothedObj f g κ ε) x‖ ≤ a * ‖u - x‖ ∧
        ArmijoQuadCond (smoothedObj f g κ ε) a x u := rfl

/-- Characterization of `AcceptProxCand`. -/
@[simp, grind =]
theorem acceptProxCand_iff {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ a ε α τ : ℝ) (x : E) :
    AcceptProxCand f g κ a ε α τ x ↔
      let u := proxApproxCand f g κ ε α τ x
      ‖gradient (smoothedObj f g κ ε) x‖ ≤ a * ‖u - x‖ ∧
        ArmijoQuadCond (smoothedObj f g κ ε) a x u := Iff.rfl

/-- Single fixed-$\varepsilon$ inner step: accept `proxApproxCand` when `AcceptProxCand` holds,
otherwise take a backtracking gradient-descent safeguard step. -/
noncomputable def alg1InnerNext {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ ε α_init τ : ℝ) (x : E) : E := by
  classical
  exact if AcceptProxCand f g κ a ε α_init τ x then proxApproxCand f g κ ε α_init τ x
    else x - backtrackStepSize (smoothedObj f g κ ε) a ρ α_init x •
      gradient (smoothedObj f g κ ε) x

/-- Definitional unfolding of `alg1InnerNext`. -/
theorem alg1InnerNext_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ a ρ ε α_init τ : ℝ) :
    alg1InnerNext f g κ a ρ ε α_init τ = fun x ↦ by
      classical
      exact if AcceptProxCand f g κ a ε α_init τ x then proxApproxCand f g κ ε α_init τ x
        else x - backtrackStepSize (smoothedObj f g κ ε) a ρ α_init x •
          gradient (smoothedObj f g κ ε) x := rfl

/-- Evaluation of `alg1InnerNext` when the linearized proximal candidate is accepted. -/
theorem alg1InnerNext_of_accept {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ ε α_init τ : ℝ} {x : E} (h : AcceptProxCand f g κ a ε α_init τ x) :
    alg1InnerNext f g κ a ρ ε α_init τ x = proxApproxCand f g κ ε α_init τ x := by
  classical
  rw [alg1InnerNext_def]; dsimp only
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Evaluation of `alg1InnerNext` when the backtracking gradient safeguard executes. -/
theorem alg1InnerNext_of_not_accept {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {κ a ρ ε α_init τ : ℝ} {x : E} (h : ¬ AcceptProxCand f g κ a ε α_init τ x) :
    alg1InnerNext f g κ a ρ ε α_init τ x =
      x - backtrackStepSize (smoothedObj f g κ ε) a ρ α_init x •
        gradient (smoothedObj f g κ ε) x := by
  classical
  rw [alg1InnerNext_def]; dsimp only
  exact ite_eq_right_iff.mpr fun hacc ↦ (h hacc).elim

/-- Fixed-$\varepsilon$ inner-loop iterate sequence generated by repeated `alg1InnerNext`. -/
noncomputable def alg1FixedEpsSeq {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ ε : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 =>
      alg1InnerNext f g κ a ρ ε (α_init t) (τ t)
        (alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀ t)

/-- Initial iterate of `alg1FixedEpsSeq`. -/
@[simp, grind =]
theorem alg1FixedEpsSeq_zero {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ ε : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) :
    alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀ 0 = x₀ := rfl

/-- Recurrence relation for `alg1FixedEpsSeq`. -/
@[simp, grind =]
theorem alg1FixedEpsSeq_succ {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ ε : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (t : ℕ) :
    alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀ (t + 1) =
      alg1InnerNext f g κ a ρ ε (α_init t) (τ t)
        (alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀ t) := rfl

/-- Single outer step updating both the primal iterate and the smoothing parameter according to
the gradient-norm reduction criterion. -/
noncomputable def alg1Step {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ α_init τ : ℝ) (state : E × ℝ) : E × ℝ := by
  classical
  exact
    let x' := alg1InnerNext f g κ a ρ state.2 α_init τ state.1
    let ε' := if ‖gradient (smoothedObj f g κ state.2) x'‖ < σ * γ * state.2
      then γ * state.2 else state.2
    (x', ε')

/-- Definitional unfolding of `alg1Step`. -/
theorem alg1Step_def {m : ℕ} (f : E → ℝ) (g : Fin m → E → F) (κ a ρ γ σ α_init τ : ℝ) :
    alg1Step f g κ a ρ γ σ α_init τ = fun state ↦ by
      classical
      exact
        let x' := alg1InnerNext f g κ a ρ state.2 α_init τ state.1
        let ε' := if ‖gradient (smoothedObj f g κ state.2) x'‖ < σ * γ * state.2
          then γ * state.2 else state.2
        (x', ε') := rfl

/-- First coordinate (primal iterate) of `alg1Step`. -/
@[simp, grind =]
theorem alg1Step_fst {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ α_init τ : ℝ) (state : E × ℝ) :
    (alg1Step f g κ a ρ γ σ α_init τ state).1 =
      alg1InnerNext f g κ a ρ state.2 α_init τ state.1 := rfl

/-- Second coordinate (smoothing parameter) of `alg1Step`. -/
theorem alg1Step_snd {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ α_init τ : ℝ) (state : E × ℝ) :
    (alg1Step f g κ a ρ γ σ α_init τ state).2 = by
      classical
      exact
        if ‖gradient (smoothedObj f g κ state.2)
            (alg1InnerNext f g κ a ρ state.2 α_init τ state.1)‖ < σ * γ * state.2
        then γ * state.2 else state.2 := rfl

/-- Full adaptive-$\varepsilon$ iterate-and-parameter sequence. -/
noncomputable def alg1Seq {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) : ℕ → E × ℝ
  | 0 => (x₀, ε₀)
  | t + 1 =>
      alg1Step f g κ a ρ γ σ (α_init t) (τ t)
        (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t)

/-- Initial pair of `alg1Seq`. -/
@[simp, grind =]
theorem alg1Seq_zero {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) :
    alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ 0 = (x₀, ε₀) := rfl

/-- Recurrence relation for `alg1Seq`. -/
@[simp, grind =]
theorem alg1Seq_succ {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) (ε₀ : ℝ) (t : ℕ) :
    alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (t + 1) =
      alg1Step f g κ a ρ γ σ (α_init t) (τ t)
        (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t) := rfl

/-- Positivity of the adaptive smoothing sequence when $\varepsilon_0 > 0$ and $\gamma > 0$. -/
theorem alg1Seq_snd_pos {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hγ : 0 < γ) (t : ℕ) :
    0 < (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2 := by
  induction t with
  | zero => simpa only [alg1Seq_zero] using hε₀
  | succ t ih =>
    rw [alg1Seq_succ, alg1Step_snd]
    split_ifs
    · exact mul_pos hγ ih
    · exact ih

/-- One-step non-increase of the adaptive smoothing parameter when $\varepsilon_0 > 0$ and
$0 < \gamma < 1$. -/
theorem alg1Seq_snd_succ_le {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (t : ℕ) :
    (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ (t + 1)).2 ≤
      (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2 := by
  have hpos := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 t
  rw [alg1Seq_succ, alg1Step_snd]
  split_ifs
  · exact mul_le_of_le_one_left hpos.le hγ1.le
  · exact le_rfl

/-- Antitonicity of the adaptive smoothing sequence when $\varepsilon_0 > 0$ and
$0 < \gamma < 1$. -/
theorem alg1Seq_snd_antitone {m : ℕ} (f : E → ℝ) (g : Fin m → E → F)
    (κ a ρ γ σ : ℝ) (α_init τ : ℕ → ℝ) (x₀ : E) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Antitone (fun t : ℕ ↦ (alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀ t).2) :=
  antitone_nat_of_succ_le fun t ↦
    alg1Seq_snd_succ_le f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 hγ1 t

end ConcreteAlgorithm

/-! ### 3. Fixed-$\varepsilon$ inner-loop convergence and complexity bounds -/

section InnerLoop

/-- Step-descent constant $\max(a L^2 / \delta^2, a^3)$ bounding $\|\nabla \varphi(x_t)\|^2$
in terms of one-step objective decrease. -/
noncomputable def innerDescentConst (a L δ : ℝ) : ℝ :=
  max (a * L ^ 2 / δ ^ 2) (a ^ 3)

/-- Definitional unfolding of `innerDescentConst`. -/
theorem innerDescentConst_def (a L : ℝ) :
    innerDescentConst a L = fun δ ↦ max (a * L ^ 2 / δ ^ 2) (a ^ 3) := rfl

/-- Evaluation rule for `innerDescentConst`. -/
@[simp, grind =]
theorem innerDescentConst_apply (a L δ : ℝ) :
    innerDescentConst a L δ = max (a * L ^ 2 / δ ^ 2) (a ^ 3) := rfl

/-- Nonnegativity of `innerDescentConst` for $a \ge 0$. -/
theorem innerDescentConst_nonneg {a : ℝ} (ha : 0 ≤ a) (L δ : ℝ) :
    0 ≤ innerDescentConst a L δ :=
  le_max_of_le_right (pow_nonneg ha 3)

/-- Strict positivity of `innerDescentConst` for $a > 0$. -/
theorem innerDescentConst_pos {a : ℝ} (ha : 0 < a) (L δ : ℝ) :
    0 < innerDescentConst a L δ :=
  lt_max_of_lt_right (pow_pos ha 3)

section AbstractSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step objective non-increase under either the accepted proximal candidate or the
safeguard gradient-descent step. -/
theorem obj_le_of_step {φ : E → ℝ} {a L δ α : ℝ} {x x' : E} (ha : 0 < a)
    (hstep : (‖gradient φ x‖ ≤ a * ‖x' - x‖ ∧ ArmijoQuadCond φ a x x') ∨
      (x' = x - α • gradient φ x ∧ ArmijoQuadCond φ a x x' ∧ δ / L ≤ α)) :
    φ x' ≤ φ x := by
  rcases hstep with ⟨-, harm⟩ | ⟨-, harm, -⟩ <;> exact armijoQuadCond_le ha harm

/-- Squared gradient norm bound by one-step objective decrease:
$\|\nabla \varphi(x)\|^2 \le \max(a L^2 / \delta^2, a^3) (\varphi(x) - \varphi(x'))$. -/
theorem sq_norm_gradient_le_of_step {φ : E → ℝ} {a L δ α : ℝ} {x x' : E}
    (ha : 0 < a) (hL : 0 < L) (hδ : 0 < δ)
    (hstep : (‖gradient φ x‖ ≤ a * ‖x' - x‖ ∧ ArmijoQuadCond φ a x x') ∨
      (x' = x - α • gradient φ x ∧ ArmijoQuadCond φ a x x' ∧ δ / L ≤ α)) :
    ‖gradient φ x‖ ^ 2 ≤ innerDescentConst a L δ * (φ x - φ x') := by
  rcases hstep with ⟨hgrad, harm⟩ | ⟨hv, harm, hα⟩
  · have hdec : 0 ≤ φ x - φ x' := sub_nonneg.2 (armijoQuadCond_le ha harm)
    rw [armijoQuadCond_iff] at harm
    have hnorm_sq : ‖x' - x‖ ^ 2 ≤ a * (φ x - φ x') := by
      have h1 : (1 / a) * ‖x' - x‖ ^ 2 ≤ φ x - φ x' := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      have h3 : a * ((1 / a) * ‖x' - x‖ ^ 2) = ‖x' - x‖ ^ 2 := by field_simp [ha.ne']
      linarith
    have hsq1 : ‖gradient φ x‖ ^ 2 ≤ a ^ 2 * ‖x' - x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans_eq (by ring)
    calc
      ‖gradient φ x‖ ^ 2 ≤ a ^ 2 * (a * (φ x - φ x')) :=
        hsq1.trans (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg a))
      _ = a ^ 3 * (φ x - φ x') := by ring
      _ ≤ innerDescentConst a L δ * (φ x - φ x') :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hdec
  · have hdec : 0 ≤ φ x - φ x' := sub_nonneg.2 (armijoQuadCond_le ha harm)
    have hα_pos : 0 < α := (div_pos hδ hL).trans_le hα
    rw [armijoQuadCond_iff] at harm
    have hnorm_sq : ‖x' - x‖ ^ 2 = α ^ 2 * ‖gradient φ x‖ ^ 2 := by
      rw [show x' - x = -(α • gradient φ x) by rw [hv]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hα_pos.le]
      ring
    have h1 : α ^ 2 * ‖gradient φ x‖ ^ 2 ≤ a * (φ x - φ x') := by
      have h0 : (1 / a) * (α ^ 2 * ‖gradient φ x‖ ^ 2) ≤ φ x - φ x' := by
        rw [← hnorm_sq]; linarith
      have h2 := mul_le_mul_of_nonneg_left h0 ha.le
      have h3 : a * ((1 / a) * (α ^ 2 * ‖gradient φ x‖ ^ 2)) = α ^ 2 * ‖gradient φ x‖ ^ 2 := by
        field_simp [ha.ne']
      linarith
    have hsq_α : (δ / L) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (div_pos hδ hL).le hα 2
    have h2 : (δ / L) ^ 2 * ‖gradient φ x‖ ^ 2 ≤ a * (φ x - φ x') :=
      (mul_le_mul_of_nonneg_right hsq_α (sq_nonneg _)).trans h1
    have hgrad_le : ‖gradient φ x‖ ^ 2 ≤ (a * L ^ 2 / δ ^ 2) * (φ x - φ x') := by
      have hfac : 0 < L ^ 2 / δ ^ 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h2 hfac.le
      have hl : (L ^ 2 / δ ^ 2) * ((δ / L) ^ 2 * ‖gradient φ x‖ ^ 2) = ‖gradient φ x‖ ^ 2 := by
        field_simp [hL.ne', hδ.ne']
      have hr : (L ^ 2 / δ ^ 2) * (a * (φ x - φ x')) = (a * L ^ 2 / δ ^ 2) * (φ x - φ x') := by
        ring
      linarith
    exact hgrad_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdec)

section AbstractSeq

variable {φ : E → ℝ} {a L δ φLow : ℝ} {x : ℕ → E} {α : ℕ → ℝ}
  (ha : 0 < a) (hL : 0 < L) (hδ : 0 < δ) (hlow : ∀ z : E, φLow ≤ φ z)
  (hstep : ∀ t : ℕ, (‖gradient φ (x t)‖ ≤ a * ‖x (t + 1) - x t‖ ∧
      ArmijoQuadCond φ a (x t) (x (t + 1))) ∨
    (x (t + 1) = x t - α t • gradient φ (x t) ∧
      ArmijoQuadCond φ a (x t) (x (t + 1)) ∧ δ / L ≤ α t))

include ha hL hδ hlow hstep

/-- Telescoping bound on the partial sum of squared gradient norms for a sequence bounded below
by `φLow`. -/
theorem sum_sq_norm_gradient_le_of_steps (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ‖gradient φ (x t)‖ ^ 2 ≤
      innerDescentConst a L δ * (φ (x 0) - φLow) := by
  calc
    ∑ t ∈ Finset.range (T + 1), ‖gradient φ (x t)‖ ^ 2
      ≤ ∑ t ∈ Finset.range (T + 1), innerDescentConst a L δ * (φ (x t) - φ (x (t + 1))) :=
        Finset.sum_le_sum fun t _ ↦ sq_norm_gradient_le_of_step ha hL hδ (hstep t)
    _ = innerDescentConst a L δ * ∑ t ∈ Finset.range (T + 1), (φ (x t) - φ (x (t + 1))) :=
        (Finset.mul_sum _ _ _).symm
    _ = innerDescentConst a L δ * (φ (x 0) - φ (x (T + 1))) := by
        rw [Finset.sum_range_sub' (fun t ↦ φ (x t)) (T + 1)]
    _ ≤ innerDescentConst a L δ * (φ (x 0) - φLow) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hlow (x (T + 1))) _)
          (innerDescentConst_nonneg ha.le L δ)

/-- Summability of the squared gradient norms along a two-candidate descent sequence. -/
theorem summable_sq_norm_gradient_of_steps :
    Summable (fun t : ℕ ↦ ‖gradient φ (x t)‖ ^ 2) := by
  refine summable_of_sum_range_le (c := innerDescentConst a L δ * (φ (x 0) - φLow))
    (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  cases n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (innerDescentConst_nonneg ha.le L δ) (sub_nonneg.2 (hlow (x 0)))
  | succ T =>
    exact sum_sq_norm_gradient_le_of_steps ha hL hδ hlow hstep T

/-- Convergence $\|\nabla \varphi(x_t)\| \to 0$ along a two-candidate descent sequence. -/
theorem tendsto_norm_gradient_of_steps :
    Tendsto (fun t : ℕ ↦ ‖gradient φ (x t)‖) atTop (𝓝 0) := by
  have hsq := (summable_sq_norm_gradient_of_steps ha hL hδ hlow hstep).tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Finiteness and cardinality upper bound on the set of indices $t$ where
$\|\nabla \varphi(x_{t+1})\| \ge \eta$. -/
theorem finite_and_ncard_setOf_norm_gradient_ge {η : ℝ} (hη : 0 < η) :
    Set.Finite { t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ } ∧
      ({ t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ }.ncard : ℝ) ≤
        (innerDescentConst a L δ / η ^ 2) * (φ (x 0) - φLow) := by
  have hev := (tendsto_norm_gradient_of_steps ha hL hδ hlow hstep).eventually (Iio_mem_nhds hη)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hfin : Set.Finite { t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ } := by
    refine (Set.finite_Iio N).subset fun t ht ↦ ?_
    by_contra hge
    rw [Set.mem_Iio, not_lt] at hge
    exact not_lt_of_ge ht (hN (t + 1) (by omega))
  refine ⟨hfin, ?_⟩
  let F : Finset ℕ := hfin.toFinset
  have hncard : { t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ }.ncard = F.card := by
    rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
  have hsumm := summable_sq_norm_gradient_of_steps ha hL hδ hlow hstep
  have htsum : ∑' n : ℕ, ‖gradient φ (x n)‖ ^ 2 ≤ innerDescentConst a L δ * (φ (x 0) - φLow) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    cases n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg (innerDescentConst_nonneg ha.le L δ) (sub_nonneg.2 (hlow (x 0)))
    | succ T =>
      exact sum_sq_norm_gradient_le_of_steps ha hL hδ hlow hstep T
  have hsum_ge : (F.card : ℝ) * η ^ 2 ≤ innerDescentConst a L δ * (φ (x 0) - φLow) := by
    calc
      (F.card : ℝ) * η ^ 2 = ∑ _t ∈ F, η ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ F, ‖gradient φ (x (t + 1))‖ ^ 2 :=
        Finset.sum_le_sum fun t ht ↦
          pow_le_pow_left₀ hη.le ((Set.Finite.mem_toFinset hfin).1 ht) 2
      _ = ∑ u ∈ F.image (· + 1), ‖gradient φ (x u)‖ ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.succ_injective h]
      _ ≤ ∑' u : ℕ, ‖gradient φ (x u)‖ ^ 2 :=
        hsumm.sum_le_tsum (F.image (· + 1)) fun _ _ ↦ sq_nonneg _
      _ ≤ innerDescentConst a L δ * (φ (x 0) - φLow) := htsum
  rw [hncard]
  simpa only [div_mul_eq_mul_div] using (le_div_iff₀ (sq_pos_of_pos hη)).2 hsum_ge

/-- First-hitting-time bound: there exists an index $t$ at most
$(C / \eta^2) (\varphi(x_0) - \varphi_{\mathrm{low}})$ with
$\|\nabla \varphi(x_{t+1})\| < \eta$. -/
theorem exists_first_norm_gradient_lt_of_steps {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, (t : ℝ) ≤ (innerDescentConst a L δ / η ^ 2) * (φ (x 0) - φLow) ∧
      ‖gradient φ (x (t + 1))‖ < η := by
  obtain ⟨hfin, hcard⟩ :=
    finite_and_ncard_setOf_norm_gradient_ge ha hL hδ hlow hstep hη
  let B : ℝ := (innerDescentConst a L δ / η ^ 2) * (φ (x 0) - φLow)
  have hB : 0 ≤ B :=
    mul_nonneg (div_nonneg (innerDescentConst_nonneg ha.le L δ) (sq_nonneg η))
      (sub_nonneg.2 (hlow (x 0)))
  let N : ℕ := ⌊B⌋₊
  have hN_le : (N : ℝ) ≤ B := Nat.floor_le hB
  have hB_lt : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
  by_contra hall
  push Not at hall
  have hsub : (Finset.range (N + 1) : Set ℕ) ⊆ { t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ } := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_range] at ht
    exact hall t ((Nat.cast_le.2 (Nat.lt_succ_iff.1 ht)).trans hN_le)
  have hnc : N + 1 ≤ { t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ }.ncard := by
    simpa only [Set.ncard_coe_finset, Finset.card_range] using Set.ncard_le_ncard hsub hfin
  have hnc_real : (N : ℝ) + 1 ≤ ({ t : ℕ | η ≤ ‖gradient φ (x (t + 1))‖ }.ncard : ℝ) := by
    exact_mod_cast hnc
  linarith

end AbstractSeq

end AbstractSteps

section SmoothedObjInner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SeminormedAddCommGroup F]
  {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {κ a ε L δ φStar : ℝ} {x : ℕ → E} {α : ℕ → ℝ}
  (hκ : 0 ≤ κ) (ha : 0 < a) (hL : 0 < L) (hδ : 0 < δ)
  (hlow : ∀ z : E, φStar ≤ totalObj f g κ z) (hα : ∀ t : ℕ, δ / L ≤ α t)
  (hstep : ∀ t : ℕ, (‖gradient (smoothedObj f g κ ε) (x t)‖ ≤ a * ‖x (t + 1) - x t‖ ∧
      ArmijoQuadCond (smoothedObj f g κ ε) a (x t) (x (t + 1))) ∨
    (x (t + 1) = x t - α t • gradient (smoothedObj f g κ ε) (x t) ∧
      ArmijoQuadCond (smoothedObj f g κ ε) a (x t) (x (t + 1))))

include hκ ha hL hδ hlow hα hstep

/-- Fixed-$\varepsilon$ inner-loop convergence: $\|\nabla \phi_\varepsilon(x_t)\| \to 0$
as $t \to \infty$. -/
theorem lem_inner_tendsto_zero :
    Tendsto (fun t : ℕ ↦ ‖gradient (smoothedObj f g κ ε) (x t)‖) atTop (𝓝 0) :=
  tendsto_norm_gradient_of_steps (φLow := φStar - κ * (m : ℝ) * ε) ha hL hδ
    (fun z ↦ by linarith [hlow z, totalObj_le_smoothedObj_add f g hκ ε z])
    (fun t ↦ (hstep t).imp id fun ⟨hv, harm⟩ ↦ ⟨hv, harm, hα t⟩)

/-- Fixed-$\varepsilon$ inner-loop finiteness and sharp cardinality bound on indices with
$\|\nabla \phi_\varepsilon(x_{t+1})\| \ge \eta$. -/
theorem lem_inner_ncard_le {η : ℝ} (hη : 0 < η) :
    Set.Finite { t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ } ∧
      ({ t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ }.ncard : ℝ) ≤
        (innerDescentConst a L δ / η ^ 2) *
          (smoothedObj f g κ ε (x 0) - φStar + κ * (m : ℝ) * ε) := by
  have h := finite_and_ncard_setOf_norm_gradient_ge (φLow := φStar - κ * (m : ℝ) * ε)
    ha hL hδ (fun z ↦ by linarith [hlow z, totalObj_le_smoothedObj_add f g hκ ε z])
    (fun t ↦ (hstep t).imp id fun ⟨hv, harm⟩ ↦ ⟨hv, harm, hα t⟩) hη
  simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using h

/-- Fixed-$\varepsilon$ inner-loop first-hitting-time bound with the sharp $\kappa m \varepsilon$
smoothing gap. -/
theorem lem_inner_exists_first_lt {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, (t : ℝ) ≤ (innerDescentConst a L δ / η ^ 2) *
        (smoothedObj f g κ ε (x 0) - φStar + κ * (m : ℝ) * ε) ∧
      ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ < η := by
  have h := exists_first_norm_gradient_lt_of_steps (φLow := φStar - κ * (m : ℝ) * ε)
    ha hL hδ (fun z ↦ by linarith [hlow z, totalObj_le_smoothedObj_add f g hκ ε z])
    (fun t ↦ (hstep t).imp id fun ⟨hv, harm⟩ ↦ ⟨hv, harm, hα t⟩) hη
  simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using h

/-- Specialization of `lem_inner_ncard_le` to $\kappa m \le 1$ and $\varepsilon \ge 0$, replacing
$\kappa m \varepsilon$ by $\varepsilon$. -/
theorem lem_inner_ncard_le_of_mul_le_one (hε : 0 ≤ ε) (hκm : κ * (m : ℝ) ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    Set.Finite { t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ } ∧
      ({ t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ }.ncard : ℝ) ≤
        (innerDescentConst a L δ / η ^ 2) * (smoothedObj f g κ ε (x 0) - φStar + ε) := by
  have h := finite_and_ncard_setOf_norm_gradient_ge (φLow := φStar - ε)
    ha hL hδ (fun z ↦ by linarith [hlow z, totalObj_le_smoothedObj_add_eps f g hκ hε hκm z])
    (fun t ↦ (hstep t).imp id fun ⟨hv, harm⟩ ↦ ⟨hv, harm, hα t⟩) hη
  simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using h

/-- Specialization of `lem_inner_exists_first_lt` to $\kappa m \le 1$ and $\varepsilon \ge 0$,
replacing $\kappa m \varepsilon$ by $\varepsilon$. -/
theorem lem_inner_exists_first_lt_of_mul_le_one (hε : 0 ≤ ε) (hκm : κ * (m : ℝ) ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, (t : ℝ) ≤ (innerDescentConst a L δ / η ^ 2) *
        (smoothedObj f g κ ε (x 0) - φStar + ε) ∧
      ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ < η := by
  have h := exists_first_norm_gradient_lt_of_steps (φLow := φStar - ε)
    ha hL hδ (fun z ↦ by linarith [hlow z, totalObj_le_smoothedObj_add_eps f g hκ hε hκm z])
    (fun t ↦ (hstep t).imp id fun ⟨hv, harm⟩ ↦ ⟨hv, harm, hα t⟩) hη
  simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using h

end SmoothedObjInner

section ConcreteFixedEps

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M κ a ρ ε α_min : ℝ}
  {α_init τ : ℕ → ℝ} {x₀ : E}
  (hf : Differentiable ℝ f)
  (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
  (hg : ∀ j : Fin m, Differentiable ℝ (g j))
  (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
  (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
  (hκ : 0 ≤ κ) (hε : 0 < ε) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
  (hαmin : 0 < α_min) (hα_init : ∀ t : ℕ, α_min ≤ α_init t)

include hf hLf hg hLg hM hM0 hκ hε ha hρ0 hρ1 hαmin hα_init

/-- Helper: every step of `alg1FixedEpsSeq` satisfies the two-candidate descent disjunction with
uniformly lower-bounded backtracking step sizes. -/
private lemma alg1FixedEpsSeq_step_spec :
    let L := max (smoothedObjGradLip L_f L_g M κ m ε) 1
    let δ := min (α_min * L) (ρ * L / (2 / a + L))
    let x := alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀
    let α := fun t ↦ backtrackStepSize (smoothedObj f g κ ε) a ρ (α_init t) (x t)
    0 < L ∧ 0 < δ ∧ (∀ t : ℕ, δ / L ≤ α t) ∧
      ∀ t : ℕ, (‖gradient (smoothedObj f g κ ε) (x t)‖ ≤ a * ‖x (t + 1) - x t‖ ∧
          ArmijoQuadCond (smoothedObj f g κ ε) a (x t) (x (t + 1))) ∨
        (x (t + 1) = x t - α t • gradient (smoothedObj f g κ ε) (x t) ∧
          ArmijoQuadCond (smoothedObj f g κ ε) a (x t) (x (t + 1))) := by
  intro L δ x α
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hden : 0 < 2 / a + L := by positivity
  have hδ_pos : 0 < δ := lt_min (mul_pos hαmin hL_pos) (by positivity)
  have hdiff : Differentiable ℝ (smoothedObj f g κ ε) := differentiable_smoothedObj hf hg κ hε
  have hlip : ∀ x₁ x₂ : E,
      ‖gradient (smoothedObj f g κ ε) x₁ - gradient (smoothedObj f g κ ε) x₂‖ ≤
        L * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
    (lipschitz_gradient_smoothedObj hf hLf hg hLg hM hM0 hκ hε x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨hL_pos, hδ_pos, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hαt : 0 < α_init t := hαmin.trans_le (hα_init t)
    have hbt := min_le_backtrackStepSize hdiff hlip hL_pos.le ha hρ0 hαt (x t)
    have hle_min : δ / L ≤ min (α_init t) (ρ / (2 / a + L)) := by
      refine le_min ?_ ?_
      · have h1 : δ / L ≤ (α_min * L) / L :=
          div_le_div_of_nonneg_right (min_le_left _ _) hL_pos.le
        have h2 : (α_min * L) / L = α_min := mul_div_cancel_right₀ α_min hL_pos.ne'
        linarith [hα_init t]
      · have h1 : δ / L ≤ (ρ * L / (2 / a + L)) / L :=
          div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le
        have h2 : (ρ * L / (2 / a + L)) / L = ρ / (2 / a + L) := by
          field_simp [hL_pos.ne', hden.ne']
        linarith
    exact hle_min.trans hbt
  · have hxsucc : x (t + 1) = alg1InnerNext f g κ a ρ ε (α_init t) (τ t) (x t) := rfl
    rw [hxsucc]
    by_cases hacc : AcceptProxCand f g κ a ε (α_init t) (τ t) (x t)
    · left
      rw [alg1InnerNext_of_accept hacc]
      exact (acceptProxCand_iff f g κ a ε (α_init t) (τ t) (x t)).1 hacc
    · right
      have hαt : 0 < α_init t := hαmin.trans_le (hα_init t)
      rw [alg1InnerNext_of_not_accept hacc]
      exact ⟨rfl, armijoQuadCond_backtrackStepSize hdiff hlip hL_pos.le ha hρ0 hρ1 hαt (x t)⟩

/-- Convergence $\|\nabla \phi_\varepsilon(x_t)\| \to 0$ for the concrete fixed-$\varepsilon$
sequence `alg1FixedEpsSeq`. -/
theorem alg1FixedEpsSeq_tendsto_zero {φStar : ℝ} (hlow : ∀ z : E, φStar ≤ totalObj f g κ z) :
    Tendsto (fun t : ℕ ↦
      ‖gradient (smoothedObj f g κ ε) (alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀ t)‖)
      atTop (𝓝 0) := by
  obtain ⟨hL_pos, hδ_pos, hα, hstep⟩ :=
    alg1FixedEpsSeq_step_spec (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hκ hε ha hρ0 hρ1 hαmin hα_init
  exact lem_inner_tendsto_zero hκ ha hL_pos hδ_pos hlow hα hstep

/-- Finiteness and cardinality bound for the concrete fixed-$\varepsilon$ sequence
`alg1FixedEpsSeq`. -/
theorem alg1FixedEpsSeq_ncard_le {φStar η : ℝ}
    (hlow : ∀ z : E, φStar ≤ totalObj f g κ z) (hη : 0 < η) :
    let L := max (smoothedObjGradLip L_f L_g M κ m ε) 1
    let δ := min (α_min * L) (ρ * L / (2 / a + L))
    let x := alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀
    Set.Finite { t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ } ∧
      ({ t : ℕ | η ≤ ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ }.ncard : ℝ) ≤
        (innerDescentConst a L δ / η ^ 2) *
          (smoothedObj f g κ ε x₀ - φStar + κ * (m : ℝ) * ε) := by
  obtain ⟨hL_pos, hδ_pos, hα, hstep⟩ :=
    alg1FixedEpsSeq_step_spec (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hκ hε ha hρ0 hρ1 hαmin hα_init
  simpa only [alg1FixedEpsSeq_zero] using
    lem_inner_ncard_le hκ ha hL_pos hδ_pos hlow hα hstep hη

/-- First-hitting-time bound for the concrete fixed-$\varepsilon$ sequence `alg1FixedEpsSeq`. -/
theorem alg1FixedEpsSeq_exists_first_lt {φStar η : ℝ}
    (hlow : ∀ z : E, φStar ≤ totalObj f g κ z) (hη : 0 < η) :
    let L := max (smoothedObjGradLip L_f L_g M κ m ε) 1
    let δ := min (α_min * L) (ρ * L / (2 / a + L))
    let x := alg1FixedEpsSeq f g κ a ρ ε α_init τ x₀
    ∃ t : ℕ, (t : ℝ) ≤ (innerDescentConst a L δ / η ^ 2) *
        (smoothedObj f g κ ε x₀ - φStar + κ * (m : ℝ) * ε) ∧
      ‖gradient (smoothedObj f g κ ε) (x (t + 1))‖ < η := by
  obtain ⟨hL_pos, hδ_pos, hα, hstep⟩ :=
    alg1FixedEpsSeq_step_spec (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hκ hε ha hρ0 hρ1 hαmin hα_init
  simpa only [alg1FixedEpsSeq_zero] using
    lem_inner_exists_first_lt hκ ha hL_pos hδ_pos hlow hα hstep hη

end ConcreteFixedEps

end InnerLoop

/-! ### 4. Monotone decay of the Lyapunov potential along `alg1Seq` -/

section LyapunovDecay

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {L_f L_g M κ a ρ : ℝ}
  (hf : Differentiable ℝ f)
  (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
  (hg : ∀ j : Fin m, Differentiable ℝ (g j))
  (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
  (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
  (hκ : 0 ≤ κ) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)

include hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1

/-- Every fixed-$\varepsilon$ inner step `alg1InnerNext` does not increase the smoothed
objective $\phi_\varepsilon$. -/
theorem alg1InnerNext_smoothedObj_le {ε α_init τ : ℝ} (hε : 0 < ε) (hα : 0 < α_init) (x : E) :
    smoothedObj f g κ ε (alg1InnerNext f g κ a ρ ε α_init τ x) ≤ smoothedObj f g κ ε x := by
  by_cases hacc : AcceptProxCand f g κ a ε α_init τ x
  · rw [alg1InnerNext_of_accept hacc]
    exact armijoQuadCond_le ha ((acceptProxCand_iff f g κ a ε α_init τ x).1 hacc).2
  · rw [alg1InnerNext_of_not_accept hacc]
    let L : ℝ := max (smoothedObjGradLip L_f L_g M κ m ε) 0
    have hdiff : Differentiable ℝ (smoothedObj f g κ ε) := differentiable_smoothedObj hf hg κ hε
    have hlip : ∀ x₁ x₂ : E,
        ‖gradient (smoothedObj f g κ ε) x₁ - gradient (smoothedObj f g κ ε) x₂‖ ≤
          L * ‖x₁ - x₂‖ := fun x₁ x₂ ↦
      (lipschitz_gradient_smoothedObj hf hLf hg hLg hM hM0 hκ hε x₁ x₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact armijoQuadCond_le ha
      (armijoQuadCond_backtrackStepSize hdiff hlip (le_max_right _ _) ha hρ0 hρ1 hα x)

section AdaptiveSeq

variable {γ σ ε₀ : ℝ} {α_init τ : ℕ → ℝ} {x₀ : E}
  (hε₀ : 0 < ε₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα : ∀ t : ℕ, 0 < α_init t)

include hε₀ hγ0 hγ1 hα

/-- Monotone one-step decay of the sharp Lyapunov potential
$\phi_{\varepsilon_t}(x_t) + \kappa m \varepsilon_t$ along `alg1Seq`. -/
theorem alg1Seq_lyapunov_decay (t : ℕ) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    smoothedObj f g κ (s (t + 1)).2 (s (t + 1)).1 + κ * (m : ℝ) * (s (t + 1)).2 ≤
      smoothedObj f g κ (s t).2 (s t).1 + κ * (m : ℝ) * (s t).2 := by
  intro s
  have hε_pos := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 t
  have hε_next_pos := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 (t + 1)
  have hε_le := alg1Seq_snd_succ_le f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 hγ1 t
  have hmono := smoothedObj_add_mul_eps_mono f g hκ hε_next_pos.le hε_le (s (t + 1)).1
  have hdec : smoothedObj f g κ (s t).2 (s (t + 1)).1 ≤ smoothedObj f g κ (s t).2 (s t).1 :=
    alg1InnerNext_smoothedObj_le hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hε_pos (hα t) (s t).1
  linarith

/-- Global upper bound on the Lyapunov potential $\phi_{\varepsilon_t}(x_t) + \kappa m
\varepsilon_t$ by its initial value along `alg1Seq`. -/
theorem alg1Seq_lyapunov_le_init (t : ℕ) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    smoothedObj f g κ (s t).2 (s t).1 + κ * (m : ℝ) * (s t).2 ≤
      smoothedObj f g κ ε₀ x₀ + κ * (m : ℝ) * ε₀ := by
  intro s
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact (alg1Seq_lyapunov_decay (σ := σ) (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hε₀ hγ0 hγ1 hα t).trans ih

/-- Every iterate of `alg1Seq` remains in the sublevel set of the nonsmooth objective $\phi$
determined by the initial Lyapunov value $\phi_{\varepsilon_0}(x_0) + \kappa m \varepsilon_0$. -/
theorem alg1Seq_totalObj_le_init (t : ℕ) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    totalObj f g κ (s t).1 ≤ smoothedObj f g κ ε₀ x₀ + κ * (m : ℝ) * ε₀ :=
  (totalObj_le_smoothedObj_add f g hκ _ _).trans
    (alg1Seq_lyapunov_le_init (σ := σ) (τ := τ) (x₀ := x₀)
      hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hε₀ hγ0 hγ1 hα t)

/-- Monotone one-step decay of $\phi_{\varepsilon_t}(x_t) + \varepsilon_t$ along `alg1Seq`
under the regime $\kappa m \le 1$. -/
theorem alg1Seq_phi_add_eps_decay (hκm : κ * (m : ℝ) ≤ 1) (t : ℕ) :
    let s := alg1Seq f g κ a ρ γ σ α_init τ x₀ ε₀
    smoothedObj f g κ (s (t + 1)).2 (s (t + 1)).1 + (s (t + 1)).2 ≤
      smoothedObj f g κ (s t).2 (s t).1 + (s t).2 := by
  intro s
  have hε_pos := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 t
  have hε_next_pos := alg1Seq_snd_pos f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 (t + 1)
  have hε_le := alg1Seq_snd_succ_le f g κ a ρ γ σ α_init τ x₀ hε₀ hγ0 hγ1 t
  have hmono :=
    smoothedObj_add_eps_mono_of_mul_le_one f g hκ hκm hε_next_pos.le hε_le (s (t + 1)).1
  have hdec : smoothedObj f g κ (s t).2 (s (t + 1)).1 ≤ smoothedObj f g κ (s t).2 (s t).1 :=
    alg1InnerNext_smoothedObj_le hf hLf hg hLg hM hM0 hκ ha hρ0 hρ1 hε_pos (hα t) (s t).1
  linarith

end AdaptiveSeq

end LyapunovDecay

end Papers.arxiv_2110_00715
