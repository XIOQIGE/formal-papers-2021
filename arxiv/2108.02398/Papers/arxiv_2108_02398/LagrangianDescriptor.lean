module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import «Papers».arxiv_2108_02398.PhaseSpaceRegions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lagrangian Descriptors for the Three-DOF Double Proton Transfer System

This module formalizes the $p$-norm Lagrangian descriptor method on `Fin n → ℝ` and specializes
it to the three-degree-of-freedom double proton transfer (DPT) Hamiltonian system, proved under
standard Lean axioms.

## Main declarations

- `ldIntegrand`, `forwardLD`, `backwardLD`, `lagrangianDescriptor`, `forwardLD_pos_of_ne_zero`,
  `forwardLD_eq_zero_iff`, `forwardLD_isMin_of_eq_zero`: general $p$-norm LD definitions,
  non-negativity, additivity, monotonicity, autonomous shift invariance, strict positivity off
  equilibria, and minimization characterization.
- `dptAutonomousField_eq_vectorField3D`, `dptAutonomousField_eq_zero_iff_isEquilibrium`,
  `dptForwardLD_eq_zero_of_isEquilibrium`, `dptLagrangianDescriptor_eq_zero_of_isEquilibrium`,
  `dptForwardLD_pos_of_not_isEquilibrium`: direct link to `vectorField3D` and `IsEquilibrium`,
  exact vanishing at all nine equilibria, and strict positivity off equilibria.
- `timeReverse`, `ham3D_timeReverse`, `dptAutonomousField_timeReverse`,
  `dptBackwardLD_eq_forwardLD_timeReverse`: time-reversal symmetry and forward/backward duality.
- `centerModeTraj`, `hasDerivAt_centerModeTraj`, `ham3D_centerModeTraj`,
  `dptSectionForwardLD_centerModeTraj_pos`: exact invariant `(Y, P_y)` center-manifold orbits.
- `poincareSectionReactantSide`, `benchmark_sectionLift_neg_one_mem_reactantSide`: reactant-side
  Poincaré section `Σ_{X_s P_s}^+` (`X_s ≤ 0`) and benchmark witness.

## Source correspondence

- `manuscript.tex`, Section 3.4 (`subsect:LD_delaytime`, Eq.
  `eqn:2dsection_3dof`), Appendix B (Eq. `eqn:massscaled_vf3dof`), and Appendix C
  (`sect:ld_theory`, Eqs. `eq:gtp_dynSys`, `eq:Mp_function`–`eq:min_LD_manifolds`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-! ### General $p$-Norm Lagrangian Descriptor -/

/-- Instantaneous $p$-norm LD integrand $\sum_{k=1}^n |f_k(\mathbf{x}(t), t)|^p$
(Appendix C, Eqs. `eq:Mp_function`–`eq:min_LD_manifolds`). -/
def ldIntegrand {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t : ℝ) : ℝ :=
  ∑ k : Fin n, |f (x t) t k| ^ pExp
theorem ldIntegrand_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t : ℝ) : ldIntegrand f x pExp t = ∑ k : Fin n, |f (x t) t k| ^ pExp := by
  unfold ldIntegrand; rfl
@[simp] theorem ldIntegrand_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t : ℝ) :
    ldIntegrand f x pExp t = ∑ k : Fin n, |f (x t) t k| ^ pExp := by
  unfold ldIntegrand; rfl

/-- Forward-time $p$-norm LD $\mathcal{L}_p^f(\mathbf{x}_0, t_0, \tau) =
\int_{t_0}^{t_0+\tau} \sum_k |f_k|^p \, dt$ (Appendix C, Eq. `eq:Mp_function`). -/
def forwardLD {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 τ : ℝ) : ℝ :=
  ∫ t in t0..(t0 + τ), ldIntegrand f x pExp t
theorem forwardLD_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 τ : ℝ) : forwardLD f x pExp t0 τ = ∫ t in t0..(t0 + τ), ldIntegrand f x pExp t := by
  unfold forwardLD; rfl

/-- Backward-time $p$-norm LD $\mathcal{L}_p^b(\mathbf{x}_0, t_0, \tau) =
\int_{t_0-\tau}^{t_0} \sum_k |f_k|^p \, dt$. -/
def backwardLD {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 τ : ℝ) : ℝ :=
  ∫ t in (t0 - τ)..t0, ldIntegrand f x pExp t
theorem backwardLD_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 τ : ℝ) :
    backwardLD f x pExp t0 τ = ∫ t in (t0 - τ)..t0, ldIntegrand f x pExp t := by
  unfold backwardLD; rfl

/-- Full two-sided $p$-norm LD $\mathcal{L}_p(\mathbf{x}_0, t_0, \tau) =
\int_{t_0-\tau}^{t_0+\tau} \sum_k |f_k|^p \, dt$ (Appendix C, Eq. `eq:Mp_function`). -/
def lagrangianDescriptor {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 τ : ℝ) : ℝ :=
  ∫ t in (t0 - τ)..(t0 + τ), ldIntegrand f x pExp t
theorem lagrangianDescriptor_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 τ : ℝ) :
    lagrangianDescriptor f x pExp t0 τ = ∫ t in (t0 - τ)..(t0 + τ), ldIntegrand f x pExp t := by
  unfold lagrangianDescriptor; rfl

/-- Standard exponent $p = 1/2 \in (0, 1]$ used in the $p$-(quasi)norm LD. -/
def ldStandardExp : ℝ := 1 / 2
theorem ldStandardExp_def : ldStandardExp = 1 / 2 := by unfold ldStandardExp; rfl
@[simp] theorem ldStandardExp_eq : ldStandardExp = 1 / 2 := by unfold ldStandardExp; rfl

theorem ldStandardExp_mem_Ioc : ldStandardExp ∈ Set.Ioc (0 : ℝ) 1 := by
  simp only [ldStandardExp_eq, Set.mem_Ioc]; constructor <;> norm_num

/-- Benchmark integration horizon $\tau = 10$ on $\Sigma_{X_s P_s}^+$ (`subsect:LD_delaytime`). -/
def ldBenchmarkHorizon : ℝ := 10
theorem ldBenchmarkHorizon_def : ldBenchmarkHorizon = 10 := by unfold ldBenchmarkHorizon; rfl
@[simp] theorem ldBenchmarkHorizon_eq : ldBenchmarkHorizon = 10 := by
  unfold ldBenchmarkHorizon; rfl
theorem ldBenchmarkHorizon_pos : 0 < ldBenchmarkHorizon := by
  simp only [ldBenchmarkHorizon_eq]; norm_num

/-! ### Core Analytical Properties of $\mathcal{L}_p, \mathcal{L}_p^f, \mathcal{L}_p^b$ -/

/-- Pointwise non-negativity of the $p$-norm Lagrangian descriptor integrand. -/
theorem ldIntegrand_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t : ℝ) : 0 ≤ ldIntegrand f x pExp t := by
  rw [ldIntegrand_def]; exact Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Continuity of the $p$-norm integrand where `t ↦ f (x t) t` is continuous and `0 ≤ pExp`. -/
theorem ldIntegrand_continuousOn {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp : ℝ} {s : Set ℝ} (hp : 0 ≤ pExp)
    (hf : ContinuousOn (fun t ↦ f (x t) t) s) : ContinuousOn (ldIntegrand f x pExp) s := by
  have heq : ldIntegrand f x pExp = fun t ↦ ∑ k : Fin n, |f (x t) t k| ^ pExp := by
    ext t; exact ldIntegrand_def f x pExp t
  rw [heq]
  refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) fun k s' hk ih ↦ ?_
  have hsum : (fun t ↦ ∑ j ∈ insert k s', |f (x t) t j| ^ pExp) =
      fun t ↦ |f (x t) t k| ^ pExp + ∑ j ∈ s', |f (x t) t j| ^ pExp := by
    ext t; exact Finset.sum_insert hk
  rw [hsum]
  exact (((continuous_apply k).comp_continuousOn hf).abs.rpow_const fun _ _ ↦ Or.inr hp).add ih

/-- Non-negativity of the forward Lagrangian descriptor $\mathcal{L}_p^f$ for $\tau \ge 0$. -/
theorem forwardLD_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ forwardLD f x pExp t0 τ := by
  rw [forwardLD_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ldIntegrand_nonneg f x pExp t

/-- Non-negativity of the backward Lagrangian descriptor $\mathcal{L}_p^b$ for $\tau \ge 0$. -/
theorem backwardLD_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ backwardLD f x pExp t0 τ := by
  rw [backwardLD_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ldIntegrand_nonneg f x pExp t

/-- Non-negativity of the full Lagrangian descriptor $\mathcal{L}_p$ for $\tau \ge 0$. -/
theorem lagrangianDescriptor_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ lagrangianDescriptor f x pExp t0 τ := by
  rw [lagrangianDescriptor_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ ldIntegrand_nonneg f x pExp t

/-- Additive decomposition $\mathcal{L}_p = \mathcal{L}_p^b + \mathcal{L}_p^f$ (Appendix C). -/
theorem lagrangianDescriptor_eq_backward_add_forward {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ)) (pExp t0 τ : ℝ)
    (hb : IntervalIntegrable (ldIntegrand f x pExp) MeasureTheory.volume (t0 - τ) t0)
    (hf : IntervalIntegrable (ldIntegrand f x pExp) MeasureTheory.volume t0 (t0 + τ)) :
    lagrangianDescriptor f x pExp t0 τ = backwardLD f x pExp t0 τ + forwardLD f x pExp t0 τ := by
  rw [lagrangianDescriptor_def, backwardLD_def, forwardLD_def]
  exact (intervalIntegral.integral_add_adjacent_intervals hb hf).symm

/-- Vanishing of the forward Lagrangian descriptor at $\tau = 0$. -/
@[simp] theorem forwardLD_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) : forwardLD f x pExp t0 0 = 0 := by
  rw [forwardLD_def, add_zero, intervalIntegral.integral_same]

/-- Vanishing of the backward Lagrangian descriptor at $\tau = 0$. -/
@[simp] theorem backwardLD_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) : backwardLD f x pExp t0 0 = 0 := by
  rw [backwardLD_def, sub_zero, intervalIntegral.integral_same]

/-- Vanishing of the full Lagrangian descriptor at $\tau = 0$. -/
@[simp] theorem lagrangianDescriptor_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 : ℝ) : lagrangianDescriptor f x pExp t0 0 = 0 := by
  rw [lagrangianDescriptor_def, sub_zero, add_zero, intervalIntegral.integral_same]

/-- Monotonicity of $\mathcal{L}_p^f$ in the integration horizon $0 \le \tau_1 \le \tau_2$. -/
theorem forwardLD_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) {τ₁ τ₂ : ℝ} (hτ1 : 0 ≤ τ₁) (hτ12 : τ₁ ≤ τ₂)
    (hint : IntervalIntegrable (ldIntegrand f x pExp) MeasureTheory.volume t0 (t0 + τ₂)) :
    forwardLD f x pExp t0 τ₁ ≤ forwardLD f x pExp t0 τ₂ := by
  rw [forwardLD_def, forwardLD_def]
  exact intervalIntegral.integral_mono_interval (le_refl t0) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t ↦ ldIntegrand_nonneg f x pExp t) hint

/-- Monotonicity of $\mathcal{L}_p^b$ in the integration horizon $0 \le \tau_1 \le \tau_2$. -/
theorem backwardLD_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
    (pExp t0 : ℝ) {τ₁ τ₂ : ℝ} (hτ1 : 0 ≤ τ₁) (hτ12 : τ₁ ≤ τ₂)
    (hint : IntervalIntegrable (ldIntegrand f x pExp) MeasureTheory.volume (t0 - τ₂) t0) :
    backwardLD f x pExp t0 τ₁ ≤ backwardLD f x pExp t0 τ₂ := by
  rw [backwardLD_def, backwardLD_def]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (le_refl t0)
    (Filter.Eventually.of_forall fun t ↦ ldIntegrand_nonneg f x pExp t) hint

/-- Monotonicity of $\mathcal{L}_p$ in the integration horizon $0 \le \tau_1 \le \tau_2$. -/
theorem lagrangianDescriptor_mono {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 : ℝ) {τ₁ τ₂ : ℝ} (hτ1 : 0 ≤ τ₁) (hτ12 : τ₁ ≤ τ₂)
    (hint : IntervalIntegrable (ldIntegrand f x pExp) MeasureTheory.volume (t0 - τ₂) (t0 + τ₂)) :
    lagrangianDescriptor f x pExp t0 τ₁ ≤ lagrangianDescriptor f x pExp t0 τ₂ := by
  rw [lagrangianDescriptor_def, lagrangianDescriptor_def]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t ↦ ldIntegrand_nonneg f x pExp t) hint

private theorem autonomous_shift_integral {n : ℕ} (f₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp a b s : ℝ) :
    (∫ t in a..b, ldIntegrand (fun y _ ↦ f₀ y) (fun u ↦ x (u + s)) pExp t) =
      ∫ t in (a + s)..(b + s), ldIntegrand (fun y _ ↦ f₀ y) x pExp t := by
  have h : (fun t ↦ ldIntegrand (fun y _ ↦ f₀ y) (fun u ↦ x (u + s)) pExp t) =
      fun t ↦ ldIntegrand (fun y _ ↦ f₀ y) x pExp (t + s) := by ext t; simp
  rw [h, intervalIntegral.integral_comp_add_right]

/-- Time-translation invariance of $\mathcal{L}_p^f$ for an autonomous vector field `f₀`. -/
theorem forwardLD_autonomous_shift {n : ℕ} (f₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 τ s : ℝ) :
    forwardLD (fun y _ ↦ f₀ y) (fun t ↦ x (t + s)) pExp t0 τ =
      forwardLD (fun y _ ↦ f₀ y) x pExp (t0 + s) τ := by
  rw [forwardLD_def, forwardLD_def, autonomous_shift_integral, add_right_comm]

/-- Time-translation invariance of $\mathcal{L}_p^b$ for an autonomous vector field `f₀`. -/
theorem backwardLD_autonomous_shift {n : ℕ} (f₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 τ s : ℝ) :
    backwardLD (fun y _ ↦ f₀ y) (fun t ↦ x (t + s)) pExp t0 τ =
      backwardLD (fun y _ ↦ f₀ y) x pExp (t0 + s) τ := by
  rw [backwardLD_def, backwardLD_def, autonomous_shift_integral, sub_add_eq_add_sub]

/-- Time-translation invariance of $\mathcal{L}_p$ for an autonomous vector field `f₀`. -/
theorem lagrangianDescriptor_autonomous_shift {n : ℕ} (f₀ : (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) (pExp t0 τ s : ℝ) :
    lagrangianDescriptor (fun y _ ↦ f₀ y) (fun t ↦ x (t + s)) pExp t0 τ =
      lagrangianDescriptor (fun y _ ↦ f₀ y) x pExp (t0 + s) τ := by
  rw [lagrangianDescriptor_def, lagrangianDescriptor_def, autonomous_shift_integral,
    sub_add_eq_add_sub, add_right_comm]

/-- Pointwise vanishing of the $p$-norm integrand when `0 < pExp` and `f (x t) t = 0`. -/
theorem ldIntegrand_eq_zero_of_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp t : ℝ} (hp : 0 < pExp) (hf : f (x t) t = 0) :
    ldIntegrand f x pExp t = 0 := by
  rw [ldIntegrand_def]; exact Finset.sum_eq_zero fun k _ ↦ by simp [congrFun hf k, ne_of_gt hp]

/-- Vanishing of $\mathcal{L}_p^f$ when `0 < pExp` and `f (x t) t = 0` on `uIcc t0 (t0 + τ)`. -/
theorem forwardLD_eq_zero_of_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp t0 τ : ℝ} (hp : 0 < pExp)
    (hf : ∀ t ∈ Set.uIcc t0 (t0 + τ), f (x t) t = 0) : forwardLD f x pExp t0 τ = 0 := by
  rw [forwardLD_def]
  have hcongr : Set.EqOn (ldIntegrand f x pExp) (fun _ ↦ (0 : ℝ)) (Set.uIcc t0 (t0 + τ)) :=
    fun t ht ↦ ldIntegrand_eq_zero_of_eq_zero hp (hf t ht)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Vanishing of $\mathcal{L}_p$ when `0 < pExp` and `f (x t) t = 0` on
`Set.uIcc (t0 - τ) (t0 + τ)`. -/
theorem lagrangianDescriptor_eq_zero_of_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp t0 τ : ℝ} (hp : 0 < pExp)
    (hf : ∀ t ∈ Set.uIcc (t0 - τ) (t0 + τ), f (x t) t = 0) :
    lagrangianDescriptor f x pExp t0 τ = 0 := by
  rw [lagrangianDescriptor_def]
  have hcongr :
      Set.EqOn (ldIntegrand f x pExp) (fun _ ↦ (0 : ℝ)) (Set.uIcc (t0 - τ) (t0 + τ)) :=
    fun t ht ↦ ldIntegrand_eq_zero_of_eq_zero hp (hf t ht)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Strict positivity of $\mathcal{L}_p^f$ along any continuous trajectory visiting at least one
non-equilibrium point on `[t0, t0 + τ]` with `0 < τ` (Appendix C, Eq. `eq:min_LD_manifolds`). -/
theorem forwardLD_pos_of_ne_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp t0 τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (ldIntegrand f x pExp) (Set.Icc t0 (t0 + τ)))
    (hne : ∃ t ∈ Set.Icc t0 (t0 + τ), f (x t) t ≠ 0) : 0 < forwardLD f x pExp t0 τ := by
  rcases hne with ⟨c, hc, hfc⟩
  rcases Function.ne_iff.mp hfc with ⟨k₀, hk₀⟩
  have hpow_pos : 0 < |f (x c) c k₀| ^ pExp := Real.rpow_pos_of_pos (abs_pos.mpr hk₀) pExp
  have hint_pos : 0 < ldIntegrand f x pExp c := by
    rw [ldIntegrand_def]
    exact lt_of_lt_of_le hpow_pos
      (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ k₀))
  rw [forwardLD_def]
  exact intervalIntegral.integral_pos (by linarith : t0 < t0 + τ) hcont
    (fun t _ ↦ ldIntegrand_nonneg f x pExp t) ⟨c, hc, hint_pos⟩

/-- Necessary and sufficient characterization of vanishing $\mathcal{L}_p^f$ on `[t0, t0 + τ]`
for `0 < τ` and `0 < pExp` (Appendix C, Eq. `eq:min_LD_manifolds`). -/
theorem forwardLD_eq_zero_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} {pExp t0 τ : ℝ} (hτ : 0 < τ) (hp : 0 < pExp)
    (hcont : ContinuousOn (ldIntegrand f x pExp) (Set.Icc t0 (t0 + τ))) :
    forwardLD f x pExp t0 τ = 0 ↔ ∀ t ∈ Set.Icc t0 (t0 + τ), f (x t) t = 0 := by
  constructor
  · intro hzero; by_contra! hne; have hpos := forwardLD_pos_of_ne_zero hτ hcont hne; linarith
  · intro h; refine forwardLD_eq_zero_of_eq_zero hp ?_; rwa [Set.uIcc_of_le (by linarith)]

/-- Global minimization of $\mathcal{L}_p^f$ at any equilibrium trajectory `x₀` for `τ ≥ 0` and
`0 < pExp` (Appendix C, Eq. `eq:min_LD_manifolds`). -/
theorem forwardLD_isMin_of_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x₀ : ℝ → (Fin n → ℝ)} {pExp t0 τ : ℝ} (hτ : 0 ≤ τ) (hp : 0 < pExp)
    (hf : ∀ t ∈ Set.uIcc t0 (t0 + τ), f (x₀ t) t = 0) (x : ℝ → (Fin n → ℝ)) :
    forwardLD f x₀ pExp t0 τ ≤ forwardLD f x pExp t0 τ := by
  rw [forwardLD_eq_zero_of_eq_zero hp hf]; exact forwardLD_nonneg f x pExp t0 hτ

/-! ### Specialization to the Three-DOF Double Proton Transfer Hamiltonian System -/

/-- Autonomous 6D Hamiltonian vector field on `Fin 6 → ℝ` ordered as
`(X_s, X_a, Y, P_s, P_a, P_y)` for 3-DOF DPT (Appendix B, Eq. `eqn:massscaled_vf3dof`). -/
def dptAutonomousField (p : DptParameters) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let Xs := v 0; let Xa := v 1; let Y := v 2; let Ps := v 3; let Pa := v 4; let Py := v 5
  let td := Y - p.lam / p.ωY ^ 2 * Xs ^ 2 - p.lam' / p.ωY ^ 2 * Xa ^ 2
  ![Ps + (p.massDiff / p.totalMass) * Pa, Pa + (p.massDiff / p.totalMass) * Ps, Py,
    -4 * (p.alphaBarS * (Xs ^ 3 - Xs * p.deltaXs ^ 2) + p.rBar * Xs * Xa ^ 2) +
      2 * p.lam * Xs * td,
    -4 * (p.alphaBarA * (Xa ^ 3 - Xa * p.deltaXa ^ 2) + p.rBar * Xa * Xs ^ 2) +
      2 * p.lam' * Xa * td,
    -p.ωY ^ 2 * td]

theorem dptAutonomousField_def (p : DptParameters) (v : Fin 6 → ℝ) :
    dptAutonomousField p v =
      let Xs := v 0; let Xa := v 1; let Y := v 2; let Ps := v 3; let Pa := v 4; let Py := v 5
      let td := Y - p.lam / p.ωY ^ 2 * Xs ^ 2 - p.lam' / p.ωY ^ 2 * Xa ^ 2
      ![Ps + (p.massDiff / p.totalMass) * Pa, Pa + (p.massDiff / p.totalMass) * Ps, Py,
        -4 * (p.alphaBarS * (Xs ^ 3 - Xs * p.deltaXs ^ 2) + p.rBar * Xs * Xa ^ 2) +
          2 * p.lam * Xs * td,
        -4 * (p.alphaBarA * (Xa ^ 3 - Xa * p.deltaXa ^ 2) + p.rBar * Xa * Xs ^ 2) +
          2 * p.lam' * Xa * td,
        -p.ωY ^ 2 * td] := by
  unfold dptAutonomousField; rfl

@[simp] theorem dptAutonomousField_apply_zero (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 0 = z.Ps + (p.massDiff / p.totalMass) * z.Pa := by
  cases p; cases z; rw [dptAutonomousField_def]; simp
@[simp] theorem dptAutonomousField_apply_one (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 1 = z.Pa + (p.massDiff / p.totalMass) * z.Ps := by
  cases p; cases z; rw [dptAutonomousField_def]; simp
@[simp] theorem dptAutonomousField_apply_two (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 2 = z.Py := by
  cases p; cases z; rw [dptAutonomousField_def]; simp
@[simp] theorem dptAutonomousField_apply_three (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 3 =
      -4 * (p.alphaBarS * (z.Xs ^ 3 - z.Xs * p.deltaXs ^ 2) + p.rBar * z.Xs * z.Xa ^ 2) +
        2 * p.lam * z.Xs *
          (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; rw [dptAutonomousField_def]; simp
@[simp] theorem dptAutonomousField_apply_four (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 4 =
      -4 * (p.alphaBarA * (z.Xa ^ 3 - z.Xa * p.deltaXa ^ 2) + p.rBar * z.Xa * z.Xs ^ 2) +
        2 * p.lam' * z.Xa *
          (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; rw [dptAutonomousField_def]; simp
@[simp] theorem dptAutonomousField_apply_five (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) 5 =
      -p.ωY ^ 2 * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * z.Xa ^ 2) := by
  cases p; cases z; rw [dptAutonomousField_def]; simp

/-- Exact identification between `dptAutonomousField` on `Fin 6 → ℝ` and `vectorField3D`. -/
theorem dptAutonomousField_eq_vectorField3D (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) = phasePointEquiv (vectorField3D p z) := by
  cases p; cases z; ext i; fin_cases i <;> simp

/-- Characterization of zeroes of `dptAutonomousField` in terms of `IsEquilibrium p z`. -/
theorem dptAutonomousField_eq_zero_iff_isEquilibrium (p : DptParameters) (z : PhasePoint) :
    dptAutonomousField p (phasePointEquiv z) = 0 ↔ IsEquilibrium p z := by
  rw [dptAutonomousField_eq_vectorField3D, isEquilibrium_iff, funext_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
      by simpa using h 3, by simpa using h 4, by simpa using h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5

/-- Global continuity of the polynomial vector field `dptAutonomousField p` on `Fin 6 → ℝ`. -/
theorem continuous_dptAutonomousField (p : DptParameters) :
    Continuous (dptAutonomousField p) := by
  refine continuous_pi fun k ↦ ?_
  fin_cases k <;> simp only [dptAutonomousField_def p] <;> fun_prop

/-- Forward-time $p$-norm LD $\mathcal{L}_{1/2}^f(\gamma, t_0, \tau)$ for the 3-DOF DPT system
(Section 3.4 and Appendix C, Eq. (C.3)). -/
def dptForwardLD (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) : ℝ :=
  forwardLD (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t)) (1 / 2) t0 τ
theorem dptForwardLD_def (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) :
    dptForwardLD p γ t0 τ = forwardLD (fun v _ ↦ dptAutonomousField p v)
      (fun t ↦ phasePointEquiv (γ t)) (1 / 2) t0 τ := by unfold dptForwardLD; rfl

/-- Backward-time $p$-norm LD $\mathcal{L}_{1/2}^b(\gamma, t_0, \tau)$ for 3-DOF DPT. -/
def dptBackwardLD (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) : ℝ :=
  backwardLD (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t)) (1 / 2) t0 τ
theorem dptBackwardLD_def (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) :
    dptBackwardLD p γ t0 τ = backwardLD (fun v _ ↦ dptAutonomousField p v)
      (fun t ↦ phasePointEquiv (γ t)) (1 / 2) t0 τ := by unfold dptBackwardLD; rfl

/-- Full two-sided $p$-norm LD $\mathcal{L}_{1/2}(\gamma, t_0, \tau)$ for the 3-DOF DPT system
(Appendix C, Eq. `eq:Mp_function`). -/
def dptLagrangianDescriptor (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) : ℝ :=
  lagrangianDescriptor (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t))
    (1 / 2) t0 τ
theorem dptLagrangianDescriptor_def (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ : ℝ) :
    dptLagrangianDescriptor p γ t0 τ = lagrangianDescriptor (fun v _ ↦ dptAutonomousField p v)
      (fun t ↦ phasePointEquiv (γ t)) (1 / 2) t0 τ := by
  unfold dptLagrangianDescriptor; rfl

/-- Section 3.4 forward LD on $\Sigma_{X_s P_s}^+$ at $t_0 = 0$ and $\tau = 10$
(`subsect:LD_delaytime`). -/
def dptSectionForwardLD (p : DptParameters) (γ : ℝ → PhasePoint) : ℝ :=
  dptForwardLD p γ 0 ldBenchmarkHorizon
theorem dptSectionForwardLD_def (p : DptParameters) (γ : ℝ → PhasePoint) :
    dptSectionForwardLD p γ = dptForwardLD p γ 0 ldBenchmarkHorizon := by
  unfold dptSectionForwardLD; rfl

/-- Non-negativity of `dptForwardLD`, `dptBackwardLD`, and `dptLagrangianDescriptor` for
`τ ≥ 0`. -/
theorem dptForwardLD_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) (t0 : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 ≤ dptForwardLD p γ t0 τ := by
  rw [dptForwardLD_def]; exact forwardLD_nonneg _ _ _ _ hτ

theorem dptBackwardLD_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) (t0 : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 ≤ dptBackwardLD p γ t0 τ := by
  rw [dptBackwardLD_def]; exact backwardLD_nonneg _ _ _ _ hτ

theorem dptLagrangianDescriptor_nonneg (p : DptParameters) (γ : ℝ → PhasePoint) (t0 : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : 0 ≤ dptLagrangianDescriptor p γ t0 τ := by
  rw [dptLagrangianDescriptor_def]; exact lagrangianDescriptor_nonneg _ _ _ _ hτ

/-- Decomposition $\mathcal{L}_{1/2} = \mathcal{L}_{1/2}^b + \mathcal{L}_{1/2}^f$ for the 3-DOF
DPT system. -/
theorem dptLagrangianDescriptor_eq_backward_add_forward (p : DptParameters) (γ : ℝ → PhasePoint)
    (t0 τ : ℝ)
    (hb : IntervalIntegrable
      (ldIntegrand (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t)) (1 / 2))
      MeasureTheory.volume (t0 - τ) t0)
    (hf : IntervalIntegrable
      (ldIntegrand (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t)) (1 / 2))
      MeasureTheory.volume t0 (t0 + τ)) :
    dptLagrangianDescriptor p γ t0 τ = dptBackwardLD p γ t0 τ + dptForwardLD p γ t0 τ := by
  rw [dptLagrangianDescriptor_def, dptBackwardLD_def, dptForwardLD_def]
  exact lagrangianDescriptor_eq_backward_add_forward _ _ _ _ _ hb hf

/-- Time-shift invariance of the 3-DOF DPT forward Lagrangian descriptor. -/
theorem dptForwardLD_autonomous_shift (p : DptParameters) (γ : ℝ → PhasePoint) (t0 τ s : ℝ) :
    dptForwardLD p (fun t ↦ γ (t + s)) t0 τ = dptForwardLD p γ (t0 + s) τ := by
  rw [dptForwardLD_def, dptForwardLD_def]
  exact forwardLD_autonomous_shift (dptAutonomousField p) (fun t ↦ phasePointEquiv (γ t))
    (1 / 2) t0 τ s

/-! ### Equilibrium Vanishing, Strict Positivity Off Equilibria, and All Nine Equilibria -/

/-- Vanishing of `dptForwardLD` along any stationary equilibrium `IsEquilibrium p z₀`. -/
theorem dptForwardLD_eq_zero_of_isEquilibrium {p : DptParameters} {z₀ : PhasePoint}
    (heq : IsEquilibrium p z₀) (t0 τ : ℝ) : dptForwardLD p (fun _ ↦ z₀) t0 τ = 0 := by
  rw [dptForwardLD_def]
  exact forwardLD_eq_zero_of_eq_zero (by norm_num) fun _ _ ↦
    (dptAutonomousField_eq_zero_iff_isEquilibrium p z₀).mpr heq

/-- Vanishing of `dptLagrangianDescriptor` along any equilibrium `IsEquilibrium p z₀`. -/
theorem dptLagrangianDescriptor_eq_zero_of_isEquilibrium {p : DptParameters} {z₀ : PhasePoint}
    (heq : IsEquilibrium p z₀) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ z₀) t0 τ = 0 := by
  rw [dptLagrangianDescriptor_def]
  exact lagrangianDescriptor_eq_zero_of_eq_zero (by norm_num) fun _ _ ↦
    (dptAutonomousField_eq_zero_iff_isEquilibrium p z₀).mpr heq

/-- Strict positivity of `dptForwardLD` for `0 < τ` whenever `γ` is continuous on `[t0, t0 + τ]`
and visits at least one non-equilibrium point (Appendix C, Eq. `eq:min_LD_manifolds`). -/
theorem dptForwardLD_pos_of_not_isEquilibrium {p : DptParameters} {γ : ℝ → PhasePoint}
    {t0 τ : ℝ} (hτ : 0 < τ)
    (hcont : ContinuousOn (fun t ↦ phasePointEquiv (γ t)) (Set.Icc t0 (t0 + τ)))
    (hne : ∃ t ∈ Set.Icc t0 (t0 + τ), ¬ IsEquilibrium p (γ t)) :
    0 < dptForwardLD p γ t0 τ := by
  rw [dptForwardLD_def]
  have hint : ContinuousOn
      (ldIntegrand (fun v _ ↦ dptAutonomousField p v) (fun t ↦ phasePointEquiv (γ t)) (1 / 2))
      (Set.Icc t0 (t0 + τ)) :=
    ldIntegrand_continuousOn (by norm_num)
      ((continuous_dptAutonomousField p).comp_continuousOn hcont)
  rcases hne with ⟨t, ht, hne_t⟩
  have hfne : dptAutonomousField p (phasePointEquiv (γ t)) ≠ 0 := by
    rwa [ne_eq, dptAutonomousField_eq_zero_iff_isEquilibrium]
  exact forwardLD_pos_of_ne_zero hτ hint ⟨t, ht, hfne⟩

/-- Vanishing and global minimization of the LD functionals at `index2Saddle p`
(Appendix C, Eq. `eq:min_LD_manifolds`). -/
theorem dptForwardLD_index2Saddle_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ index2Saddle p) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (index2Saddle_isEquilibrium p) t0 τ

theorem dptLagrangianDescriptor_index2Saddle_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ index2Saddle p) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium (index2Saddle_isEquilibrium p) t0 τ

theorem dptSectionForwardLD_index2Saddle_eq_zero (p : DptParameters) :
    dptSectionForwardLD p (fun _ ↦ index2Saddle p) = 0 := by
  rw [dptSectionForwardLD_def]; exact dptForwardLD_index2Saddle_eq_zero p 0 ldBenchmarkHorizon

theorem dptForwardLD_index2Saddle_isMin (p : DptParameters) (t0 : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (γ : ℝ → PhasePoint) :
    dptForwardLD p (fun _ ↦ index2Saddle p) t0 τ ≤ dptForwardLD p γ t0 τ := by
  rw [dptForwardLD_index2Saddle_eq_zero]; exact dptForwardLD_nonneg p γ t0 hτ

/-- Vanishing of forward and two-sided LDs at the reactant and product minima. -/
theorem dptForwardLD_reactantMin_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ reactantMin p) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (reactantMin_isEquilibrium p) t0 τ

theorem dptLagrangianDescriptor_reactantMin_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ reactantMin p) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium (reactantMin_isEquilibrium p) t0 τ

theorem dptForwardLD_productMin_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ productMin p) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (productMin_isEquilibrium p) t0 τ

theorem dptLagrangianDescriptor_productMin_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ productMin p) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium (productMin_isEquilibrium p) t0 τ

/-- Vanishing of forward and two-sided LDs at the two intermediate minima `I_1` and `I_2`. -/
theorem dptForwardLD_intermediateMin1_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ intermediateMin1 p) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (intermediateMin1_isEquilibrium p) t0 τ

theorem dptLagrangianDescriptor_intermediateMin1_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ intermediateMin1 p) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium (intermediateMin1_isEquilibrium p) t0 τ

theorem dptForwardLD_intermediateMin2_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ intermediateMin2 p) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (intermediateMin2_isEquilibrium p) t0 τ

theorem dptLagrangianDescriptor_intermediateMin2_eq_zero (p : DptParameters) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ intermediateMin2 p) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium (intermediateMin2_isEquilibrium p) t0 τ

/-- Vanishing of forward and two-sided LDs at all four index-1 saddles `index1Saddle p σs σa`. -/
theorem dptForwardLD_index1Saddle_eq_zero {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) (t0 τ : ℝ) :
    dptForwardLD p (fun _ ↦ index1Saddle p σs σa) t0 τ = 0 :=
  dptForwardLD_eq_zero_of_isEquilibrium (index1Saddle_isEquilibrium ha hD hσs hσa) t0 τ

theorem dptLagrangianDescriptor_index1Saddle_eq_zero {p : DptParameters} (ha : p.IsAdmissible)
    (hD : 2 * p.G - 1 < p.D) {σs σa : ℝ} (hσs : σs ^ 2 = 1) (hσa : σa ^ 2 = 1) (t0 τ : ℝ) :
    dptLagrangianDescriptor p (fun _ ↦ index1Saddle p σs σa) t0 τ = 0 :=
  dptLagrangianDescriptor_eq_zero_of_isEquilibrium
    (index1Saddle_isEquilibrium ha hD hσs hσa) t0 τ

/-! ### Time-Reversal Symmetry and Forward/Backward LD Duality -/

/-- Classical time-reversal involution `(X_s, X_a, Y, P_s, P_a, P_y) ↦
(X_s, X_a, Y, -P_s, -P_a, -P_y)` negating conjugate momenta. -/
def timeReverse (z : PhasePoint) : PhasePoint := ⟨z.Xs, z.Xa, z.Y, -z.Ps, -z.Pa, -z.Py⟩

theorem timeReverse_def (z : PhasePoint) :
    timeReverse z = ⟨z.Xs, z.Xa, z.Y, -z.Ps, -z.Pa, -z.Py⟩ := by
  cases z; unfold timeReverse; rfl

@[simp] theorem timeReverse_Xs (z : PhasePoint) : (timeReverse z).Xs = z.Xs := by
  cases z; unfold timeReverse; rfl
@[simp] theorem timeReverse_Xa (z : PhasePoint) : (timeReverse z).Xa = z.Xa := by
  cases z; unfold timeReverse; rfl
@[simp] theorem timeReverse_Y (z : PhasePoint) : (timeReverse z).Y = z.Y := by
  cases z; unfold timeReverse; rfl
@[simp] theorem timeReverse_Ps (z : PhasePoint) : (timeReverse z).Ps = -z.Ps := by
  cases z; unfold timeReverse; rfl
@[simp] theorem timeReverse_Pa (z : PhasePoint) : (timeReverse z).Pa = -z.Pa := by
  cases z; unfold timeReverse; rfl
@[simp] theorem timeReverse_Py (z : PhasePoint) : (timeReverse z).Py = -z.Py := by
  cases z; unfold timeReverse; rfl

/-- Time-reversal invariance of the 3-DOF Hamiltonian `ham3D`. -/
theorem ham3D_timeReverse (p : DptParameters) (z : PhasePoint) :
    ham3D p (timeReverse z) = ham3D p z := by
  simp only [ham3D_def, timeReverse_Xs, timeReverse_Xa, timeReverse_Y,
    timeReverse_Ps, timeReverse_Pa, timeReverse_Py, neg_sq]

/-- Under time reversal, `dptAutonomousField` negates `(Ẋ_s, Ẋ_a, Ẏ)` and preserves
`(Ṗ_s, Ṗ_a, Ṗ_y)` (holding for all `p : DptParameters`, including `p.IsSymmetricMass`). -/
theorem dptAutonomousField_timeReverse (p : DptParameters) (z : PhasePoint) :
    let v := dptAutonomousField p (phasePointEquiv z)
    dptAutonomousField p (phasePointEquiv (timeReverse z)) =
      ![-(v 0), -(v 1), -(v 2), v 3, v 4, v 5] := by
  intro v; ext i; fin_cases i <;> simp [v] <;> ring

/-- Pointwise invariance of the LD integrand under `timeReverse`. -/
theorem ldIntegrand_dptAutonomousField_timeReverse (p : DptParameters) (γ : ℝ → PhasePoint)
    (pExp t : ℝ) :
    ldIntegrand (fun v _ ↦ dptAutonomousField p v)
        (fun s ↦ phasePointEquiv (timeReverse (γ s))) pExp t =
      ldIntegrand (fun v _ ↦ dptAutonomousField p v) (fun s ↦ phasePointEquiv (γ s)) pExp t := by
  rw [ldIntegrand_def, ldIntegrand_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dptAutonomousField_timeReverse p]
  fin_cases k <;> dsimp <;> rw [abs_neg]

/-- Duality between backward and forward Lagrangian descriptors under time reversal:
$\mathcal{L}_{1/2}^b(\gamma, t_0, \tau) = \mathcal{L}_{1/2}^f(t \mapsto \mathcal{R}(\gamma(-t)),
-t_0, \tau)$ (holding for all `p : DptParameters`, including `p.IsSymmetricMass`). -/
theorem dptBackwardLD_eq_forwardLD_timeReverse (p : DptParameters) (γ : ℝ → PhasePoint)
    (t0 τ : ℝ) :
    dptBackwardLD p γ t0 τ = dptForwardLD p (fun t ↦ timeReverse (γ (-t))) (-t0) τ := by
  rw [dptBackwardLD_def, backwardLD_def, dptForwardLD_def, forwardLD_def]
  have hint :
      (fun t ↦ ldIntegrand (fun v _ ↦ dptAutonomousField p v)
        (fun s ↦ phasePointEquiv (timeReverse (γ (-s)))) (1 / 2) t) =
      fun t ↦ ldIntegrand (fun v _ ↦ dptAutonomousField p v)
        (fun s ↦ phasePointEquiv (γ s)) (1 / 2) (-t) := by
    ext t
    simpa only [ldIntegrand_apply] using
      ldIntegrand_dptAutonomousField_timeReverse p γ (1 / 2) (-t)
  have ha : -(-t0 + τ) = t0 - τ := by ring
  rw [hint, intervalIntegral.integral_comp_neg, ha, neg_neg]

/-! ### Exact Invariant `(Y, P_y)` Center-Manifold Trajectory and LD Evaluation -/

/-- Exact harmonic periodic orbit in the invariant `(Y, P_y)` center manifold of `index2Saddle p`
with amplitude `A : ℝ`: `(0, 0, A cos(ω_Y t), 0, 0, -A ω_Y sin(ω_Y t))`. -/
def centerModeTraj (p : DptParameters) (A t : ℝ) : PhasePoint :=
  ⟨0, 0, A * Real.cos (p.ωY * t), 0, 0, -A * p.ωY * Real.sin (p.ωY * t)⟩

theorem centerModeTraj_def (p : DptParameters) (A t : ℝ) :
    centerModeTraj p A t =
      ⟨0, 0, A * Real.cos (p.ωY * t), 0, 0, -A * p.ωY * Real.sin (p.ωY * t)⟩ := by
  cases p; unfold centerModeTraj; rfl

@[simp] theorem centerModeTraj_Xs (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Xs = 0 := by cases p; unfold centerModeTraj; rfl
@[simp] theorem centerModeTraj_Xa (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Xa = 0 := by cases p; unfold centerModeTraj; rfl
@[simp] theorem centerModeTraj_Y (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Y = A * Real.cos (p.ωY * t) := by cases p; unfold centerModeTraj; rfl
@[simp] theorem centerModeTraj_Ps (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Ps = 0 := by cases p; unfold centerModeTraj; rfl
@[simp] theorem centerModeTraj_Pa (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Pa = 0 := by cases p; unfold centerModeTraj; rfl
@[simp] theorem centerModeTraj_Py (p : DptParameters) (A t : ℝ) :
    (centerModeTraj p A t).Py = -A * p.ωY * Real.sin (p.ωY * t) := by
  cases p; unfold centerModeTraj; rfl

/-- At zero amplitude `A = 0`, `centerModeTraj p 0 t` reduces to `index2Saddle p`. -/
theorem centerModeTraj_zero (p : DptParameters) (t : ℝ) :
    centerModeTraj p 0 t = index2Saddle p := by
  ext <;> simp [centerModeTraj_def p, index2Saddle_def p]

/-- Exact global ODE solution verification: for all coupling strengths `(lam, lam')`,
`centerModeTraj p A` is an integral curve of `vectorField3D p`. -/
theorem hasDerivAt_centerModeTraj (p : DptParameters) (A t : ℝ) :
    HasDerivAt (fun s ↦ phasePointEquiv (centerModeTraj p A s))
      (phasePointEquiv (vectorField3D p (centerModeTraj p A t))) t := by
  rw [hasDerivAt_pi]
  intro i
  have hωt : HasDerivAt (fun s : ℝ ↦ p.ωY * s) p.ωY t := by
    simpa using (hasDerivAt_id' t).const_mul p.ωY
  fin_cases i <;> dsimp
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have hf : (fun s ↦ phasePointEquiv (centerModeTraj p A s) 2) =
        fun s ↦ A * Real.cos (p.ωY * s) := by ext s; simp
    have hd : phasePointEquiv (vectorField3D p (centerModeTraj p A t)) 2 =
        A * (-Real.sin (p.ωY * t) * p.ωY) := by simp; ring
    rw [hf, hd]
    exact ((Real.hasDerivAt_cos (p.ωY * t)).comp t hωt).const_mul A
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have hf : (fun s ↦ phasePointEquiv (centerModeTraj p A s) 5) =
        fun s ↦ -A * p.ωY * Real.sin (p.ωY * s) := by ext s; simp
    have hd : phasePointEquiv (vectorField3D p (centerModeTraj p A t)) 5 =
        (-A * p.ωY) * (Real.cos (p.ωY * t) * p.ωY) := by simp; ring
    rw [hf, hd]
    exact ((Real.hasDerivAt_sin (p.ωY * t)).comp t hωt).const_mul (-A * p.ωY)

/-- Exact energy conservation along `centerModeTraj p A`:
`H(centerModeTraj p A t) = 1 + (A * p.ωY)^2 / 2`. -/
theorem ham3D_centerModeTraj (p : DptParameters) (A t : ℝ) :
    ham3D p (centerModeTraj p A t) = 1 + (A * p.ωY) ^ 2 / 2 := by
  simp only [ham3D_def, potential3D_def, potential2D_def, centerModeTraj_Xs, centerModeTraj_Xa,
    centerModeTraj_Y, centerModeTraj_Ps, centerModeTraj_Pa, centerModeTraj_Py,
    DptParameters.energyShift_eq]
  have htrig : Real.cos (p.ωY * t) ^ 2 + Real.sin (p.ωY * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (p.ωY * t)
  have hrhs : 1 + (A * p.ωY) ^ 2 / 2 =
      1 + (A * p.ωY) ^ 2 / 2 * (Real.cos (p.ωY * t) ^ 2 + Real.sin (p.ωY * t) ^ 2) := by
    rw [htrig, mul_one]
  rw [hrhs]; ring

/-- Any non-trivial `(Y, P_y)` center-manifold oscillation (`A ≠ 0`, `0 < ω_Y`) has strictly
positive Section 3.4 forward Lagrangian descriptor. -/
theorem dptSectionForwardLD_centerModeTraj_pos {p : DptParameters} {A : ℝ}
    (hA : A ≠ 0) (hω : 0 < p.ωY) : 0 < dptSectionForwardLD p (centerModeTraj p A) := by
  rw [dptSectionForwardLD_def]
  have hcont : Continuous (fun t ↦ phasePointEquiv (centerModeTraj p A t)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_centerModeTraj p A t).differentiableAt.continuousAt
  refine dptForwardLD_pos_of_not_isEquilibrium ldBenchmarkHorizon_pos hcont.continuousOn ?_
  refine ⟨0, ⟨le_rfl, by linarith [ldBenchmarkHorizon_pos]⟩, ?_⟩
  intro heq
  rw [isEquilibrium_iff] at heq
  have hPy := heq.2.2.2.2.2
  simp only [vectorField3D_Py, centerModeTraj_Xs, centerModeTraj_Xa, centerModeTraj_Y,
    mul_zero, Real.cos_zero, mul_one] at hPy
  have hne : -p.ωY ^ 2 * A ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hω))) hA
  exact hne (by rw [← hPy]; ring)

/-! ### Reactant-Side Poincaré Section $\Sigma_{X_s P_s}^+$ (Section 3.4) -/

/-- Reactant-side restriction `X_s ≤ 0` of the 2D Poincaré section `Σ_{X_s P_s}^+` at energy `E`
(Section 3.4, `subsect:LD_delaytime`). -/
def poincareSectionReactantSide (p : DptParameters) (E : ℝ) : Set PhasePoint :=
  { z ∈ poincareSectionPlus p E | z.Xs ≤ 0 }

theorem poincareSectionReactantSide_def (p : DptParameters) (E : ℝ) :
    poincareSectionReactantSide p E = { z ∈ poincareSectionPlus p E | z.Xs ≤ 0 } := by
  cases p; unfold poincareSectionReactantSide; rfl

@[simp] theorem mem_poincareSectionReactantSide_iff (p : DptParameters) (E : ℝ)
    (z : PhasePoint) :
    z ∈ poincareSectionReactantSide p E ↔ z ∈ poincareSectionPlus p E ∧ z.Xs ≤ 0 := by
  cases z; rw [poincareSectionReactantSide_def p, Set.mem_sep_iff]

/-- Inclusion of `poincareSectionReactantSide` inside `poincareSectionPlus`. -/
theorem poincareSectionReactantSide_subset_poincareSectionPlus (p : DptParameters) (E : ℝ) :
    poincareSectionReactantSide p E ⊆ poincareSectionPlus p E :=
  fun _ hz ↦ ((mem_poincareSectionReactantSide_iff p E _).mp hz).1

/-- At `(X_s, P_s) = (-1, 0)` and `E = 1.1`, `sectionLift` lies in the reactant-side Poincaré
section `poincareSectionReactantSide benchmarkParameters (11 / 10)`. -/
theorem benchmark_sectionLift_neg_one_mem_reactantSide :
    sectionLift benchmarkParameters (11 / 10) (-1) 0 ∈
      poincareSectionReactantSide benchmarkParameters (11 / 10) := by
  rw [mem_poincareSectionReactantSide_iff]
  refine ⟨benchmark_sectionLift_neg_one_mem, ?_⟩
  rw [sectionLift_def]; norm_num

end

end

end Papers.arxiv_2108_02398
