module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.NhdsSet

/-!
# Invariance Principle for Discrete-Time Stochastic Systems

This module formalizes Section II.A ("Invariance principle for stochastic systems", lines 327–371)
and Appendix A ("Proof of Lemma 1", lines 1450–1473) of Silun Zhang, Thomas Ohlson Timoudas, and
Munther Dahleh, *"Network Consensus with Privacy: A Secret Sharing Method"* (`arXiv:2103.03432v1`),
under standard Lean axioms, together with the random linear operator and simultaneous subspace
quadratic contraction theorems used in Section V and a non-degenerate joint-hypothesis witness on
$\mathbb{R}^2$ (the three genuine-carrier counterexamples on $\mathbb{R}^1$ live in
`Papers.«arxiv-2103.03432».StochasticInvarianceCounterexamples`).

## Main declarations

* `Papers.«arxiv-2103.03432».stochTrajectory`, `Papers.«arxiv-2103.03432».linearStochTrajectory`,
  `Papers.«arxiv-2103.03432».linearStochTrajectory_add`,
  `Papers.«arxiv-2103.03432».linearStochTrajectory_smul`,
  `Papers.«arxiv-2103.03432».linearStochTrajectory_mem_submodule`: stochastic and random linear
  trajectories, linearity in the initial state, and subspace invariance.
* `Papers.«arxiv-2103.03432».lyapunovZeroSet`, `Papers.«arxiv-2103.03432».lyapunovTargetSet`,
  `Papers.«arxiv-2103.03432».IsRadiallyUnbounded`,
  `Papers.«arxiv-2103.03432».IsRadiallyUnbounded.isCompact_sep`: zero sets $\mathcal{M}_t$, target
  set $\mathcal{M}$, radial unboundedness, and properness on closed subsets.
* `Papers.«arxiv-2103.03432».ae_tendsto_zero_of_step_le`,
  `Papers.«arxiv-2103.03432».tendsto_infDist_zero_of_tendsto_zero`,
  `Papers.«arxiv-2103.03432».ae_tendsto_infDist_zero_of_step_le`,
  `Papers.«arxiv-2103.03432».ae_tendsto_infDist_lyapunovTargetSet_of_step_le`,
  `Papers.«arxiv-2103.03432».integral_comp_eq_integral_map_of_indepFun`,
  `Papers.«arxiv-2103.03432».integral_comp_le_mul_integral_of_indepFun`,
  `Papers.«arxiv-2103.03432».ae_tendsto_infDist_lyapunovTargetSet_stochTrajectory_of_cond_le`,
  `Papers.«arxiv-2103.03432».lemma_invariance_sto_system`,
  `Papers.«arxiv-2103.03432».lemma_invariance_sto_system_const`,
  `Papers.«arxiv-2103.03432».lemma_invariance_sto_system_submodule`,
  `Papers.«arxiv-2103.03432».lemma_invariance_sto_system_nondegenerate_witness`:
  geometric $L^1$ decay, $\omega$-limit inclusion, stochastic invariance under mutual noise
  independence without auxiliary trajectory-integrability assumptions, finite-dimensional linear
  subspace specialization, and an unconditional non-degenerate witness on $\mathbb{R}^2$.
* `Papers.«arxiv-2103.03432».ae_tendsto_zero_of_norm_sq_contraction`,
  `Papers.«arxiv-2103.03432».ae_tendsto_zero_of_quadratic_contraction`,
  `Papers.«arxiv-2103.03432».ae_forall_subspace_tendsto_zero_of_ae_tendsto_zero`,
  `Papers.«arxiv-2103.03432».ae_forall_subspace_tendsto_zero_of_linear_contraction`: pointwise and
  simultaneous subspace almost-sure convergence under quadratic contraction.

## Source correspondence

* Equation (1) (`\label{eq:stoch_system}`, lines 331–336): `stochTrajectory`,
  `stochTrajectory_mem`, `linearStochTrajectory`.
* Radial unboundedness and $\mathcal{M}$ (lines 345–355, 365–367, 1452–1453): `lyapunovZeroSet`,
  `lyapunovTargetSet`, `IsRadiallyUnbounded`, `IsRadiallyUnbounded.isCompact_sep`.
* Lemma 1 (`\label{lem:invariance_sto_system}`, lines 357–371) and Appendix A
  (`\label{sec:appendix_proof}`, lines 1450–1473): `ae_tendsto_zero_of_step_le`,
  `isBounded_range_of_tendsto_zero`, `mapClusterPt_mem_zeroSet_of_tendsto_zero`,
  `tendsto_infDist_zero_of_tendsto_zero`, `ae_tendsto_infDist_zero_of_step_le`,
  `ae_tendsto_infDist_lyapunovTargetSet_of_step_le`,
  `ae_tendsto_infDist_lyapunovTargetSet_stochTrajectory_of_cond_le`,
  `lemma_invariance_sto_system`, `lemma_invariance_sto_system_const`,
  `lemma_invariance_sto_system_submodule`, `lemma_invariance_sto_system_nondegenerate_witness`.
* Section V quadratic disagreement contraction (lines 1063–1105, 1312–1333):
  `ae_tendsto_zero_of_quadratic_contraction`,
  `ae_forall_subspace_tendsto_zero_of_linear_contraction`.

## Formalization notes

In `arXiv:2103.03432v1`, Section II.A (lines 331–368) and Appendix A (`\label{sec:appendix_proof}`,
lines 1452, 1465–1470) state Lemma 1 (`\label{lem:invariance_sto_system}`) under pairwise
independence of $(w_t)_{t \ge 0}$ ($w_i \perp w_j$ for $i \ne j$, line 336) for an arbitrary
Borel-measurable sequence $\{V_t\}_{t \ge 0}$ that is radially unbounded at each fixed
$t \in \mathbb{N}$ (lines 345–350). Three standard hypotheses are required (each witnessed
necessary on $\mathcal{S} = \mathbb{R}^1$ in
`Papers.«arxiv-2103.03432».StochasticInvarianceCounterexamples`):
1. **Uniform lower dominance in $t$** ($W_0(x) \le V_t(x)$ by a time-independent radially unbounded
   function with matching zero set): `lemma1_counterexample_time_varying_decay`.
2. **Continuity on $\mathcal{S}$**: `lemma1_counterexample_discontinuous_borel`.
3. **Mutual independence of $(w_t)_{t \in \mathbb{N}}$** (`iIndepFun w μ`, as in Zhang–Hu–Hu 2016
   Prop. 3.1): `lemma1_counterexample_pairwise_indep`.

Both Section V applications (Propositions 9 and 12, lines 1063 and 1313) use the time-invariant
continuous polynomial $V(z) = z^T z$ and mutually independent channel selections
(`iIndepFun_handshakeSample`), satisfying all three conditions.
-/

public section

namespace Papers.arxiv_2103_03432

open Filter Finset MeasureTheory Metric Set ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Discrete-time stochastic dynamical systems -/

section StochTrajectory

variable {Ω E W R : Type*}

/-- Trajectory of the discrete-time stochastic system $x(t+1, \omega) = F(x(t, \omega),
w_t(\omega))$ with deterministic initial state $x(0, \omega) = x_0$. -/
def stochTrajectory (F : E → W → E) (x₀ : E) (w : ℕ → Ω → W) : ℕ → Ω → E
  | 0, _ => x₀
  | t + 1, ω => F (stochTrajectory F x₀ w t ω) (w t ω)

theorem stochTrajectory_def (F : E → W → E) (x₀ : E) (w : ℕ → Ω → W) (t : ℕ) (ω : Ω) :
    stochTrajectory F x₀ w t ω = Nat.rec x₀ (fun k xk ↦ F xk (w k ω)) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x ↦ F x (w t ω)) ih

@[simp, grind =]
theorem stochTrajectory_zero (F : E → W → E) (x₀ : E) (w : ℕ → Ω → W) (ω : Ω) :
    stochTrajectory F x₀ w 0 ω = x₀ := by rfl

@[simp, grind =]
theorem stochTrajectory_succ (F : E → W → E) (x₀ : E) (w : ℕ → Ω → W) (t : ℕ) (ω : Ω) :
    stochTrajectory F x₀ w (t + 1) ω = F (stochTrajectory F x₀ w t ω) (w t ω) := by rfl

/-- Subset invariance for `stochTrajectory` under a globally invariant transition map $F$. -/
theorem stochTrajectory_mem {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W} {S : Set E}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S) (t : ℕ) (ω : Ω) :
    stochTrajectory F x₀ w t ω ∈ S := by
  induction t with
  | zero => exact hS₀
  | succ t ih => exact hFS (stochTrajectory F x₀ w t ω) ih (w t ω)

/-- Sample-path subset invariance for `stochTrajectory` along realized noise $w_t(\omega)$. -/
theorem stochTrajectory_mem_of_step {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W} {S : Set E}
    (hS₀ : x₀ ∈ S) (hFS : ∀ t ω, ∀ x ∈ S, F x (w t ω) ∈ S) (t : ℕ) (ω : Ω) :
    stochTrajectory F x₀ w t ω ∈ S := by
  induction t with
  | zero => exact hS₀
  | succ t ih => exact hFS t ω (stochTrajectory F x₀ w t ω) ih

section Linear

variable [Semiring R] [AddCommMonoid E] [Module R E]

/-- Random linear operator trajectory $x(t+1, \omega) = A(t, \omega)(x(t, \omega))$ from $x_0$. -/
def linearStochTrajectory (A : ℕ → Ω → E →ₗ[R] E) (x₀ : E) : ℕ → Ω → E :=
  stochTrajectory (fun x L ↦ L x) x₀ A

theorem linearStochTrajectory_def (A : ℕ → Ω → E →ₗ[R] E) (x₀ : E) :
    linearStochTrajectory A x₀ = stochTrajectory (fun x L ↦ L x) x₀ A := by rfl

@[simp, grind =]
theorem linearStochTrajectory_zero (A : ℕ → Ω → E →ₗ[R] E) (x₀ : E) (ω : Ω) :
    linearStochTrajectory A x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem linearStochTrajectory_succ (A : ℕ → Ω → E →ₗ[R] E) (x₀ : E) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A x₀ (t + 1) ω = A t ω (linearStochTrajectory A x₀ t ω) := by rfl

@[simp, grind =]
theorem linearStochTrajectory_zero_left (A : ℕ → Ω → E →ₗ[R] E) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A 0 t ω = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Additivity of `linearStochTrajectory` in the initial state $x_0$. -/
theorem linearStochTrajectory_add (A : ℕ → Ω → E →ₗ[R] E) (x₀ y₀ : E) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A (x₀ + y₀) t ω =
      linearStochTrajectory A x₀ t ω + linearStochTrajectory A y₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Scalar homogeneity of `linearStochTrajectory` in the initial state $x_0$. -/
theorem linearStochTrajectory_smul (A : ℕ → Ω → E →ₗ[R] E) (r : R) (x₀ : E) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A (r • x₀) t ω = r • linearStochTrajectory A x₀ t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Subset invariance for `linearStochTrajectory`. -/
theorem linearStochTrajectory_mem {A : ℕ → Ω → E →ₗ[R] E} {x₀ : E} {S : Set E}
    (hS₀ : x₀ ∈ S) (hAS : ∀ t ω, ∀ x ∈ S, A t ω x ∈ S) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A x₀ t ω ∈ S :=
  stochTrajectory_mem_of_step hS₀ hAS t ω

/-- Submodule invariance for `linearStochTrajectory`. -/
theorem linearStochTrajectory_mem_submodule {A : ℕ → Ω → E →ₗ[R] E} {x₀ : E} {S : Submodule R E}
    (hS₀ : x₀ ∈ S) (hAS : ∀ t ω, ∀ x ∈ S, A t ω x ∈ S) (t : ℕ) (ω : Ω) :
    linearStochTrajectory A x₀ t ω ∈ S :=
  linearStochTrajectory_mem hS₀ hAS t ω

end Linear

end StochTrajectory

/-! ### 2. Lyapunov target set, radial unboundedness, and properness -/

section LyapunovTargetSet

variable {E : Type*}

/-- The time-$t$ Lyapunov zero set $\mathcal{M}_t = \{x \in \mathcal{S} : V_t(x) = 0\}$. -/
def lyapunovZeroSet (S : Set E) (V : ℕ → E → ℝ) (t : ℕ) : Set E := {x ∈ S | V t x = 0}

theorem lyapunovZeroSet_def (S : Set E) (V : ℕ → E → ℝ) (t : ℕ) :
    lyapunovZeroSet S V t = {x ∈ S | V t x = 0} := by rfl

@[simp, grind =]
theorem mem_lyapunovZeroSet_iff {S : Set E} {V : ℕ → E → ℝ} {t : ℕ} {x : E} :
    x ∈ lyapunovZeroSet S V t ↔ x ∈ S ∧ V t x = 0 := by rfl

/-- Each instant zero set $\mathcal{M}_t$ is contained in $\mathcal{S}$. -/
theorem lyapunovZeroSet_subset (S : Set E) (V : ℕ → E → ℝ) (t : ℕ) :
    lyapunovZeroSet S V t ⊆ S := fun _ hx ↦ hx.1

/-- The asymptotic Lyapunov target set
$\mathcal{M} = \bigcup_{i=0}^\infty \bigcap_{j \ge i} \{x \in \mathcal{S} : V_j(x) = 0\}$. -/
def lyapunovTargetSet (S : Set E) (V : ℕ → E → ℝ) : Set E :=
  ⋃ i : ℕ, ⋂ j ≥ i, {x ∈ S | V j x = 0}

theorem lyapunovTargetSet_def (S : Set E) (V : ℕ → E → ℝ) :
    lyapunovTargetSet S V = ⋃ i : ℕ, ⋂ j ≥ i, {x ∈ S | V j x = 0} := by rfl

/-- The target set $\mathcal{M}$ equals $\bigcup_{i=0}^\infty \bigcap_{j \ge i} \mathcal{M}_j$. -/
theorem lyapunovTargetSet_eq_iUnion_iInter_lyapunovZeroSet (S : Set E) (V : ℕ → E → ℝ) :
    lyapunovTargetSet S V = ⋃ i : ℕ, ⋂ j ≥ i, lyapunovZeroSet S V j := by rfl

@[simp, grind =]
theorem mem_lyapunovTargetSet_iff {S : Set E} {V : ℕ → E → ℝ} {x : E} :
    x ∈ lyapunovTargetSet S V ↔ x ∈ S ∧ ∃ i : ℕ, ∀ j ≥ i, V j x = 0 := by
  simp only [lyapunovTargetSet, mem_iUnion, mem_iInter, mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(hi i le_rfl).1, i, fun j hj ↦ (hi j hj).2⟩,
    fun ⟨hxS, i, hi⟩ ↦ ⟨i, fun j hj ↦ ⟨hxS, hi j hj⟩⟩⟩

/-- The asymptotic Lyapunov target set $\mathcal{M}$ is contained in $\mathcal{S}$. -/
theorem lyapunovTargetSet_subset (S : Set E) (V : ℕ → E → ℝ) :
    lyapunovTargetSet S V ⊆ S := fun _ hx ↦ (mem_lyapunovTargetSet_iff.mp hx).1

/-- For a time-invariant function $V_t \equiv V$, the asymptotic target set simplifies to
$\{x \in \mathcal{S} : V(x) = 0\}$. -/
@[simp]
theorem lyapunovTargetSet_const (S : Set E) (V : E → ℝ) :
    lyapunovTargetSet S (fun _ ↦ V) = {x ∈ S | V x = 0} := by
  ext x
  simp only [mem_lyapunovTargetSet_iff, mem_ofPred_eq, and_congr_right_iff]
  exact fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ hi i le_rfl, fun hV ↦ ⟨0, fun _ _ ↦ hV⟩⟩

/-- A sequence of functions $\{V_t\}_{t \ge 0}$ on $\mathcal{S}$ is **radially unbounded** if for
every $t \in \mathbb{N}$ and $B \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that
$V_t(x) \ge B$ for all $x \in \mathcal{S}$ with $\|x\| \ge R$. -/
def IsRadiallyUnbounded [Norm E] (S : Set E) (V : ℕ → E → ℝ) : Prop :=
  ∀ t B, ∃ R, ∀ x ∈ S, R ≤ ‖x‖ → B ≤ V t x

theorem isRadiallyUnbounded_def [Norm E] (S : Set E) (V : ℕ → E → ℝ) :
    IsRadiallyUnbounded S V = ∀ t B, ∃ R, ∀ x ∈ S, R ≤ ‖x‖ → B ≤ V t x := by rfl

@[simp, grind =]
theorem isRadiallyUnbounded_iff [Norm E] {S : Set E} {V : ℕ → E → ℝ} :
    IsRadiallyUnbounded S V ↔ ∀ t B, ∃ R, ∀ x ∈ S, R ≤ ‖x‖ → B ≤ V t x := by rfl

/-- Comparison principle for radial unboundedness under pointwise dominance on $\mathcal{S}$. -/
theorem IsRadiallyUnbounded.mono [Norm E] {S : Set E} {V W : ℕ → E → ℝ}
    (hV : IsRadiallyUnbounded S V) (hVW : ∀ t, ∀ x ∈ S, V t x ≤ W t x) :
    IsRadiallyUnbounded S W := fun t B ↦
  let ⟨R, hR⟩ := hV t B
  ⟨R, fun x hxS hRx ↦ (hR x hxS hRx).trans (hVW t x hxS)⟩

/-- The norm-squared function $V(z) = \|z\|^2$ is radially unbounded on any subset of a normed
group. -/
theorem isRadiallyUnbounded_norm_sq [NormedAddCommGroup E] (S : Set E) :
    IsRadiallyUnbounded S (fun _ x ↦ ‖x‖ ^ 2) := fun _ B ↦
  ⟨max B 1, fun x _ hx ↦ by
    have h1 : (1 : ℝ) ≤ ‖x‖ := (le_max_right B 1).trans hx
    exact ((le_max_left B 1).trans hx).trans (by nlinarith)⟩

/-- For $V(z) = \|z\|^2$ on a subset $\mathcal{S}$ containing $0$, the target set is $\{0\}$. -/
theorem lyapunovTargetSet_norm_sq [NormedAddCommGroup E] {S : Set E} (h0 : (0 : E) ∈ S) :
    lyapunovTargetSet S (fun _ x ↦ ‖x‖ ^ 2) = {0} := by
  rw [lyapunovTargetSet_const]
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ h0, h⟩⟩

/-- On a finite coordinate space $\iota \to \mathbb{R}$, $\|z\|^2 \le \sum_i z_i^2$. -/
theorem norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ ∑ i : ι, (z i) ^ 2 := by
  have h_le : ‖z‖ ≤ √(∑ i : ι, (z i) ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (z j)) (mem_univ i))
  calc ‖z‖ ^ 2 ≤ √(∑ i : ι, (z i) ^ 2) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (∑ i : ι, (z i) ^ 2)]) h_le
    _ = ∑ i : ι, (z i) ^ 2 := Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg (z i))

/-- On $\iota \to \mathbb{R}$, the sum of squares $\sum_i z_i^2$ vanishes iff $z = 0$. -/
theorem sum_sq_eq_zero_iff {ι : Type*} [Fintype ι] {z : ι → ℝ} :
    (∑ i : ι, (z i) ^ 2) = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun h ↦ by simp [h]⟩
  exact le_antisymm (h ▸ norm_sq_le_sum_sq z) (sq_nonneg ‖z‖)

/-- The coordinate sum-of-squares function $V(z) = \sum_i z_i^2$ on $\iota \to \mathbb{R}$ is
radially unbounded on any subset $\mathcal{S}$. -/
theorem isRadiallyUnbounded_sum_sq {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    IsRadiallyUnbounded S (fun _ (z : ι → ℝ) ↦ ∑ i : ι, (z i) ^ 2) :=
  (isRadiallyUnbounded_norm_sq S).mono (fun _ z _ ↦ norm_sq_le_sum_sq z)

/-- For $V(z) = \sum_i z_i^2$ on $\iota \to \mathbb{R}$ over a subset $\mathcal{S}$ containing
$0$, the target set is $\{0\}$. -/
theorem lyapunovTargetSet_sum_sq {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
    (h0 : (0 : ι → ℝ) ∈ S) :
    lyapunovTargetSet S (fun _ (z : ι → ℝ) ↦ ∑ i : ι, (z i) ^ 2) = {0} := by
  rw [lyapunovTargetSet_const]
  ext z
  simp only [mem_ofPred_eq, sum_sq_eq_zero_iff, mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ h0, h⟩⟩

/-- Properness of a radially unbounded continuous function on a closed subset: for every compact
set $A \subseteq \mathbb{R}$, $\{x \in \mathcal{S} : V(x) \in A\}$ is compact. -/
theorem isCompact_sep_of_radiallyUnbounded [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : E → ℝ} (hV_cont : ContinuousOn V S)
    (hV_rad : ∀ B, ∃ R, ∀ x ∈ S, R ≤ ‖x‖ → B ≤ V x) {A : Set ℝ} (hA : IsCompact A) :
    IsCompact {x ∈ S | V x ∈ A} := by
  obtain ⟨B, hB⟩ := hA.bddAbove
  obtain ⟨R, hR⟩ := hV_rad (B + 1)
  refine isCompact_of_isClosed_isBounded (hV_cont.preimage_isClosed_of_isClosed hS hA.isClosed)
    ((isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x ⟨hxS, hxA⟩ ↦ ?_)
  rw [mem_closedBall, dist_zero_right]
  by_contra! hlt
  linarith [hB hxA, hR x hxS hlt.le]

/-- Properness of $V_t$ from radial unboundedness and continuity on a closed subset $\mathcal{S}$
of a proper space $E$. -/
theorem IsRadiallyUnbounded.isCompact_sep [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : ℕ → E → ℝ} (hV_rad : IsRadiallyUnbounded S V)
    (t : ℕ) (hVt_cont : ContinuousOn (V t) S) {A : Set ℝ} (hA : IsCompact A) :
    IsCompact {x ∈ S | V t x ∈ A} :=
  isCompact_sep_of_radiallyUnbounded hS hVt_cont (hV_rad t) hA

end LyapunovTargetSet

/-! ### 3. Expectation contraction, omega-limit inclusion, and stochastic invariance -/

section StochasticInvariance

variable {Ω E W : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Geometric decay of integrals under one-step contraction $\int v_{t+1}\,d\mu \le c \int v_t\,
d\mu$ with $c \ge 0$. -/
theorem integral_le_pow_mul_of_step_le {v : ℕ → Ω → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hstep : ∀ t, ∫ ω, v (t + 1) ω ∂μ ≤ c * ∫ ω, v t ω ∂μ) (t : ℕ) :
    ∫ ω, v t ω ∂μ ≤ c ^ t * ∫ ω, v 0 ω ∂μ := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc ∫ ω, v (t + 1) ω ∂μ ≤ c * ∫ ω, v t ω ∂μ := hstep t
      _ ≤ c * (c ^ t * ∫ ω, v 0 ω ∂μ) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (t + 1) * ∫ ω, v 0 ω ∂μ := by rw [pow_succ', mul_assoc]

/-- Summability of expectations under geometric contraction with $0 \le c < 1$. -/
theorem summable_integral_of_step_le {v : ℕ → Ω → ℝ} {c : ℝ}
    (hv_nonneg : ∀ t ω, 0 ≤ v t ω) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ t, ∫ ω, v (t + 1) ω ∂μ ≤ c * ∫ ω, v t ω ∂μ) :
    Summable (fun t ↦ ∫ ω, v t ω ∂μ) :=
  Summable.of_nonneg_of_le (fun t ↦ integral_nonneg (hv_nonneg t))
    (integral_le_pow_mul_of_step_le hc0 hstep)
    ((summable_geometric_of_lt_one hc0 hc1).mul_right (∫ ω, v 0 ω ∂μ))

/-- Almost-sure summability of a nonnegative integrable process contracting in expectation by
$0 \le c < 1$. -/
theorem ae_summable_of_step_le {v : ℕ → Ω → ℝ} {c : ℝ}
    (hv_int : ∀ t, Integrable (v t) μ) (hv_nonneg : ∀ t ω, 0 ≤ v t ω)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ t, ∫ ω, v (t + 1) ω ∂μ ≤ c * ∫ ω, v t ω ∂μ) :
    ∀ᵐ ω ∂μ, Summable (fun t ↦ v t ω) := by
  have hsum := summable_integral_of_step_le hv_nonneg hc0 hc1 hstep
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ ENNReal.ofReal (v t ω)) μ :=
    fun t ↦ (hv_int t).aemeasurable.ennreal_ofReal
  have hlint_lt : (∫⁻ ω, (∑' t, ENNReal.ofReal (v t ω)) ∂μ) < ⊤ := by
    rw [lintegral_tsum hmeas]
    have heq : (fun t ↦ ∫⁻ ω, ENNReal.ofReal (v t ω) ∂μ) =
        fun t ↦ ENNReal.ofReal (∫ ω, v t ω ∂μ) :=
      funext fun t ↦ (ofReal_integral_eq_lintegral_ofReal (hv_int t)
        (Filter.Eventually.of_forall (hv_nonneg t))).symm
    exact heq ▸ hsum.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with ω hlt
  simpa only [ENNReal.toReal_ofReal (hv_nonneg _ ω)] using ENNReal.summable_toReal hlt.ne

/-- Almost-sure convergence to zero of a nonnegative integrable process under geometric
expectation contraction with $0 \le c < 1$. -/
theorem ae_tendsto_zero_of_step_le {v : ℕ → Ω → ℝ} {c : ℝ}
    (hv_int : ∀ t, Integrable (v t) μ) (hv_nonneg : ∀ t ω, 0 ≤ v t ω)
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ t, ∫ ω, v (t + 1) ω ∂μ ≤ c * ∫ ω, v t ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ v t ω) atTop (𝓝 0) := by
  filter_upwards [ae_summable_of_step_le hv_int hv_nonneg hc0 hc1 hstep] with ω hω
  exact hω.tendsto_atTop_zero

/-- Trajectory boundedness from Lyapunov vanishing and radial unboundedness on $\mathcal{S}$. -/
theorem isBounded_range_of_tendsto_zero [SeminormedAddCommGroup E]
    {S : Set E} {V : E → ℝ} {x : ℕ → E}
    (hxS : ∀ t, x t ∈ S) (hV_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ V z)
    (hV_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨R, hR⟩ := hV_rad 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hV_lim.eventually (gt_mem_nhds zero_lt_one))
  refine (isBounded_closedBall (x := (0 : E)) (r := max R (∑ k ∈ range N, ‖x k‖))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  by_cases ht : N ≤ t
  · have hlt : ‖x t‖ < R := by
      by_contra! hge
      linarith [hR (x t) (hxS t) hge, hN t ht]
    exact hlt.le.trans (le_max_left R _)
  · push Not at ht
    exact (single_le_sum (fun k _ ↦ norm_nonneg (x k)) (mem_range.mpr ht)).trans
      (le_max_right R _)

/-- Omega-limit set inclusion in $\{z \in \mathcal{S} : V(z) = 0\}$ for a continuous function $V$
on a closed set $\mathcal{S}$ along which $V(x(t)) \to 0$. -/
theorem mapClusterPt_mem_zeroSet_of_tendsto_zero [TopologicalSpace E]
    {S : Set E} (hS : IsClosed S) {V : E → ℝ} (hV_cont : ContinuousOn V S)
    {x : ℕ → E} (hxS : ∀ t, x t ∈ S)
    (hV_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 0))
    {p : E} (hp : MapClusterPt p atTop x) :
    p ∈ {z ∈ S | V z = 0} := by
  have h_map_S : Filter.map x atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (mem_map.mpr (Filter.Eventually.of_forall hxS))
  have hpS : p ∈ S :=
    hS.closure_eq ▸ mem_closure_iff_clusterPt.mpr (ClusterPt.mono hp h_map_S)
  have h1 : Tendsto V (𝓝 p ⊓ Filter.map x atTop) (𝓝 (V p)) :=
    (hV_cont p hpS).mono_left (inf_le_inf_left (𝓝 p) h_map_S)
  have h2 : Tendsto V (𝓝 p ⊓ Filter.map x atTop) (𝓝 0) :=
    (tendsto_map'_iff.mpr hV_lim).mono_left inf_le_right
  have : (𝓝 p ⊓ Filter.map x atTop).NeBot := hp
  exact ⟨hpS, tendsto_nhds_unique h1 h2⟩

/-- Deterministic convergence $\mathrm{dist}(x(t), \{z \in \mathcal{S} : V(z) = 0\}) \to 0$ in a
proper space from continuity, radial unboundedness, and $V(x(t)) \to 0$. -/
theorem tendsto_infDist_zero_of_tendsto_zero [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : E → ℝ} (hV_cont : ContinuousOn V S)
    (hV_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ V z)
    {x : ℕ → E} (hxS : ∀ t, x t ∈ S)
    (hV_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ infDist (x t) {z ∈ S | V z = 0}) atTop (𝓝 0) := by
  have hK : IsCompact (closure (Set.range x)) :=
    (isBounded_range_of_tendsto_zero hxS hV_rad hV_lim).isCompact_closure
  have h_nhdsSet : Tendsto x atTop (𝓝ˢ {z ∈ S | V z = 0}) :=
    hK.tendsto_nhdsSet_of_mapClusterPt
      (Filter.Eventually.of_forall fun t ↦ subset_closure (mem_range_self t))
      (fun _ _ hp ↦ mapClusterPt_mem_zeroSet_of_tendsto_zero hS hV_cont hxS hV_lim hp)
  have h_dist : Tendsto (fun z ↦ infDist z {z ∈ S | V z = 0}) (𝓝ˢ {z ∈ S | V z = 0}) (𝓝 0) := by
    intro U hU
    rw [Filter.mem_map, mem_nhdsSet_iff_forall]
    exact fun p hp ↦ (infDist_zero_of_mem hp ▸
      (continuous_infDist_pt {z ∈ S | V z = 0}).continuousAt.tendsto) hU
  exact h_dist.comp h_nhdsSet

/-- Time-varying deterministic convergence to `lyapunovTargetSet` under uniform lower dominance by
a continuous radially unbounded nonnegative function $W$ with matching zero set on $\mathcal{S}$. -/
theorem tendsto_infDist_lyapunovTargetSet_of_tendsto_zero
    [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : ℕ → E → ℝ} {W : E → ℝ}
    (hW_cont : ContinuousOn W S) (hW_nonneg : ∀ z ∈ S, 0 ≤ W z)
    (hW_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ W z)
    (hWV : ∀ t, ∀ z ∈ S, W z ≤ V t z)
    (hW_zero : ∀ z ∈ S, W z = 0 → ∀ t, V t z = 0)
    {x : ℕ → E} (hxS : ∀ t, x t ∈ S)
    (hV_lim : Tendsto (fun t ↦ V t (x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ infDist (x t) (lyapunovTargetSet S V)) atTop (𝓝 0) := by
  have hW_lim : Tendsto (fun t ↦ W (x t)) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ hW_nonneg (x t) (hxS t)) (fun t ↦ hWV t (x t) (hxS t)) hV_lim
  have hM_eq : lyapunovTargetSet S V = {z ∈ S | W z = 0} := by
    ext z
    simp only [mem_lyapunovTargetSet_iff, mem_ofPred_eq, and_congr_right_iff]
    exact fun hzS ↦ ⟨fun ⟨i, hi⟩ ↦ le_antisymm ((hWV i z hzS).trans_eq (hi i le_rfl))
      (hW_nonneg z hzS), fun hWz ↦ ⟨0, fun t _ ↦ hW_zero z hzS hWz t⟩⟩
  exact hM_eq ▸ tendsto_infDist_zero_of_tendsto_zero hS hW_cont hW_rad hxS hW_lim

/-- Stochastic invariance principle for a time-invariant continuous radially unbounded Lyapunov
function $V$ on a closed subset $\mathcal{S}$ of a proper space $E$. -/
theorem ae_tendsto_infDist_zero_of_step_le [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : E → ℝ} (hV_cont : ContinuousOn V S)
    (hV_nonneg : ∀ z ∈ S, 0 ≤ V z) (hV_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ V z)
    {x : ℕ → Ω → E} (hxS : ∀ t ω, x t ω ∈ S)
    (hV_int : ∀ t, Integrable (fun ω ↦ V (x t ω)) μ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ t, ∫ ω, V (x (t + 1) ω) ∂μ ≤ c * ∫ ω, V (x t ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ infDist (x t ω) {z ∈ S | V z = 0}) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_zero_of_step_le hV_int (fun t ω ↦ hV_nonneg (x t ω) (hxS t ω))
    hc0 hc1 hstep] with ω hω
  exact tendsto_infDist_zero_of_tendsto_zero hS hV_cont hV_rad (fun t ↦ hxS t ω) hω

/-- Stochastic invariance principle for a time-varying Lyapunov sequence $V_t$ uniformly bounded
below on a closed subset $\mathcal{S}$ of a proper space $E$ by a continuous radially unbounded
nonnegative function $W$ with matching zero set. -/
theorem ae_tendsto_infDist_lyapunovTargetSet_of_step_le
    [SeminormedAddCommGroup E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {V : ℕ → E → ℝ} {W : E → ℝ}
    (hW_cont : ContinuousOn W S) (hW_nonneg : ∀ z ∈ S, 0 ≤ W z)
    (hW_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ W z)
    (hWV : ∀ t, ∀ z ∈ S, W z ≤ V t z)
    (hW_zero : ∀ z ∈ S, W z = 0 → ∀ t, V t z = 0)
    {x : ℕ → Ω → E} (hxS : ∀ t ω, x t ω ∈ S)
    (hV_int : ∀ t, Integrable (fun ω ↦ V t (x t ω)) μ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hstep : ∀ t, ∫ ω, V (t + 1) (x (t + 1) ω) ∂μ ≤ c * ∫ ω, V t (x t ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ infDist (x t ω) (lyapunovTargetSet S V)) atTop (𝓝 0) := by
  have hv_nonneg : ∀ t ω, 0 ≤ V t (x t ω) :=
    fun t ω ↦ (hW_nonneg (x t ω) (hxS t ω)).trans (hWV t (x t ω) (hxS t ω))
  filter_upwards [ae_tendsto_zero_of_step_le hV_int hv_nonneg hc0 hc1 hstep] with ω hω
  exact tendsto_infDist_lyapunovTargetSet_of_tendsto_zero hS hW_cont hW_nonneg hW_rad
    hWV hW_zero (fun t ↦ hxS t ω) hω

/-- Fubini factorization for a function of two independent random variables $X$ and $U$ on a
finite measure space. -/
theorem integral_comp_eq_integral_map_of_indepFun [MeasurableSpace E] [MeasurableSpace W]
    [IsFiniteMeasure μ] {X : Ω → E} {U : Ω → W} (hXU : X ⟂ᵢ[μ] U)
    (hX : AEMeasurable X μ) (hU : AEMeasurable U μ)
    {Φ : E → W → ℝ}
    (hΦ_meas : AEStronglyMeasurable (fun p : E × W ↦ Φ p.1 p.2) ((μ.map X).prod (μ.map U)))
    (hΦ_int : Integrable (fun ω ↦ Φ (X ω) (U ω)) μ) :
    ∫ ω, Φ (X ω) (U ω) ∂μ = ∫ ω, (∫ u, Φ (X ω) u ∂(μ.map U)) ∂μ := by
  have hmap : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
    hXU.map_prod_eq_prod_map_map hX hU
  have hΦ_prod_int : Integrable (fun p : E × W ↦ Φ p.1 p.2) ((μ.map X).prod (μ.map U)) := by
    rw [← hmap]
    exact (integrable_map_measure (hmap ▸ hΦ_meas) (hX.prodMk hU)).mpr hΦ_int
  calc ∫ ω, Φ (X ω) (U ω) ∂μ
      = ∫ p, Φ p.1 p.2 ∂(μ.map (fun ω ↦ (X ω, U ω))) :=
        (integral_map (hX.prodMk hU) (hmap ▸ hΦ_meas)).symm
    _ = ∫ p, Φ p.1 p.2 ∂((μ.map X).prod (μ.map U)) := by rw [hmap]
    _ = ∫ x, (∫ u, Φ x u ∂(μ.map U)) ∂(μ.map X) := integral_prod _ hΦ_prod_int
    _ = ∫ ω, (∫ u, Φ (X ω) u ∂(μ.map U)) ∂μ :=
        integral_map hX hΦ_prod_int.integral_prod_left.aestronglyMeasurable

/-- Markov one-step expectation contraction via Fubini's theorem: if $X : \Omega \to E$ (valued in
$\mathcal{S}$) and $U : \Omega \to W$ are independent and $\int V_{\mathrm{next}}(F(x, u))\,
d(\mu.\mathrm{map}\;U)(u) \le c\,V_{\mathrm{curr}}(x)$ on $\mathcal{S}$, then
$\int V_{\mathrm{next}}(F(X(\omega), U(\omega)))\,d\mu \le
c \int V_{\mathrm{curr}}(X(\omega))\,d\mu$. -/
theorem integral_comp_le_mul_integral_of_indepFun [MeasurableSpace E] [MeasurableSpace W]
    [IsFiniteMeasure μ] {X : Ω → E} {U : Ω → W} (hXU : X ⟂ᵢ[μ] U)
    (hX : AEMeasurable X μ) (hU : AEMeasurable U μ)
    {S : Set E} (hXS : ∀ ω, X ω ∈ S)
    {F : E → W → E} {VNext VCurr : E → ℝ} {c : ℝ}
    (hΦ_meas : AEStronglyMeasurable (fun p : E × W ↦ VNext (F p.1 p.2))
      ((μ.map X).prod (μ.map U)))
    (hVNext_int : Integrable (fun ω ↦ VNext (F (X ω) (U ω))) μ)
    (hVCurr_int : Integrable (fun ω ↦ VCurr (X ω)) μ)
    (h_cond : ∀ x ∈ S, ∫ u, VNext (F x u) ∂(μ.map U) ≤ c * VCurr x) :
    ∫ ω, VNext (F (X ω) (U ω)) ∂μ ≤ c * ∫ ω, VCurr (X ω) ∂μ := by
  have hmap : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
    hXU.map_prod_eq_prod_map_map hX hU
  have hΦ_prod_int : Integrable (fun p : E × W ↦ VNext (F p.1 p.2)) ((μ.map X).prod (μ.map U)) := by
    rw [← hmap]
    exact (integrable_map_measure (hmap ▸ hΦ_meas) (hX.prodMk hU)).mpr hVNext_int
  have h_inner_int : Integrable (fun ω ↦ ∫ u, VNext (F (X ω) u) ∂(μ.map U)) μ :=
    (integrable_map_measure hΦ_prod_int.integral_prod_left.aestronglyMeasurable hX).mp
      hΦ_prod_int.integral_prod_left
  rw [integral_comp_eq_integral_map_of_indepFun hXU hX hU
    (Φ := fun x u ↦ VNext (F x u)) hΦ_meas hVNext_int, ← integral_const_mul]
  exact integral_mono h_inner_int (hVCurr_int.const_mul c) (fun ω ↦ h_cond (X ω) (hXS ω))

/-- Stochastic invariance principle for `stochTrajectory` with step-independent noise under
uniform continuous radially unbounded lower dominance $W_0 \le V_t$. -/
theorem ae_tendsto_infDist_lyapunovTargetSet_stochTrajectory_of_cond_le
    [SeminormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [MeasurableSpace W]
    [IsFiniteMeasure μ]
    {S : Set E} (hS : IsClosed S) {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S)
    {V : ℕ → E → ℝ} {W₀ : E → ℝ}
    (hW_cont : ContinuousOn W₀ S) (hW_nonneg : ∀ z ∈ S, 0 ≤ W₀ z)
    (hW_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ W₀ z)
    (hWV : ∀ t, ∀ z ∈ S, W₀ z ≤ V t z)
    (hW_zero : ∀ z ∈ S, W₀ z = 0 → ∀ t, V t z = 0)
    (hx_meas : ∀ t, AEMeasurable (stochTrajectory F x₀ w t) μ)
    (hw_meas : ∀ t, AEMeasurable (w t) μ)
    (hindep : ∀ t, stochTrajectory F x₀ w t ⟂ᵢ[μ] w t)
    (hΦ_meas : ∀ t, AEStronglyMeasurable (fun p : E × W ↦ V (t + 1) (F p.1 p.2))
      ((μ.map (stochTrajectory F x₀ w t)).prod (μ.map (w t))))
    (hV_int : ∀ t, Integrable (fun ω ↦ V t (stochTrajectory F x₀ w t ω)) μ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h_cond : ∀ t, ∀ x ∈ S, ∫ u, V (t + 1) (F x u) ∂(μ.map (w t)) ≤ c * V t x) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t ↦ infDist (stochTrajectory F x₀ w t ω) (lyapunovTargetSet S V)) atTop (𝓝 0) := by
  refine ae_tendsto_infDist_lyapunovTargetSet_of_step_le hS hW_cont hW_nonneg hW_rad hWV hW_zero
    (fun t ω ↦ stochTrajectory_mem hS₀ hFS t ω) hV_int hc0 hc1 (fun t ↦ ?_)
  exact integral_comp_le_mul_integral_of_indepFun (hindep t) (hx_meas t) (hw_meas t)
    (fun ω ↦ stochTrajectory_mem hS₀ hFS t ω) (hΦ_meas t) (hV_int (t + 1)) (hV_int t) (h_cond t)

private def stochPrefixRollout (F : E → W → E) (x₀ : E) : (t : ℕ) → (Fin t → W) → E
  | 0, _ => x₀
  | t + 1, u => F (stochPrefixRollout F x₀ t (Fin.init u)) (u (Fin.last t))

private lemma stochTrajectory_eq_stochPrefixRollout (F : E → W → E) (x₀ : E) (w : ℕ → Ω → W)
    (t : ℕ) (ω : Ω) :
    stochTrajectory F x₀ w t ω = stochPrefixRollout F x₀ t (fun i : Fin t ↦ w i.1 ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hinit : (Fin.init fun i : Fin (t + 1) ↦ w i.1 ω) = fun i : Fin t ↦ w i.1 ω := by
      ext i
      simp [Fin.init]
    simp only [stochTrajectory_succ, stochPrefixRollout, Fin.last, ih, hinit]

private lemma measurable_stochPrefixRollout [MeasurableSpace E] [MeasurableSpace W]
    {F : E → W → E} (hF : Measurable fun p : E × W ↦ F p.1 p.2) (x₀ : E) (t : ℕ) :
    Measurable (stochPrefixRollout F x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h_init : Measurable (Fin.init : (Fin (t + 1) → W) → (Fin t → W)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    exact hF.comp ((ih.comp h_init).prodMk (measurable_pi_apply (Fin.last t)))

/-- Measurability of `stochTrajectory` from joint measurability of $F$ and measurability of each
$w_t$. -/
theorem measurable_stochTrajectory [MeasurableSpace E] [MeasurableSpace W]
    {F : E → W → E} (hF : Measurable fun p : E × W ↦ F p.1 p.2) (x₀ : E)
    {w : ℕ → Ω → W} (hw : ∀ t, Measurable (w t)) (t : ℕ) :
    Measurable (stochTrajectory F x₀ w t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact hF.comp (ih.prodMk (hw t))

/-- Independence of the time-$t$ state `stochTrajectory F x₀ w t` and noise $w_t$ under mutual
independence `iIndepFun w μ`. -/
theorem indepFun_stochTrajectory_of_iIndepFun [MeasurableSpace E] [MeasurableSpace W]
    {F : E → W → E} (hF : Measurable fun p : E × W ↦ F p.1 p.2) (x₀ : E)
    {w : ℕ → Ω → W} (hw_meas : ∀ t, Measurable (w t))
    (hw_indep : ProbabilityTheory.iIndepFun w μ) (t : ℕ) :
    stochTrajectory F x₀ w t ⟂ᵢ[μ] w t := by
  have hfin := ProbabilityTheory.iIndepFun.indepFun_finset (Finset.range t) ({t} : Finset ℕ)
    (by simp) hw_indep hw_meas
  have hg₁ : Measurable (fun u : Finset.range t → W ↦
      stochPrefixRollout F x₀ t (fun i : Fin t ↦ u ⟨i.1, Finset.mem_range.mpr i.2⟩)) :=
    (measurable_stochPrefixRollout hF x₀ t).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hind := hfin.comp hg₁ (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
  have heq : stochTrajectory F x₀ w t =
      fun ω ↦ stochPrefixRollout F x₀ t (fun i : Fin t ↦ w i.1 ω) :=
    funext (stochTrajectory_eq_stochPrefixRollout F x₀ w t)
  simpa only [Function.comp_def, ← heq] using hind

private lemma integrable_stochTrajectory_of_iIndepFun [MeasurableSpace E] [MeasurableSpace W]
    [IsProbabilityMeasure μ] {S : Set E} {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S)
    (hF_meas : Measurable fun p : E × W ↦ F p.1 p.2)
    (hw_meas : ∀ t, Measurable (w t)) (hw_indep : ProbabilityTheory.iIndepFun w μ)
    {V : ℕ → E → ℝ} (hV_meas : ∀ t, Measurable (V t)) (hV_nonneg : ∀ t, ∀ z ∈ S, 0 ≤ V t z)
    {c : ℝ} (hc0 : 0 ≤ c)
    (h_int_step : ∀ t, ∀ x ∈ S, Integrable (fun ω ↦ V (t + 1) (F x (w t ω))) μ)
    (h_step : ∀ t, ∀ x ∈ S, ∫ ω, V (t + 1) (F x (w t ω)) ∂μ ≤ c * V t x) :
    ∀ t, Integrable (fun ω ↦ V t (stochTrajectory F x₀ w t ω)) μ
  | 0 => integrable_const (V 0 x₀)
  | t + 1 => by
    have ih := integrable_stochTrajectory_of_iIndepFun hS₀ hFS hF_meas hw_meas hw_indep
      hV_meas hV_nonneg hc0 h_int_step h_step t
    let X : Ω → E := stochTrajectory F x₀ w t
    have hX_meas : Measurable X := measurable_stochTrajectory hF_meas x₀ hw_meas t
    have hXS : ∀ ω, X ω ∈ S := fun ω ↦ stochTrajectory_mem hS₀ hFS t ω
    have hind : X ⟂ᵢ[μ] w t := indepFun_stochTrajectory_of_iIndepFun hF_meas x₀ hw_meas hw_indep t
    have _ : IsProbabilityMeasure (μ.map (w t)) :=
      (Measure.isProbabilityMeasure_map_iff (hw_meas t).aemeasurable).mpr inferInstance
    let g : E × W → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (V (t + 1) (F p.1 p.2))
    have hg_meas : Measurable g := ((hV_meas (t + 1)).comp hF_meas).ennreal_ofReal
    have hmap : μ.map (fun ω ↦ (X ω, w t ω)) = (μ.map X).prod (μ.map (w t)) :=
      hind.map_prod_eq_prod_map_map hX_meas.aemeasurable (hw_meas t).aemeasurable
    have h_eq : ∫⁻ ω, g (X ω, w t ω) ∂μ =
        ∫⁻ ω, (∫⁻ u, g (X ω, u) ∂(μ.map (w t))) ∂μ := by
      calc ∫⁻ ω, g (X ω, w t ω) ∂μ
          = ∫⁻ p, g p ∂(μ.map (fun ω ↦ (X ω, w t ω))) :=
            (lintegral_map hg_meas (hX_meas.prodMk (hw_meas t))).symm
        _ = ∫⁻ p, g p ∂((μ.map X).prod (μ.map (w t))) := by rw [hmap]
        _ = ∫⁻ x, (∫⁻ u, g (x, u) ∂(μ.map (w t))) ∂(μ.map X) :=
            lintegral_prod g hg_meas.aemeasurable
        _ = ∫⁻ ω, (∫⁻ u, g (X ω, u) ∂(μ.map (w t))) ∂μ :=
            lintegral_map hg_meas.lintegral_prod_right' hX_meas
    have h_inner_le : ∀ ω, ∫⁻ u, g (X ω, u) ∂(μ.map (w t)) ≤
        ENNReal.ofReal (c * V t (X ω)) := fun ω ↦ by
      have hl : ∫⁻ u, g (X ω, u) ∂(μ.map (w t)) =
          ∫⁻ ω', ENNReal.ofReal (V (t + 1) (F (X ω) (w t ω'))) ∂μ :=
        lintegral_map (hg_meas.comp (measurable_const.prodMk measurable_id)) (hw_meas t)
      rw [hl, ← ofReal_integral_eq_lintegral_ofReal (h_int_step t (X ω) (hXS ω))
        (Filter.Eventually.of_forall fun ω' ↦ hV_nonneg (t + 1) _ (hFS (X ω) (hXS ω) (w t ω')))]
      exact ENNReal.ofReal_le_ofReal (h_step t (X ω) (hXS ω))
    have h_cV_nn : 0 ≤ᵐ[μ] fun ω ↦ c * V t (X ω) :=
      Filter.Eventually.of_forall fun ω ↦ mul_nonneg hc0 (hV_nonneg t (X ω) (hXS ω))
    have h_cV_lt : ∫⁻ ω, ENNReal.ofReal (c * V t (X ω)) ∂μ < ⊤ :=
      (hasFiniteIntegral_iff_ofReal h_cV_nn).mp (ih.const_mul c).hasFiniteIntegral
    have h_lt : ∫⁻ ω, ENNReal.ofReal (V (t + 1) (stochTrajectory F x₀ w (t + 1) ω)) ∂μ < ⊤ := by
      change ∫⁻ ω, g (X ω, w t ω) ∂μ < ⊤
      exact (h_eq ▸ lintegral_mono h_inner_le).trans_lt h_cV_lt
    have h_next_nn : 0 ≤ᵐ[μ] fun ω ↦ V (t + 1) (stochTrajectory F x₀ w (t + 1) ω) :=
      Filter.Eventually.of_forall fun ω ↦
        hV_nonneg (t + 1) _ (stochTrajectory_mem hS₀ hFS (t + 1) ω)
    exact ⟨((hV_meas (t + 1)).comp
      (measurable_stochTrajectory hF_meas x₀ hw_meas (t + 1))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h_next_nn).mpr h_lt⟩

/-- Stochastic invariance principle: for a Borel-measurable transition $F$ on a closed subset
$\mathcal{S}$ of a proper space $E$, mutually independent noise $(w_t)_{t \in \mathbb{N}}$, and
Borel-measurable Lyapunov sequence $\{V_t\}_{t \ge 0}$ uniformly bounded below on $\mathcal{S}$ by a
continuous radially unbounded nonnegative function $W_0$ with matching zero set, one-step
expectation contraction $\mathbb{E}[V_{t+1}(F(x, w_t))] \le c\,V_t(x)$ with $c \in (0, 1)$
implies $\lim_{t \to \infty} \mathrm{dist}(x(t), \mathcal{M}) = 0$ almost surely. -/
theorem lemma_invariance_sto_system
    [SeminormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [MeasurableSpace W]
    [IsProbabilityMeasure μ]
    {S : Set E} (hS : IsClosed S) {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S)
    (hF_meas : Measurable fun p : E × W ↦ F p.1 p.2)
    (hw_meas : ∀ t, Measurable (w t)) (hw_indep : ProbabilityTheory.iIndepFun w μ)
    {V : ℕ → E → ℝ} (hV_meas : ∀ t, Measurable (V t))
    {W₀ : E → ℝ} (hW_cont : ContinuousOn W₀ S) (hW_nonneg : ∀ z ∈ S, 0 ≤ W₀ z)
    (hW_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ W₀ z)
    (hWV : ∀ t, ∀ z ∈ S, W₀ z ≤ V t z)
    (hW_zero : ∀ z ∈ S, W₀ z = 0 → ∀ t, V t z = 0)
    (h_int_step : ∀ t, ∀ x ∈ S, Integrable (fun ω ↦ V (t + 1) (F x (w t ω))) μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h_step : ∀ t, ∀ x ∈ S, ∫ ω, V (t + 1) (F x (w t ω)) ∂μ ≤ c * V t x) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t ↦ infDist (stochTrajectory F x₀ w t ω) (lyapunovTargetSet S V)) atTop (𝓝 0) := by
  have hV_nonneg : ∀ t, ∀ z ∈ S, 0 ≤ V t z := fun t z hz ↦ (hW_nonneg z hz).trans (hWV t z hz)
  have hV_int := integrable_stochTrajectory_of_iIndepFun hS₀ hFS hF_meas hw_meas hw_indep
    hV_meas hV_nonneg hc0.le h_int_step h_step
  refine ae_tendsto_infDist_lyapunovTargetSet_stochTrajectory_of_cond_le hS hS₀ hFS
    hW_cont hW_nonneg hW_rad hWV hW_zero
    (fun t ↦ (measurable_stochTrajectory hF_meas x₀ hw_meas t).aemeasurable)
    (fun t ↦ (hw_meas t).aemeasurable)
    (indepFun_stochTrajectory_of_iIndepFun hF_meas x₀ hw_meas hw_indep)
    (fun t ↦ ((hV_meas (t + 1)).comp hF_meas).aestronglyMeasurable)
    hV_int hc0.le hc1 fun t x hx ↦ ?_
  have hf_meas : AEStronglyMeasurable (fun u ↦ V (t + 1) (F x u)) (μ.map (w t)) :=
    ((hV_meas (t + 1)).comp
      (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  rw [integral_map (hw_meas t).aemeasurable hf_meas]
  exact h_step t x hx

/-- Time-invariant continuous specialization of `lemma_invariance_sto_system`: for a continuous
radially unbounded nonnegative Borel-measurable Lyapunov function $V$ on $\mathcal{S}$ with
$\mathbb{E}[V(F(x, w_t))] \le c\,V(x)$ ($c \in (0, 1)$), $\mathrm{dist}(x(t), \{z \in \mathcal{S} :
V(z) = 0\}) \to 0$ almost surely. -/
theorem lemma_invariance_sto_system_const
    [SeminormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [MeasurableSpace W]
    [IsProbabilityMeasure μ]
    {S : Set E} (hS : IsClosed S) {F : E → W → E} {x₀ : E} {w : ℕ → Ω → W}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S)
    (hF_meas : Measurable fun p : E × W ↦ F p.1 p.2)
    (hw_meas : ∀ t, Measurable (w t)) (hw_indep : ProbabilityTheory.iIndepFun w μ)
    {V : E → ℝ} (hV_meas : Measurable V) (hV_cont : ContinuousOn V S)
    (hV_nonneg : ∀ z ∈ S, 0 ≤ V z) (hV_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ V z)
    (h_int_step : ∀ t, ∀ x ∈ S, Integrable (fun ω ↦ V (F x (w t ω))) μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h_step : ∀ t, ∀ x ∈ S, ∫ ω, V (F x (w t ω)) ∂μ ≤ c * V x) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t ↦ infDist (stochTrajectory F x₀ w t ω) {z ∈ S | V z = 0}) atTop (𝓝 0) := by
  simpa only [lyapunovTargetSet_const] using
    lemma_invariance_sto_system hS hS₀ hFS hF_meas hw_meas hw_indep (fun _ ↦ hV_meas)
      hV_cont hV_nonneg hV_rad (fun _ _ _ ↦ le_rfl) (fun _ _ h _ ↦ h) h_int_step hc0 hc1 h_step

/-- Linear-subspace specialization of `lemma_invariance_sto_system` on $\mathbb{R}^n$: for any
linear subspace $\mathcal{S} \le \mathbb{R}^n$ (which is automatically closed by finite
dimensionality), mutual noise independence and uniform continuous radially unbounded lower
dominance $W_0 \le V_t$ imply $\lim_{t \to \infty} \mathrm{dist}(x(t), \mathcal{M}) = 0$
almost surely. -/
theorem lemma_invariance_sto_system_submodule
    [MeasurableSpace W] [IsProbabilityMeasure μ]
    {n : ℕ} {S : Submodule ℝ (Fin n → ℝ)}
    {F : (Fin n → ℝ) → W → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {w : ℕ → Ω → W}
    (hS₀ : x₀ ∈ S) (hFS : ∀ x ∈ S, ∀ u, F x u ∈ S)
    (hF_meas : Measurable fun p : (Fin n → ℝ) × W ↦ F p.1 p.2)
    (hw_meas : ∀ t, Measurable (w t)) (hw_indep : ProbabilityTheory.iIndepFun w μ)
    {V : ℕ → (Fin n → ℝ) → ℝ} (hV_meas : ∀ t, Measurable (V t))
    {W₀ : (Fin n → ℝ) → ℝ} (hW_cont : ContinuousOn W₀ (S : Set (Fin n → ℝ)))
    (hW_nonneg : ∀ z ∈ S, 0 ≤ W₀ z)
    (hW_rad : ∀ B, ∃ R, ∀ z ∈ S, R ≤ ‖z‖ → B ≤ W₀ z)
    (hWV : ∀ t, ∀ z ∈ S, W₀ z ≤ V t z)
    (hW_zero : ∀ z ∈ S, W₀ z = 0 → ∀ t, V t z = 0)
    (h_int_step : ∀ t, ∀ x ∈ S, Integrable (fun ω ↦ V (t + 1) (F x (w t ω))) μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (h_step : ∀ t, ∀ x ∈ S, ∫ ω, V (t + 1) (F x (w t ω)) ∂μ ≤ c * V t x) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t ↦ infDist (stochTrajectory F x₀ w t ω)
        (lyapunovTargetSet (S : Set (Fin n → ℝ)) V))
      atTop (𝓝 0) :=
  lemma_invariance_sto_system (Submodule.isClosed_of_finiteDimensional S)
    hS₀ hFS hF_meas hw_meas hw_indep hV_meas hW_cont hW_nonneg hW_rad
    hWV hW_zero h_int_step hc0 hc1 h_step

end StochasticInvariance

/-! ### 4. Quadratic and simultaneous finite-dimensional subspace contraction -/

section QuadraticContraction

variable {Ω E ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Norm-squared Lyapunov contraction: if $\|\delta(t, \omega)\|^2$ is integrable and contracts in
expectation by $c < 1$, then both $\|\delta(t, \omega)\|^2 \to 0$ and $\delta(t, \omega) \to 0$
almost surely. -/
theorem ae_tendsto_zero_of_norm_sq_contraction [NormedAddCommGroup E]
    {δ : ℕ → Ω → E} (h_int : ∀ t, Integrable (fun ω ↦ ‖δ t ω‖ ^ 2) μ)
    {c : ℝ} (hc : c < 1)
    (hstep : ∀ t, ∫ ω, ‖δ (t + 1) ω‖ ^ 2 ∂μ ≤ c * ∫ ω, ‖δ t ω‖ ^ 2 ∂μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖δ t ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ δ t ω) atTop (𝓝 0)) := by
  have hstep' : ∀ t, ∫ ω, ‖δ (t + 1) ω‖ ^ 2 ∂μ ≤ max c 0 * ∫ ω, ‖δ t ω‖ ^ 2 ∂μ := fun t ↦
    (hstep t).trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
      (integral_nonneg fun ω ↦ sq_nonneg ‖δ t ω‖))
  have h_sq : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖δ t ω‖ ^ 2) atTop (𝓝 0) :=
    ae_tendsto_zero_of_step_le h_int (fun _ _ ↦ sq_nonneg _)
      (le_max_right c 0) (max_lt hc zero_lt_one) hstep'
  refine ⟨h_sq, ?_⟩
  filter_upwards [h_sq] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_sqrt : Tendsto (fun t ↦ √(‖δ t ω‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hω
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h_sqrt

/-- Coordinate sum-of-squares contraction on $\iota \to \mathbb{R}$: expectation contraction by
$c < 1$ implies almost-sure vanishing of $\sum_i \delta_i(t)^2$, $\delta(t)$, and each coordinate
$\delta_i(t)$. -/
theorem ae_tendsto_zero_of_quadratic_contraction [Fintype ι]
    {δ : ℕ → Ω → (ι → ℝ)}
    (h_int : ∀ t, Integrable (fun ω ↦ ∑ i : ι, (δ t ω i) ^ 2) μ)
    {c : ℝ} (hc : c < 1)
    (hstep : ∀ t, ∫ ω, (∑ i : ι, (δ (t + 1) ω i) ^ 2) ∂μ ≤
      c * ∫ ω, (∑ i : ι, (δ t ω i) ^ 2) ∂μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ ∑ i : ι, (δ t ω i) ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ δ t ω) atTop (𝓝 0)) ∧
      (∀ i : ι, ∀ᵐ ω ∂μ, Tendsto (fun t ↦ δ t ω i) atTop (𝓝 0)) := by
  have hv_nonneg : ∀ t ω, 0 ≤ ∑ i : ι, (δ t ω i) ^ 2 :=
    fun t ω ↦ sum_nonneg fun i _ ↦ sq_nonneg (δ t ω i)
  have hstep' : ∀ t, ∫ ω, (∑ i : ι, (δ (t + 1) ω i) ^ 2) ∂μ ≤
      max c 0 * ∫ ω, (∑ i : ι, (δ t ω i) ^ 2) ∂μ := fun t ↦
    (hstep t).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (integral_nonneg (hv_nonneg t)))
  have h_sum : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ∑ i : ι, (δ t ω i) ^ 2) atTop (𝓝 0) :=
    ae_tendsto_zero_of_step_le h_int hv_nonneg (le_max_right c 0) (max_lt hc zero_lt_one) hstep'
  have h_coord_of_sum : ∀ ω, Tendsto (fun t ↦ ∑ i : ι, (δ t ω i) ^ 2) atTop (𝓝 0) →
      ∀ i : ι, Tendsto (fun t ↦ δ t ω i) atTop (𝓝 0) := fun ω hω i ↦ by
    have h_sq_i : Tendsto (fun t ↦ (δ t ω i) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ sq_nonneg (δ t ω i))
        (fun t ↦ single_le_sum (fun j _ ↦ sq_nonneg (δ t ω j)) (mem_univ i)) hω
    have h_abs_i : Tendsto (fun t ↦ √((δ t ω i) ^ 2)) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h_sq_i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using h_abs_i
  have h_vec : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ δ t ω) atTop (𝓝 0) := by
    filter_upwards [h_sum] with ω hω
    exact tendsto_pi_nhds.mpr (h_coord_of_sum ω hω)
  refine ⟨h_sum, h_vec, fun i ↦ ?_⟩
  filter_upwards [h_sum] with ω hω
  exact h_coord_of_sum ω hω i

/-- Simultaneous subspace upgrade for random linear trajectories: on a finite coordinate space
$\iota \to \mathbb{R}$, pointwise-in-$z_0$ almost-sure convergence to $0$ over $S \le (\iota \to
\mathbb{R})$ upgrades to a single full-measure event holding for all $z_0 \in S$ simultaneously. -/
theorem ae_forall_subspace_tendsto_zero_of_ae_tendsto_zero [Finite ι]
    {S : Submodule ℝ (ι → ℝ)} {A : ℕ → Ω → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (h_tendsto : ∀ z₀ ∈ S, ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ linearStochTrajectory A z₀ t ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ z₀ ∈ S, Tendsto (fun t ↦ linearStochTrajectory A z₀ t ω) atTop (𝓝 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian S
  have h_ae_G : ∀ᵐ ω ∂μ, ∀ g ∈ G,
      Tendsto (fun t ↦ linearStochTrajectory A g t ω) atTop (𝓝 0) :=
    (Filter.eventually_all_finset G).mpr fun g hg ↦ h_tendsto g (hG ▸ Submodule.subset_span hg)
  filter_upwards [h_ae_G] with ω hω z₀ hz₀
  rw [← hG] at hz₀
  refine Submodule.span_induction (fun g hg ↦ hω g hg) ?_ ?_ ?_ hz₀
  · simp only [linearStochTrajectory_zero_left, tendsto_const_nhds]
  · intro x y _ _ hx hy
    simpa only [linearStochTrajectory_add, add_zero] using hx.add hy
  · intro r x _ hx
    simpa only [linearStochTrajectory_smul, smul_zero] using hx.const_smul r

/-- Simultaneous quadratic contraction on a subspace $S \le (\iota \to \mathbb{R})$: if for every
fixed $z_0 \in S$ the sum-of-squares along `linearStochTrajectory A z₀` is integrable and
contracts in expectation by a factor $< 1$, then a single full-measure event witnesses
`linearStochTrajectory A z₀ t ω → 0` simultaneously for all $z_0 \in S$. -/
theorem ae_forall_subspace_tendsto_zero_of_linear_contraction [Fintype ι]
    {S : Submodule ℝ (ι → ℝ)} {A : ℕ → Ω → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (h_int : ∀ z₀ ∈ S, ∀ t,
      Integrable (fun ω ↦ ∑ i : ι, (linearStochTrajectory A z₀ t ω i) ^ 2) μ)
    (h_contr : ∀ z₀ ∈ S, ∃ c < 1, ∀ t,
      ∫ ω, (∑ i : ι, (linearStochTrajectory A z₀ (t + 1) ω i) ^ 2) ∂μ ≤
        c * ∫ ω, (∑ i : ι, (linearStochTrajectory A z₀ t ω i) ^ 2) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ z₀ ∈ S, Tendsto (fun t ↦ linearStochTrajectory A z₀ t ω) atTop (𝓝 0) := by
  refine ae_forall_subspace_tendsto_zero_of_ae_tendsto_zero fun z₀ hz₀ ↦ ?_
  obtain ⟨c, hc, hstep⟩ := h_contr z₀ hz₀
  exact (ae_tendsto_zero_of_quadratic_contraction (h_int z₀ hz₀) hc hstep).2.1

end QuadraticContraction

/-! ### 5. Unconditional non-degenerate joint-hypothesis witness -/

section NondegenerateWitness

private lemma sum_bool_half : ∑ _b : Bool, (1 / 2 : ℝ≥0∞) = 1 := by
  have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, hh,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  norm_num

private noncomputable def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞)) sum_bool_half

private noncomputable def uniformBoolMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformBoolPMF.toMeasure)

private lemma uniformBoolMeasure_map_eval (t : ℕ) :
    uniformBoolMeasure.map (fun ω : ℕ → Bool ↦ ω t) = uniformBoolPMF.toMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformBoolPMF.toMeasure) t

private lemma integral_uniformBoolMeasure_eval (t : ℕ) (g : Bool → ℝ) :
    (∫ ω, g (ω t) ∂uniformBoolMeasure) = (g true + g false) / 2 := by
  have hmap := uniformBoolMeasure_map_eval t
  have hint_eq : (∫ ω, g (ω t) ∂uniformBoolMeasure) = ∫ b, g b ∂uniformBoolPMF.toMeasure := by
    rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [hint_eq, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have hreal : ∀ b : Bool, uniformBoolPMF.toMeasure.real {b} = 1 / 2 := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ b MeasurableSet.of_discrete]
    simp [uniformBoolPMF]
  rw [hreal true, hreal false, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def witnessStep (x : Fin 2 → ℝ) (u : Bool) : Fin 2 → ℝ :=
  if u then ![(3 / 5 : ℝ) * x 0, (4 / 5 : ℝ) * x 1]
  else ![(4 / 5 : ℝ) * x 0, (3 / 5 : ℝ) * x 1]

private lemma measurable_witnessStep :
    Measurable fun p : (Fin 2 → ℝ) × Bool ↦ witnessStep p.1 p.2 := by
  refine Measurable.ite
    ((MeasurableSet.of_discrete (s := ({true} : Set Bool))).preimage measurable_snd) ?_ ?_
  · refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)
    · exact measurable_const.mul ((measurable_pi_apply 1).comp measurable_fst)
  · refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)
    · exact measurable_const.mul ((measurable_pi_apply 1).comp measurable_fst)

/-- Unconditional non-degenerate joint-hypothesis witness theorem instantiating
`lemma_invariance_sto_system` on $\mathcal{S} = \mathbb{R}^2$ (`Set.univ : Set (Fin 2 → ℝ)`)
with i.i.d. uniform `Bool` product noise, non-zero initial state $x_0 = (1, 1)$, genuinely
noise-dependent transition $F$, quadratic Lyapunov function $V_t(x) = W_0(x) = x_0^2 + x_1^2$,
target set $\mathcal{M} = \{0\}$, and contraction factor $c = 1 / 2 \in (0, 1)$. -/
theorem lemma_invariance_sto_system_nondegenerate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (F : (Fin 2 → ℝ) → Bool → (Fin 2 → ℝ)) (x₀ : Fin 2 → ℝ) (w : ℕ → Ω → Bool)
      (V : ℕ → (Fin 2 → ℝ) → ℝ) (W₀ : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧
      IsClosed (Set.univ : Set (Fin 2 → ℝ)) ∧
      x₀ ∈ (Set.univ : Set (Fin 2 → ℝ)) ∧
      x₀ ≠ 0 ∧
      (∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ u, F x u ∈ (Set.univ : Set (Fin 2 → ℝ))) ∧
      F x₀ true ≠ F x₀ false ∧
      (Measurable fun p : (Fin 2 → ℝ) × Bool ↦ F p.1 p.2) ∧
      (∀ t, Measurable (w t)) ∧
      ProbabilityTheory.iIndepFun w μ ∧
      (∀ t (b : Bool), μ.map (w t) {b} = 1 / 2) ∧
      (∀ t, Measurable (V t)) ∧
      ContinuousOn W₀ (Set.univ : Set (Fin 2 → ℝ)) ∧
      (∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), 0 ≤ W₀ z) ∧
      (∀ B, ∃ R, ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), R ≤ ‖z‖ → B ≤ W₀ z) ∧
      (∀ t, ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), W₀ z ≤ V t z) ∧
      (∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), W₀ z = 0 → ∀ t, V t z = 0) ∧
      (∀ t, ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
        Integrable (fun ω ↦ V (t + 1) (F x (w t ω))) μ) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t, ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
        ∫ ω, V (t + 1) (F x (w t ω)) ∂μ ≤ (1 / 2 : ℝ) * V t x) ∧
      lyapunovTargetSet (Set.univ : Set (Fin 2 → ℝ)) V = {0} ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun t ↦ infDist (stochTrajectory F x₀ w t ω)
          (lyapunovTargetSet (Set.univ : Set (Fin 2 → ℝ)) V))
        atTop (𝓝 0)) := by
  let x₀ : Fin 2 → ℝ := ![1, 1]
  let w : ℕ → (ℕ → Bool) → Bool := fun t ω ↦ ω t
  let V : ℕ → (Fin 2 → ℝ) → ℝ := fun _ x ↦ ∑ i : Fin 2, (x i) ^ 2
  let W₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ ∑ i : Fin 2, (x i) ^ 2
  have hprob : IsProbabilityMeasure uniformBoolMeasure := by
    rw [uniformBoolMeasure]; infer_instance
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x₀] at h0
  have hF_ne : witnessStep x₀ true ≠ witnessStep x₀ false := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [witnessStep, x₀] at h0
  have hw_meas : ∀ t, Measurable (w t) := fun t ↦ measurable_pi_apply t
  have hw_indep : ProbabilityTheory.iIndepFun w uniformBoolMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ uniformBoolPMF.toMeasure) (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  have hw_unif : ∀ t (b : Bool), uniformBoolMeasure.map (w t) {b} = 1 / 2 := fun t b ↦ by
    rw [uniformBoolMeasure_map_eval t, PMF.toMeasure_apply_singleton _ b MeasurableSet.of_discrete]
    simp [uniformBoolPMF]
  have hV_cont : Continuous W₀ :=
    continuous_finsetSum univ fun i _ ↦ (continuous_apply i).pow 2
  have hV_meas : ∀ t, Measurable (V t) := fun _ ↦ hV_cont.measurable
  have hW_cont : ContinuousOn W₀ (Set.univ : Set (Fin 2 → ℝ)) := hV_cont.continuousOn
  have hW_nonneg : ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), 0 ≤ W₀ z :=
    fun z _ ↦ sum_nonneg fun i _ ↦ sq_nonneg (z i)
  have hW_rad : ∀ B, ∃ R, ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), R ≤ ‖z‖ → B ≤ W₀ z :=
    isRadiallyUnbounded_sum_sq Set.univ 0
  have hWV : ∀ t, ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), W₀ z ≤ V t z := fun _ _ _ ↦ le_rfl
  have hW_zero : ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)), W₀ z = 0 → ∀ t, V t z = 0 :=
    fun _ _ h _ ↦ h
  have h_int_step : ∀ t, ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      Integrable (fun ω ↦ V (t + 1) (witnessStep x (w t ω))) uniformBoolMeasure := fun t x _ ↦ by
    have hmap : Integrable (fun b ↦ V (t + 1) (witnessStep x b))
        (uniformBoolMeasure.map (w t)) := by
      rw [uniformBoolMeasure_map_eval t]
      exact Integrable.of_finite
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (hw_meas t).aemeasurable).mp hmap
  have hc : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h_step : ∀ t, ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ∫ ω, V (t + 1) (witnessStep x (w t ω)) ∂uniformBoolMeasure ≤ (1 / 2 : ℝ) * V t x := by
    intro t x _
    have h_true : (∑ i : Fin 2, (witnessStep x true i) ^ 2) =
        (9 / 25 : ℝ) * (x 0) ^ 2 + (16 / 25 : ℝ) * (x 1) ^ 2 := by
      simp [witnessStep, Fin.sum_univ_two]; ring
    have h_false : (∑ i : Fin 2, (witnessStep x false i) ^ 2) =
        (16 / 25 : ℝ) * (x 0) ^ 2 + (9 / 25 : ℝ) * (x 1) ^ 2 := by
      simp [witnessStep, Fin.sum_univ_two]; ring
    change ∫ ω, (∑ i : Fin 2, (witnessStep x (w t ω) i) ^ 2) ∂uniformBoolMeasure ≤
      (1 / 2 : ℝ) * ∑ i : Fin 2, (x i) ^ 2
    rw [integral_uniformBoolMeasure_eval t (fun b ↦ ∑ i : Fin 2, (witnessStep x b i) ^ 2),
      h_true, h_false, Fin.sum_univ_two]
    ring_nf
    exact le_rfl
  have hM : lyapunovTargetSet (Set.univ : Set (Fin 2 → ℝ)) V = {0} :=
    lyapunovTargetSet_sum_sq (mem_univ 0)
  have hae := lemma_invariance_sto_system isClosed_univ (mem_univ x₀)
    (fun _ _ _ ↦ mem_univ _) measurable_witnessStep hw_meas hw_indep hV_meas
    hW_cont hW_nonneg hW_rad hWV hW_zero h_int_step hc.1 hc.2 h_step
  exact ⟨ℕ → Bool, inferInstance, uniformBoolMeasure, witnessStep, x₀, w, V, W₀,
    hprob, isClosed_univ, mem_univ x₀, hx₀_ne, fun _ _ _ ↦ mem_univ _, hF_ne,
    measurable_witnessStep, hw_meas, hw_indep, hw_unif, hV_meas, hW_cont,
    hW_nonneg, hW_rad, hWV, hW_zero, h_int_step, hc, h_step, hM, hae⟩

end NondegenerateWitness

end Papers.arxiv_2103_03432
