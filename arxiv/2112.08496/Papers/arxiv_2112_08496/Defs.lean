module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Prescribed-Time Control via Time-Scale Transformation

This module formalizes the core mathematical definitions, normal-form dynamical system, time-scale
function classes, Bell-polynomial inverse-derivative matrix and vector functionals, time-scaled
controllers, and prescribed-time stability predicates for the time-scale transformation control
framework.

## Main declarations

- `Papers.arxiv_2112_08496.incompleteBellPoly_recurrence`: the 1-indexed recurrence relation for
  partial exponential Bell polynomials (`Combinatorics.incompleteBellPoly`).
- `Papers.arxiv_2112_08496.NormalFormSystem`,
  `Papers.arxiv_2112_08496.NormalFormSystem.withDynamics`,
  `Papers.arxiv_2112_08496.IsNormalFormSolution`,
  `Papers.arxiv_2112_08496.SatisfiesVecConstraint`, and
  `Papers.arxiv_2112_08496.IsProblem1Solution`: normal-form nonlinear control systems with
  uncertain matched dynamics and known nonzero input gain on `EuclideanSpace ℝ (Fin n)`, their
  closed-loop trajectories, and the constrained prescribed-time control problem.
- `Papers.arxiv_2112_08496.IsClassK`, `Papers.arxiv_2112_08496.IsClassM`, and
  `Papers.arxiv_2112_08496.TimeScalePair`: $C^n$ strictly increasing surjective time-scale
  transformation classes $\mathcal{K}(\tau)$ and $\mathcal{M}(\tau)$.
- `Papers.arxiv_2112_08496.invDerivBlockPoly`, `Papers.arxiv_2112_08496.invDerivCoeff`,
  `Papers.arxiv_2112_08496.bellTransformMatrix`, `Papers.arxiv_2112_08496.bellTransformVec`,
  and `Papers.arxiv_2112_08496.bellTransformLowerVec`: the multinomial block functionals
  $R_{k,m}$, higher-order inverse-derivative functionals $r_k$, lower-triangular transformation
  $\mathfrak{B}_n[s]$, and vectors $\mathfrak{b}_n[s]$ and $\mathfrak{b}_{n-1}[s]$.
- `Papers.arxiv_2112_08496.timeScaleController`,
  `Papers.arxiv_2112_08496.associatedState`, `Papers.arxiv_2112_08496.transformedState`,
  `Papers.arxiv_2112_08496.associatedControl`,
  `Papers.arxiv_2112_08496.IsTransformedSolution`, `Papers.arxiv_2112_08496.shiftedForward`,
  and `Papers.arxiv_2112_08496.shiftedInverse`: the time-scale controller $\pi(x, t, \tau)$,
  associated state $\xi_\mu$, control input $u_\mu$, transformed system trajectories, and
  $t_0$-shifted time-scale maps $\tilde{\mu}, \tilde{\kappa}$.
- `Papers.arxiv_2112_08496.IsPracticallyPrescribedTimeAttractive`,
  `Papers.arxiv_2112_08496.IsLyapunovStableAt`,
  `Papers.arxiv_2112_08496.IsUniformlyLyapunovStable`,
  `Papers.arxiv_2112_08496.IsPracticallyPrescribedTimeStableAt`, and
  `Papers.arxiv_2112_08496.IsUniformlyPracticallyPrescribedTimeStable`: practical prescribed-time
  attractivity and stability predicates.

## Source correspondence

Formalizes Section II and Section III definitions (`root.tex`,
`arXiv:2112.08496v1`):
- Section II.A (`\eqref{eq:note-1}`): `incompleteBellPoly_recurrence`
- Section II.B (`\eqref{eq:1}`, `\eqref{eq:prob:1-1}`):
  `NormalFormSystem`, `IsNormalFormSolution`, `SatisfiesVecConstraint`, `IsProblem1Solution`
- Section II.C: `IsClassK`, `IsClassM`
- Section II.C (`\eqref{eq:III-3}`–`\eqref{eq:III-5}`): `invDerivBlockPoly`, `invDerivCoeff`,
  `bellTransformMatrix`, `bellTransformVec`, `bellTransformLowerVec`
- Section III (`\eqref{eq:th:1-1}`–`\eqref{eq:th:1-8}`):
  `timeScaleController`, `associatedState`, `associatedControl`, `IsTransformedSolution`,
  `IsPracticallyPrescribedTimeAttractive`, `IsPracticallyPrescribedTimeStableAt`
- Section IV (`\eqref{eq:IV-1}`–`\eqref{eq:IV-2}`): `shiftedForward`, `shiftedInverse`

## Formalization Notes

In `\eqref{eq:note-1}`, the binomial coefficient in the partial Bell polynomial recurrence is
printed with lower index $m - 1$ instead of $i - 1$; `incompleteBellPoly_recurrence` formalizes
the standard recurrence with $\binom{n - 1}{i - 1}$ matching `Combinatorics.incompleteBellPoly`.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix
open scoped Topology

/-! ### Partial Bell polynomial recurrence (`Section II.A`) -/

section BellRecurrence

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Partial Bell polynomial recurrence in 1-based index form:
$$B_{n + 1, m + 1}(s) =
  \sum_{i = 1}^{n - m + 1} \binom{n}{i - 1} s_i B_{n + 1 - i, m}(s).$$ -/
theorem incompleteBellPoly_recurrence (n m : ℕ) (s : ℕ → R) :
    Combinatorics.incompleteBellPoly (n + 1) (m + 1) s =
      ∑ i ∈ Finset.Icc 1 (n - m + 1),
        ((n.choose (i - 1) : ℕ) : R) * s i *
          Combinatorics.incompleteBellPoly (n + 1 - i) m s := by
  rw [Combinatorics.incompleteBellPoly_succ_succ]
  have hbij :
      ∑ j ∈ Finset.range (n + 1),
          (n.choose j : R) * s (j + 1) * Combinatorics.incompleteBellPoly (n - j) m s =
        ∑ i ∈ Finset.Icc 1 (n + 1),
          ((n.choose (i - 1) : ℕ) : R) * s i *
            Combinatorics.incompleteBellPoly (n + 1 - i) m s := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      simp
  rw [hbij]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot
  have hlt : n + 1 - i < m := by omega
  rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hlt s, mul_zero]

end BellRecurrence

/-! ### Normal-form nonlinear control system and problem statement (`Section II.B`) -/

section SystemModel

/-- An $n$-dimensional nonlinear control system in normal form (`\eqref{eq:1}`) satisfying
Assumption `\label{ass:1}`:
$$\dot{x}_i = x_{i+1} \quad (1 \le i \le n - 1), \qquad \dot{x}_n = f(x, u, t) + g(x, t) u,$$
where $f(x, u, t) \in \mathcal{F}(x, u, t)$ is the unknown matched nonlinearity and $g(x, t) \ne 0$
is the known nonzero input gain. -/
@[ext]
structure NormalFormSystem (n : ℕ) where
  /-- Unknown matched nonlinear dynamics $f(x, u, t)$. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ
  /-- Known nonzero scalar input gain $g(x, t)$. -/
  g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  /-- Known set-valued uncertainty bound $\mathcal{F}(x, u, t) \subset \mathbb{R}$. -/
  F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → Set ℝ
  /-- Nonzero input gain condition $g(x, t) \ne 0$ for all $x \in \mathbb{R}^n$ and $t \ge 0$. -/
  gain_ne_zero : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 ≤ t → g x t ≠ 0
  /-- Matched uncertainty containment $f(x, u, t) \in \mathcal{F}(x, u, t)$. -/
  f_mem_F : ∀ x : EuclideanSpace ℝ (Fin n), ∀ u t : ℝ, 0 ≤ t → f x u t ∈ F x u t

/-- Replace the nominal matched nonlinearity `sys.f` with any admissible realization `f'` taking
values in the uncertainty set `sys.F`. -/
def NormalFormSystem.withDynamics {n : ℕ} (sys : NormalFormSystem n)
    (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin n), ∀ u t : ℝ, 0 ≤ t → f' x u t ∈ sys.F x u t) :
    NormalFormSystem n where
  f := f'
  g := sys.g
  F := sys.F
  gain_ne_zero := sys.gain_ne_zero
  f_mem_F := hf'

@[simp]
theorem NormalFormSystem.withDynamics_f {n : ℕ} (sys : NormalFormSystem n)
    (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin n), ∀ u t : ℝ, 0 ≤ t → f' x u t ∈ sys.F x u t) :
    (sys.withDynamics f' hf').f = f' :=
  rfl

@[simp]
theorem NormalFormSystem.withDynamics_g {n : ℕ} (sys : NormalFormSystem n)
    (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin n), ∀ u t : ℝ, 0 ≤ t → f' x u t ∈ sys.F x u t) :
    (sys.withDynamics f' hf').g = sys.g :=
  rfl

@[simp]
theorem NormalFormSystem.withDynamics_F {n : ℕ} (sys : NormalFormSystem n)
    (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x : EuclideanSpace ℝ (Fin n), ∀ u t : ℝ, 0 ≤ t → f' x u t ∈ sys.F x u t) :
    (sys.withDynamics f' hf').F = sys.F :=
  rfl

/-- A state-input trajectory $(x, u)$ is a solution of the normal-form system `sys` on time
interval `I` (with respect to within-interval derivatives `HasDerivWithinAt`) if
$\dot{x}_i = x_{i+1}$ for $1 \le i \le n - 1$ and $\dot{x}_n = f(x, u, t) + g(x, t) u$ on `I`. -/
def IsNormalFormSolution {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ i : Fin (n - 1),
    HasDerivWithinAt (fun s ↦ x s ⟨i.1, by omega⟩) (x t ⟨i.1 + 1, by omega⟩) I t) ∧
  (∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ x s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (sys.f (x t) (u t) t + sys.g (x t) t * u t) I t)

theorem isNormalFormSolution_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsNormalFormSolution hn sys u x I ↔
      (∀ t ∈ I, ∀ i : Fin (n - 1),
        HasDerivWithinAt (fun s ↦ x s ⟨i.1, by omega⟩) (x t ⟨i.1 + 1, by omega⟩) I t) ∧
      (∀ t ∈ I,
        HasDerivWithinAt (fun s ↦ x s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          (sys.f (x t) (u t) t + sys.g (x t) t * u t) I t) :=
  Iff.rfl

/-- General vector-valued time-varying constraint objective (`\eqref{eq:prob:1-1}`):
$h(x(t), u(t), t) \in \mathcal{H}(t)$ for all $t \in I$. -/
def SatisfiesVecConstraint {n : ℕ} {E : Type*}
    (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E) (H : ℝ → Set E)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, h (x t) (u t) t ∈ H t

theorem satisfiesVecConstraint_def {n : ℕ} {E : Type*}
    (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E) (H : ℝ → Set E)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ) (I : Set ℝ) :
    SatisfiesVecConstraint h H x u I ↔ ∀ t ∈ I, h (x t) (u t) t ∈ H t :=
  Iff.rfl

/-- Closed-loop prescribed-time trajectory predicate (`\eqref{eq:th:1-3}`/`\eqref{eq:prob:1-1}`):
for a feedback law $\pi(\cdot, \cdot, \tau)$, initial time $t_0$, initial state $x_0$, and horizon
$\tau \in \mathcal{T}$, every trajectory of `sys` under $u(t) = \pi(x(t), t, \tau)$ with
$x(t_0) = x_0$ satisfies $h(x(t), u(t), t) \in \mathcal{H}(t)$ for all $t \in [t_0, t_0 + \tau)$. -/
def IsProblem1Solution {n : ℕ} {E : Type*} (hn : 0 < n) (sys : NormalFormSystem n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E) (H : ℝ → Set E)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
    ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      x t₀ = x₀ →
      IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
        (Set.Ico t₀ (t₀ + τ)) →
      SatisfiesVecConstraint h H x (fun t ↦ π (x t) t τ) (Set.Ico t₀ (t₀ + τ))

theorem isProblem1Solution_def {n : ℕ} {E : Type*} (hn : 0 < n) (sys : NormalFormSystem n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E) (H : ℝ → Set E)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProblem1Solution hn sys h H t₀ π T x₀ ↔
      ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          x t₀ = x₀ →
          IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
            (Set.Ico t₀ (t₀ + τ)) →
          SatisfiesVecConstraint h H x (fun t ↦ π (x t) t τ) (Set.Ico t₀ (t₀ + τ)) :=
  Iff.rfl

end SystemModel

/-! ### Time-scale transformation function classes $\mathcal{K}(\tau)$ and $\mathcal{M}(\tau)$ -/

section TimeScaleClasses

/-- Class $\mathcal{K}(\tau)$ (Definition `\label{def:1}`): a $C^n$ function
$\kappa : [0, \tau) \to [0, \infty)$ with $\tau > 0$, $\dot{\kappa}(t) > 0$ on $[0, \tau)$,
$\kappa(0) = 0$, and $\lim_{t \to \tau^-} \kappa(t) = \infty$. -/
def IsClassK (n : ℕ) (τ : ℝ) (κ : ℝ → ℝ) : Prop :=
  0 < τ ∧
  ContDiffOn ℝ n κ (Set.Ico 0 τ) ∧
  (∀ t ∈ Set.Ico 0 τ, 0 < derivWithin κ (Set.Ico 0 τ) t) ∧
  κ 0 = 0 ∧
  Tendsto κ (nhdsWithin τ (Set.Iio τ)) atTop

theorem isClassK_def (n : ℕ) (τ : ℝ) (κ : ℝ → ℝ) :
    IsClassK n τ κ ↔
      0 < τ ∧
      ContDiffOn ℝ n κ (Set.Ico 0 τ) ∧
      (∀ t ∈ Set.Ico 0 τ, 0 < derivWithin κ (Set.Ico 0 τ) t) ∧
      κ 0 = 0 ∧
      Tendsto κ (nhdsWithin τ (Set.Iio τ)) atTop :=
  Iff.rfl

/-- Class $\mathcal{M}(\tau)$ (Definition `\label{def:2}`): a $C^n$ function
$\mu : [0, \infty) \to [0, \tau)$ with $\tau > 0$, $\dot{\mu}(t) > 0$ on $[0, \infty)$,
$\mu(0) = 0$, $\mu([0, \infty)) \subseteq [0, \tau)$, and $\lim_{t \to \infty} \mu(t) = \tau$. -/
def IsClassM (n : ℕ) (τ : ℝ) (μ : ℝ → ℝ) : Prop :=
  0 < τ ∧
  ContDiffOn ℝ n μ (Set.Ici 0) ∧
  (∀ t ∈ Set.Ici 0, 0 < derivWithin μ (Set.Ici 0) t) ∧
  μ 0 = 0 ∧
  (∀ t ∈ Set.Ici 0, μ t ∈ Set.Ico 0 τ) ∧
  Tendsto μ atTop (nhds τ)

theorem isClassM_def (n : ℕ) (τ : ℝ) (μ : ℝ → ℝ) :
    IsClassM n τ μ ↔
      0 < τ ∧
      ContDiffOn ℝ n μ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici 0, 0 < derivWithin μ (Set.Ici 0) t) ∧
      μ 0 = 0 ∧
      (∀ t ∈ Set.Ici 0, μ t ∈ Set.Ico 0 τ) ∧
      Tendsto μ atTop (nhds τ) :=
  Iff.rfl

/-- Mutual inverse pair $(\mu, \kappa)$ with $\mu \in \mathcal{M}(\tau)$ on $[0, \infty)$ and
$\kappa = \mu^{-1} \in \mathcal{K}(\tau)$ on $[0, \tau)$. -/
@[ext]
structure TimeScalePair (n : ℕ) (τ : ℝ) where
  /-- Forward time-scale map $\mu : [0, \infty) \to [0, \tau)$. -/
  μ : ℝ → ℝ
  /-- Inverse time-scale map $\kappa : [0, \tau) \to [0, \infty)$. -/
  κ : ℝ → ℝ
  /-- $\mu \in \mathcal{M}(\tau)$. -/
  isClassM_μ : IsClassM n τ μ
  /-- $\kappa \in \mathcal{K}(\tau)$. -/
  isClassK_κ : IsClassK n τ κ
  /-- Left inverse identity $\kappa(\mu(t)) = t$ for $t \in [0, \infty)$. -/
  κ_comp_μ : ∀ t ∈ Set.Ici 0, κ (μ t) = t
  /-- Right inverse identity $\mu(\kappa(s)) = s$ for $s \in [0, \tau)$. -/
  μ_comp_κ : ∀ s ∈ Set.Ico 0 τ, μ (κ s) = s

/-- Shifted forward time-scale map $\tilde{\mu}(t) = \mu(t - t_0) + t_0$ (`\eqref{eq:IV-1}`). -/
def shiftedForward (μ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  μ (t - t₀) + t₀

theorem shiftedForward_def (μ : ℝ → ℝ) (t₀ t : ℝ) :
    shiftedForward μ t₀ t = μ (t - t₀) + t₀ :=
  rfl

/-- Shifted inverse time-scale map $\tilde{\kappa}(s) = \kappa(s - t_0) + t_0$
(`\eqref{eq:IV-2}`). -/
def shiftedInverse (κ : ℝ → ℝ) (t₀ s : ℝ) : ℝ :=
  κ (s - t₀) + t₀

theorem shiftedInverse_def (κ : ℝ → ℝ) (t₀ s : ℝ) :
    shiftedInverse κ t₀ s = κ (s - t₀) + t₀ :=
  rfl

end TimeScaleClasses

/-! ### Inverse-derivative functionals $R_{k,m}$, $r_k$, matrix $\mathfrak{B}_n$, and vector
$\mathfrak{b}_n$ (`Section II.C`) -/

section BellFunctionals

variable {R : Type*}

/-- Multinomial block functional $R_{k, m}(s^{(2)}, \dots, s^{(k - m + 2)})$ (`\eqref{eq:III-5}`):
for a 1-indexed sequence `s : ℕ → R` where `s j` denotes $s^{(j)}$, $R_{0, 0} = 1$, $R_{k, 0} = 0$
for $k \ge 1$, and for $m \ge 1$,
$$R_{k, m} = \frac{1}{m!}
  \sum_{\substack{c : \mathrm{Fin}\, m \to \{2, \dots, k+1\} \\ \sum_{l=0}^{m-1} c_l = k + m}}
  \frac{(k+m)!}{\prod_{l=0}^{m-1} c_l!} \prod_{l=0}^{m-1} s_{c_l}.$$ -/
def invDerivBlockPoly [Field R] (k m : ℕ) (s : ℕ → R) : R :=
  if m = 0 then (if k = 0 then 1 else 0)
  else
    (((m.factorial : ℕ) : R)⁻¹) *
      ∑ c ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)).filter
          (fun c ↦ ∑ l : Fin m, c l = k + m),
        ((((k + m).factorial : ℕ) : R) / (∏ l : Fin m, ((c l).factorial : ℕ) : R)) *
          ∏ l : Fin m, s (c l)

theorem invDerivBlockPoly_def [Field R] (k m : ℕ) (s : ℕ → R) :
    invDerivBlockPoly k m s =
      if m = 0 then (if k = 0 then 1 else 0)
      else
        (((m.factorial : ℕ) : R)⁻¹) *
          ∑ c ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 2 (k + 1)).filter
              (fun c ↦ ∑ l : Fin m, c l = k + m),
            ((((k + m).factorial : ℕ) : R) / (∏ l : Fin m, ((c l).factorial : ℕ) : R)) *
              ∏ l : Fin m, s (c l) :=
  rfl

/-- Higher-order inverse derivative functional $r_j[s]$ (`\eqref{eq:III-4}`): for $j = k + 1 \ge 1$,
$$r_{k+1}[s] = \frac{1}{s_1^{k+1}} \sum_{m=0}^k \frac{(-1)^m}{s_1^m} R_{k, m}(s),$$
and $r_0[s] = 0$. -/
def invDerivCoeff [Field R] (j : ℕ) (s : ℕ → R) : R :=
  match j with
  | 0 => 0
  | k + 1 =>
      (s 1)⁻¹ ^ (k + 1) *
        ∑ m ∈ Finset.range (k + 1), (-1 : R) ^ m * (s 1)⁻¹ ^ m * invDerivBlockPoly k m s

theorem invDerivCoeff_def [Field R] (k : ℕ) (s : ℕ → R) :
    invDerivCoeff (k + 1) s =
      (s 1)⁻¹ ^ (k + 1) *
        ∑ m ∈ Finset.range (k + 1), (-1 : R) ^ m * (s 1)⁻¹ ^ m * invDerivBlockPoly k m s :=
  rfl

@[simp]
theorem invDerivCoeff_zero [Field R] (s : ℕ → R) :
    invDerivCoeff 0 s = 0 :=
  rfl

/-- The $n \times n$ lower-triangular Bell-polynomial state transformation matrix
$\mathfrak{B}_n[s]$ (`\eqref{eq:III-3}`), acting on a 1-indexed sequence of derivatives `s : ℕ → R`:
$$\mathfrak{B}_n[s]_{i, j} = \begin{cases}
  B_{i, j}\big(r_1[s], \dots, r_{i - j + 1}[s]\big) & j \le i \\
  0 & i < j
\end{cases}$$
for 0-based indices $i, j \in \mathrm{Fin}\, n$ (matching $i+1, j+1$ in 1-based notation). -/
def bellTransformMatrix [Field R] [CharZero R] (n : ℕ) (s : ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 ≤ i.1 then
      Combinatorics.incompleteBellPoly i.1 j.1 (fun m ↦ invDerivCoeff m s)
    else
      0

theorem bellTransformMatrix_apply [Field R] [CharZero R] (n : ℕ) (s : ℕ → R)
    (i j : Fin n) :
    bellTransformMatrix n s i j =
      if j.1 ≤ i.1 then
        Combinatorics.incompleteBellPoly i.1 j.1 (fun m ↦ invDerivCoeff m s)
      else
        0 :=
  rfl

/-- The $n$-dimensional Bell transformation vector $\mathfrak{b}_n[s] \in \mathbb{R}^n$ forming the
first $n$ entries of row $n + 1$ of $\mathfrak{B}_{n+1}[s]$ (`\eqref{eq:III-5}`):
$$\mathfrak{b}_n[s]_j = B_{n, j}\big(r_1[s], \dots, r_{n - j + 1}[s]\big),
  \qquad j = 0, \dots, n - 1.$$ -/
noncomputable def bellTransformVec (n : ℕ) (s : ℕ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun j : Fin n ↦
    Combinatorics.incompleteBellPoly n j.1 (fun m ↦ invDerivCoeff m s)

@[simp]
theorem bellTransformVec_apply (n : ℕ) (s : ℕ → ℝ) (j : Fin n) :
    bellTransformVec n s j = Combinatorics.incompleteBellPoly n j.1 (fun m ↦ invDerivCoeff m s) :=
  rfl

/-- The $(n - 1)$-dimensional lower vector $\mathfrak{b}_{n - 1}[s]$ (`\eqref{eq:III-5}`),
corresponding to the first $n - 1$ entries of row $n$ of $\mathfrak{B}_n[s]$. -/
noncomputable def bellTransformLowerVec (n : ℕ) (s : ℕ → ℝ) : EuclideanSpace ℝ (Fin (n - 1)) :=
  bellTransformVec (n - 1) s

theorem bellTransformLowerVec_def (n : ℕ) (s : ℕ → ℝ) :
    bellTransformLowerVec n s = bellTransformVec (n - 1) s :=
  rfl

end BellFunctionals

/-! ### Derivative sequences, controllers, and associated variables (`Sections III–IV`) -/

section ControllersAndSystems

/-- 1-indexed sequence of within-interval derivatives of a real function $s$ along interval $I$ at
point $t$: `derivWithinSeq s I t k = iteratedDerivWithin k s I t`. -/
noncomputable def derivWithinSeq (s : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : ℕ → ℝ :=
  fun k ↦ iteratedDerivWithin k s I t

theorem derivWithinSeq_def (s : ℝ → ℝ) (I : Set ℝ) (t : ℝ) (k : ℕ) :
    derivWithinSeq s I t k = iteratedDerivWithin k s I t :=
  rfl

/-- Associated infinite-time state $\xi_\mu = \mathfrak{B}_n[\mu(\Delta t)] \xi$
(`\eqref{eq:th:1-6}`). -/
noncomputable def associatedState (n : ℕ) (μ : ℝ → ℝ) (t₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm
    (bellTransformMatrix n (derivWithinSeq μ (Set.Ici 0) (t - t₀)) *ᵥ ξ.ofLp)

theorem associatedState_def (n : ℕ) (μ : ℝ → ℝ) (t₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    associatedState n μ t₀ ξ t =
      (WithLp.equiv 2 (Fin n → ℝ)).symm
        (bellTransformMatrix n (derivWithinSeq μ (Set.Ici 0) (t - t₀)) *ᵥ ξ.ofLp) :=
  rfl

/-- Associated prescribed-time state $x_\kappa = \mathfrak{B}_n[\kappa(\Delta t)] x$
(`\eqref{eq:th:1-2}`). -/
noncomputable def transformedState (n : ℕ) (κ : ℝ → ℝ) (t₀ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm
    (bellTransformMatrix n (derivWithinSeq κ (Set.Ico 0 τ) (t - t₀)) *ᵥ x.ofLp)

theorem transformedState_def (n : ℕ) (κ : ℝ → ℝ) (t₀ τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    transformedState n κ t₀ τ x t =
      (WithLp.equiv 2 (Fin n → ℝ)).symm
        (bellTransformMatrix n (derivWithinSeq κ (Set.Ico 0 τ) (t - t₀)) *ᵥ x.ofLp) :=
  rfl

/-- Prescribed-time state-feedback controller $\pi(x, t, \tau)$ (`\eqref{eq:th:1-1}`):
$$\pi(x, t, \tau) = \frac{\dot{\kappa}(\Delta t)^n}{g(x, t)}
  \left(\pi_0(x_\kappa, t_\kappa) - \mathfrak{b}_n[\kappa(\Delta t)]^T x\right).$$ -/
noncomputable def timeScaleController {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (κ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t τ : ℝ) : ℝ :=
  let Δt := t - t₀
  let s := derivWithinSeq (κ τ) (Set.Ico 0 τ) Δt
  let xκ := transformedState n (κ τ) t₀ τ x t
  let tκ := κ τ Δt + t₀
  ((s 1) ^ n / g x t) * (π₀ xκ tκ - @inner ℝ _ _ (bellTransformVec n s) x)

theorem timeScaleController_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (κ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t τ : ℝ) :
    timeScaleController g κ π₀ t₀ x t τ =
      ((derivWithinSeq (κ τ) (Set.Ico 0 τ) (t - t₀) 1) ^ n / g x t) *
        (π₀ (transformedState n (κ τ) t₀ τ x t) (κ τ (t - t₀) + t₀) -
          @inner ℝ _ _ (bellTransformVec n (derivWithinSeq (κ τ) (Set.Ico 0 τ) (t - t₀))) x) :=
  rfl

/-- Associated prescribed-time control input $u_\mu(\xi, t)$ (`\eqref{eq:th:1-7}`):
$$u_\mu(\xi, t) = \frac{1}{g(\xi_\mu, t_\mu)}
  \left(\frac{\pi_0(\xi, t)}{\dot{\mu}(\Delta t)^n} +
    \mathfrak{b}_n[\mu(\Delta t)]^T \xi\right).$$ -/
noncomputable def associatedControl {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (μ : ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  let Δt := t - t₀
  let s := derivWithinSeq μ (Set.Ici 0) Δt
  let ξμ := associatedState n μ t₀ ξ t
  let tμ := μ Δt + t₀
  (g ξμ tμ)⁻¹ * (π₀ ξ t / (s 1) ^ n + @inner ℝ _ _ (bellTransformVec n s) ξ)

theorem associatedControl_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (μ : ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    associatedControl g μ π₀ t₀ ξ t =
      (g (associatedState n μ t₀ ξ t) (μ (t - t₀) + t₀))⁻¹ *
        (π₀ ξ t / (derivWithinSeq μ (Set.Ici 0) (t - t₀) 1) ^ n +
          @inner ℝ _ _ (bellTransformVec n (derivWithinSeq μ (Set.Ici 0) (t - t₀))) ξ) :=
  rfl

/-- Closed-loop transformed infinite-time system (`\eqref{eq:th:1-4}`) on $[t_0, \infty)$:
$$\dot{\xi}_i = \xi_{i+1} \quad (1 \le i \le n - 1), \qquad
  \dot{\xi}_n = \dot{\mu}(\Delta t)^n f_\mu(\xi, t) + \pi_0(\xi, t).$$ -/
def IsTransformedSolution {n : ℕ} (hn : 0 < n) (μ : ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (t₀ : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ i : Fin (n - 1),
    HasDerivWithinAt (fun s ↦ ξ s ⟨i.1, by omega⟩) (ξ t ⟨i.1 + 1, by omega⟩) I t) ∧
  (∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ ξ s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      ((derivWithinSeq μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t) I t)

theorem isTransformedSolution_def {n : ℕ} (hn : 0 < n) (μ : ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (t₀ : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsTransformedSolution hn μ π₀ fμ t₀ ξ I ↔
      (∀ t ∈ I, ∀ i : Fin (n - 1),
        HasDerivWithinAt (fun s ↦ ξ s ⟨i.1, by omega⟩) (ξ t ⟨i.1 + 1, by omega⟩) I t) ∧
      (∀ t ∈ I,
        HasDerivWithinAt (fun s ↦ ξ s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          ((derivWithinSeq μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t) I t) :=
  Iff.rfl

end ControllersAndSystems

/-! ### Stability and practical prescribed-time attractivity predicates (`Definition 3`) -/

section StabilityPredicates

/-- Global practical prescribed-time attractivity with error $\varsigma \ge 0$
(Definition `\label{def:PTS}`, item 1, including ideal prescribed-time attractivity at
$\varsigma = 0$ per Remark `\label{rem:1p}`): for every $\tau \in \mathcal{T}$ and admissible
closed-loop solution $x$ on $[t_0, t_0 + \tau)$, the left limit
$\lim_{t \to t_0 + \tau^-} \|x(t)\|$ exists and is $\le \varsigma$. -/
def IsPracticallyPrescribedTimeAttractive {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
    ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
    ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
        (Set.Ico t₀ (t₀ + τ)) →
      ∃ l : ℝ, l ≤ ς ∧
        Tendsto (fun t ↦ ‖x t‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds l)

theorem isPracticallyPrescribedTimeAttractive_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) :
    IsPracticallyPrescribedTimeAttractive hn sys t₀ π T ς ↔
      ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
            (Set.Ico t₀ (t₀ + τ)) →
          ∃ l : ℝ, l ≤ ς ∧
            Tendsto (fun t ↦ ‖x t‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds l) :=
  Iff.rfl

/-- Global Lyapunov stability (uniform with respect to $t_0$) of the closed-loop normal-form system
on $[t_0, t_0 + \tau)$ for every $\tau \in \mathcal{T}$. -/
def IsUniformlyLyapunovStable {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δ →
        IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε

theorem isUniformlyLyapunovStable_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) :
    IsUniformlyLyapunovStable hn sys π T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
          ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
          ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            ‖x t₀‖ < δ →
            IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
              (Set.Ico t₀ (t₀ + τ)) →
            ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε :=
  Iff.rfl

/-- Global Lyapunov stability at fixed initial time $t_0$ of the closed-loop normal-form system
on $[t_0, t_0 + \tau)$ for every $\tau \in \mathcal{T}$. -/
def IsLyapunovStableAt {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δ →
        IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε

theorem isLyapunovStableAt_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) :
    IsLyapunovStableAt hn sys t₀ π T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
          ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
          ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            ‖x t₀‖ < δ →
            IsNormalFormSolution hn (sys.withDynamics f' hf') (fun t ↦ π (x t) t τ) x
              (Set.Ico t₀ (t₀ + τ)) →
            ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε :=
  Iff.rfl

/-- Global practically prescribed-time stability at fixed $t_0$
(Definition `\label{def:PTS}`, item 2). -/
def IsPracticallyPrescribedTimeStableAt {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  IsLyapunovStableAt hn sys t₀ π T ∧
  IsPracticallyPrescribedTimeAttractive hn sys t₀ π T ς

theorem isPracticallyPrescribedTimeStableAt_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (t₀ : ℝ) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) :
    IsPracticallyPrescribedTimeStableAt hn sys t₀ π T ς ↔
      IsLyapunovStableAt hn sys t₀ π T ∧
      IsPracticallyPrescribedTimeAttractive hn sys t₀ π T ς :=
  Iff.rfl

/-- Global uniformly practically prescribed-time stability
(Definition `\label{def:PTS}`, item 2). -/
def IsUniformlyPracticallyPrescribedTimeStable {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  IsUniformlyLyapunovStable hn sys π T ∧
  ∀ t₀ : ℝ, 0 ≤ t₀ → IsPracticallyPrescribedTimeAttractive hn sys t₀ π T ς

theorem isUniformlyPracticallyPrescribedTimeStable_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (π : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (T : Set ℝ) (ς : ℝ) :
    IsUniformlyPracticallyPrescribedTimeStable hn sys π T ς ↔
      IsUniformlyLyapunovStable hn sys π T ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → IsPracticallyPrescribedTimeAttractive hn sys t₀ π T ς :=
  Iff.rfl

end StabilityPredicates

end Papers.arxiv_2112_08496

end
