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

public import Papers.arxiv_2112_08496.TrajectoryCorrespondence

/-!
# Main Results: Time-Scale Equivalence and State/Input Constraints (`Theorem 1`, `Corollaries 1–2`)

This module formalizes Theorem 1 and Corollaries 1–2 of Section III of Shakouri and Assadian
(`arXiv:2112.08496v1`):

1. **Theorem 1 (`\label{th:1}`, `\eqref{eq:th:1-1}`–`\eqref{eq:th:1-8}`)**:
   `Papers.arxiv_2112_08496.theorem1_timeScaleEquivalence` and
   `Papers.arxiv_2112_08496.theorem1_timeScaleEquivalence_pair` establish that a feedback law
   $\pi(x, t, \tau)$ constructed via the Bell-polynomial time-scale transformation solves the
   constrained prescribed-time control problem on $[t_0, t_0 + \tau)$ for every $f \in \mathcal{F}$
   and $\tau \in \mathcal{T}$ if and only if the associated infinite-time system satisfies the
   transformed constraint $h(\xi_\mu, u_\mu, t_\mu) \in \mathcal{H}(t_\mu)$ on $[t_0, \infty)$ for
   every $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and $\tau \in \mathcal{T}$.
2. **Corollary 1 (`\label{corollary:2}`, `\eqref{eq:cor:2-1}`)**:
   `Papers.arxiv_2112_08496.corollary1_stateBound_of_fixed`,
   `Papers.arxiv_2112_08496.corollary1_stateBound_uniform`, and
   `Papers.arxiv_2112_08496.corollary1_stateBound` establish the time-varying state-norm
   envelope equivalence
   $$\|x(t)\| \le \sigma \|x(t_0)\| \zeta(\Delta t) \iff
     \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le
     \sigma \|\mathfrak{B}_n[\mu(0)]\xi(t_0)\| \zeta(\mu(\Delta t)).$$
3. **Corollary 2 (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`)**:
   `Papers.arxiv_2112_08496.corollary2_inputBound` and
   `Papers.arxiv_2112_08496.corollary2_inputBound_of_abs_gain_one` establish the input-constraint
   equivalence $|u(t)| \le \upsilon(\Delta t) \iff |u_\mu(\xi(t), t)| \le \upsilon(\mu(\Delta t))$,
   retaining the $1 / g(\xi_\mu, t_\mu)$ factor from `\eqref{eq:th:1-7}` (and recovering the
   simplified expression `\eqref{eq:cor:3-1}` when $|g(x, t)| = 1$).

## Source correspondence

Formalizes Section III (`\label{th:1}`,
`\eqref{eq:th:1-1}`–`\eqref{eq:cor:3-1}`) of `root.tex`
(`arXiv:2112.08496v1`).

## Formalization Notes

In Corollary 2 (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`), the factor $1 / g(\xi_\mu, t_\mu)$
from `\eqref{eq:th:1-7}` was omitted inside the left-hand absolute value; `corollary2_inputBound`
formalizes the exact condition $|u_\mu(\xi(t), t)| \le \upsilon(\mu(\Delta t))$ and
`corollary2_inputBound_of_abs_gain_one` recovers `\eqref{eq:cor:3-1}` when $|g| = 1$.
See `README.md#formalization-notes` and `Papers/arxiv_2112_08496/Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped Topology

/-! ### Transformed problem formulation and trajectory correspondence -/

section TransformedProblem

/-- Construct a `TimeScalePair n τ` for each $\tau \in T$ from families of class $\mathcal{M}(\tau)$
and $\mathcal{K}(\tau)$ mutual-inverse functions. -/
def timeScalePairOfFamily {n : ℕ} (T : Set ℝ) (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s) :
    ∀ τ ∈ T, TimeScalePair n τ := fun τ hτ ↦
  ⟨μ τ, κ τ, hμ τ hτ, hκ τ hτ, hκμ τ hτ, hμκ τ hτ⟩

@[simp]
theorem timeScalePairOfFamily_μ {n : ℕ} (T : Set ℝ) (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s) (τ : ℝ) (hτ : τ ∈ T) :
    (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ).μ = μ τ :=
  rfl

@[simp]
theorem timeScalePairOfFamily_κ {n : ℕ} (T : Set ℝ) (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s) (τ : ℝ) (hτ : τ ∈ T) :
    (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ).κ = κ τ :=
  rfl

/-- Transformed infinite-time problem predicate (`\eqref{eq:th:1-4}`–`\eqref{eq:th:1-8}`):
for every $\tau \in \mathcal{T}$, every admissible transformed disturbance
$f_\mu(\xi, t) \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$, and every trajectory $\xi$ of the
transformed system `\eqref{eq:th:1-4}` starting at $\xi(t_0) = \mathfrak{B}_n[\kappa(0)] x_0$,
the transformed objective $h(\xi_\mu, u_\mu, t_\mu) \in \mathcal{H}(t_\mu)$ holds for all
$t \in [t_0, \infty)$. -/
def IsTransformedProblem1Solution {n : ℕ} {E : Type*} (hn : 0 < n)
    (sys : NormalFormSystem n) (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E)
    (H : ℝ → Set E) (t₀ : ℝ) (μ κ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
    (∀ ξ' t, t ∈ Set.Ici t₀ →
      fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
        (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
    ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
      ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
      IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
      ∀ t ∈ Set.Ici t₀,
        h (associatedState n (μ τ) t₀ (ξ t) t)
          (associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t) (μ τ (t - t₀) + t₀) ∈
          H (μ τ (t - t₀) + t₀)

theorem isTransformedProblem1Solution_def {n : ℕ} {E : Type*} (hn : 0 < n)
    (sys : NormalFormSystem n) (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E)
    (H : ℝ → Set E) (t₀ : ℝ) (μ κ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsTransformedProblem1Solution hn sys h H t₀ μ κ π₀ T x₀ ↔
      ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀,
            h (associatedState n (μ τ) t₀ (ξ t) t)
              (associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t) (μ τ (t - t₀) + t₀) ∈
              H (μ τ (t - t₀) + t₀) :=
  Iff.rfl

private lemma shiftedForward_self_of_pair {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ) (t₀ : ℝ) :
    shiftedForward pair.μ t₀ t₀ = t₀ := by
  rw [shiftedForward_def, sub_self, pair.isClassM_μ.2.2.2.1, zero_add]

/-- Initial-time inverse identity
$\mathfrak{B}_n[\mu(0)](\mathfrak{B}_n[\kappa(0)] x_0) = x_0$. -/
theorem associatedState_transformedState_self {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (μ κ : ℝ → ℝ) (hM : IsClassM n τ μ) (hK : IsClassK n τ κ)
    (hκμ : ∀ t ∈ Set.Ici 0, κ (μ t) = t) (hμκ : ∀ s ∈ Set.Ico 0 τ, μ (κ s) = s)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    associatedState n μ t₀ (transformedState n κ t₀ τ x₀ t₀) t₀ = x₀ := by
  let pair : TimeScalePair n τ := ⟨μ, κ, hM, hK, hκμ, hμκ⟩
  have ht₀_mem : t₀ ∈ Set.Ico t₀ (t₀ + τ) := ⟨le_rfl, by linarith [hM.1]⟩
  have h := associatedState_transformedState hn pair t₀ x₀ ht₀_mem
  simpa [pair, shiftedInverse_def, hK.2.2.2.1] using h

/-- Initial-time norm preservation $\|\mathfrak{B}_n[\mu(0)] \xi(t_0)\| = \|x(t_0)\|$ for
coupled trajectories. -/
theorem norm_associatedState_self_eq {n : ℕ} {τ : ℝ}
    (pair : TimeScalePair n τ) (t₀ : ℝ) {x ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hstate : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t) :
    ‖associatedState n pair.μ t₀ (ξ t₀) t₀‖ = ‖x t₀‖ := by
  have h0 := hstate t₀ self_mem_Ici
  rw [shiftedForward_self_of_pair pair t₀] at h0
  rw [h0]

/-- Family-indexed forward trajectory correspondence from `\eqref{eq:th:1-4}` to
`\eqref{eq:1}`. -/
theorem exists_normalForm_of_transformed_family {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    {τ : ℝ} (hτ : τ ∈ T)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hfμ : ∀ ξ t, t ∈ Set.Ici t₀ →
      fμ ξ t ∈ sys.F (associatedState n (μ τ) t₀ ξ t)
        (associatedControl sys.g (μ τ) π₀ t₀ ξ t) (μ τ (t - t₀) + t₀))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (hξ : IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀)) :
    ∃ (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
      (hf' : ∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s)
      (x : ℝ → EuclideanSpace ℝ (Fin n)),
      x t₀ = associatedState n (μ τ) t₀ (ξ t₀) t₀ ∧
      IsNormalFormSolution hn (sys.withDynamics f' hf')
        (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
        (Set.Ico t₀ (t₀ + τ)) ∧
      (∀ t ∈ Set.Ici t₀, x (shiftedForward (μ τ) t₀ t) = associatedState n (μ τ) t₀ (ξ t) t) ∧
      (∀ t ∈ Set.Ici t₀,
        timeScaleController sys.g κ π₀ t₀
          (x (shiftedForward (μ τ) t₀ t)) (shiftedForward (μ τ) t₀ t) τ =
        associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t) := by
  obtain ⟨f', hf', x, hx0, hx_sol, hstate, hctrl⟩ :=
    exists_normalFormSolution_of_transformedSolution hn sys t₀ ht₀
      (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) π₀ fμ hfμ ξ hξ
  exact ⟨f', hf', x, hx0, hx_sol, hstate, hctrl⟩

/-- Family-indexed backward trajectory correspondence from `\eqref{eq:1}` to
`\eqref{eq:th:1-4}`. -/
theorem exists_transformed_of_normalForm_family {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    {τ : ℝ} (hτ : τ ∈ T)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : IsNormalFormSolution hn (sys.withDynamics f' hf')
      (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
      (Set.Ico t₀ (t₀ + τ))) :
    ∃ (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (∀ ξ t, t ∈ Set.Ici t₀ →
        fμ ξ t ∈ sys.F (associatedState n (μ τ) t₀ ξ t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ t) (μ τ (t - t₀) + t₀)) ∧
      ∃ (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      ξ t₀ = transformedState n (κ τ) t₀ τ (x t₀) t₀ ∧
      IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, x (shiftedForward (μ τ) t₀ t) = associatedState n (μ τ) t₀ (ξ t) t) ∧
      (∀ t ∈ Set.Ici t₀,
        timeScaleController sys.g κ π₀ t₀
          (x (shiftedForward (μ τ) t₀ t)) (shiftedForward (μ τ) t₀ t) τ =
        associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t) := by
  obtain ⟨fμ, hfμ, ξ, hξ0, hξ_sol, hstate, hctrl⟩ :=
    exists_transformedSolution_of_normalFormSolution hn sys t₀ ht₀
      (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) π₀ f' hf' x hx
  exact ⟨fμ, hfμ, ξ, hξ0, hξ_sol, hstate, hctrl⟩

/-- Family-indexed right-inverse identity $\tilde{\mu}_\tau(\tilde{\kappa}_\tau(s)) = s$ on
$[t_0, t_0 + \tau)$. -/
theorem shiftedForward_comp_shiftedInverse_family {n : ℕ} {T : Set ℝ} {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    {τ : ℝ} (hτ : τ ∈ T) (t₀ s : ℝ) (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    shiftedForward (μ τ) t₀ (shiftedInverse (κ τ) t₀ s) = s :=
  shiftedForward_comp_shiftedInverse (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) t₀ s hs

end TransformedProblem

/-! ### Theorem 1: Closed-loop constrained prescribed-time equivalence -/

section Theorem1

/-- **Theorem 1** (`\label{th:1}`, `\eqref{eq:th:1-1}`–`\eqref{eq:th:1-8}`):
Suppose `sys` is an $n$-dimensional normal-form nonlinear control system (`NormalFormSystem n`,
Assumption `\label{ass:1}`) with initial time $t_0 \ge 0$, horizon set
$\mathcal{T} \subseteq (0, \infty)$, and mutual-inverse time-scale pairs
$(\mu_\tau, \kappa_\tau) \in \mathcal{M}(\tau) \times \mathcal{K}(\tau)$ for $\tau \in \mathcal{T}$.
Under the feedback controller $\pi(x, t, \tau)$ (`\eqref{eq:th:1-1}`), every trajectory $x$ of
`sys` starting at $x(t_0) = x_0$ satisfies the vector constraint
$h(x(t), u(t), t) \in \mathcal{H}(t)$ on $[t_0, t_0 + \tau)$ for all $f \in \mathcal{F}$ and
$\tau \in \mathcal{T}$ if and only if every trajectory $\xi$ of the transformed infinite-time system
`\eqref{eq:th:1-4}` starting at $\xi(t_0) = \mathfrak{B}_n[\kappa_\tau(0)] x_0$ satisfies
$h(\xi_\mu, u_\mu, t_\mu) \in \mathcal{H}(t_\mu)$ on $[t_0, \infty)$ for all
$f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and $\tau \in \mathcal{T}$. -/
theorem theorem1_timeScaleEquivalence {n : ℕ} {E : Type*} (hn : 0 < n)
    (sys : NormalFormSystem n) (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E)
    (H : ℝ → Set E) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProblem1Solution hn sys h H t₀ (timeScaleController sys.g κ π₀ t₀) T x₀ ↔
      IsTransformedProblem1Solution hn sys h H t₀ μ κ π₀ T x₀ := by
  rw [isProblem1Solution_def, isTransformedProblem1Solution_def]
  constructor
  · intro hProb τ hτ fμ hfμ ξ hξ0 hξ t ht
    obtain ⟨f', hf', x, hx0, hx_sol, hstate, hctrl⟩ :=
      exists_normalForm_of_transformed_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ fμ hfμ ξ hξ
    have hx0' : x t₀ = x₀ := by
      rw [hx0, hξ0, associatedState_transformedState_self hn (μ τ) (κ τ)
        (hμ τ hτ) (hκ τ hτ) (hκμ τ hτ) (hμκ τ hτ) t₀ x₀]
    have hsat := hProb τ hτ f' hf' x hx0' hx_sol
    rw [satisfiesVecConstraint_def] at hsat
    have hs_mem : shiftedForward (μ τ) t₀ t ∈ Set.Ico t₀ (t₀ + τ) :=
      shiftedForward_mapsTo (hμ τ hτ) t₀ ht
    have hsat_s := hsat (shiftedForward (μ τ) t₀ t) hs_mem
    rwa [hctrl t ht, hstate t ht] at hsat_s
  · intro hTrans τ hτ f' hf' x hx0 hx_sol
    rw [satisfiesVecConstraint_def]
    obtain ⟨fμ, hfμ, ξ, hξ0, hξ_sol, hstate, hctrl⟩ :=
      exists_transformed_of_normalForm_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ f' hf' x hx_sol
    have hξ0' : ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ := by
      rw [hξ0, hx0]
    have hsat := hTrans τ hτ fμ hfμ ξ hξ0' hξ_sol
    intro s hs
    set t : ℝ := shiftedInverse (κ τ) t₀ s
    have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn (hκ τ hτ) t₀ hs
    have hsat_t := hsat t ht
    have hs_eq : shiftedForward (μ τ) t₀ t = s :=
      shiftedForward_comp_shiftedInverse_family hμ hκ hκμ hμκ hτ t₀ s hs
    have hmu_eq : μ τ (t - t₀) + t₀ = s := hs_eq
    have hstate_t := hstate t ht
    have hctrl_t := hctrl t ht
    rw [hs_eq] at hstate_t hctrl_t
    rw [← hstate_t, hmu_eq, ← hctrl_t] at hsat_t
    exact hsat_t

/-- Single-horizon specialization of Theorem 1 for a fixed `TimeScalePair n τ`. -/
theorem theorem1_timeScaleEquivalence_pair {n : ℕ} {E : Type*} (hn : 0 < n)
    (sys : NormalFormSystem n) (h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → E)
    (H : ℝ → Set E) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {τ : ℝ} (pair : TimeScalePair n τ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProblem1Solution hn sys h H t₀
        (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀) {τ} x₀ ↔
      IsTransformedProblem1Solution hn sys h H t₀
        (fun _ ↦ pair.μ) (fun _ ↦ pair.κ) π₀ {τ} x₀ :=
  theorem1_timeScaleEquivalence hn sys h H t₀ ht₀ {τ} (fun _ ↦ pair.μ) (fun _ ↦ pair.κ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassM_μ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.isClassK_κ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.κ_comp_μ)
    (fun _ hmem ↦ by obtain rfl := Set.mem_singleton_iff.mp hmem; exact pair.μ_comp_κ)
    π₀ x₀

end Theorem1

/-! ### Corollary 1 & Corollary 2:
State and input bounds -/

section StateAndInputConstraints

/-- **Corollary 1** (`\label{corollary:2}`, `\eqref{eq:cor:2-1}`, fixed-$\sigma$ form via
Theorem 1): for any fixed initial state $x_0$, scalar $\sigma \ge 1$, and envelope function $\zeta$,
every trajectory $x$ of the closed-loop system `(1)` starting at $x(t_0) = x_0$ satisfies
$\|x(t)\| \le \sigma \|x(t_0)\| \zeta(t - t_0)$ on $[t_0, t_0 + \tau)$ if and only if every
trajectory $\xi$ of the transformed system `(14)` starting at
$\xi(t_0) = \mathfrak{B}_n[\kappa(0)] x_0$ satisfies
$$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le
  \sigma \|\mathfrak{B}_n[\mu(0)]\xi(t_0)\| \zeta(\mu(\Delta t))$$
on $[t_0, \infty)$. -/
theorem corollary1_stateBound_of_fixed {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ζ : ℝ → ℝ) (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x t₀ = x₀ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ ≤ σ * ‖x t₀‖ * ζ (s - t₀)) ↔
    (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀,
          ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤
            σ * ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ * ζ (μ τ (t - t₀))) := by
  let hObj : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ := fun x _ _ ↦ ‖x‖
  let HObj : ℝ → Set ℝ := fun s ↦ {r : ℝ | 0 ≤ r ∧ r ≤ σ * ‖x₀‖ * ζ (s - t₀)}
  have hth := theorem1_timeScaleEquivalence hn sys hObj HObj t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ x₀
  rw [isProblem1Solution_def, isTransformedProblem1Solution_def] at hth
  have hLHS :
      IsProblem1Solution hn sys hObj HObj t₀ (timeScaleController sys.g κ π₀ t₀) T x₀ ↔
      (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          x t₀ = x₀ →
          IsNormalFormSolution hn (sys.withDynamics f' hf')
            (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x (Set.Ico t₀ (t₀ + τ)) →
          ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ ≤ σ * ‖x t₀‖ * ζ (s - t₀)) := by
    rw [isProblem1Solution_def]
    refine forall₂_congr fun τ _ ↦ forall₃_congr fun _ _ x ↦ forall_congr' fun hx0 ↦
      forall_congr' fun _ ↦ ?_
    rw [satisfiesVecConstraint_def]
    refine forall₂_congr fun s _ ↦ ?_
    dsimp only [hObj, HObj]
    rw [hx0]
    exact ⟨fun hsat ↦ hsat.2, fun hle ↦ ⟨norm_nonneg _, hle⟩⟩
  have hRHS :
      IsTransformedProblem1Solution hn sys hObj HObj t₀ μ κ π₀ T x₀ ↔
      (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀,
            ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤
              σ * ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ * ζ (μ τ (t - t₀))) := by
    rw [isTransformedProblem1Solution_def]
    refine forall₂_congr fun τ hτ ↦ forall₃_congr fun _ _ ξ ↦ forall_congr' fun hξ0 ↦
      forall_congr' fun _ ↦ forall₂_congr fun t _ ↦ ?_
    have h0_eq : associatedState n (μ τ) t₀ (ξ t₀) t₀ = x₀ := by
      rw [hξ0]
      exact associatedState_transformedState_self hn (μ τ) (κ τ)
        (hμ τ hτ) (hκ τ hτ) (hκμ τ hτ) (hμκ τ hτ) t₀ x₀
    have hsub : (μ τ (t - t₀) + t₀) - t₀ = μ τ (t - t₀) := add_sub_cancel_right _ _
    dsimp only [hObj, HObj]
    rw [hsub, ← h0_eq]
    exact ⟨fun hsat ↦ hsat.2, fun hle ↦ ⟨norm_nonneg _, hle⟩⟩
  exact hLHS.symm.trans (hth.trans hRHS)

/-- **Corollary 1** (`\label{corollary:2}`, `\eqref{eq:cor:2-1}`, uniform-$\sigma$ form):
there exists $\sigma \ge 1$ such that every trajectory of `(1)` satisfies
$\|x(t)\| \le \sigma \|x(t_0)\| \zeta(t - t_0)$ on $[t_0, t_0 + \tau)$ for all
$f \in \mathcal{F}$ and $\tau \in \mathcal{T}$ if and only if there exists $\sigma \ge 1$ such
that every trajectory of `(14)` satisfies
$$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le
  \sigma \|\mathfrak{B}_n[\mu(0)]\xi(t_0)\| \zeta(\mu(\Delta t))$$
on $[t_0, \infty)$ for all $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and
$\tau \in \mathcal{T}$. -/
theorem corollary1_stateBound_uniform {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ζ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∃ σ ≥ (1 : ℝ), ∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x t₀ = x₀ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ ≤ σ * ‖x t₀‖ * ζ (s - t₀)) ↔
    (∃ σ ≥ (1 : ℝ), ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀,
          ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤
            σ * ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ * ζ (μ τ (t - t₀))) := by
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  exact corollary1_stateBound_of_fixed hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ ζ σ x₀

/-- **Corollary 1** (`\label{corollary:2}`, `\eqref{eq:cor:2-1}`, trajectory-wise $\sigma \ge 1$
form): for every $f \in \mathcal{F}$ and $\tau \in \mathcal{T}$, every trajectory $x$ of `(1)`
satisfies $\|x(t)\| \le \sigma \|x(t_0)\| \zeta(\Delta t)$ for some $\sigma \ge 1$ at all
$t \in [t_0, t_0 + \tau)$ if and only if for every
$f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and $\tau \in \mathcal{T}$, every trajectory $\xi$
of `(14)` satisfies
$$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le
  \sigma \|\mathfrak{B}_n[\mu(0)]\xi(t_0)\| \zeta(\mu(\Delta t))$$
for some $\sigma \ge 1$ at all $t \in [t_0, \infty)$. -/
theorem corollary1_stateBound {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (ζ : ℝ → ℝ) :
    (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∃ σ ≥ (1 : ℝ), ∀ s ∈ Set.Ico t₀ (t₀ + τ),
          ‖x s‖ ≤ σ * ‖x t₀‖ * ζ (s - t₀)) ↔
    (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∃ σ ≥ (1 : ℝ), ∀ t ∈ Set.Ici t₀,
          ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤
            σ * ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ * ζ (μ τ (t - t₀))) := by
  constructor
  · intro hLHS τ hτ fμ hfμ ξ hξ
    obtain ⟨f', hf', x, _, hx_sol, hstate, _⟩ :=
      exists_normalForm_of_transformed_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ fμ hfμ ξ hξ
    obtain ⟨σ, hσ, hbound⟩ := hLHS τ hτ f' hf' x hx_sol
    refine ⟨σ, hσ, fun t ht ↦ ?_⟩
    have hs : shiftedForward (μ τ) t₀ t ∈ Set.Ico t₀ (t₀ + τ) :=
      shiftedForward_mapsTo (hμ τ hτ) t₀ ht
    have hb := hbound (shiftedForward (μ τ) t₀ t) hs
    have h0 : ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ = ‖x t₀‖ :=
      norm_associatedState_self_eq (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) t₀ hstate
    have hsub : shiftedForward (μ τ) t₀ t - t₀ = μ τ (t - t₀) := by
      rw [shiftedForward_def, add_sub_cancel_right]
    rwa [hstate t ht, ← h0, hsub] at hb
  · intro hRHS τ hτ f' hf' x hx
    obtain ⟨fμ, hfμ, ξ, _, hξ_sol, hstate, _⟩ :=
      exists_transformed_of_normalForm_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ f' hf' x hx
    obtain ⟨σ, hσ, hbound⟩ := hRHS τ hτ fμ hfμ ξ hξ_sol
    refine ⟨σ, hσ, fun s hs ↦ ?_⟩
    set t : ℝ := shiftedInverse (κ τ) t₀ s
    have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn (hκ τ hτ) t₀ hs
    have hb := hbound t ht
    have hs_eq : shiftedForward (μ τ) t₀ t = s :=
      shiftedForward_comp_shiftedInverse_family hμ hκ hκμ hμκ hτ t₀ s hs
    have h0 : ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ = ‖x t₀‖ :=
      norm_associatedState_self_eq (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) t₀ hstate
    have hsub : μ τ (t - t₀) = s - t₀ := by
      have h1 := hs_eq
      rw [shiftedForward_def] at h1
      linarith
    have hst := hstate t ht
    rw [hs_eq] at hst
    rwa [← hst, h0, hsub] at hb

/-- **Corollary 2** (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`, repaired with input gain
$g(\xi_\mu, t_\mu)$):
for any time-varying input bound $\upsilon(\cdot) : [0, \tau) \to [0, \infty)$ and initial state
$x_0$, the closed-loop control $u(t) = \pi(x(t), t, \tau)$ satisfies $|u(t)| \le \upsilon(t - t_0)$
for all $t \in [t_0, t_0 + \tau)$ across every $f \in \mathcal{F}$ and $\tau \in \mathcal{T}$ if
and only if the associated control $u_\mu(\xi(t), t)$ (`\eqref{eq:th:1-7}`) satisfies
$$\left|\frac{1}{g(\xi_\mu, t_\mu)}
  \left(\frac{\pi_0(\xi, t)}{\dot{\mu}(\Delta t)^n} +
    \mathfrak{b}_n[\mu(\Delta t)]^T \xi\right)\right| \le \upsilon(\mu(\Delta t))$$
for all $t \in [t_0, \infty)$ across every $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and
$\tau \in \mathcal{T}$. -/
theorem corollary2_inputBound {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (υ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x t₀ = x₀ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ),
          |timeScaleController sys.g κ π₀ t₀ (x s) s τ| ≤ υ (s - t₀)) ↔
    (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀,
          |associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t| ≤ υ (μ τ (t - t₀))) := by
  let hObj : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ := fun _ u _ ↦ |u|
  let HObj : ℝ → Set ℝ := fun s ↦ {r : ℝ | 0 ≤ r ∧ r ≤ υ (s - t₀)}
  have hth := theorem1_timeScaleEquivalence hn sys hObj HObj t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ x₀
  rw [isProblem1Solution_def, isTransformedProblem1Solution_def] at hth
  have hLHS :
      IsProblem1Solution hn sys hObj HObj t₀ (timeScaleController sys.g κ π₀ t₀) T x₀ ↔
      (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          x t₀ = x₀ →
          IsNormalFormSolution hn (sys.withDynamics f' hf')
            (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x (Set.Ico t₀ (t₀ + τ)) →
          ∀ s ∈ Set.Ico t₀ (t₀ + τ),
            |timeScaleController sys.g κ π₀ t₀ (x s) s τ| ≤ υ (s - t₀)) := by
    rw [isProblem1Solution_def]
    refine forall₂_congr fun τ _ ↦ forall₃_congr fun _ _ x ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ ?_
    rw [satisfiesVecConstraint_def]
    refine forall₂_congr fun s _ ↦ ?_
    exact ⟨fun hsat ↦ hsat.2, fun hle ↦ ⟨abs_nonneg _, hle⟩⟩
  have hRHS :
      IsTransformedProblem1Solution hn sys hObj HObj t₀ μ κ π₀ T x₀ ↔
      (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀,
            |associatedControl sys.g (μ τ) π₀ t₀ (ξ t) t| ≤ υ (μ τ (t - t₀))) := by
    rw [isTransformedProblem1Solution_def]
    refine forall₂_congr fun τ _ ↦ forall₃_congr fun _ _ ξ ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ forall₂_congr fun t _ ↦ ?_
    have hsub : (μ τ (t - t₀) + t₀) - t₀ = μ τ (t - t₀) := add_sub_cancel_right _ _
    dsimp only [hObj, HObj]
    rw [hsub]
    exact ⟨fun hsat ↦ hsat.2, fun hle ↦ ⟨abs_nonneg _, hle⟩⟩
  exact hLHS.symm.trans (hth.trans hRHS)

/-- **Corollary 2** (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`) under unit-modulus input gain
$|g(x, t)| = 1$: when $|g(x, s)| = 1$ for all $x \in \mathbb{R}^n$ and $s \ge 0$, the literal
printed inequality `\eqref{eq:cor:3-1}` holds verbatim. -/
theorem corollary2_inputBound_of_abs_gain_one {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n)
    (hg_one : ∀ x : EuclideanSpace ℝ (Fin n), ∀ s : ℝ, 0 ≤ s → |sys.g x s| = 1)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (υ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ τ ∈ T, ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        x t₀ = x₀ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ),
          |timeScaleController sys.g κ π₀ t₀ (x s) s τ| ≤ υ (s - t₀)) ↔
    (∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀,
          |π₀ (ξ t) t / (derivWithinSeq (μ τ) (Set.Ici 0) (t - t₀) 1) ^ n +
            @inner ℝ _ _ (bellTransformVec n (derivWithinSeq (μ τ) (Set.Ici 0) (t - t₀))) (ξ t)| ≤
            υ (μ τ (t - t₀))) := by
  have hcor := corollary2_inputBound hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ υ x₀
  refine hcor.trans (forall₂_congr fun τ hτ ↦ forall₂_congr fun _ _ ↦
    forall_congr' fun ξ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall₂_congr fun t ht ↦ ?_)
  have hs0 : 0 ≤ μ τ (t - t₀) + t₀ :=
    ht₀.trans (shiftedForward_mapsTo (hμ τ hτ) t₀ ht).1
  have hg1 : |sys.g (associatedState n (μ τ) t₀ (ξ t) t) (μ τ (t - t₀) + t₀)| = 1 :=
    hg_one _ _ hs0
  rw [associatedControl_def, abs_mul, abs_inv, hg1, inv_one, one_mul]

end StateAndInputConstraints

end Papers.arxiv_2112_08496

end
