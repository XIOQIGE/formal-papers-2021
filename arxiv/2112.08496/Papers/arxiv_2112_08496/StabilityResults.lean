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

public import Papers.arxiv_2112_08496.MainResults

/-!
# Lyapunov Stability Equivalence (`Corollary 3`, Item 1)

This module formalizes the Lyapunov stability predicates, initial-time operator norm bounds, and
item 1 of Corollary 3 of Section III of Shakouri and Assadian
(`arXiv:2112.08496v1`), including both the exact associated-state equivalence and the repaired
sufficient and converse conditions at fixed $t_0 \ge 0$ and uniformly across $t_0 \ge 0$.

## Main declarations

- `Papers.arxiv_2112_08496.IsTimeScaleUniformlyLyapunovStable`,
  `Papers.arxiv_2112_08496.IsTransformedLyapunovStableAt`,
  `Papers.arxiv_2112_08496.IsTransformedUniformlyLyapunovStable`,
  `Papers.arxiv_2112_08496.IsTransformedAssociatedStateStableAt`, and
  `Papers.arxiv_2112_08496.IsTransformedUniformlyAssociatedStateStable`: Lyapunov stability
  predicates for the closed-loop normal-form and transformed systems.
- `Papers.arxiv_2112_08496.transformedState_norm_le` and
  `Papers.arxiv_2112_08496.associatedState_norm_le`: uniform linear operator norm bounds at
  $t = t_0$.
- `Papers.arxiv_2112_08496.corollary3_item1_exact_iff_at`,
  `Papers.arxiv_2112_08496.corollary3_item1_exact_iff_uniform`,
  `Papers.arxiv_2112_08496.corollary3_item1_scalar_at_iff`,
  `Papers.arxiv_2112_08496.corollary3_item1_scalar_iff`,
  `Papers.arxiv_2112_08496.corollary3_item1_pointwiseBounded`,
  `Papers.arxiv_2112_08496.corollary3_item1_sufficient_of_uniformBound`,
  `Papers.arxiv_2112_08496.corollary3_item1_necessary_at_of_boundedDerivs`, and
  `Papers.arxiv_2112_08496.corollary3_item1_necessary_of_boundedDerivs`: exact and repaired
  characterizations of global (uniform) Lyapunov stability.

## Source correspondence

Formalizes Section III (`\label{corollary:1}`, item 1) of
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

In Corollary 3, item 1 and its proof:
- $\mathfrak{B}_n[\kappa(\Delta t)]_{t=t_0}$ is invertible lower-triangular rather than
  symmetric positive-definite for $n \ge 3$ (`transformedState_norm_le`,
  `associatedState_norm_le`).
- The printed global-boundedness conjunct ($\forall \xi(t_0), \exists \sigma > 0,
  \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma$) fails even for $n = 1$ since Lyapunov
  stability restricts only trajectories starting near the origin (`Corollary3Counterexamples.lean`).
- For $n \ge 2$, global (uniform) Lyapunov stability of `(14)` together with a pointwise bound
  $\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma(\xi(t_0))$ implies pointwise trajectory
  boundedness (`corollary3_item1_pointwiseBounded`), whereas Lyapunov stability of `(1)` requires
  uniform smallness of $\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\|$ as $\|\xi(t_0)\| \to 0$
  (`corollary3_item1_exact_iff_at`, `corollary3_item1_exact_iff_uniform`,
  `corollary3_item1_sufficient_of_uniformBound`), and the converse for $n \ge 2$ uses uniform
  boundedness of $\mu^{(1)}, \dots, \mu^{(n-1)}$ on $[0, \infty)$
  (`corollary3_item1_necessary_at_of_boundedDerivs`,
  `corollary3_item1_necessary_of_boundedDerivs`).

See `README.md#formalization-notes`, `Papers/arxiv_2112_08496/StabilityCounterexamples.lean`,
and `Papers/arxiv_2112_08496/Corollary3Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped Topology

/-! ### Corollary 3 (`\label{corollary:1}`, item 1): Lyapunov stability equivalence -/

section StabilityAndAttractivity

/-- Uniform global Lyapunov stability of the time-scale closed-loop normal-form system across
initial times $t_0 \ge 0$ (`\eqref{eq:1}` under `timeScaleController sys.g κ π₀ t₀`). -/
def IsTimeScaleUniformlyLyapunovStable {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (κ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun t ↦ timeScaleController sys.g κ π₀ t₀ (x t) t τ) x
          (Set.Ico t₀ (t₀ + τ)) →
        ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε

/-- Transformed infinite-time Lyapunov stability at fixed initial time $t_0$
(`\eqref{eq:th:1-4}`). -/
def IsTransformedLyapunovStableAt {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (μ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖ξ t‖ < ε

/-- Uniform transformed infinite-time Lyapunov stability (`\eqref{eq:th:1-4}`). -/
def IsTransformedUniformlyLyapunovStable {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (μ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖ξ t‖ < ε

/-- Transformed associated-state stability at fixed $t_0$: small initial state $\|\xi(t_0)\|$
implies uniformly small associated state $\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\|$ on
$[t_0, \infty)$. -/
def IsTransformedAssociatedStateStableAt {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (μ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε

/-- Uniform transformed associated-state stability across all $t_0 \ge 0$. -/
def IsTransformedUniformlyAssociatedStateStable {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (μ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε

theorem isTimeScaleUniformlyLyapunovStable_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (κ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) :
    IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
          ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
          ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
            ‖x t₀‖ < δ →
            IsNormalFormSolution hn (sys.withDynamics f' hf')
              (fun t ↦ timeScaleController sys.g κ π₀ t₀ (x t) t τ) x
              (Set.Ico t₀ (t₀ + τ)) →
            ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε :=
  Iff.rfl

theorem isTransformedLyapunovStableAt_def {n : ℕ} (hn : 0 < n) (sys : NormalFormSystem n)
    (μ : ℝ → ℝ → ℝ) (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) :
    IsTransformedLyapunovStableAt hn sys μ π₀ t₀ T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ ξ' t, t ∈ Set.Ici t₀ →
            fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
              (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
          ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
            ‖ξ t₀‖ < δ →
            IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
            ∀ t ∈ Set.Ici t₀, ‖ξ t‖ < ε :=
  Iff.rfl

theorem isTransformedUniformlyLyapunovStable_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) :
    IsTransformedUniformlyLyapunovStable hn sys μ π₀ T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ ξ' t, t ∈ Set.Ici t₀ →
            fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
              (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
          ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
            ‖ξ t₀‖ < δ →
            IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
            ∀ t ∈ Set.Ici t₀, ‖ξ t‖ < ε :=
  Iff.rfl

theorem isTransformedAssociatedStateStableAt_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) :
    IsTransformedAssociatedStateStableAt hn sys μ π₀ t₀ T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ ξ' t, t ∈ Set.Ici t₀ →
            fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
              (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
          ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
            ‖ξ t₀‖ < δ →
            IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
            ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε :=
  Iff.rfl

theorem isTransformedUniformlyAssociatedStateStable_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) :
    IsTransformedUniformlyAssociatedStateStable hn sys μ π₀ T ↔
      ∀ τ ∈ T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ ξ' t, t ∈ Set.Ici t₀ →
            fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
              (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
          ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
            ‖ξ t₀‖ < δ →
            IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
            ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε :=
  Iff.rfl

private lemma euclideanSpace_norm_le_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, ‖x i‖ := by
  have hsq : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (∑ i : Fin n, ‖x i‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i)
  calc
    ‖x‖ = √(∑ i : Fin n, ‖x i‖ ^ 2) := EuclideanSpace.norm_eq x
    _ ≤ √((∑ i : Fin n, ‖x i‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ∑ i : Fin n, ‖x i‖ := Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))

private lemma matrix_mulVec_entrywise_norm_le {n : ℕ}
    (M B : Matrix (Fin n) (Fin n) ℝ)
    (hMB : ∀ i j : Fin n, |M i j| ≤ B i j)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ v.ofLp)‖ ≤
      (1 + ∑ i : Fin n, ∑ j : Fin n, B i j) * ‖v‖ := by
  have h1 : ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ v.ofLp)‖ ≤
      ∑ i : Fin n, ‖(M *ᵥ v.ofLp) i‖ :=
    euclideanSpace_norm_le_sum ((WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ v.ofLp))
  have h2 : ∀ i : Fin n, ‖(M *ᵥ v.ofLp) i‖ ≤ (∑ j : Fin n, B i j) * ‖v‖ := by
    intro i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    have habs : |∑ j : Fin n, M i j * v j| ≤ ∑ j : Fin n, B i j * ‖v‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (hMB i j)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
        (abs_nonneg _) ((abs_nonneg _).trans (hMB i j))
    rwa [← Finset.sum_mul] at habs
  calc
    ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ v.ofLp)‖
      ≤ ∑ i : Fin n, ‖(M *ᵥ v.ofLp) i‖ := h1
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, B i j) * ‖v‖ := Finset.sum_le_sum fun i _ ↦ h2 i
    _ = (∑ i : Fin n, ∑ j : Fin n, B i j) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ i : Fin n, ∑ j : Fin n, B i j) * ‖v‖ := by nlinarith [norm_nonneg v]

private lemma matrix_mulVec_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (M *ᵥ v.ofLp)‖ ≤ C * ‖v‖ :=
  ⟨1 + ∑ i : Fin n, ∑ j : Fin n, |M i j|, by positivity,
    matrix_mulVec_entrywise_norm_le M (Matrix.of fun i j ↦ |M i j|) fun _ _ ↦ le_rfl⟩

/-- Linear norm bound for the initial-time transformed state
$\|\mathfrak{B}_n[\kappa(\Delta t)]_{t=t_0} x_0\| \le C \|x_0\|$, with a positive constant $C$
independent of $t_0$ and $x_0$. -/
theorem transformedState_norm_le {n : ℕ} (κ : ℝ → ℝ) (τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖transformedState n κ t₀ τ x₀ t₀‖ ≤ C * ‖x₀‖ := by
  obtain ⟨C, hC, hle⟩ :=
    matrix_mulVec_norm_le (bellTransformMatrix n (derivWithinSeq κ (Set.Ico 0 τ) 0))
  refine ⟨C, hC, fun t₀ x₀ ↦ ?_⟩
  rw [transformedState_def, sub_self]
  exact hle x₀

/-- Linear norm bound for the initial-time associated state
$\|\mathfrak{B}_n[\mu(\Delta t)]_{t=t_0} \xi_0\| \le C \|\xi_0\|$, with a positive constant $C$
independent of $t_0$ and $\xi_0$. -/
theorem associatedState_norm_le {n : ℕ} (μ : ℝ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t₀ : ℝ, ∀ ξ₀ : EuclideanSpace ℝ (Fin n),
      ‖associatedState n μ t₀ ξ₀ t₀‖ ≤ C * ‖ξ₀‖ := by
  obtain ⟨C, hC, hle⟩ :=
    matrix_mulVec_norm_le (bellTransformMatrix n (derivWithinSeq μ (Set.Ici 0) 0))
  refine ⟨C, hC, fun t₀ ξ₀ ↦ ?_⟩
  rw [associatedState_def, sub_self]
  exact hle ξ₀

private lemma associatedState_stab_step {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {τ ε δx Cμ : ℝ} (hτ : τ ∈ T) (hCμ_pos : 0 < Cμ)
    (hCμ_le : ∀ ξ₀ : EuclideanSpace ℝ (Fin n),
      ‖associatedState n (μ τ) t₀ ξ₀ t₀‖ ≤ Cμ * ‖ξ₀‖)
    (hxStab : ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δx →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun t ↦ timeScaleController sys.g κ π₀ t₀ (x t) t τ) x (Set.Ico t₀ (t₀ + τ)) →
        ∀ t ∈ Set.Ico t₀ (t₀ + τ), ‖x t‖ < ε) :
    ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δx / Cμ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε := by
  intro fμ hfμ ξ hξ_lt hξ t ht
  obtain ⟨f', hf', x, hx0, hx_sol, hstate, _⟩ :=
    exists_normalForm_of_transformed_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ fμ hfμ ξ hξ
  have hx0_lt : ‖x t₀‖ < δx := by
    rw [hx0]
    calc
      ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ ≤ Cμ * ‖ξ t₀‖ := hCμ_le (ξ t₀)
      _ < Cμ * (δx / Cμ) := mul_lt_mul_of_pos_left hξ_lt hCμ_pos
      _ = δx := mul_div_cancel₀ δx hCμ_pos.ne'
  have hs : shiftedForward (μ τ) t₀ t ∈ Set.Ico t₀ (t₀ + τ) :=
    shiftedForward_mapsTo (hμ τ hτ) t₀ ht
  have hxb := hxStab f' hf' x hx0_lt hx_sol (shiftedForward (μ τ) t₀ t) hs
  rwa [hstate t ht] at hxb

private lemma normalForm_stab_step {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {τ ε δξ Cκ : ℝ} (hτ : τ ∈ T) (hCκ_pos : 0 < Cκ)
    (hCκ_le : ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ‖transformedState n (κ τ) t₀ τ x₀ t₀‖ ≤ Cκ * ‖x₀‖)
    (hξStab : ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δξ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ < ε) :
    ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u t, 0 ≤ t → f' x u t ∈ sys.F x u t),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δξ / Cκ →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun t ↦ timeScaleController sys.g κ π₀ t₀ (x t) t τ) x (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ < ε := by
  intro f' hf' x hx0_lt hx s hs
  obtain ⟨fμ, hfμ, ξ, hξ0, hξ_sol, hstate, _⟩ :=
    exists_transformed_of_normalForm_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ f' hf' x hx
  have hξ0_lt : ‖ξ t₀‖ < δξ := by
    rw [hξ0]
    calc
      ‖transformedState n (κ τ) t₀ τ (x t₀) t₀‖ ≤ Cκ * ‖x t₀‖ := hCκ_le (x t₀)
      _ < Cκ * (δξ / Cκ) := mul_lt_mul_of_pos_left hx0_lt hCκ_pos
      _ = δξ := mul_div_cancel₀ δξ hCκ_pos.ne'
  set t : ℝ := shiftedInverse (κ τ) t₀ s
  have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn (hκ τ hτ) t₀ hs
  have hξb := hξStab fμ hfμ ξ hξ0_lt hξ_sol t ht
  have hs_eq : shiftedForward (μ τ) t₀ t = s :=
    shiftedForward_comp_shiftedInverse_family hμ hκ hκμ hμκ hτ t₀ s hs
  have hst := hstate t ht
  rw [hs_eq] at hst
  rwa [← hst] at hξb

/-- **Corollary 3, item 1 (exact equivalence at fixed $t_0$)**:
the closed-loop normal-form system `(1)` is globally Lyapunov stable at $t_0$ if and only if the
associated state $\xi_\mu(t) = \mathfrak{B}_n[\mu(\Delta t)]\xi(t)$ is globally Lyapunov stable
with respect to $\xi(t_0)$. -/
theorem corollary3_item1_exact_iff_at {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsLyapunovStableAt hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ↔
      IsTransformedAssociatedStateStableAt hn sys μ π₀ t₀ T := by
  rw [isLyapunovStableAt_def]
  constructor
  · intro hStab τ hτ ε hε
    obtain ⟨δx, hδx_pos, hxStab⟩ := hStab τ hτ ε hε
    obtain ⟨Cμ, hCμ_pos, hCμ_le⟩ := associatedState_norm_le (n := n) (μ τ)
    exact ⟨δx / Cμ, div_pos hδx_pos hCμ_pos,
      associatedState_stab_step hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCμ_pos (hCμ_le t₀) hxStab⟩
  · intro hStab τ hτ ε hε
    obtain ⟨δξ, hδξ_pos, hξStab⟩ := hStab τ hτ ε hε
    obtain ⟨Cκ, hCκ_pos, hCκ_le⟩ := transformedState_norm_le (n := n) (κ τ) τ
    exact ⟨δξ / Cκ, div_pos hδξ_pos hCκ_pos,
      normalForm_stab_step hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCκ_pos (hCκ_le t₀) hξStab⟩

/-- **Corollary 3, item 1 (exact uniform equivalence)**:
the time-scale closed-loop normal-form system `(1)` is globally uniformly Lyapunov stable across
all $t_0 \ge 0$ if and only if the associated state
$\xi_\mu(t) = \mathfrak{B}_n[\mu(\Delta t)]\xi(t)$ is globally uniformly Lyapunov stable with
respect to $\xi(t_0)$. -/
theorem corollary3_item1_exact_iff_uniform {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T ↔
      IsTransformedUniformlyAssociatedStateStable hn sys μ π₀ T := by
  constructor
  · intro hStab τ hτ ε hε
    obtain ⟨δx, hδx_pos, hxStab⟩ := hStab τ hτ ε hε
    obtain ⟨Cμ, hCμ_pos, hCμ_le⟩ := associatedState_norm_le (n := n) (μ τ)
    exact ⟨δx / Cμ, div_pos hδx_pos hCμ_pos, fun t₀ ht₀ ↦
      associatedState_stab_step hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCμ_pos
        (hCμ_le t₀) (hxStab t₀ ht₀)⟩
  · intro hStab τ hτ ε hε
    obtain ⟨δξ, hδξ_pos, hξStab⟩ := hStab τ hτ ε hε
    obtain ⟨Cκ, hCκ_pos, hCκ_le⟩ := transformedState_norm_le (n := n) (κ τ) τ
    exact ⟨δξ / Cκ, div_pos hδξ_pos hCκ_pos, fun t₀ ht₀ ↦
      normalForm_stab_step hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCκ_pos
        (hCκ_le t₀) (hξStab t₀ ht₀)⟩

private lemma bellTransformMatrix_one_eq_id (s : ℕ → ℝ) :
    bellTransformMatrix 1 s = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [bellTransformMatrix_apply]

private lemma associatedState_one_eq (μ : ℝ → ℝ) (t₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    associatedState 1 μ t₀ ξ t = ξ := by
  ext i
  rw [associatedState_def, bellTransformMatrix_one_eq_id, Matrix.one_mulVec]
  rfl

/-- **Corollary 3, item 1 (scalar specialization $n = 1$ at fixed $t_0 \ge 0$)**:
when $n = 1$, $\mathfrak{B}_1[\mu(\Delta t)] = \mathbb{I}_1$, so global Lyapunov stability of `(1)`
at $t_0$ holds if and only if system `(14)` is globally Lyapunov stable at $t_0$, without any
additional bound condition. -/
theorem corollary3_item1_scalar_at_iff (sys : NormalFormSystem 1) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (T : Set ℝ) (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM 1 τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK 1 τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) :
    IsLyapunovStableAt Nat.one_pos sys t₀ (timeScaleController sys.g κ π₀ t₀) T ↔
      IsTransformedLyapunovStableAt Nat.one_pos sys μ π₀ t₀ T := by
  rw [corollary3_item1_exact_iff_at Nat.one_pos sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀]
  simp [IsTransformedAssociatedStateStableAt, IsTransformedLyapunovStableAt, associatedState_one_eq]

/-- **Corollary 3, item 1 (scalar specialization $n = 1$)**:
when $n = 1$, $\mathfrak{B}_1[\mu(\Delta t)] = \mathbb{I}_1$, so global uniform Lyapunov stability
of `(1)` holds if and only if system `(14)` is globally uniformly Lyapunov stable, without any
additional bound condition. -/
theorem corollary3_item1_scalar_iff (sys : NormalFormSystem 1) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM 1 τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK 1 τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) :
    IsTimeScaleUniformlyLyapunovStable Nat.one_pos sys κ π₀ T ↔
      IsTransformedUniformlyLyapunovStable Nat.one_pos sys μ π₀ T := by
  rw [corollary3_item1_exact_iff_uniform Nat.one_pos sys T μ κ hμ hκ hκμ hμκ π₀]
  simp [IsTransformedUniformlyAssociatedStateStable, IsTransformedUniformlyLyapunovStable,
    associatedState_one_eq]

/-- **Corollary 3, item 1 (pointwise boundedness under pointwise bound hypothesis)**:
when every trajectory of `(14)` satisfies
$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma(\xi_0)$ for some function $\sigma$ of the
initial state, every closed-loop trajectory $x$ of `(1)` is uniformly bounded on
$[t_0, t_0 + \tau)$ by $\sigma(\mathfrak{B}_n[\kappa(0)] x(t_0))$. -/
theorem corollary3_item1_pointwiseBounded {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hbound : ∀ τ ∈ T, ∀ ξ₀ : EuclideanSpace ℝ (Fin n), ∃ σ > (0 : ℝ),
      ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          ξ t₀ = ξ₀ →
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤ σ) :
    ∀ τ ∈ T, ∀ x₀ : EuclideanSpace ℝ (Fin n), ∃ σ > (0 : ℝ),
      ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
        ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
          x t₀ = x₀ →
          IsNormalFormSolution hn (sys.withDynamics f' hf')
            (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x
            (Set.Ico t₀ (t₀ + τ)) →
          ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ ≤ σ := by
  intro τ hτ x₀
  obtain ⟨σ, hσ, hb⟩ := hbound τ hτ (transformedState n (κ τ) t₀ τ x₀ t₀)
  refine ⟨σ, hσ, fun f' hf' x hx0 hx s hs ↦ ?_⟩
  obtain ⟨fμ, hfμ, ξ, hξ0, hξ_sol, hstate, _⟩ :=
    exists_transformed_of_normalForm_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ f' hf' x hx
  have hξ0' : ξ t₀ = transformedState n (κ τ) t₀ τ x₀ t₀ := by rw [hξ0, hx0]
  set t : ℝ := shiftedInverse (κ τ) t₀ s
  have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn (hκ τ hτ) t₀ hs
  have hbt := hb fμ hfμ ξ hξ0' hξ_sol t ht
  have hs_eq : shiftedForward (μ τ) t₀ t = s :=
    shiftedForward_comp_shiftedInverse_family hμ hκ hκμ hμκ hτ t₀ s hs
  have hst := hstate t ht
  rw [hs_eq] at hst
  rwa [← hst] at hbt

/-- **Corollary 3, item 1 (repaired sufficient direction)**:
if for every $\tau \in \mathcal{T}$ there exists a function $\sigma : \mathbb{R} \to \mathbb{R}$
with $\lim_{r \to 0} \sigma(r) = 0$ (in particular, if `(14)` is globally uniformly Lyapunov
stable and $\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \tilde{\sigma}(\|\xi(t)\|)$ with
$\lim_{r \to 0} \tilde{\sigma}(r) = 0$) such that every solution of `(14)` satisfies
$\|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \sigma(\|\xi(t_0)\|)$ on $[t_0, \infty)$, then the
closed-loop normal-form system `(1)` is globally uniformly Lyapunov stable. -/
theorem corollary3_item1_sufficient_of_uniformBound {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hbound : ∀ τ ∈ T, ∃ σ : ℝ → ℝ, Tendsto σ (nhds 0) (nhds 0) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∀ t ∈ Set.Ici t₀, ‖associatedState n (μ τ) t₀ (ξ t) t‖ ≤ σ ‖ξ t₀‖) :
    IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T := by
  rw [corollary3_item1_exact_iff_uniform hn sys T μ κ hμ hκ hκμ hμκ π₀]
  intro τ hτ ε hε
  obtain ⟨σ, hσ_lim, hσ_le⟩ := hbound τ hτ
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hσ_lim ε hε
  refine ⟨δ, hδ, fun t₀ ht₀ fμ hfμ ξ hξ_lt hξ t ht ↦ ?_⟩
  have hb := hσ_le t₀ ht₀ fμ hfμ ξ hξ t ht
  have hdist : dist ‖ξ t₀‖ 0 < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (ξ t₀))] using hξ_lt
  have hσ_lt : dist (σ ‖ξ t₀‖) 0 < ε := hδ_lt hdist
  rw [Real.dist_eq, sub_zero] at hσ_lt
  exact hb.trans_lt (lt_of_le_of_lt (le_abs_self _) hσ_lt)

private lemma incompleteBellPoly_nonneg_of_nonneg (a b : ℕ) {s : ℕ → ℝ}
    (hs : ∀ k, 0 ≤ s k) :
    0 ≤ Combinatorics.incompleteBellPoly a b s := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      rcases b with _ | b
      · simp
      · simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        rw [incompleteBellPoly_recurrence]
        refine Finset.sum_nonneg fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs i))
          (ih (a' + 1 - i) (by omega) b')

private lemma incompleteBellPoly_abs_le (a b : ℕ) {s : ℕ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hs : ∀ k, 1 ≤ k → k ≤ a → |s k| ≤ M) :
    |Combinatorics.incompleteBellPoly a b s| ≤
      M ^ a * Combinatorics.incompleteBellPoly a b (fun _ ↦ (1 : ℝ)) := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      rcases b with _ | b
      · simp
      · simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        rw [incompleteBellPoly_recurrence (R := ℝ), incompleteBellPoly_recurrence (R := ℝ),
          Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [Finset.mem_Icc] at hi
        have hik : 1 ≤ i ∧ i ≤ a' + 1 := ⟨hi.1, by omega⟩
        have hih := ih (a' + 1 - i) (by omega) b' fun k hk1 hka ↦ hs k hk1 (by omega)
        have h1_nonneg :
            0 ≤ Combinatorics.incompleteBellPoly (a' + 1 - i) b' (fun _ ↦ (1 : ℝ)) :=
          incompleteBellPoly_nonneg_of_nonneg _ _ fun _ ↦ zero_le_one
        have hpow : M * M ^ (a' + 1 - i) ≤ M ^ (a' + 1) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hM (by omega)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        calc
          ((a'.choose (i - 1) : ℕ) : ℝ) * |s i| *
              |Combinatorics.incompleteBellPoly (a' + 1 - i) b' s|
            ≤ ((a'.choose (i - 1) : ℕ) : ℝ) * M *
                (M ^ (a' + 1 - i) *
                  Combinatorics.incompleteBellPoly (a' + 1 - i) b' (fun _ ↦ (1 : ℝ))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (hs i hik.1 hik.2) (Nat.cast_nonneg _))
                hih (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = ((a'.choose (i - 1) : ℕ) : ℝ) * (M * M ^ (a' + 1 - i)) *
                Combinatorics.incompleteBellPoly (a' + 1 - i) b' (fun _ ↦ (1 : ℝ)) := by ring
          _ ≤ ((a'.choose (i - 1) : ℕ) : ℝ) * M ^ (a' + 1) *
                Combinatorics.incompleteBellPoly (a' + 1 - i) b' (fun _ ↦ (1 : ℝ)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) h1_nonneg
          _ = M ^ (a' + 1) *
                (((a'.choose (i - 1) : ℕ) : ℝ) * (1 : ℝ) *
                  Combinatorics.incompleteBellPoly (a' + 1 - i) b' (fun _ ↦ (1 : ℝ))) := by ring

private lemma bellTransformMatrix_inv_uniform_bound {n : ℕ} {τ : ℝ} (pair : TimeScalePair n τ)
    (B : ℝ)
    (hB : ∀ k, 1 ≤ k → k < n → ∀ t ∈ Set.Ici 0, |iteratedDerivWithin k pair.μ (Set.Ici 0) t| ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Set.Ici 0, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm
        (bellTransformMatrix n (derivWithinSeq pair.κ (Set.Ico 0 τ) (pair.μ t)) *ᵥ v.ofLp)‖ ≤
        K * ‖v‖ := by
  let M : ℝ := max 1 B
  have hM : 1 ≤ M := le_max_left 1 B
  let boundMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if j.1 ≤ i.1 then M ^ i.1 * Combinatorics.incompleteBellPoly i.1 j.1 (fun _ ↦ (1 : ℝ))
    else 0
  refine ⟨1 + ∑ i : Fin n, ∑ j : Fin n, boundMat i j, by
    refine add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    dsimp only [boundMat]
    rw [Matrix.of_apply]
    split_ifs
    · exact mul_nonneg (pow_nonneg (by positivity) _)
        (incompleteBellPoly_nonneg_of_nonneg _ _ fun _ ↦ zero_le_one)
    · exact le_rfl, fun t ht v ↦ ?_⟩
  set mat := bellTransformMatrix n (derivWithinSeq pair.κ (Set.Ico 0 τ) (pair.μ t))
  refine matrix_mulVec_entrywise_norm_le mat boundMat (fun i j ↦ ?_) v
  dsimp only [mat, boundMat]
  rw [bellTransformMatrix_apply, Matrix.of_apply]
  split_ifs with hij
  · refine incompleteBellPoly_abs_le (M := M) i.1 j.1 hM fun k hk1 hki ↦ ?_
    have hkn : k ≤ n := by have hi := i.isLt; omega
    have hkn_lt : k < n := by have hi := i.isLt; omega
    rw [← iteratedDerivWithin_timeScalePair_inv pair ht k hk1 hkn]
    exact (hB k hk1 hkn_lt t ht).trans (le_max_right 1 B)
  · simp

private lemma transformed_stab_step_of_boundedDerivs {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {τ ε δx Cμ K : ℝ} (hτ : τ ∈ T) (hCμ_pos : 0 < Cμ) (hK_pos : 0 < K)
    (hCμ_le : ∀ ξ₀ : EuclideanSpace ℝ (Fin n),
      ‖associatedState n (μ τ) t₀ ξ₀ t₀‖ ≤ Cμ * ‖ξ₀‖)
    (hK_le : ∀ s ∈ Set.Ici 0, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(WithLp.equiv 2 (Fin n → ℝ)).symm
        (bellTransformMatrix n (derivWithinSeq (κ τ) (Set.Ico 0 τ) (μ τ s)) *ᵥ v.ofLp)‖ ≤
        K * ‖v‖)
    (hxStab : ∀ f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        ‖x t₀‖ < δx →
        IsNormalFormSolution hn (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g κ π₀ t₀ (x s) s τ) x (Set.Ico t₀ (t₀ + τ)) →
        ∀ s ∈ Set.Ico t₀ (t₀ + τ), ‖x s‖ < ε / K) :
    ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ ξ' t, t ∈ Set.Ici t₀ →
        fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
          (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
      ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
        ‖ξ t₀‖ < δx / Cμ →
        IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
        ∀ t ∈ Set.Ici t₀, ‖ξ t‖ < ε := by
  intro fμ hfμ ξ hξ_lt hξ t ht
  obtain ⟨f', hf', x, hx0, hx_sol, hstate, _⟩ :=
    exists_normalForm_of_transformed_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ fμ hfμ ξ hξ
  have hx0_lt : ‖x t₀‖ < δx := by
    rw [hx0]
    calc
      ‖associatedState n (μ τ) t₀ (ξ t₀) t₀‖ ≤ Cμ * ‖ξ t₀‖ := hCμ_le (ξ t₀)
      _ < Cμ * (δx / Cμ) := mul_lt_mul_of_pos_left hξ_lt hCμ_pos
      _ = δx := mul_div_cancel₀ δx hCμ_pos.ne'
  have hs : shiftedForward (μ τ) t₀ t ∈ Set.Ico t₀ (t₀ + τ) :=
    shiftedForward_mapsTo (hμ τ hτ) t₀ ht
  have hxb := hxStab f' hf' x hx0_lt hx_sol (shiftedForward (μ τ) t₀ t) hs
  have hξ_chain : IsIntegratorChain hn ξ
      (fun u ↦ (derivWithinSeq (μ τ) (Set.Ici 0) (u - t₀) 1) ^ n * fμ (ξ u) u + π₀ (ξ u) u)
      (Set.Ici t₀) :=
    (isTransformedSolution_iff_isIntegratorChain hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀)).mp hξ
  have hx_chain : IsIntegratorChain hn x
      (fun s ↦ (sys.withDynamics f' hf').f (x s)
        (timeScaleController sys.g κ π₀ t₀ (x s) s τ) s +
        (sys.withDynamics f' hf').g (x s) s *
        timeScaleController sys.g κ π₀ t₀ (x s) s τ)
      (Set.Ico t₀ (t₀ + τ)) :=
    (isNormalFormSolution_iff_isIntegratorChain hn (sys.withDynamics f' hf') _ x
      (Set.Ico t₀ (t₀ + τ))).mp hx_sol
  have hcouple : ∀ u ∈ Set.Ici t₀, x (shiftedForward (μ τ) t₀ u) ⟨0, hn⟩ = ξ u ⟨0, hn⟩ := by
    intro u hu
    rw [hstate u hu, associatedState_def]
    change (bellTransformMatrix n (derivWithinSeq (μ τ) (Set.Ici 0) (u - t₀)) *ᵥ (ξ u).ofLp)
      ⟨0, hn⟩ = ξ u ⟨0, hn⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [bellTransformMatrix_apply]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      have hj_ne : ¬ j.1 ≤ 0 := by omega
      simp [bellTransformMatrix_apply, hj_ne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hξ_eq := state_eq_transformedState hn
    (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) t₀ hξ_chain hx_chain hcouple t ht
  simp only [timeScalePairOfFamily_μ, timeScalePairOfFamily_κ] at hξ_eq
  have hsub : shiftedForward (μ τ) t₀ t - t₀ = μ τ (t - t₀) := by
    rw [shiftedForward_def, add_sub_cancel_right]
  have hnorm_le : ‖ξ t‖ ≤ K * ‖x (shiftedForward (μ τ) t₀ t)‖ := by
    rw [hξ_eq, transformedState_def, hsub]
    exact hK_le (t - t₀) (sub_nonneg.mpr ht) (x (shiftedForward (μ τ) t₀ t))
  calc
    ‖ξ t‖ ≤ K * ‖x (shiftedForward (μ τ) t₀ t)‖ := hnorm_le
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hxb hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- **Corollary 3, item 1 (repaired fixed-$t_0$ converse under bounded time-scale derivatives)**:
if the closed-loop normal-form system `(1)` is globally Lyapunov stable at $t_0 \ge 0$ and, for
every $\tau \in \mathcal{T}$, the derivatives $\mu_\tau^{(1)}, \dots, \mu_\tau^{(n-1)}$ are
uniformly bounded on $[0, \infty)$ (automatic for $n = 1$), then the transformed infinite-time
system `(14)` is globally Lyapunov stable at $t_0$. -/
theorem corollary3_item1_necessary_at_of_boundedDerivs {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hStab : IsLyapunovStableAt hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T)
    (hDeriv : ∀ τ ∈ T, ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → k < n →
      ∀ t ∈ Set.Ici 0, |iteratedDerivWithin k (μ τ) (Set.Ici 0) t| ≤ B) :
    IsTransformedLyapunovStableAt hn sys μ π₀ t₀ T := by
  intro τ hτ ε hε
  obtain ⟨B, hB⟩ := hDeriv τ hτ
  obtain ⟨K, hK_pos, hK_le⟩ :=
    bellTransformMatrix_inv_uniform_bound (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) B hB
  obtain ⟨δx, hδx_pos, hxStab⟩ := hStab τ hτ (ε / K) (div_pos hε hK_pos)
  obtain ⟨Cμ, hCμ_pos, hCμ_le⟩ := associatedState_norm_le (n := n) (μ τ)
  exact ⟨δx / Cμ, div_pos hδx_pos hCμ_pos,
    transformed_stab_step_of_boundedDerivs hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCμ_pos hK_pos
      (hCμ_le t₀) hK_le hxStab⟩

/-- **Corollary 3, item 1 (repaired converse direction under bounded time-scale derivatives)**:
if the closed-loop normal-form system `(1)` is globally uniformly Lyapunov stable and, for every
$\tau \in \mathcal{T}$, the derivatives $\mu_\tau^{(1)}, \dots, \mu_\tau^{(n-1)}$ are uniformly
bounded on $[0, \infty)$ (automatic for $n = 1$), then the transformed infinite-time system `(14)`
is globally uniformly Lyapunov stable. -/
theorem corollary3_item1_necessary_of_boundedDerivs {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hStab : IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T)
    (hDeriv : ∀ τ ∈ T, ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → k < n →
      ∀ t ∈ Set.Ici 0, |iteratedDerivWithin k (μ τ) (Set.Ici 0) t| ≤ B) :
    IsTransformedUniformlyLyapunovStable hn sys μ π₀ T := by
  intro τ hτ ε hε
  obtain ⟨B, hB⟩ := hDeriv τ hτ
  obtain ⟨K, hK_pos, hK_le⟩ :=
    bellTransformMatrix_inv_uniform_bound (timeScalePairOfFamily T μ κ hμ hκ hκμ hμκ τ hτ) B hB
  obtain ⟨δx, hδx_pos, hxStab⟩ := hStab τ hτ (ε / K) (div_pos hε hK_pos)
  obtain ⟨Cμ, hCμ_pos, hCμ_le⟩ := associatedState_norm_le (n := n) (μ τ)
  exact ⟨δx / Cμ, div_pos hδx_pos hCμ_pos, fun t₀ ht₀ ↦
    transformed_stab_step_of_boundedDerivs hn sys t₀ ht₀ hμ hκ hκμ hμκ π₀ hτ hCμ_pos hK_pos
      (hCμ_le t₀) hK_le (hxStab t₀ ht₀)⟩


end StabilityAndAttractivity

end Papers.arxiv_2112_08496

end
