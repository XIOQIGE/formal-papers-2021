module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_11093.Defs
public import Papers.arxiv_2104_11093.FiniteHorizon

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.Real.Lemmas


/-!
# Gridded Closed-Loop Feasibility, Deviations, and Minimum Horizon

This module formalizes gridded closed-loop feasibility,
policy and state deviation metrics, asymptotic
convergence analysis, and minimum horizon `N_M` from Section III.C of Lock and McKelvey
(`arXiv:2104.11093v1`).

## Main declarations

- **Gridded `k`-step closed-loop feasible set**: `griddedFeasibleSet`,
  `mem_griddedFeasibleSet_iff`, `griddedFeasibleSet_subset`, `griddedFeasibleSet_anti`,
  `griddedFeasibleSet_succ`, `mem_griddedFeasibleSet_iff_isFiniteRelaxedFeasible`.
- **Half-horizon ceiling, policy deviation, and state deviation**: `halfHorizonCeil`,
  `halfHorizonCeil_eq_nat_ceil`, `tendsto_halfHorizonCeil_atTop`, `policyDeviation`,
  `abs_policy_sub_le_policyDeviation`, `policyDeviation_const_policy`, `meanClosedLoopState`,
  `stateDeviation`, `stateDeviation_le_two_mul_sup_sub`, `abs_sub_le_two_mul_stateDeviation`.
- **Asymptotic convergence of deviations (counterexample & repaired criteria)**:
  `exists_counterexample_prop_conv_ucpadp_eps`, `tendsto_policyDeviation_zero`,
  `tendsto_stateDeviation_zero`, `tendsto_closedLoopState_of_stationary_equilibriumConvergence`,
  `tendsto_deviations_zero_of_stationary_equilibriumConvergence`,
  `tendsto_deviations_zero_of_eventually_eq_stationary`.
- **Minimum horizon `N_M`**: `PassesTerminationTest`, `passesTerminationTest_iff_pointwise`,
  `minHorizon`, `exists_passesTerminationTest_of_tendsto_zero`, `minHorizon_spec`,
  `minHorizon_pos`, `minHorizon_le`, `not_passesTerminationTest_of_lt_minHorizon`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`, lines 445–505):
- `\label{eq:feasible-gridded-initial}`: `griddedFeasibleSet`, `mem_griddedFeasibleSet_iff`,
  `griddedFeasibleSet_anti`, `griddedFeasibleSet_succ`.
- `\label{def:delta_mu}`, `\label{def:delta_x}`: `halfHorizonCeil`, `policyDeviation`,
  `meanClosedLoopState`,
  `stateDeviation`.
- `\label{prop:conv_ucpadp_eps}`: `exists_counterexample_prop_conv_ucpadp_eps`,
  `tendsto_policyDeviation_zero`, `tendsto_stateDeviation_zero`,
  `tendsto_deviations_zero_of_stationary_equilibriumConvergence`,
  `tendsto_deviations_zero_of_eventually_eq_stationary`.
- `\label{eq:cond_approx_min_stationary}`:
  `PassesTerminationTest`, `minHorizon`, `exists_passesTerminationTest_of_tendsto_zero`,
  `minHorizon_spec`, `minHorizon_le`.

## Formalization Notes

1. **Typographical subscript in `\label{eq:delta_x}`**: the outer maximum in `\label{eq:delta_x}`
   indexes the gridded feasible set as `\mathcal{F}'_{k\lceil k/2\rceil}(\mu_{R,0}^{*k})`,
   whereas the inner sum, normalizing factor, and surrounding prose specify
   `\lceil k/2\rceil`. `stateDeviation` uses `halfHorizonCeil k` uniformly.
2. **Additional grid-containment / convergence hypothesis in `\label{prop:conv_ucpadp_eps}`**:
   `\lim_{k\to\infty}\Delta_x^k = 0` does not follow from `\label{assm:base-assumptions}` alone
   when the state grid `\mathcal{X}` (bounded by `g(x, u) \le 0`) contains states outside the
   average-constrained feasible set `\mathcal{F}` that remain `g`-feasible under `\mu_{R,0}^{*k}`
   without satisfying `\mathcal{V}_\alpha`.
   `exists_counterexample_prop_conv_ucpadp_eps` exhibits a 1D continuous bounded system satisfying
   all four standing assumptions where `\Delta_x^k = 1 / 2` for every `k : ℕ`, while
   `tendsto_policyDeviation_zero`, `tendsto_stateDeviation_zero`, and
   `tendsto_deviations_zero_of_stationary_equilibriumConvergence` establish convergence under
   explicit uniform policy convergence and `\mathcal{F}`-containment of the gridded feasible set.

## Lean totalization note

In Lean's totalized arithmetic (`policyDeviation`, `stateDeviation`), taking the maximum over
`\mathcal{F}'_{\lceil k/2\rceil}(\mu_{R,0}^{*k})` defaults to `0` when the gridded feasible set
is empty. To prevent empty-grid vacuity (cf. `paper_rev_arxiv.tex:519`), `PassesTerminationTest`
explicitly requires `(griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### Gridded `k`-step closed-loop feasible set -/

section GriddedFeasibleSet
variable {n m l : ℕ}

/-- Gridded `k`-step closed-loop feasible set `\mathcal{F}'_k(\mu)`: the subset of initial states
`x₀ ∈ X` whose stationary closed-loop rollout under `μ` satisfies `g (x_{k',CL}) (μ x_{k',CL}) ≤ 0`
for all `0 ≤ k' ≤ k`. -/
noncomputable def griddedFeasibleSet (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) : Finset (Fin n → ℝ) :=
  @Finset.filter _ (fun x₀ ↦
    ∀ k' ≤ k, g (closedLoopState fd μ x₀ k') (μ (closedLoopState fd μ x₀ k')) ≤ 0)
    (Classical.decPred _) X

lemma griddedFeasibleSet_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    griddedFeasibleSet X fd g μ k =
      @Finset.filter _ (fun x₀ ↦
        ∀ k' ≤ k, g (closedLoopState fd μ x₀ k') (μ (closedLoopState fd μ x₀ k')) ≤ 0)
        (Classical.decPred _) X := rfl

@[simp, grind =] lemma mem_griddedFeasibleSet_iff {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μ : (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ} {x₀ : Fin n → ℝ} :
    x₀ ∈ griddedFeasibleSet X fd g μ k ↔
      x₀ ∈ X ∧ ∀ k' ≤ k, g (closedLoopState fd μ x₀ k') (μ (closedLoopState fd μ x₀ k')) ≤ 0 := by
  simp [griddedFeasibleSet_def]

/-- Every state in `griddedFeasibleSet X fd g μ k` belongs to the underlying grid `X`. -/
theorem griddedFeasibleSet_subset (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    griddedFeasibleSet X fd g μ k ⊆ X :=
  fun _ hx ↦ (mem_griddedFeasibleSet_iff.mp hx).1

/-- Antitonicity of `griddedFeasibleSet` in the horizon index `k`. -/
theorem griddedFeasibleSet_anti (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    griddedFeasibleSet X fd g μ k₂ ⊆ griddedFeasibleSet X fd g μ k₁ := fun x₀ hx₀ ↦ by
  rw [mem_griddedFeasibleSet_iff] at hx₀ ⊢
  exact ⟨hx₀.1, fun k' hk' ↦ hx₀.2 k' (le_trans hk' hk)⟩

/-- One-step forward filtering identity: `griddedFeasibleSet X fd g μ (k + 1)` filters
`griddedFeasibleSet X fd g μ k` by the closed-loop inequality constraint at step `k + 1`. -/
theorem griddedFeasibleSet_succ (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    griddedFeasibleSet X fd g μ (k + 1) =
      @Finset.filter _ (fun x₀ ↦
        g (closedLoopState fd μ x₀ (k + 1)) (μ (closedLoopState fd μ x₀ (k + 1))) ≤ 0)
        (Classical.decPred _) (griddedFeasibleSet X fd g μ k) := by
  ext x₀; simp only [Finset.mem_filter, mem_griddedFeasibleSet_iff]
  refine ⟨fun ⟨hxX, hall⟩ ↦ ⟨⟨hxX, fun k' hk' ↦ hall k' (Nat.le_succ_of_le hk')⟩,
    hall (k + 1) le_rfl⟩, fun ⟨⟨hxX, hle⟩, hsucc⟩ ↦ ⟨hxX, fun k' hk' ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · exact hsucc
  · exact hle k' (Nat.le_of_lt_succ hlt)

/-- Membership in `griddedFeasibleSet X fd g μ k` is equivalent to grid membership `x₀ ∈ X`
together with `(k + 1)`-step relaxed feasibility of the closed-loop rollout under `μ`. -/
theorem mem_griddedFeasibleSet_iff_isFiniteRelaxedFeasible {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μ : (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ} {x₀ : Fin n → ℝ} :
    x₀ ∈ griddedFeasibleSet X fd g μ k ↔
      x₀ ∈ X ∧ IsFiniteRelaxedFeasible fd g (k + 1) x₀ (closedLoopState fd μ x₀)
        (fun t ↦ μ (closedLoopState fd μ x₀ t)) := by
  rw [mem_griddedFeasibleSet_iff, isFiniteRelaxedFeasible_iff]
  exact and_congr_right' ⟨fun h ↦ ⟨rfl, fun k' hk' ↦ h k' (Nat.le_of_lt_succ hk'), fun _ _ ↦ rfl⟩,
    fun h k' hk' ↦ h.2.1 k' (Nat.lt_succ_of_le hk')⟩

end GriddedFeasibleSet

/-! ### Half-horizon ceiling, policy deviation, and state deviation -/

section HalfHorizon

/-- Half-horizon ceiling `(k + 1) / 2`, agreeing identically with `⌈(k : ℝ) / 2⌉` on `ℕ`. -/
def halfHorizonCeil (k : ℕ) : ℕ := (k + 1) / 2

lemma halfHorizonCeil_def (k : ℕ) : halfHorizonCeil k = (k + 1) / 2 := rfl

@[simp, grind =] lemma halfHorizonCeil_zero : halfHorizonCeil 0 = 0 := rfl

/-- Exact agreement of `halfHorizonCeil` with `⌈(k : ℝ) / 2⌉`. -/
@[simp] theorem halfHorizonCeil_eq_nat_ceil (k : ℕ) :
    (halfHorizonCeil k : ℤ) = ⌈(k : ℝ) / 2⌉ := by
  let q : ℕ := halfHorizonCeil k
  have hlo : 2 * q ≤ k + 1 := by dsimp only [q, halfHorizonCeil]; omega
  have hhi : k ≤ 2 * q := by dsimp only [q, halfHorizonCeil]; omega
  have hloR : (2 : ℝ) * (q : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hlo
  have hhiR : (k : ℝ) ≤ (2 : ℝ) * (q : ℝ) := by exact_mod_cast hhi
  symm; rw [Int.ceil_eq_iff]; push_cast
  constructor <;> linarith

/-- Positivity of `halfHorizonCeil` for `0 < k`. -/
theorem halfHorizonCeil_pos {k : ℕ} (hk : 0 < k) : 0 < halfHorizonCeil k := by
  rw [halfHorizonCeil_def]; omega

/-- Doubling `halfHorizonCeil k` dominates `k`. -/
theorem two_mul_halfHorizonCeil_ge (k : ℕ) : k ≤ 2 * halfHorizonCeil k := by
  rw [halfHorizonCeil_def]; omega

/-- Upper bound `halfHorizonCeil k ≤ k` for every `k : ℕ`. -/
theorem halfHorizonCeil_le (k : ℕ) : halfHorizonCeil k ≤ k := by
  rw [halfHorizonCeil_def]; omega

/-- Monotonicity of `halfHorizonCeil`. -/
theorem halfHorizonCeil_mono : Monotone halfHorizonCeil := fun _ _ hab ↦ by
  rw [halfHorizonCeil_def, halfHorizonCeil_def]; omega

/-- Divergence `halfHorizonCeil k → ∞` as `k → ∞`. -/
theorem tendsto_halfHorizonCeil_atTop :
    Filter.Tendsto halfHorizonCeil Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun k hk ↦ by rw [halfHorizonCeil_def]; omega⟩

end HalfHorizon

section Deviations
variable {n m l : ℕ}

/-- Maximum coordinatewise control-policy deviation `\Delta_\mu^k` at horizon `k`, taking the
maximum of `|μR k 0 x i - μR k k' x i|` over `x ∈ griddedFeasibleSet X fd g (μR k 0) ⌈k/2⌉` and
`0 ≤ k' ≤ ⌈k/2⌉` when the feasible grid is nonempty (and `0` when empty). -/
noncomputable def policyDeviation (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) : Fin m → ℝ :=
  fun i ↦
    let F := griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)
    let K := Finset.Icc 0 (halfHorizonCeil k)
    if hne : (F ×ˢ K).Nonempty then
      (F ×ˢ K).sup' hne (fun p ↦ |μR k 0 p.1 i - μR k p.2 p.1 i|)
    else 0

lemma policyDeviation_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    policyDeviation X fd g μR k = fun i ↦
      let F := griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)
      let K := Finset.Icc 0 (halfHorizonCeil k)
      if hne : (F ×ˢ K).Nonempty then
        (F ×ˢ K).sup' hne (fun p ↦ |μR k 0 p.1 i - μR k p.2 p.1 i|)
      else 0 := rfl

/-- Explicit `Finset.sup'` formula for `policyDeviation` when the gridded feasible set is
nonempty. -/
theorem policyDeviation_apply_of_nonempty {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty) (i : Fin m) :
    policyDeviation X fd g μR k i =
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) ×ˢ
        Finset.Icc 0 (halfHorizonCeil k)).sup'
        (hne.product ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩)
        (fun p ↦ |μR k 0 p.1 i - μR k p.2 p.1 i|) := by
  have hprod : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) ×ˢ
      Finset.Icc 0 (halfHorizonCeil k)).Nonempty :=
    hne.product ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  simp [policyDeviation_def, hprod]

/-- Coordinatewise nonnegativity of `policyDeviation`. -/
theorem policyDeviation_nonneg (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (i : Fin m) :
    0 ≤ policyDeviation X fd g μR k i := by
  rw [policyDeviation_def]; dsimp only; split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun q : (Fin n → ℝ) × ℕ ↦
      |μR k 0 q.1 i - μR k q.2 q.1 i|) hp)
  · exact le_rfl

/-- Pointwise upper bound on `|μR k 0 x i - μR k k' x i|` by `policyDeviation X fd g μR k i` for
every `x` in the gridded feasible set and `k' ≤ halfHorizonCeil k`. -/
theorem abs_policy_sub_le_policyDeviation {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k k' : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
    (hk' : k' ≤ halfHorizonCeil k) (i : Fin m) :
    |μR k 0 x i - μR k k' x i| ≤ policyDeviation X fd g μR k i := by
  rw [policyDeviation_apply_of_nonempty ⟨x, hx⟩ i]
  exact Finset.le_sup' (f := fun p : (Fin n → ℝ) × ℕ ↦ |μR k 0 p.1 i - μR k p.2 p.1 i|)
    (b := (x, k')) (Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr ⟨Nat.zero_le k', hk'⟩⟩)

/-- Upper-bound characterization of `policyDeviation X fd g μR k i` when the gridded feasible set
is nonempty. -/
theorem policyDeviation_le_iff {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    {i : Fin m} {c : ℝ} :
    policyDeviation X fd g μR k i ≤ c ↔
      ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k),
        ∀ k' ≤ halfHorizonCeil k, |μR k 0 x i - μR k k' x i| ≤ c := by
  rw [policyDeviation_apply_of_nonempty hne i, Finset.sup'_le_iff]
  refine ⟨fun h x hx k' hk' ↦ h (x, k')
    (Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr ⟨Nat.zero_le k', hk'⟩⟩), ?_⟩
  rintro h ⟨x, k'⟩ hp; rw [Finset.mem_product, Finset.mem_Icc] at hp; exact h x hp.1 k' hp.2.2

/-- When `μR k` is constant across `0 ≤ k' ≤ halfHorizonCeil k`, `policyDeviation` vanishes. -/
theorem policyDeviation_const_policy (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) {μ : (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hconst : ∀ k' ≤ halfHorizonCeil k, μR k k' = μ) :
    policyDeviation X fd g μR k = 0 := by
  ext i; simp only [Pi.zero_apply]; apply le_antisymm _ (policyDeviation_nonneg X fd g μR k i)
  rw [policyDeviation_def]; dsimp only; split_ifs with hne
  · rw [Finset.sup'_le_iff]
    rintro ⟨x, k'⟩ hp; rw [Finset.mem_product, Finset.mem_Icc] at hp
    rw [hconst 0 (Nat.zero_le _), hconst k' hp.2.2, sub_self, abs_zero]
  · exact le_rfl

/-- Sample mean `(F.card : ℝ)⁻¹ * ∑ x' ∈ F, closedLoopState fd μ x' h` of `h`-step closed-loop
states across a finite initial-state set `F`. -/
noncomputable def meanClosedLoopState (F : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (h : ℕ) : Fin n → ℝ :=
  fun i ↦ (F.card : ℝ)⁻¹ * ∑ x' ∈ F, closedLoopState fd μ x' h i

lemma meanClosedLoopState_def (F : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (h : ℕ) :
    meanClosedLoopState F fd μ h =
      fun i ↦ (F.card : ℝ)⁻¹ * ∑ x' ∈ F, closedLoopState fd μ x' h i := rfl

@[simp, grind =] lemma meanClosedLoopState_apply (F : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (h : ℕ) (i : Fin n) :
    meanClosedLoopState F fd μ h i =
      (F.card : ℝ)⁻¹ * ∑ x' ∈ F, closedLoopState fd μ x' h i := rfl

/-- Over a nonempty finite set `F`, if `closedLoopState fd μ x' h = c` for all `x' ∈ F`, then
`meanClosedLoopState F fd μ h = c`. -/
theorem meanClosedLoopState_const {F : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {μ : (Fin n → ℝ) → (Fin m → ℝ)}
    {h : ℕ} {c : Fin n → ℝ} (hne : F.Nonempty) (hconst : ∀ x' ∈ F, closedLoopState fd μ x' h = c) :
    meanClosedLoopState F fd μ h = c := by
  ext i
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [meanClosedLoopState_apply, Finset.sum_congr rfl (fun x' hx' ↦ by rw [hconst x' hx']),
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

/-- Maximum coordinatewise closed-loop state deviation `\Delta_x^k` from the feasible sample mean
at step `halfHorizonCeil k` when the gridded feasible set is nonempty (and `0` when empty). -/
noncomputable def stateDeviation (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) : Fin n → ℝ :=
  fun i ↦
    let h := halfHorizonCeil k
    let F := griddedFeasibleSet X fd g (μR k 0) h
    if hne : F.Nonempty then
      F.sup' hne (fun x ↦ |closedLoopState fd (μR k 0) x h i -
        meanClosedLoopState F fd (μR k 0) h i|)
    else 0

lemma stateDeviation_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    stateDeviation X fd g μR k = fun i ↦
      let h := halfHorizonCeil k
      let F := griddedFeasibleSet X fd g (μR k 0) h
      if hne : F.Nonempty then
        F.sup' hne (fun x ↦ |closedLoopState fd (μR k 0) x h i -
          meanClosedLoopState F fd (μR k 0) h i|)
      else 0 := rfl

/-- Explicit `Finset.sup'` formula for `stateDeviation` when the gridded feasible set is
nonempty. -/
theorem stateDeviation_apply_of_nonempty {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty) (i : Fin n) :
    stateDeviation X fd g μR k i =
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).sup' hne
        (fun x ↦ |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i -
          meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
            fd (μR k 0) (halfHorizonCeil k) i|) := by
  simp [stateDeviation_def, hne]

/-- Coordinatewise nonnegativity of `stateDeviation`. -/
theorem stateDeviation_nonneg (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (i : Fin n) :
    0 ≤ stateDeviation X fd g μR k i := by
  rw [stateDeviation_def]; dsimp only; split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun z ↦
      |closedLoopState fd (μR k 0) z (halfHorizonCeil k) i -
        meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
          fd (μR k 0) (halfHorizonCeil k) i|) hx)
  · exact le_rfl

/-- Pointwise bound on the distance from any feasible closed-loop state at `halfHorizonCeil k` to
`meanClosedLoopState` by `stateDeviation`. -/
theorem abs_state_sub_mean_le_stateDeviation {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)) (i : Fin n) :
    |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i -
      meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
        fd (μR k 0) (halfHorizonCeil k) i| ≤ stateDeviation X fd g μR k i := by
  rw [stateDeviation_apply_of_nonempty ⟨x, hx⟩ i]
  exact Finset.le_sup' (f := fun z ↦
    |closedLoopState fd (μR k 0) z (halfHorizonCeil k) i -
      meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
        fd (μR k 0) (halfHorizonCeil k) i|) hx

/-- Upper-bound characterization of `stateDeviation X fd g μR k i` when the gridded feasible set is
nonempty. -/
theorem stateDeviation_le_iff {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    {i : Fin n} {c : ℝ} :
    stateDeviation X fd g μR k i ≤ c ↔
      ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k),
        |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i -
          meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
            fd (μR k 0) (halfHorizonCeil k) i| ≤ c := by
  rw [stateDeviation_apply_of_nonempty hne i, Finset.sup'_le_iff]

/-- Concentration bound: if every state `x` in a nonempty gridded feasible set has closed-loop
coordinate `i` within `r` of `xEq i` at `halfHorizonCeil k`, then
`stateDeviation X fd g μR k i ≤ 2 * r`. -/
theorem stateDeviation_le_two_mul_sup_sub {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ}
    (hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    {xEq : Fin n → ℝ} {r : ℝ} {i : Fin n}
    (hbnd : ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k),
      |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i - xEq i| ≤ r) :
    stateDeviation X fd g μR k i ≤ 2 * r := by
  let h := halfHorizonCeil k
  let F := griddedFeasibleSet X fd g (μR k 0) h
  have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hne.card_pos
  have hmean : |meanClosedLoopState F fd (μR k 0) h i - xEq i| ≤ r := by
    have hdiff : meanClosedLoopState F fd (μR k 0) h i - xEq i =
        (F.card : ℝ)⁻¹ * ∑ x' ∈ F, (closedLoopState fd (μR k 0) x' h i - xEq i) := by
      rw [meanClosedLoopState_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_sub, inv_mul_cancel_left₀ hcard_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    calc (F.card : ℝ)⁻¹ * |∑ x' ∈ F, (closedLoopState fd (μR k 0) x' h i - xEq i)|
        ≤ (F.card : ℝ)⁻¹ * ∑ x' ∈ F, |closedLoopState fd (μR k 0) x' h i - xEq i| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (F.card : ℝ)⁻¹ * ∑ _x' ∈ F, r := by gcongr with x' hx'; exact hbnd x' hx'
      _ = r := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  rw [stateDeviation_le_iff hne]
  intro x hx
  have hx_le := hbnd x hx
  calc |closedLoopState fd (μR k 0) x h i - meanClosedLoopState F fd (μR k 0) h i|
      = |(closedLoopState fd (μR k 0) x h i - xEq i) -
          (meanClosedLoopState F fd (μR k 0) h i - xEq i)| := by ring_nf
    _ ≤ |closedLoopState fd (μR k 0) x h i - xEq i| +
          |meanClosedLoopState F fd (μR k 0) h i - xEq i| := abs_sub _ _
    _ ≤ 2 * r := by linarith

/-- Pairwise diameter bound: for any two states `x₁, x₂` in the gridded feasible set, their
closed-loop states at `halfHorizonCeil k` differ in coordinate `i` by at most
`2 * stateDeviation X fd g μR k i`. -/
theorem abs_sub_le_two_mul_stateDeviation {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {k : ℕ} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : x₁ ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
    (hx₂ : x₂ ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)) (i : Fin n) :
    |closedLoopState fd (μR k 0) x₁ (halfHorizonCeil k) i -
      closedLoopState fd (μR k 0) x₂ (halfHorizonCeil k) i| ≤
      2 * stateDeviation X fd g μR k i := by
  have h₁ := abs_state_sub_mean_le_stateDeviation hx₁ i
  have h₂ := abs_state_sub_mean_le_stateDeviation hx₂ i
  let mBar := meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
    fd (μR k 0) (halfHorizonCeil k) i
  calc |closedLoopState fd (μR k 0) x₁ (halfHorizonCeil k) i -
          closedLoopState fd (μR k 0) x₂ (halfHorizonCeil k) i|
      = |(closedLoopState fd (μR k 0) x₁ (halfHorizonCeil k) i - mBar) -
          (closedLoopState fd (μR k 0) x₂ (halfHorizonCeil k) i - mBar)| := by ring_nf
    _ ≤ |closedLoopState fd (μR k 0) x₁ (halfHorizonCeil k) i - mBar| +
          |closedLoopState fd (μR k 0) x₂ (halfHorizonCeil k) i - mBar| := abs_sub _ _
    _ ≤ 2 * stateDeviation X fd g μR k i := by linarith

end Deviations

/-! ### Convergence of deviations: standing-assumption counterexample and repaired theorems -/

section DeviationConvergence

private def sat2 (t : ℝ) : ℝ := max (-2) (min 2 t)

private lemma continuous_sat2 : Continuous sat2 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_sat2_le_two (t : ℝ) : |sat2 t| ≤ 2 :=
  abs_le.mpr ⟨le_max_left (-2) _, max_le (by norm_num) (min_le_left 2 t)⟩

private lemma sat2_nonpos_iff {t : ℝ} : sat2 t ≤ 0 ↔ t ≤ 0 := by
  rw [sat2, max_le_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ht ↦ ⟨by norm_num, (min_le_right 2 t).trans ht⟩⟩
  rcases le_total 2 t with h2 | h2
  · rw [min_eq_left h2] at h; linarith
  · rwa [min_eq_right h2] at h

/-- Standing-assumption counterexample showing that `stateDeviation` need not converge to `0` when
a Cartesian state grid `X` (bounded by `∃ u, g x u ≤ 0`) contains a point outside
`feasibleInitSet fd g fa α` that remains `g`-feasible under `μR k 0` without satisfying the
infinite-horizon average constraint: there exists a 1D problem satisfying `IsContBoundedProblem`,
`feasibleInitSet fd g fa 0 = {0}`, `HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`, and
`HasEquilibriumConvergence` (with unique finite-horizon relaxed optimal policies `μR k = 0`), yet
`griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) = X` and
`stateDeviation X fd g μR k 0 = 1 / 2` for every `k : ℕ`. -/
theorem exists_counterexample_prop_conv_ucpadp_eps :
    ∃ (fc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (μR : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (X : Finset (Fin 1 → ℝ)),
      X = cartesianGrid ![0] ![1] ![2] ∧
      (∀ x ∈ X, ∃ u, g x u ≤ 0) ∧
      IsContBoundedProblem fc fd g fa ∧
      feasibleInitSet fd g fa 0 = {0} ∧
      HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 ∧
      (∀ k ≥ 1, IsFiniteHorizonOptimalPolicySeq fc fd g fa 0 k {0, fun _ ↦ 1} (μR k) ∧
        ∀ μSeq, IsFiniteHorizonOptimalPolicySeq fc fd g fa 0 k {0, fun _ ↦ 1} μSeq →
          ∀ t < k, ∀ x ∈ ({0, fun _ ↦ 1} : Set (Fin 1 → ℝ)), μSeq t x = μR k t x) ∧
      IsOptimalTrajFrom (relaxedStageCost fc fa 0) fd g (fun _ _ ↦ 0) 0 0
        (closedLoopState fd μStar 0) (fun _ ↦ 0) 0 ∧
      (closedLoopState fd μStar 0, fun _ : ℕ ↦ (0 : Fin 1 → ℝ)) ∈ avgConstraintSet fa 0 ∧
      (∀ k, griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) = X ∧
        stateDeviation X fd g μR k 0 = 1 / 2) ∧
      ¬ Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) := by
  let xOne : Fin 1 → ℝ := fun _ ↦ 1
  let fc : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ sat2 (x 0)
  let fd : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ _ ↦ sat2 (x 0)
  let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x u ↦ ![sat2 (min |x 0| |x 0 - 1|), sat2 |u 0|]
  let fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ sat2 (x 0)
  let μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let μR : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let X : Finset (Fin 1 → ℝ) := cartesianGrid ![0] ![1] ![2]
  have hx0_cont : Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0 :=
    (continuous_apply 0).comp continuous_fst
  have hu0_cont : Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hfc_cb : IsContBoundedFun2 fc :=
    ⟨continuous_sat2.comp hx0_cont,
      ⟨2, fun _ _ ↦ by simpa [Real.norm_eq_abs, fc] using abs_sat2_le_two _⟩⟩
  have hfd_cb : IsContBoundedFun2 fd :=
    ⟨continuous_pi fun _ ↦ continuous_sat2.comp hx0_cont,
      ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by
        simpa [Real.norm_eq_abs, fd] using abs_sat2_le_two _⟩⟩
  have hg_cb : IsContBoundedFun2 g := by
    refine ⟨continuous_pi fun j ↦ ?_,
      ⟨2, fun _ _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_⟩⟩
    · fin_cases j
      · change Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sat2 (min |p.1 0| |p.1 0 - 1|)
        exact continuous_sat2.comp (hx0_cont.abs.min (hx0_cont.sub continuous_const).abs)
      · change Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sat2 |p.2 0|
        exact continuous_sat2.comp hu0_cont.abs
    · fin_cases j <;> simpa [Real.norm_eq_abs, g] using abs_sat2_le_two _
  have hfa_cb : IsContBoundedFun2 fa := hfc_cb
  have hg_iff : ∀ x u, g x u ≤ 0 ↔ (x = 0 ∨ x = xOne) ∧ u = 0 := fun x u ↦ by
    constructor
    · intro hle
      have h0 : min |x 0| |x 0 - 1| ≤ 0 := sat2_nonpos_iff.mp (by simpa [g] using hle 0)
      have h1 : |u 0| ≤ 0 := sat2_nonpos_iff.mp (by simpa [g] using hle 1)
      have hu : u = 0 := funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp h1
      rcases min_le_iff.mp h0 with hx0 | hx1
      · exact ⟨Or.inl (funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp hx0), hu⟩
      · refine ⟨Or.inr (funext fun j ↦ ?_), hu⟩
        fin_cases j; exact sub_eq_zero.mp (abs_nonpos_iff.mp hx1)
    · rintro ⟨rfl | rfl, rfl⟩ j <;> (fin_cases j <;> norm_num [g, xOne, sat2])
  have hX_eq : X = {0, xOne} := by
    ext x; rw [mem_cartesianGrid_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨idx, hidx, rfl⟩
      have hlt : idx 0 < 2 := by simpa using hidx 0
      rcases hval : idx 0 with _ | _ | _
      · left; ext j; fin_cases j; norm_num [hval]
      · right; ext j; fin_cases j; norm_num [hval, xOne]
      · omega
    · rintro (rfl | rfl)
      · exact ⟨![0], fun j ↦ by fin_cases j; simp, by ext j; fin_cases j; norm_num⟩
      · exact ⟨![1], fun j ↦ by fin_cases j; simp, by ext j; fin_cases j; norm_num [xOne]⟩
  have hfd_self : ∀ x, (x = 0 ∨ x = xOne) → ∀ u, fd x u = x := by
    rintro x (rfl | rfl) u <;> (ext j; fin_cases j; norm_num [fd, xOne, sat2])
  have hS_iff : ∀ x u, (x, u) ∈ trajSetS fd g ↔
      (x 0 = 0 ∨ x 0 = xOne) ∧ (∀ k, x k = x 0) ∧ u = fun _ ↦ 0 := fun x u ↦ by
    rw [mem_trajSetS_iff, isDynamicsTrajectory_iff]; dsimp only
    refine ⟨fun ⟨hg_all, hdyn⟩ ↦ ?_, ?_⟩
    · have hx0 : x 0 = 0 ∨ x 0 = xOne := ((hg_iff _ _).mp (hg_all 0)).1
      refine ⟨hx0, fun k ↦ ?_, funext fun k ↦ ((hg_iff _ _).mp (hg_all k)).2⟩
      induction k with | zero => rfl | succ k ih => rw [hdyn k, ih, hfd_self (x 0) hx0 (u k)]
    · rintro ⟨hx0, hx_const, rfl⟩
      exact ⟨fun k ↦ (hg_iff _ _).mpr ⟨by rwa [hx_const k], rfl⟩,
        fun k ↦ by rw [hx_const (k + 1), hx_const k, hfd_self (x 0) hx0 0]⟩
  have hcl0 : closedLoopState fd μStar 0 = fun _ ↦ 0 :=
    funext fun k ↦ closedLoopState_eq_self_of_fixed (hfd_self 0 (Or.inl rfl) 0) k
  have hcl1 : closedLoopState fd μStar xOne = fun _ ↦ xOne :=
    funext fun k ↦ closedLoopState_eq_self_of_fixed (hfd_self xOne (Or.inr rfl) 0) k
  have hfa0 : HasLongRunAvg fa (fun _ ↦ 0) (fun _ ↦ 0) 0 := by
    have h0 : fa 0 0 = 0 := by norm_num [fa, sat2]
    rw [← h0]; exact hasLongRunAvg_of_tendsto_stage tendsto_const_nhds
  have hF_eq : feasibleInitSet fd g fa 0 = {0} := by
    ext x₀; rw [mem_feasibleInitSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, u, hx0, hS, havg⟩
      rw [mem_avgConstraintSet_iff] at havg; dsimp only at havg
      obtain ⟨hx_cases, hx_const, rfl⟩ := (hS_iff x u).mp hS
      rcases hx0 ▸ hx_cases with rfl | rfl
      · rfl
      · have hstage : (fun k ↦ fa (x k) 0) = fun _ : ℕ ↦ (1 : ℝ) := by
          ext k; rw [hx_const k, hx0]; norm_num [fa, xOne, sat2]
        have hfa1 : HasLongRunAvg fa x (fun _ ↦ 0) 1 :=
          hasLongRunAvg_of_tendsto_stage (hstage ▸ tendsto_const_nhds)
        linarith [havg.unique hfa1]
    · rintro rfl
      exact ⟨fun _ ↦ 0, fun _ ↦ 0, rfl, (hS_iff _ _).mpr ⟨Or.inl rfl, fun _ ↦ rfl, rfl⟩,
        mem_avgConstraintSet_iff.mpr hfa0⟩
  have hfeas0 : IsFeasibleTrajFrom fd g fa 0 0 (closedLoopState fd μStar 0)
      (fun k ↦ μStar (closedLoopState fd μStar 0 k)) := by
    rw [hcl0]; exact ⟨rfl, (hS_iff _ _).mpr ⟨Or.inl rfl, fun _ ↦ rfl, rfl⟩,
      mem_avgConstraintSet_iff.mpr hfa0⟩
  have huniq_feas0 : ∀ x u, IsFeasibleTrajFrom fd g fa 0 0 x u →
      x = (fun _ ↦ 0) ∧ u = (fun _ ↦ 0) := by
    rintro x u ⟨hx0, hS, -⟩
    obtain ⟨-, hx_const, rfl⟩ := (hS_iff x u).mp hS
    exact ⟨funext fun k ↦ (hx_const k).trans hx0, rfl⟩
  have hopt0 : IsOptimalTrajFrom fc fd g fa 0 0 (closedLoopState fd μStar 0)
      (fun k ↦ μStar (closedLoopState fd μStar 0 k)) 0 := by
    refine ⟨hfeas0, by simpa [hcl0, μStar] using hfa0, fun x u c hfeas hc ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq_feas0 x u hfeas; exact (hc.unique hfa0).ge
  have hfin_prefix : ∀ {k : ℕ} {x₀ : Fin 1 → ℝ} {x u},
      (x₀ = 0 ∨ x₀ = xOne) → IsFiniteRelaxedFeasible fd g k x₀ x u →
      ∀ t < k, x t = x₀ ∧ u t = 0 := by
    intro k x₀ x u hx₀ ⟨hx0, hg_lt, hfd_lt⟩ t ht
    have hxt : x t = x₀ := by
      induction t with
      | zero => exact hx0
      | succ t ih => rw [hfd_lt t ht, ih (Nat.lt_of_succ_lt ht), hfd_self x₀ hx₀ (u t)]
    exact ⟨hxt, ((hg_iff (x t) (u t)).mp (hg_lt t ht)).2⟩
  have h0_ne_1 : (0 : Fin 1 → ℝ) ≠ xOne := fun h ↦
    zero_ne_one (α := ℝ) (by simpa [xOne] using congr_fun h 0)
  have hgrid_dev : ∀ k, griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) = X ∧
      stateDeviation X fd g μR k 0 = 1 / 2 := fun k ↦ by
    have hF_k : griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) = X := by
      apply Finset.Subset.antisymm (griddedFeasibleSet_subset _ _ _ _ _)
      intro x hx; rw [mem_griddedFeasibleSet_iff]; refine ⟨hx, fun k' _ ↦ ?_⟩
      rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [show closedLoopState fd (μR k 0) 0 k' = 0 from congr_fun hcl0 k']
        exact (hg_iff 0 0).mpr ⟨Or.inl rfl, rfl⟩
      · rw [show closedLoopState fd (μR k 0) xOne k' = xOne from congr_fun hcl1 k']
        exact (hg_iff xOne 0).mpr ⟨Or.inr rfl, rfl⟩
    refine ⟨hF_k, ?_⟩
    have hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty := by
      rw [hF_k, hX_eq]; exact ⟨0, by simp⟩
    have h0h : closedLoopState fd (μR k 0) 0 (halfHorizonCeil k) 0 = 0 := by
      simpa using congr_fun (congr_fun hcl0 (halfHorizonCeil k)) 0
    have h1h : closedLoopState fd (μR k 0) xOne (halfHorizonCeil k) 0 = 1 := by
      simpa [xOne] using congr_fun (congr_fun hcl1 (halfHorizonCeil k)) 0
    rw [stateDeviation_apply_of_nonempty hne 0]; simp only [hF_k]
    have hmean : meanClosedLoopState X fd (μR k 0) (halfHorizonCeil k) 0 = 1 / 2 := by
      rw [meanClosedLoopState_apply, hX_eq, Finset.card_pair h0_ne_1, Finset.sum_pair h0_ne_1,
        h0h, h1h]; norm_num
    rw [hmean]; apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro x hx
      rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [h0h]; norm_num
      · rw [h1h]; norm_num
    · have hle := Finset.le_sup' (s := X) (f := fun x ↦
        |closedLoopState fd (μR k 0) x (halfHorizonCeil k) 0 - 1 / 2|) (by simp [hX_eq] : 0 ∈ X)
      rw [h0h] at hle; linarith [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
  refine ⟨fc, fd, g, fa, μStar, μR, X, rfl, ?_, ⟨hfc_cb, hfd_cb, hg_cb, hfa_cb⟩, hF_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, hgrid_dev, ?_⟩
  · intro x hx; rw [hX_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    exact ⟨0, (hg_iff x 0).mpr ⟨hx, rfl⟩⟩
  · rw [hasUniqueOptimalTraj_iff]; intro x₀ hx₀
    have hx₀0 : x₀ = 0 := by rwa [hF_eq, Set.mem_singleton_iff] at hx₀
    subst hx₀0; refine ⟨closedLoopState fd μStar 0, fun _ ↦ 0, 0, hopt0, fun x' u' _ h' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq_feas0 x' u' h'.1; exact ⟨hcl0.symm, rfl⟩
  · rw [isStationaryOptimalPolicy_iff]; intro x₀ hx₀
    have hx₀0 : x₀ = 0 := by rwa [hF_eq, Set.mem_singleton_iff] at hx₀
    subst hx₀0; exact ⟨0, hopt0⟩
  · rw [hasEquilibriumConvergence_iff]
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, ⟨0, by simp [hF_eq]⟩, fun x₀ hx₀ ↦ ?_, ?_⟩
    · have hx₀0 : x₀ = 0 := by rwa [hF_eq, Set.mem_singleton_iff] at hx₀
      subst hx₀0
      exact ⟨by simpa [hcl0, μStar] using hopt0, tendsto_const_nhds, tendsto_const_nhds⟩
    · rw [isLyapunovStableOn_def]; exact fun U hU ↦ ⟨U, hU, fun _ _ _ ↦ mem_of_mem_nhds hU⟩
  · intro k _
    refine ⟨fun x₀ hx₀ ↦ ?_, fun μSeq hμSeq t ht x hx ↦ ?_⟩
    · have hx₀_cases : x₀ = 0 ∨ x₀ = xOne := by simpa [xOne] using hx₀
      have hps : policySeqState fd (μR k) x₀ = fun _ ↦ x₀ := by
        rw [show μR k = fun _ ↦ μStar from rfl, policySeqState_const]
        rcases hx₀_cases with rfl | rfl
        · exact hcl0
        · exact hcl1
      refine ⟨finiteRelaxedCost fc fa 0 (policySeqState fd (μR k) x₀)
        (fun j ↦ μR k j (policySeqState fd (μR k) x₀ j)) k,
        ⟨rfl, fun j _ ↦ ?_, fun _ _ ↦ rfl⟩, rfl, fun x' u' hfeas' ↦ ?_⟩
      · rw [hps]; exact (hg_iff x₀ 0).mpr ⟨hx₀_cases, rfl⟩
      · refine le_of_eq (finiteRelaxedCost_congr fc fa 0 (fun j hj ↦ ?_) (fun j hj ↦ ?_))
        · rw [hps, (hfin_prefix hx₀_cases hfeas' j hj).1]
        · exact ((hfin_prefix hx₀_cases hfeas' j hj).2).symm
    · have hx_cases : x = 0 ∨ x = xOne := by simpa [xOne] using hx
      obtain ⟨_, hfeasSeq, -, -⟩ := hμSeq x hx
      obtain ⟨hxt, hut⟩ := hfin_prefix hx_cases hfeasSeq t ht
      rw [← hxt]; exact hut
  · rw [isOptimalTrajFrom_iff]
    refine ⟨⟨by simp, ?_, mem_avgConstraintSet_iff.mpr (hasLongRunAvg_const 0 _ _)⟩,
      by rw [hcl0, relaxedStageCost_zero]; exact hfa0, fun x u c hfeas hc ↦ ?_⟩
    · rw [hcl0]; exact (hS_iff _ _).mpr ⟨Or.inl rfl, fun _ ↦ rfl, rfl⟩
    · obtain ⟨-, hx_const, rfl⟩ := (hS_iff x u).mp hfeas.2.1
      have hx_zero : x = fun _ ↦ 0 := funext fun k ↦ (hx_const k).trans hfeas.1
      subst hx_zero; rw [relaxedStageCost_zero] at hc; exact (hc.unique hfa0).ge
  · rw [hcl0, mem_avgConstraintSet_iff]; exact hfa0
  · intro htend
    have htend0 : Filter.Tendsto (fun k ↦ stateDeviation X fd g μR k 0) Filter.atTop (nhds 0) :=
      ((continuous_apply (0 : Fin 1)).tendsto 0).comp htend
    rw [show (fun k ↦ stateDeviation X fd g μR k 0) = fun _ : ℕ ↦ (1 / 2 : ℝ) from
      funext fun k ↦ (hgrid_dev k).2] at htend0
    linarith [tendsto_nhds_unique htend0 tendsto_const_nhds]

section RepairedConvergence
variable {n m l : ℕ}

/-- Uniform convergence of `μR k k' x` to a stationary policy `μStar x` over
`0 ≤ k' ≤ halfHorizonCeil k` across all nodes `x ∈ X` implies
`policyDeviation X fd g μR → 0` as `k → ∞`. -/
theorem tendsto_policyDeviation_zero {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {μStar : (Fin n → ℝ) → (Fin m → ℝ)}
    (hconv : ∀ x ∈ X, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∀ k' ≤ halfHorizonCeil k, ‖μR k k' x - μStar x‖ < ε) :
    Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_nhds]; intro ε hε
  have hall : ∀ᶠ k in Filter.atTop, ∀ x ∈ X, ∀ k' ≤ halfHorizonCeil k,
      ‖μR k k' x - μStar x‖ < ε / 3 :=
    (Filter.eventually_all_finset X).mpr fun x hx ↦ hconv x hx (ε / 3) (by positivity)
  filter_upwards [hall] with k hk
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (policyDeviation_nonneg X fd g μR k i)]
  by_cases hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty
  · refine (policyDeviation_le_iff hne (c := 2 * (ε / 3))).mpr (fun x hx k' hk' ↦ ?_) |>.trans_lt
      (by linarith)
    have hxX : x ∈ X := griddedFeasibleSet_subset X fd g (μR k 0) (halfHorizonCeil k) hx
    have h0 : |μR k 0 x i - μStar x i| < ε / 3 := by
      calc |μR k 0 x i - μStar x i| = ‖(μR k 0 x - μStar x) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖μR k 0 x - μStar x‖ := norm_le_pi_norm _ i
        _ < ε / 3 := hk x hxX 0 (Nat.zero_le _)
    have hk'_lt : |μR k k' x i - μStar x i| < ε / 3 := by
      calc |μR k k' x i - μStar x i| = ‖(μR k k' x - μStar x) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖μR k k' x - μStar x‖ := norm_le_pi_norm _ i
        _ < ε / 3 := hk x hxX k' hk'
    calc |μR k 0 x i - μR k k' x i|
        = |(μR k 0 x i - μStar x i) - (μR k k' x i - μStar x i)| := by ring_nf
      _ ≤ |μR k 0 x i - μStar x i| + |μR k k' x i - μStar x i| := abs_sub _ _
      _ ≤ 2 * (ε / 3) := by linarith
  · have hprod : ¬ (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k) ×ˢ
        Finset.Icc 0 (halfHorizonCeil k)).Nonempty :=
      fun ⟨p, hp⟩ ↦ hne ⟨p.1, (Finset.mem_product.mp hp).1⟩
    simp [policyDeviation_def, hprod, hε]

/-- If eventually every node in `griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)` lies in
`S` and every node `x ∈ X` with `x ∈ S` has closed-loop state at `halfHorizonCeil k` converging to
`xEq`, then `stateDeviation X fd g μR → 0` as `k → ∞`. -/
theorem tendsto_stateDeviation_zero {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {S : Set (Fin n → ℝ)} {xEq : Fin n → ℝ}
    (hF : ∀ᶠ k in Filter.atTop,
      ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k), x ∈ S)
    (hconv : ∀ x ∈ X, x ∈ S → Filter.Tendsto
      (fun k ↦ closedLoopState fd (μR k 0) x (halfHorizonCeil k)) Filter.atTop (nhds xEq)) :
    Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_nhds]; intro ε hε
  have hall : ∀ᶠ k in Filter.atTop, ∀ x ∈ X, x ∈ S →
      |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i - xEq i| ≤ ε / 3 := by
    refine (Filter.eventually_all_finset X).mpr fun x hx ↦ ?_
    by_cases hxS : x ∈ S
    · have hlim := ((continuous_apply i).tendsto xEq).comp (hconv x hx hxS)
      filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)] with k hk _
      exact (Real.dist_eq _ _ ▸ hk).le
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hxS h)
  filter_upwards [hF, hall] with k hkF hkX
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (stateDeviation_nonneg X fd g μR k i)]
  by_cases hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty
  · refine (stateDeviation_le_two_mul_sup_sub hne (xEq := xEq) (r := ε / 3) fun x hx ↦
      hkX x (griddedFeasibleSet_subset _ _ _ _ _ hx) (hkF x hx)).trans_lt (by linarith)
  · simp [stateDeviation_def, hne, hε]

/-- Under `HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`, and `HasEquilibriumConvergence`,
every `x₀ ∈ feasibleInitSet fd g fa α` has closed-loop state and control trajectories under `μStar`
converging to `(xEq, uEq)`. -/
theorem tendsto_closedLoopState_of_stationary_equilibriumConvergence
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ}
    {μStar : (Fin n → ℝ) → (Fin m → ℝ)} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (hstat : IsStationaryOptimalPolicy fc fd g fa α μStar)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ feasibleInitSet fd g fa α) :
    Filter.Tendsto (closedLoopState fd μStar x₀) Filter.atTop (nhds xEq) ∧
      Filter.Tendsto (fun k ↦ μStar (closedLoopState fd μStar x₀ k)) Filter.atTop (nhds uEq) := by
  obtain ⟨JCl, hClOpt⟩ := isStationaryOptimalPolicy_iff.mp hstat x₀ hx₀
  obtain ⟨xOpt, uOpt, JOpt, -, hOptAll, -⟩ := hasEquilibriumConvergence_iff.mp heq
  obtain ⟨hOpt, hxTend, huTend⟩ := hOptAll x₀ hx₀
  obtain ⟨xStar, uStar, JStar, -, hUniqAt⟩ := hasUniqueOptimalTraj_iff.mp huniq x₀ hx₀
  obtain ⟨hxCl, huCl⟩ := hUniqAt _ _ _ hClOpt
  obtain ⟨hxO, huO⟩ := hUniqAt _ _ _ hOpt
  exact ⟨(hxCl.trans hxO.symm).symm ▸ hxTend, (huCl.trans huO.symm).symm ▸ huTend⟩

/-- Specialization of deviation convergence under `HasUniqueOptimalTraj`,
`IsStationaryOptimalPolicy`, and `HasEquilibriumConvergence`: when `↑X ⊆ feasibleInitSet fd g fa α`,
`μR` converges uniformly over `0 ≤ k' ≤ halfHorizonCeil k` on `X` to `μStar`, and the
`halfHorizonCeil k` closed-loop rollouts under `μR k 0` asymptotically track those under `μStar` on
`X`, both `policyDeviation` and `stateDeviation` converge to `0`. -/
theorem tendsto_deviations_zero_of_stationary_equilibriumConvergence
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ}
    {μStar : (Fin n → ℝ) → (Fin m → ℝ)} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    {X : Finset (Fin n → ℝ)} {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (hstat : IsStationaryOptimalPolicy fc fd g fa α μStar)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (hX : (X : Set (Fin n → ℝ)) ⊆ feasibleInitSet fd g fa α)
    (hμ : ∀ x ∈ X, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∀ k' ≤ halfHorizonCeil k, ‖μR k k' x - μStar x‖ < ε)
    (htrack : ∀ x ∈ X, Filter.Tendsto
      (fun k ↦ closedLoopState fd (μR k 0) x (halfHorizonCeil k) -
        closedLoopState fd μStar x (halfHorizonCeil k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) := by
  refine ⟨tendsto_policyDeviation_zero hμ,
    tendsto_stateDeviation_zero (S := feasibleInitSet fd g fa α) (xEq := xEq) ?_ ?_⟩
  · exact Filter.Eventually.of_forall fun k x hx ↦
      hX (griddedFeasibleSet_subset X fd g (μR k 0) (halfHorizonCeil k) hx)
  · intro x hxX hxF
    have hstar : Filter.Tendsto (fun k ↦ closedLoopState fd μStar x (halfHorizonCeil k))
        Filter.atTop (nhds xEq) :=
      (tendsto_closedLoopState_of_stationary_equilibriumConvergence huniq hstat heq hxF).1.comp
        tendsto_halfHorizonCeil_atTop
    simpa [sub_add_cancel] using (htrack x hxX).add hstar

/-- Exact-turnpike corollary: when `↑X ⊆ feasibleInitSet fd g fa α` and `μR k k' = μStar` for all
`k' ≤ halfHorizonCeil k` at sufficiently large horizons `k`, both `policyDeviation` and
`stateDeviation` converge to `0` under the standing uniqueness, stationarity, and equilibrium
convergence hypotheses alone. -/
theorem tendsto_deviations_zero_of_eventually_eq_stationary
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {α : ℝ}
    {μStar : (Fin n → ℝ) → (Fin m → ℝ)} {xEq : Fin n → ℝ} {uEq : Fin m → ℝ}
    {X : Finset (Fin n → ℝ)} {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    (huniq : HasUniqueOptimalTraj fc fd g fa α)
    (hstat : IsStationaryOptimalPolicy fc fd g fa α μStar)
    (heq : HasEquilibriumConvergence fc fd g fa α xEq uEq)
    (hX : (X : Set (Fin n → ℝ)) ⊆ feasibleInitSet fd g fa α)
    (hμ : ∀ᶠ k in Filter.atTop, ∀ k' ≤ halfHorizonCeil k, μR k k' = μStar) :
    Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) := by
  refine tendsto_deviations_zero_of_stationary_equilibriumConvergence huniq hstat heq hX
    (fun _ _ ε hε ↦ ?_) (fun _ _ ↦ ?_)
  · filter_upwards [hμ] with k hk k' hk'; rw [hk k' hk', sub_self, norm_zero]; exact hε
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμ] with k hk; rw [hk 0 (Nat.zero_le _), sub_self]

end RepairedConvergence

end DeviationConvergence

/-! ### Minimum horizon `N_M` and termination test -/

section MinHorizon
variable {n m l : ℕ}

/-- Joint UCPADP horizon-sufficiency termination predicate at positive horizon `k > 0`: the
gridded feasible set `griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)` is nonempty, every
coordinate of `policyDeviation` is strictly below `εμ`, and every coordinate of `stateDeviation` is
strictly below `εx`. -/
def PassesTerminationTest (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (k : ℕ) : Prop :=
  0 < k ∧ (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty ∧
    (∀ i, policyDeviation X fd g μR k i < εμ i) ∧
    ∀ i, stateDeviation X fd g μR k i < εx i

lemma passesTerminationTest_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (k : ℕ) :
    PassesTerminationTest X fd g μR εμ εx k =
      (0 < k ∧ (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty ∧
        (∀ i, policyDeviation X fd g μR k i < εμ i) ∧
        ∀ i, stateDeviation X fd g μR k i < εx i) := rfl

@[simp, grind =] lemma passesTerminationTest_iff {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {k : ℕ} :
    PassesTerminationTest X fd g μR εμ εx k ↔
      0 < k ∧ (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty ∧
        (∀ i, policyDeviation X fd g μR k i < εμ i) ∧
        ∀ i, stateDeviation X fd g μR k i < εx i := Iff.rfl

/-- `PassesTerminationTest` is equivalent to `0 < k`, nonemptiness of the gridded feasible set
`griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)`, and pointwise strict bounds across all
feasible grid nodes. -/
theorem passesTerminationTest_iff_pointwise {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {k : ℕ} :
    PassesTerminationTest X fd g μR εμ εx k ↔
      0 < k ∧
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty ∧
      (∀ i, ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k),
        ∀ k' ≤ halfHorizonCeil k, |μR k 0 x i - μR k k' x i| < εμ i) ∧
      (∀ i, ∀ x ∈ griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k),
        |closedLoopState fd (μR k 0) x (halfHorizonCeil k) i -
          meanClosedLoopState (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k))
            fd (μR k 0) (halfHorizonCeil k) i| < εx i) := by
  rw [passesTerminationTest_iff]
  refine and_congr_right' ?_
  by_cases hne : (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty
  · simp only [hne, true_and]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
    · rw [policyDeviation_apply_of_nonempty hne i, Finset.sup'_lt_iff]
      refine ⟨fun h x hx k' hk' ↦ h (x, k')
        (Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr ⟨Nat.zero_le k', hk'⟩⟩), ?_⟩
      rintro h ⟨x, k'⟩ hp; rw [Finset.mem_product, Finset.mem_Icc] at hp; exact h x hp.1 k' hp.2.2
    · rw [stateDeviation_apply_of_nonempty hne i, Finset.sup'_lt_iff]
  · simp [hne]

/-- Minimum horizon `N_M`: the least positive horizon `k` satisfying `PassesTerminationTest`. -/
noncomputable def minHorizon (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (εμ : Fin m → ℝ) (εx : Fin n → ℝ) : ℕ :=
  sInf { k : ℕ | PassesTerminationTest X fd g μR εμ εx k }

lemma minHorizon_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (εμ : Fin m → ℝ) (εx : Fin n → ℝ) :
    minHorizon X fd g μR εμ εx = sInf { k : ℕ | PassesTerminationTest X fd g μR εμ εx k } := rfl

/-- Whenever at least one horizon passes the termination test, `minHorizon` itself passes the
termination test. -/
theorem minHorizon_spec {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k) :
    PassesTerminationTest X fd g μR εμ εx (minHorizon X fd g μR εμ εx) :=
  Nat.sInf_mem (s := { k : ℕ | PassesTerminationTest X fd g μR εμ εx k }) hex

/-- Whenever at least one horizon passes the termination test, `0 < minHorizon`. -/
theorem minHorizon_pos {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k) :
    0 < minHorizon X fd g μR εμ εx :=
  (minHorizon_spec hex).1

/-- Minimality of `minHorizon`: every passing horizon `k` satisfies
`minHorizon X fd g μR εμ εx ≤ k`. -/
theorem minHorizon_le {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {k : ℕ}
    (hk : PassesTerminationTest X fd g μR εμ εx k) :
    minHorizon X fd g μR εμ εx ≤ k :=
  Nat.sInf_le hk

/-- Every horizon strictly smaller than `minHorizon` fails `PassesTerminationTest`. -/
theorem not_passesTerminationTest_of_lt_minHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {k : ℕ}
    (hk : k < minHorizon X fd g μR εμ εx) :
    ¬ PassesTerminationTest X fd g μR εμ εx k :=
  fun hpass ↦ hk.not_ge (minHorizon_le hpass)

/-- If the gridded feasible set is eventually nonempty, `policyDeviation X fd g μR → 0`, and
`stateDeviation X fd g μR → 0` as `k → ∞`, then for any strictly positive tolerances `εμ > 0` and
`εx > 0` there exists a finite horizon `k` passing `PassesTerminationTest`. -/
theorem exists_passesTerminationTest_of_tendsto_zero {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hne : ∀ᶠ k in Filter.atTop,
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    (hμ : Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0))
    (hεμ : ∀ i, 0 < εμ i) (hεx : ∀ i, 0 < εx i) :
    ∃ k, PassesTerminationTest X fd g μR εμ εx k := by
  have hevμ : ∀ᶠ k in Filter.atTop, ∀ i, policyDeviation X fd g μR k i < εμ i :=
    Filter.eventually_all.mpr fun i ↦
      (tendsto_order.mp (((continuous_apply i).tendsto 0).comp hμ)).2 (εμ i) (hεμ i)
  have hevx : ∀ᶠ k in Filter.atTop, ∀ i, stateDeviation X fd g μR k i < εx i :=
    Filter.eventually_all.mpr fun i ↦
      (tendsto_order.mp (((continuous_apply i).tendsto 0).comp hx)).2 (εx i) (hεx i)
  have hall : ∀ᶠ k in Filter.atTop, PassesTerminationTest X fd g μR εμ εx k := by
    filter_upwards [Filter.eventually_gt_atTop 0, hne, hevμ, hevx] with k hk hneK h1 h2
    exact ⟨hk, hneK, h1, h2⟩
  exact hall.exists

end MinHorizon

end Papers.arxiv_2104_11093
