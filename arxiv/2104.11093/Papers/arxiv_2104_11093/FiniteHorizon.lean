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


/-!
# Finite-Horizon Relaxed Problem and Bellman Backward Recursion

This module formalizes the finite-horizon `N`-step relaxed optimal control problem of Lock and
McKelvey
(`arXiv:2104.11093v1`, Section III.C) on `Fin n → ℝ`, `Fin m → ℝ`, and `Fin l → ℝ`, together with
backward Bellman dynamic-programming verification and horizon-resumption identities used by the
UCPADP method in Section IV.

## Main declarations

- **Finite-horizon `N`-step relaxed problem**: `IsFiniteRelaxedFeasible`,
  `isFiniteRelaxedFeasible_stateRollout_iff`, `isFiniteRelaxedFeasible_of_mem_trajSetS`,
  `finiteRelaxedFeasibleSet`, `finiteRelaxedCost`, `IsFiniteRelaxedOptimal`,
  `IsFiniteRelaxedOptimal.cost_eq`, `IsFiniteHorizonOptimalPolicySeq`.
- **Backward Bellman verification & horizon resumption**: `IsBellmanStepOn`,
  `IsBellmanBackStep`, `bellman_verification_on_seq`, `bellman_verification_invariant`,
  `bellman_verification`, `bellmanCostIter`, `bellmanCostIter_add`,
  `bellman_resumption_invariant`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`):
- `\label{eq:finite-horz-prob-def}`, Section IV
  backward-calculation resumption (line 530) and `\label{alg:ucpadp}`:
  `IsFiniteRelaxedFeasible`, `finiteRelaxedCost`, `IsFiniteRelaxedOptimal`,
  `IsFiniteHorizonOptimalPolicySeq`, `IsBellmanStepOn`, `IsBellmanBackStep`,
  `bellman_verification_on_seq`, `bellman_verification_invariant`, `bellman_verification`,
  `bellmanCostIter`, `bellmanCostIter_add`, `bellman_resumption_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### Finite-horizon `N`-step relaxed problem and Bellman backward recursion -/

section FiniteRelaxedProblem
variable {n m l : ℕ}

/-- Finite-horizon `N`-step feasibility of `(x, u)` from initial state `x₀` under dynamics `fd` and
pointwise inequality constraints `g`, requiring `x 0 = x₀`, `g (x k) (u k) ≤ 0` for `k < N`, and
`x (k + 1) = fd (x k) (u k)` for `k + 1 < N`. -/
def IsFiniteRelaxedFeasible (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) (x₀ : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧ (∀ k < N, g (x k) (u k) ≤ 0) ∧ ∀ k, k + 1 < N → x (k + 1) = fd (x k) (u k)

lemma isFiniteRelaxedFeasible_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) (x₀ : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    IsFiniteRelaxedFeasible fd g N x₀ x u =
      (x 0 = x₀ ∧ (∀ k < N, g (x k) (u k) ≤ 0) ∧
        ∀ k, k + 1 < N → x (k + 1) = fd (x k) (u k)) := rfl

@[simp, grind =] lemma isFiniteRelaxedFeasible_iff
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {N : ℕ} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} :
    IsFiniteRelaxedFeasible fd g N x₀ x u ↔
      x 0 = x₀ ∧ (∀ k < N, g (x k) (u k) ≤ 0) ∧
        ∀ k, k + 1 < N → x (k + 1) = fd (x k) (u k) := Iff.rfl

/-- Along `Dynamics.stateRollout (fun _ ↦ fd) x₀ u`, `N`-step feasibility holds iff
`g (Dynamics.stateRollout (fun _ ↦ fd) x₀ u k) (u k) ≤ 0` for all `k < N`. -/
theorem isFiniteRelaxedFeasible_stateRollout_iff
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) :
    IsFiniteRelaxedFeasible fd g N x₀ (Dynamics.stateRollout (fun _ ↦ fd) x₀ u) u ↔
      ∀ k < N, g (Dynamics.stateRollout (fun _ ↦ fd) x₀ u k) (u k) ≤ 0 :=
  ⟨fun h ↦ h.2.1, fun hg ↦ ⟨Dynamics.stateRollout_zero _ _ _, hg,
    fun k _ ↦ Dynamics.stateRollout_succ _ _ _ k⟩⟩

/-- Any `N`-step feasible trajectory `(x, u)` agrees with `Dynamics.stateRollout (fun _ ↦ fd) x₀ u`
at every sample `k < N`. -/
theorem IsFiniteRelaxedFeasible.eq_stateRollout_of_lt
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {N : ℕ} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (h : IsFiniteRelaxedFeasible fd g N x₀ x u) {k : ℕ} (hk : k < N) :
    x k = Dynamics.stateRollout (fun _ ↦ fd) x₀ u k :=
  Dynamics.eq_stateRollout_of_lt (T := N - 1) h.1 (fun t ht ↦ h.2.2 t (by omega)) (by omega)

/-- Restricting any infinite-horizon trajectory `(x, u) ∈ trajSetS fd g` with `x 0 = x₀` to
horizon `N` yields an `N`-step relaxed feasible trajectory. -/
theorem isFiniteRelaxedFeasible_of_mem_trajSetS
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {x₀ : Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} (hx₀ : x 0 = x₀) (hS : (x, u) ∈ trajSetS fd g)
    (N : ℕ) : IsFiniteRelaxedFeasible fd g N x₀ x u := by
  rw [mem_trajSetS_iff, isDynamicsTrajectory_iff] at hS
  exact ⟨hx₀, fun k _ ↦ hS.1 k, fun k _ ↦ hS.2 k⟩

/-- Prefix congruence for `IsFiniteRelaxedFeasible` over samples `k < N`. -/
theorem IsFiniteRelaxedFeasible.congr {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {N : ℕ} {x₀ : Fin n → ℝ}
    {x₁ x₂ : ℕ → Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ}
    (h : IsFiniteRelaxedFeasible fd g N x₀ x₁ u₁) (hx₀ : x₂ 0 = x₀)
    (hx : ∀ k < N, x₁ k = x₂ k) (hu : ∀ k < N, u₁ k = u₂ k) :
    IsFiniteRelaxedFeasible fd g N x₀ x₂ u₂ :=
  ⟨hx₀, fun k hk ↦ hx k hk ▸ hu k hk ▸ h.2.1 k hk,
    fun k hk ↦ by rw [← hx (k + 1) hk, ← hx k (by omega), ← hu k (by omega)]; exact h.2.2 k hk⟩

/-- Set of initial states `x₀` admitting at least one `N`-step relaxed feasible trajectory. -/
def finiteRelaxedFeasibleSet (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) : Set (Fin n → ℝ) :=
  { x₀ | ∃ x u, IsFiniteRelaxedFeasible fd g N x₀ x u }

lemma finiteRelaxedFeasibleSet_def (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) :
    finiteRelaxedFeasibleSet fd g N = { x₀ | ∃ x u, IsFiniteRelaxedFeasible fd g N x₀ x u } := rfl

@[simp, grind =] lemma mem_finiteRelaxedFeasibleSet_iff
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {N : ℕ} {x₀ : Fin n → ℝ} :
    x₀ ∈ finiteRelaxedFeasibleSet fd g N ↔ ∃ x u, IsFiniteRelaxedFeasible fd g N x₀ x u := Iff.rfl

@[simp] theorem finiteRelaxedFeasibleSet_zero (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) :
    finiteRelaxedFeasibleSet fd g 0 = Set.univ :=
  Set.eq_univ_of_forall fun x₀ ↦ ⟨fun _ ↦ x₀, fun _ ↦ 0, rfl, by simp, by simp⟩

/-- One-step backward recurrence for `finiteRelaxedFeasibleSet`. -/
theorem mem_finiteRelaxedFeasibleSet_succ_iff (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (N : ℕ) (x₀ : Fin n → ℝ) :
    x₀ ∈ finiteRelaxedFeasibleSet fd g (N + 1) ↔
      ∃ u₀, g x₀ u₀ ≤ 0 ∧ fd x₀ u₀ ∈ finiteRelaxedFeasibleSet fd g N := by
  refine ⟨fun ⟨x, u, hx₀, hg, hfd⟩ ↦ ⟨u 0, hx₀ ▸ hg 0 (Nat.zero_lt_succ N), ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact ⟨fun k ↦ x (k + 1), fun k ↦ u (k + 1),
        (hfd 0 (Nat.succ_lt_succ hN)).trans (congrArg (fun z ↦ fd z (u 0)) hx₀),
        fun k hk ↦ hg (k + 1) (Nat.succ_lt_succ hk), fun k hk ↦ hfd (k + 1) (Nat.succ_lt_succ hk)⟩
  · rintro ⟨u₀, hg₀, x', u', hx'₀, hg', hfd'⟩
    refine ⟨fun k ↦ Nat.casesOn k x₀ x', fun k ↦ Nat.casesOn k u₀ u', rfl, ?_, ?_⟩
    · intro k hk; cases k with | zero => exact hg₀ | succ k => exact hg' k (by omega)
    · intro k hk; cases k with | zero => exact hx'₀ | succ k => exact hfd' k (by omega)

/-- Finite-horizon `N`-step undiscounted relaxed cost
`(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (fc (x k) (u k) + lam * fa (x k) (u k))`. -/
noncomputable def finiteRelaxedCost (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) : ℝ :=
  finiteAvg (relaxedStageCost fc fa lam) x u N

lemma finiteRelaxedCost_def (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ) :
    finiteRelaxedCost fc fa lam =
      fun x u N ↦ finiteAvg (relaxedStageCost fc fa lam) x u N := rfl

@[simp, grind =] lemma finiteRelaxedCost_apply (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    finiteRelaxedCost fc fa lam x u N = finiteAvg (relaxedStageCost fc fa lam) x u N := rfl

/-- Prefix congruence for `finiteRelaxedCost` over samples `k < N`. -/
theorem finiteRelaxedCost_congr (fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (lam : ℝ)
    {x₁ x₂ : ℕ → Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ} {N : ℕ}
    (hx : ∀ k < N, x₁ k = x₂ k) (hu : ∀ k < N, u₁ k = u₂ k) :
    finiteRelaxedCost fc fa lam x₁ u₁ N = finiteRelaxedCost fc fa lam x₂ u₂ N := by
  rw [finiteRelaxedCost_apply, finiteRelaxedCost_apply, finiteAvg_def, finiteAvg_def]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hx k (Finset.mem_range.mp hk), hu k (Finset.mem_range.mp hk)]

/-- Optimality of `(xStar, uStar)` with optimal average cost `JRStarN` for the `N`-horizon relaxed
problem starting from `x₀`. -/
def IsFiniteRelaxedOptimal (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (N : ℕ) (x₀ : Fin n → ℝ) (xStar : ℕ → Fin n → ℝ) (uStar : ℕ → Fin m → ℝ)
    (JRStarN : ℝ) : Prop :=
  IsFiniteRelaxedFeasible fd g N x₀ xStar uStar ∧
    finiteRelaxedCost fc fa lam xStar uStar N = JRStarN ∧
    ∀ x u, IsFiniteRelaxedFeasible fd g N x₀ x u → JRStarN ≤ finiteRelaxedCost fc fa lam x u N

lemma isFiniteRelaxedOptimal_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (N : ℕ) (x₀ : Fin n → ℝ) (xStar : ℕ → Fin n → ℝ) (uStar : ℕ → Fin m → ℝ)
    (JRStarN : ℝ) :
    IsFiniteRelaxedOptimal fc fd g fa lam N x₀ xStar uStar JRStarN =
      (IsFiniteRelaxedFeasible fd g N x₀ xStar uStar ∧
        finiteRelaxedCost fc fa lam xStar uStar N = JRStarN ∧
        ∀ x u, IsFiniteRelaxedFeasible fd g N x₀ x u →
          JRStarN ≤ finiteRelaxedCost fc fa lam x u N) := rfl

lemma isFiniteRelaxedOptimal_iff {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam : ℝ} {N : ℕ} {x₀ : Fin n → ℝ}
    {xStar : ℕ → Fin n → ℝ} {uStar : ℕ → Fin m → ℝ} {JRStarN : ℝ} :
    IsFiniteRelaxedOptimal fc fd g fa lam N x₀ xStar uStar JRStarN ↔
      IsFiniteRelaxedFeasible fd g N x₀ xStar uStar ∧
        finiteRelaxedCost fc fa lam xStar uStar N = JRStarN ∧
        ∀ x u, IsFiniteRelaxedFeasible fd g N x₀ x u →
          JRStarN ≤ finiteRelaxedCost fc fa lam x u N := Iff.rfl

/-- Uniqueness of the optimal `N`-horizon relaxed cost from a given initial state `x₀`. -/
theorem IsFiniteRelaxedOptimal.cost_eq {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam : ℝ} {N : ℕ} {x₀ : Fin n → ℝ}
    {x₁ x₂ : ℕ → Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ} {J₁ J₂ : ℝ}
    (h₁ : IsFiniteRelaxedOptimal fc fd g fa lam N x₀ x₁ u₁ J₁)
    (h₂ : IsFiniteRelaxedOptimal fc fd g fa lam N x₀ x₂ u₂ J₂) : J₁ = J₂ :=
  le_antisymm (h₂.2.1 ▸ h₁.2.2 x₂ u₂ h₂.1) (h₁.2.1 ▸ h₂.2.2 x₁ u₁ h₁.1)

/-- Predicate asserting that `μSeq` is an `N`-horizon relaxed optimal feedback policy sequence over
initial states in `S`. -/
def IsFiniteHorizonOptimalPolicySeq (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (N : ℕ) (S : Set (Fin n → ℝ))
    (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ x₀ ∈ S, ∃ JRStarN,
    IsFiniteRelaxedOptimal fc fd g fa lam N x₀ (policySeqState fd μSeq x₀)
      (fun k ↦ μSeq k (policySeqState fd μSeq x₀ k)) JRStarN

lemma isFiniteHorizonOptimalPolicySeq_def (fc : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)) (fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (lam : ℝ) (N : ℕ) (S : Set (Fin n → ℝ)) (μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) :
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S μSeq =
      (∀ x₀ ∈ S, ∃ JRStarN,
        IsFiniteRelaxedOptimal fc fd g fa lam N x₀ (policySeqState fd μSeq x₀)
          (fun k ↦ μSeq k (policySeqState fd μSeq x₀ k)) JRStarN) := rfl

lemma isFiniteHorizonOptimalPolicySeq_iff {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam : ℝ} {N : ℕ} {S : Set (Fin n → ℝ)}
    {μSeq : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} :
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S μSeq ↔
      ∀ x₀ ∈ S, ∃ JRStarN,
        IsFiniteRelaxedOptimal fc fd g fa lam N x₀ (policySeqState fd μSeq x₀)
          (fun k ↦ μSeq k (policySeqState fd μSeq x₀ k)) JRStarN := Iff.rfl

/-- Causal congruence of `IsFiniteHorizonOptimalPolicySeq` on `0 ≤ k < N`. -/
theorem isFiniteHorizonOptimalPolicySeq_congr {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)} {lam : ℝ} {N : ℕ} {S : Set (Fin n → ℝ)}
    {μSeq₁ μSeq₂ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} (hμ : ∀ k < N, μSeq₁ k = μSeq₂ k) :
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S μSeq₁ ↔
      IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S μSeq₂ := by
  suffices himp : ∀ {a b : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}, (∀ k < N, a k = b k) →
      IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S a →
      IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N S b from
    ⟨himp hμ, himp fun k hk ↦ (hμ k hk).symm⟩
  intro a b hab ha x₀ hx₀
  obtain ⟨J, hfeas, hcost, hmin⟩ := ha x₀ hx₀
  have hx : ∀ k < N, policySeqState fd a x₀ k = policySeqState fd b x₀ k := fun k hk ↦
    policySeqState_congr fun t ht ↦ hab t (lt_trans ht hk)
  have hu : ∀ k < N, a k (policySeqState fd a x₀ k) = b k (policySeqState fd b x₀ k) :=
    fun k hk ↦ by rw [hab k hk, hx k hk]
  exact ⟨J, hfeas.congr (policySeqState_zero fd b x₀) hx hu,
    (finiteRelaxedCost_congr fc fa lam hx hu).symm.trans hcost, hmin⟩

/-- One-step backward Bellman optimality relation on state domains `D` and `DNext`: for every
`x ∈ D`, `μ x` is constraint-feasible, maps `x` into `DNext`, achieves cumulative cost
`CCurr x = fcR x (μ x) + CNext (fd x (μ x))`, and minimizes `fcR x u + CNext (fd x u)` over all
controls `u` with `g x u ≤ 0` and `fd x u ∈ DNext`. -/
def IsBellmanStepOn (D DNext : Set (Fin n → ℝ)) (fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (CNext : (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (CCurr : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ D, g x (μ x) ≤ 0 ∧ fd x (μ x) ∈ DNext ∧ CCurr x = fcR x (μ x) + CNext (fd x (μ x)) ∧
    ∀ u, g x u ≤ 0 → fd x u ∈ DNext → CCurr x ≤ fcR x u + CNext (fd x u)

lemma isBellmanStepOn_def (D DNext : Set (Fin n → ℝ)) (fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (CNext : (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (CCurr : (Fin n → ℝ) → ℝ) :
    IsBellmanStepOn D DNext fcR fd g CNext μ CCurr =
      (∀ x ∈ D, g x (μ x) ≤ 0 ∧ fd x (μ x) ∈ DNext ∧
        CCurr x = fcR x (μ x) + CNext (fd x (μ x)) ∧
        ∀ u, g x u ≤ 0 → fd x u ∈ DNext → CCurr x ≤ fcR x u + CNext (fd x u)) := rfl

/-- Global one-step backward Bellman optimality relation across all states `x : Fin n → ℝ`. -/
def IsBellmanBackStep (fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (CNext : (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (CCurr : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x, g x (μ x) ≤ 0 ∧ CCurr x = fcR x (μ x) + CNext (fd x (μ x)) ∧
    ∀ u, g x u ≤ 0 → CCurr x ≤ fcR x u + CNext (fd x u)

lemma isBellmanBackStep_def (fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (CNext : (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (CCurr : (Fin n → ℝ) → ℝ) :
    IsBellmanBackStep fcR fd g CNext μ CCurr =
      (∀ x, g x (μ x) ≤ 0 ∧ CCurr x = fcR x (μ x) + CNext (fd x (μ x)) ∧
        ∀ u, g x u ≤ 0 → CCurr x ≤ fcR x u + CNext (fd x u)) := rfl

@[simp] theorem isBellmanBackStep_iff_isBellmanStepOn_univ (fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (CNext : (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → (Fin m → ℝ)) (CCurr : (Fin n → ℝ) → ℝ) :
    IsBellmanBackStep fcR fd g CNext μ CCurr ↔
      IsBellmanStepOn Set.univ Set.univ fcR fd g CNext μ CCurr := by
  simp [IsBellmanBackStep, IsBellmanStepOn]

private lemma bellman_sum_rollout_eq {fcR : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : ℕ → Set (Fin n → ℝ)} {C : ℕ → (Fin n → ℝ) → ℝ} {μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    (hC0 : ∀ x ∈ D 0, C 0 x = 0)
    (hstep : ∀ t, IsBellmanStepOn (D (t + 1)) (D t) fcR fd g (C t) (μ (t + 1)) (C (t + 1))) :
    ∀ (N : ℕ) (x₀ : Fin n → ℝ), x₀ ∈ D N →
      IsFiniteRelaxedFeasible fd g N x₀ (policySeqState fd (fun k ↦ μ (N - k)) x₀)
        (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k)) ∧
      C N x₀ = ∑ k ∈ Finset.range N, fcR (policySeqState fd (fun k ↦ μ (N - k)) x₀ k)
        (μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
  | 0, x₀, hx₀ => ⟨⟨rfl, by simp, by simp⟩, by simp [hC0 x₀ hx₀]⟩
  | N + 1, x₀, hx₀ => by
    obtain ⟨hg₀, hfd₀, hCeq, -⟩ := hstep N x₀ hx₀
    let x₁ := fd x₀ (μ (N + 1) x₀)
    obtain ⟨hfeas₁, hsum₁⟩ := bellman_sum_rollout_eq hC0 hstep N x₁ hfd₀
    have hshift : ∀ k, policySeqState fd (fun t ↦ μ (N + 1 - t)) x₀ (k + 1) =
        policySeqState fd (fun t ↦ μ (N - t)) x₁ k := fun k ↦ by
      have hadd := policySeqState_add fd (fun t ↦ μ (N + 1 - t)) x₀ 1 k
      rw [Nat.add_comm 1 k] at hadd; rw [hadd, show policySeqState fd _ x₀ 1 = x₁ by simp [x₁]]
      exact policySeqState_congr fun t _ ↦ by simp [Nat.add_comm 1 t]
    refine ⟨⟨rfl, fun k hk ↦ ?_, fun k _ ↦ rfl⟩, ?_⟩
    · cases k with
      | zero => simpa using hg₀
      | succ k =>
        have hk' := hfeas₁.2.1 k (Nat.lt_of_succ_lt_succ hk)
        dsimp only
        rwa [hshift k, Nat.succ_sub_succ_eq_sub]
    · rw [Finset.sum_range_succ', policySeqState_zero, Nat.sub_zero, hCeq, hsum₁, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hshift k, Nat.succ_sub_succ_eq_sub]

private lemma bellman_verification_core {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : ℕ → Set (Fin n → ℝ)} {C : ℕ → (Fin n → ℝ) → ℝ}
    {μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N : ℕ}
    (hfwd : ∀ t < N, ∀ x₀ ∈ D (t + 1), ∀ x u,
      IsFiniteRelaxedFeasible fd g (t + 1) x₀ x u → fd x₀ (u 0) ∈ D t)
    (hC0 : ∀ x ∈ D 0, C 0 x = 0)
    (hstep : ∀ t < N, IsBellmanStepOn (D (t + 1)) (D t)
      (relaxedStageCost fc fa lam) fd g (C t) (μ (t + 1)) (C (t + 1))) :
    (∀ x₀ ∈ D N, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (fun k ↦ μ (N - k)) x₀)
      (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀)) ∧
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N (D N) (fun k ↦ μ (N - k)) := by
  let D' : ℕ → Set (Fin n → ℝ) := fun t ↦ if t ≤ N then D t else ∅
  have hstep' : ∀ t, IsBellmanStepOn (D' (t + 1)) (D' t)
      (relaxedStageCost fc fa lam) fd g (C t) (μ (t + 1)) (C (t + 1)) := fun t ↦ by
    by_cases ht : t < N
    · simp only [D', show t + 1 ≤ N by omega, ht.le, ↓reduceIte]
      exact hstep t ht
    · simp only [D', show ¬ t + 1 ≤ N by omega, ↓reduceIte]
      exact fun _ hx ↦ False.elim hx
  have hC0' : ∀ x ∈ D' 0, C 0 x = 0 := fun x hx ↦ hC0 x (by simpa [D'] using hx)
  have hlow : ∀ M ≤ N, ∀ x₀ ∈ D M, ∀ x u, IsFiniteRelaxedFeasible fd g M x₀ x u →
      C M x₀ ≤ ∑ k ∈ Finset.range M, relaxedStageCost fc fa lam (x k) (u k) := by
    intro M; induction M with
    | zero => intro _ x₀ hx₀ _ _ _; simp [hC0 x₀ hx₀]
    | succ M ih =>
      intro hMN x₀ hx₀ x u hfeas
      have hfd_mem : fd x₀ (u 0) ∈ D M := hfwd M (by omega) x₀ hx₀ x u hfeas
      have hle0 := (hstep M (by omega) x₀ hx₀).2.2.2 (u 0)
        (hfeas.1 ▸ hfeas.2.1 0 (Nat.zero_lt_succ M)) hfd_mem
      rw [Finset.sum_range_succ', hfeas.1]
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simpa [hC0 _ hfd_mem] using hle0
      · have htail : IsFiniteRelaxedFeasible fd g M (fd x₀ (u 0))
            (fun k ↦ x (k + 1)) (fun k ↦ u (k + 1)) :=
          ⟨(hfeas.2.2 0 (Nat.succ_lt_succ hMpos)).trans (congrArg (fun z ↦ fd z (u 0)) hfeas.1),
            fun k hk ↦ hfeas.2.1 (k + 1) (Nat.succ_lt_succ hk),
            fun k hk ↦ hfeas.2.2 (k + 1) (Nat.succ_lt_succ hk)⟩
        linarith [ih (by omega) (fd x₀ (u 0)) hfd_mem _ _ htail]
  have hopt : ∀ x₀ ∈ D N, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (fun k ↦ μ (N - k)) x₀)
      (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀) := fun x₀ hx₀ ↦ by
    obtain ⟨hfeasStar, hsumStar⟩ := bellman_sum_rollout_eq hC0' hstep' N x₀ (by simp [D', hx₀])
    refine ⟨hfeasStar, by rw [finiteRelaxedCost_apply, finiteAvg_def, hsumStar], fun x u hfeas ↦ ?_⟩
    rw [finiteRelaxedCost_apply, finiteAvg_def]
    exact mul_le_mul_of_nonneg_left (hlow N le_rfl x₀ hx₀ x u hfeas)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact ⟨hopt, fun x₀ hx₀ ↦ ⟨(N : ℝ)⁻¹ * C N x₀, hopt x₀ hx₀⟩⟩

/-- Backward Bellman verification along a horizon-indexed domain sequence `D : ℕ → Set (Fin n → ℝ)`
containing `finiteRelaxedFeasibleSet fd g t` at each remaining horizon `t < N`: if `C 0 = 0` on
`D 0` and `(μ (t + 1), C (t + 1))` satisfies `IsBellmanStepOn (D (t + 1)) (D t)` from `C t` for all
`t < N`, then `(N : ℝ)⁻¹ * C N x₀` is the optimal `N`-horizon relaxed cost for every `x₀ ∈ D N`,
achieved by the reverse-indexed policy sequence `k ↦ μ (N - k)`. -/
theorem bellman_verification_on_seq {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : ℕ → Set (Fin n → ℝ)} {C : ℕ → (Fin n → ℝ) → ℝ}
    {μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N : ℕ}
    (hD : ∀ t < N, finiteRelaxedFeasibleSet fd g t ⊆ D t)
    (hC0 : ∀ x ∈ D 0, C 0 x = 0)
    (hstep : ∀ t < N, IsBellmanStepOn (D (t + 1)) (D t)
      (relaxedStageCost fc fa lam) fd g (C t) (μ (t + 1)) (C (t + 1))) :
    (∀ x₀ ∈ D N, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (fun k ↦ μ (N - k)) x₀)
      (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀)) ∧
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N (D N) (fun k ↦ μ (N - k)) := by
  refine bellman_verification_core (fun t ht x₀ _ x u hfeas ↦ hD t ht ?_) hC0 hstep
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  · exact ⟨fun k ↦ x (k + 1), fun k ↦ u (k + 1),
      (hfeas.2.2 0 (Nat.succ_lt_succ htpos)).trans (congrArg (fun z ↦ fd z (u 0)) hfeas.1),
      fun k hk ↦ hfeas.2.1 (k + 1) (Nat.succ_lt_succ hk),
      fun k hk ↦ hfeas.2.2 (k + 1) (Nat.succ_lt_succ hk)⟩

/-- Backward Bellman verification over a forward-invariant domain `D : Set (Fin n → ℝ)`: if every
`g`-admissible control from `D` stays in `D`, `C 0 = 0` on `D`, and `(μ (t + 1), C (t + 1))`
satisfies `IsBellmanStepOn D D` for all `t < N`, then `(N : ℝ)⁻¹ * C N x₀` is the exact
`N`-horizon optimal relaxed cost on `D` and `k ↦ μ (N - k)` is `N`-horizon optimal on `D`. -/
theorem bellman_verification_invariant {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : Set (Fin n → ℝ)} {C : ℕ → (Fin n → ℝ) → ℝ}
    {μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N : ℕ}
    (hinv : ∀ x ∈ D, ∀ u, g x u ≤ 0 → fd x u ∈ D)
    (hC0 : ∀ x ∈ D, C 0 x = 0)
    (hstep : ∀ t < N, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C t) (μ (t + 1)) (C (t + 1))) :
    (∀ x₀ ∈ D, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (fun k ↦ μ (N - k)) x₀)
      (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀)) ∧
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N D (fun k ↦ μ (N - k)) := by
  exact bellman_verification_core (D := fun _ ↦ D)
    (fun t _ x₀ hx₀ _ u hfeas ↦ hinv x₀ hx₀ (u 0) (hfeas.1 ▸ hfeas.2.1 0 (Nat.zero_lt_succ t)))
    hC0 hstep

/-- Global backward Bellman verification across `Set.univ`: if `C 0 = 0` and
`(μ (t + 1), C (t + 1))` satisfies `IsBellmanBackStep` for all `t < N`, then `(N : ℝ)⁻¹ * C N x₀`
is the global `N`-horizon optimal relaxed cost and `k ↦ μ (N - k)` is an `N`-horizon optimal
policy sequence on `Set.univ`. -/
theorem bellman_verification {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {C : ℕ → (Fin n → ℝ) → ℝ} {μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N : ℕ}
    (hC0 : C 0 = 0)
    (hstep : ∀ t < N, IsBellmanBackStep (relaxedStageCost fc fa lam) fd g
      (C t) (μ (t + 1)) (C (t + 1))) :
    (∀ x₀, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (fun k ↦ μ (N - k)) x₀)
      (fun k ↦ μ (N - k) (policySeqState fd (fun k ↦ μ (N - k)) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀)) ∧
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N Set.univ (fun k ↦ μ (N - k)) := by
  have h := bellman_verification_invariant (D := Set.univ) (fun _ _ _ _ ↦ trivial)
    (fun x _ ↦ by simp [hC0])
    (fun t ht ↦ (isBellmanBackStep_iff_isBellmanStepOn_univ _ _ _ _ _ _).mp (hstep t ht))
  exact ⟨fun x₀ ↦ h.1 x₀ trivial, h.2⟩

/-- Iterated cumulative cost-to-go produced by applying a one-step backward dynamic-programming
operator `dpBack` `t` times starting from `CInit`. -/
def bellmanCostIter
    (dpBack : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → (Fin m → ℝ)) × ((Fin n → ℝ) → ℝ))
    (CInit : (Fin n → ℝ) → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0 => CInit
  | t + 1 => (dpBack (bellmanCostIter dpBack CInit t)).2

lemma bellmanCostIter_def
    (dpBack : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → (Fin m → ℝ)) × ((Fin n → ℝ) → ℝ))
    (CInit : (Fin n → ℝ) → ℝ) :
    bellmanCostIter dpBack CInit = Nat.rec CInit (fun _ C ↦ (dpBack C).2) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [bellmanCostIter, ih]

@[simp, grind =] lemma bellmanCostIter_zero
    (dpBack : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → (Fin m → ℝ)) × ((Fin n → ℝ) → ℝ))
    (CInit : (Fin n → ℝ) → ℝ) : bellmanCostIter dpBack CInit 0 = CInit := rfl

@[simp, grind =] lemma bellmanCostIter_succ
    (dpBack : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → (Fin m → ℝ)) × ((Fin n → ℝ) → ℝ))
    (CInit : (Fin n → ℝ) → ℝ) (t : ℕ) :
    bellmanCostIter dpBack CInit (t + 1) = (dpBack (bellmanCostIter dpBack CInit t)).2 := rfl

/-- Horizon-independence / resumption identity for backward dynamic programming: performing `N`
backward steps from `CInit` and resuming for `M` additional backward steps from
`bellmanCostIter dpBack CInit N` equals performing `N + M` backward steps from `CInit`. -/
theorem bellmanCostIter_add
    (dpBack : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → (Fin m → ℝ)) × ((Fin n → ℝ) → ℝ))
    (CInit : (Fin n → ℝ) → ℝ) (N M : ℕ) :
    bellmanCostIter dpBack CInit (N + M) =
      bellmanCostIter dpBack (bellmanCostIter dpBack CInit N) M := by
  induction M with
  | zero => rfl
  | succ M ih => rw [← Nat.add_assoc, bellmanCostIter_succ, bellmanCostIter_succ, ih]

/-- Relational horizon-resumption theorem for `IsBellmanStepOn`: splicing `N` backward Bellman steps
from `C₁ 0 = 0` on `D` with `M` additional backward Bellman steps resumed from `C₂ 0 = C₁ N` yields
an exact `(N + M)`-step backward Bellman sequence solving the `(N + M)`-horizon relaxed problem. -/
theorem bellman_resumption_invariant {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : Set (Fin n → ℝ)} {C₁ C₂ : ℕ → (Fin n → ℝ) → ℝ}
    {μ₁ μ₂ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N M : ℕ}
    (hinv : ∀ x ∈ D, ∀ u, g x u ≤ 0 → fd x u ∈ D)
    (hC0 : ∀ x ∈ D, C₁ 0 x = 0) (hresume : ∀ x ∈ D, C₂ 0 x = C₁ N x)
    (hstep₁ : ∀ t < N, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C₁ t) (μ₁ (t + 1)) (C₁ (t + 1)))
    (hstep₂ : ∀ t < M, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C₂ t) (μ₂ (t + 1)) (C₂ (t + 1))) :
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam (N + M) D
      (fun k ↦ if N + M - k ≤ N then μ₁ (N + M - k) else μ₂ (N + M - k - N)) ∧
    ∀ x₀ ∈ D, IsFiniteRelaxedOptimal fc fd g fa lam (N + M) x₀
      (policySeqState fd (fun k ↦ if N + M - k ≤ N then μ₁ (N + M - k)
        else μ₂ (N + M - k - N)) x₀)
      (fun k ↦ (if N + M - k ≤ N then μ₁ (N + M - k) else μ₂ (N + M - k - N))
        (policySeqState fd (fun j ↦ if N + M - j ≤ N then μ₁ (N + M - j)
          else μ₂ (N + M - j - N)) x₀ k))
      (((N + M : ℕ) : ℝ)⁻¹ * (if M = 0 then C₁ N x₀ else C₂ M x₀)) := by
  let C : ℕ → (Fin n → ℝ) → ℝ := fun t ↦ if t ≤ N then C₁ t else C₂ (t - N)
  let μ : ℕ → (Fin n → ℝ) → (Fin m → ℝ) := fun t ↦ if t ≤ N then μ₁ t else μ₂ (t - N)
  have hstep : ∀ t < N + M, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C t) (μ (t + 1)) (C (t + 1)) := fun t ht ↦ by
    by_cases htN : t < N
    · simp only [C, μ, show t + 1 ≤ N by omega, htN.le, ↓reduceIte]
      exact hstep₁ t htN
    · have hNle : N ≤ t := Nat.le_of_not_lt htN
      have hCt : ∀ z ∈ D, C t z = C₂ (t - N) z := fun z hz ↦ by
        rcases eq_or_lt_of_le hNle with rfl | hgt
        · simp [C, hresume z hz]
        · simp [C, show ¬ t ≤ N by omega]
      have hCt1 : ∀ z, C (t + 1) z = C₂ ((t - N) + 1) z := fun z ↦ by
        simp [C, show ¬ t + 1 ≤ N by omega, show t + 1 - N = (t - N) + 1 by omega]
      have hμt1 : μ (t + 1) = μ₂ ((t - N) + 1) := by
        ext z; simp [μ, show ¬ t + 1 ≤ N by omega, show t + 1 - N = (t - N) + 1 by omega]
      rw [hμt1]
      intro x hx
      obtain ⟨hgx, hfdx, hCeq, hmin⟩ := hstep₂ (t - N) (by omega) x hx
      exact ⟨hgx, hfdx, by rw [hCt1, hCeq, hCt _ hfdx], fun u hgu hfdu ↦ by
        rw [hCt1, hCt _ hfdu]; exact hmin u hgu hfdu⟩
  have hver := bellman_verification_invariant (C := C) (μ := μ) hinv
    (fun x hx ↦ by simp [C, hC0 x hx]) hstep
  refine ⟨hver.2, fun x₀ hx₀ ↦ ?_⟩
  have hCNM : C (N + M) x₀ = if M = 0 then C₁ N x₀ else C₂ M x₀ := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp [C]
    · simp [C, show ¬ N + M ≤ N by omega, hMpos.ne']
  rw [← hCNM]; exact hver.1 x₀ hx₀

end FiniteRelaxedProblem

end Papers.arxiv_2104_11093
