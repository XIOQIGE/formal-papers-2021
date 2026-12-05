module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.RectBellman

/-!
# Optimal Stopping Value and Bellman Optimality (Lemmas 1 and 2)

This module formalizes the second half of Section VI of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
the unconstrained optimal stopping cost `optimalValue` and Bellman operator `bellmanOp`, Bellman
optimality/value iteration/LP characterizations (`lemma_rlAlgorithms` and
`lemma_supremumValueFunction`), and a 2-state, 2-action counterexample showing that single-policy
transience does not suffice for Lemmas 1 and 2.

## Main declarations

* `Papers.arxiv_2109_03307.optimalValue`, `Papers.arxiv_2109_03307.bellmanOp`,
  `Papers.arxiv_2109_03307.bellmanOp_eq_iInf_pmf`,
  `Papers.arxiv_2109_03307.bellmanOp_eq_iInf_action`
* `Papers.arxiv_2109_03307.lemma_rlAlgorithms_of_isTabooTransientOn`,
  `Papers.arxiv_2109_03307.lemma_rlAlgorithms`
* `Papers.arxiv_2109_03307.lemma_supremumValueFunction_of_isTabooTransientOn`,
  `Papers.arxiv_2109_03307.lemma_supremumValueFunction`
* `Papers.arxiv_2109_03307.discrepancy_lemma1_lemma2_single_transient_counterexample`

## Source correspondence

* `\label{Eq.ValueFunctionCompact}` — `optimalValue`.
* `\label{Lemma.RLAlgorithms}` — `lemma_rlAlgorithms`, `lemma_rlAlgorithms_of_isTabooTransientOn`.
* `\label{eq.BellmanEquationcompact}` — `lemma_rlAlgorithms`, `bellmanOp_eq_iInf_action`.
* `\label{Eq.IterativeBellaman1}` — `lemma_rlAlgorithms`, `bellmanOp`.
* `\label{SupremumValueunction}`, `\label{Eq.ValueSupremumFormula0}` —
  `lemma_supremumValueFunction`, `lemma_supremumValueFunction_of_isTabooTransientOn`.

## Formalization notes

* In Section VI of `arXiv:2109.03307v1`, Lemmas 1 (`\label{Lemma.RLAlgorithms}`) and 2
  (`\label{SupremumValueunction}`) assume only that at least one policy satisfies the transience
  premises of Proposition 1 (`\label{RelationGreenAndValue}`). Under single-policy transience,
  `optimalValue` can be strictly smaller than the greatest subsolution, the Bellman equation can
  have infinitely many fixed points, and value iteration from `V₀ ≥ 0` can converge to a limit
  distinct from `optimalValue` (`discrepancy_lemma1_lemma2_single_transient_counterexample`).
  The results hold under transience (or taboo transience) for all policies on `H`, or equivalently
  for all pure policies (`forall_policy_isTabooTransientOn_iff_forall_pure`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Section VI Optimal Value Function, Lemmas 1 & 2, and Discrepancy 1 -/

/-- Optimal stopping-time cost `V^*(i) = \inf_π V_π(i)` (`\label{Eq.ValueFunctionCompact}`). -/
def optimalValue {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) (i : X) : ℝ :=
  ⨅ π : Policy X U, stoppedCost P_c ρ E π i
theorem optimalValue_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) (i : X) :
    optimalValue P_c ρ E i = ⨅ π : Policy X U, stoppedCost P_c ρ E π i := by rfl

/-- Standard unconstrained Bellman operator `T(V)(i) = \inf_π (R_π(i) + (Q(π) *ᵥ V)(i))`. -/
def bellmanOp {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (H : Set X) [Fintype H] (V : H → ℝ) (i : H) : ℝ :=
  ⨅ π : Policy X U, (stageCostVec ρ H π + mdpTabooMatrix P_c H π *ᵥ V) i
theorem bellmanOp_def {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (H : Set X) [Fintype H] (V : H → ℝ) (i : H) :
    bellmanOp P_c ρ H V i =
      ⨅ π : Policy X U, (stageCostVec ρ H π + mdpTabooMatrix P_c H π *ᵥ V) i := by rfl

private theorem rectBellmanOp_univ_eq_bellmanOp {X U : Type*} [Fintype U] (P_c : X → U → PMF X)
    (ρ : U → X → ℝ) (H : Set X) [Fintype H] (V : H → ℝ) :
    rectBellmanOp P_c (fun u j ↦ ρ u j.1) (fun _ : H ↦ Set.univ) V = bellmanOp P_c ρ H V := by
  ext i; rw [rectBellmanOp_def, bellmanOp_def]
  let e : ↥(rectPolicySet (X := X) (U := U) (H := H) (fun _ ↦ Set.univ)) ≃ Policy X U :=
    ⟨Subtype.val, fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact e.iInf_congr fun π ↦ by dsimp [e]; simp [stageCostVec_apply, policyMatrix_apply]

/-- Local PMF characterization of `bellmanOp` (Section VI, lines 562–566). -/
theorem bellmanOp_eq_iInf_pmf {X U : Type*} [Fintype U] [Nonempty U] (P_c : X → U → PMF X)
    (ρ : U → X → ℝ) (H : Set X) [Fintype H] (V : H → ℝ) (i : H) :
    bellmanOp P_c ρ H V i =
      ⨅ p : PMF U, ∑ u : U, (p u).toReal * (ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := by
  rw [← rectBellmanOp_univ_eq_bellmanOp,
    rectBellmanOp_eq_iInf_pmf P_c (fun u j ↦ ρ u j.1) (fun _ ↦ Set.univ_nonempty) V i]
  exact (Equiv.Set.univ (PMF U)).iInf_congr fun _ ↦ rfl

/-- Action-wise characterization
`bellmanOp P_c ρ H V i = \inf_{u ∈ U} (ρ(u, i) + ∑_{j ∈ H} p_{iuj} V(j))`. -/
theorem bellmanOp_eq_iInf_action {X U : Type*} [Fintype U] [Nonempty U] (P_c : X → U → PMF X)
    (ρ : U → X → ℝ) (H : Set X) [Fintype H] (V : H → ℝ) (i : H) :
    bellmanOp P_c ρ H V i = ⨅ u : U, (ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j) := by
  rw [bellmanOp_eq_iInf_pmf]
  have hb_pmf : BddBelow (Set.range fun p : PMF U ↦
      ∑ u : U, (p u).toReal * (ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j)) :=
    rectEval_bddBelow P_c (fun u j ↦ ρ u j.1) V i
  have hb_act : BddBelow (Set.range fun u : U ↦ ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j) :=
    (Set.finite_range _).bddBelow
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun u ↦ ?_
    have h := ciInf_le hb_pmf (PMF.pure u)
    classical
    rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [PMF.pure_apply, hv]) (by simp)] at h
    simpa [PMF.pure_apply] using h
  · refine le_ciInf fun p ↦ ?_
    have hsum1 : ∑ u : U, (p u).toReal = 1 := by
      simpa [policyMatrix_apply] using sum_policyMatrix_row (fun _ ↦ p) i.1
    calc
      ⨅ u : U, (ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j)
          = ∑ u : U, (p u).toReal * ⨅ v : U, (ρ v i.1 + ∑ j : H, (P_c i.1 v j.1).toReal * V j) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ u : U, (p u).toReal * (ρ u i.1 + ∑ j : H, (P_c i.1 u j.1).toReal * V j) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (ciInf_le hb_act u)
              ENNReal.toReal_nonneg

private theorem optimalValue_restrict_eq_rect {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (i : ↥Eᶜ) :
    optimalValue P_c ρ E i.1 =
      ⨅ π : ↥(rectPolicySet (H := Eᶜ) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c Eᶜ π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * ρ u j.1) i := by
  cases nonempty_fintype X
  rw [optimalValue_def]
  let e : ↥(rectPolicySet (X := X) (U := U) (H := Eᶜ) (fun _ ↦ Set.univ)) ≃ Policy X U :=
    ⟨Subtype.val, fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (e.iInf_congr fun π ↦ ?_).symm
  dsimp [e]
  have hπ := congrFun
    (stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E π.1 (hT π.1) hρE) i
  simpa [stageCostVec_def, policyMatrix_apply] using hπ

/-- **Lemma 1** (taboo-transient version, `\label{Lemma.RLAlgorithms}`):
under taboo transience for all policies on `Eᶜ`, `optimalValue` is the unique Bellman fixed point,
is attained by a deterministic stationary policy, and is the coordinatewise limit of value
iteration from any initial vector `V₀`. -/
theorem lemma_rlAlgorithms_of_isTabooTransientOn {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    ((fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) =
        bellmanOp P_c ρ Eᶜ (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
      ∀ V : ↥Eᶜ → ℝ, V = bellmanOp P_c ρ Eᶜ V →
        V = fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
    (∃ d : X → U, ∀ i : X, stoppedCost P_c ρ E (purePolicy d) i = optimalValue P_c ρ E i) ∧
    (∀ V₀ : ↥Eᶜ → ℝ, Tendsto (fun n ↦ (bellmanOp P_c ρ Eᶜ)^[n] V₀) atTop
      (𝓝 fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1)) := by
  classical
  cases nonempty_fintype X
  have hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) Eᶜ :=
    fun d ↦ hT (purePolicy d)
  have hSne : ∀ _ : ↥Eᶜ, (Set.univ : Set (PMF U)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hScl : ∀ _ : ↥Eᶜ, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' Set.univ) :=
    fun _ ↦ isClosed_image_pmf_univ U
  have hspec := rectBellmanOp_spec P_c (fun u j ↦ ρ u j.1) hSne hScl hd
  have hopt_eq : (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) =
      fun i : ↥Eᶜ ↦ ⨅ π : ↥(rectPolicySet (H := Eᶜ) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c Eᶜ π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * ρ u j.1) i :=
    funext (optimalValue_restrict_eq_rect P_c ρ E hT hρE)
  have hbell_eq : rectBellmanOp P_c (fun u j ↦ ρ u j.1) (fun _ ↦ Set.univ) = bellmanOp P_c ρ Eᶜ :=
    funext fun V ↦ rectBellmanOp_univ_eq_bellmanOp P_c ρ Eᶜ V
  refine ⟨⟨?_, fun V hV ↦ ?_⟩, ?_, fun V₀ ↦ ?_⟩
  · rw [hopt_eq, ← hbell_eq]; exact hspec.1.1
  · rw [hopt_eq]; exact hspec.1.2 V (by rwa [hbell_eq])
  · obtain ⟨d, hd_att⟩ :=
      exists_pure_policy_attain_rectBellmanOp_univ P_c (fun u j ↦ ρ u j.1) hd
    refine ⟨d, fun i ↦ ?_⟩
    by_cases hi : i ∈ E
    · rw [stoppedCost_eq_zero_of_mem P_c hρE (purePolicy d) hi, optimalValue_def]
      simp_rw [stoppedCost_eq_zero_of_mem P_c hρE _ hi]
      exact (ciInf_const (a := (0 : ℝ))).symm
    · have h1 := congrFun (stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ E
        (purePolicy d) (hT (purePolicy d)) hρE) ⟨i, hi⟩
      have h2 := congrFun (hopt_eq.trans hd_att) ⟨i, hi⟩
      exact h1.trans (by simpa [stageCostVec_def] using h2.symm)
  · rw [hopt_eq, ← hbell_eq]; exact hspec.2.2.1 V₀

/-- **Lemma 1** (`\label{Lemma.RLAlgorithms}`): under transience for all policies on `Eᶜ` and
`ρ(u, e) = 0` on `E`, `optimalValue` is the unique Bellman fixed point
(`\label{eq.BellmanEquationcompact}`), is attained by a pure policy, and is the limit of value
iteration (`\label{Eq.IterativeBellaman1}`). -/
theorem lemma_rlAlgorithms {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (hT : ∀ π : Policy X U, IsTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    ((fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) =
        bellmanOp P_c ρ Eᶜ (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
      ∀ V : ↥Eᶜ → ℝ, V = bellmanOp P_c ρ Eᶜ V →
        V = fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
    (∃ d : X → U, ∀ i : X, stoppedCost P_c ρ E (purePolicy d) i = optimalValue P_c ρ E i) ∧
    (∀ V₀ : ↥Eᶜ → ℝ, Tendsto (fun n ↦ (bellmanOp P_c ρ Eᶜ)^[n] V₀) atTop
      (𝓝 fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1)) :=
  lemma_rlAlgorithms_of_isTabooTransientOn P_c ρ E (fun π ↦ (hT π).isTabooTransientOn) hρE

/-- **Lemma 2** (taboo-transient version, `\label{SupremumValueunction}`):
LP greatest-subsolution and coordinatewise supremum characterization of `optimalValue`. -/
theorem lemma_supremumValueFunction_of_isTabooTransientOn {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    IsGreatest {V : ↥Eᶜ → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c Eᶜ π *ᵥ V ≤ stageCostVec ρ Eᶜ π}
      (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
    ∀ i : ↥Eᶜ, optimalValue P_c ρ E i.1 =
      sSup {v : ℝ | ∃ V : ↥Eᶜ → ℝ,
        (∀ π : Policy X U, mdpLaplacian P_c Eᶜ π *ᵥ V ≤ stageCostVec ρ Eᶜ π) ∧ V i = v} := by
  cases nonempty_fintype X
  have hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) Eᶜ :=
    fun d ↦ hT (purePolicy d)
  have hSne : ∀ _ : ↥Eᶜ, (Set.univ : Set (PMF U)).Nonempty := fun _ ↦ Set.univ_nonempty
  have hScl : ∀ _ : ↥Eᶜ, IsClosed ((fun p : PMF U ↦ fun u : U ↦ (p u).toReal) '' Set.univ) :=
    fun _ ↦ isClosed_image_pmf_univ U
  have hopt_eq : (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) =
      fun i : ↥Eᶜ ↦ ⨅ π : ↥(rectPolicySet (H := Eᶜ) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c Eᶜ π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * ρ u j.1) i :=
    funext (optimalValue_restrict_eq_rect P_c ρ E hT hρE)
  have hset_eq : {V : ↥Eᶜ → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c Eᶜ π *ᵥ V ≤ stageCostVec ρ Eᶜ π} =
      {V : ↥Eᶜ → ℝ | ∀ π ∈ rectPolicySet (H := Eᶜ) (fun _ ↦ Set.univ),
        mdpLaplacian P_c Eᶜ π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * ρ u j.1} := by
    ext V; simp only [Set.mem_ofPred_eq, mem_rectPolicySet_iff, Set.mem_univ, implies_true,
      forall_const]
    exact forall_congr' fun π ↦ by simp [stageCostVec_def, policyMatrix_apply]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hopt_eq, hset_eq]
    exact (rectBellmanOp_spec P_c (fun u j ↦ ρ u j.1) hSne hScl hd).2.2.2
  · rw [congrFun hopt_eq i, rectBellmanOp_sSup_coord P_c (fun u j ↦ ρ u j.1) hSne hScl hd i]
    congr 1; ext v; exact exists_congr fun V ↦ by
      simp only [mem_rectPolicySet_iff, Set.mem_univ, implies_true, forall_const,
        stageCostVec_def, policyMatrix_apply]

/-- **Lemma 2** (`\label{SupremumValueunction}`, `\label{Eq.ValueSupremumFormula0}`):
under transience for all policies on `Eᶜ` and `ρ(u, e) = 0` on `E`, `optimalValue|_{Eᶜ}` is the
greatest subsolution of `Δ(π) V ≤ R_π` for all `π`. -/
theorem lemma_supremumValueFunction {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (E : Set X) [Fintype ↥Eᶜ]
    (hT : ∀ π : Policy X U, IsTransientOn (inducedTransition P_c π) Eᶜ)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) :
    IsGreatest {V : ↥Eᶜ → ℝ | ∀ π : Policy X U,
        mdpLaplacian P_c Eᶜ π *ᵥ V ≤ stageCostVec ρ Eᶜ π}
      (fun i : ↥Eᶜ ↦ optimalValue P_c ρ E i.1) ∧
    ∀ i : ↥Eᶜ, optimalValue P_c ρ E i.1 =
      sSup {v : ℝ | ∃ V : ↥Eᶜ → ℝ,
        (∀ π : Policy X U, mdpLaplacian P_c Eᶜ π *ᵥ V ≤ stageCostVec ρ Eᶜ π) ∧ V i = v} :=
  lemma_supremumValueFunction_of_isTabooTransientOn P_c ρ E
    (fun π ↦ (hT π).isTabooTransientOn) hρE

/-- **Discrepancy 1 counterexample** (`\label{Lemma.RLAlgorithms}` and
`\label{SupremumValueunction}`): on a 2-state (`Bool`), 2-action (`Bool`) MDP with nonnegative costs
vanishing on `E = {true}`, existence of a single transient policy does not suffice:
`optimalValue(false) = 0`, yet value iteration from `V₀ = 2 ≥ 0` stays at `1 ≠ 0`, `bellmanOp` has
infinitely many fixed points `(-∞, 1]`, and the LP supremum is `1 ≠ 0`. -/
theorem discrepancy_lemma1_lemma2_single_transient_counterexample :
    ∃ (P_c : Bool → Bool → PMF Bool) (ρ : Bool → Bool → ℝ),
      let E : Set Bool := {true}
      let H := Eᶜ
      let x₀ : ↥H := ⟨false, by simp [H, E]⟩
      let V₀ : ↥H → ℝ := fun _ ↦ 2
      (∀ u x, 0 ≤ ρ u x) ∧
      (∀ u : Bool, ∀ e ∈ E, ρ u e = 0) ∧
      (∃ π : Policy Bool Bool, IsTransientOn (inducedTransition P_c π) H) ∧
      optimalValue P_c ρ E false = 0 ∧
      (0 ≤ V₀ ∧ ∀ n ≥ 1, (bellmanOp P_c ρ H)^[n] V₀ x₀ = 1) ∧
      (∀ c ≤ (1 : ℝ), (fun _ : ↥H ↦ c) = bellmanOp P_c ρ H (fun _ : ↥H ↦ c)) ∧
      sSup {v : ℝ | ∃ V : ↥H → ℝ,
        (∀ π : Policy Bool Bool, mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π) ∧
          V x₀ = v} = 1 := by
  classical
  let P_c : Bool → Bool → PMF Bool := fun x u ↦
    match x, u with
    | false, true => PMF.pure true
    | false, false => PMF.pure false
    | true, _ => PMF.pure true
  let ρ : Bool → Bool → ℝ := fun u x ↦ if x = false ∧ u = true then 1 else 0
  let E : Set Bool := {true}
  let H := Eᶜ
  let x₀ : ↥H := ⟨false, by simp [H, E]⟩
  let V₀ : ↥H → ℝ := fun _ ↦ 2
  refine ⟨P_c, ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u x; simp only [ρ]; split_ifs <;> norm_num
  · intro u e he; simp only [Set.mem_singleton_iff] at he; subst he; simp [ρ]
  · refine ⟨purePolicy (fun _ ↦ true), (isTransientOn_iff _ _).2 fun i hi ↦ ?_⟩
    have hif : i = false := by cases i <;> simp_all
    subst hif
    have hsub : {ω : ℕ → Bool | ∃ᶠ t in atTop, ω t ∈ H} ⊆
        ⋃ m : ℕ, {ω : ℕ → Bool | ω (m + 1) = false} := by
      intro ω hfreq
      obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hfreq 1
      cases t with
      | zero => omega
      | succ m =>
        dsimp only [H] at htH; simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at htH
        exact Set.mem_iUnion.2 ⟨m, by cases h : ω (m + 1) <;> simp_all⟩
    refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
    have hlast : ∀ y : Bool, transitionMatrix
        (inducedTransition P_c (purePolicy (fun _ ↦ true))) y false = 0 := fun y ↦ by
      rw [transitionMatrix_apply, inducedTransition_purePolicy]
      cases y <;> simp [P_c, PMF.pure_apply]
    have hcol : ∀ (k : ℕ) (x : Bool), (transitionMatrix
        (inducedTransition P_c (purePolicy (fun _ ↦ true))) ^ (k + 1)) x false = 0 := by
      intro k x; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hlast y, mul_zero]
    have hreal : (chainPointLaw (inducedTransition P_c (purePolicy (fun _ ↦ true))) false).real
        {ω | ω (m + 1) = false} = 0 := by
      rw [chainPointLaw_real_eval_eq_transitionMatrix_pow, hcol m false]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal
  · let π₀ : Policy Bool Bool := purePolicy (fun _ ↦ false)
    have hae : ∀ᵐ ω ∂mdpPointLaw P_c π₀ false, ∀ t : ℕ, ω t = (false, false) := by
      rw [ae_all_iff]; intro t
      have h1 : mdpPointLaw P_c π₀ false {ω | ω t = (false, false)} = 1 := by
        induction t with
        | zero =>
          rw [mdpPointLaw_def, mdpPathLaw_def, chainLaw_eval_zero,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mdpInitPMF_apply]
          simp [π₀, PMF.pure_apply]
        | succ t ih =>
          have hu := chainLaw_inter_eval_succ (mdpInitPMF (PMF.pure false) π₀).toMeasure
            (mdpStepPMF P_c π₀) (t := t) (A := Set.univ) MeasurableSet.univ (false, false)
          simp only [Set.univ_inter, ← mdpPathLaw_def, ← mdpPointLaw_def] at hu
          refine le_antisymm prob_le_one ?_
          rw [hu]
          refine le_trans ?_ (le_tsum (f := fun xu ↦
            mdpPointLaw P_c π₀ false {ω | ω t = xu} * mdpStepPMF P_c π₀ xu (false, false))
            (false, false))
          rw [ih, mdpStepPMF_apply]; simp [P_c, π₀, PMF.pure_apply]
      have h0 : mdpPointLaw P_c π₀ false {ω | ω t ≠ (false, false)} = 0 := by
        have hm : MeasurableSet {ω : ℕ → Bool × Bool | ω t = (false, false)} :=
          (measurableSet_singleton (false, false)).preimage (measurable_pi_apply t)
        have hc := measure_compl hm (measure_ne_top (mdpPointLaw P_c π₀ false) _)
        rw [measure_univ, h1, tsub_self] at hc
        simpa [Set.compl_def] using hc
      exact ae_iff.2 (by simpa using h0)
    have hcost0 : stoppedCost P_c ρ E π₀ false = 0 := by
      rw [stoppedCost_def]
      refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
      have hzero : ∀ t : ℕ, (if (t : WithTop ℕ) ≤ firstHitTime E (fun n ↦ (ω n).1) then
          rewardProcess ρ t ω else 0) = 0 := fun t ↦ by
        split_ifs <;> simp [rewardProcess_apply, hω t, ρ]
      simp_rw [hzero]; simp
    have hnn : ∀ π : Policy Bool Bool, 0 ≤ stoppedCost P_c ρ E π false := fun π ↦ by
      rw [stoppedCost_def]
      refine integral_nonneg fun ω ↦ tsum_nonneg fun t ↦ ?_
      split_ifs
      · simp only [rewardProcess_apply, ρ]; split_ifs <;> norm_num
      · exact le_rfl
    exact le_antisymm (ciInf_le ⟨0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ hnn π⟩ π₀ |>.trans_eq hcost0)
      (le_ciInf hnn)
  · have hbell : ∀ V : ↥H → ℝ, bellmanOp P_c ρ H V x₀ = min 1 (V x₀) := fun V ↦ by
      rw [bellmanOp_eq_iInf_action]
      have huniq : ∀ j : ↥H, j = x₀ := fun j ↦ by
        have hj := j.2; dsimp only [H] at hj
        simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at hj
        ext; cases h : j.1 <;> simp_all [x₀]
      have hsum : ∀ u : Bool, (ρ u false + ∑ j : ↥H, (P_c false u j.1).toReal * V j) =
          if u = true then 1 else V x₀ := fun u ↦ by
        have hsing : ∑ j : ↥H, (P_c false u j.1).toReal * V j =
            (P_c false u false).toReal * V x₀ :=
          Finset.sum_eq_single x₀ (fun j _ hj ↦ False.elim (hj (huniq j))) (by simp)
        rw [hsing]; cases u <;> simp [P_c, ρ, PMF.pure_apply]
      change ⨅ u : Bool, (ρ u false + ∑ j : ↥H, (P_c false u j.1).toReal * V j) = _
      simp_rw [hsum]
      refine le_antisymm
        (le_min ((ciInf_le (Set.finite_range _).bddBelow true).trans_eq (by simp))
          ((ciInf_le (Set.finite_range _).bddBelow false).trans_eq (by simp)))
        (le_ciInf fun u ↦ ?_)
      cases u <;> simp
    refine ⟨fun _ ↦ by norm_num [V₀], fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    induction m with
    | zero => rw [Function.iterate_one, hbell]; norm_num [V₀]
    | succ m ih =>
      rw [Function.iterate_succ_apply', hbell, ih (Nat.succ_pos m)]; norm_num
  · intro c hc; ext j
    have hj : j = x₀ := Subtype.ext (by
      have hjm := j.2; cases h : j.1 <;> simp_all [x₀])
    subst hj
    rw [bellmanOp_eq_iInf_action]
    have hsum : ∀ u : Bool, (ρ u false + ∑ k : ↥H, (P_c false u k.1).toReal * c) =
        if u = true then 1 else c := fun u ↦ by
      rw [Finset.sum_eq_single x₀ (fun k _ hk ↦ by
        exfalso; apply hk
        have hkm := k.2; dsimp only [H] at hkm
        simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at hkm
        ext; cases h : k.1 <;> simp_all [x₀]) (by simp)]
      cases u <;> simp [P_c, ρ, PMF.pure_apply, x₀]
    have hinfs : (⨅ u : Bool, if u = true then (1 : ℝ) else c) = c :=
      (ciInf_le (Set.finite_range _).bddBelow false |>.trans_eq (by simp)).antisymm
        (le_ciInf fun u ↦ by cases u <;> [exact le_rfl; exact hc])
    symm
    refine (iInf_congr (g := fun u : Bool ↦ if u = true then (1 : ℝ) else c) fun u ↦ ?_).trans
      hinfs
    change ρ u false + ∑ k : ↥H, (P_c false u k.1).toReal * c = if u = true then (1 : ℝ) else c
    convert hsum u
  · have hmem : ∀ π : Policy Bool Bool,
        mdpLaplacian P_c H π *ᵥ (fun _ : ↥H ↦ (1 : ℝ)) ≤ stageCostVec ρ H π := fun π j ↦ by
      have hj : j = x₀ := by
        have hjm := j.2; dsimp only [H] at hjm
        simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at hjm
        ext; cases h : j.1 <;> simp_all [x₀]
      subst hj
      rw [mdpLaplacian_mulVec, Pi.sub_apply, stageCostVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single x₀ (fun k _ hk ↦ by
          exfalso; apply hk
          have hkm := k.2; dsimp only [H] at hkm
          simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at hkm
          ext; cases h : k.1 <;> simp_all [x₀]) (by simp),
        mdpTabooMatrix_apply_sum]
      have hs1 : ∑ u : Bool, policyMatrix π false u = 1 := sum_policyMatrix_row π false
      have hs2 : ∑ u : Bool, policyMatrix π false u * (P_c false u false).toReal =
          policyMatrix π false false := by
        rw [Fintype.sum_bool]; simp [P_c, PMF.pure_apply]
      have hs3 : ∑ u : Bool, policyMatrix π false u * ρ u false = policyMatrix π false true := by
        rw [Fintype.sum_bool]; simp [ρ]
      rw [hs2, mul_one, hs3]; rw [Fintype.sum_bool] at hs1; linarith
    have hub : ∀ v ∈ {v : ℝ | ∃ V : ↥H → ℝ,
        (∀ π : Policy Bool Bool, mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π) ∧ V x₀ = v},
        v ≤ 1 := by
      rintro v ⟨V, hV, rfl⟩
      have h1 := hV (purePolicy (fun _ ↦ true)) x₀
      rw [mdpLaplacian_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single x₀ (fun k _ hk ↦ by
          exfalso; apply hk
          have hkm := k.2; dsimp only [H] at hkm
          simp only [E, Set.mem_compl_iff, Set.mem_singleton_iff] at hkm
          ext; cases h : k.1 <;> simp_all [x₀]) (by simp),
        mdpTabooMatrix_apply, inducedTransition_purePolicy, stageCostVec_apply] at h1
      rw [Fintype.sum_bool] at h1
      simp only [policyMatrix_purePolicy, P_c, PMF.pure_apply, ρ, x₀] at h1
      simpa using h1
    exact le_antisymm (csSup_le ⟨1, ⟨fun _ ↦ 1, hmem, rfl⟩⟩ hub)
      (le_csSup ⟨1, hub⟩ ⟨fun _ ↦ 1, hmem, rfl⟩)

end Papers.arxiv_2109_03307
