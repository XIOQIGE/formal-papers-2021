module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.AdaptivePolicyFrom.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Order.UpperLower.Basic
public import TauCeti.Order.Lattice.Submodular

/-!
# Preliminaries for Constrained Stochastic Submodular Maximization with State-Dependent Costs

This module establishes the foundational mathematical objects for `arXiv:2111.06037v1`. The
paper-independent definitions and theorems are formalized in
`PaperLib.Probability.ProbabilityMassFunction.AdaptivePolicyFrom.Basic` under
`ProbabilityTheory` and re-exported in `namespace Papers.arxiv_2111_06037`:

1. **Extended state vectors and lattice submodularity**: coordinates over `[0; B]` represented as
   `Fin (B + 1)`, unit coordinate vectors `unitExtVec`, diminishing-returns characterization
   `isSubmodular_iff_isDRSubmodular` bridging `TauCeti.IsSubmodular` and coordinatewise diminishing
   returns under monotonicity, and subadditivity `subadditive_of_isSubmodular`.
2. **Realizations, priors, state-dependent costs, and adaptive policies**: product prior
   distributions via `ProbabilityTheory.prodPMF`, restricted realization vectors
   `restrictRealization`, extended monotone costs `extCost`, deterministic adaptive decision trees
   `AdaptivePolicy` (together with `adaptivePolicyOfStepRule` and `selectedSet`), expected utility
   `expectedUtility`, randomized policy utility `randExpectedUtility`, feasibility
   `IsFeasiblePolicy` (inner budget constraint and downward-closed outer constraint), and optimal
   policy attainment `exists_optimal_policy`.
3. **Finite-product FKG inequality**: `prodTypeDist_sum_mul_ge_of_antitone` and
   `prodPMF_sum_mul_ge_of_antitone` for antitone real-valued functions on finite products of
   linearly ordered spaces.

## Main declarations

* `Papers.arxiv_2111_06037.unitExtVec`, `Papers.arxiv_2111_06037.IsDRSubmodular`,
  `Papers.arxiv_2111_06037.isSubmodular_iff_isDRSubmodular`,
  `Papers.arxiv_2111_06037.subadditive_of_isSubmodular`.
* `Papers.arxiv_2111_06037.restrictRealization`, `Papers.arxiv_2111_06037.extCost`,
  `Papers.arxiv_2111_06037.AdaptivePolicyFrom`, `Papers.arxiv_2111_06037.AdaptivePolicy`,
  `Papers.arxiv_2111_06037.expectedUtility`, `Papers.arxiv_2111_06037.randExpectedUtility`,
  `Papers.arxiv_2111_06037.subsetExpectedUtility`, `Papers.arxiv_2111_06037.IsFeasiblePolicy`,
  `Papers.arxiv_2111_06037.optPolicyValue`, `Papers.arxiv_2111_06037.exists_optimal_policy`.
* `Papers.arxiv_2111_06037.prodTypeDist_sum_mul_ge_of_antitone`,
  `Papers.arxiv_2111_06037.prodPMF_sum_mul_ge_of_antitone`.

## Source correspondence

From `ISR-template-v2.tex`:

* Lattice-submodular functions: `unitExtVec`, `IsDRSubmodular`, `isSubmodular_iff_isDRSubmodular`,
  `subadditive_of_isSubmodular`.
* Items, states, and monotone state-dependent costs (Assumption 1): `restrictRealization`,
  `extCost`, `extCost_mono`.
* Adaptive policy and problem formulation (Definition 1): `AdaptivePolicyFrom`, `AdaptivePolicy`,
  `AdaptivePolicy.selectedSet`, `expectedUtility`, `randExpectedUtility`, `subsetExpectedUtility`,
  `IsFeasiblePolicy`, `optPolicyValue`, `exists_optimal_policy`.

## Formalization Notes

In Section 2, lattice submodularity is stated via
$f(u \vee s\mathbf{1}_i) - f(u) \ge f(v \vee s\mathbf{1}_i) - f(v)$ for arbitrary
$u, v \in [0; B]^I$ without requiring $u \le v$. Without $u \le v$, swapping $u$ and $v$ forces
coordinatewise additivity; `isSubmodular_iff_isDRSubmodular` establishes the equivalence between
`TauCeti.IsSubmodular` and diminishing returns under $u \le v$ for monotone functions.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_06037

/-! ### Extended state vectors and lattice submodularity -/

section LatticeSubmodular

variable {I : Type*} {B : ℕ}

/-- The vector in `[0; B]^I` taking value `s` at coordinate `i` and `0` elsewhere. -/
def unitExtVec [DecidableEq I] (i : I) (s : Fin (B + 1)) : I → Fin (B + 1) :=
  ProbabilityTheory.unitExtVec i s

/-- Definitional formula for `unitExtVec`. -/
lemma unitExtVec_def [DecidableEq I] (i : I) (s : Fin (B + 1)) :
    unitExtVec i s = Function.update (fun _ ↦ (0 : Fin (B + 1))) i s :=
  ProbabilityTheory.unitExtVec_def i s

/-- Evaluating `unitExtVec i s` at `i` yields `s`. -/
@[simp, grind =]
lemma unitExtVec_self [DecidableEq I] (i : I) (s : Fin (B + 1)) :
    unitExtVec i s i = s :=
  ProbabilityTheory.unitExtVec_self i s

/-- Evaluating `unitExtVec i s` at `j ≠ i` yields `0`. -/
@[simp, grind =]
lemma unitExtVec_ne [DecidableEq I] {i j : I} (h : j ≠ i) (s : Fin (B + 1)) :
    unitExtVec i s j = 0 :=
  ProbabilityTheory.unitExtVec_ne h s

/-- Coordinatewise diminishing returns (DR-submodularity) on `[0; B]^I`: for all `u ≤ v`,
`i : I`, and `s : Fin (B + 1)`, the marginal gain of joining `unitExtVec i s` at `v` is at most
that at `u`. -/
def IsDRSubmodular [DecidableEq I] (f : (I → Fin (B + 1)) → ℝ) : Prop :=
  ProbabilityTheory.IsDRSubmodular f

/-- Unfolding formula for `IsDRSubmodular`. -/
lemma isDRSubmodular_def [DecidableEq I] (f : (I → Fin (B + 1)) → ℝ) :
    IsDRSubmodular f =
      (∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ (i : I) (s : Fin (B + 1)),
        f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u) :=
  ProbabilityTheory.isDRSubmodular_def f

/-- Characterization of `IsDRSubmodular`. -/
@[simp, grind =]
lemma isDRSubmodular_iff [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ} :
    IsDRSubmodular f ↔
      ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ (i : I) (s : Fin (B + 1)),
        f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u :=
  ProbabilityTheory.isDRSubmodular_iff

/-- When `u ≤ v` and `u i = v i`, lattice submodularity alone implies diminishing returns at
coordinate `i`. -/
lemma submodular_diminishing_of_eq [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ}
    (hf : TauCeti.IsSubmodular f) {u v : I → Fin (B + 1)} (huv : u ≤ v) {i : I}
    (hi : u i = v i) (s : Fin (B + 1)) :
    f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u :=
  ProbabilityTheory.submodular_diminishing_of_eq hf huv hi s

/-- Any monotone lattice-submodular function on `[0; B]^I` satisfies coordinatewise diminishing
returns (`IsDRSubmodular`). -/
lemma isDRSubmodular_of_mono_isSubmodular [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) :
    IsDRSubmodular f :=
  ProbabilityTheory.isDRSubmodular_of_mono_isSubmodular hf_mono hf_sub

/-- For monotone functions on `[0; B]^I` with finite `I`,
lattice submodularity (`TauCeti.IsSubmodular`)
is equivalent to coordinatewise diminishing returns (`IsDRSubmodular`). -/
theorem isSubmodular_iff_isDRSubmodular [Finite I] [DecidableEq I]
    {f : (I → Fin (B + 1)) → ℝ} (hf_mono : Monotone f) :
    TauCeti.IsSubmodular f ↔ IsDRSubmodular f :=
  ProbabilityTheory.isSubmodular_iff_isDRSubmodular hf_mono

/-- Any nonnegative lattice-submodular function on `[0; B]^I` is subadditive with respect to
pointwise join: `f (u ⊔ v) ≤ f u + f v`. -/
lemma subadditive_of_isSubmodular {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_sub : TauCeti.IsSubmodular f)
    (u v : I → Fin (B + 1)) : f (u ⊔ v) ≤ f u + f v :=
  ProbabilityTheory.subadditive_of_isSubmodular hf_nonneg hf_sub u v

end LatticeSubmodular

/-! ### Realizations, costs, adaptive policies, and problem formulation -/

section AdaptivePolicies

variable {I : Type*} {B : ℕ}

/-- Restrict a realization `φ : I → Fin B` to a subset `S : Finset I`, assigning `0` outside `S`
and `(φ i).succ` inside `S`. -/
def restrictRealization [DecidableEq I] (φ : I → Fin B) (S : Finset I) : I → Fin (B + 1) :=
  ProbabilityTheory.restrictRealization φ S

/-- Unfolding formula for `restrictRealization`. -/
lemma restrictRealization_def [DecidableEq I] (φ : I → Fin B) (S : Finset I) :
    restrictRealization φ S = fun i ↦ if i ∈ S then (φ i).succ else 0 :=
  ProbabilityTheory.restrictRealization_def φ S

/-- Evaluation of `restrictRealization` at an element `i ∈ S`. -/
@[simp, grind =]
lemma restrictRealization_of_mem [DecidableEq I] (φ : I → Fin B) {S : Finset I} {i : I}
    (hi : i ∈ S) : restrictRealization φ S i = (φ i).succ :=
  ProbabilityTheory.restrictRealization_of_mem φ hi

/-- Evaluation of `restrictRealization` at an element `i ∉ S`. -/
@[simp, grind =]
lemma restrictRealization_of_notMem [DecidableEq I] (φ : I → Fin B) {S : Finset I} {i : I}
    (hi : i ∉ S) : restrictRealization φ S i = 0 :=
  ProbabilityTheory.restrictRealization_of_notMem φ hi

/-- `restrictRealization φ` is monotone with respect to subset inclusion. -/
lemma restrictRealization_mono [DecidableEq I] (φ : I → Fin B) :
    Monotone (restrictRealization φ) :=
  ProbabilityTheory.restrictRealization_mono φ

/-- At the empty set, `restrictRealization φ ∅` is identically `0`. -/
@[simp, grind =]
lemma restrictRealization_empty [DecidableEq I] (φ : I → Fin B) :
    restrictRealization φ ∅ = 0 :=
  ProbabilityTheory.restrictRealization_empty φ

/-- Extend item costs `c : I → Fin B → ℕ` to `[0; B] = Fin (B + 1)` with zero cost at state `0`. -/
def extCost (c : I → Fin B → ℕ) (i : I) : Fin (B + 1) → ℕ :=
  ProbabilityTheory.extCost c i

/-- Unfolding formula for `extCost`. -/
lemma extCost_def (c : I → Fin B → ℕ) (i : I) :
    extCost c i = Fin.cases 0 (c i) :=
  ProbabilityTheory.extCost_def c i

/-- Extended cost at state `0` is `0`. -/
@[simp, grind =]
lemma extCost_zero (c : I → Fin B → ℕ) (i : I) : extCost c i 0 = 0 :=
  ProbabilityTheory.extCost_zero c i

/-- Extended cost at positive state `s.succ` equals `c i s`. -/
@[simp, grind =]
lemma extCost_succ (c : I → Fin B → ℕ) (i : I) (s : Fin B) :
    extCost c i s.succ = c i s :=
  ProbabilityTheory.extCost_succ c i s

/-- Monotone item costs on `[B]` extend to monotone costs on `[0; B]`. -/
lemma extCost_mono {c : I → Fin B → ℕ} (hc : ∀ i, Monotone (c i)) (i : I) :
    Monotone (extCost c i) :=
  ProbabilityTheory.extCost_mono hc i

/-- Deterministic adaptive selection policy starting from an already-observed subset `S : Finset I`.
At each step, the policy either stops (`stop`) or selects an unselected item `i ∉ S`, observes its
state in `Fin B`, and continues inductively. -/
abbrev AdaptivePolicyFrom (I : Type*) [DecidableEq I] (B : ℕ) : Finset I → Type _ :=
  ProbabilityTheory.AdaptivePolicyFrom I B

/-- Stopping leaf of `AdaptivePolicyFrom`. -/
abbrev AdaptivePolicyFrom.stop {I : Type*} [DecidableEq I] {B : ℕ} {S : Finset I} :
    AdaptivePolicyFrom I B S :=
  ProbabilityTheory.AdaptivePolicyFrom.stop

/-- Selection node of `AdaptivePolicyFrom`. -/
abbrev AdaptivePolicyFrom.select {I : Type*} [DecidableEq I] {B : ℕ} {S : Finset I} (i : I)
    (hi : i ∉ S) (next : Fin B → AdaptivePolicyFrom I B (insert i S)) :
    AdaptivePolicyFrom I B S :=
  ProbabilityTheory.AdaptivePolicyFrom.select i hi next

/-- A deterministic adaptive policy starting from the empty observation set `∅`. -/
abbrev AdaptivePolicy (I : Type*) [DecidableEq I] (B : ℕ) : Type _ :=
  AdaptivePolicyFrom I B ∅

/-- Set of items selected by a continuation policy `π : AdaptivePolicyFrom I B S` conditional on
realization `φ : I → Fin B`. -/
abbrev AdaptivePolicyFrom.selectedSet [DecidableEq I] {S : Finset I} :
    AdaptivePolicyFrom I B S → (I → Fin B) → Finset I :=
  ProbabilityTheory.AdaptivePolicyFrom.selectedSet

/-- Unfolding of `AdaptivePolicyFrom.selectedSet` at `.stop`. -/
@[grind =]
lemma AdaptivePolicyFrom.selectedSet_stop [DecidableEq I] (S : Finset I) (φ : I → Fin B) :
    (AdaptivePolicyFrom.stop (I := I) (B := B) (S := S)).selectedSet φ = S :=
  ProbabilityTheory.AdaptivePolicyFrom.selectedSet_stop S φ

/-- Unfolding of `AdaptivePolicyFrom.selectedSet` at `.select`. -/
@[grind =]
lemma AdaptivePolicyFrom.selectedSet_select [DecidableEq I] {S : Finset I} (i : I)
    (hi : i ∉ S) (next : Fin B → AdaptivePolicyFrom I B (insert i S)) (φ : I → Fin B) :
    (AdaptivePolicyFrom.select i hi next).selectedSet φ = (next (φ i)).selectedSet φ :=
  ProbabilityTheory.AdaptivePolicyFrom.selectedSet_select i hi next φ

/-- Every item in the initial set `S` remains in `(π : AdaptivePolicyFrom I B S).selectedSet φ`. -/
lemma AdaptivePolicyFrom.subset_selectedSet [DecidableEq I] {S : Finset I}
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) : S ⊆ π.selectedSet φ :=
  ProbabilityTheory.AdaptivePolicyFrom.subset_selectedSet π φ

/-- History-dependent sequential selection rule: given observed set `S` and observed states on `S`,
either stop (`none`) or choose an unselected item `i ∉ S`. -/
abbrev StepPolicyRule (I : Type*) (B : ℕ) : Type _ :=
  ProbabilityTheory.StepPolicyRule I B

/-- Auxiliary bounded-depth recursion for `adaptivePolicyOfStepRule`. -/
def adaptivePolicyOfStepRuleAux [Fintype I] [DecidableEq I]
    (rule : StepPolicyRule I B) :
    (n : ℕ) → (S : Finset I) → Fintype.card I - S.card ≤ n →
      (∀ i ∈ S, Fin B) → AdaptivePolicyFrom I B S :=
  fun n S hn obs ↦ ProbabilityTheory.adaptivePolicyOfStepRuleAux rule n S hn obs

/-- Construct a deterministic adaptive policy from any history-dependent selection rule. -/
def adaptivePolicyOfStepRule [Fintype I] [DecidableEq I] (rule : StepPolicyRule I B) :
    AdaptivePolicy I B :=
  ProbabilityTheory.adaptivePolicyOfStepRule rule

/-- Expected utility `f_avg(π) = E_{Φ ~ p}[f(Φ_{I(π, Φ)})]` of a deterministic adaptive policy
`π`. -/
noncomputable def expectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) : ℝ :=
  ProbabilityTheory.expectedUtility p f π

/-- Unfolding formula for `expectedUtility`. -/
lemma expectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) :
    expectedUtility p f π =
      ∑ φ : I → Fin B, (ProbabilityTheory.prodPMF p φ).toReal *
        f (restrictRealization φ (π.selectedSet φ)) :=
  ProbabilityTheory.expectedUtility_def p f π

/-- Expected utility of a randomized adaptive policy `μ : PMF (AdaptivePolicy I B)`. -/
noncomputable def randExpectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (μ : PMF (AdaptivePolicy I B)) : ℝ :=
  ProbabilityTheory.randExpectedUtility p f μ

/-- Unfolding formula for `randExpectedUtility`. -/
lemma randExpectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (μ : PMF (AdaptivePolicy I B)) :
    randExpectedUtility p f μ =
      ∑' π : AdaptivePolicy I B, (μ π).toReal * expectedUtility p f π :=
  ProbabilityTheory.randExpectedUtility_def p f μ

/-- Expected utility of a pure deterministic policy equals `expectedUtility`. -/
@[simp, grind =]
lemma randExpectedUtility_pure [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) :
    randExpectedUtility p f (PMF.pure π) = expectedUtility p f π :=
  ProbabilityTheory.randExpectedUtility_pure p f π

/-- Expected utility `f̄(S) = E_{Φ ~ p}[f(Φ_S)]` of a fixed subset `S : Finset I`. -/
noncomputable def subsetExpectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (S : Finset I) : ℝ :=
  ProbabilityTheory.subsetExpectedUtility p f S

/-- Unfolding formula for `subsetExpectedUtility`. -/
lemma subsetExpectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (S : Finset I) :
    subsetExpectedUtility p f S =
      ∑ φ : I → Fin B, (ProbabilityTheory.prodPMF p φ).toReal *
        f (restrictRealization φ S) :=
  ProbabilityTheory.subsetExpectedUtility_def p f S

/-- When `f` is nonnegative, `expectedUtility p f π` is nonnegative. -/
lemma expectedUtility_nonneg [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ} (hf : ∀ u, 0 ≤ f u)
    (π : AdaptivePolicy I B) : 0 ≤ expectedUtility p f π :=
  ProbabilityTheory.expectedUtility_nonneg p hf π

/-- Feasibility of a deterministic adaptive policy `π` with respect to inner budget `C` and
downward-closed outer constraint `outerFamily`:
1. Inner constraint: for every realization `φ`, `∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C`.
2. Outer constraint: for every realization `φ`, `π.selectedSet φ ∈ outerFamily`. -/
def IsFeasiblePolicy [DecidableEq I] (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ)
    (C : ℕ) (π : AdaptivePolicy I B) : Prop :=
  ProbabilityTheory.IsFeasiblePolicy outerFamily c C π

/-- Unfolding formula for `IsFeasiblePolicy`. -/
lemma isFeasiblePolicy_def [DecidableEq I] (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ)
    (C : ℕ) (π : AdaptivePolicy I B) :
    IsFeasiblePolicy outerFamily c C π =
      ((∀ φ : I → Fin B, ∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C) ∧
        (∀ φ : I → Fin B, π.selectedSet φ ∈ outerFamily)) :=
  ProbabilityTheory.isFeasiblePolicy_def outerFamily c C π

/-- Characterization of `IsFeasiblePolicy`. -/
@[simp, grind =]
lemma isFeasiblePolicy_iff [DecidableEq I] {outerFamily : Set (Finset I)} {c : I → Fin B → ℕ}
    {C : ℕ} {π : AdaptivePolicy I B} :
    IsFeasiblePolicy outerFamily c C π ↔
      (∀ φ : I → Fin B, ∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C) ∧
        (∀ φ : I → Fin B, π.selectedSet φ ∈ outerFamily) :=
  ProbabilityTheory.isFeasiblePolicy_iff

/-- The stopping policy `.stop` is feasible whenever `∅ ∈ outerFamily` (in particular, whenever
`outerFamily` is nonempty and downward-closed). -/
lemma isFeasiblePolicy_stop [DecidableEq I] {outerFamily : Set (Finset I)}
    (hempty : ∅ ∈ outerFamily) (c : I → Fin B → ℕ) (C : ℕ) :
    IsFeasiblePolicy outerFamily c C (AdaptivePolicyFrom.stop : AdaptivePolicy I B) :=
  ProbabilityTheory.isFeasiblePolicy_stop hempty c C

/-- Optimal expected utility `f_avg(π^{opt})` over all feasible deterministic adaptive policies. -/
noncomputable def optPolicyValue [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ) : ℝ :=
  ProbabilityTheory.optPolicyValue p f outerFamily c C

/-- Unfolding formula for `optPolicyValue`. -/
lemma optPolicyValue_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ) :
    optPolicyValue p f outerFamily c C =
      sSup {v : ℝ | ∃ π : AdaptivePolicy I B,
        IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v} :=
  ProbabilityTheory.optPolicyValue_def p f outerFamily c C

/-- Every feasible deterministic adaptive policy has expected utility at most `optPolicyValue`. -/
lemma expectedUtility_le_optPolicyValue [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ)
    {π : AdaptivePolicy I B} (hπ : IsFeasiblePolicy outerFamily c C π) :
    expectedUtility p f π ≤ optPolicyValue p f outerFamily c C :=
  ProbabilityTheory.expectedUtility_le_optPolicyValue p f outerFamily c C hπ

/-- When `outerFamily` is nonempty and downward-closed, there exists an optimal feasible
deterministic adaptive policy `π^{opt}` attaining `optPolicyValue`. -/
theorem exists_optimal_policy [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty) (c : I → Fin B → ℕ) (C : ℕ) :
    ∃ π_opt : AdaptivePolicy I B, IsFeasiblePolicy outerFamily c C π_opt ∧
      expectedUtility p f π_opt = optPolicyValue p f outerFamily c C ∧
      ∀ π : AdaptivePolicy I B, IsFeasiblePolicy outerFamily c C π →
        expectedUtility p f π ≤ expectedUtility p f π_opt :=
  ProbabilityTheory.exists_optimal_policy p f hOuter hOuterNE c C

/-- When `f` is nonnegative and `outerFamily` is nonempty and downward-closed, `optPolicyValue` is
nonnegative. -/
lemma optPolicyValue_nonneg [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ} (hf : ∀ u, 0 ≤ f u)
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty) (c : I → Fin B → ℕ) (C : ℕ) :
    0 ≤ optPolicyValue p f outerFamily c C :=
  ProbabilityTheory.optPolicyValue_nonneg p hf hOuter hOuterNE c C

end AdaptivePolicies

/-! ### Finite-product FKG inequality -/

section ProductFKG

/-- One-dimensional FKG / Chebyshev inequality: for any finite probability distribution `p` on a
linearly ordered type `β` and two antitone functions `u, v : β → ℝ`,
`E[u] * E[v] ≤ E[u * v]`. -/
lemma isProbDist_sum_mul_ge_of_antitone {β : Type*} [Fintype β] [LinearOrder β]
    {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) {u v : β → ℝ}
    (hu : Antitone u) (hv : Antitone v) :
    (∑ a : β, p a * u a) * (∑ b : β, p b * v b) ≤ ∑ a : β, p a * (u a * v a) :=
  ProbabilityTheory.isProbDist_sum_mul_ge_of_antitone hp hu hv

/-- **Finite-product FKG inequality** for `ProbabilityTheory.prodTypeDist`: if `P_i` is a finite
probability distribution on a linearly ordered finite type `α_i` for each `i : I`, and
`f, g : (∀ i, α i) → ℝ` are both antitone with respect to the coordinatewise order, then
`E[f] * E[g] ≤ E[f * g]`. -/
theorem prodTypeDist_sum_mul_ge_of_antitone {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)]
    {P : ∀ i, α i → ℝ} (hP : ∀ i, ProbabilityTheory.IsProbDist (P i))
    {f g : (∀ i, α i) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ x : ∀ i, α i, ProbabilityTheory.prodTypeDist P x * f x) *
      (∑ x : ∀ i, α i, ProbabilityTheory.prodTypeDist P x * g x) ≤
      ∑ x : ∀ i, α i, ProbabilityTheory.prodTypeDist P x * (f x * g x) :=
  ProbabilityTheory.prodTypeDist_sum_mul_ge_of_antitone hP hf hg

/-- **Finite-product FKG inequality** for `ProbabilityTheory.prodPMF`: for independent `PMF`s
`P_i` on linearly ordered finite types `α_i` and antitone functions `f, g : (∀ i, α i) → ℝ`,
`E_{x ~ prodPMF P}[f x] * E_{x ~ prodPMF P}[g x] ≤ E_{x ~ prodPMF P}[f x * g x]`. -/
theorem prodPMF_sum_mul_ge_of_antitone {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)]
    (P : ∀ i, PMF (α i)) {f g : (∀ i, α i) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ x : ∀ i, α i, (ProbabilityTheory.prodPMF P x).toReal * f x) *
      (∑ x : ∀ i, α i, (ProbabilityTheory.prodPMF P x).toReal * g x) ≤
      ∑ x : ∀ i, α i, (ProbabilityTheory.prodPMF P x).toReal * (f x * g x) :=
  ProbabilityTheory.prodPMF_sum_mul_ge_of_antitone P hf hg

end ProductFKG

end Papers.arxiv_2111_06037
