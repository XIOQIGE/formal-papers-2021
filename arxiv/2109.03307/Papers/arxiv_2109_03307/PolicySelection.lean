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

public import Papers.arxiv_2109_03307.ConstrainedProblem
public import Mathlib.Geometry.Convex.Cone.Pointed
import Papers.arxiv_2109_03307.CountableBellman
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Policy Selection, Conic Safety Characterization, and Rectangular Safe Dynamic Programming

This module formalizes Section IX.B of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
the nonnegative slack characterization of `p`-safe stationary and pure policies (both on finite
state spaces and bounded slack on arbitrary countable state and action spaces), the conic basis
characterization of admissible policies via `PointedCone.hull` and Laplacian images of standard
basis vectors, the rectangular safe-policy Bellman contraction and linear-programming subsolution
theorems, a 4-state counterexample showing how non-rectangularity of global `p`-safety breaks
coordinatewise Bellman optimality on `pureSafePolicies`, and infinite-carrier counterexamples
showing why `[Finite X]` and `[Finite U]` are essential in Section IX.B.

## Main declarations

* `Papers.«arxiv-2109.03307».mem_safePolicies_iff_exists_nonneg_slack`,
  `Papers.«arxiv-2109.03307».mem_pureSafePolicies_iff_exists_nonneg_slack`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_iff_exists_bounded_nonneg_slack_countable`,
  `Papers.«arxiv-2109.03307».mem_pureSafePolicies_iff_exists_bounded_nonneg_slack_countable`
* `Papers.«arxiv-2109.03307».basisUnit`, `Papers.«arxiv-2109.03307».laplacianBasisVec`,
  `Papers.«arxiv-2109.03307».safetyMarginVec`, `Papers.«arxiv-2109.03307».pureSafeBellmanOp`
* `Papers.«arxiv-2109.03307».lemma_policySelection_cone`,
  `Papers.«arxiv-2109.03307».lemma_policySelection_pure_cone`,
  `Papers.«arxiv-2109.03307».mem_safePolicies_iff_safetyMarginVec_mem_pointedCone`,
  `Papers.«arxiv-2109.03307».mem_pureSafePolicies_iff_safetyMarginVec_mem_pointedCone`
* `Papers.«arxiv-2109.03307».rectPurePolicies`, `Papers.«arxiv-2109.03307».rectPureBellmanOp`,
  `Papers.«arxiv-2109.03307».rectSafeBellman_spec`,
  `Papers.«arxiv-2109.03307».rectPureSafeBellman_spec`,
  `Papers.«arxiv-2109.03307».pureSafeBellmanOp_spec_of_eq_rectPurePolicies`,
  `Papers.«arxiv-2109.03307».discrepancy_policySelection_nonrectangular`,
  `Papers.«arxiv-2109.03307».discrepancy_lemma4_infinite_counterexample`

## Source correspondence

* `\label{Section.SafeDynamicProgramming}` (Section IX.B) —
  `mem_safePolicies_iff_exists_nonneg_slack`, `mem_pureSafePolicies_iff_exists_nonneg_slack`,
  `mem_safePolicies_iff_exists_bounded_nonneg_slack_countable`,
  `mem_pureSafePolicies_iff_exists_bounded_nonneg_slack_countable`,
  `basisUnit`, `laplacianBasisVec`, `safetyMarginVec`, `lemma_policySelection_cone`,
  `lemma_policySelection_pure_cone`, `discrepancy_lemma4_infinite_counterexample`.
* `\label{eq.BellmanEquationcompact0}`, `\label{Eq.IterativeBellaman}`,
  `\label{Eq.ValueSupremumFormula}` — `pureSafeBellmanOp`, `rectPurePolicies`,
  `rectPureBellmanOp`, `rectSafeBellman_spec`, `rectPureSafeBellman_spec`,
  `pureSafeBellmanOp_spec_of_eq_rectPurePolicies`, `discrepancy_policySelection_nonrectangular`,
  `discrepancy_lemma4_infinite_counterexample`.

## Formalization notes

* In Section IX.B, `\label{eq.BellmanEquationcompact0}`, `\label{Eq.IterativeBellaman}`, and
  `\label{Eq.ValueSupremumFormula}` apply `\label{Lemma.RLAlgorithms}` and
  `\label{SupremumValueunction}` directly to `\Pi_p = pureSafePolicies P_c U_forb E p`. Because
  global `p`-safety couples action choices across states, `\Pi_p` need not be rectangular;
  `discrepancy_policySelection_nonrectangular` exhibits a 4-state, 2-action reach-avoid MDP on
  which all three identities fail, while `rectPureSafeBellman_spec` and `rectSafeBellman_spec`
  establish all three properties for any rectangular admissible policy class.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Section IX.B: Slack and Conic Characterizations of `p`-Safe Policies -/

/-- Standard basis unit vector `e^i` on an index type `I` (Section IX.B). -/
def basisUnit {I : Type*} [DecidableEq I] (i : I) : I → ℝ := Pi.single i 1
/-- Unfolding equation for `basisUnit`. -/
theorem basisUnit_def {I : Type*} [DecidableEq I] (i : I) : basisUnit i = Pi.single i 1 := by rfl
/-- Coordinate evaluation of `basisUnit`. -/
@[simp, grind =] theorem basisUnit_apply {I : Type*} [DecidableEq I] (i j : I) :
    basisUnit i j = if j = i then 1 else 0 := by rw [basisUnit_def, Pi.single_apply]

private theorem mem_pointedCone_hull_range_finset_iff {I E : Type*} [AddCommMonoid E]
    [Module ℝ E] (f : I → E) (v : E) :
    v ∈ PointedCone.hull ℝ (Set.range f) ↔
      ∃ (s : Finset I) (α : I → ℝ), (∀ i ∈ s, 0 ≤ α i) ∧ v = ∑ i ∈ s, α i • f i := by
  classical
  refine ⟨fun hv ↦ Submodule.span_induction ?_
    ⟨∅, 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩ ?_ ?_ hv,
    fun ⟨s, α, hα, h⟩ ↦ h ▸ sum_mem fun i hi ↦
      (PointedCone.hull ℝ (Set.range f)).smul_mem (hα i hi) (PointedCone.subset_hull ⟨i, rfl⟩)⟩
  · rintro y ⟨i₀, rfl⟩
    exact ⟨{i₀}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp⟩
  · rintro x y _ _ ⟨s₁, α₁, hα₁, rfl⟩ ⟨s₂, α₂, hα₂, rfl⟩
    let β₁ : I → ℝ := fun i ↦ if i ∈ s₁ then α₁ i else 0
    let β₂ : I → ℝ := fun i ↦ if i ∈ s₂ then α₂ i else 0
    have hβ₁ : ∀ i, 0 ≤ β₁ i := fun i ↦ by by_cases h : i ∈ s₁ <;> simp [β₁, h, hα₁]
    have hβ₂ : ∀ i, 0 ≤ β₂ i := fun i ↦ by by_cases h : i ∈ s₂ <;> simp [β₂, h, hα₂]
    refine ⟨s₁ ∪ s₂, β₁ + β₂, fun i _ ↦ add_nonneg (hβ₁ i) (hβ₂ i), ?_⟩
    have hs₁ : ∑ i ∈ s₁, α₁ i • f i = ∑ i ∈ s₁ ∪ s₂, β₁ i • f i := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ by simp [β₁, hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [β₁, hi]
    have hs₂ : ∑ i ∈ s₂, α₂ i • f i = ∑ i ∈ s₁ ∪ s₂, β₂ i • f i := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ by simp [β₂, hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [β₂, hi]
    rw [hs₁, hs₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_smul (β₁ i) (β₂ i) (f i)).symm
  · rintro c x _ ⟨s, α, hα, rfl⟩
    refine ⟨s, fun i ↦ c.1 * α i, fun i hi ↦ mul_nonneg c.2 (hα i hi), ?_⟩
    change c.1 • ∑ i ∈ s, α i • f i = _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c.1 (α i) (f i)).symm

private theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I] [AddCommMonoid E]
    [Module ℝ E] (f : I → E) (v : E) :
    v ∈ PointedCone.hull ℝ (Set.range f) ↔
      ∃ α : I → ℝ, (∀ i, 0 ≤ α i) ∧ v = ∑ i : I, α i • f i := by
  classical
  rw [mem_pointedCone_hull_range_finset_iff]
  refine ⟨fun ⟨s, α, hα, hv⟩ ↦ ⟨fun i ↦ if i ∈ s then α i else 0,
      fun i ↦ by by_cases hi : i ∈ s <;> simp [hi, hα], ?_⟩,
    fun ⟨α, hα, hv⟩ ↦ ⟨Finset.univ, α, fun i _ ↦ hα i, hv⟩⟩
  rw [hv, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hi]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- Image `f^i_π = Δ(π) e^i` of the `i`-th basis vector under `mdpLaplacian` (Section IX.B). -/
def laplacianBasisVec {X U : Type*} [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) (i : H) : H → ℝ := mdpLaplacian P_c H π *ᵥ basisUnit i
/-- Unfolding equation for `laplacianBasisVec`. -/
theorem laplacianBasisVec_def {X U : Type*} [DecidableEq X] (P_c : X → U → PMF X) (H : Set X)
    [Fintype H] (π : Policy X U) (i : H) :
    laplacianBasisVec P_c H π i = mdpLaplacian P_c H π *ᵥ basisUnit i := by rfl
/-- Coordinate evaluation of `laplacianBasisVec`. -/
theorem laplacianBasisVec_apply {X U : Type*} [DecidableEq X] (P_c : X → U → PMF X) (H : Set X)
    [Fintype H] (π : Policy X U) (i j : H) :
    laplacianBasisVec P_c H π i j = mdpLaplacian P_c H π j i := by
  rw [laplacianBasisVec_def, Matrix.mulVec, dotProduct]; simp [basisUnit_apply]

/-- Safety margin vector `M_π = p Δ(π) 1_H - K_π` on `H` (Section IX.B). -/
def safetyMarginVec {X U : Type*} [DecidableEq X] (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype H] (p : ℝ) (π : Policy X U) : H → ℝ :=
  p • (mdpLaplacian P_c H π *ᵥ onesVec H) - forbiddenStepVec P_c U_forb H π
/-- Unfolding equation for `safetyMarginVec`. -/
theorem safetyMarginVec_def {X U : Type*} [DecidableEq X] (P_c : X → U → PMF X)
    (U_forb H : Set X) [Fintype H] (p : ℝ) (π : Policy X U) :
    safetyMarginVec P_c U_forb H p π =
      p • (mdpLaplacian P_c H π *ᵥ onesVec H) - forbiddenStepVec P_c U_forb H π := by rfl
/-- Coordinate evaluation of `safetyMarginVec`. -/
@[simp, grind =] theorem safetyMarginVec_apply {X U : Type*} [DecidableEq X]
    (P_c : X → U → PMF X) (U_forb H : Set X) [Fintype H]
    (p : ℝ) (π : Policy X U) (i : H) :
    safetyMarginVec P_c U_forb H p π i =
      p * (mdpLaplacian P_c H π *ᵥ onesVec H) i - forbiddenStepVec P_c U_forb H π i := by rfl

/-- Equivalence between nonnegative conic combinations of `laplacianBasisVec` and membership in
`PointedCone.hull ℝ` (Section IX.B). -/
theorem safetyMarginVec_mem_pointedCone_hull_iff {X U : Type*} [DecidableEq X]
    (P_c : X → U → PMF X) (U_forb H : Set X) [Fintype H]
    (p : ℝ) (π : Policy X U) :
    safetyMarginVec P_c U_forb H p π ∈
        PointedCone.hull ℝ (Set.range (laplacianBasisVec P_c H π)) ↔
      ∃ α : H → ℝ, (∀ i, 0 ≤ α i) ∧
        safetyMarginVec P_c U_forb H p π = ∑ i : H, α i • laplacianBasisVec P_c H π i :=
  mem_pointedCone_hull_range_iff (laplacianBasisVec P_c H π) (safetyMarginVec P_c U_forb H p π)

section SlackAndConicSelection
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Nonnegative slack characterization of `safePolicies` under taboo transience (Section IX.B):
`π` is uniformly `p`-safe on `H = (U_forb ∪ E)ᶜ` iff `K_π = Δ(π)(p 1_H - x)` for some `x ≥ 0`. -/
theorem mem_safePolicies_iff_exists_nonneg_slack (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔
      ∃ x : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ x i) ∧
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π =
          mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ (p • onesVec ↥(U_forb ∪ E)ᶜ - x) := by
  have hS := (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π hT).1
  rw [mem_safePolicies_iff]
  refine ⟨fun hπ ↦ ⟨fun i ↦ p - safetyFun P_c U_forb E π i.1,
      fun i ↦ sub_nonneg.2 (hπ i.1 i.2), ?_⟩, fun ⟨x, hx, hK⟩ j hj ↦ ?_⟩
  · rw [show (p • onesVec ↥(U_forb ∪ E)ᶜ - fun i : ↥(U_forb ∪ E)ᶜ ↦
        p - safetyFun P_c U_forb E π i.1) = fun i ↦ safetyFun P_c U_forb E π i.1 by
        ext i; simp [onesVec_apply], (mdpLaplacian_mulVec_eq_iff hT).2 hS]
  · have hj_eq := congrFun (((mdpLaplacian_mulVec_eq_iff hT).1 hK.symm).trans hS.symm) ⟨j, hj⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hj_eq
    linarith [hx ⟨j, hj⟩]

/-- Nonnegative slack characterization specialized to `pureSafePolicies` (`Π_p`, Section IX.B). -/
theorem mem_pureSafePolicies_iff_exists_nonneg_slack (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {d : X → U}
    (hT : IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ) :
    d ∈ pureSafePolicies P_c U_forb E p ↔
      ∃ x : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ x i) ∧
        forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ (purePolicy d) =
          mdpLaplacian P_c (U_forb ∪ E)ᶜ (purePolicy d) *ᵥ (p • onesVec ↥(U_forb ∪ E)ᶜ - x) := by
  rw [mem_pureSafePolicies_iff]; exact mem_safePolicies_iff_exists_nonneg_slack P_c hUE p hT

/-- Conic basis characterization of `safePolicies` under taboo transience (Section IX.B). -/
theorem lemma_policySelection_cone_of_isTabooTransientOn (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔ ∃ α : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ α i) ∧
      safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p π =
        ∑ i : ↥(U_forb ∪ E)ᶜ, α i • laplacianBasisVec P_c (U_forb ∪ E)ᶜ π i := by
  rw [mem_safePolicies_iff_exists_nonneg_slack P_c hUE p hT]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  have hexp : mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ α =
      ∑ i : ↥(U_forb ∪ E)ᶜ, α i • laplacianBasisVec P_c (U_forb ∪ E)ᶜ π i := by
    conv_lhs => rw [show α = ∑ i : ↥(U_forb ∪ E)ᶜ, α i • basisUnit i by
      ext j; simp [Finset.sum_apply, basisUnit_apply]]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, ← laplacianBasisVec_def]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, safetyMarginVec_def, ← hexp]
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;> simp only [Pi.sub_apply] at hi ⊢ <;> linarith

/-- Conic basis characterization of `safePolicies` under transience (Section IX.B). -/
theorem lemma_policySelection_cone (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {π : Policy X U}
    (hT : IsTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔ ∃ α : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ α i) ∧
      safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p π =
        ∑ i : ↥(U_forb ∪ E)ᶜ, α i • laplacianBasisVec P_c (U_forb ∪ E)ᶜ π i :=
  lemma_policySelection_cone_of_isTabooTransientOn P_c hUE p hT.isTabooTransientOn

/-- Conic basis characterization of `pureSafePolicies` (`Π_p`) under taboo transience. -/
theorem lemma_policySelection_pure_cone_of_isTabooTransientOn (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p : ℝ) {d : X → U}
    (hT : IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ) :
    d ∈ pureSafePolicies P_c U_forb E p ↔ ∃ α : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ α i) ∧
      safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p (purePolicy d) =
        ∑ i : ↥(U_forb ∪ E)ᶜ, α i • laplacianBasisVec P_c (U_forb ∪ E)ᶜ (purePolicy d) i := by
  rw [mem_pureSafePolicies_iff]
  exact lemma_policySelection_cone_of_isTabooTransientOn P_c hUE p hT

/-- Conic basis characterization of `pureSafePolicies` (`Π_p`) under transience (Section IX.B). -/
theorem lemma_policySelection_pure_cone (P_c : X → U → PMF X) {U_forb E : Set X}
    (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {d : X → U}
    (hT : IsTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ) :
    d ∈ pureSafePolicies P_c U_forb E p ↔ ∃ α : ↥(U_forb ∪ E)ᶜ → ℝ, (∀ i, 0 ≤ α i) ∧
      safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p (purePolicy d) =
        ∑ i : ↥(U_forb ∪ E)ᶜ, α i • laplacianBasisVec P_c (U_forb ∪ E)ᶜ (purePolicy d) i :=
  lemma_policySelection_pure_cone_of_isTabooTransientOn P_c hUE p hT.isTabooTransientOn

/-- Pointed-cone formulation of `p`-safety via `PointedCone.hull ℝ` (Section IX.B). -/
theorem mem_safePolicies_iff_safetyMarginVec_mem_pointedCone (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p : ℝ) {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔ safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p π ∈
      PointedCone.hull ℝ (Set.range (laplacianBasisVec P_c (U_forb ∪ E)ᶜ π)) := by
  rw [lemma_policySelection_cone_of_isTabooTransientOn P_c hUE p hT,
    safetyMarginVec_mem_pointedCone_hull_iff]

/-- Pointed-cone formulation of `pureSafePolicies` (`Π_p`) via `PointedCone.hull ℝ`. -/
theorem mem_pureSafePolicies_iff_safetyMarginVec_mem_pointedCone (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p : ℝ) {d : X → U}
    (hT : IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ) :
    d ∈ pureSafePolicies P_c U_forb E p ↔
      safetyMarginVec P_c U_forb (U_forb ∪ E)ᶜ p (purePolicy d) ∈
        PointedCone.hull ℝ (Set.range (laplacianBasisVec P_c (U_forb ∪ E)ᶜ (purePolicy d))) := by
  rw [mem_pureSafePolicies_iff]
  exact mem_safePolicies_iff_safetyMarginVec_mem_pointedCone P_c hUE p hT

end SlackAndConicSelection

section CountableSlackSelection
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Countable-carrier nonnegative bounded slack characterization of `safePolicies` under taboo
transience (Section IX.B, countable Lemma 4): `π ∈ safePolicies P_c U_forb E p` iff there exists
a uniformly bounded nonnegative slack `x ≥ 0` on `H = (U_forb ∪ E)ᶜ` solving
`K_π(j) = (p - x(j)) - ∑' m, Q(π)(j, m) (p - x(m))`. -/
theorem mem_safePolicies_iff_exists_bounded_nonneg_slack_countable (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) (p : ℝ) {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ) :
    π ∈ safePolicies P_c U_forb E p ↔
      ∃ x : ↥(U_forb ∪ E)ᶜ → ℝ, (∃ C : ℝ, ∀ j, |x j| ≤ C) ∧ (∀ j, 0 ≤ x j) ∧
        ∀ j : ↥(U_forb ∪ E)ᶜ, forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j =
          (p - x j) - ∑' m : ↥(U_forb ∪ E)ᶜ,
            mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π j m * (p - x m) := by
  rw [mem_safePolicies_iff]
  refine ⟨fun hπ ↦ ⟨fun j ↦ p - safetyFun P_c U_forb E π j.1, ⟨|p| + 1, fun j ↦ ?_⟩,
      fun j ↦ sub_nonneg.2 (hπ j.1 j.2), fun j ↦ ?_⟩, fun ⟨x, ⟨C, hC⟩, hx, hEq⟩ j hj ↦ ?_⟩
  · have hS01 : |safetyFun P_c U_forb E π j.1| ≤ 1 := abs_le.2
      ⟨by linarith [safetyFun_nonneg P_c U_forb E π j.1], safetyFun_le_one P_c U_forb E π j.1⟩
    exact (abs_sub _ _).trans (by linarith [hS01])
  · simp_rw [sub_sub_cancel]
    linarith [safetyFun_restrict_eq_add_tsum_countable P_c hUE π j]
  · let v : ↥(U_forb ∪ E)ᶜ → ℝ := fun m ↦ p - x m
    have hbd_v : ∃ C' : ℝ, ∀ m : ↥(U_forb ∪ E)ᶜ, |v m| ≤ C' :=
      ⟨|p| + C, fun m ↦ (abs_sub _ _).trans (by linarith [hC m])⟩
    have hfp : safetyStepCountable P_c U_forb E π v = v := funext fun m ↦ by
      rw [safetyStepCountable_apply]; linarith [hEq m]
    have hiter : ∀ n : ℕ, (safetyStepCountable P_c U_forb E π)^[n] v = v := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfp]) n
    have htend := tendsto_safetyIter_countable_of_bounded P_c hUE π hT hbd_v ⟨j, hj⟩
    simp_rw [hiter] at htend
    have hEq_v : safetyFun P_c U_forb E π j = v ⟨j, hj⟩ :=
      tendsto_nhds_unique htend tendsto_const_nhds
    linarith [hx ⟨j, hj⟩]

/-- Countable-carrier nonnegative bounded slack characterization specialized to `pureSafePolicies`
(`Π_p`, Section IX.B). -/
theorem mem_pureSafePolicies_iff_exists_bounded_nonneg_slack_countable (P_c : X → U → PMF X)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) (p : ℝ) {d : X → U}
    (hT : IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ) :
    d ∈ pureSafePolicies P_c U_forb E p ↔
      ∃ x : ↥(U_forb ∪ E)ᶜ → ℝ, (∃ C : ℝ, ∀ j, |x j| ≤ C) ∧ (∀ j, 0 ≤ x j) ∧
        ∀ j : ↥(U_forb ∪ E)ᶜ,
          forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ (purePolicy d) j =
            (p - x j) - ∑' m : ↥(U_forb ∪ E)ᶜ,
              mdpTabooMatrix P_c (U_forb ∪ E)ᶜ (purePolicy d) j m * (p - x m) := by
  rw [mem_pureSafePolicies_iff]
  exact mem_safePolicies_iff_exists_bounded_nonneg_slack_countable P_c hUE p hT

end CountableSlackSelection

/-! ### Section IX.B: Policy-Selection Bellman Operator and Rectangular Safe DP -/

/-- Bellman operator restricted to `Π_p = pureSafePolicies P_c U_forb E p`
(`\label{eq.BellmanEquationcompact0}`, `\label{Eq.IterativeBellaman}`). -/
def pureSafeBellmanOp {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ)
    (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  ⨅ d : ↥(pureSafePolicies P_c U_forb E p),
    (stageCostVec ρ (U_forb ∪ E)ᶜ (purePolicy d.1) +
      mdpTabooMatrix P_c (U_forb ∪ E)ᶜ (purePolicy d.1) *ᵥ V) i
/-- Unfolding equation for `pureSafeBellmanOp`. -/
theorem pureSafeBellmanOp_def {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable X] [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ)
    (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    pureSafeBellmanOp P_c ρ U_forb E p V i = ⨅ d : ↥(pureSafePolicies P_c U_forb E p),
      (stageCostVec ρ (U_forb ∪ E)ᶜ (purePolicy d.1) +
        mdpTabooMatrix P_c (U_forb ∪ E)ᶜ (purePolicy d.1) *ᵥ V) i := by rfl

/-- Rectangular deterministic policy set `{d : X → U | ∀ i : H, d i.1 ∈ A i}`. -/
def rectPurePolicies {X U : Type*} {H : Set X} (A : H → Finset U) : Set (X → U) :=
  {d | ∀ i : H, d i.1 ∈ A i}
/-- Unfolding equation for `rectPurePolicies`. -/
theorem rectPurePolicies_def {X U : Type*} {H : Set X} (A : H → Finset U) :
    rectPurePolicies A = {d | ∀ i : H, d i.1 ∈ A i} := by rfl
/-- Membership characterization for `rectPurePolicies`. -/
@[simp, grind =] theorem mem_rectPurePolicies_iff {X U : Type*} {H : Set X} (A : H → Finset U)
    (d : X → U) : d ∈ rectPurePolicies A ↔ ∀ i : H, d i.1 ∈ A i := by rfl

/-- Bellman operator over a rectangular deterministic policy class `rectPurePolicies A`. -/
def rectPureBellmanOp {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {H : Set X} [Fintype H] (A : H → Finset U) (V : H → ℝ) (i : H) : ℝ :=
  ⨅ d : ↥(rectPurePolicies A),
    (stageCostVec ρ H (purePolicy d.1) + mdpTabooMatrix P_c H (purePolicy d.1) *ᵥ V) i
/-- Unfolding equation for `rectPureBellmanOp`. -/
theorem rectPureBellmanOp_def {X U : Type*} [Fintype U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {H : Set X} [Fintype H] (A : H → Finset U) (V : H → ℝ) (i : H) :
    rectPureBellmanOp P_c ρ A V i = ⨅ d : ↥(rectPurePolicies A),
      (stageCostVec ρ H (purePolicy d.1) + mdpTabooMatrix P_c H (purePolicy d.1) *ᵥ V) i := by rfl

private theorem policy_ops_congr_on {X U : Type*} [DecidableEq X] [Fintype U]
    {P_c : X → U → PMF X} {ρ : U → X → ℝ} {H : Set X} [Fintype H] {π₁ π₂ : Policy X U}
    (h : ∀ i : H, π₁ i.1 = π₂ i.1) :
    mdpTabooMatrix P_c H π₁ = mdpTabooMatrix P_c H π₂ ∧
      mdpLaplacian P_c H π₁ = mdpLaplacian P_c H π₂ ∧ mdpGreenOp P_c H π₁ = mdpGreenOp P_c H π₂ ∧
      stageCostVec ρ H π₁ = stageCostVec ρ H π₂ := by
  have hQ : mdpTabooMatrix P_c H π₁ = mdpTabooMatrix P_c H π₂ := by
    ext i j; rw [mdpTabooMatrix_apply, mdpTabooMatrix_apply, inducedTransition_apply,
      inducedTransition_apply, h i]
  refine ⟨hQ, by rw [mdpLaplacian_def, mdpLaplacian_def, hQ], ?_, ?_⟩
  · ext i j; rw [mdpGreenOp_apply, mdpGreenOp_apply, hQ]
  · ext i; rw [stageCostVec_apply, stageCostVec_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [policyMatrix_apply, policyMatrix_apply, h i]

section PolicySelectionBellman
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]

/-- Safe dynamic programming over any closed nonempty rectangular stationary policy class
`rectPolicySet S ⊆ safePolicies P_c U_forb E p` (`\label{eq.BellmanEquationcompact0}`,
`\label{Eq.IterativeBellaman}`, `\label{Eq.ValueSupremumFormula}`). -/
theorem rectSafeBellman_spec (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {S : ↥(U_forb ∪ E)ᶜ → Set (PMF U)}
    (hSne : ∀ i : ↥(U_forb ∪ E)ᶜ, (S i).Nonempty)
    (hScl : ∀ i : ↥(U_forb ∪ E)ᶜ, IsClosed ((fun q : PMF U ↦ fun u : U ↦ (q u).toReal) '' S i))
    (hSsafe : rectPolicySet S ⊆ safePolicies P_c U_forb E p)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    let H := (U_forb ∪ E)ᶜ; let r : U → ↥H → ℝ := fun u j ↦ ρ u j.1
    let VStar : ↥H → ℝ := fun i ↦ ⨅ π : ↥(rectPolicySet S), reachAvoidCost P_c ρ U_forb E π.1 i.1
    (VStar = rectBellmanOp P_c r S VStar ∧
      ∀ V : ↥H → ℝ, V = rectBellmanOp P_c r S V → V = VStar) ∧
    (∃ πStar ∈ rectPolicySet S, πStar ∈ safePolicies P_c U_forb E p ∧
      ∀ x : X, reachAvoidCost P_c ρ U_forb E πStar x =
        ⨅ π : ↥(rectPolicySet S), reachAvoidCost P_c ρ U_forb E π.1 x) ∧
    (∀ V₀ : ↥H → ℝ, Tendsto (fun n ↦ (rectBellmanOp P_c r S)^[n] V₀) atTop (𝓝 VStar)) ∧
    IsGreatest {V : ↥H → ℝ | ∀ π ∈ rectPolicySet S,
      mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π} VStar ∧
    (∀ i : ↥H, VStar i = sSup {v : ℝ | ∃ V : ↥H → ℝ,
      (∀ π ∈ rectPolicySet S, mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π) ∧ V i = v}) := by
  classical
  intro H r VStar
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  have hcost_eq : ∀ (π : Policy X U) (i : ↥H), reachAvoidCost P_c ρ U_forb E π i.1 =
      (mdpGreenOp P_c H π *ᵥ fun j : ↥H ↦ ∑ u : U, (π j.1 u).toReal * r u j) i := fun π i ↦ by
    rw [congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall π) hρUE) i]
    congr 1; ext j; simp [stageCostVec_apply, r]
  have hV_eq : VStar = fun i : ↥H ↦ ⨅ π : ↥(rectPolicySet S),
      (mdpGreenOp P_c H π.1 *ᵥ fun j : ↥H ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i :=
    funext fun i ↦ iInf_congr fun π ↦ hcost_eq π.1 i
  have hspec := rectBellmanOp_spec P_c r hSne hScl hd; dsimp only at hspec; rw [← hV_eq] at hspec
  obtain ⟨hfp, ⟨πStar, hπStar_mem, hπStar_eq⟩, hiter, hG⟩ := hspec
  have : Nonempty ↥(rectPolicySet S) := ⟨⟨πStar, hπStar_mem⟩⟩
  have hset_eq : {V : ↥H → ℝ | ∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π} = {V : ↥H → ℝ | ∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ fun j : ↥H ↦ ∑ u : U, (π j.1 u).toReal * r u j} := by
    ext V; exact forall₂_congr fun π _ ↦ by simp [stageCostVec_def, r]
  refine ⟨hfp, ⟨πStar, hπStar_mem, hSsafe hπStar_mem, fun x ↦ ?_⟩, hiter,
    hset_eq ▸ hG, fun i ↦ ?_⟩
  · by_cases hx : x ∈ U_forb ∪ E
    · rw [reachAvoidCost_eq_zero_of_mem_union P_c hρUE πStar hx,
        (funext fun π : ↥(rectPolicySet S) ↦ reachAvoidCost_eq_zero_of_mem_union P_c hρUE π.1 hx),
        ciInf_const]
    · exact (hcost_eq πStar ⟨x, hx⟩).trans (congrFun hπStar_eq.symm ⟨x, hx⟩)
  · rw [congrFun hV_eq i, rectBellmanOp_sSup_coord P_c r hSne hScl hd i]
    congr 1; ext v; exact exists_congr fun V ↦ and_congr_left fun _ ↦
      forall₂_congr fun π _ ↦ by simp [stageCostVec_def, r]

/-- Safe dynamic programming over any nonempty rectangular deterministic policy class
`rectPurePolicies A ⊆ pureSafePolicies P_c U_forb E p` (`\label{eq.BellmanEquationcompact0}`,
`\label{Eq.IterativeBellaman}`, `\label{Eq.ValueSupremumFormula}`). -/
theorem rectPureSafeBellman_spec (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {A : ↥(U_forb ∪ E)ᶜ → Finset U}
    (hAne : ∀ i : ↥(U_forb ∪ E)ᶜ, (A i).Nonempty)
    (hAsafe : rectPurePolicies A ⊆ pureSafePolicies P_c U_forb E p)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    let H := (U_forb ∪ E)ᶜ; let VStar : ↥H → ℝ :=
      fun i ↦ ⨅ d : ↥(rectPurePolicies A), reachAvoidCost P_c ρ U_forb E (purePolicy d.1) i.1
    (VStar = rectPureBellmanOp P_c ρ A VStar ∧
      ∀ V : ↥H → ℝ, V = rectPureBellmanOp P_c ρ A V → V = VStar) ∧
    (∃ dStar ∈ rectPurePolicies A, dStar ∈ pureSafePolicies P_c U_forb E p ∧
      ∀ x : X, reachAvoidCost P_c ρ U_forb E (purePolicy dStar) x =
        ⨅ d : ↥(rectPurePolicies A), reachAvoidCost P_c ρ U_forb E (purePolicy d.1) x) ∧
    (∀ V₀ : ↥H → ℝ, Tendsto (fun n ↦ (rectPureBellmanOp P_c ρ A)^[n] V₀) atTop (𝓝 VStar)) ∧
    IsGreatest {V : ↥H → ℝ | ∀ d ∈ rectPurePolicies A,
      mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)} VStar ∧
    (∀ i : ↥H, VStar i = sSup {v : ℝ | ∃ V : ↥H → ℝ, (∀ d ∈ rectPurePolicies A,
      mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)) ∧ V i = v}) := by
  classical
  intro H VStar; let r : U → ↥H → ℝ := fun u j ↦ ρ u j.1
  let S : ↥H → Set (PMF U) := fun i ↦ PMF.pure '' (A i : Set U)
  have hSne : ∀ i : ↥H, (S i).Nonempty := fun i ↦ ((A i).coe_nonempty.2 (hAne i)).image PMF.pure
  have hScl : ∀ i : ↥H, IsClosed ((fun q : PMF U ↦ fun u : U ↦ (q u).toReal) '' S i) := fun i ↦ by
    rw [Set.image_image]; exact ((A i).finite_toSet.image _).isClosed
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  have hpure : ∀ {d : X → U}, d ∈ rectPurePolicies A → purePolicy d ∈ rectPolicySet S := fun hdA ↦
    (mem_rectPolicySet_iff S _).2 fun i ↦
      ⟨_, (mem_rectPurePolicies_iff A _).1 hdA i, (purePolicy_apply _ i.1).symm⟩
  have hex : ∀ π ∈ rectPolicySet S, ∃ d ∈ rectPurePolicies A,
      ∀ i : ↥H, π i.1 = purePolicy d i.1 := fun π hπ ↦ by
    choose u hu hpu using fun i : ↥H ↦ (mem_rectPolicySet_iff S π).1 hπ i
    let d : X → U := fun x ↦ if hx : x ∈ H then u ⟨x, hx⟩ else Classical.arbitrary U
    exact ⟨d, (mem_rectPurePolicies_iff A d).2 fun i ↦ by
        dsimp only [d]; rw [dite_eq_left i.2]; exact hu i,
      fun i ↦ by rw [purePolicy_apply]; dsimp only [d]; rw [dite_eq_left i.2]; exact (hpu i).symm⟩
  let d₀ : X → U := fun x ↦
    if hx : x ∈ H then ((A ⟨x, hx⟩).coe_nonempty.2 (hAne ⟨x, hx⟩)).some else Classical.arbitrary U
  have hd₀ : d₀ ∈ rectPurePolicies A := (mem_rectPurePolicies_iff A d₀).2 fun i ↦ by
    dsimp only [d₀]; rw [dite_eq_left i.2]; exact ((A i).coe_nonempty.2 (hAne i)).some_mem
  have : Nonempty ↥(rectPurePolicies A) := ⟨⟨d₀, hd₀⟩⟩
  have : Nonempty ↥(rectPolicySet S) := ⟨⟨purePolicy d₀, hpure hd₀⟩⟩
  have hT_eq : rectPureBellmanOp P_c ρ A = rectBellmanOp P_c r S := by
    ext V i; rw [rectPureBellmanOp_def, rectBellmanOp_def]
    obtain ⟨B, hB⟩ := rectEval_bddBelow P_c r V i
    have hbS : BddBelow (Set.range fun q : ↥(rectPolicySet S) ↦
        ∑ u : U, (q.1 i.1 u).toReal * r u i + (mdpTabooMatrix P_c H q.1 *ᵥ V) i) := ⟨B, by
      rintro _ ⟨q, rfl⟩; refine hB ⟨q.1 i.1, ?_⟩; dsimp only; rw [Matrix.mulVec, dotProduct]
      simp_rw [mdpTabooMatrix_apply_sum, policyMatrix_apply, Finset.sum_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm⟩
    refine le_antisymm (le_ciInf fun q ↦ ?_) (le_ciInf fun d ↦
      (ciInf_le hbS ⟨purePolicy d.1, hpure d.2⟩).trans_eq
        (by dsimp [H, r]; simp [stageCostVec_apply]))
    obtain ⟨d, hdA, hqd⟩ := hex q.1 q.2
    obtain ⟨hQ, _, _, hR⟩ := policy_ops_congr_on (P_c := P_c) (ρ := ρ) hqd
    exact (ciInf_le (Set.finite_range _).bddBelow ⟨d, hdA⟩).trans_eq
      (by rw [Pi.add_apply, ← hR, ← hQ]; dsimp [H, r]; simp [stageCostVec_apply])
  have hcost_on : ∀ {π₁ π₂ : Policy X U} (h : ∀ i : ↥H, π₁ i.1 = π₂ i.1) (x : X),
      reachAvoidCost P_c ρ U_forb E π₁ x = reachAvoidCost P_c ρ U_forb E π₂ x := fun h x ↦ by
    by_cases hx : x ∈ U_forb ∪ E
    · rw [reachAvoidCost_eq_zero_of_mem_union P_c hρUE _ hx,
        reachAvoidCost_eq_zero_of_mem_union P_c hρUE _ hx]
    · obtain ⟨_, _, hG, hR⟩ := policy_ops_congr_on (P_c := P_c) (ρ := ρ) h
      rw [congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall _) hρUE) ⟨x, hx⟩,
        congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall _) hρUE) ⟨x, hx⟩, hG, hR]
  have hval_all : ∀ x : X, (⨅ d : ↥(rectPurePolicies A),
      reachAvoidCost P_c ρ U_forb E (purePolicy d.1) x) =
      ⨅ π : ↥(rectPolicySet S), reachAvoidCost P_c ρ U_forb E π.1 x := fun x ↦ by
    obtain ⟨B, hB⟩ := (Set.finite_range fun d : ↥(rectPurePolicies A) ↦
      reachAvoidCost P_c ρ U_forb E (purePolicy d.1) x).bddBelow
    have hbS : BddBelow (Set.range fun π : ↥(rectPolicySet S) ↦
        reachAvoidCost P_c ρ U_forb E π.1 x) := ⟨B, by
      rintro _ ⟨π, rfl⟩; dsimp only; obtain ⟨d, hdA, hπd⟩ := hex π.1 π.2
      rw [hcost_on hπd x]; exact hB ⟨⟨d, hdA⟩, rfl⟩⟩
    exact le_antisymm (le_ciInf fun π ↦ by
        obtain ⟨d, hdA, hπd⟩ := hex π.1 π.2
        exact (ciInf_le ⟨B, hB⟩ ⟨d, hdA⟩).trans_eq (hcost_on hπd x).symm)
      (le_ciInf fun d ↦ ciInf_le hbS ⟨purePolicy d.1, hpure d.2⟩)
  have hset_eq : {V : ↥H → ℝ | ∀ d ∈ rectPurePolicies A,
        mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)} =
      {V : ↥H → ℝ | ∀ π ∈ rectPolicySet S,
        mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π} := by
    ext V; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hV π hπ ↦ ?_, fun hV d hdA ↦ hV (purePolicy d) (hpure hdA)⟩
    obtain ⟨d, hdA, hπd⟩ := hex π hπ
    obtain ⟨_, hL, _, hR⟩ := policy_ops_congr_on (P_c := P_c) (ρ := ρ) hπd
    rw [hL, hR]; exact hV d hdA
  have hspec := rectSafeBellman_spec P_c ρ U_forb E 1 (S := S) hSne hScl
    (fun π _ ↦ (mem_safePolicies_iff _ _ _ _ _).2 fun i _ ↦ safetyFun_le_one P_c U_forb E π i)
    hd hρUE
  dsimp only at hspec
  rw [← (show VStar = fun i : ↥H ↦ ⨅ π : ↥(rectPolicySet S), reachAvoidCost P_c ρ U_forb E π.1 i.1
    from funext fun i ↦ hval_all i.1), ← hT_eq] at hspec
  obtain ⟨hfp, ⟨πStar, hπStar_mem, _, hπStar_eq⟩, hiter, hG, hsSup⟩ := hspec
  obtain ⟨dStar, hdStar_mem, hπdStar⟩ := hex πStar hπStar_mem
  refine ⟨hfp, ⟨dStar, hdStar_mem, hAsafe hdStar_mem,
      fun x ↦ (hcost_on hπdStar x).symm.trans ((hπStar_eq x).trans (hval_all x).symm)⟩,
    hiter, hset_eq ▸ hG, fun i ↦ (hval_all i.1).trans ((hsSup i).trans ?_)⟩
  congr 1; ext v; exact exists_congr fun V ↦ and_congr_left fun _ ↦ (Set.ext_iff.1 hset_eq V).symm

/-- Specialization of `rectPureSafeBellman_spec` when `pureSafePolicies P_c U_forb E p` coincides
with a rectangular deterministic policy set `rectPurePolicies A`
(`\label{eq.BellmanEquationcompact0}`, `\label{Eq.IterativeBellaman}`,
`\label{Eq.ValueSupremumFormula}`). -/
theorem pureSafeBellmanOp_spec_of_eq_rectPurePolicies (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (U_forb E : Set X) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ) {A : ↥(U_forb ∪ E)ᶜ → Finset U}
    (hAne : ∀ i : ↥(U_forb ∪ E)ᶜ, (A i).Nonempty)
    (hEq : pureSafePolicies P_c U_forb E p = rectPurePolicies A)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    let H := (U_forb ∪ E)ᶜ
    let VStar : ↥H → ℝ := fun i ↦ pureConstrainedOptimalValue P_c ρ U_forb E p i.1
    (VStar = pureSafeBellmanOp P_c ρ U_forb E p VStar ∧
      ∀ V : ↥H → ℝ, V = pureSafeBellmanOp P_c ρ U_forb E p V → V = VStar) ∧
    (∃ dStar ∈ pureSafePolicies P_c U_forb E p,
      ∀ x : X, reachAvoidCost P_c ρ U_forb E (purePolicy dStar) x =
        pureConstrainedOptimalValue P_c ρ U_forb E p x) ∧
    (∀ V₀ : ↥H → ℝ,
      Tendsto (fun n ↦ (pureSafeBellmanOp P_c ρ U_forb E p)^[n] V₀) atTop (𝓝 VStar)) ∧
    IsGreatest {V : ↥H → ℝ | ∀ d ∈ pureSafePolicies P_c U_forb E p,
      mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)} VStar ∧
    (∀ i : ↥H, VStar i = sSup {v : ℝ | ∃ V : ↥H → ℝ, (∀ d ∈ pureSafePolicies P_c U_forb E p,
      mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)) ∧ V i = v}) := by
  intro H VStar
  have hspec := rectPureSafeBellman_spec P_c ρ U_forb E p hAne hEq.symm.subset hd hρUE
  dsimp only at hspec
  have hVal : ∀ x : X, pureConstrainedOptimalValue P_c ρ U_forb E p x =
      ⨅ d : ↥(rectPurePolicies A), reachAvoidCost P_c ρ U_forb E (purePolicy d.1) x := fun x ↦ by
    rw [pureConstrainedOptimalValue_def, hEq]
  rw [← (show pureSafeBellmanOp P_c ρ U_forb E p = rectPureBellmanOp P_c ρ A by
    ext V i; rw [pureSafeBellmanOp_def, rectPureBellmanOp_def, hEq]),
    ← (funext fun i : ↥H ↦ hVal i.1)] at hspec
  obtain ⟨hfp, ⟨dStar, _, hdSafe, hdEq⟩, hiter, hG, hsSup⟩ := hspec
  refine ⟨hfp, ⟨dStar, hdSafe, fun x ↦ (hdEq x).trans (hVal x).symm⟩, hiter,
    by simpa only [hEq] using hG, fun i ↦ ?_⟩
  change pureConstrainedOptimalValue P_c ρ U_forb E p i.1 = _
  rw [hVal i.1]; simpa only [hEq] using hsSup i
end PolicySelectionBellman

/-! ### Section IX.B: Non-Rectangularity Counterexample for Global `Π_p` -/

section NonrectangularCounterexample

private def cexTwoPointPMF (a b : Fin 4) (hab : a ≠ b) : PMF (Fin 4) :=
  ⟨fun y ↦ if y = a ∨ y = b then (1 / 2 : ℝ≥0∞) else 0, by
    have hsum : (∑ y : Fin 4, if y = a ∨ y = b then (1 / 2 : ℝ≥0∞) else 0) = 1 := by
      rw [show (∑ y : Fin 4, if y = a ∨ y = b then (1 / 2 : ℝ≥0∞) else 0) =
          ∑ y ∈ ({a, b} : Finset (Fin 4)), (1 / 2 : ℝ≥0∞) by
            rw [← Finset.sum_filter]; congr; ext; simp, Finset.sum_pair hab]
      exact ENNReal.add_halves 1
    simpa only [hsum] using
      hasSum_fintype (fun y : Fin 4 ↦ if y = a ∨ y = b then (1 / 2 : ℝ≥0∞) else 0)⟩

private lemma cexTwoPointPMF_toReal (a b y : Fin 4) (hab : a ≠ b) :
    (cexTwoPointPMF a b hab y).toReal = if y = a ∨ y = b then 1 / 2 else 0 := by
  change (if y = a ∨ y = b then (1 / 2 : ℝ≥0∞) else 0).toReal = _; split_ifs <;> norm_num

private def cexPc : Fin 4 → Bool → PMF (Fin 4)
  | 0, false => PMF.pure 1 | 0, true => cexTwoPointPMF 1 2 (by decide)
  | 1, false => PMF.pure 3 | 1, true => cexTwoPointPMF 2 3 (by decide)
  | 2, _ => PMF.pure 2 | 3, _ => PMF.pure 3

private def cexRho : Bool → Fin 4 → ℝ | false, 0 => 8 | false, 1 => 10 | _, _ => 0
private abbrev cexU : Set (Fin 4) := {2}
private abbrev cexE : Set (Fin 4) := {3}
private abbrev cexH : Set (Fin 4) := (cexU ∪ cexE)ᶜ
private abbrev cexH0 : ↥cexH := ⟨0, by decide⟩
private abbrev cexH1 : ↥cexH := ⟨1, by decide⟩
private lemma cexRho_nonneg (u : Bool) (x : Fin 4) : 0 ≤ cexRho u x := by
  cases u <;> fin_cases x <;> norm_num [cexRho]
private lemma cexH_cases (i : ↥cexH) : i = cexH0 ∨ i = cexH1 := by
  rcases i with ⟨x, hx⟩; fin_cases x <;>
    [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (hx (Set.mem_union_left _ rfl));
      exact False.elim (hx (Set.mem_union_right _ rfl))]
private lemma sum_cexH {M : Type*} [AddCommMonoid M] (f : ↥cexH → M) :
    ∑ j : ↥cexH, f j = f cexH0 + f cexH1 := by
  rw [show (Finset.univ : Finset ↥cexH) = {cexH0, cexH1} by ext i; simp [cexH_cases i],
    Finset.sum_pair (by decide : cexH0 ≠ cexH1)]

private lemma cex_isTransientOn (π : Policy (Fin 4) Bool) :
    IsTransientOn (inducedTransition cexPc π) cexH := by
  let P := inducedTransition cexPc π
  have hcol0 : ∀ x : Fin 4, transitionMatrix P x 0 = 0 := fun x ↦ by
    rw [transitionMatrix_apply, inducedTransition_toReal_eq_sum, Fintype.sum_bool]
    fin_cases x <;> simp [cexPc, PMF.pure_apply, cexTwoPointPMF_toReal]
  have hcol1 : ∀ x : Fin 4, x ≠ 0 → transitionMatrix P x 1 = 0 := fun x hx ↦ by
    rw [transitionMatrix_apply, inducedTransition_toReal_eq_sum, Fintype.sum_bool]
    fin_cases x
    · exact False.elim (hx rfl)
    · simp [cexPc, PMF.pure_apply, cexTwoPointPMF_toReal]
    · simp [cexPc, PMF.pure_apply]
    · simp [cexPc, PMF.pure_apply]
  have hsq : ∀ (x : Fin 4) (j : ↥cexH), (transitionMatrix P ^ 2) x j.1 = 0 := fun x j ↦ by
    rw [sq, Matrix.mul_apply]; rcases cexH_cases j with rfl | rfl
    · exact Finset.sum_eq_zero fun y _ ↦ by rw [show cexH0.1 = 0 from rfl, hcol0 y, mul_zero]
    · refine Finset.sum_eq_zero fun y _ ↦ ?_; rw [show cexH1.1 = 1 from rfl]
      by_cases hy : y = 0 <;> [rw [hy, hcol0 x, zero_mul]; rw [hcol1 y hy, mul_zero]]
  rw [isTransientOn_iff]; intro i _
  have hsub : {ω : ℕ → Fin 4 | ∃ᶠ t in atTop, ω t ∈ cexH} ⊆
      ⋃ m : ℕ, ⋃ j : ↥cexH, {ω : ℕ → Fin 4 | ω (m + 2) = j.1} := fun ω hfreq ↦ by
    obtain ⟨t, ht2, htH⟩ := Filter.Frequently.forall_exists_of_atTop hfreq 2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht2; rw [Nat.add_comm 2 m] at htH
    exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨⟨ω (m + 2), htH⟩, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ measure_iUnion_null fun j ↦
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 ?_)
  rw [chainPointLaw_real_eval_eq_transitionMatrix_pow, pow_add, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun y _ ↦ by rw [hsq y j, mul_zero]

private lemma cex_taboo_entries (π : Policy (Fin 4) Bool) :
    mdpTabooMatrix cexPc cexH π cexH0 cexH0 = 0 ∧
    mdpTabooMatrix cexPc cexH π cexH0 cexH1 = 1 - (π 0 true).toReal / 2 ∧
    mdpTabooMatrix cexPc cexH π cexH1 cexH0 = 0 ∧
    mdpTabooMatrix cexPc cexH π cexH1 cexH1 = 0 := by
  have hfalse : (π 0 false).toReal = 1 - (π 0 true).toReal := by
    have h := sum_policyMatrix_row π 0
    rw [Fintype.sum_bool, policyMatrix_apply, policyMatrix_apply] at h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mdpTabooMatrix_apply_sum, Fintype.sum_bool, policyMatrix_apply, policyMatrix_apply] <;>
    simp only [cexPc, PMF.pure_apply, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_one,
      ENNReal.toReal_zero, cexTwoPointPMF_toReal, or_false, hfalse] <;> ring

private lemma cex_safety_and_cost (π : Policy (Fin 4) Bool) :
    safetyFun cexPc cexU cexE π 0 =
      (π 0 true).toReal / 2 + (1 - (π 0 true).toReal / 2) * ((π 1 true).toReal / 2) ∧
    safetyFun cexPc cexU cexE π 1 = (π 1 true).toReal / 2 ∧
    reachAvoidCost cexPc cexRho cexU cexE π 0 = 8 * (1 - (π 0 true).toReal) +
      (1 - (π 0 true).toReal / 2) * (10 * (1 - (π 1 true).toReal)) ∧
    reachAvoidCost cexPc cexRho cexU cexE π 1 = 10 * (1 - (π 1 true).toReal) := by
  obtain ⟨h00, h01, h10, h11⟩ := cex_taboo_entries π
  have hfalse : ∀ x : Fin 4, (π x false).toReal = 1 - (π x true).toReal := fun x ↦ by
    have h := sum_policyMatrix_row π x
    rw [Fintype.sum_bool, policyMatrix_apply, policyMatrix_apply] at h; linarith
  have hQsq : mdpTabooMatrix cexPc cexH π ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, sum_cexH, Matrix.zero_apply]
    rcases cexH_cases i with rfl | rfl <;> rcases cexH_cases j with rfl | rfl <;>
      simp only [h00, h01, h10, h11, mul_zero, zero_mul, add_zero]
  have hG : ∀ v : ↥cexH → ℝ, (mdpGreenOp cexPc cexH π *ᵥ v) cexH0 =
      v cexH0 + (1 - (π 0 true).toReal / 2) * v cexH1 ∧
      (mdpGreenOp cexPc cexH π *ᵥ v) cexH1 = v cexH1 := fun v ↦ by
    rw [show mdpGreenOp cexPc cexH π = 1 + mdpTabooMatrix cexPc cexH π by
      ext i j; rw [mdpGreenOp_apply, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega)
        rw [pow_add, hQsq, zero_mul, Matrix.zero_apply],
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, Matrix.add_apply],
      Matrix.add_mulVec, Matrix.one_mulVec]
    refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_cexH, h00, h01,
      h10, h11, zero_mul, zero_add, add_zero]
  have hT := (cex_isTransientOn π).isTabooTransientOn
  have hS := (lemma_matrixSafety_of_isTabooTransientOn cexPc (by simp) π hT).1
  have hV := reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (P_c := cexPc) (ρ := cexRho) hT
    (by rintro u x (rfl | rfl) <;> cases u <;> rfl)
  have hu : (Finset.univ : Finset ↥cexU) = {⟨2, rfl⟩} := by ext ⟨y, _⟩; simp
  have hK : forbiddenStepVec cexPc cexU cexH π cexH0 = (π 0 true).toReal / 2 ∧
      forbiddenStepVec cexPc cexU cexH π cexH1 = (π 1 true).toReal / 2 := by
    refine ⟨?_, ?_⟩ <;> rw [forbiddenStepVec_eq_sum, Fintype.sum_bool, hu, Finset.sum_singleton,
      Finset.sum_singleton] <;> simp only [policyMatrix_apply, cexPc, cexTwoPointPMF_toReal,
      PMF.pure_apply, Fin.reduceEq, or_true, true_or, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
      add_zero] <;> ring
  have hR : stageCostVec cexRho cexH π cexH0 = 8 * (1 - (π 0 true).toReal) ∧
      stageCostVec cexRho cexH π cexH1 = 10 * (1 - (π 1 true).toReal) := by
    refine ⟨?_, ?_⟩ <;>
      rw [stageCostVec_apply, Fintype.sum_bool, policyMatrix_apply, policyMatrix_apply] <;>
      simp only [cexRho, hfalse] <;> ring
  exact ⟨(congrFun hS cexH0).trans (by rw [(hG _).1, hK.1, hK.2]),
    (congrFun hS cexH1).trans (by rw [(hG _).2, hK.2]),
    (congrFun hV cexH0).trans (by rw [(hG _).1, hR.1, hR.2]),
    (congrFun hV cexH1).trans (by rw [(hG _).2, hR.2])⟩

private lemma cex_mem_pureSafe_iff (d : Fin 4 → Bool) :
    d ∈ pureSafePolicies cexPc cexU cexE (1 / 2) ↔ ¬(d 0 = true ∧ d 1 = true) := by
  rw [mem_pureSafePolicies_iff, mem_safePolicies_iff]
  obtain ⟨hS0, hS1, _, _⟩ := cex_safety_and_cost (purePolicy d)
  have hp : ∀ x : Fin 4, (purePolicy d x true).toReal = if d x = true then 1 else 0 := fun x ↦ by
    rw [purePolicy_apply, PMF.pure_apply]; cases d x <;> simp
  rw [hp 0, hp 1] at hS0; rw [hp 1] at hS1
  refine ⟨fun h ⟨hd0, hd1⟩ ↦ ?_, fun hnot x hx ↦ ?_⟩
  · have h0 := h 0 cexH0.2; rw [hS0] at h0; simp only [hd0, hd1, ↓reduceIte] at h0; norm_num at h0
  · rcases cexH_cases ⟨x, hx⟩ with heq | heq
    · obtain rfl : x = 0 := congrArg Subtype.val heq
      rw [hS0]; cases hd0 : d 0 <;> cases hd1 : d 1 <;> simp_all
    · obtain rfl : x = 1 := congrArg Subtype.val heq; rw [hS1]; cases hd1 : d 1 <;> simp

private lemma cex_pureSafeBellmanOp_eq_zero_of_apply_one_eq_zero {V : ↥cexH → ℝ}
    (hV1 : V cexH1 = 0) : pureSafeBellmanOp cexPc cexRho cexU cexE (1 / 2) V = 0 := by
  let dA : Fin 4 → Bool := fun x ↦ decide (x = 0); let dB : Fin 4 → Bool := fun x ↦ decide (x = 1)
  have hdA : dA ∈ pureSafePolicies cexPc cexU cexE (1 / 2) :=
    (cex_mem_pureSafe_iff _).2 (by decide)
  have hdB : dB ∈ pureSafePolicies cexPc cexU cexE (1 / 2) :=
    (cex_mem_pureSafe_iff _).2 (by decide)
  have : Nonempty ↥(pureSafePolicies cexPc cexU cexE (1 / 2)) := ⟨⟨dA, hdA⟩⟩
  ext i; rw [pureSafeBellmanOp_def, Pi.zero_apply]
  have hQ0 : ∀ π : Policy (Fin 4) Bool, (mdpTabooMatrix cexPc cexH π *ᵥ V) i = 0 := fun π ↦ by
    obtain ⟨h00, _, h10, _⟩ := cex_taboo_entries π
    rw [Matrix.mulVec, dotProduct, sum_cexH, hV1, mul_zero, add_zero]
    rcases cexH_cases i with rfl | rfl <;> simp only [h00, h10, zero_mul]
  have hnn : ∀ d : ↥(pureSafePolicies cexPc cexU cexE (1 / 2)),
      0 ≤ (stageCostVec cexRho cexH (purePolicy d.1) +
        mdpTabooMatrix cexPc cexH (purePolicy d.1) *ᵥ V) i := fun d ↦ by
    rw [Pi.add_apply, hQ0, add_zero]; exact stageCostVec_nonneg cexRho_nonneg cexH _ i
  have heval : ∀ {d : Fin 4 → Bool} (hd : d ∈ pureSafePolicies cexPc cexU cexE (1 / 2)),
      cexRho (d i.1) i.1 = 0 → (⨅ d' : ↥(pureSafePolicies cexPc cexU cexE (1 / 2)),
        (stageCostVec cexRho cexH (purePolicy d'.1) +
          mdpTabooMatrix cexPc cexH (purePolicy d'.1) *ᵥ V) i) = 0 := fun {d} hd h0 ↦ by
    refine le_antisymm
      ((ciInf_le ⟨0, by rintro _ ⟨d', rfl⟩; exact hnn d'⟩ ⟨d, hd⟩).trans_eq ?_) (le_ciInf hnn)
    rw [Pi.add_apply, hQ0, add_zero, stageCostVec_apply, Fintype.sum_bool]
    cases hd_i : d i.1 <;>
      simp [policyMatrix_apply, purePolicy_apply, PMF.pure_apply, hd_i, hd_i ▸ h0]
  rcases cexH_cases i with rfl | rfl <;> [exact heval hdA rfl; exact heval hdB rfl]

/-- **Section IX.B non-rectangularity counterexample**
(`\label{eq.BellmanEquationcompact0}`, `\label{Eq.IterativeBellaman}`,
`\label{Eq.ValueSupremumFormula}`): on a 4-state (`Fin 4`), 2-action (`Bool`) reach-avoid MDP
with disjoint absorbing terminal sets `U_forb = {2}` and `E = {3}`, nonnegative stage costs
vanishing on `U_forb ∪ E`, all stationary policies transient on `H = (U_forb ∪ E)ᶜ = {0, 1}`,
and `p = 1 / 2`, the optimal safety-constrained value on `H` is `(5, 0)`, yet `pureSafeBellmanOp`
maps `(5, 0)` to `(0, 0)`, value iteration from `V₀ = 0` remains identically `0`, and the LP
supremum at `0` over `pureSafePolicies` is `0 ≠ 5`. -/
theorem discrepancy_policySelection_nonrectangular :
    ∃ (P_c : Fin 4 → Bool → PMF (Fin 4)) (ρ : Bool → Fin 4 → ℝ),
      let U_forb : Set (Fin 4) := {2}; let E : Set (Fin 4) := {3}; let H := (U_forb ∪ E)ᶜ
      let h₁ : ↥H := ⟨0, by decide⟩; let p : ℝ := 1 / 2
      Disjoint U_forb E ∧ (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy (Fin 4) Bool, ∀ i : Fin 4,
        reachAvoidCost P_c ρ U_forb E π i = stoppedCost P_c ρ E π i) ∧
      (∀ π : Policy (Fin 4) Bool, IsTransientOn (inducedTransition P_c π) H) ∧
      (pureSafePolicies P_c U_forb E p).Nonempty ∧ (0 ≤ p ∧ p ≤ 1) ∧
      (pureConstrainedOptimalValue P_c ρ U_forb E p 0 = 5 ∧
        pureConstrainedOptimalValue P_c ρ U_forb E p 1 = 0 ∧
        constrainedOptimalValue P_c ρ U_forb E p 0 = 5) ∧
      pureSafeBellmanOp P_c ρ U_forb E p
        (fun i : ↥H ↦ pureConstrainedOptimalValue P_c ρ U_forb E p i.1) h₁ = 0 ∧
      (∀ n : ℕ, (pureSafeBellmanOp P_c ρ U_forb E p)^[n] 0 = 0) ∧
      sSup {v : ℝ | ∃ V : ↥H → ℝ,
        (∀ d ∈ pureSafePolicies P_c U_forb E p,
          mdpLaplacian P_c H (purePolicy d) *ᵥ V ≤ stageCostVec ρ H (purePolicy d)) ∧
        V h₁ = v} = 0 := by
  let dA : Fin 4 → Bool := fun x ↦ decide (x = 0); let dB : Fin 4 → Bool := fun x ↦ decide (x = 1)
  have hdA : dA ∈ pureSafePolicies cexPc cexU cexE (1 / 2) :=
    (cex_mem_pureSafe_iff _).2 (by decide)
  have hdB : dB ∈ pureSafePolicies cexPc cexU cexE (1 / 2) :=
    (cex_mem_pureSafe_iff _).2 (by decide)
  have : Nonempty ↥(pureSafePolicies cexPc cexU cexE (1 / 2)) := ⟨⟨dA, hdA⟩⟩
  have : Nonempty ↥(safePolicies cexPc cexU cexE (1 / 2)) :=
    ⟨⟨purePolicy dA, (mem_pureSafePolicies_iff _ _ _ _ _).1 hdA⟩⟩
  have hpure1 : pureConstrainedOptimalValue cexPc cexRho cexU cexE (1 / 2) 1 = 0 := by
    rw [pureConstrainedOptimalValue_def]
    refine le_antisymm
      ((ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact reachAvoidCost_nonneg _ cexRho_nonneg _ _ _ 1⟩
        ⟨dB, hdB⟩).trans_eq ?_) (le_ciInf fun d ↦ reachAvoidCost_nonneg _ cexRho_nonneg _ _ _ 1)
    rw [(cex_safety_and_cost (purePolicy dB)).2.2.2]
    dsimp only [dB]; simp [purePolicy_apply, PMF.pure_apply]
  refine ⟨cexPc, cexRho, by simp, cexRho_nonneg, by rintro u x (rfl | rfl) <;> cases u <;> rfl,
    fun π i ↦ reachAvoidCost_eq_stoppedCost_target_of_absorbing_forbidden cexPc
      (by rintro x rfl u; rfl) (by rintro u x rfl; cases u <;> rfl)
      (by rintro u x rfl; cases u <;> rfl) π i, cex_isTransientOn, ⟨dA, hdA⟩, by norm_num, ?_,
    congrFun (cex_pureSafeBellmanOp_eq_zero_of_apply_one_eq_zero hpure1) cexH0,
    fun n ↦ Nat.rec rfl (fun _ ih ↦ by
      rw [Function.iterate_succ_apply', ih]
      exact cex_pureSafeBellmanOp_eq_zero_of_apply_one_eq_zero rfl) n, ?_⟩
  · have hcost_dA : reachAvoidCost cexPc cexRho cexU cexE (purePolicy dA) 0 = 5 := by
      rw [(cex_safety_and_cost (purePolicy dA)).2.2.1]
      dsimp only [dA]; simp [purePolicy_apply, PMF.pure_apply]; norm_num
    have hcov0 : constrainedOptimalValue cexPc cexRho cexU cexE (1 / 2) 0 = 5 := by
      rw [constrainedOptimalValue_def]
      refine le_antisymm ((ciInf_le ⟨0, by
          rintro _ ⟨q, rfl⟩; exact reachAvoidCost_nonneg _ cexRho_nonneg _ _ _ 0⟩
        ⟨purePolicy dA, (mem_pureSafePolicies_iff _ _ _ _ _).1 hdA⟩).trans_eq hcost_dA)
        (le_ciInf fun q ↦ ?_)
      obtain ⟨hS0, _, hV0, _⟩ := cex_safety_and_cost q.1
      have h0 := (mem_safePolicies_iff _ _ _ _ _).1 q.2 0 cexH0.2; rw [hS0] at h0; rw [hV0]
      have ha1 : (q.1 0 true).toReal ≤ 1 := by
        simpa only [policyMatrix_apply] using policyMatrix_le_one q.1 0 true
      nlinarith [ENNReal.toReal_nonneg (a := q.1 0 true), ENNReal.toReal_nonneg (a := q.1 1 true)]
    refine ⟨le_antisymm ?_ (hcov0 ▸ constrainedOptimalValue_le_pureConstrainedOptimalValue
      cexPc cexRho_nonneg _ _ (1 / 2) 0 ⟨dA, hdA⟩), hpure1, hcov0⟩
    rw [pureConstrainedOptimalValue_def]
    exact (ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact reachAvoidCost_nonneg _ cexRho_nonneg _ _ _ 0⟩
      ⟨dA, hdA⟩).trans_eq hcost_dA
  · let S0 : Set ℝ := {v | ∃ V : ↥cexH → ℝ, (∀ d ∈ pureSafePolicies cexPc cexU cexE (1 / 2),
        mdpLaplacian cexPc cexH (purePolicy d) *ᵥ V ≤ stageCostVec cexRho cexH (purePolicy d)) ∧
      V cexH0 = v}
    have h0_mem : (0 : ℝ) ∈ S0 :=
      ⟨0, fun d _ ↦ by rw [Matrix.mulVec_zero]; exact stageCostVec_nonneg cexRho_nonneg _ _, rfl⟩
    have hub : ∀ v ∈ S0, v ≤ 0 := by
      rintro v ⟨V, hV, rfl⟩
      have hB := hV dB hdB cexH1; obtain ⟨_, _, hB10, hB11⟩ := cex_taboo_entries (purePolicy dB)
      rw [mdpLaplacian_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, sum_cexH, hB10, hB11,
        stageCostVec_apply, Fintype.sum_bool] at hB
      dsimp only [dB, cexH1] at hB
      simp only [cexRho, policyMatrix_apply, purePolicy_apply, PMF.pure_apply] at hB
      have hV1 : V cexH1 ≤ 0 := by norm_num at hB; linarith
      have hA := hV dA hdA cexH0; obtain ⟨hA00, hA01, _, _⟩ := cex_taboo_entries (purePolicy dA)
      rw [mdpLaplacian_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct, sum_cexH, hA00, hA01,
        stageCostVec_apply, Fintype.sum_bool] at hA
      dsimp only [dA, cexH0] at hA
      simp only [cexRho, policyMatrix_apply, purePolicy_apply, PMF.pure_apply] at hA
      norm_num at hA; linarith
    exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hub) (le_csSup ⟨0, hub⟩ h0_mem)
end NonrectangularCounterexample

/-! ### Section IX.B: Infinite-Carrier Counterexamples for Lemma 4 and Safe DP -/

section InfiniteLemma4Counterexamples

private theorem ennreal_hasSum_toReal_ps {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

private def natBranchPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 3 then ENNReal.ofReal (1 / 2) else 0) +
      (if y = 0 then ENNReal.ofReal (1 / 4) else 0) +
      if y = 1 then ENNReal.ofReal (1 / 4) else 0, by
    have h1 : HasSum (fun y : ℕ ↦ if y = n + 3 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have h2 : HasSum (fun y : ℕ ↦ if y = 0 then ENNReal.ofReal (1 / 4) else 0)
        (ENNReal.ofReal (1 / 4)) := hasSum_ite_eq _ _
    have h3 : HasSum (fun y : ℕ ↦ if y = 1 then ENNReal.ofReal (1 / 4) else 0)
        (ENNReal.ofReal (1 / 4)) := hasSum_ite_eq _ _
    have hone : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 4) +
        ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hone ▸ (h1.add h2).add h3⟩

private lemma natBranchPMF_succ (n : ℕ) :
    natBranchPMF n (n + 3) = ENNReal.ofReal (1 / 2) := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp

private lemma natBranchPMF_zero (n : ℕ) :
    natBranchPMF n 0 = ENNReal.ofReal (1 / 4) := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp

private lemma natBranchPMF_eq_zero {n y : ℕ} (hy1 : y ≠ n + 3) (hy2 : y ≠ 0) (hy3 : y ≠ 1) :
    natBranchPMF n y = 0 := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp [hy1, hy2, hy3]

private abbrev nbU : Set ℕ := {0}
private abbrev nbE : Set ℕ := {1}
private abbrev nbH : Set ℕ := (nbU ∪ nbE)ᶜ

private lemma nbH_ge_two {y : ℕ} (hy : y ∈ nbH) : 2 ≤ y := by
  simp only [nbH, nbU, nbE, Set.mem_compl_iff, Set.mem_union,
    Set.mem_singleton_iff, not_or] at hy
  omega

private def natBranchPc : ℕ → Unit → PMF ℕ :=
  fun x _ ↦ if x ≤ 1 then PMF.pure x else natBranchPMF (x - 2)

private def natBranchPi : Policy ℕ Unit := purePolicy (fun _ ↦ ())

private lemma natBranch_tabooKernelPow (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 2) = natBranchPMF n) :
    ∀ (t a : ℕ) (j : ↥nbH),
      tabooKernelPow P nbH t ⟨a + 2, by simp [nbH, nbU, nbE]⟩ j =
        if j.1 = a + 2 + t then (1 / 2 : ℝ) ^ t else 0 := by
  intro t
  induction t with
  | zero =>
    intro a j
    rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 2
    · have hj : (⟨a + 2, by simp [nbH, nbU, nbE]⟩ : ↥nbH) = j := Subtype.ext hja.symm
      subst hj; simp
    · have hj : (⟨a + 2, by simp [nbH, nbU, nbE]⟩ : ↥nbH) ≠ j :=
        fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j
    rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥nbH, m ≠ ⟨a + 3, by simp [nbH, nbU, nbE]⟩ →
        (P (a + 2) m.1).toReal * tabooKernelPow P nbH t m j = 0 := fun m hm ↦ by
      have hm_mem := m.2
      simp only [nbH, nbU, nbE, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
        not_or] at hm_mem
      have hma : m.1 ≠ a + 3 := fun h ↦ hm (Subtype.ext h)
      rw [hstep a, natBranchPMF_eq_zero hma hm_mem.1 hm_mem.2, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_single ⟨a + 3, by simp [nbH, nbU, nbE]⟩ hsingle, hstep a, natBranchPMF_succ,
      ENNReal.toReal_ofReal (by norm_num), ih (a + 1) j]
    by_cases hja : j.1 = a + 2 + (t + 1)
    · have hja' : a + 2 + (t + 1) = a + 1 + 2 + t := by omega
      simp [hja, ← hja', pow_succ']
    · have hja' : j.1 ≠ a + 1 + 2 + t := by omega
      simp [hja, hja']

private lemma nat_ae_stay_absorbing_ps (P : ℕ → PMF ℕ) {S : Set ℕ}
    (habs : ∀ x ∈ S, P x = PMF.pure x) (x : ℕ) :
    ∀ᵐ w ∂chainPointLaw P x, ∀ s t : ℕ, s ≤ t → w s ∈ S → w t ∈ S := by
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
  by_cases hst : s ≤ t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
    have hnull : chainPointLaw P x {w | w s ∈ S ∧ w (s + m) ∉ S} = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        let A : Set (ℕ → ℕ) := {w | w s ∈ S}
        have hAm : MeasurableSet[pathFiltration ℕ (s + m)] A :=
          (pathFiltration ℕ).mono (Nat.le_add_right s m) _
            ((adapted_coord ℕ s) (DiscreteMeasurableSpace.forall_measurableSet S))
        have hsub : {w : ℕ → ℕ | w s ∈ S ∧ w (s + (m + 1)) ∉ S} ⊆
            {w | w s ∈ S ∧ w (s + m) ∉ S} ∪
              ⋃ j ∈ Sᶜ, A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m + 1) = j} := by
          intro w hw
          by_cases hsm : w (s + m) ∈ S
          · exact Or.inr (Set.mem_biUnion hw.2 ⟨⟨hw.1, hsm⟩, rfl⟩)
          · exact Or.inl ⟨hw.1, hsm⟩
        refine measure_mono_null hsub (measure_union_null ih ?_)
        refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_
        have hBm : MeasurableSet[pathFiltration ℕ (s + m)] (A ∩ {w | w (s + m) ∈ S}) :=
          hAm.inter ((adapted_coord ℕ (s + m)) (DiscreteMeasurableSpace.forall_measurableSet S))
        rw [chainPointLaw_def, chainLaw_inter_eval_succ _ P hBm j]
        refine tsum_eq_zero_iff.2 fun y ↦ ?_
        by_cases hyS : y ∈ S
        · have hjy : j ≠ y := fun h ↦ hj (h ▸ hyS)
          simp [habs y hyS, PMF.pure_apply, hjy]
        · have hemp : A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m) = y} = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2; exact hyS (h2 ▸ h1.2)
          rw [hemp, measure_empty, zero_mul]
    have hset : {w : ℕ → ℕ | ¬(s ≤ s + m → w s ∈ S → w (s + m) ∈ S)} =
        {w | w s ∈ S ∧ w (s + m) ∉ S} := by
      ext w; simp only [Set.mem_ofPred_eq]; push Not
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_add_right s m, h⟩⟩
    exact ae_iff.2 (by rwa [hset])
  · exact Eventually.of_forall fun _ h ↦ False.elim (hst h)

private lemma natBranch_props :
    Disjoint nbU nbE ∧
    IsTransientOn (inducedTransition natBranchPc natBranchPi) nbH ∧
    (∀ i : ↥nbH, Summable (mdpGreenKernel natBranchPc nbH natBranchPi i)) ∧
    (∀ j : ↥nbH, forbiddenStepVec natBranchPc nbU nbH natBranchPi j = 1 / 4) ∧
    (∀ (a : ℕ) (m : ↥nbH),
      mdpTabooMatrix natBranchPc nbH natBranchPi ⟨a + 2, by simp [nbH, nbU, nbE]⟩ m =
        if m.1 = a + 3 then 1 / 2 else 0) ∧
    safetyFun natBranchPc nbU nbE natBranchPi 2 = 1 / 2 := by
  classical
  have hUE : Disjoint nbU nbE := by simp [nbU, nbE]
  have hP01 : ∀ x ∈ nbU ∪ nbE, inducedTransition natBranchPc natBranchPi x = PMF.pure x := by
    intro x hx
    have hxle : x ≤ 1 := by
      rcases hx with hx | hx <;> simp only [nbU, nbE, Set.mem_singleton_iff] at hx <;> omega
    dsimp only [natBranchPi]; rw [inducedTransition_purePolicy]; simp [natBranchPc, hxle]
  have hPn : ∀ n : ℕ, inducedTransition natBranchPc natBranchPi (n + 2) = natBranchPMF n := by
    intro n; dsimp only [natBranchPi]; rw [inducedTransition_purePolicy]; simp [natBranchPc]
  have hTab := natBranch_tabooKernelPow (inducedTransition natBranchPc natBranchPi) hPn
  have hprob_lt : ∀ a t : ℕ,
      (chainPointLaw (inducedTransition natBranchPc natBranchPi) (a + 2)).real
        {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w} = (1 / 2 : ℝ) ^ t := fun a t ↦ by
    let S : ↥nbH → Set (ℕ → ℕ) :=
      fun j ↦ {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w ∧ w t = j.1}
    have hdisj : Pairwise (Disjoint on S) := fun _ _ hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
    have hmeas : ∀ j : ↥nbH, MeasurableSet (S j) := fun j ↦
      ((pathFiltration ℕ).le t _ ((isStoppingTime_firstHitTime _).measurableSet_gt t)).inter
        ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
    have hun : {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w} =
        ⋃ j : ↥nbH, S j := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hne : ∑' j : ↥nbH,
        chainPointLaw (inducedTransition natBranchPc natBranchPi) (a + 2) (S j) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
    have hhas := ennreal_hasSum_toReal_ps hne
    have hterm : ∀ j : ↥nbH,
        (chainPointLaw (inducedTransition natBranchPc natBranchPi) (a + 2) (S j)).toReal =
          tabooKernelPow (inducedTransition natBranchPc natBranchPi) nbH t
            ⟨a + 2, by simp [nbH, nbU, nbE]⟩ j := fun j ↦ by
      rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
      simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, nbH, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
      exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
    simp_rw [hterm] at hhas
    rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]
    simp_rw [hTab t a]
    rw [tsum_eq_single ⟨a + 2 + t, by
        simp only [nbH, nbU, nbE, Set.mem_compl_iff, Set.mem_union,
          Set.mem_singleton_iff, not_or]; omega⟩
      fun j hj ↦ ite_eq_right (fun h ↦ hj (Subtype.ext h))]
    simp
  have hsum_lt : ∀ i : ↥nbH, Summable fun t : ℕ ↦
      (chainPointLaw (inducedTransition natBranchPc natBranchPi) i.1).real
        {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w} := fun i ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (nbH_ge_two i.2)
    have heq : (fun t : ℕ ↦ (chainPointLaw (inducedTransition natBranchPc natBranchPi) i.1).real
        {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w}) = fun t ↦ (1 / 2 : ℝ) ^ t :=
      funext fun t ↦ by rw [ha, hprob_lt a t]
    rw [heq]; exact summable_geometric_two
  have hTT : IsTabooTransientOn (inducedTransition natBranchPc natBranchPi) nbH := by
    rw [isTabooTransientOn_iff]; intro x hx
    have hlim : Tendsto (fun t : ℕ ↦
        (chainPointLaw (inducedTransition natBranchPc natBranchPi) x).real
          {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w}) atTop (𝓝 0) :=
      (hsum_lt ⟨x, hx⟩).tendsto_atTop_zero
    have hle : ∀ t : ℕ, (chainPointLaw (inducedTransition natBranchPc natBranchPi) x).real
        {w | ∀ s : ℕ, w s ∈ nbH} ≤
        (chainPointLaw (inducedTransition natBranchPc natBranchPi) x).real
          {w | (t : WithTop ℕ) < firstHitTime (nbU ∪ nbE) w} := fun t ↦
      measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s
    have h0 : (chainPointLaw (inducedTransition natBranchPc natBranchPi) x).real
        {w | ∀ s : ℕ, w s ∈ nbH} = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hTrans : IsTransientOn (inducedTransition natBranchPc natBranchPi) nbH := by
    rw [isTransientOn_iff]; intro x _
    have hae := nat_ae_stay_absorbing_ps (inducedTransition natBranchPc natBranchPi) hP01 x
    have hsub : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ nbH} ⊆
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ nbH} ∪
          {w | ∃ s t : ℕ, s ≤ t ∧ w s ∈ nbU ∪ nbE ∧ w t ∉ nbU ∪ nbE} := by
      intro w hw
      by_cases hstay : ∀ s t : ℕ, s ≤ t → w s ∈ nbU ∪ nbE → w t ∈ nbU ∪ nbE
      · by_cases hs0 : ∃ s : ℕ, w s ∈ nbU ∪ nbE
        · obtain ⟨s, hs⟩ := hs0
          obtain ⟨t, hts, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw s
          exact False.elim (htH (hstay s t hts hs))
        · exact Or.inl ⟨0, fun t _ htUE ↦ hs0 ⟨t, htUE⟩⟩
      · right; push Not at hstay; exact hstay
    have hstay_null : chainPointLaw (inducedTransition natBranchPc natBranchPi) x
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ nbH} = 0 := by
      have hun_sub : {w : ℕ → ℕ | ∃ s : ℕ, ∀ t ≥ s, w t ∈ nbH} ⊆
          ⋃ s : ℕ, ⋃ j : ↥nbH, {w | w s = j.1} ∩
            {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ nbH}} := by
        rintro w ⟨s, hs⟩
        refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨w s, hs s le_rfl⟩, rfl, ?_⟩⟩
        intro t; rw [pathShift_apply]; exact hs (t + s) (Nat.le_add_left s t)
      refine measure_mono_null hun_sub
        (measure_iUnion_null fun s ↦ measure_iUnion_null fun j ↦ ?_)
      have hBm : MeasurableSet {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ nbH} := by
        rw [show {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ nbH} = ⋂ t : ℕ, (fun f : ℕ → ℕ ↦ f t) ⁻¹' nbH by
          ext u; simp]
        exact MeasurableSet.iInter fun t ↦
          (DiscreteMeasurableSpace.forall_measurableSet nbH).preimage (measurable_pi_apply t)
      change chainPointLaw (inducedTransition natBranchPc natBranchPi) x
        ((fun (t : ℕ) (ω : ℕ → ℕ) ↦ ω t) s ⁻¹' {j.1} ∩
          {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ nbH}}) = 0
      rw [chainPointLaw_inter_shift_pow (inducedTransition natBranchPc natBranchPi) x j.1
        ((adapted_coord ℕ s) (measurableSet_singleton j.1)) (fun _ h ↦ h) hBm,
        (isTabooTransientOn_iff _ _).1 hTT j.1 j.2, mul_zero]
    have hcomp : {w : ℕ → ℕ | ∃ s t : ℕ, s ≤ t ∧ w s ∈ nbU ∪ nbE ∧ w t ∉ nbU ∪ nbE} =
        {w | ¬∀ s t : ℕ, s ≤ t → w s ∈ nbU ∪ nbE → w t ∈ nbU ∪ nbE} := by
      ext w; simp [not_imp]
    exact measure_mono_null hsub (measure_union_null hstay_null (hcomp ▸ ae_iff.1 hae))
  have hsumG : ∀ i : ↥nbH, Summable (mdpGreenKernel natBranchPc nbH natBranchPi i) := fun i ↦
    (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime natBranchPc natBranchPi hTT i).2
      (hsum_lt i)
  have hK : ∀ j : ↥nbH, forbiddenStepVec natBranchPc nbU nbH natBranchPi j = 1 / 4 := fun j ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (nbH_ge_two j.2)
    rw [forbiddenStepVec_eq_tsum_inducedTransition,
      tsum_eq_single ⟨0, Set.mem_singleton 0⟩ fun k hk ↦
        False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2))),
      ha, hPn a, natBranchPMF_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hQ : ∀ (a : ℕ) (m : ↥nbH),
      mdpTabooMatrix natBranchPc nbH natBranchPi ⟨a + 2, by simp [nbH, nbU, nbE]⟩ m =
        if m.1 = a + 3 then 1 / 2 else 0 := fun a m ↦ by
    rw [mdpTabooMatrix_apply, hPn a]
    by_cases hm : m.1 = a + 3
    · rw [ite_eq_left hm, hm, natBranchPMF_succ, ENNReal.toReal_ofReal (by norm_num)]
    · have hm_mem := m.2
      simp only [nbH, nbU, nbE, Set.mem_compl_iff, Set.mem_union,
        Set.mem_singleton_iff, not_or] at hm_mem
      rw [ite_eq_right hm, natBranchPMF_eq_zero hm hm_mem.1 hm_mem.2, ENNReal.toReal_zero]
  have hS2 : safetyFun natBranchPc nbU nbE natBranchPi 2 = 1 / 2 := by
    let s₂ : ↥nbH := ⟨2, by simp [nbH, nbU, nbE]⟩
    change safetyFun natBranchPc nbU nbE natBranchPi s₂.1 = 1 / 2
    rw [safetyFun_eq_tsum_mdpGreenKernel natBranchPc hUE natBranchPi s₂]
    let e : ℕ ≃ ↥nbH := ⟨fun b ↦ ⟨b + 2, by simp [nbH, nbU, nbE]⟩, fun y ↦ y.1 - 2,
      fun _ ↦ by simp, fun ⟨y, hy⟩ ↦ Subtype.ext (by dsimp only; have := nbH_ge_two hy; omega)⟩
    rw [← e.tsum_eq (fun m ↦ mdpGreenKernel natBranchPc nbH natBranchPi s₂ m *
      forbiddenStepVec natBranchPc nbU nbH natBranchPi m)]
    have hG2 : ∀ b : ℕ, mdpGreenKernel natBranchPc nbH natBranchPi s₂ (e b) =
        (1 / 2 : ℝ) ^ b := fun b ↦ by
      rw [mdpGreenKernel_def, greenKernel_def]
      simp_rw [show s₂ = ⟨0 + 2, by simp [nbH, nbU, nbE]⟩ from rfl,
        hTab _ 0 (e b), e, Equiv.coe_fn_mk]
      rw [tsum_eq_single b fun t ht ↦ ite_eq_right (fun h ↦ ht (by omega)),
        ite_eq_left (by omega)]
    have hterm : ∀ b : ℕ, mdpGreenKernel natBranchPc nbH natBranchPi s₂ (e b) *
        forbiddenStepVec natBranchPc nbU nbH natBranchPi (e b) =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ b := fun b ↦ by rw [hG2 b, hK, mul_comm]
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_two]; norm_num
  exact ⟨hUE, hTrans, hsumG, hK, hQ, hS2⟩

private lemma discrepancy_lemma4_part1 :
    ∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit),
      let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1 / 4; let x : ↥H → ℝ := fun j ↦ (1 / 4 : ℝ) * ((2 : ℝ) ^ (j.1 - 2) - 1)
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      (∀ i : ↥H, Summable (mdpGreenKernel P_c H π i)) ∧
      safetyFun P_c U_forb E π 2 = 1 / 2 ∧ π ∉ safePolicies P_c U_forb E p ∧
      ¬ (∃ C : ℝ, ∀ j, |x j| ≤ C) ∧ (∀ j, 0 ≤ x j) ∧
      ∀ j : ↥H, forbiddenStepVec P_c U_forb H π j =
        (p - x j) - ∑' m : ↥H, mdpTabooMatrix P_c H π j m * (p - x m) := by
  obtain ⟨hUE, hTrans, hsumG, hK, hQ, hS2⟩ := natBranch_props
  let x : ↥nbH → ℝ := fun j ↦ (1 / 4 : ℝ) * ((2 : ℝ) ^ (j.1 - 2) - 1)
  have hx_nn : ∀ j : ↥nbH, 0 ≤ x j := fun j ↦
    mul_nonneg (by norm_num) (sub_nonneg.2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hx_unbd : ¬ (∃ C : ℝ, ∀ j : ↥nbH, |x j| ≤ C) := by
    rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C + 1)
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    let j : ↥nbH := ⟨N + 2, by simp [nbH, nbU, nbE]⟩
    have hj_le := hC j
    rw [abs_of_nonneg (hx_nn j)] at hj_le
    have hxj : x j = (1 / 4 : ℝ) * ((2 : ℝ) ^ N - 1) := by dsimp only [x, j]; simp
    linarith
  have hnot : natBranchPi ∉ safePolicies natBranchPc nbU nbE (1 / 4) := fun hmem ↦ by
    have h2 := (mem_safePolicies_iff _ _ _ _ _).1 hmem 2 (by simp [nbU, nbE])
    linarith
  have hslack : ∀ j : ↥nbH, forbiddenStepVec natBranchPc nbU nbH natBranchPi j =
      (1 / 4 - x j) - ∑' m : ↥nbH, mdpTabooMatrix natBranchPc nbH natBranchPi j m *
        (1 / 4 - x m) := fun j ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (nbH_ge_two j.2)
    let ha2 : ↥nbH := ⟨a + 2, by simp [nbH, nbU, nbE]⟩
    let ha3 : ↥nbH := ⟨a + 3, by simp [nbH, nbU, nbE]⟩
    have hj' : j = ha2 := Subtype.ext ha
    rw [hj', hK ha2]
    have hts : (∑' m : ↥nbH, mdpTabooMatrix natBranchPc nbH natBranchPi ha2 m *
          (1 / 4 - x m)) =
        (1 / 2 : ℝ) * (1 / 4 - x ha3) := by
      rw [tsum_eq_single ha3 fun m hm ↦ by
        have hma : m.1 ≠ a + 3 := fun h ↦ hm (Subtype.ext h)
        rw [hQ a m, ite_eq_right hma, zero_mul]]
      rw [hQ a ha3, ite_eq_left rfl]
    rw [hts]
    dsimp only [x, ha2, ha3]
    simp only [Nat.add_sub_cancel, show a + 3 - 2 = a + 1 by omega, pow_succ']
    ring
  exact ⟨natBranchPc, natBranchPi, hUE, hTrans, hsumG, hS2, hnot, hx_unbd, hx_nn, hslack⟩

private lemma discrepancy_lemma4_part2 :
    ∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit),
      let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1
      let M : ↥H → ℝ := fun j ↦
        p * (1 - ∑' m : ↥H, mdpTabooMatrix P_c H π j m) - forbiddenStepVec P_c U_forb H π j
      let basisVec : ↥H → ↥H → ℝ := fun i j ↦
        (if j = i then 1 else 0) - mdpTabooMatrix P_c H π j i
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      π ∈ safePolicies P_c U_forb E p ∧ (∀ j : ↥H, M j = 1 / 4) ∧
      M ∉ PointedCone.hull ℝ (Set.range basisVec) := by
  obtain ⟨hUE, hTrans, _, hK, hQ, _⟩ := natBranch_props
  let M : ↥nbH → ℝ := fun j ↦
    1 * (1 - ∑' m : ↥nbH, mdpTabooMatrix natBranchPc nbH natBranchPi j m) -
      forbiddenStepVec natBranchPc nbU nbH natBranchPi j
  let basisVec : ↥nbH → ↥nbH → ℝ := fun i j ↦
    (if j = i then 1 else 0) - mdpTabooMatrix natBranchPc nbH natBranchPi j i
  have hsafe : natBranchPi ∈ safePolicies natBranchPc nbU nbE 1 :=
    (mem_safePolicies_iff _ _ _ _ _).2 fun i _ ↦ safetyFun_le_one _ _ _ _ i
  have hM_eq : ∀ j : ↥nbH, M j = 1 / 4 := fun j ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (nbH_ge_two j.2)
    have hj' : j = ⟨a + 2, by simp [nbH, nbU, nbE]⟩ := Subtype.ext ha
    dsimp only [M]
    rw [hj', hK ⟨a + 2, _⟩, tsum_eq_single ⟨a + 3, by simp [nbH, nbU, nbE]⟩ fun m hm ↦ by
        have hma : m.1 ≠ a + 3 := fun h ↦ hm (Subtype.ext h)
        rw [hQ a m, ite_eq_right hma],
      hQ a ⟨a + 3, _⟩, ite_eq_left rfl]
    norm_num
  have hnot_cone : M ∉ PointedCone.hull ℝ (Set.range basisVec) := by
    intro hM
    obtain ⟨s, α, _, hs⟩ := (mem_pointedCone_hull_range_finset_iff basisVec M).1 hM
    let N : ℕ := s.sup Subtype.val + 2
    let j₀ : ↥nbH := ⟨N, by
      simp only [nbH, nbU, nbE, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or]
      omega⟩
    have h0 : ∀ i ∈ s, basisVec i j₀ = 0 := fun i hi ↦ by
      have hle : i.1 ≤ s.sup Subtype.val := Finset.le_sup (f := Subtype.val) hi
      have hne_ij : j₀ ≠ i := fun h ↦ by
        have hval := congrArg Subtype.val h
        dsimp only [j₀, N] at hval; omega
      have hne_succ : i.1 ≠ s.sup Subtype.val + 3 := by omega
      have hj₀_eq : j₀ = ⟨s.sup Subtype.val + 2, by simp [nbH, nbU, nbE]⟩ := rfl
      dsimp only [basisVec]
      rw [ite_eq_right hne_ij, hj₀_eq, hQ (s.sup Subtype.val) i, ite_eq_right hne_succ, sub_zero]
    have hval := congrFun hs j₀
    rw [hM_eq j₀, Finset.sum_apply] at hval
    have hsum0 : ∑ i ∈ s, (α i • basisVec i) j₀ = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [Pi.smul_apply, smul_eq_mul, h0 i hi, mul_zero]
    linarith
  exact ⟨natBranchPc, natBranchPi, hUE, hTrans, hsafe, hM_eq, hnot_cone⟩

private def fin3SafetyPMF (u : ℕ) : PMF (Fin 3) :=
  ⟨fun y ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
      if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0, by
    have hsum : (∑ y : Fin 3, if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.reduceEq, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num [show (1 : ℝ) + (u + 1) = u + 2 by ring,
        div_self (by positivity : (u : ℝ) + 2 ≠ 0)]
    simpa only [hsum] using hasSum_fintype
      (fun y : Fin 3 ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0)⟩

private lemma fin3SafetyPMF_one (u : ℕ) :
    fin3SafetyPMF u 1 = ENNReal.ofReal (1 / ((u : ℝ) + 2)) := by
  dsimp only [fin3SafetyPMF, DFunLike.coe]; simp

private lemma fin3SafetyPMF_zero (u : ℕ) : fin3SafetyPMF u 0 = 0 := by
  dsimp only [fin3SafetyPMF, DFunLike.coe]; simp

private lemma discrepancy_lemma4_part3 :
    ∃ (P_c : Fin 3 → ℕ → PMF (Fin 3)) (ρ : ℕ → Fin 3 → ℝ),
      let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1 / 2
      Disjoint U_forb E ∧ (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      pureSafePolicies P_c U_forb E p = Set.univ ∧
      safePolicies P_c U_forb E p = Set.univ ∧
      pureConstrainedOptimalValue P_c ρ U_forb E p 0 = 0 ∧
      constrainedOptimalValue P_c ρ U_forb E p 0 = 0 ∧
      (∀ d ∈ pureSafePolicies P_c U_forb E p,
        0 < reachAvoidCost P_c ρ U_forb E (purePolicy d) 0) ∧
      (∀ d ∈ pureSafePolicies P_c U_forb E p,
        reachAvoidCost P_c ρ U_forb E (purePolicy d) 0 ≠
          pureConstrainedOptimalValue P_c ρ U_forb E p 0) := by
  classical
  let P_c : Fin 3 → ℕ → PMF (Fin 3) := fun x u ↦ match x with
    | 0 => fin3SafetyPMF u | 1 => PMF.pure 1 | 2 => PMF.pure 2
  let ρ : ℕ → Fin 3 → ℝ := fun u x ↦ if x = 0 then 1 / ((u : ℝ) + 1) else 0
  let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
  have hUE : Disjoint U_forb E := by simp [U_forb, E]
  have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun u x ↦ by dsimp only [ρ]; split_ifs <;> positivity
  have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun u x ↦ by
    dsimp only [ρ]; split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
    · norm_num⟩
  have hρUE : ∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun u x hx ↦ by
    rcases hx with rfl | rfl <;> simp [ρ]
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by fin_cases z <;> simp
  have hP0_zero : ∀ (π : Policy (Fin 3) ℕ) (y : Fin 3),
      (inducedTransition P_c π y 0).toReal = 0 := fun π y ↦ by
    rw [inducedTransition_toReal_eq_tsum]
    refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    fin_cases y <;> simp [P_c, fin3SafetyPMF_zero, PMF.pure_apply]
  have hnull_succ : ∀ (π : Policy (Fin 3) ℕ) (x : Fin 3) (t : ℕ),
      chainPointLaw (inducedTransition P_c π) x {w | w (t + 1) = 0} = 0 := fun π x t ↦ by
    rw [chainPointLaw_def, ← Set.univ_inter {w : ℕ → Fin 3 | w (t + 1) = 0},
      chainLaw_inter_eval_succ (Measure.dirac x) _ (t := t) MeasurableSet.univ 0]
    refine tsum_eq_zero_iff.2 fun y ↦ ?_
    have hy0 : inducedTransition P_c π y 0 = 0 :=
      ((@ENNReal.toReal_eq_zero_iff _).1 (hP0_zero π y)).resolve_right (PMF.apply_ne_top _ _)
    rw [hy0, mul_zero]
  have hTrans : ∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H := fun π ↦ by
    rw [isTransientOn_iff]; intro x _
    have hsub : {w : ℕ → Fin 3 | ∃ᶠ t in atTop, w t ∈ H} ⊆
        ⋃ t : ℕ, {w : ℕ → Fin 3 | w (t + 1) = 0} := fun w hw ↦ by
      obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
      have hm : w (m + 1) = 0 := by
        rcases hfin3 (w (m + 1)) with h | h | h
        · exact h
        · exact False.elim (htH (Set.mem_union_left E (by simpa [U_forb, Nat.add_comm] using h)))
        · exact False.elim (htH (Set.mem_union_right U_forb
            (by simpa [E, Nat.add_comm] using h)))
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    exact measure_mono_null hsub (measure_iUnion_null fun t ↦ hnull_succ π x t)
  let h₀ : ↥H := ⟨0, by simp [H, U_forb, E]⟩
  have hh₀_uniq : ∀ j : ↥H, j = h₀ := fun j ↦ by
    rcases hfin3 j.1 with h | h | h
    · exact Subtype.ext h
    · exact False.elim (j.2 (Set.mem_union_left E (by simpa [U_forb] using h)))
    · exact False.elim (j.2 (Set.mem_union_right U_forb (by simpa [E] using h)))
  have hG : ∀ π : Policy (Fin 3) ℕ, mdpGreenKernel P_c H π h₀ h₀ = 1 := fun π ↦ by
    rw [mdpGreenKernel_def, greenKernel_def, tsum_eq_single 0 fun t ht ↦ ?_]
    · rw [tabooKernelPow_zero]; simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      rw [tabooKernelPow_succ_right]
      exact (tsum_congr fun m ↦ by rw [hP0_zero π m.1, mul_zero]).trans tsum_zero
  have hsafe_eq : ∀ π : Policy (Fin 3) ℕ,
      safetyFun P_c U_forb E π 0 = ∑' u : ℕ, (π 0 u).toReal * (1 / ((u : ℝ) + 2)) := fun π ↦ by
    rw [show safetyFun P_c U_forb E π 0 = safetyFun P_c U_forb E π h₀.1 from rfl,
      safetyFun_eq_tsum_mdpGreenKernel P_c hUE π h₀,
      tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG π, one_mul,
      forbiddenStepVec_apply]
    refine tsum_congr fun u ↦ ?_
    rw [policyMatrix_apply, tsum_eq_single ⟨1, Set.mem_singleton 1⟩ fun k hk ↦
      False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2)))]
    change (π 0 u).toReal * (fin3SafetyPMF u 1).toReal = (π 0 u).toReal * (1 / ((u : ℝ) + 2))
    rw [fin3SafetyPMF_one, ENNReal.toReal_ofReal (by positivity)]
  have hsafe_univ : safePolicies P_c U_forb E (1 / 2) = Set.univ := by
    rw [Set.eq_univ_iff_forall]; intro π; rw [mem_safePolicies_iff]; intro x hx
    obtain rfl : x = 0 := congrArg Subtype.val (hh₀_uniq ⟨x, hx⟩)
    rw [hsafe_eq π]
    have hdom : Summable fun u : ℕ ↦ (π 0 u).toReal * (1 / 2 : ℝ) := by
      simpa only [policyMatrix_apply] using (summable_policyMatrix_row π 0).mul_right (1 / 2 : ℝ)
    have hsumm : Summable fun u : ℕ ↦ (π 0 u).toReal * (1 / ((u : ℝ) + 2)) :=
      hdom.of_nonneg_of_le (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) fun u ↦
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) u])) ENNReal.toReal_nonneg
    calc
      ∑' u : ℕ, (π 0 u).toReal * (1 / ((u : ℝ) + 2))
          ≤ ∑' u : ℕ, (π 0 u).toReal * (1 / 2 : ℝ) :=
            hsumm.tsum_le_tsum (fun u ↦ mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) u]))
              ENNReal.toReal_nonneg) hdom
      _ = (∑' u : ℕ, policyMatrix π 0 u) * (1 / 2 : ℝ) := by
            simp_rw [policyMatrix_apply]; rw [tsum_mul_right]
      _ = 1 / 2 := by rw [sum_policyMatrix_row_tsum, one_mul]
  have hpure_univ : pureSafePolicies P_c U_forb E (1 / 2) = Set.univ := by
    ext d; rw [mem_pureSafePolicies_iff, hsafe_univ]; simp only [Set.mem_univ]
  have hcost_eq : ∀ π : Policy (Fin 3) ℕ,
      reachAvoidCost P_c ρ U_forb E π 0 =
        ∑' u : ℕ, (π 0 u).toReal * (1 / ((u : ℝ) + 1)) := fun π ↦ by
    have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦ by
      refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.1 ht)
      have hsub : {w : ℕ → Fin 3 | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} ⊆
          {w : ℕ → Fin 3 | w 1 = 0} := fun w hw ↦ by
        have hnot : w 1 ∉ U_forb ∪ E := lt_firstHitTime_iff.1 hw 1 (by omega)
        rcases hfin3 (w 1) with h | h | h
        · exact h
        · exact False.elim (hnot (Set.mem_union_left E (by simpa [U_forb] using h)))
        · exact False.elim (hnot (Set.mem_union_right U_forb (by simpa [E] using h)))
      have hm0 : chainPointLaw (inducedTransition P_c π) i.1
          {w | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = 0 :=
        measure_mono_null hsub (hnull_succ π i.1 0)
      have hset_eq :
          {w : ℕ → Fin 3 | (m.succ : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} =
          {w | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := rfl
      rw [measureReal_def, hset_eq, hm0, ENNReal.toReal_zero]
    rw [reachAvoidCost_def,
      show stoppedCost P_c ρ (U_forb ∪ E) π 0 = stoppedCost P_c ρ (U_forb ∪ E) π h₀.1 from rfl,
      stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hρ_bd hρUE π hsum_lt h₀,
      tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG π, one_mul,
      stageCostKernel_apply]
    exact tsum_congr fun u ↦ by simp [h₀, ρ]
  have hpure_cost : ∀ d : Fin 3 → ℕ,
      reachAvoidCost P_c ρ U_forb E (purePolicy d) 0 = 1 / ((d 0 : ℝ) + 1) := fun d ↦ by
    rw [hcost_eq, tsum_eq_single (d 0) fun u hu ↦ by simp [purePolicy_apply, PMF.pure_apply, hu]]
    simp [purePolicy_apply, PMF.pure_apply]
  have hpure_pos : ∀ d ∈ pureSafePolicies P_c U_forb E (1 / 2),
      0 < reachAvoidCost P_c ρ U_forb E (purePolicy d) 0 := fun d _ ↦ by
    rw [hpure_cost]; positivity
  have : Nonempty ↥(safePolicies P_c U_forb E (1 / 2)) :=
    ⟨⟨purePolicy (fun _ ↦ 0), by rw [hsafe_univ]; trivial⟩⟩
  have : Nonempty ↥(pureSafePolicies P_c U_forb E (1 / 2)) :=
    ⟨⟨fun _ ↦ 0, by rw [hpure_univ]; trivial⟩⟩
  have hcov_nn : 0 ≤ constrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 := by
    rw [constrainedOptimalValue_def]
    exact le_ciInf fun π ↦ reachAvoidCost_nonneg P_c hρ_nn U_forb E π.1 0
  have hcov_le_pure : constrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 ≤
      pureConstrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 :=
    constrainedOptimalValue_le_pureConstrainedOptimalValue P_c hρ_nn U_forb E (1 / 2) 0
      (by rw [hpure_univ]; exact Set.univ_nonempty)
  have hpure_le0 : pureConstrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hn_mem : (fun _ : Fin 3 ↦ n) ∈ pureSafePolicies P_c U_forb E (1 / 2) := by
      rw [hpure_univ]; trivial
    have hbd_p : BddBelow (Set.range fun d : ↥(pureSafePolicies P_c U_forb E (1 / 2)) ↦
        reachAvoidCost P_c ρ U_forb E (purePolicy d.1) 0) :=
      ⟨0, by rintro _ ⟨d, rfl⟩; exact reachAvoidCost_nonneg P_c hρ_nn U_forb E _ 0⟩
    rw [← hpure_cost (fun _ ↦ n), pureConstrainedOptimalValue_def]
    exact ciInf_le hbd_p ⟨fun _ ↦ n, hn_mem⟩
  have hpure_opt0 : pureConstrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 = 0 := by linarith
  have hcov_opt0 : constrainedOptimalValue P_c ρ U_forb E (1 / 2) 0 = 0 := by linarith
  exact ⟨P_c, ρ, hUE, hρ_nn, hρUE, hTrans, hpure_univ, hsafe_univ, hpure_opt0, hcov_opt0,
    hpure_pos, fun d hd ↦ by rw [hpure_opt0]; exact ne_of_gt (hpure_pos d hd)⟩

/-- **Infinite-carrier counterexamples for Section IX.B**
(`\label{Section.SafeDynamicProgramming}`, `\label{eq.BellmanEquationcompact0}`,
`\label{Eq.IterativeBellaman}`, `\label{Eq.ValueSupremumFormula}`), showing why `[Finite X]` and
`[Finite U]` are essential:
1. On `X = ℕ, U = Unit` (`U_forb = {0}, E = {1}, p = 1/4`), the unique policy is transient with
   summable Green kernel and `S_π(2) = 1/2 > 1/4`, yet the unbounded nonnegative slack
   `x(j) = (1/4)(2^(j-2) - 1)` solves the countable slack equation; hence uniform boundedness
   in `mem_safePolicies_iff_exists_bounded_nonneg_slack_countable` is essential.
2. On `X = ℕ, U = Unit` (`p = 1`), `π ∈ safePolicies` (`S_π ≤ 1/2 ≤ 1`), yet its safety margin
   `M ≡ 1/4` does not lie in the algebraic conic hull `PointedCone.hull ℝ (Set.range basisVec)` of
   finite nonnegative combinations of Laplacian basis vectors.
3. On `X = Fin 3, U = ℕ` (`U_forb = {1}, E = {2}, p = 1/2`), every policy is transient,
   `pureSafePolicies = Set.univ` and `safePolicies = Set.univ` are nonempty and rectangular, and
   `pureConstrainedOptimalValue = constrainedOptimalValue = 0`, yet no policy in `Π_p` attains
   the infimum `0`. -/
theorem discrepancy_lemma4_infinite_counterexample :
    (∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit),
      let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1 / 4; let x : ↥H → ℝ := fun j ↦ (1 / 4 : ℝ) * ((2 : ℝ) ^ (j.1 - 2) - 1)
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      (∀ i : ↥H, Summable (mdpGreenKernel P_c H π i)) ∧
      safetyFun P_c U_forb E π 2 = 1 / 2 ∧ π ∉ safePolicies P_c U_forb E p ∧
      ¬ (∃ C : ℝ, ∀ j, |x j| ≤ C) ∧ (∀ j, 0 ≤ x j) ∧
      ∀ j : ↥H, forbiddenStepVec P_c U_forb H π j =
        (p - x j) - ∑' m : ↥H, mdpTabooMatrix P_c H π j m * (p - x m)) ∧
    (∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit),
      let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1
      let M : ↥H → ℝ := fun j ↦
        p * (1 - ∑' m : ↥H, mdpTabooMatrix P_c H π j m) - forbiddenStepVec P_c U_forb H π j
      let basisVec : ↥H → ↥H → ℝ := fun i j ↦
        (if j = i then 1 else 0) - mdpTabooMatrix P_c H π j i
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      π ∈ safePolicies P_c U_forb E p ∧ (∀ j : ↥H, M j = 1 / 4) ∧
      M ∉ PointedCone.hull ℝ (Set.range basisVec)) ∧
    (∃ (P_c : Fin 3 → ℕ → PMF (Fin 3)) (ρ : ℕ → Fin 3 → ℝ),
      let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
      let p : ℝ := 1 / 2
      Disjoint U_forb E ∧ (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ x ∈ U_forb ∪ E, ρ u x = 0) ∧
      (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      pureSafePolicies P_c U_forb E p = Set.univ ∧
      safePolicies P_c U_forb E p = Set.univ ∧
      pureConstrainedOptimalValue P_c ρ U_forb E p 0 = 0 ∧
      constrainedOptimalValue P_c ρ U_forb E p 0 = 0 ∧
      (∀ d ∈ pureSafePolicies P_c U_forb E p,
        0 < reachAvoidCost P_c ρ U_forb E (purePolicy d) 0) ∧
      (∀ d ∈ pureSafePolicies P_c U_forb E p,
        reachAvoidCost P_c ρ U_forb E (purePolicy d) 0 ≠
          pureConstrainedOptimalValue P_c ρ U_forb E p 0)) :=
  ⟨discrepancy_lemma4_part1, discrepancy_lemma4_part2, discrepancy_lemma4_part3⟩

end InfiniteLemma4Counterexamples

end Papers.arxiv_2109_03307
