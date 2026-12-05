module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.BaseAndCases12

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Case 3 Branching Core, Simplifier Contracts, and List Budget Calculus

This module develops the uniform `0`–`3`-child list-branching budget calculus
(`branching_budget_list`), uniform `List` wrappers for Cases 1–2 (`case1_branch_list`,
`case2_branch_list`), the relational unit-propagation and safe post-reduction specification
(`UnitStep`, `UnitReducesTo`, `UnitFails`, `SafePostRule`, `IsMonotoneErase`,
`BranchColorSpec`, `PostBranchRes`), and shared branch-construction primitives for Case 3.

## Main declarations

- **List-based branching budget and Cases 1–2 adapters**:
  `branchingRoot_inv_pow_six_le`, `branchingRoot_inv_pow_le_of_six_le`, `branching_budget_list`,
  `branching_budget_list_of_nonempty`, `case1_branch_list`, `case2_branch_list`.
- **Unit propagation and safe post-reduction contracts**:
  `UnitStep`, `UnitReducesTo`, `UnitFails`, `IsPureColorVertex`, `IsLowDegLeTwoRule`,
  `IsDegOneHighSlackRule`, `IsFalseTwinRule`, `SafePostRule`, `IsMonotoneErase`,
  `BranchColorSpec`, `PostBranchRes`.
- **Shared Case 3 branch builders**:
  `ChildOk`, `UnitChildOk`, `TwinNbrOk`, `case3_split_three_colors`,
  `case3_drop_of_extra_set`, `case3_drop_u'₁_and_erased`, `case3_drop_erased_one`,
  `case3_drop_erased_pair`, `case3_trivial_branch`, `case3_u1_k0`, `case3_u1_k1`,
  `case3_u1_k2`, `case3_u1u2_k1`, `case3_u1u2_k2`, `case3_subcase1_u'₁_pair_branch`,
  `case3_subcase1_u'₁_pair0`, `case3_mk_three_dual`, `case3_adj_same_list_one_child_dual`,
  `case3_subcase2_elim_u`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`), Section 2
(`main.tex:208--498`), factoring out the list-budget calculus and reusable Case 3 branch builders.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. List-Based Branching Budget Calculus and Cases 1–2 Adapters -/

section ListBranchingBudget

/-- Single-child reciprocal bound `branchingRoot⁻¹ ^ 6 ≤ 249 / 250`. -/
theorem branchingRoot_inv_pow_six_le : branchingRoot⁻¹ ^ 6 ≤ (249 : ℝ) / 250 := by
  rw [branchingRoot_def]; norm_num

/-- Every exponent `k ≥ 6` satisfies `branchingRoot⁻¹ ^ k ≤ 249 / 250`. -/
theorem branchingRoot_inv_pow_le_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    branchingRoot⁻¹ ^ k ≤ (249 : ℝ) / 250 :=
  (branchingRoot_inv_pow_antitone hk).trans branchingRoot_inv_pow_six_le

private lemma branching_budget_list_aux {V : Type*} {m : ℕ}
    {children : List (ℕ × Finset V × (V → Finset (Fin 3)))} (hm : 1 ≤ m ∨ 1 ≤ children.length)
    (hsum : (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250)
    (hdrop : ∀ c ∈ children, subScaledMeasure c.2.1 c.2.2 + c.1 ≤ m) :
    (1 : ℝ) + (children.map fun c ↦ 250 * branchingRoot ^ (subScaledMeasure c.2.1 c.2.2) -
      250).sum ≤ 250 * branchingRoot ^ m - 250 := by
  have hpow : ∀ ys : List (ℕ × Finset V × (V → Finset (Fin 3))),
      (∀ c ∈ ys, subScaledMeasure c.2.1 c.2.2 + c.1 ≤ m) →
      (ys.map fun c ↦ branchingRoot ^ (subScaledMeasure c.2.1 c.2.2)).sum ≤
        branchingRoot ^ m * (ys.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum := fun ys ↦ by
    induction ys with
    | nil => simp
    | cons hd tl ih =>
      intro hys; simp only [List.map_cons, List.sum_cons, mul_add]
      linarith [branchingRoot_pow_le_mul_inv_pow (hys hd List.mem_cons_self),
        ih fun c hc ↦ hys c (List.mem_cons_of_mem hd hc)]
  have hlin : ∀ ys : List (ℕ × Finset V × (V → Finset (Fin 3))),
      (ys.map fun c ↦ 250 * branchingRoot ^ (subScaledMeasure c.2.1 c.2.2) - 250).sum =
        250 * (ys.map fun c ↦ branchingRoot ^ (subScaledMeasure c.2.1 c.2.2)).sum -
          250 * (ys.length : ℝ) := fun ys ↦ by
    induction ys with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  cases children with
  | nil => rcases hm with h | h <;> [simpa using one_le_branchingBudget_of_pos h; simp at h]
  | cons hd tl =>
    have hlen : (1 : ℝ) ≤ ((hd :: tl).length : ℝ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    have hmul : (1 : ℝ) + ((hd :: tl).map fun c ↦
          250 * branchingRoot ^ (subScaledMeasure c.2.1 c.2.2) - 250).sum ≤
        1 + 250 * (branchingRoot ^ m * ((249 : ℝ) / 250)) - 250 := by
      rw [hlin]; have := hpow (hd :: tl) hdrop
      have : 0 ≤ branchingRoot ^ m := pow_nonneg branchingRoot_nonneg m; nlinarith
    have := one_le_branchingRoot_pow m; linarith

/-- List-based branching budget inequality when `1 ≤ m` (allowing `children = []` when the
parent subproblem is proved uncolorable). -/
theorem branching_budget_list {V : Type*} {m : ℕ}
    {children : List (ℕ × Finset V × (V → Finset (Fin 3)))} (hm : 1 ≤ m)
    (hsum : (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250)
    (hdrop : ∀ c ∈ children, subScaledMeasure c.2.1 c.2.2 + c.1 ≤ m) :
    (1 : ℝ) + (children.map fun c ↦
        250 * branchingRoot ^ (subScaledMeasure c.2.1 c.2.2) - 250).sum ≤
      250 * branchingRoot ^ m - 250 :=
  branching_budget_list_aux (Or.inl hm) hsum hdrop

/-- List-based branching budget inequality whenever `1 ≤ children.length`. -/
theorem branching_budget_list_of_nonempty {V : Type*} {m : ℕ}
    {children : List (ℕ × Finset V × (V → Finset (Fin 3)))} (hlen : 1 ≤ children.length)
    (hsum : (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250)
    (hdrop : ∀ c ∈ children, subScaledMeasure c.2.1 c.2.2 + c.1 ≤ m) :
    (1 : ℝ) + (children.map fun c ↦
        250 * branchingRoot ^ (subScaledMeasure c.2.1 c.2.2) - 250).sum ≤
      250 * branchingRoot ^ m - 250 :=
  branching_budget_list_aux (Or.inr hlen) hsum hdrop

/-- Uniform `List` wrapper for `case1_branch`. -/
theorem case1_branch_list {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h6 : 6 ≤ (subListSizeNeighbors G S L 3 v).card)
    (hInv : HasSubgraphRelaxedCondition G S L) :
    ∃ children : List (ℕ × Finset V × (V → Finset (Fin 3))),
      1 ≤ children.length ∧ children.length ≤ 3 ∧
      (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250 ∧
      (∀ ch ∈ children,
        ch.2.1 ⊆ (by classical exact S.erase v) ∧ ch.2.1.card < S.card ∧
        HasSubgraphRelaxedCondition G ch.2.1 ch.2.2 ∧
        subScaledMeasure ch.2.1 ch.2.2 + ch.1 ≤ subScaledMeasure S L) ∧
      (HasSubgraphListColoring G S L ↔
        ∃ ch ∈ children, HasSubgraphListColoring G ch.2.1 ch.2.2) := by
  classical
  obtain ⟨hcol, hinv, hdrop⟩ := case1_branch hv hLv h6
  let S' := S.erase v
  refine ⟨[(8, S', colorUpdate G v 0 L), (8, S', colorUpdate G v 1 L),
    (8, S', colorUpdate G v 2 L)], by simp, by simp,
    by simpa [add_assoc] using branching_sum_8_8_8, fun ch hch ↦ ?_, ?_⟩
  · have hlt := Finset.card_erase_lt_of_mem hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl <;> exact ⟨Finset.Subset.rfl, hlt, hinv _ hInv, hdrop _⟩
  · rw [hcol]; refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨ch, hch, hc⟩ ↦ ?_⟩
    · fin_cases c <;> [exact ⟨_, List.mem_cons_self, hc⟩;
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hc⟩;
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hc⟩]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl <;> exact ⟨_, hc⟩

/-- Uniform `List` wrapper for `case2_branch`. -/
theorem case2_branch_list {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hLv : (L v).card = 3) (h5 : (subListSizeNeighbors G S L 3 v).card = 5)
    (hInv : HasSubgraphRelaxedCondition G S L) :
    ∃ children : List (ℕ × Finset V × (V → Finset (Fin 3))),
      1 ≤ children.length ∧ children.length ≤ 3 ∧
      (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250 ∧
      (∀ ch ∈ children,
        ch.2.1 ⊆ (by classical exact S.erase v) ∧ ch.2.1.card < S.card ∧
        HasSubgraphRelaxedCondition G ch.2.1 ch.2.2 ∧
        subScaledMeasure ch.2.1 ch.2.2 + ch.1 ≤ subScaledMeasure S L) ∧
      (HasSubgraphListColoring G S L ↔
        ∃ ch ∈ children, HasSubgraphListColoring G ch.2.1 ch.2.2) := by
  classical
  obtain ⟨k₁, k₂, k₃, S₁, S₂, S₃, L₁, L₂, L₃, _, hsum, hS₁, hS₂, hS₃, hc₁, hc₂, hc₃,
    hcol, hI₁, hI₂, hI₃, hm₁, hm₂, hm₃⟩ := case2_branch hv hL2 hLv h5 hInv
  refine ⟨[(k₁, S₁, L₁), (k₂, S₂, L₂), (k₃, S₃, L₃)], by simp, by simp,
    by simpa [add_assoc] using hsum, fun ch hch ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  · rw [hcol]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left]

end ListBranchingBudget

/-! ### 2. Unit Propagation and Safe Post-Reduction Simplifier Contracts -/

section SimplifierContracts

/-- Single-step reduction relation for unit propagation and empty-list failure on induced
subproblems `(S, L)` wrapped in `Option`. -/
inductive UnitStep {V : Type*} (G : SimpleGraph V) :
    Option (Finset V × (V → Finset (Fin 3))) →
    Option (Finset V × (V → Finset (Fin 3))) → Prop
  | empty {S : Finset V} {L : V → Finset (Fin 3)} {z : V}
      (hz : z ∈ S) (hLz : L z = ∅) :
      UnitStep G (some (S, L)) none
  | unit {S : Finset V} {L : V → Finset (Fin 3)} {u : V} {c : Fin 3}
      (hu : u ∈ S) (hLu : L u = {c}) :
      UnitStep G (some (S, L)) (some (by classical exact S.erase u, colorUpdate G u c L))

/-- Multi-step unit propagation from `(S, L)` to `(S', L')`. -/
def UnitReducesTo {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (S' : Finset V) (L' : V → Finset (Fin 3)) : Prop :=
  Relation.ReflTransGen (UnitStep G) (some (S, L)) (some (S', L'))

lemma unitReducesTo_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (S' : Finset V) (L' : V → Finset (Fin 3)) :
    UnitReducesTo G S L S' L' =
      Relation.ReflTransGen (UnitStep G) (some (S, L)) (some (S', L')) := by rfl

/-- Unit propagation reaches an empty-list contradiction `none`. -/
def UnitFails {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    Prop :=
  Relation.ReflTransGen (UnitStep G) (some (S, L)) none

lemma unitFails_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) :
    UnitFails G S L = Relation.ReflTransGen (UnitStep G) (some (S, L)) none := by rfl

/-- Reflexivity of `UnitReducesTo`. -/
theorem UnitReducesTo.refl {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) : UnitReducesTo G S L S L :=
  Relation.ReflTransGen.refl

/-- Transitivity of `UnitReducesTo`. -/
theorem UnitReducesTo.trans {V : Type*} {G : SimpleGraph V} {S₁ S₂ S₃ : Finset V}
    {L₁ L₂ L₃ : V → Finset (Fin 3)} (h₁ : UnitReducesTo G S₁ L₁ S₂ L₂)
    (h₂ : UnitReducesTo G S₂ L₂ S₃ L₃) : UnitReducesTo G S₁ L₁ S₃ L₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Prepending a unit elimination `L u = {c}` onto a `UnitReducesTo` chain. -/
theorem UnitReducesTo.unit_head {V : Type*} {G : SimpleGraph V} {S S' : Finset V}
    {L L' : V → Finset (Fin 3)} {u : V} {c : Fin 3} (hu : u ∈ S) (hLu : L u = {c})
    (h : UnitReducesTo G (by classical exact S.erase u) (colorUpdate G u c L) S' L') :
    UnitReducesTo G S L S' L' :=
  Relation.ReflTransGen.head (UnitStep.unit hu hLu) h

/-- Prepending a unit elimination `L u = {c}` onto a `UnitFails` chain. -/
theorem UnitFails.unit_head {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {u : V} {c : Fin 3} (hu : u ∈ S) (hLu : L u = {c})
    (h : UnitFails G (by classical exact S.erase u) (colorUpdate G u c L)) :
    UnitFails G S L :=
  Relation.ReflTransGen.head (UnitStep.unit hu hLu) h

/-- An empty color list immediately witnesses `UnitFails`. -/
theorem unitFails_of_empty {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {z : V} (hz : z ∈ S) (hLz : L z = ∅) :
    UnitFails G S L :=
  Relation.ReflTransGen.single (UnitStep.empty hz hLz)

/-- Rule `R1_pure` at `u ∈ S`: `u` has a color `c ∈ L u` absent from all neighbors in `S`. -/
def IsPureColorVertex {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  ∃ c ∈ L u, ∀ w ∈ subNeighbors G S u, c ∉ L w

lemma isPureColorVertex_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    IsPureColorVertex G S L u = ∃ c ∈ L u, ∀ w ∈ subNeighbors G S u, c ∉ L w := by rfl

/-- Rule `R2` at `u ∈ S`: `2 ≤ (L u).card`, `(subNeighbors G S u).card ≤ 1`, and every
induced neighbor in `S` has list size at most `2`. -/
def IsLowDegLeTwoRule {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  2 ≤ (L u).card ∧ (subNeighbors G S u).card ≤ 1 ∧ ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2

lemma isLowDegLeTwoRule_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    IsLowDegLeTwoRule G S L u =
      (2 ≤ (L u).card ∧ (subNeighbors G S u).card ≤ 1 ∧
        ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2) := by rfl

/-- Rule `R3` at `u ∈ S`: `2 ≤ (L u).card` and `u` has a unique neighbor `p` in `S` with
high slack (`7 ≤ (subNeighbors G S p).card ∨ 4 ≤ (subListLeTwoNeighbors G S L p).card`). -/
def IsDegOneHighSlackRule {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  2 ≤ (L u).card ∧ ∃ p : V, subNeighbors G S u = (by classical exact {p}) ∧
    (7 ≤ (subNeighbors G S p).card ∨ 4 ≤ (subListLeTwoNeighbors G S L p).card)

lemma isDegOneHighSlackRule_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    IsDegOneHighSlackRule G S L u = (2 ≤ (L u).card ∧
      ∃ p : V, subNeighbors G S u = (by classical exact {p}) ∧
        (7 ≤ (subNeighbors G S p).card ∨ 4 ≤ (subListLeTwoNeighbors G S L p).card)) := by rfl

/-- Rule `R4` at `u ∈ S`: some `u₁ ∈ S \ {u}` satisfies `L u₁ ⊆ L u`,
`subNeighbors G S u ⊆ subNeighbors G S u₁`, and every neighbor of `u` has list size at most `2`. -/
def IsFalseTwinRule {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  ∃ u₁ ∈ S, u₁ ≠ u ∧ L u₁ ⊆ L u ∧ subNeighbors G S u ⊆ subNeighbors G S u₁ ∧
    ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2

lemma isFalseTwinRule_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    IsFalseTwinRule G S L u = (∃ u₁ ∈ S, u₁ ≠ u ∧ L u₁ ⊆ L u ∧
      subNeighbors G S u ⊆ subNeighbors G S u₁ ∧
      ∀ w ∈ subNeighbors G S u, (L w).card ≤ 2) := by rfl

/-- Combined safe post-reduction rule (`R1_pure ∨ R2 ∨ R3 ∨ R4`) at `u ∈ S`. -/
def SafePostRule {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  IsPureColorVertex G S L u ∨ IsLowDegLeTwoRule G S L u ∨
    IsDegOneHighSlackRule G S L u ∨ IsFalseTwinRule G S L u

lemma safePostRule_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    SafePostRule G S L u = (IsPureColorVertex G S L u ∨ IsLowDegLeTwoRule G S L u ∨
      IsDegOneHighSlackRule G S L u ∨ IsFalseTwinRule G S L u) := by rfl

/-- Downward-monotone elimination witness at `u ∈ S`: either `(L u).card ≤ 1` (eliminated by
`unitClose`), or `R2`, or `R1_pure` with `(L u).card = 2`. -/
def IsMonotoneErase {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) : Prop :=
  u ∈ S ∧ ((L u).card ≤ 1 ∨ IsLowDegLeTwoRule G S L u ∨
    ((L u).card = 2 ∧ IsPureColorVertex G S L u))

lemma isMonotoneErase_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (u : V) :
    IsMonotoneErase G S L u = (u ∈ S ∧ ((L u).card ≤ 1 ∨ IsLowDegLeTwoRule G S L u ∨
      ((L u).card = 2 ∧ IsPureColorVertex G S L u))) := by rfl

/-- Exact post-simplification drop contract for assigning color `d` to `v` (`S₀ = S.erase v`,
`L₀ = colorUpdate G v d L`). -/
def BranchColorSpec {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) (d : Fin 3) (w : ℝ) : Prop :=
  let S₀ : Finset V := by classical exact S.erase v
  let L₀ : V → Finset (Fin 3) := colorUpdate G v d L
  (w = 0 ∧ UnitFails G S₀ L₀) ∨
  (∃ k : ℕ, w = branchingRoot⁻¹ ^ k ∧ ∃ S' L', UnitReducesTo G S₀ L₀ S' L' ∧
    subScaledMeasure S' L' + k ≤ subScaledMeasure S L) ∨
  (w = branchingRoot⁻¹ ^ 7 ∧
    ∃ u ∈ S₀, (L₀ u).card ≤ 1 ∨ SafePostRule G S₀ L₀ u) ∨
  (w = branchingRoot⁻¹ ^ 8 ∧ ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
    u₁ ∉ subListSizeNeighbors G S L 3 v ∧ u₂ ∉ subListSizeNeighbors G S L 3 v ∧
    2 ≤ (L u₁).card ∧ 2 ≤ (L u₂).card ∧
    IsMonotoneErase G S₀ L₀ u₁ ∧ IsMonotoneErase G S₀ L₀ u₂)

lemma branchColorSpec_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) (d : Fin 3) (w : ℝ) :
    BranchColorSpec G S L v d w = (let S₀ : Finset V := by classical exact S.erase v
      let L₀ : V → Finset (Fin 3) := colorUpdate G v d L
      (w = 0 ∧ UnitFails G S₀ L₀) ∨
      (∃ k : ℕ, w = branchingRoot⁻¹ ^ k ∧ ∃ S' L', UnitReducesTo G S₀ L₀ S' L' ∧
        subScaledMeasure S' L' + k ≤ subScaledMeasure S L) ∨
      (w = branchingRoot⁻¹ ^ 7 ∧
        ∃ u ∈ S₀, (L₀ u).card ≤ 1 ∨ SafePostRule G S₀ L₀ u) ∨
      (w = branchingRoot⁻¹ ^ 8 ∧ ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧
        u₁ ∉ subListSizeNeighbors G S L 3 v ∧ u₂ ∉ subListSizeNeighbors G S L 3 v ∧
        2 ≤ (L u₁).card ∧ 2 ≤ (L u₂).card ∧
        IsMonotoneErase G S₀ L₀ u₁ ∧ IsMonotoneErase G S₀ L₀ u₂)) := by rfl

/-- Three-color post-simplification branching budget specification at `v`. -/
def PostBranchRes {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) : Prop :=
  ∃ w₀ w₁ w₂ : ℝ, w₀ + w₁ + w₂ ≤ (249 : ℝ) / 250 ∧
    BranchColorSpec G S L v 0 w₀ ∧ BranchColorSpec G S L v 1 w₁ ∧
    BranchColorSpec G S L v 2 w₂

lemma postBranchRes_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) :
    PostBranchRes G S L v = (∃ w₀ w₁ w₂ : ℝ, w₀ + w₁ + w₂ ≤ (249 : ℝ) / 250 ∧
      BranchColorSpec G S L v 0 w₀ ∧ BranchColorSpec G S L v 1 w₁ ∧
      BranchColorSpec G S L v 2 w₂) := by rfl

end SimplifierContracts

/-! ### 3. Shared Case 3 Branch Builders and Drop Lemmas -/

section Case3Core

/-- Combined Case 3 existential-children and post-simplification branching contract. -/
def Case3BranchRes {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) : Prop :=
  (∃ children : List (ℕ × Finset V × (V → Finset (Fin 3))), children.length ≤ 3 ∧
    (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250 ∧
    (∀ ch ∈ children, ch.2.1 ⊆ (by classical exact S.erase v) ∧ ch.2.1.card < S.card ∧
      HasSubgraphRelaxedCondition G ch.2.1 ch.2.2 ∧
      subScaledMeasure ch.2.1 ch.2.2 + ch.1 ≤ subScaledMeasure S L) ∧
    (HasSubgraphListColoring G S L ↔ ∃ ch ∈ children, HasSubgraphListColoring G ch.2.1 ch.2.2)) ∧
  PostBranchRes G S L v

lemma case3BranchRes_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) :
    Case3BranchRes G S L v =
      ((∃ children : List (ℕ × Finset V × (V → Finset (Fin 3))), children.length ≤ 3 ∧
        (children.map fun t ↦ branchingRoot⁻¹ ^ t.1).sum ≤ (249 : ℝ) / 250 ∧
        (∀ ch ∈ children, ch.2.1 ⊆ (by classical exact S.erase v) ∧ ch.2.1.card < S.card ∧
          HasSubgraphRelaxedCondition G ch.2.1 ch.2.2 ∧
          subScaledMeasure ch.2.1 ch.2.2 + ch.1 ≤ subScaledMeasure S L) ∧
        (HasSubgraphListColoring G S L ↔
          ∃ ch ∈ children, HasSubgraphListColoring G ch.2.1 ch.2.2)) ∧
      PostBranchRes G S L v) := by rfl

/-- Single-color child validity bundle for Case 3. -/
def ChildOk {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) : Prop :=
  S' ⊆ (by classical exact S.erase v) ∧ (HasSubgraphListColoring G
    (by classical exact S.erase v) (colorUpdate G v d L) ↔ HasSubgraphListColoring G S' L') ∧
    HasSubgraphRelaxedCondition G S' L' ∧ subScaledMeasure S' L' + k ≤ subScaledMeasure S L

lemma childOk_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) :
    ChildOk G S L v d k S' L' =
      (S' ⊆ (by classical exact S.erase v) ∧ (HasSubgraphListColoring G
        (by classical exact S.erase v) (colorUpdate G v d L) ↔ HasSubgraphListColoring G S' L') ∧
        HasSubgraphRelaxedCondition G S' L' ∧ subScaledMeasure S' L' + k ≤ subScaledMeasure S L) :=
  by rfl

/-- Single-color child validity accompanied by a `BranchColorSpec` witness. -/
def DualChildOk {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) (w : ℝ) : Prop :=
  ChildOk G S L v d k S' L' ∧ BranchColorSpec G S L v d w

lemma dualChildOk_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) (w : ℝ) :
    DualChildOk G S L v d k S' L' w =
      (ChildOk G S L v d k S' L' ∧ BranchColorSpec G S L v d w) := by rfl

/-- Single-color child validity reached solely via `UnitReducesTo`, giving `w = branchingRoot⁻¹ ^ k`
for `BranchColorSpec`. -/
def UnitChildOk {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) : Prop :=
  ChildOk G S L v d k S' L' ∧
    UnitReducesTo G (by classical exact S.erase v) (colorUpdate G v d L) S' L'

lemma unitChildOk_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) (d : Fin 3) (k : ℕ) (S' : Finset V) (L' : V → Finset (Fin 3)) :
    UnitChildOk G S L v d k S' L' = (ChildOk G S L v d k S' L' ∧
      UnitReducesTo G (by classical exact S.erase v) (colorUpdate G v d L) S' L') := by rfl

/-- Converting `UnitChildOk` to `DualChildOk` with weight `branchingRoot⁻¹ ^ k`. -/
theorem UnitChildOk.toDual {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} {d : Fin 3} {k : ℕ} {S' : Finset V}
    {L' : V → Finset (Fin 3)} (h : UnitChildOk G S L v d k S' L') :
    DualChildOk G S L v d k S' L' (branchingRoot⁻¹ ^ k) :=
  ⟨h.1, Or.inr (Or.inl ⟨k, rfl, S', L', h.2, h.1.2.2.2⟩)⟩

/-- Pointwise condition giving an extra drop of `1` in `case3_drop_of_extra_set`. -/
def ExtraDropCond {V : Type*} (G : SimpleGraph V) (S S' : Finset V) (L L' : V → Finset (Fin 3))
    (v x : V) : Prop :=
  (x ∉ S' ∧ 2 ≤ (L x).card) ∨ (x ∈ S' ∧ ((L x).card = 2 ∧ (L' x).card ≤ 1 ∨
    (L x).card = 3 ∧ ((x ∈ subListSizeNeighbors G S L 3 v ∧ (L' x).card ≤ 1) ∨
      (x ∉ subListSizeNeighbors G S L 3 v ∧ (L' x).card ≤ 2))))

lemma extraDropCond_def {V : Type*} (G : SimpleGraph V) (S S' : Finset V)
    (L L' : V → Finset (Fin 3)) (v x : V) :
    ExtraDropCond G S S' L L' v x =
      ((x ∉ S' ∧ 2 ≤ (L x).card) ∨ (x ∈ S' ∧ ((L x).card = 2 ∧ (L' x).card ≤ 1 ∨
        (L x).card = 3 ∧ ((x ∈ subListSizeNeighbors G S L 3 v ∧ (L' x).card ≤ 1) ∨
          (x ∉ subListSizeNeighbors G S L 3 v ∧ (L' x).card ≤ 2))))) := by rfl

/-- Condition identifying a degree-`≥ 2` neighbor `w` of `u₁` or `u₂` giving an extra drop of `1`
when `u₁` receives `e₁` and `u₂` receives `e₂`. -/
def TwinNbrOk {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v u₁ u₂ : V) (e₁ e₂ : Fin 3) (w : V) : Prop :=
  w ∈ (by classical exact S.erase v) ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ (L w).card = 2 ∧
    ((G.Adj u₁ w ∧ e₁ ∈ L w) ∨ (G.Adj u₂ w ∧ e₂ ∈ L w))

lemma twinNbrOk_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v u₁ u₂ : V) (e₁ e₂ : Fin 3) (w : V) :
    TwinNbrOk G S L v u₁ u₂ e₁ e₂ w =
      (w ∈ ((by classical exact S.erase v) : Finset V) ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ (L w).card = 2 ∧
        ((G.Adj u₁ w ∧ e₁ ∈ L w) ∨ (G.Adj u₂ w ∧ e₂ ∈ L w))) := by rfl

section Helpers

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {L : V → Finset (Fin 3)}

private lemma nodup_pair_list {x y : V} (h : x ≠ y) : [x, y].Nodup :=
  List.nodup_cons.mpr ⟨by simpa using h, List.nodup_singleton y⟩

/-- A `Fin 3` list of size at least `2` meets any two distinct colors `a ≠ b`. -/
theorem mem_or_mem_of_two_le_card_fin3 {s : Finset (Fin 3)} {a b : Fin 3}
    (hs : 2 ≤ s.card) (hab : a ≠ b) : a ∈ s ∨ b ∈ s := by
  by_contra hnot; push Not at hnot
  have hsub : s ⊆ (Finset.univ.erase a).erase b := fun d hd ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hnot.2 (h ▸ hd), Finset.mem_erase.mpr ⟨fun h ↦ hnot.1 (h ▸ hd), Finset.mem_univ d⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin] at this; omega

/-- Classification of two-element subsets of `Fin 3` given distinct elements `a, b, c`. -/
theorem card_eq_two_fin3_cases {s : Finset (Fin 3)} {a b c : Fin 3} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    (hs : s.card = 2) : s = {a, b} ∨ s = {a, c} ∨ s = {b, c} := by
  rcases Finset.card_eq_two.mp hs with ⟨x, y, _, rfl⟩
  rcases huniv x with rfl | rfl | rfl <;> rcases huniv y with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

/-- Eliminating `{a, c} ∨ {b, c}` into `{c, e}` with `e ∈ {a, b}` and `c ≠ e`. -/
theorem pair_ac_or_bc_elim {s : Finset (Fin 3)} {a b c : Fin 3} (hac : a ≠ c)
    (hbc : b ≠ c) (hs : s = {a, c} ∨ s = {b, c}) :
    ∃ e : Fin 3, (e = a ∨ e = b) ∧ c ≠ e ∧ s = {c, e} := by
  rcases hs with rfl | rfl
  · exact ⟨a, Or.inl rfl, hac.symm, Finset.pair_comm a c⟩
  · exact ⟨b, Or.inr rfl, hbc.symm, Finset.pair_comm b c⟩

/-- When no size-`≤ 2` neighbor of `v` has a size-`3` neighbor other than `v`, all neighbors of
such `u` in `S.erase v` have list size `2`. -/
theorem mem_subNeighbors_erase_card_eq_two {v u w : V} (hL2 : ∀ x ∈ S, 2 ≤ (L x).card)
    (hNoThree : ∀ u ∈ subListLeTwoNeighbors G S L v,
      ∀ u' ∈ subListSizeNeighbors G S L 3 u, u' = v) (hu : u ∈ subListLeTwoNeighbors G S L v)
    (hw : w ∈ subNeighbors G (by classical exact S.erase v) u) : (L w).card = 2 := by
  classical
  rcases mem_subNeighbors.mp hw with ⟨hwSv, huw⟩
  have hw3 : (L w).card ≠ 3 := fun h3 ↦ (Finset.mem_erase.mp hwSv).1 (hNoThree u hu w
    (mem_subListSizeNeighbors.mpr ⟨⟨Finset.mem_of_mem_erase hwSv, huw⟩, h3⟩))
  have : (L w).card ≤ 3 := by simpa using (L w).card_le_univ
  have := hL2 w (Finset.mem_of_mem_erase hwSv); omega

/-- Splitting `HasSubgraphListColoring` across three exhaustive colors `a, b, c : Fin 3` when
`(L v).card = 3`. -/
theorem case3_split_three_colors {v : V} {a b c : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) : HasSubgraphListColoring G S L ↔
      HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v a L) ∨
      HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v b L) ∨
      HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v c L) := by
  have hb := hasSubgraphListColoring_iff_exists_colorUpdate (G := G) (L := L) hv
  rw [Finset.eq_univ_of_card (L v) (by simpa using hLv)] at hb; rw [hb]
  exact ⟨fun ⟨d, _, hd⟩ ↦ by rcases huniv d with rfl | rfl | rfl <;> simp [hd],
    fun h ↦ h.elim (fun h ↦ ⟨a, Finset.mem_univ a, h⟩) fun h ↦
      h.elim (fun h ↦ ⟨b, Finset.mem_univ b, h⟩) fun h ↦ ⟨c, Finset.mem_univ c, h⟩⟩

/-- When adjacent neighbors `x, y` of `v` share list `{a, b}`, assigning `v ← a` or `v ← b`
fails by unit propagation and leaves `(S.erase v, colorUpdate G v d L)` uncolorable. -/
theorem case3_not_col_of_adj_same_pair {v x y : V} {a b : Fin 3} (hxS : x ∈ S)
    (hyS : y ∈ S) (hvx : G.Adj v x) (hvy : G.Adj v y) (hadj : G.Adj x y) (hab : a ≠ b)
    (hLx : L x = {a, b}) (hLy : L y = {a, b}) :
    (¬ HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v a L) ∧
      ¬ HasSubgraphListColoring G (by classical exact S.erase v) (colorUpdate G v b L)) ∧
    (UnitFails G (by classical exact S.erase v) (colorUpdate G v a L) ∧
      UnitFails G (by classical exact S.erase v) (colorUpdate G v b L)) := by
  classical
  have aux_col : ∀ {S' : Finset V} {L' : V → Finset (Fin 3)} {d : Fin 3},
      x ∈ S' → y ∈ S' → L' x = {d} → L' y = {d} → ¬ HasSubgraphListColoring G S' L' :=
    fun hx hy h1 h2 hc ↦ by
      rcases (hasSubgraphListColoring_iff_exists_fn).mp hc with ⟨f, hfL, hfAdj⟩
      exact hfAdj x hx y hy hadj ((Finset.mem_singleton.mp (h1 ▸ hfL x hx)).trans
        (Finset.mem_singleton.mp (h2 ▸ hfL y hy)).symm)
  have aux_fail : ∀ {S' : Finset V} {L' : V → Finset (Fin 3)} {d : Fin 3},
      x ∈ S' → y ∈ S' → L' x = {d} → L' y = {d} → UnitFails G S' L' :=
    fun {S' L' d} hx hy h1 h2 ↦ by
      have hne_xy : x ≠ y := hadj.ne
      have hempty : colorUpdate G x d L' y = ∅ := by
        rw [colorUpdate_of_adj hadj, h2, Finset.sdiff_self]
      exact UnitFails.unit_head hx h1 (unitFails_of_empty (Finset.mem_erase.mpr ⟨hne_xy.symm, hy⟩)
        hempty)
  have hx' := Finset.mem_erase.mpr ⟨hvx.ne', hxS⟩
  have hy' := Finset.mem_erase.mpr ⟨hvy.ne', hyS⟩
  exact ⟨⟨aux_col hx' hy' (colorUpdate_pair_left hvx hab hLx) (colorUpdate_pair_left hvy hab hLy),
      aux_col hx' hy' (colorUpdate_pair_right hvx hab hLx) (colorUpdate_pair_right hvy hab hLy)⟩,
    ⟨aux_fail hx' hy' (colorUpdate_pair_left hvx hab hLx) (colorUpdate_pair_left hvy hab hLy),
      aux_fail hx' hy' (colorUpdate_pair_right hvx hab hLx) (colorUpdate_pair_right hvy hab hLy)⟩⟩

/-- Measure-drop lemma accounting for `v`, `4` size-`3` neighbors, and any extra drop set `E`. -/
theorem case3_drop_of_extra_set {S' : Finset V} {L' : V → Finset (Fin 3)} {v : V}
    {d : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hS' : S' ⊆ S) (hvNot : v ∉ S')
    (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) {E : Finset V} (hE : E ⊆ S)
    (hvNotE : v ∉ E) (hExtra : ∀ x ∈ E, ExtraDropCond G S S' L L' v x) :
    subScaledMeasure S' L' + (6 + E.card) ≤ subScaledMeasure S L := by
  classical
  let N₃ := subListSizeNeighbors G S L 3 v
  have hvNotN : v ∉ N₃ := fun h ↦
    notMem_subNeighbors_self G S v (subListSizeNeighbors_subset_subNeighbors G S L 3 v h)
  have hwt2 : ∀ s : Finset (Fin 3), s.card ≤ 2 → listVertexWeight s ≤ 1 := fun s hs ↦ by
    rw [listVertexWeight_def]; split_ifs <;> omega
  let wdrop : V → ℕ := fun x ↦
    listVertexWeight (L x) - if x ∈ S' then listVertexWeight (L' x) else 0
  let base : V → ℕ := fun x ↦ if x = v then 2 else if x ∈ N₃ then 1 else 0
  let ex : V → ℕ := fun x ↦ if x ∈ E then 1 else 0
  have hsum_eq : subScaledMeasure S' L' + ∑ x ∈ S, wdrop x = subScaledMeasure S L := by
    rw [subScaledMeasure_eq_sum S L, subScaledMeasure_eq_sum S' L',
      show ∑ x ∈ S', listVertexWeight (L' x) =
        ∑ x ∈ S, if x ∈ S' then listVertexWeight (L' x) else 0 by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS'],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxS' : x ∈ S'
    · simp only [wdrop, hxS', ↓reduceIte]
      exact Nat.add_sub_of_le
        (listVertexWeight_mono ((hL' x hxS').trans (colorUpdate_subset G v d L x)))
    · simp [wdrop, hxS']
  have hpt : ∀ x ∈ S, base x + ex x ≤ wdrop x := fun x _ ↦ by
    dsimp only [base, ex, wdrop]; by_cases hxv : x = v
    · subst hxv; simp [hvNotE, hvNot, listVertexWeight_of_card_eq_three hLv]
    · simp only [hxv, ↓reduceIte]; by_cases hxE : x ∈ E
      · simp only [hxE, ↓reduceIte]
        rcases hExtra x hxE with ⟨hxNot, hLx2⟩ | ⟨hxS', (⟨hx2, hx1⟩ | ⟨hx3, hN⟩)⟩
        · simp only [hxNot, ↓reduceIte, Nat.sub_zero]; by_cases hxN : x ∈ N₃
          · simp [hxN, listVertexWeight_of_card_eq_three (mem_subListSizeNeighbors.mp hxN).2]
          · simp [hxN, one_le_listVertexWeight_of_two_le_card hLx2]
        · have : x ∉ N₃ := fun h ↦ by have := (mem_subListSizeNeighbors.mp h).2; omega
          simp [this, hxS', listVertexWeight_of_card_eq_two hx2,
            listVertexWeight_of_card_le_one hx1]
        · simp only [hxS', ↓reduceIte, listVertexWeight_of_card_eq_three hx3]
          rcases hN with ⟨hxN, hx1⟩ | ⟨hxNotN, hx2⟩
          · change x ∈ N₃ at hxN; simp [hxN, listVertexWeight_of_card_le_one hx1]
          · change x ∉ N₃ at hxNotN; have := hwt2 _ hx2; simp [hxNotN]; omega
      · simp only [hxE, ↓reduceIte, add_zero]; by_cases hxN : x ∈ N₃
        · simp only [hxN, ↓reduceIte,
            listVertexWeight_of_card_eq_three (mem_subListSizeNeighbors.mp hxN).2]
          by_cases hxS' : x ∈ S'
          · have := hwt2 _ ((Finset.card_le_card (hL' x hxS')).trans
              (card_colorUpdate_of_adj_of_card_eq_three
                (mem_subListSizeNeighbors.mp hxN).1.2 d (mem_subListSizeNeighbors.mp hxN).2).le)
            simp [hxS']; omega
          · simp [hxS']
        · simp [hxN]
  have hsum_base : ∑ x ∈ S, base x = 6 := by
    rw [Finset.sum_congr rfl fun x _ ↦ (by dsimp only [base]; by_cases h : x = v <;>
        simp [h, hvNotN] : base x = (if x = v then 2 else 0) + (if x ∈ N₃ then 1 else 0)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((subListSizeNeighbors_subset_subListSizeFinset G S L 3 v).trans
        (subListSizeFinset_subset S L 3))]
    simp [hv, h4]
  have hsum_ex : ∑ x ∈ S, ex x = E.card := by
    dsimp only [ex]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE]; simp
  have := Finset.sum_le_sum hpt; rw [Finset.sum_add_distrib, hsum_base, hsum_ex] at this; omega

/-- Measure-drop lemma adding `u'₁` (`∈ N₃(u₁) \ {v}`) plus an extra set `W`. -/
theorem case3_drop_u'₁_and_erased {S' : Finset V} {L' : V → Finset (Fin 3)} {v u₁ u'₁ : V}
    {d e : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hS' : S' ⊆ S) (hvNot : v ∉ S')
    (hL'_v : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) (hu₁_adj : G.Adj u₁ u'₁) (hu'₁S : u'₁ ∈ S)
    (hLu'₁ : (L u'₁).card = 3) (hu'₁_ne_v : u'₁ ≠ v) (hne : d ≠ e)
    (hL'_u₁ : ∀ x ∈ S', L' x ⊆ colorUpdate G u₁ e (colorUpdate G v d L) x) (W : Finset V)
    (hWS : W ⊆ S) (hvNotW : v ∉ W) (hu'₁NotW : u'₁ ∉ W)
    (hW : ∀ x ∈ W, ExtraDropCond G S S' L L' v x) :
    subScaledMeasure S' L' + (7 + W.card) ≤ subScaledMeasure S L := by
  classical
  have hu'₁_ex : ExtraDropCond G S S' L L' v u'₁ := by
    by_cases hu'₁S' : u'₁ ∈ S'
    · have he : e ∈ L u'₁ :=
        Finset.eq_univ_of_card (L u'₁) (by simpa using hLu'₁) ▸ Finset.mem_univ e
      have := card_colorUpdate_of_adj_of_mem (L := colorUpdate G v d L) hu₁_adj
        (mem_colorUpdate.mpr ⟨he, fun _ ↦ hne.symm⟩)
      have := Finset.card_le_card (hL'_u₁ u'₁ hu'₁S')
      refine Or.inr ⟨hu'₁S', Or.inr ⟨hLu'₁, ?_⟩⟩
      by_cases hadj : G.Adj v u'₁
      · have := card_colorUpdate_of_adj_of_card_eq_three hadj d hLu'₁
        exact Or.inl ⟨mem_subListSizeNeighbors.mpr ⟨⟨hu'₁S, hadj⟩, hLu'₁⟩, by omega⟩
      · have : (colorUpdate G v d L u'₁).card = 3 := by
          rw [colorUpdate_of_not_adj hadj]; exact hLu'₁
        exact Or.inr ⟨fun h ↦ hadj (mem_subListSizeNeighbors.mp h).1.2, by omega⟩
    · exact Or.inl ⟨hu'₁S', by omega⟩
  have h := case3_drop_of_extra_set (S' := S') (L' := L') (E := insert u'₁ W) (d := d)
    hv hLv h4 hS' hvNot hL'_v (Finset.insert_subset_iff.mpr ⟨hu'₁S, hWS⟩)
    (by simp [hu'₁_ne_v.symm, hvNotW])
    (fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hu'₁_ex) (hW x))
  rw [Finset.card_insert_of_notMem hu'₁NotW] at h; omega

private lemma case3_drop_erased_and_le_one {S' : Finset V} {L' : V → Finset (Fin 3)} {v : V}
    {d : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hS' : S' ⊆ S) (hvNot : v ∉ S')
    (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) (us : List V) (hnodup : us.Nodup)
    (hus_S : ∀ u ∈ us, u ∈ S) (hus_v : ∀ u ∈ us, u ≠ v)
    (hus_cond : ∀ u ∈ us, (u ∉ S' ∧ 2 ≤ (L u).card) ∨
      (u ∈ S' ∧ (L u).card = 2 ∧ (L' u).card ≤ 1)) :
    subScaledMeasure S' L' + (6 + us.length) ≤ subScaledMeasure S L := by
  classical
  have h := case3_drop_of_extra_set (E := us.toFinset) (d := d) hv hLv h4 hS' hvNot hL'
    (fun u hu ↦ hus_S u (List.mem_toFinset.mp hu))
    (fun hvE ↦ hus_v v (List.mem_toFinset.mp hvE) rfl)
    (fun u hu ↦ (hus_cond u (List.mem_toFinset.mp hu)).elim Or.inl
      fun ⟨huS', h2, h1⟩ ↦ Or.inr ⟨huS', Or.inl ⟨h2, h1⟩⟩)
  rwa [List.toFinset_card_of_nodup hnodup] at h

/-- Erasing one extra size-`≥ 2` vertex `u ∈ S \ {v}` from `S'` drops Case 3 measure by `≥ 7`. -/
theorem case3_drop_erased_one {S' : Finset V} {L' : V → Finset (Fin 3)} {v u : V}
    {d : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hS' : S' ⊆ (by classical exact S.erase v))
    (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) (huS : u ∈ S) (huv : u ≠ v) (hu' : u ∉ S')
    (hLu : 2 ≤ (L u).card) : subScaledMeasure S' L' + 7 ≤ subScaledMeasure S L := by
  classical
  simpa using case3_drop_of_extra_set (E := {u}) (d := d) hv hLv h4
    (hS'.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hS' h)) hL'
    (Finset.singleton_subset_iff.mpr huS) (Finset.notMem_singleton.mpr huv.symm)
    fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ Or.inl ⟨hu', hLu⟩

/-- Erasing two distinct size-`≥ 2` vertices `u₁, u₂ ∈ S \ {v}` drops Case 3 measure by `≥ 8`. -/
theorem case3_drop_erased_pair {S' : Finset V} {L' : V → Finset (Fin 3)} {v u₁ u₂ : V}
    {d : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hS' : S' ⊆ (by classical exact S.erase v))
    (hL' : ∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (hu₁v : u₁ ≠ v) (hu₂v : u₂ ≠ v) (hu₁₂ : u₁ ≠ u₂) (hu₁' : u₁ ∉ S') (hu₂' : u₂ ∉ S')
    (hLu₁ : 2 ≤ (L u₁).card) (hLu₂ : 2 ≤ (L u₂).card) :
    subScaledMeasure S' L' + 8 ≤ subScaledMeasure S L := by
  classical
  have h := case3_drop_of_extra_set (E := {u₁, u₂}) (d := d) hv hLv h4
    (hS'.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hS' h)) hL'
    (Finset.insert_subset_iff.mpr ⟨hu₁S, Finset.singleton_subset_iff.mpr hu₂S⟩)
    (by simp [hu₁v.symm, hu₂v.symm]) fun z hz ↦ (Finset.mem_insert.mp hz).elim
      (fun h ↦ h ▸ Or.inl ⟨hu₁', hLu₁⟩) fun h ↦ (Finset.mem_singleton.mp h) ▸ Or.inl ⟨hu₂', hLu₂⟩
  rw [Finset.card_pair hu₁₂] at h; omega

private lemma distinct_of_univ_fin3 {a b c : Fin 3}
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h0 := huniv 0; have h1 := huniv 1; have h2 := huniv 2
  clear huniv; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Package three `DualChildOk` branches into `Case3BranchRes G S L v`. -/
theorem case3_mk_three_dual {v : V} {a b c : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    {k₁ k₂ k₃ : ℕ} {S₁ S₂ S₃ : Finset V} {L₁ L₂ L₃ : V → Finset (Fin 3)} {wa wb wc : ℝ}
    (hsum : branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃ ≤
      (249 : ℝ) / 250)
    (hwsum : wa + wb + wc ≤ (249 : ℝ) / 250)
    (h₁ : DualChildOk G S L v a k₁ S₁ L₁ wa) (h₂ : DualChildOk G S L v b k₂ S₂ L₂ wb)
    (h₃ : DualChildOk G S L v c k₃ S₃ L₃ wc) : Case3BranchRes G S L v := by
  classical
  obtain ⟨hab, hac, hbc⟩ := distinct_of_univ_fin3 huniv
  have hcard_er : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
  refine ⟨⟨[(k₁, S₁, L₁), (k₂, S₂, L₂), (k₃, S₃, L₃)], by simp,
      by simpa [add_assoc] using hsum, fun ch hch ↦ ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl
    · exact ⟨h₁.1.1, lt_of_le_of_lt (Finset.card_le_card h₁.1.1) hcard_er, h₁.1.2.2⟩
    · exact ⟨h₂.1.1, lt_of_le_of_lt (Finset.card_le_card h₂.1.1) hcard_er, h₂.1.2.2⟩
    · exact ⟨h₃.1.1, lt_of_le_of_lt (Finset.card_le_card h₃.1.1) hcard_er, h₃.1.2.2⟩
  · rw [case3_split_three_colors hv hLv huniv, h₁.1.2.1, h₂.1.2.1, h₃.1.2.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  · let wFn : Fin 3 → ℝ := fun d ↦ if d = a then wa else if d = b then wb else wc
    have hsum3 : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f a + f b + f c := fun f ↦ by
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | ring
    have hw_eq : wFn 0 + wFn 1 + wFn 2 = wa + wb + wc := by
      rw [hsum3 wFn]; simp [wFn, hab.symm, hac.symm, hbc.symm]
    have hwSpec : ∀ d : Fin 3, BranchColorSpec G S L v d (wFn d) := fun d ↦ by
      rcases huniv d with rfl | rfl | rfl
      · simpa [wFn] using h₁.2
      · simpa [wFn, hab.symm] using h₂.2
      · simpa [wFn, hac.symm, hbc.symm] using h₃.2
    exact ⟨wFn 0, wFn 1, wFn 2, hw_eq ▸ hwsum, hwSpec 0, hwSpec 1, hwSpec 2⟩

/-- Package three `UnitChildOk` branches into `Case3BranchRes G S L v`. -/
theorem case3_mk_three_unit {v : V} {a b c : Fin 3} (hv : v ∈ S) (hLv : (L v).card = 3)
    (huniv : ∀ d : Fin 3, d = a ∨ d = b ∨ d = c)
    {k₁ k₂ k₃ : ℕ} {S₁ S₂ S₃ : Finset V} {L₁ L₂ L₃ : V → Finset (Fin 3)}
    (hsum : branchingRoot⁻¹ ^ k₁ + branchingRoot⁻¹ ^ k₂ + branchingRoot⁻¹ ^ k₃ ≤
      (249 : ℝ) / 250)
    (h₁ : UnitChildOk G S L v a k₁ S₁ L₁) (h₂ : UnitChildOk G S L v b k₂ S₂ L₂)
    (h₃ : UnitChildOk G S L v c k₃ S₃ L₃) : Case3BranchRes G S L v :=
  case3_mk_three_dual hv hLv huniv hsum hsum h₁.toDual h₂.toDual h₃.toDual

/-- Sequential two-vertex unit elimination `(u₁ ← e₁, u₂ ← e₂)` after coloring `v ← d`. -/
theorem case3_erase_two_after_v {v u₁ u₂ : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂)
    (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂) (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂)
    (hLu₁ : L u₁ = {d, e₁}) (hLu₂ : L u₂ = {d, e₂}) :
    let S' : Finset V := by classical exact ((S.erase v).erase u₁).erase u₂
    let L' := colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))
    S' ⊆ (by classical exact S.erase v) ∧ (HasSubgraphListColoring G
      (by classical exact S.erase v) (colorUpdate G v d L) ↔ HasSubgraphListColoring G S' L') ∧
    (HasSubgraphRelaxedCondition G S L → HasSubgraphRelaxedCondition G S' L') ∧
    (∀ x ∈ S', L' x ⊆ colorUpdate G u₁ e₁ (colorUpdate G v d L) x) ∧
    (∀ x ∈ S', L' x ⊆ colorUpdate G v d L x) ∧ (u₁ ∉ S' ∧ u₂ ∉ S') ∧
    UnitReducesTo G (by classical exact S.erase v) (colorUpdate G v d L) S' L' := by
  classical
  intro S' L'
  have hLu₁' := colorUpdate_pair_left hvu₁ hne₁ hLu₁
  have hLu₂' : colorUpdate G u₁ e₁ (colorUpdate G v d L) u₂ = {e₂} := by
    by_cases hadj : G.Adj u₁ u₂
    · rw [colorUpdate_of_adj hadj, colorUpdate_pair_left hvu₂ hne₂ hLu₂,
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem
          (Finset.notMem_singleton.mpr (hsep.resolve_left (not_not_intro hadj)))]
    · rw [colorUpdate_of_not_adj hadj, colorUpdate_pair_left hvu₂ hne₂ hLu₂]
  have hu₁_sv : u₁ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩
  have hu₂_sv1 : u₂ ∈ (S.erase v).erase u₁ :=
    Finset.mem_erase.mpr ⟨hu₁₂.symm, Finset.mem_erase.mpr ⟨hvu₂.ne', hu₂S⟩⟩
  have hR₁ := colorUpdate_erase_unit (G := G) hu₁_sv hLu₁'
  have hR₂ := colorUpdate_erase_unit (G := G) hu₂_sv1 hLu₂'
  refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), hR₁.1.trans hR₂.1,
    fun hInv ↦ hR₂.2.1 (hR₁.2.1 (hInv.colorUpdate_erase v d)),
    fun x _ ↦ colorUpdate_subset _ _ _ _ _,
    fun x _ ↦ (colorUpdate_subset _ _ _ _ _).trans (colorUpdate_subset _ _ _ _ _),
    ⟨fun h ↦ Finset.notMem_erase u₁ _ (Finset.mem_of_mem_erase h), Finset.notMem_erase u₂ _⟩,
    UnitReducesTo.unit_head hu₁_sv hLu₁'
      (UnitReducesTo.unit_head hu₂_sv1 hLu₂' (UnitReducesTo.refl G S' L'))⟩

/-- Witness helper placing `w ∈ subNeighbors G (S.erase v) u₁` into `TwinNbrOk`. -/
theorem nbr_u1_ok {v u₁ u₂ w : V} {e₁ e₂ : Fin 3} (hn₁₂ : ¬ G.Adj u₁ u₂)
    (hw : w ∈ subNeighbors G (by classical exact S.erase v) u₁) (hw2 : (L w).card = 2)
    (hew : e₁ ∈ L w) : TwinNbrOk G S L v u₁ u₂ e₁ e₂ w :=
  ⟨(mem_subNeighbors.mp hw).1, (mem_subNeighbors.mp hw).2.ne',
    fun h ↦ hn₁₂ (h ▸ (mem_subNeighbors.mp hw).2), hw2, Or.inl ⟨(mem_subNeighbors.mp hw).2, hew⟩⟩

/-- Eliminating a degree-`≤ 1` vertex `u ∈ S'` whose neighbors all have list size `≤ 2`. -/
theorem case3_subcase2_elim_u {S' : Finset V} {L' : V → Finset (Fin 3)} {u : V}
    (hu : u ∈ S') (hInv' : HasSubgraphRelaxedCondition G S' L')
    (hdeg : (subNeighbors G S' u).card ≤ 1)
    (hN2 : ∀ w ∈ subNeighbors G S' u, (L' w).card ≤ 2) :
    ¬ HasSubgraphListColoring G S' L' ∨ ∃ L'' : V → Finset (Fin 3),
      (HasSubgraphListColoring G S' L' ↔
        HasSubgraphListColoring G (by classical exact S'.erase u) L'') ∧
      HasSubgraphRelaxedCondition G (by classical exact S'.erase u) L'' ∧
      (∀ x, L'' x ⊆ L' x) := by
  classical
  by_cases h0 : (L' u).card = 0
  · exact Or.inl (not_hasSubgraphListColoring_of_empty_mem hu (Finset.card_eq_zero.mp h0))
  · by_cases h1 : (L' u).card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
      have hR := colorUpdate_erase_unit (G := G) hu he
      exact Or.inr ⟨colorUpdate G u e L', hR.1, hR.2.1 hInv', colorUpdate_subset G u e L'⟩
    · have hR := erase_of_subNeighbors_le_one_and_le_two (by omega) hdeg hN2
      exact Or.inr ⟨L', hR.1, hR.2 hInv', fun _ ↦ Finset.Subset.rfl⟩

section WithCase3

variable {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
  (h4 : (subListSizeNeighbors G S L 3 v).card = 4) (hInv : HasSubgraphRelaxedCondition G S L)
include hv hLv h4 hInv

/-- Trivial single-step Case 3 branch `(S.erase v, colorUpdate G v d L)` with drop `6`. -/
theorem case3_trivial_branch (d : Fin 3) :
    UnitChildOk G S L v d 6 (by classical exact S.erase v) (colorUpdate G v d L) := by
  classical
  refine ⟨⟨Finset.Subset.rfl, Iff.rfl, hInv.colorUpdate_erase v d, ?_⟩, UnitReducesTo.refl _ _ _⟩
  simpa using case3_drop_of_extra_set (S' := S.erase v) (L' := colorUpdate G v d L) (E := ∅)
    hv hLv h4 (Finset.erase_subset v S) (Finset.notMem_erase v S) (fun _ _ ↦ Finset.Subset.rfl)
    (Finset.empty_subset _) (Finset.notMem_empty _) (by simp)

/-- Eliminating `u₁` (`L u₁ = {d, e}`) plus `ws` of its size-`2` neighbors in `S.erase v`. -/
theorem case3_erase_u1_branch {u₁ : V} {d e : Fin 3} (hu₁S : u₁ ∈ S) (hvu₁ : G.Adj v u₁)
    (hne : d ≠ e) (hLu₁ : L u₁ = {d, e}) (ws : List V) (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, w ∈ subNeighbors G (by classical exact S.erase v) u₁ ∧
      (L w).card = 2 ∧ e ∈ L w) :
    UnitChildOk G S L v d (7 + ws.length) (by classical exact (S.erase v).erase u₁)
      (colorUpdate G u₁ e (colorUpdate G v d L)) := by
  classical
  have hu₁_sv : u₁ ∈ S.erase v := Finset.mem_erase.mpr ⟨hvu₁.ne', hu₁S⟩
  have hLu₁' := colorUpdate_pair_left hvu₁ hne hLu₁
  have hR := colorUpdate_erase_unit (G := G) hu₁_sv hLu₁'
  have hsub : (S.erase v).erase u₁ ⊆ S.erase v := Finset.erase_subset _ _
  have hm := case3_drop_erased_and_le_one (S' := (S.erase v).erase u₁)
    (L' := colorUpdate G u₁ e (colorUpdate G v d L)) (d := d) hv hLv h4
    (hsub.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub h))
    (fun x _ ↦ colorUpdate_subset _ _ _ _ _) (u₁ :: ws)
    (List.nodup_cons.mpr ⟨fun h ↦ notMem_subNeighbors_self G _ u₁ (hws u₁ h).1, hnodup⟩)
    (fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hu₁S)
      fun hw ↦ Finset.mem_of_mem_erase (mem_subNeighbors.mp (hws u hw).1).1)
    (fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hvu₁.ne')
      fun hw ↦ (Finset.mem_erase.mp (mem_subNeighbors.mp (hws u hw).1).1).1)
    (fun u hu ↦ (List.mem_cons.mp hu).elim
      (fun h ↦ by
        rw [h]; exact Or.inl ⟨Finset.notMem_erase u₁ _, by rw [hLu₁, Finset.card_pair hne]⟩)
      fun hw ↦ by
        rcases hws u hw with ⟨hwN, hw2, hew⟩
        have hsubw : colorUpdate G u₁ e (colorUpdate G v d L) u ⊆ (L u).erase e := fun c hc ↦
          Finset.mem_erase.mpr ⟨(mem_colorUpdate.mp hc).2 (mem_subNeighbors.mp hwN).2,
            colorUpdate_subset _ _ _ _ _ (mem_colorUpdate.mp hc).1⟩
        exact Or.inr ⟨Finset.mem_erase.mpr ⟨(mem_subNeighbors.mp hwN).2.ne',
          (mem_subNeighbors.mp hwN).1⟩, hw2,
          (Finset.card_le_card hsubw).trans_eq (by rw [Finset.card_erase_of_mem hew, hw2])⟩)
  exact ⟨⟨hsub, hR.1, hR.2.1 (hInv.colorUpdate_erase v d),
      by simp only [List.length_cons] at hm; omega⟩,
    UnitReducesTo.unit_head hu₁_sv hLu₁' (UnitReducesTo.refl _ _ _)⟩

/-- `case3_erase_u1_branch` with `0` extra neighbors (`drop ≥ 7`). -/
theorem case3_u1_k0 {u₁ : V} {d e : Fin 3} (hu₁S : u₁ ∈ S) (hvu₁ : G.Adj v u₁)
    (hne : d ≠ e) (hLu₁ : L u₁ = {d, e}) : UnitChildOk G S L v d 7
      (by classical exact (S.erase v).erase u₁) (colorUpdate G u₁ e (colorUpdate G v d L)) := by
  simpa using case3_erase_u1_branch hv hLv h4 hInv hu₁S hvu₁ hne hLu₁ [] List.nodup_nil (by simp)

/-- `case3_erase_u1_branch` with `1` extra neighbor (`drop ≥ 8`). -/
theorem case3_u1_k1 {u₁ w : V} {d e : Fin 3} (hu₁S : u₁ ∈ S) (hvu₁ : G.Adj v u₁)
    (hne : d ≠ e) (hLu₁ : L u₁ = {d, e})
    (hw : w ∈ subNeighbors G (by classical exact S.erase v) u₁) (hw2 : (L w).card = 2)
    (hew : e ∈ L w) : UnitChildOk G S L v d 8 (by classical exact (S.erase v).erase u₁)
      (colorUpdate G u₁ e (colorUpdate G v d L)) := by
  simpa using case3_erase_u1_branch hv hLv h4 hInv hu₁S hvu₁ hne hLu₁ [w]
    (List.nodup_singleton w) (fun z hz ↦ (List.mem_singleton.mp hz) ▸ ⟨hw, hw2, hew⟩)

/-- `case3_erase_u1_branch` with `2` extra neighbors (`drop ≥ 9`). -/
theorem case3_u1_k2 {u₁ w₁ w₂ : V} {d e : Fin 3} (hu₁S : u₁ ∈ S) (hvu₁ : G.Adj v u₁)
    (hne : d ≠ e) (hLu₁ : L u₁ = {d, e}) (hw₁₂ : w₁ ≠ w₂)
    (hw₁ : w₁ ∈ subNeighbors G (by classical exact S.erase v) u₁) (hw₁2 : (L w₁).card = 2)
    (hew₁ : e ∈ L w₁) (hw₂ : w₂ ∈ subNeighbors G (by classical exact S.erase v) u₁)
    (hw₂2 : (L w₂).card = 2) (hew₂ : e ∈ L w₂) : UnitChildOk G S L v d 9
      (by classical exact (S.erase v).erase u₁) (colorUpdate G u₁ e (colorUpdate G v d L)) := by
  simpa using case3_erase_u1_branch hv hLv h4 hInv hu₁S hvu₁ hne hLu₁ [w₁, w₂]
    (nodup_pair_list hw₁₂) (fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h ▸ ⟨hw₁, hw₁2, hew₁⟩) fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hw₂, hw₂2, hew₂⟩)

/-- Eliminating `u₁, u₂` plus `ws` of their `TwinNbrOk` neighbors (`drop ≥ 8 + ws.length`). -/
theorem case3_erase_u1_u2_branch {u₁ u₂ : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂)
    (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂) (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂) (hLu₁ : L u₁ = {d, e₁})
    (hLu₂ : L u₂ = {d, e₂}) (ws : List V) (hnodup : ws.Nodup)
    (hws : ∀ w ∈ ws, TwinNbrOk G S L v u₁ u₂ e₁ e₂ w) :
    UnitChildOk G S L v d (8 + ws.length) (by classical exact ((S.erase v).erase u₁).erase u₂)
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) := by
  classical
  let S' := ((S.erase v).erase u₁).erase u₂
  let L' := colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))
  obtain ⟨hsub, hcol, hinv, _, hL_v, hnot, hunit⟩ :=
    case3_erase_two_after_v hu₁S hu₂S hvu₁ hvu₂ hu₁₂ hsep hne₁ hne₂ hLu₁ hLu₂
  have hm := case3_drop_erased_and_le_one (S' := S') (L' := L') (d := d) hv hLv h4
    (hsub.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub h)) hL_v
    (u₁ :: u₂ :: ws) (List.nodup_cons.mpr
      ⟨fun h ↦ (List.mem_cons.mp h).elim hu₁₂ fun hw ↦ (hws u₁ hw).2.1 rfl,
       List.nodup_cons.mpr ⟨fun hw ↦ (hws u₂ hw).2.2.1 rfl, hnodup⟩⟩)
    (fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hu₁S) fun hu' ↦
      (List.mem_cons.mp hu').elim (fun h ↦ h ▸ hu₂S)
        fun hw ↦ Finset.mem_of_mem_erase (hws u hw).1)
    (fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hvu₁.ne') fun hu' ↦
      (List.mem_cons.mp hu').elim (fun h ↦ h ▸ hvu₂.ne')
        fun hw ↦ (Finset.mem_erase.mp (hws u hw).1).1)
    (fun u hu ↦ by
      rcases List.mem_cons.mp hu with h | hu'
      · rw [h]; exact Or.inl ⟨hnot.1, by rw [hLu₁, Finset.card_pair hne₁]⟩
      · rcases List.mem_cons.mp hu' with h | hw
        · rw [h]; exact Or.inl ⟨hnot.2, by rw [hLu₂, Finset.card_pair hne₂]⟩
        · rcases hws u hw with ⟨hwSv, hwu₁, hwu₂, hw2, hadj⟩
          have hwS' : u ∈ S' := Finset.mem_erase.mpr ⟨hwu₂, Finset.mem_erase.mpr ⟨hwu₁, hwSv⟩⟩
          have drop1 : ∀ {e : Fin 3}, (∀ c ∈ L' u, c ≠ e) → e ∈ L u → (L' u).card ≤ 1 :=
            fun hne he ↦ (Finset.card_le_card fun c hc ↦ Finset.mem_erase.mpr ⟨hne c hc,
              colorUpdate_subset _ _ _ _ _ (hL_v u hwS' hc)⟩).trans_eq
              (by rw [Finset.card_erase_of_mem he, hw2])
          exact Or.inr ⟨hwS', hw2, hadj.elim
            (fun ⟨h1, he⟩ ↦ drop1
              (fun _ hc ↦ (mem_colorUpdate.mp (colorUpdate_subset _ _ _ _ _ hc)).2 h1) he)
            fun ⟨h2, he⟩ ↦ drop1 (fun _ hc ↦ (mem_colorUpdate.mp hc).2 h2) he⟩)
  exact ⟨⟨hsub, hcol, hinv hInv,
      by dsimp only [S', L'] at hm; simp only [List.length_cons] at hm; omega⟩, hunit⟩

/-- `case3_erase_u1_u2_branch` with `1` extra `TwinNbrOk` neighbor (`drop ≥ 9`). -/
theorem case3_u1u2_k1 {u₁ u₂ w : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂) (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂)
    (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂) (hLu₁ : L u₁ = {d, e₁}) (hLu₂ : L u₂ = {d, e₂})
    (hw : TwinNbrOk G S L v u₁ u₂ e₁ e₂ w) :
    UnitChildOk G S L v d 9 (by classical exact ((S.erase v).erase u₁).erase u₂)
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) := by
  simpa using case3_erase_u1_u2_branch hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ hsep hne₁ hne₂
    hLu₁ hLu₂ [w] (List.nodup_singleton w) (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hw)

/-- `case3_erase_u1_u2_branch` with `2` extra `TwinNbrOk` neighbors (`drop ≥ 10`). -/
theorem case3_u1u2_k2 {u₁ u₂ w₁ w₂ : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S) (hu₂S : u₂ ∈ S)
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂) (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂)
    (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂) (hLu₁ : L u₁ = {d, e₁}) (hLu₂ : L u₂ = {d, e₂})
    (hw₁₂ : w₁ ≠ w₂) (hw₁ : TwinNbrOk G S L v u₁ u₂ e₁ e₂ w₁)
    (hw₂ : TwinNbrOk G S L v u₁ u₂ e₁ e₂ w₂) :
    UnitChildOk G S L v d 10 (by classical exact ((S.erase v).erase u₁).erase u₂)
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) := by
  simpa using case3_erase_u1_u2_branch hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ hsep hne₁ hne₂
    hLu₁ hLu₂ [w₁, w₂] (nodup_pair_list hw₁₂) (fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h ▸ hw₁) fun h ↦ (List.mem_singleton.mp h) ▸ hw₂)

/-- Subcase 1 two-vertex elimination with extra size-`3` neighbor `u'₁` and set `W`. -/
theorem case3_subcase1_u'₁_pair_branch {u₁ u₂ u'₁ : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂)
    (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂) (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂)
    (hLu₁ : L u₁ = {d, e₁}) (hLu₂ : L u₂ = {d, e₂}) (hu₁u'₁ : G.Adj u₁ u'₁) (hu'₁S : u'₁ ∈ S)
    (hLu'₁ : (L u'₁).card = 3) (hu'₁_ne_v : u'₁ ≠ v) (W : Finset V) (hWS : W ⊆ S)
    (hvW : v ∉ W) (hu'₁W : u'₁ ∉ W) (hu₁W : u₁ ∉ W) (hu₂W : u₂ ∉ W)
    (hW : ∀ x ∈ W, ExtraDropCond G S (by classical exact ((S.erase v).erase u₁).erase u₂) L
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) v x) :
    UnitChildOk G S L v d (9 + W.card) (by classical exact ((S.erase v).erase u₁).erase u₂)
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) := by
  classical
  have hu'₁_ne_u₂ : u'₁ ≠ u₂ := fun h ↦ by rw [h, hLu₂, Finset.card_pair hne₂] at hLu'₁; omega
  obtain ⟨hsub, hcol, hinv, hL_u₁, hL_v, hnot, hunit⟩ :=
    case3_erase_two_after_v hu₁S hu₂S hvu₁ hvu₂ hu₁₂ hsep hne₁ hne₂ hLu₁ hLu₂
  have hm := case3_drop_u'₁_and_erased (W := insert u₁ (insert u₂ W)) hv hLv h4
    (hsub.trans (Finset.erase_subset v S)) (fun h ↦ Finset.notMem_erase v S (hsub h))
    hL_v hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v hne₁ hL_u₁
    (Finset.insert_subset_iff.mpr ⟨hu₁S, Finset.insert_subset_iff.mpr ⟨hu₂S, hWS⟩⟩)
    (by simp [hvu₁.ne, hvu₂.ne, hvW]) (by simp [hu₁u'₁.ne', hu'₁_ne_u₂, hu'₁W])
    fun x hx ↦ (Finset.mem_insert.mp hx).elim
      (fun h ↦ Or.inl ⟨h ▸ hnot.1, by rw [h, hLu₁, Finset.card_pair hne₁]⟩)
      fun hx' ↦ (Finset.mem_insert.mp hx').elim
        (fun h ↦ Or.inl ⟨h ▸ hnot.2, by rw [h, hLu₂, Finset.card_pair hne₂]⟩) (hW x)
  rw [Finset.card_insert_of_notMem (by simp [hu₁₂, hu₁W]),
    Finset.card_insert_of_notMem hu₂W] at hm
  exact ⟨⟨hsub, hcol, hinv hInv, by omega⟩, hunit⟩

/-- `case3_subcase1_u'₁_pair_branch` with `W = ∅` (`drop ≥ 9`). -/
theorem case3_subcase1_u'₁_pair0 {u₁ u₂ u'₁ : V} {d e₁ e₂ : Fin 3} (hu₁S : u₁ ∈ S)
    (hu₂S : u₂ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hu₁₂ : u₁ ≠ u₂)
    (hsep : ¬ G.Adj u₁ u₂ ∨ e₁ ≠ e₂) (hne₁ : d ≠ e₁) (hne₂ : d ≠ e₂)
    (hLu₁ : L u₁ = {d, e₁}) (hLu₂ : L u₂ = {d, e₂}) (hu₁u'₁ : G.Adj u₁ u'₁) (hu'₁S : u'₁ ∈ S)
    (hLu'₁ : (L u'₁).card = 3) (hu'₁_ne_v : u'₁ ≠ v) :
    UnitChildOk G S L v d 9 (by classical exact ((S.erase v).erase u₁).erase u₂)
      (colorUpdate G u₂ e₂ (colorUpdate G u₁ e₁ (colorUpdate G v d L))) := by
  simpa using case3_subcase1_u'₁_pair_branch hv hLv h4 hInv hu₁S hu₂S hvu₁ hvu₂ hu₁₂ hsep hne₁
    hne₂ hLu₁ hLu₂ hu₁u'₁ hu'₁S hLu'₁ hu'₁_ne_v ∅ (Finset.empty_subset _)
    (Finset.notMem_empty _) (Finset.notMem_empty _) (Finset.notMem_empty _)
    (Finset.notMem_empty _) (by simp)

/-- Helper for adjacent size-`2` neighbors `x, y` of `v` with identical list `L x = L y`:
branches `a, b` fail via `UnitFails` and branch `c` has drop `6`. -/
theorem case3_adj_same_list_one_child_dual {x y : V} (hL2 : ∀ z ∈ S, 2 ≤ (L z).card)
    (hx : x ∈ subListLeTwoNeighbors G S L v) (hy : y ∈ subListLeTwoNeighbors G S L v)
    (hadj : G.Adj x y) (hLxy : L x = L y) : Case3BranchRes G S L v := by
  classical
  rcases mem_subListLeTwoNeighbors.mp hx with ⟨⟨hxS, hvx⟩, hxle⟩
  rcases mem_subListLeTwoNeighbors.mp hy with ⟨⟨hyS, hvy⟩, _⟩
  obtain ⟨a, b, c, hab, hac, hbc, hLx, huniv⟩ :=
    exists_distinct_fin3_of_card_eq_two (le_antisymm hxle (hL2 x hxS))
  obtain ⟨⟨hnoA, hnoB⟩, ⟨hfA, hfB⟩⟩ := case3_not_col_of_adj_same_pair hxS hyS hvx hvy hadj hab
    hLx (hLxy.symm.trans hLx)
  have h1 := case3_trivial_branch hv hLv h4 hInv c
  refine ⟨⟨[(6, S.erase v, colorUpdate G v c L)], by simp,
      by simpa using branchingRoot_inv_pow_six_le, fun ch hch ↦ ?_,
      by rw [case3_split_three_colors hv hLv huniv]; simp [hnoA, hnoB]⟩, ?_⟩
  · rw [List.mem_singleton.mp hch]
    exact ⟨h1.1.1, Finset.card_erase_lt_of_mem hv, h1.1.2.2⟩
  · let wFn : Fin 3 → ℝ := fun d ↦ if d = c then branchingRoot⁻¹ ^ 6 else 0
    have hsum : wFn 0 + wFn 1 + wFn 2 ≤ (249 : ℝ) / 250 := by
      have heq : wFn 0 + wFn 1 + wFn 2 = branchingRoot⁻¹ ^ 6 := by
        fin_cases c <;> simp [wFn]
      exact heq ▸ branchingRoot_inv_pow_six_le
    have hspec : ∀ d : Fin 3, BranchColorSpec G S L v d (wFn d) := fun d ↦ by
      rcases huniv d with hd | hd | hd
      · rw [hd, show wFn a = 0 by simp [wFn, hac]]; exact Or.inl ⟨rfl, hfA⟩
      · rw [hd, show wFn b = 0 by simp [wFn, hbc]]; exact Or.inl ⟨rfl, hfB⟩
      · rw [hd, show wFn c = branchingRoot⁻¹ ^ 6 by simp [wFn]]; exact h1.toDual.2
    exact ⟨wFn 0, wFn 1, wFn 2, hsum, hspec 0, hspec 1, hspec 2⟩

end WithCase3

end Helpers

end Case3Core

end Papers.arxiv_2104_06547
