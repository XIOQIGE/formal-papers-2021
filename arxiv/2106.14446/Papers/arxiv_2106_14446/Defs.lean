module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Gan, Bo Li, Xiaowei Wu,
   "Approximately Envy-Free Budget-Feasible Allocation", arXiv:2106.14446,
   https://arxiv.org/abs/2106.14446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Shared Density Lemmas for Budget-Feasible Fair Allocation

This module formalizes Section 2 (Preliminaries), Definition 4.1 (Feasible configuration), and
Lemma 4.7 of Jiarui Gan, Bo Li,
and Xiaowei Wu, *"Approximately Envy-Free Budget-Feasible Allocation"* (`arXiv:2106.14446`),
together with shared density-dominance and greedy-trimming lemmas used across Sections 4–6.

We build directly on `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (representing
an ordered `(n + 1)`-partition `(X₀, X₁, …, Xₙ)` of `Fin m` with charity bundle
`X₀ = Finset.univ \ A.allocatedGoods`), `AdditiveValuation`, and `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `Papers.arxiv_2106_14446.charity`, `.bundlePlus`: charity bundle `X₀` and augmented agent
  indexing `N⁺ = N ∪ {0}` (`Option (Fin n)`) for `BundleAllocation n m`.
* `Papers.arxiv_2106_14446.BudgetInstance`: an instance `I = (s, v; B)` of `n` agents with
  positive budgets `B_i > 0` and `m` indivisible goods with positive sizes `s_j > 0` and
  nonnegative values `v_j ≥ 0`.
* `Papers.arxiv_2106_14446.BudgetInstance.IsBudgetFeasible`, `.IsTight`, `.IsFeasibleConfig`:
  budget feasibility, tightness against charity, and feasible configurations (Definition 4.1).
* `Papers.arxiv_2106_14446.BudgetInstance.IsAlphaEF`, `.IsEF`, `.IsAlphaEF1`, `.IsEF1`:
  budget-feasible `α`-approximate envy-freeness and `α`-EF1 (Section 2).
* `Papers.arxiv_2106_14446.BudgetInstance.densestItem`, `.minValAgent`, `.minDensityItem`:
  canonical deterministic tie-broken selectors on finite nonempty subsets.

## Main results

* `Papers.arxiv_2106_14446.BudgetInstance.exists_erase_val_le_of_dense_prefix_gt`:
  Lemma 4.7, the greedy charity comparison lemma.
* `Papers.arxiv_2106_14446.BudgetInstance.bundleVal_le_of_density_ge_of_size_le`:
  density-dominance inequality for subsets of a bundle.
* `Papers.arxiv_2106_14446.BudgetInstance.exists_trim_subset_size_gt`:
  minimum-density trimming lemma preserving average density, used in Section 6.2.
-/

public section

namespace Papers.arxiv_2106_14446

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Charity and Augmented Agent Indexing -/

section Charity

variable {n m : ℕ}

/-- The charity bundle `X₀ = M \ ⋃_{i ∈ N} X_i` of unallocated items (`arXiv:2106.14446`, §2). -/
@[expose] def charity (A : BundleAllocation n m) : Finset (Fin m) :=
  Finset.univ \ A.allocatedGoods

/-- Bundle indexed by `N⁺ = N ∪ {0}`, where `none` denotes the charity and `some i` denotes
agent `i ∈ N`. -/
@[expose] def bundlePlus (A : BundleAllocation n m) : Option (Fin n) → Finset (Fin m)
  | none => charity A
  | some i => A.bundle i

@[simp]
theorem bundlePlus_none (A : BundleAllocation n m) : bundlePlus A none = charity A := by
  simp only [bundlePlus]

@[simp]
theorem bundlePlus_some (A : BundleAllocation n m) (i : Fin n) :
    bundlePlus A (some i) = A.bundle i := by
  simp only [bundlePlus]

theorem mem_charity_iff {A : BundleAllocation n m} {g : Fin m} :
    g ∈ charity A ↔ g ∉ A.allocatedGoods := by
  simp only [charity, Finset.mem_sdiff, Finset.mem_univ, true_and]

@[simp]
theorem charity_empty : charity (BundleAllocation.empty : BundleAllocation n m) = Finset.univ := by
  simp only [charity, BundleAllocation.allocatedGoods_empty, Finset.sdiff_empty]

theorem charity_disjoint_bundle (A : BundleAllocation n m) (i : Fin n) :
    Disjoint (charity A) (A.bundle i) :=
  Finset.disjoint_left.2 fun _ hg hgi =>
    (mem_charity_iff.1 hg) (BundleAllocation.mem_allocatedGoods.2 ⟨i, hgi⟩)

@[simp]
theorem charity_relabel (A : BundleAllocation n m) (σ : Equiv.Perm (Fin n)) :
    charity (A.relabel σ) = charity A := by
  simp only [charity, BundleAllocation.allocatedGoods_relabel]

theorem charity_giveGood (A : BundleAllocation n m) (i : Fin n) (g : Fin m)
    (hg : g ∉ A.allocatedGoods) :
    charity (A.giveGood i g hg) = (charity A).erase g := by
  ext x
  simp only [mem_charity_iff, BundleAllocation.allocatedGoods_giveGood, Finset.mem_insert,
    Finset.mem_erase, not_or]

end Charity

/-! ### Budget-Feasible Fair Allocation Instances -/

/-- An instance `I = (s, v; B)` of the budget-feasible fair allocation problem with `n` agents,
`m` indivisible goods, positive item sizes `s_j > 0`, nonnegative identical item values `v_j ≥ 0`,
and positive agent budgets `B_i > 0` (`arXiv:2106.14446`, Section 2). -/
@[ext]
structure BudgetInstance (n m : ℕ) (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] where
  /-- Item sizes `s_j`. -/
  size : Fin m → R
  /-- Identical item values `v_j`. -/
  value : Fin m → R
  /-- Agent budgets `B_i`. -/
  budget : Fin n → R
  /-- Every item has strictly positive size `s_j > 0`. -/
  size_pos : ∀ g : Fin m, 0 < size g
  /-- Every item is a good with nonnegative value `v_j ≥ 0`. -/
  value_nonneg : ∀ g : Fin m, 0 ≤ value g
  /-- Every agent has strictly positive budget `B_i > 0`. -/
  budget_pos : ∀ i : Fin n, 0 < budget i

namespace BudgetInstance

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section Basic

variable (I : BudgetInstance n m R)

/-- Identical additive valuation profile induced by `I` on `CslibFrontier`'s
`AdditiveValuation` carrier. -/
def toAdditiveValuation : AdditiveValuation n m R where
  weight _ g := I.value g
  weight_nonneg _ g := I.value_nonneg g

@[simp]
theorem toAdditiveValuation_weight (i : Fin n) (g : Fin m) :
    I.toAdditiveValuation.weight i g = I.value g := by
  simp only [toAdditiveValuation]

/-- Total size `s(X) = ∑ j ∈ X, s_j` of a bundle `X`. -/
@[expose] def bundleSize (X : Finset (Fin m)) : R :=
  ∑ g ∈ X, I.size g

/-- Total value `v(X) = ∑ j ∈ X, v_j` of a bundle `X`. -/
@[expose] def bundleVal (X : Finset (Fin m)) : R :=
  ∑ g ∈ X, I.value g

/-- Item density `ρ_g = v_g / s_g`. -/
@[expose] def density (g : Fin m) : R :=
  I.value g / I.size g

/-- Average density `ρ(X) = v(X) / s(X)` of a bundle `X`. -/
def avgDensity (X : Finset (Fin m)) : R :=
  I.bundleVal X / I.bundleSize X

theorem bundleSize_eq_sum (X : Finset (Fin m)) :
    I.bundleSize X = ∑ g ∈ X, I.size g := rfl

theorem bundleVal_eq_sum (X : Finset (Fin m)) :
    I.bundleVal X = ∑ g ∈ X, I.value g := rfl

theorem density_eq_div (g : Fin m) :
    I.density g = I.value g / I.size g := rfl

@[simp]
theorem bundleSize_empty : I.bundleSize ∅ = 0 := by
  simp only [bundleSize, Finset.sum_empty]

@[simp]
theorem bundleVal_empty : I.bundleVal ∅ = 0 := by
  simp only [bundleVal, Finset.sum_empty]

@[simp]
theorem bundleSize_singleton (g : Fin m) : I.bundleSize {g} = I.size g := by
  simp only [bundleSize, Finset.sum_singleton]

@[simp]
theorem bundleVal_singleton (g : Fin m) : I.bundleVal {g} = I.value g := by
  simp only [bundleVal, Finset.sum_singleton]

theorem toAdditiveValuation_bundleVal (i : Fin n) (X : Finset (Fin m)) :
    I.toAdditiveValuation.bundleVal i X = I.bundleVal X := by
  simp only [AdditiveValuation.bundleVal, toAdditiveValuation_weight, bundleVal]

theorem bundleSize_insert {g : Fin m} {X : Finset (Fin m)} (hg : g ∉ X) :
    I.bundleSize (insert g X) = I.bundleSize X + I.size g := by
  simp only [bundleSize, Finset.sum_insert hg, add_comm]

theorem bundleVal_insert {g : Fin m} {X : Finset (Fin m)} (hg : g ∉ X) :
    I.bundleVal (insert g X) = I.bundleVal X + I.value g := by
  simp only [bundleVal, Finset.sum_insert hg, add_comm]

theorem bundleSize_erase_add {g : Fin m} {X : Finset (Fin m)} (hg : g ∈ X) :
    I.bundleSize (X.erase g) + I.size g = I.bundleSize X := by
  have h := I.bundleSize_insert (g := g) (X := X.erase g) (Finset.notMem_erase g X)
  simpa only [Finset.insert_erase hg] using h.symm

theorem bundleVal_erase_add {g : Fin m} {X : Finset (Fin m)} (hg : g ∈ X) :
    I.bundleVal (X.erase g) + I.value g = I.bundleVal X := by
  have h := I.bundleVal_insert (g := g) (X := X.erase g) (Finset.notMem_erase g X)
  simpa only [Finset.insert_erase hg] using h.symm

theorem bundleSize_erase {g : Fin m} {X : Finset (Fin m)} (hg : g ∈ X) :
    I.bundleSize (X.erase g) = I.bundleSize X - I.size g :=
  eq_sub_of_add_eq (I.bundleSize_erase_add hg)

theorem bundleVal_erase {g : Fin m} {X : Finset (Fin m)} (hg : g ∈ X) :
    I.bundleVal (X.erase g) = I.bundleVal X - I.value g :=
  eq_sub_of_add_eq (I.bundleVal_erase_add hg)

theorem bundleSize_sdiff_add {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleSize (T \ S) + I.bundleSize S = I.bundleSize T := by
  simpa only [bundleSize] using Finset.sum_sdiff hST

theorem bundleVal_sdiff_add {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleVal (T \ S) + I.bundleVal S = I.bundleVal T := by
  simpa only [bundleVal] using Finset.sum_sdiff hST

theorem bundleSize_union {S T : Finset (Fin m)} (h : Disjoint S T) :
    I.bundleSize (S ∪ T) = I.bundleSize S + I.bundleSize T :=
  Finset.sum_union h

theorem bundleVal_union {S T : Finset (Fin m)} (h : Disjoint S T) :
    I.bundleVal (S ∪ T) = I.bundleVal S + I.bundleVal T :=
  Finset.sum_union h

theorem bundleSize_nonneg (X : Finset (Fin m)) : 0 ≤ I.bundleSize X :=
  Finset.sum_nonneg fun g _ => (I.size_pos g).le

theorem bundleSize_pos {X : Finset (Fin m)} (hX : X.Nonempty) : 0 < I.bundleSize X :=
  Finset.sum_pos (fun g _ => I.size_pos g) hX

theorem bundleVal_nonneg (X : Finset (Fin m)) : 0 ≤ I.bundleVal X :=
  Finset.sum_nonneg fun g _ => I.value_nonneg g

theorem density_nonneg (g : Fin m) : 0 ≤ I.density g :=
  div_nonneg (I.value_nonneg g) (I.size_pos g).le

theorem density_mul_size (g : Fin m) : I.density g * I.size g = I.value g :=
  div_mul_cancel₀ _ (I.size_pos g).ne'

theorem density_le_iff {g₁ g₂ : Fin m} :
    I.density g₁ ≤ I.density g₂ ↔ I.value g₁ * I.size g₂ ≤ I.value g₂ * I.size g₁ := by
  simp only [density, div_le_div_iff₀ (I.size_pos g₁) (I.size_pos g₂)]

theorem density_lt_iff {g₁ g₂ : Fin m} :
    I.density g₁ < I.density g₂ ↔ I.value g₁ * I.size g₂ < I.value g₂ * I.size g₁ := by
  simp only [density, div_lt_div_iff₀ (I.size_pos g₁) (I.size_pos g₂)]

@[gcongr]
theorem bundleSize_mono {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleSize S ≤ I.bundleSize T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ => (I.size_pos g).le

@[gcongr]
theorem bundleVal_mono {S T : Finset (Fin m)} (hST : S ⊆ T) :
    I.bundleVal S ≤ I.bundleVal T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ => I.value_nonneg g

theorem bundleSize_le_insert (g : Fin m) (X : Finset (Fin m)) :
    I.bundleSize X ≤ I.bundleSize (insert g X) :=
  I.bundleSize_mono (Finset.subset_insert g X)

theorem bundleVal_le_insert (g : Fin m) (X : Finset (Fin m)) :
    I.bundleVal X ≤ I.bundleVal (insert g X) :=
  I.bundleVal_mono (Finset.subset_insert g X)

theorem bundleVal_erase_le (g : Fin m) (X : Finset (Fin m)) :
    I.bundleVal (X.erase g) ≤ I.bundleVal X :=
  I.bundleVal_mono (Finset.erase_subset g X)

/-- A budget-feasible allocation satisfies `s(X_i) ≤ B_i` for every agent `i ∈ N`
(`arXiv:2106.14446`, Section 2). -/
@[expose] def IsBudgetFeasible (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, I.bundleSize (A.bundle i) ≤ I.budget i

theorem isBudgetFeasible_empty : I.IsBudgetFeasible BundleAllocation.empty := fun i => by
  simp only [BundleAllocation.empty_bundle, bundleSize_empty]
  exact (I.budget_pos i).le

/-- Agent `i` is *tight* under `A` if no unallocated item in the charity fits within her remaining
budget (`arXiv:2106.14446`, Section 2). -/
@[expose] def IsTight (A : BundleAllocation n m) (i : Fin n) : Prop :=
  ∀ g ∈ charity A, I.budget i < I.bundleSize (insert g (A.bundle i))

/-- A collection of bundles `A` is a *feasible configuration* if there exists a permutation
`σ : Equiv.Perm (Fin n)` of agents such that `A.relabel σ` is budget-feasible
(`arXiv:2106.14446`, Definition 4.1). -/
@[expose] def IsFeasibleConfig (A : BundleAllocation n m) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), I.IsBudgetFeasible (A.relabel σ)

theorem isFeasibleConfig_relabel_iff (A : BundleAllocation n m) (τ : Equiv.Perm (Fin n)) :
    I.IsFeasibleConfig (A.relabel τ) ↔ I.IsFeasibleConfig A := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.trans τ, fun i => ?_⟩
    simpa only [BundleAllocation.relabel_bundle, Equiv.trans_apply] using hσ i
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.trans τ.symm, fun i => ?_⟩
    simpa only [BundleAllocation.relabel_bundle, Equiv.trans_apply, Equiv.apply_symm_apply]
      using hσ i

theorem isFeasibleConfig_of_subset {A B : BundleAllocation n m}
    (hsub : ∀ i : Fin n, A.bundle i ⊆ B.bundle i) (hB : I.IsFeasibleConfig B) :
    I.IsFeasibleConfig A := by
  obtain ⟨σ, hσ⟩ := hB
  exact ⟨σ, fun i => (I.bundleSize_mono (hsub (σ i))).trans (hσ i)⟩

/-- `α`-approximate envy-freeness (`α`-EF) in the budget-feasible setting (`arXiv:2106.14446`,
Section 2): for every agent `i ∈ N`, every other agent or charity `j ∈ N⁺ \ {i}`, and every
sub-bundle `T ⊆ X_j` with `s(T) ≤ B_i`, we have `α · v(T) ≤ v(X_i)`. -/
@[expose] def IsAlphaEF (α : R) (A : BundleAllocation n m) : Prop :=
  ∀ (i : Fin n) (j : Option (Fin n)), j ≠ some i →
    ∀ T : Finset (Fin m), T ⊆ bundlePlus A j → I.bundleSize T ≤ I.budget i →
      α * I.bundleVal T ≤ I.bundleVal (A.bundle i)

/-- Exact budget-feasible envy-freeness (`1`-EF). -/
abbrev IsEF (A : BundleAllocation n m) : Prop := I.IsAlphaEF 1 A

/-- `α`-approximate envy-freeness up to one item (`α`-EF1) in the budget-feasible setting
(`arXiv:2106.14446`, Section 2): for every agent `i ∈ N`, every other agent or
charity `j ∈ N⁺ \ {i}`, and every nonempty sub-bundle `T ⊆ X_j` with `s(T) ≤ B_i`, there exists
`e ∈ T` such that `α · v(T \ {e}) ≤ v(X_i)`. -/
@[expose] def IsAlphaEF1 (α : R) (A : BundleAllocation n m) : Prop :=
  ∀ (i : Fin n) (j : Option (Fin n)), j ≠ some i →
    ∀ T : Finset (Fin m), T ⊆ bundlePlus A j → I.bundleSize T ≤ I.budget i →
      T.Nonempty → ∃ e ∈ T, α * I.bundleVal (T.erase e) ≤ I.bundleVal (A.bundle i)

/-- Exact budget-feasible envy-freeness up to one item (`1`-EF1). -/
abbrev IsEF1 (A : BundleAllocation n m) : Prop := I.IsAlphaEF1 1 A

/-- Equivalence with the disjunctive `EF1` formulation (parallel to `CslibFrontier`'s
`MonotoneValuation.IsEF1`) for nonnegative `α`. -/
theorem isAlphaEF1_iff_disj {α : R} (hα : 0 ≤ α) (A : BundleAllocation n m) :
    I.IsAlphaEF1 α A ↔
      ∀ (i : Fin n) (j : Option (Fin n)), j ≠ some i →
        ∀ T : Finset (Fin m), T ⊆ bundlePlus A j → I.bundleSize T ≤ I.budget i →
          α * I.bundleVal T ≤ I.bundleVal (A.bundle i) ∨
            ∃ e ∈ T, α * I.bundleVal (T.erase e) ≤ I.bundleVal (A.bundle i) := by
  constructor
  · intro h i j hij T hT hsT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (by simp only [bundleVal_empty, mul_zero]; exact I.bundleVal_nonneg _)
    · exact Or.inr (h i j hij T hT hsT hne)
  · intro h i j hij T hT hsT hne
    rcases h i j hij T hT hsT with hle | hex
    · obtain ⟨e, he⟩ := hne
      exact ⟨e, he, (mul_le_mul_of_nonneg_left (I.bundleVal_erase_le e T) hα).trans hle⟩
    · exact hex

/-- Every `α`-EF allocation is `α`-EF1 for `0 ≤ α`. -/
theorem IsAlphaEF.isAlphaEF1 {α : R} (hα : 0 ≤ α) {A : BundleAllocation n m}
    (hEF : I.IsAlphaEF α A) : I.IsAlphaEF1 α A :=
  (I.isAlphaEF1_iff_disj hα A).2 fun i j hij T hT hsT => Or.inl (hEF i j hij T hT hsT)

/-- Monotonicity of `α`-EF1 in the approximation ratio `α`. -/
theorem IsAlphaEF1.mono {α₁ α₂ : R} (hα : α₁ ≤ α₂) {A : BundleAllocation n m}
    (h : I.IsAlphaEF1 α₂ A) : I.IsAlphaEF1 α₁ A := fun i j hij T hT hsT hne => by
  obtain ⟨e, he, hle⟩ := h i j hij T hT hsT hne
  exact ⟨e, he, (mul_le_mul_of_nonneg_right hα (I.bundleVal_nonneg _)).trans hle⟩

/-- Any allocation is trivially `α`-EF1 whenever `α ≤ 0`. -/
theorem isAlphaEF1_of_nonpos {α : R} (hα : α ≤ 0) (A : BundleAllocation n m) :
    I.IsAlphaEF1 α A := fun _ _ _ _ _ _ ⟨e, he⟩ =>
  ⟨e, he, (mul_nonpos_of_nonpos_of_nonneg hα (I.bundleVal_nonneg _)).trans (I.bundleVal_nonneg _)⟩

/-- In the unconstrained setting (`s(M) ≤ B_i` for all `i`), any budget-feasible `1`-EF1
allocation satisfies `CslibFrontier`'s `MonotoneValuation.IsEF1`. -/
theorem IsEF1.toCslibEF1 {A : BundleAllocation n m} (hEF1 : I.IsEF1 A)
    (huncon : ∀ i : Fin n, I.bundleSize Finset.univ ≤ I.budget i) :
    I.toAdditiveValuation.toMonotoneValuation.IsEF1 A := by
  intro i j
  rcases eq_or_ne j i with rfl | hji
  · exact Or.inl le_rfl
  · rcases (A.bundle j).eq_empty_or_nonempty with hemp | hne
    · exact Or.inl (by
        simp only [AdditiveValuation.toMonotoneValuation_val, toAdditiveValuation_bundleVal, hemp,
          bundleVal_empty]
        exact I.bundleVal_nonneg _)
    · obtain ⟨e, he, hle⟩ := hEF1 i (some j) (by simpa using hji) (A.bundle j) Finset.Subset.rfl
        ((I.bundleSize_mono (Finset.subset_univ _)).trans (huncon i)) hne
      refine Or.inr ⟨e, he, ?_⟩
      simpa only [AdditiveValuation.toMonotoneValuation_val, toAdditiveValuation_bundleVal,
        Finset.sdiff_singleton_eq_erase, one_mul] using hle

/-- Re-indexing agents by a permutation `σ : Equiv.Perm (Fin n)` (used to reduce arbitrary budgets
to sorted budgets without loss of generality). -/
@[expose] def reindexAgents (σ : Equiv.Perm (Fin n)) : BudgetInstance n m R where
  size := I.size
  value := I.value
  budget := I.budget ∘ σ
  size_pos := I.size_pos
  value_nonneg := I.value_nonneg
  budget_pos i := I.budget_pos (σ i)

@[simp]
theorem reindexAgents_bundleSize (σ : Equiv.Perm (Fin n)) (X : Finset (Fin m)) :
    (I.reindexAgents σ).bundleSize X = I.bundleSize X := by
  simp only [reindexAgents, bundleSize]

@[simp]
theorem reindexAgents_bundleVal (σ : Equiv.Perm (Fin n)) (X : Finset (Fin m)) :
    (I.reindexAgents σ).bundleVal X = I.bundleVal X := by
  simp only [reindexAgents, bundleVal]

@[simp]
theorem reindexAgents_budget (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (I.reindexAgents σ).budget i = I.budget (σ i) := by
  simp only [reindexAgents, Function.comp_apply]

@[simp]
theorem reindexAgents_size (σ : Equiv.Perm (Fin n)) (g : Fin m) :
    (I.reindexAgents σ).size g = I.size g := by
  simp only [reindexAgents]

@[simp]
theorem reindexAgents_density (σ : Equiv.Perm (Fin n)) (g : Fin m) :
    (I.reindexAgents σ).density g = I.density g := by
  simp only [reindexAgents, density]

theorem isBudgetFeasible_reindexAgents_iff (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) :
    (I.reindexAgents σ).IsBudgetFeasible (A.relabel σ) ↔ I.IsBudgetFeasible A := by
  constructor
  · intro h i
    have hi := h (σ.symm i)
    simpa only [reindexAgents_bundleSize, reindexAgents_budget, BundleAllocation.relabel_bundle,
      Equiv.apply_symm_apply] using hi
  · intro h i
    simpa only [reindexAgents_bundleSize, reindexAgents_budget, BundleAllocation.relabel_bundle]
      using h (σ i)

theorem isAlphaEF1_reindexAgents_iff (σ : Equiv.Perm (Fin n)) {α : R} (A : BundleAllocation n m) :
    (I.reindexAgents σ).IsAlphaEF1 α (A.relabel σ) ↔ I.IsAlphaEF1 α A := by
  constructor
  · intro h i j hij T hT hsT hne
    cases j with
    | none =>
      have hT' : T ⊆ bundlePlus (A.relabel σ) none := by
        simpa only [bundlePlus_none, charity_relabel] using hT
      have hsT' : (I.reindexAgents σ).bundleSize T ≤ (I.reindexAgents σ).budget (σ.symm i) := by
        simpa only [reindexAgents_bundleSize, reindexAgents_budget, Equiv.apply_symm_apply]
          using hsT
      simpa only [reindexAgents_bundleVal, BundleAllocation.relabel_bundle,
        Equiv.apply_symm_apply] using h (σ.symm i) none (by simp) T hT' hsT' hne
    | some k =>
      have hne' : some (σ.symm k) ≠ some (σ.symm i) := fun hEq =>
        hij (congrArg some (σ.symm.injective (Option.some.inj hEq)))
      have hT' : T ⊆ bundlePlus (A.relabel σ) (some (σ.symm k)) := by
        simpa only [bundlePlus_some, BundleAllocation.relabel_bundle, Equiv.apply_symm_apply]
          using hT
      have hsT' : (I.reindexAgents σ).bundleSize T ≤ (I.reindexAgents σ).budget (σ.symm i) := by
        simpa only [reindexAgents_bundleSize, reindexAgents_budget, Equiv.apply_symm_apply]
          using hsT
      simpa only [reindexAgents_bundleVal, BundleAllocation.relabel_bundle,
        Equiv.apply_symm_apply] using h (σ.symm i) (some (σ.symm k)) hne' T hT' hsT' hne
  · intro h i j hij T hT hsT hne
    cases j with
    | none =>
      have hT' : T ⊆ bundlePlus A none := by
        simpa only [bundlePlus_none, charity_relabel] using hT
      have hsT' : I.bundleSize T ≤ I.budget (σ i) := by
        simpa only [reindexAgents_bundleSize, reindexAgents_budget] using hsT
      simpa only [reindexAgents_bundleVal, BundleAllocation.relabel_bundle] using
        h (σ i) none (by simp) T hT' hsT' hne
    | some k =>
      have hne' : some (σ k) ≠ some (σ i) := fun hEq =>
        hij (congrArg some (σ.injective (Option.some.inj hEq)))
      have hT' : T ⊆ bundlePlus A (some (σ k)) := by
        simpa only [bundlePlus_some, BundleAllocation.relabel_bundle] using hT
      have hsT' : I.bundleSize T ≤ I.budget (σ i) := by
        simpa only [reindexAgents_bundleSize, reindexAgents_budget] using hsT
      simpa only [reindexAgents_bundleVal, BundleAllocation.relabel_bundle] using
        h (σ i) (some (σ k)) hne' T hT' hsT' hne

/-- The minimum budget-to-size ratio `κ = min_{i ∈ N, j ∈ M} (B_i / s_j)` when `0 < n` and `0 < m`
(`arXiv:2106.14446`, Section 6). -/
def minBudgetRatio (hn : 0 < n) (hm : 0 < m) : R :=
  ((Finset.univ : Finset (Fin n × Fin m)).image fun p => I.budget p.1 / I.size p.2).min'
    ((Finset.univ_nonempty_iff.2 ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩).image _)

theorem minBudgetRatio_pos (hn : 0 < n) (hm : 0 < m) : 0 < I.minBudgetRatio hn hm := by
  have hmem := Finset.min'_mem
    ((Finset.univ : Finset (Fin n × Fin m)).image fun p => I.budget p.1 / I.size p.2)
    ((Finset.univ_nonempty_iff.2 ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩).image _)
  obtain ⟨⟨i, g⟩, -, hEq⟩ := Finset.mem_image.1 hmem
  rw [minBudgetRatio, ← hEq]
  exact div_pos (I.budget_pos i) (I.size_pos g)

theorem size_le_budget_div_minBudgetRatio (hn : 0 < n) (hm : 0 < m) (i : Fin n) (g : Fin m) :
    I.size g ≤ I.budget i / I.minBudgetRatio hn hm := by
  have hle : I.minBudgetRatio hn hm ≤ I.budget i / I.size g :=
    Finset.min'_le _ _ (Finset.mem_image.2 ⟨(i, g), Finset.mem_univ _, rfl⟩)
  rw [le_div_iff₀ (I.minBudgetRatio_pos hn hm)]
  have hmul : I.minBudgetRatio hn hm * I.size g ≤ I.budget i :=
    (le_div_iff₀ (I.size_pos g)).1 hle
  linarith [mul_comm (I.minBudgetRatio hn hm) (I.size g)]

/-! ### Canonical Deterministic Selectors -/

/-- Canonical densest item in a nonempty set `U ⊆ Fin m`, breaking ties by smallest item index. -/
def densestItem (U : Finset (Fin m)) (hU : U.Nonempty) : Fin m :=
  let maxD := (U.image I.density).max' (hU.image _)
  (U.filter fun g => I.density g = maxD).min' <| by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).max'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩

private theorem densestItem_spec (U : Finset (Fin m)) (hU : U.Nonempty) :
    I.densestItem U hU ∈ U ∧
      I.density (I.densestItem U hU) = (U.image I.density).max' (hU.image _) ∧
      ∀ g ∈ U, I.density g = I.density (I.densestItem U hU) → I.densestItem U hU ≤ g := by
  let maxD := (U.image I.density).max' (hU.image _)
  have hne : (U.filter fun g => I.density g = maxD).Nonempty := by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).max'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩
  have hmem := Finset.mem_filter.1 ((U.filter fun g => I.density g = maxD).min'_mem hne)
  refine ⟨hmem.1, hmem.2, fun g hg hgd => ?_⟩
  exact Finset.min'_le _ g (Finset.mem_filter.2 ⟨hg, hgd.trans hmem.2⟩)

theorem densestItem_mem (U : Finset (Fin m)) (hU : U.Nonempty) :
    I.densestItem U hU ∈ U := (I.densestItem_spec U hU).1

theorem density_le_densestItem {U : Finset (Fin m)} (hU : U.Nonempty) {g : Fin m} (hg : g ∈ U) :
    I.density g ≤ I.density (I.densestItem U hU) := by
  rw [(I.densestItem_spec U hU).2.1]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg)

theorem densestItem_le_of_density_eq {U : Finset (Fin m)} (hU : U.Nonempty) {g : Fin m}
    (hg : g ∈ U) (hEq : I.density g = I.density (I.densestItem U hU)) :
    I.densestItem U hU ≤ g :=
  (I.densestItem_spec U hU).2.2 g hg hEq

/-- Canonical least-dense item in a nonempty set `U ⊆ Fin m`, breaking ties by smallest index. -/
def minDensityItem (U : Finset (Fin m)) (hU : U.Nonempty) : Fin m :=
  let minD := (U.image I.density).min' (hU.image _)
  (U.filter fun g => I.density g = minD).min' <| by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).min'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩

theorem minDensityItem_mem (U : Finset (Fin m)) (hU : U.Nonempty) :
    I.minDensityItem U hU ∈ U := by
  let minD := (U.image I.density).min' (hU.image _)
  have hne : (U.filter fun g => I.density g = minD).Nonempty := by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).min'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩
  exact (Finset.mem_filter.1 ((U.filter fun g => I.density g = minD).min'_mem hne)).1

theorem minDensityItem_le_density {U : Finset (Fin m)} (hU : U.Nonempty) {g : Fin m}
    (hg : g ∈ U) : I.density (I.minDensityItem U hU) ≤ I.density g := by
  let minD := (U.image I.density).min' (hU.image _)
  have hne : (U.filter fun g => I.density g = minD).Nonempty := by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).min'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩
  have hmem := Finset.mem_filter.1 ((U.filter fun g => I.density g = minD).min'_mem hne)
  change I.density ((U.filter fun g => I.density g = minD).min' hne) ≤ I.density g
  rw [hmem.2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hg)

/-- Canonical minimum-value agent in a nonempty active set `S ⊆ Fin n`, breaking ties by smallest
agent index. -/
def minValAgent (A : BundleAllocation n m) (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  let minV := (S.image fun i => I.bundleVal (A.bundle i)).min' (hS.image _)
  (S.filter fun i => I.bundleVal (A.bundle i) = minV).min' <| by
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1
      ((S.image fun i => I.bundleVal (A.bundle i)).min'_mem (hS.image _))
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hiv⟩⟩

theorem minValAgent_mem (A : BundleAllocation n m) (S : Finset (Fin n)) (hS : S.Nonempty) :
    I.minValAgent A S hS ∈ S := by
  let minV := (S.image fun i => I.bundleVal (A.bundle i)).min' (hS.image _)
  have hne : (S.filter fun i => I.bundleVal (A.bundle i) = minV).Nonempty := by
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1
      ((S.image fun i => I.bundleVal (A.bundle i)).min'_mem (hS.image _))
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hiv⟩⟩
  exact (Finset.mem_filter.1 ((S.filter fun i => I.bundleVal (A.bundle i) = minV).min'_mem hne)).1

theorem minValAgent_le_bundleVal (A : BundleAllocation n m) {S : Finset (Fin n)} (hS : S.Nonempty)
    {i : Fin n} (hi : i ∈ S) :
    I.bundleVal (A.bundle (I.minValAgent A S hS)) ≤ I.bundleVal (A.bundle i) := by
  let minV := (S.image fun k => I.bundleVal (A.bundle k)).min' (hS.image _)
  have hne : (S.filter fun k => I.bundleVal (A.bundle k) = minV).Nonempty := by
    obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1
      ((S.image fun k => I.bundleVal (A.bundle k)).min'_mem (hS.image _))
    exact ⟨k, Finset.mem_filter.2 ⟨hk, hkv⟩⟩
  have hmem :=
    Finset.mem_filter.1 ((S.filter fun k => I.bundleVal (A.bundle k) = minV).min'_mem hne)
  change I.bundleVal (A.bundle ((S.filter fun k => I.bundleVal (A.bundle k) = minV).min' hne)) ≤ _
  rw [hmem.2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)

theorem minValAgent_le_of_eq (A : BundleAllocation n m) {S : Finset (Fin n)} (hS : S.Nonempty)
    {i : Fin n} (hi : i ∈ S)
    (hEq : I.bundleVal (A.bundle i) = I.bundleVal (A.bundle (I.minValAgent A S hS))) :
    I.minValAgent A S hS ≤ i := by
  let minV := (S.image fun k => I.bundleVal (A.bundle k)).min' (hS.image _)
  have hne : (S.filter fun k => I.bundleVal (A.bundle k) = minV).Nonempty := by
    obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1
      ((S.image fun k => I.bundleVal (A.bundle k)).min'_mem (hS.image _))
    exact ⟨k, Finset.mem_filter.2 ⟨hk, hkv⟩⟩
  have hmem :=
    Finset.mem_filter.1 ((S.filter fun k => I.bundleVal (A.bundle k) = minV).min'_mem hne)
  exact Finset.min'_le _ i (Finset.mem_filter.2 ⟨hi, hEq.trans hmem.2⟩)

/-! ### Arbitrary Valid Tie-Breaker Predicates and Parametric Item Ordering -/

/-- Predicate characterizing an arbitrary valid minimum-value agent tie-breaker on `I`:
given any allocation `alloc` and nonempty active set `S`, returns an agent `i ∈ S` minimizing
`I.bundleVal (alloc.bundle i)`. -/
@[expose] def IsMinValAgentSelector (I : BudgetInstance n m R)
    (pickAgent : (alloc : BundleAllocation n m) → (S : Finset (Fin n)) → S.Nonempty → Fin n) :
    Prop :=
  ∀ alloc S hS, pickAgent alloc S hS ∈ S ∧
    ∀ k ∈ S, I.bundleVal (alloc.bundle (pickAgent alloc S hS)) ≤ I.bundleVal (alloc.bundle k)

/-- Predicate characterizing an arbitrary valid maximum-density item tie-breaker on `I`:
given any allocation `alloc`, agent `i`, and nonempty candidate set `U`, returns an item `g ∈ U`
maximizing `I.density g`. -/
@[expose] def IsDensestItemSelector (I : BudgetInstance n m R)
    (pickItem : (alloc : BundleAllocation n m) → Fin n → (U : Finset (Fin m)) →
      U.Nonempty → Fin m) : Prop :=
  ∀ alloc i U hU, pickItem alloc i U hU ∈ U ∧
    ∀ e ∈ U, I.density e ≤ I.density (pickItem alloc i U hU)

theorem isMinValAgentSelector_minValAgent (I : BudgetInstance n m R) :
    I.IsMinValAgentSelector I.minValAgent := fun alloc S hS =>
  ⟨I.minValAgent_mem alloc S hS, fun _ hi => I.minValAgent_le_bundleVal alloc hS hi⟩

theorem isDensestItemSelector_densestItem (I : BudgetInstance n m R) :
    I.IsDensestItemSelector (fun _ _ U hU => I.densestItem U hU) := fun _ _ U hU =>
  ⟨I.densestItem_mem U hU, fun _ hg => I.density_le_densestItem hU hg⟩

/-- Maximum-density item in a nonempty set `U ⊆ Fin m`, breaking density ties by the minimum
element under an arbitrary strict total order `itemLt`. -/
def densestItemBy (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    (U : Finset (Fin m)) (hU : U.Nonempty) : Fin m :=
  let maxD := (U.image I.density).max' (hU.image _)
  let top := U.filter fun g => I.density g = maxD
  have htop : top.Nonempty := by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).max'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩
  match hlist : (List.finRange m).filter (fun g => decide (g ∈ top)) with
  | [] =>
    False.elim (by
      obtain ⟨g, hg⟩ := htop
      have hmem : g ∈ (List.finRange m).filter (fun g => decide (g ∈ top)) :=
        List.mem_filter.2 ⟨List.mem_finRange g, decide_eq_true hg⟩
      rw [hlist] at hmem
      exact List.not_mem_nil hmem)
  | x₀ :: xs => xs.foldl (fun best x => if itemLt x best then x else best) x₀

private theorem densestItemBy_fold_spec (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    [IsStrictTotalOrder (Fin m) itemLt] (top : Finset (Fin m)) :
    ∀ (xs : List (Fin m)) (seen : List (Fin m)) (best : Fin m),
      best ∈ top →
      (∀ x ∈ xs, x ∈ top) →
      (∀ y ∈ seen, y ≠ best → itemLt best y) →
      let res := xs.foldl (fun b x => if itemLt x b then x else b) best
      res ∈ top ∧ ∀ y ∈ seen ++ xs, y ≠ res → itemLt res y
  | [], seen, best, hbest, _, hseen => ⟨hbest, by simpa using hseen⟩
  | x :: xs, seen, best, hbest, hxs, hseen => by
    have hx_top : x ∈ top := hxs x List.mem_cons_self
    have hxs_tail : ∀ z ∈ xs, z ∈ top := fun z hz => hxs z (List.mem_cons_of_mem x hz)
    by_cases hlt : itemLt x best
    · have hseen' : ∀ y ∈ seen ++ [x], y ≠ x → itemLt x y := by
        intro y hy hne
        rw [List.mem_append] at hy
        rcases hy with hy_s | hy_x
        · by_cases hyb : y = best
          · exact hyb ▸ hlt
          · exact (IsStrictTotalOrder.toIsStrictOrder.toIsTrans.trans _ _ _) hlt
              (hseen y hy_s hyb)
        · exact absurd (List.mem_singleton.1 hy_x) hne
      have ih := densestItemBy_fold_spec itemLt top xs (seen ++ [x]) x hx_top hxs_tail hseen'
      simpa [List.foldl, hlt, List.append_assoc] using ih
    · have hseen' : ∀ y ∈ seen ++ [x], y ≠ best → itemLt best y := by
        intro y hy hne
        rw [List.mem_append] at hy
        rcases hy with hy_s | hy_x
        · exact hseen y hy_s hne
        · have hyx : y = x := List.mem_singleton.1 hy_x
          subst hyx
          rcases trichotomous_of itemLt y best with h1 | rfl | h2
          · exact absurd h1 hlt
          · exact absurd rfl hne
          · exact h2
      have ih := densestItemBy_fold_spec itemLt top xs (seen ++ [x]) best hbest hxs_tail hseen'
      simpa [List.foldl, hlt, List.append_assoc] using ih

private theorem densestItemBy_spec (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    [IsStrictTotalOrder (Fin m) itemLt] (U : Finset (Fin m)) (hU : U.Nonempty) :
    I.densestItemBy itemLt U hU ∈ U ∧
      I.density (I.densestItemBy itemLt U hU) = (U.image I.density).max' (hU.image _) ∧
      ∀ g ∈ U, I.density g = I.density (I.densestItemBy itemLt U hU) →
        g ≠ I.densestItemBy itemLt U hU → itemLt (I.densestItemBy itemLt U hU) g := by
  classical
  let maxD := (U.image I.density).max' (hU.image _)
  let top := U.filter fun g => I.density g = maxD
  have htop : top.Nonempty := by
    obtain ⟨g, hg, hgd⟩ := Finset.mem_image.1 ((U.image I.density).max'_mem (hU.image _))
    exact ⟨g, Finset.mem_filter.2 ⟨hg, hgd⟩⟩
  unfold densestItemBy
  dsimp only
  split
  · next hlist =>
    obtain ⟨g, hg⟩ := htop
    have hmem : g ∈ (List.finRange m).filter (fun g => decide (g ∈ top)) :=
      List.mem_filter.2 ⟨List.mem_finRange g, decide_eq_true hg⟩
    rw [hlist] at hmem
    exact False.elim (List.not_mem_nil hmem)
  · next x₀ xs hlist =>
    have hall : ∀ z ∈ x₀ :: xs, z ∈ top := fun z hz => by
      have hm : z ∈ (List.finRange m).filter (fun g => decide (g ∈ top)) := hlist ▸ hz
      exact of_decide_eq_true (List.mem_filter.1 hm).2
    have hspec := densestItemBy_fold_spec itemLt top xs [x₀] x₀
      (hall x₀ List.mem_cons_self) (fun z hz => hall z (List.mem_cons_of_mem x₀ hz))
      (fun y hy hne => absurd (List.mem_singleton.1 hy) hne)
    obtain ⟨hmem_top, hmin⟩ := hspec
    have hmemU : (xs.foldl (fun best x => if itemLt x best then x else best) x₀) ∈ U :=
      (Finset.mem_filter.1 hmem_top).1
    have hden : I.density (xs.foldl (fun best x => if itemLt x best then x else best) x₀) =
        maxD := (Finset.mem_filter.1 hmem_top).2
    refine ⟨hmemU, hden, fun g hgU hgd hne => ?_⟩
    have hg_top : g ∈ top := Finset.mem_filter.2 ⟨hgU, hgd.trans hden⟩
    have hg_mem : g ∈ [x₀] ++ xs := by
      have hm : g ∈ (List.finRange m).filter (fun g => decide (g ∈ top)) :=
        List.mem_filter.2 ⟨List.mem_finRange g, decide_eq_true hg_top⟩
      rw [hlist] at hm
      simpa using hm
    exact hmin g hg_mem hne

theorem densestItemBy_mem (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    [IsStrictTotalOrder (Fin m) itemLt] (U : Finset (Fin m)) (hU : U.Nonempty) :
    I.densestItemBy itemLt U hU ∈ U :=
  (I.densestItemBy_spec itemLt U hU).1

theorem density_le_densestItemBy (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    [IsStrictTotalOrder (Fin m) itemLt] {U : Finset (Fin m)} (hU : U.Nonempty)
    {g : Fin m} (hg : g ∈ U) :
    I.density g ≤ I.density (I.densestItemBy itemLt U hU) := by
  rw [(I.densestItemBy_spec itemLt U hU).2.1]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg)

theorem densestItemBy_lt_of_density_eq (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt]
    [IsStrictTotalOrder (Fin m) itemLt] {U : Finset (Fin m)} (hU : U.Nonempty)
    {g : Fin m} (hg : g ∈ U) (hEq : I.density g = I.density (I.densestItemBy itemLt U hU))
    (hne : g ≠ I.densestItemBy itemLt U hU) :
    itemLt (I.densestItemBy itemLt U hU) g :=
  (I.densestItemBy_spec itemLt U hU).2.2 g hg hEq hne

theorem isDensestItemSelector_densestItemBy (I : BudgetInstance n m R)
    (itemLt : Fin m → Fin m → Prop) [DecidableRel itemLt] [IsStrictTotalOrder (Fin m) itemLt] :
    I.IsDensestItemSelector (fun _ _ U hU => I.densestItemBy itemLt U hU) := fun _ _ U hU =>
  ⟨I.densestItemBy_mem itemLt U hU, fun _ hg => I.density_le_densestItemBy itemLt hU hg⟩

/-! ### Shared Density Inequalities & Lemma 4.7 (`lem:greedy:charity`) -/

/-- If every item in `X` has density at least `d`, then `d · s(X) ≤ v(X)`. -/
theorem mul_bundleSize_le_bundleVal {X : Finset (Fin m)} {d : R}
    (hd : ∀ g ∈ X, d ≤ I.density g) : d * I.bundleSize X ≤ I.bundleVal X := by
  rw [bundleSize, bundleVal, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  calc
    d * I.size g ≤ I.density g * I.size g :=
      mul_le_mul_of_nonneg_right (hd g hg) (I.size_pos g).le
    _ = I.value g := I.density_mul_size g

/-- If every item in `X` has density at most `d`, then `v(X) ≤ d · s(X)`. -/
theorem bundleVal_le_mul_bundleSize {X : Finset (Fin m)} {d : R}
    (hd : ∀ g ∈ X, I.density g ≤ d) : I.bundleVal X ≤ d * I.bundleSize X := by
  rw [bundleSize, bundleVal, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  calc
    I.value g = I.density g * I.size g := (I.density_mul_size g).symm
    _ ≤ d * I.size g := mul_le_mul_of_nonneg_right (hd g hg) (I.size_pos g).le

/-- **Density-dominance comparison**: if `s(Y) ≤ s(X)` and every item in `X \ Y` has density at
least every item in `Y \ X`, then `v(Y) ≤ v(X)`. -/
theorem bundleVal_le_of_density_ge_of_size_le {X Y : Finset (Fin m)}
    (hs : I.bundleSize Y ≤ I.bundleSize X)
    (hd : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, I.density y ≤ I.density x) :
    I.bundleVal Y ≤ I.bundleVal X := by
  have hX : I.bundleVal X = I.bundleVal (X \ Y) + I.bundleVal (X ∩ Y) := by
    rw [← I.bundleVal_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have hY : I.bundleVal Y = I.bundleVal (Y \ X) + I.bundleVal (X ∩ Y) := by
    rw [Finset.inter_comm, ← I.bundleVal_union (Finset.disjoint_sdiff_inter Y X),
      Finset.sdiff_union_inter]
  have hsX : I.bundleSize X = I.bundleSize (X \ Y) + I.bundleSize (X ∩ Y) := by
    rw [← I.bundleSize_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have hsY : I.bundleSize Y = I.bundleSize (Y \ X) + I.bundleSize (X ∩ Y) := by
    rw [Finset.inter_comm, ← I.bundleSize_union (Finset.disjoint_sdiff_inter Y X),
      Finset.sdiff_union_inter]
  have hsdiff : I.bundleSize (Y \ X) ≤ I.bundleSize (X \ Y) := by linarith
  rw [hX, hY]
  refine add_le_add_left ?_ _
  rcases (Y \ X).eq_empty_or_nonempty with hemp | hneY
  · rw [hemp, bundleVal_empty]
    exact I.bundleVal_nonneg _
  · let yStar := I.densestItem (Y \ X) hneY
    have hyStar : yStar ∈ Y \ X := I.densestItem_mem _ hneY
    have hYle : I.bundleVal (Y \ X) ≤ I.density yStar * I.bundleSize (Y \ X) :=
      I.bundleVal_le_mul_bundleSize fun y hy => I.density_le_densestItem hneY hy
    have hXge : I.density yStar * I.bundleSize (X \ Y) ≤ I.bundleVal (X \ Y) :=
      I.mul_bundleSize_le_bundleVal fun x hx => hd x hx yStar hyStar
    exact hYle.trans ((mul_le_mul_of_nonneg_left hsdiff (I.density_nonneg yStar)).trans hXge)

/-- **Density-dominance with an explicit threshold `d ≥ 0`**: if `s(Y) ≤ s(X)`, every item in
`X \ Y` has density `≥ d`, and every item in `Y \ X` has density `≤ d`, then `v(Y) ≤ v(X)`. -/
theorem bundleVal_le_of_threshold_of_size_le {X Y : Finset (Fin m)} {d : R}
    (hd0 : 0 ≤ d) (hs : I.bundleSize Y ≤ I.bundleSize X)
    (hX : ∀ x ∈ X \ Y, d ≤ I.density x) (hY : ∀ y ∈ Y \ X, I.density y ≤ d) :
    I.bundleVal Y ≤ I.bundleVal X := by
  have hXv : I.bundleVal X = I.bundleVal (X \ Y) + I.bundleVal (X ∩ Y) := by
    rw [← I.bundleVal_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have hYv : I.bundleVal Y = I.bundleVal (Y \ X) + I.bundleVal (X ∩ Y) := by
    rw [Finset.inter_comm, ← I.bundleVal_union (Finset.disjoint_sdiff_inter Y X),
      Finset.sdiff_union_inter]
  have hsX : I.bundleSize X = I.bundleSize (X \ Y) + I.bundleSize (X ∩ Y) := by
    rw [← I.bundleSize_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
  have hsY : I.bundleSize Y = I.bundleSize (Y \ X) + I.bundleSize (X ∩ Y) := by
    rw [Finset.inter_comm, ← I.bundleSize_union (Finset.disjoint_sdiff_inter Y X),
      Finset.sdiff_union_inter]
  have hsdiff : I.bundleSize (Y \ X) ≤ I.bundleSize (X \ Y) := by linarith
  rw [hXv, hYv]
  exact add_le_add_left
    ((I.bundleVal_le_mul_bundleSize hY).trans
      ((mul_le_mul_of_nonneg_left hsdiff hd0).trans (I.mul_bundleSize_le_bundleVal hX))) _

/-- **Lemma 4.7** of `arXiv:2106.14446` (generalized by dropping
the unused upper bound `s(X) ≤ B`):
Suppose `X` and `Y` are sets of items with `s(Y) ≤ B` and `Y` nonempty.
For every `g ∈ Y`, let `W_g = {j ∈ X | ρ_j ≥ ρ_g}`. If `s(W_g ∪ {g}) > B` for every `g ∈ Y`,
then there exists `j ∈ Y` such that `v(Y \ {j}) ≤ v(X)`. -/
theorem exists_erase_val_le_of_dense_prefix_gt {X Y : Finset (Fin m)} {B : R}
    (hY : I.bundleSize Y ≤ B) (hYne : Y.Nonempty)
    (hW : ∀ g ∈ Y, B < I.bundleSize (insert g (X.filter fun j => I.density g ≤ I.density j))) :
    ∃ j ∈ Y, I.bundleVal (Y.erase j) ≤ I.bundleVal X := by
  let gStar := I.densestItem Y hYne
  have hgStar : gStar ∈ Y := I.densestItem_mem Y hYne
  refine ⟨gStar, hgStar, ?_⟩
  let W := X.filter fun j => I.density gStar ≤ I.density j
  have hWg : B < I.bundleSize (insert gStar W) := hW gStar hgStar
  have hsize_ins : I.bundleSize (insert gStar W) ≤ I.bundleSize W + I.size gStar := by
    by_cases hmem : gStar ∈ W
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [I.size_pos gStar]
    · rw [I.bundleSize_insert hmem]
  have hsW : I.bundleSize (Y.erase gStar) < I.bundleSize W := by
    have hYe := I.bundleSize_erase_add hgStar
    linarith
  have hval_le : I.bundleVal (Y.erase gStar) ≤ I.bundleVal W := by
    calc
      I.bundleVal (Y.erase gStar) ≤ I.density gStar * I.bundleSize (Y.erase gStar) :=
        I.bundleVal_le_mul_bundleSize fun y hy =>
          I.density_le_densestItem hYne (Finset.mem_of_mem_erase hy)
      _ ≤ I.density gStar * I.bundleSize W :=
        mul_le_mul_of_nonneg_left hsW.le (I.density_nonneg gStar)
      _ ≤ I.bundleVal W :=
        I.mul_bundleSize_le_bundleVal fun x hx => (Finset.mem_filter.1 hx).2
  exact hval_le.trans (I.bundleVal_mono (Finset.filter_subset _ _))

/-- If every item in `R_set ⊆ S` has density at least every item in `S \ R_set`, then the average
density of `R_set` is at least that of `S`: `s(R_set) · v(S) ≤ s(S) · v(R_set)`. -/
theorem bundleSize_mul_bundleVal_le_of_dense_subset {R_set S : Finset (Fin m)}
    (hRS : R_set ⊆ S) (hd : ∀ r ∈ R_set, ∀ x ∈ S \ R_set, I.density x ≤ I.density r) :
    I.bundleSize R_set * I.bundleVal S ≤ I.bundleSize S * I.bundleVal R_set := by
  have hSval := I.bundleVal_sdiff_add hRS
  have hSsize := I.bundleSize_sdiff_add hRS
  have hcross : I.bundleSize R_set * I.bundleVal (S \ R_set) ≤
      I.bundleSize (S \ R_set) * I.bundleVal R_set := by
    rcases (S \ R_set).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, bundleVal_empty, bundleSize_empty, mul_zero, zero_mul]
    · let d := I.density (I.densestItem (S \ R_set) hne)
      have h1 : I.bundleVal (S \ R_set) ≤ d * I.bundleSize (S \ R_set) :=
        I.bundleVal_le_mul_bundleSize fun x hx => I.density_le_densestItem hne hx
      have h2 : d * I.bundleSize R_set ≤ I.bundleVal R_set :=
        I.mul_bundleSize_le_bundleVal fun r hr => hd r hr _ (I.densestItem_mem _ hne)
      calc
        I.bundleSize R_set * I.bundleVal (S \ R_set)
            ≤ I.bundleSize R_set * (d * I.bundleSize (S \ R_set)) :=
          mul_le_mul_of_nonneg_left h1 (I.bundleSize_nonneg R_set)
        _ = I.bundleSize (S \ R_set) * (d * I.bundleSize R_set) := by ring
        _ ≤ I.bundleSize (S \ R_set) * I.bundleVal R_set :=
          mul_le_mul_of_nonneg_left h2 (I.bundleSize_nonneg (S \ R_set))
  rw [← hSval, ← hSsize, mul_add, add_mul]
  linarith

/-- Dropping a minimum-density item `g ∈ S` preserves at least `(1 - s_g / s(S))` of the value. -/
theorem bundleVal_erase_minDensity_ge {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S)
    (hmin : ∀ x ∈ S, I.density g ≤ I.density x) :
    (1 - I.size g / I.bundleSize S) * I.bundleVal S ≤ I.bundleVal (S.erase g) := by
  have hSpos : 0 < I.bundleSize S := I.bundleSize_pos ⟨g, hg⟩
  have hcross : I.bundleSize (S.erase g) * I.bundleVal S ≤
      I.bundleSize S * I.bundleVal (S.erase g) := by
    refine I.bundleSize_mul_bundleVal_le_of_dense_subset (Finset.erase_subset g S) ?_
    intro r hr x hx
    have hxeq : x = g := by
      have hx' := Finset.mem_sdiff.1 hx
      by_contra hne
      exact hx'.2 (Finset.mem_erase.2 ⟨hne, hx'.1⟩)
    rw [hxeq]
    exact hmin r (Finset.mem_of_mem_erase hr)
  have hse := I.bundleSize_erase hg
  have hdiv : (1 - I.size g / I.bundleSize S) * I.bundleSize S = I.bundleSize (S.erase g) := by
    field_simp [hSpos.ne']
    linarith
  have h1 : (1 - I.size g / I.bundleSize S) * I.bundleVal S * I.bundleSize S ≤
      I.bundleVal (S.erase g) * I.bundleSize S := by
    calc
      (1 - I.size g / I.bundleSize S) * I.bundleVal S * I.bundleSize S
          = ((1 - I.size g / I.bundleSize S) * I.bundleSize S) * I.bundleVal S := by ring
      _ = I.bundleSize (S.erase g) * I.bundleVal S := by rw [hdiv]
      _ ≤ I.bundleSize S * I.bundleVal (S.erase g) := hcross
      _ = I.bundleVal (S.erase g) * I.bundleSize S := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hSpos

/-- Greedy minimum-density trimming of `S` down to target size `≤ C` (where every item in `S` has
size `≤ ε` and `0 ≤ C`): yields `R ⊆ S` with `s(R) ≤ C`, every item of `R` at least as dense as
every item of `S \ R`, and either `R = S` or `C - ε < s(R)`. Used in Section 6.2 (Claim 6.1 and
Case 2 of Theorem 6.2). -/
theorem exists_trim_subset_size_gt {S : Finset (Fin m)} {C ε : R} (hC : 0 ≤ C)
    (hε : ∀ g ∈ S, I.size g ≤ ε) :
    ∃ R_set : Finset (Fin m), R_set ⊆ S ∧ I.bundleSize R_set ≤ C ∧
      (∀ r ∈ R_set, ∀ x ∈ S \ R_set, I.density x ≤ I.density r) ∧
      (R_set = S ∨ C - ε < I.bundleSize R_set) := by
  have haux : ∀ k : ℕ, ∀ R_set : Finset (Fin m), R_set.card ≤ k → R_set ⊆ S →
      (∀ r ∈ R_set, ∀ x ∈ S \ R_set, I.density x ≤ I.density r) →
      (R_set = S ∨ C < I.bundleSize R_set) →
      ∃ T : Finset (Fin m), T ⊆ S ∧ I.bundleSize T ≤ C ∧
        (∀ r ∈ T, ∀ x ∈ S \ T, I.density x ≤ I.density r) ∧
        (T = S ∨ C - ε < I.bundleSize T) := by
    intro k
    induction k with
    | zero =>
      intro R_set hcard hRS hd hbig
      have hemp : R_set = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      refine ⟨∅, Finset.empty_subset _, by simp [hC], by simp, ?_⟩
      rcases hbig with rfl | hgt
      · exact Or.inl hemp.symm
      · rw [hemp, bundleSize_empty] at hgt
        linarith
    | succ k ih =>
      intro R_set hcard hRS hd hbig
      by_cases hle : I.bundleSize R_set ≤ C
      · refine ⟨R_set, hRS, hle, hd, ?_⟩
        rcases hbig with hEq | hgt
        · exact Or.inl hEq
        · linarith
      · push Not at hle
        have hne : R_set.Nonempty := by
          rcases R_set.eq_empty_or_nonempty with rfl | hne
          · simp only [bundleSize_empty] at hle; linarith
          · exact hne
        let g := I.minDensityItem R_set hne
        have hg : g ∈ R_set := I.minDensityItem_mem R_set hne
        let R' := R_set.erase g
        have hR'sub : R' ⊆ S := (Finset.erase_subset g R_set).trans hRS
        have hR'card : R'.card ≤ k := by
          have hce : R'.card = R_set.card - 1 := Finset.card_erase_of_mem hg
          have hpos : 0 < R_set.card := Finset.card_pos.2 hne
          omega
        have hR'd : ∀ r ∈ R', ∀ x ∈ S \ R', I.density x ≤ I.density r := by
          intro r hr x hx
          have hrR : r ∈ R_set := Finset.mem_of_mem_erase hr
          rcases eq_or_ne x g with rfl | hxg
          · exact I.minDensityItem_le_density hne hrR
          · have hxnot : x ∉ R_set := fun hxR =>
              (Finset.mem_sdiff.1 hx).2 (Finset.mem_erase.2 ⟨hxg, hxR⟩)
            exact hd r hrR x (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, hxnot⟩)
        by_cases hle' : I.bundleSize R' ≤ C
        · refine ⟨R', hR'sub, hle', hR'd, Or.inr ?_⟩
          have hse := I.bundleSize_erase_add hg
          have hsg : I.size g ≤ ε := hε g (hRS hg)
          linarith
        · push Not at hle'
          exact ih R' hR'card hR'sub hR'd (Or.inr hle')
  exact haux S.card S le_rfl Finset.Subset.rfl (by simp) (Or.inl rfl)

end Basic

attribute [nolint defsWithUnderscore] size value budget toAdditiveValuation bundleSize bundleVal
  density avgDensity IsBudgetFeasible IsTight IsFeasibleConfig IsAlphaEF IsEF IsAlphaEF1 IsEF1
  minBudgetRatio densestItem minDensityItem minValAgent reindexAgents IsMinValAgentSelector
  IsDensestItemSelector densestItemBy

end BudgetInstance

attribute [nolint defsWithUnderscore] charity bundlePlus

end Papers.arxiv_2106_14446
