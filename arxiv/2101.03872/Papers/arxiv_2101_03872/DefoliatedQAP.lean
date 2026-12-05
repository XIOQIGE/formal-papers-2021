module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03872.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Defoliated-Tree Decomposition and QAP Formulation (Problem F0Q)

This module formalizes Section 4.1.1 (`sect_brute`, Eq. (2), and Problem F0Q in Eqs. (3a)–(3c)) of
Veremyev and Goubko (`arXiv:2101.03872v1`): the bijection between admissible trees with fixed degree
sequence `d` and pairs `(T_int, x)` consisting of a defoliated tree on internal vertices and a
`{0, 1}` leaf assignment, the exact pairwise distance formulas, the repaired QAP objective `f0qObj`
together with the full optimality equivalence, and a 6-vertex counterexample showing why retaining
the `k = ℓ` diagonal summand in Eq. (3a) is necessary.

## Main declarations

- `LeafVert`, `InternalVert`, `IsDefoliatedTree`, `isDefoliatedTree_def`, `isDefoliatedTree_iff`,
  `isDefoliatedTree_iff_degree`, `IsLeafAssignment`, `isLeafAssignment_def`,
  `isLeafAssignment_iff`, `isLeafAssignment_iff_degree`, `IsLeafAssignment.existsUnique_parent`
- `defoliateTree`, `defoliateTree_def`, `defoliateTree_adj`, `leafAssignOfTree`,
  `leafAssignOfTree_def`, `leafAssignOfTree_of_adj`, `leafAssignOfTree_of_not_adj`,
  `reconstructTree`, `reconstructTree_adj_def`, `reconstructTree_adj_internal`,
  `reconstructTree_adj_leaf_internal`, `reconstructTree_adj_internal_leaf`,
  `reconstructTree_not_adj_leaves`, `defoliateTree_reconstructTree`,
  `leafAssignOfTree_reconstructTree`
- `IsAdmissibleTree.defoliate_and_assign`, `isAdmissibleTree_reconstructTree`,
  `dist_reconstructTree`
- `internalCommCost`, `internalCommCost_def`, `f0qObj`, `f0qObj_def`, `f0qObjSource`,
  `f0qObjSource_def`, `f0qObjSource_eq_upperTriangular`,
  `commCost_reconstructTree_eq_f0qObj_add_internal`,
  `min_commCost_reconstructTree_iff_min_f0qObj`,
  `isOptimalTree_top_iff_min_defoliated_f0qObj`, `f0qObj_eq_f0qObjSource_add_diag`
- `f0qCounterDeg`, `f0qCounterIntTree`, `f0qCounterReq`, `f0qAssignAtThree`, `f0qAssignAtFour`,
  `f0qObjSource_counterexample`

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`):
- ``, `` (Eq. (2)): `IsDefoliatedTree`,
  `defoliateTree`, `reconstructTree`, `IsAdmissibleTree.defoliate_and_assign`,
  `isAdmissibleTree_reconstructTree`.
- ``, ``, ``, `` (Problem F0Q,
  Eqs. (3a)–(3c)): `IsLeafAssignment`, `dist_reconstructTree`, `internalCommCost`, `f0qObj`,
  `f0qObjSource`, `f0qObjSource_eq_upperTriangular`,
  `commCost_reconstructTree_eq_f0qObj_add_internal`,
  `min_commCost_reconstructTree_iff_min_f0qObj`,
  `isOptimalTree_top_iff_min_defoliated_f0qObj`.

## Formalization Notes

- In Problem F0Q (``, Eq. (3a) of `arXiv:2101.03872v1`), the outer sum is restricted
  to `k ≠ ℓ`, which omits the diagonal `k = ℓ` leaf–leaf and leaf–internal contributions. Because
  those omitted terms depend on the leaf assignment `x`, the literal objective `f0qObjSource` need
  not share minimizers with the true communication cost `commCost` (`f0qObjSource_counterexample`
  on `Fin 6` with `d = (1, 1, 1, 2, 3, 2)`). Retaining `k = ℓ` (`f0qObj`) restores the exact
  identity `commCost = internalCommCost + f0qObj` and full optimality equivalence
  (`min_commCost_reconstructTree_iff_min_f0qObj`, `isOptimalTree_top_iff_min_defoliated_f0qObj`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Defoliated Trees, Leaf Assignments, and Bijection -/

section DefoliatedBijection

/-- Subtype of leaf vertices (`d v = 1`) for a prescribed degree sequence `d : V → ℕ`. -/
abbrev LeafVert {V : Type*} (d : V → ℕ) := {v : V // d v = 1}

/-- Subtype of internal vertices (`1 < d v`) for a prescribed degree sequence `d : V → ℕ`. -/
abbrev InternalVert {V : Type*} (d : V → ℕ) := {v : V // 1 < d v}

/-- A *defoliated tree* for `d` is a tree `T_int` on `InternalVert d` satisfying
`(T_int.neighborSet k).ncard ≤ d k` for every internal vertex `k`. -/
def IsDefoliatedTree {V : Type*} (d : V → ℕ) (T_int : SimpleGraph (InternalVert d)) : Prop :=
  T_int.IsTree ∧ ∀ k : InternalVert d, (T_int.neighborSet k).ncard ≤ d k.1

theorem isDefoliatedTree_def {V : Type*} (d : V → ℕ) (T_int : SimpleGraph (InternalVert d)) :
    IsDefoliatedTree d T_int =
      (T_int.IsTree ∧ ∀ k : InternalVert d, (T_int.neighborSet k).ncard ≤ d k.1) := rfl

@[simp, grind =]
theorem isDefoliatedTree_iff {V : Type*} (d : V → ℕ) (T_int : SimpleGraph (InternalVert d)) :
    IsDefoliatedTree d T_int ↔
      T_int.IsTree ∧ ∀ k : InternalVert d, (T_int.neighborSet k).ncard ≤ d k.1 := Iff.rfl

theorem isDefoliatedTree_iff_degree {V : Type*} [Fintype V] (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) [DecidableRel T_int.Adj] :
    IsDefoliatedTree d T_int ↔
      T_int.IsTree ∧ ∀ k : InternalVert d, T_int.degree k ≤ d k.1 := by
  classical simp only [isDefoliatedTree_iff, T_int.ncard_neighborSet]

/-- `IsLeafAssignment d T_int x` states that `x : LeafVert d → InternalVert d → ℝ` is `{0, 1}`-
valued, assigns each leaf `i` to a unique internal vertex `k`, and assigns `d k - deg_{T_int}(k)`
leaves to each internal vertex `k`. -/
def IsLeafAssignment {V : Type*} [Fintype V] (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) : Prop :=
  (∀ i k, x i k = 0 ∨ x i k = 1) ∧
    (∀ i : LeafVert d, ∑ k : InternalVert d, x i k = 1) ∧
    (∀ k : InternalVert d,
      ∑ i : LeafVert d, x i k = (d k.1 : ℝ) - ((T_int.neighborSet k).ncard : ℝ))

theorem isLeafAssignment_def {V : Type*} [Fintype V] (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ) :
    IsLeafAssignment d T_int x =
      ((∀ i k, x i k = 0 ∨ x i k = 1) ∧
        (∀ i : LeafVert d, ∑ k : InternalVert d, x i k = 1) ∧
        (∀ k : InternalVert d,
          ∑ i : LeafVert d, x i k = (d k.1 : ℝ) - ((T_int.neighborSet k).ncard : ℝ))) := rfl

@[simp, grind =]
theorem isLeafAssignment_iff {V : Type*} [Fintype V] (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ) :
    IsLeafAssignment d T_int x ↔
      (∀ i k, x i k = 0 ∨ x i k = 1) ∧
        (∀ i : LeafVert d, ∑ k : InternalVert d, x i k = 1) ∧
        (∀ k : InternalVert d,
          ∑ i : LeafVert d, x i k = (d k.1 : ℝ) - ((T_int.neighborSet k).ncard : ℝ)) := Iff.rfl

theorem isLeafAssignment_iff_degree {V : Type*} [Fintype V] (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) [DecidableRel T_int.Adj]
    (x : LeafVert d → InternalVert d → ℝ) :
    IsLeafAssignment d T_int x ↔
      (∀ i k, x i k = 0 ∨ x i k = 1) ∧
        (∀ i : LeafVert d, ∑ k : InternalVert d, x i k = 1) ∧
        (∀ k : InternalVert d,
          ∑ i : LeafVert d, x i k = (d k.1 : ℝ) - (T_int.degree k : ℝ)) := by
  classical simp only [isLeafAssignment_iff, T_int.ncard_neighborSet]

/-- Every leaf assignment assigns each leaf `i` to a unique internal parent `k` with `x i k = 1`. -/
theorem IsLeafAssignment.existsUnique_parent {V : Type*} [Fintype V] {d : V → ℕ}
    {T_int : SimpleGraph (InternalVert d)} {x : LeafVert d → InternalVert d → ℝ}
    (hx : IsLeafAssignment d T_int x) (i : LeafVert d) :
    ∃! k : InternalVert d, x i k = 1 := by
  classical
  obtain ⟨hbin, hrow, -⟩ := hx
  have hnonneg : ∀ k : InternalVert d, 0 ≤ x i k := fun k ↦ by
    rcases hbin i k with h0 | h1 <;> linarith
  have hex : ∃ k : InternalVert d, x i k = 1 := by
    by_contra! hall
    have hzero : ∑ k : InternalVert d, x i k = 0 := Finset.sum_eq_zero fun k _ ↦
      (hbin i k).elim id fun h1 ↦ absurd h1 (hall k)
    linarith [hrow i]
  obtain ⟨k₀, hk₀⟩ := hex
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  by_contra hne
  have hsum := hrow i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase (Finset.univ.erase k₀) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₁⟩)] at hsum
  have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase k₀).erase k₁, x i k :=
    Finset.sum_nonneg fun k _ ↦ hnonneg k
  linarith [hk₀, hk₁]

/-- Induced subgraph of `T` on the internal vertices `InternalVert d`. -/
def defoliateTree {V : Type*} (d : V → ℕ) (T : SimpleGraph V) : SimpleGraph (InternalVert d) :=
  T.induce {v : V | 1 < d v}

theorem defoliateTree_def {V : Type*} (d : V → ℕ) (T : SimpleGraph V) :
    defoliateTree d T = T.induce {v : V | 1 < d v} := rfl

@[simp, grind =]
theorem defoliateTree_adj {V : Type*} (d : V → ℕ) (T : SimpleGraph V)
    (k ℓ : InternalVert d) :
    (defoliateTree d T).Adj k ℓ ↔ T.Adj k.1 ℓ.1 := Iff.rfl

/-- Leaf-to-internal adjacency indicator matrix of a graph `T`. -/
def leafAssignOfTree {V : Type*} (d : V → ℕ) (T : SimpleGraph V) [DecidableRel T.Adj]
    (i : LeafVert d) (k : InternalVert d) : ℝ :=
  if T.Adj i.1 k.1 then 1 else 0

theorem leafAssignOfTree_def {V : Type*} (d : V → ℕ) (T : SimpleGraph V) [DecidableRel T.Adj]
    (i : LeafVert d) (k : InternalVert d) :
    leafAssignOfTree d T i k = if T.Adj i.1 k.1 then 1 else 0 := rfl

@[simp, grind =]
theorem leafAssignOfTree_of_adj {V : Type*} {d : V → ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
    {i : LeafVert d} {k : InternalVert d} (h : T.Adj i.1 k.1) :
    leafAssignOfTree d T i k = 1 := by
  simp [leafAssignOfTree_def, h]

@[simp, grind =]
theorem leafAssignOfTree_of_not_adj {V : Type*} {d : V → ℕ} {T : SimpleGraph V}
    [DecidableRel T.Adj] {i : LeafVert d} {k : InternalVert d} (h : ¬T.Adj i.1 k.1) :
    leafAssignOfTree d T i k = 0 := by
  simp [leafAssignOfTree_def, h]

/-- Tree on `V` reconstructed from an internal graph `T_int` and a leaf-assignment matrix `x`. -/
def reconstructTree {V : Type*} (d : V → ℕ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) : SimpleGraph V where
  Adj u v :=
    (∃ (hu : 1 < d u) (hv : 1 < d v), T_int.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    (∃ (hu : d u = 1) (hv : 1 < d v), x ⟨u, hu⟩ ⟨v, hv⟩ = 1) ∨
    (∃ (hu : 1 < d u) (hv : d v = 1), x ⟨v, hv⟩ ⟨u, hu⟩ = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hu, hv, hx⟩ | ⟨hu, hv, hx⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hv, hu, hx⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, hx⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, _, hadj⟩ | ⟨hu, hv, -⟩ | ⟨hu, hv, -⟩
    · exact T_int.loopless.irrefl ⟨u, hu⟩ hadj
    · omega
    · omega⟩

theorem reconstructTree_adj_def {V : Type*} (d : V → ℕ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) (u v : V) :
    (reconstructTree d T_int x).Adj u v =
      ((∃ (hu : 1 < d u) (hv : 1 < d v), T_int.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ (hu : d u = 1) (hv : 1 < d v), x ⟨u, hu⟩ ⟨v, hv⟩ = 1) ∨
        (∃ (hu : 1 < d u) (hv : d v = 1), x ⟨v, hv⟩ ⟨u, hu⟩ = 1)) := rfl

@[simp, grind =]
theorem reconstructTree_adj_internal {V : Type*} (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ)
    (k ℓ : InternalVert d) :
    (reconstructTree d T_int x).Adj k.1 ℓ.1 ↔ T_int.Adj k ℓ := by
  constructor
  · rintro (⟨_, _, hadj⟩ | ⟨hu, _, -⟩ | ⟨_, hv, -⟩)
    · exact hadj
    · exact absurd hu (by have := k.2; omega)
    · exact absurd hv (by have := ℓ.2; omega)
  · exact fun hadj ↦ Or.inl ⟨k.2, ℓ.2, hadj⟩

@[simp, grind =]
theorem reconstructTree_adj_leaf_internal {V : Type*} (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ)
    (i : LeafVert d) (k : InternalVert d) :
    (reconstructTree d T_int x).Adj i.1 k.1 ↔ x i k = 1 := by
  constructor
  · rintro (⟨hu, _, -⟩ | ⟨_, _, hx⟩ | ⟨hu, _, -⟩)
    · exact absurd hu (by have := i.2; omega)
    · exact hx
    · exact absurd hu (by have := i.2; omega)
  · exact fun hx ↦ Or.inr (Or.inl ⟨i.2, k.2, hx⟩)

@[simp, grind =]
theorem reconstructTree_adj_internal_leaf {V : Type*} (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ)
    (k : InternalVert d) (i : LeafVert d) :
    (reconstructTree d T_int x).Adj k.1 i.1 ↔ x i k = 1 := by
  rw [(reconstructTree d T_int x).adj_comm, reconstructTree_adj_leaf_internal]

@[simp]
theorem reconstructTree_not_adj_leaves {V : Type*} (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ)
    (i j : LeafVert d) :
    ¬(reconstructTree d T_int x).Adj i.1 j.1 := by
  rintro (⟨hu, _, -⟩ | ⟨_, hv, -⟩ | ⟨hu, _, -⟩)
  · exact absurd hu (by have := i.2; omega)
  · exact absurd hv (by have := j.2; omega)
  · exact absurd hu (by have := i.2; omega)

/-- Defoliating `reconstructTree d T_int x` always recovers `T_int`. -/
@[simp]
theorem defoliateTree_reconstructTree {V : Type*} (d : V → ℕ)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ) :
    defoliateTree d (reconstructTree d T_int x) = T_int := by
  ext k ℓ; exact reconstructTree_adj_internal d T_int x k ℓ

/-- Extracting the leaf assignment of `reconstructTree d T_int x` recovers `x` for `{0, 1}` `x`. -/
theorem leafAssignOfTree_reconstructTree {V : Type*} {d : V → ℕ}
    (T_int : SimpleGraph (InternalVert d)) {x : LeafVert d → InternalVert d → ℝ}
    (hx_bin : ∀ i k, x i k = 0 ∨ x i k = 1)
    [DecidableRel (reconstructTree d T_int x).Adj] :
    leafAssignOfTree d (reconstructTree d T_int x) = x := by
  ext i k
  rcases hx_bin i k with h0 | h1
  · rw [leafAssignOfTree_of_not_adj, h0]; rw [reconstructTree_adj_leaf_internal, h0]; norm_num
  · rw [leafAssignOfTree_of_adj, h1]; rwa [reconstructTree_adj_leaf_internal]

private lemma sum_univ_eq_sum_leaf_add_internal {V : Type*} [Fintype V] {d : V → ℕ}
    (hd_pos : ∀ v : V, 1 ≤ d v) (f : V → ℝ) :
    ∑ u : V, f u = (∑ i : LeafVert d, f i.1) + (∑ k : InternalVert d, f k.1) := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun v : V ↦ 1 < d v) f).symm
  rw [hsplit, add_comm]
  congr 1
  · refine Finset.sum_bij (fun v hv ↦ ⟨v, by have := hd_pos v; rw [Finset.mem_filter] at hv; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.2; omega⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Every admissible tree `T` on `|V| ≥ 3` induces a defoliated tree `defoliateTree d T` and leaf
assignment `leafAssignOfTree d T` whose reconstruction equals `T`. -/
theorem IsAdmissibleTree.defoliate_and_assign {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : V → ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] (hcard : 3 ≤ Fintype.card V)
    (hT : IsAdmissibleTree G d T) :
    IsDefoliatedTree d (defoliateTree d T) ∧
      IsLeafAssignment d (defoliateTree d T) (leafAssignOfTree d T) ∧
      reconstructTree d (defoliateTree d T) (leafAssignOfTree d T) = T := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree G d T).mp hT
  have h1 : ∀ v : V, 1 ≤ d v := hT.one_le_deg (by omega)
  have hint_nonempty : Nonempty (InternalVert d) := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    let v₀ : V := Classical.arbitrary V
    by_cases hv₀ : 1 < d v₀
    · exact ⟨⟨v₀, hv₀⟩⟩
    · have hv1 : d v₀ = 1 := by have := h1 v₀; omega
      obtain ⟨j, ⟨hj, -⟩, -⟩ := hT.existsUnique_adj_internal_of_leaf hcard hv1
      exact ⟨⟨j, hj⟩⟩
  have hint_conn : (defoliateTree d T).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp, -⟩ := htree.connected.exists_path_of_dist a.1 b.1
    have hsupp : ∀ z ∈ p.support, z ∈ {v : V | 1 < d v} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq]
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
      have hidx_le : idx ≤ p.length := by rw [Walk.length_support] at hidx; omega
      rw [← p.getVert_eq_support_getElem hidx_le]
      rcases eq_or_lt_of_le (Nat.zero_le idx) with h0 | hpos
      · rw [← h0, Walk.getVert_zero]; exact a.2
      · rcases lt_or_eq_of_le hidx_le with hlt | hend
        · rw [← hdeg]; exact path_intermediate_one_lt_degree hp hpos hlt
        · rw [hend, Walk.getVert_length]; exact b.2
    exact ⟨(p.induce {v : V | 1 < d v} hsupp).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hdeg_split : ∀ k : InternalVert d,
      T.degree k.1 = (defoliateTree d T).degree k +
        ((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card := fun k ↦ by
    rw [← T.card_neighborFinset_eq_degree, ← (defoliateTree d T).card_neighborFinset_eq_degree]
    have hpart := (Finset.card_filter_add_card_filter_not (s := T.neighborFinset k.1)
      (p := fun u ↦ 1 < d u)).symm
    have hneg : (T.neighborFinset k.1).filter (fun u ↦ ¬1 < d u) =
        (T.neighborFinset k.1).filter (fun u ↦ d u = 1) :=
      Finset.filter_congr fun u _ ↦ by have := h1 u; omega
    have hbij : ((defoliateTree d T).neighborFinset k).card =
        ((T.neighborFinset k.1).filter (fun u ↦ 1 < d u)).card :=
      Finset.card_bij (fun (ℓ : InternalVert d) _ ↦ ℓ.1)
        (fun ℓ hℓ ↦ Finset.mem_filter.mpr
          ⟨(T.mem_neighborFinset k.1 ℓ.1).mpr (((defoliateTree d T).mem_neighborFinset k ℓ).mp hℓ),
            ℓ.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
        ⟨⟨u, (Finset.mem_filter.mp hu).2⟩,
          ((defoliateTree d T).mem_neighborFinset k _).mpr
            ((T.mem_neighborFinset k.1 u).mp (Finset.mem_filter.mp hu).1), rfl⟩
    rw [hpart, hneg, hbij]
  have hdefol : IsDefoliatedTree d (defoliateTree d T) := by
    rw [isDefoliatedTree_iff_degree]
    exact ⟨⟨hint_conn, htree.isAcyclic.induce _⟩, fun k ↦ by
      have := hdeg_split k; have := hdeg k.1; omega⟩
  have hassign : IsLeafAssignment d (defoliateTree d T) (leafAssignOfTree d T) := by
    rw [isLeafAssignment_iff_degree]
    refine ⟨fun i k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
    · by_cases h : T.Adj i.1 k.1
      · exact Or.inr (leafAssignOfTree_of_adj h)
      · exact Or.inl (leafAssignOfTree_of_not_adj h)
    · obtain ⟨j, ⟨hj_int, hadj⟩, hj_uniq⟩ := hT.existsUnique_adj_internal_of_leaf hcard i.2
      let k₀ : InternalVert d := ⟨j, hj_int⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), leafAssignOfTree_of_adj hadj]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, leafAssignOfTree d T i k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ leafAssignOfTree_of_not_adj fun hadj' ↦
          (Finset.mem_erase.mp hk).1 (Subtype.ext (hj_uniq k.1 ⟨k.2, hadj'⟩))
      rw [hrest, add_zero]
    · have hsum_leaf : ∑ i : LeafVert d, leafAssignOfTree d T i k =
          (((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card : ℝ) := by
        simp only [leafAssignOfTree_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1
        refine Finset.card_bij (fun (i : LeafVert d) _ ↦ i.1)
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨(T.mem_neighborFinset k.1 i.1).mpr (Finset.mem_filter.mp hi).2.symm, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
          ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ((T.mem_neighborFinset k.1 u).mp (Finset.mem_filter.mp hu).1).symm⟩,
            rfl⟩
      rw [hsum_leaf]
      have hds := hdeg_split k; rw [hdeg k.1] at hds
      have hle : (defoliateTree d T).degree k ≤ d k.1 := by omega
      have hsub : ((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card =
          d k.1 - (defoliateTree d T).degree k := by omega
      rw [hsub, Nat.cast_sub hle]
  refine ⟨hdefol, hassign, ?_⟩
  ext u v
  have hu1 := h1 u; have hv1 := h1 v
  by_cases hu_int : 1 < d u
  · by_cases hv_int : 1 < d v
    · exact reconstructTree_adj_internal d _ _ ⟨u, hu_int⟩ ⟨v, hv_int⟩
    · rw [reconstructTree_adj_internal_leaf d _ _ ⟨u, hu_int⟩ ⟨v, by omega⟩]
      by_cases hadj : T.Adj v u
      · rw [leafAssignOfTree_of_adj hadj]; exact ⟨fun _ ↦ hadj.symm, fun _ ↦ rfl⟩
      · rw [leafAssignOfTree_of_not_adj hadj]
        exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h.symm hadj⟩
  · by_cases hv_int : 1 < d v
    · rw [reconstructTree_adj_leaf_internal d _ _ ⟨u, by omega⟩ ⟨v, hv_int⟩]
      by_cases hadj : T.Adj u v <;> simp [hadj]
    · exact iff_of_false (reconstructTree_not_adj_leaves d _ _ ⟨u, by omega⟩ ⟨v, by omega⟩)
        (hT.not_adj_leaves hcard (by omega) (by omega))

/-- Conversely, when `∀ v, 1 ≤ d v`, reconstructing from any defoliated tree `T_int` and leaf
assignment `x` produces an admissible tree `reconstructTree d T_int x` on `⊤`. -/
theorem isAdmissibleTree_reconstructTree {V : Type*} [Fintype V] {d : V → ℕ}
    (hd_pos : ∀ v : V, 1 ≤ d v) {T_int : SimpleGraph (InternalVert d)}
    (hdefol : IsDefoliatedTree d T_int) {x : LeafVert d → InternalVert d → ℝ}
    (hassign : IsLeafAssignment d T_int x) :
    IsAdmissibleTree ⊤ d (reconstructTree d T_int x) := by
  classical
  let T := reconstructTree d T_int x
  rw [isAdmissibleTree_iff_degree]
  obtain ⟨htree_int, hdeg_le⟩ := (isDefoliatedTree_iff_degree d T_int).mp hdefol
  obtain ⟨hbin, hrow, hcol⟩ := (isLeafAssignment_iff_degree d T_int x).mp hassign
  have hint_nonempty : Nonempty (InternalVert d) := htree_int.connected.nonempty
  have hT_deg : ∀ v : V, T.degree v = d v := fun v ↦ by
    have hv1 := hd_pos v
    by_cases hv_int : 1 < d v
    · let k : InternalVert d := ⟨v, hv_int⟩
      rw [← T.card_neighborFinset_eq_degree]
      have hpart := (Finset.card_filter_add_card_filter_not (s := T.neighborFinset k.1)
        (p := fun u ↦ 1 < d u)).symm
      have hneg : (T.neighborFinset k.1).filter (fun u ↦ ¬1 < d u) =
          (T.neighborFinset k.1).filter (fun u ↦ d u = 1) :=
        Finset.filter_congr fun u _ ↦ by have := hd_pos u; omega
      have hbij_int : ((T.neighborFinset k.1).filter (fun u ↦ 1 < d u)).card = T_int.degree k := by
        rw [← T_int.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
          (fun u hu ↦ (T_int.mem_neighborFinset _ _).mpr <|
            (reconstructTree_adj_internal d T_int x k _).mp <|
              (T.mem_neighborFinset k.1 u).mp (Finset.mem_filter.mp hu).1)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun ℓ hℓ ↦
          ⟨ℓ.1, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset k.1 ℓ.1).mpr
            ((reconstructTree_adj_internal d T_int x k ℓ).mpr
              ((T_int.mem_neighborFinset k ℓ).mp hℓ)), ℓ.2⟩, rfl⟩
      have hbij_leaf : (((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card : ℝ) =
          ∑ i : LeafVert d, x i k := by
        have hsum_ind : ∑ i : LeafVert d, x i k =
            (((Finset.univ : Finset (LeafVert d)).filter (fun i ↦ x i k = 1)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hbin i k with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hsum_ind]; congr 1
        refine Finset.card_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (reconstructTree_adj_internal_leaf d T_int x k _).mp
              ((T.mem_neighborFinset k.1 u).mp (Finset.mem_filter.mp hu).1)⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun i hi ↦
          ⟨i.1, Finset.mem_filter.mpr ⟨(T.mem_neighborFinset k.1 i.1).mpr
            ((reconstructTree_adj_internal_leaf d T_int x k i).mpr
              (Finset.mem_filter.mp hi).2), i.2⟩, rfl⟩
      have hreal : (T_int.degree k : ℝ) +
          (((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card : ℝ) = (d k.1 : ℝ) := by
        linarith [hcol k, hbij_leaf]
      have hnat : T_int.degree k +
          ((T.neighborFinset k.1).filter (fun u ↦ d u = 1)).card = d k.1 := by exact_mod_cast hreal
      change (T.neighborFinset k.1).card = d k.1
      rw [hpart, hneg, hbij_int, hnat]
    · have hv_leaf : d v = 1 := by omega
      let i : LeafVert d := ⟨v, hv_leaf⟩
      obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hassign.existsUnique_parent i
      have hset : T.neighborFinset i.1 = {k₀.1} := by
        ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hadj
          have hu1 := hd_pos u
          by_cases hu_int : 1 < d u
          · exact congrArg Subtype.val (hk₀_uniq ⟨u, hu_int⟩
              ((reconstructTree_adj_leaf_internal d T_int x i ⟨u, hu_int⟩).mp hadj))
          · exact absurd hadj (reconstructTree_not_adj_leaves d T_int x i ⟨u, by omega⟩)
        · rintro rfl; exact (reconstructTree_adj_leaf_internal d T_int x i k₀).mpr hk₀
      change T.degree i.1 = d i.1
      rw [← T.card_neighborFinset_eq_degree, hset, Finset.card_singleton, hv_leaf]
  have hreach_int : ∀ a b : InternalVert d, T.Reachable a.1 b.1 := fun a b ↦ by
    obtain ⟨p⟩ := htree_int.connected a b
    let f : T_int →g T :=
      { toFun := Subtype.val
        map_rel' := fun {u w} h ↦ (reconstructTree_adj_internal d T_int _ u w).mpr h }
    exact ⟨p.map f⟩
  have hconn : T.Connected := by
    obtain ⟨k_base⟩ := hint_nonempty
    have : Nonempty V := ⟨k_base.1⟩
    have hall : ∀ v : V, T.Reachable v k_base.1 := fun v ↦ by
      have hv1 := hd_pos v
      by_cases hv_int : 1 < d v
      · exact hreach_int ⟨v, hv_int⟩ k_base
      · obtain ⟨k₀, hk₀, -⟩ := hassign.existsUnique_parent ⟨v, by omega⟩
        exact ((reconstructTree_adj_leaf_internal d T_int x ⟨v, by omega⟩ k₀).mpr hk₀).reachable
          |>.trans (hreach_int k₀ k_base)
    exact ⟨fun u v ↦ (hall u).trans (hall v).symm⟩
  have harb : IsArborescent (fun v ↦ T.degree v) := by
    rw [isArborescent_iff]; simp_rw [hT_deg]
    have hpart_d := sum_univ_eq_sum_leaf_add_internal hd_pos (fun v ↦ (d v : ℝ))
    have hcard_univ : (Fintype.card V : ℝ) =
        (Fintype.card (LeafVert d) : ℝ) + (Fintype.card (InternalVert d) : ℝ) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
        sum_univ_eq_sum_leaf_add_internal hd_pos (fun _ ↦ (1 : ℝ))
    have hsum_rows : ∑ i : LeafVert d, ∑ k : InternalVert d, x i k =
        (Fintype.card (LeafVert d) : ℝ) := by
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum_cols : ∑ k : InternalVert d, ∑ i : LeafVert d, x i k =
        ∑ k : InternalVert d, (d k.1 : ℝ) - ∑ k : InternalVert d, (T_int.degree k : ℝ) := by
      simp_rw [hcol, Finset.sum_sub_distrib]
    have harb_int : ∑ k : InternalVert d, (T_int.degree k : ℝ) =
        2 * ((Fintype.card (InternalVert d) : ℝ) - 1) := by
      have hnat : ∑ k : InternalVert d, T_int.degree k =
          2 * (Fintype.card (InternalVert d) - 1) := htree_int.isArborescent_degree
      have hm_pos : 1 ≤ Fintype.card (InternalVert d) := Fintype.card_pos
      have hreal : (∑ k : InternalVert d, (T_int.degree k : ℝ)) =
          2 * ((Fintype.card (InternalVert d) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hreal, Nat.cast_sub hm_pos, Nat.cast_one]
    have hsum_leaf : ∑ i : LeafVert d, (d i.1 : ℝ) = (Fintype.card (LeafVert d) : ℝ) := by
      have : ∑ i : LeafVert d, (d i.1 : ℝ) = ∑ _i : LeafVert d, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [i.2, Nat.cast_one]
      rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have htot : (∑ v : V, (d v : ℝ)) = 2 * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hV_pos, Nat.cast_one]
      linarith [hpart_d, hcard_univ, hsum_rows, hsum_cols, harb_int, hsum_leaf,
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := x)]
    exact_mod_cast htot
  exact ⟨le_top, isTree_of_connected_of_isArborescent hconn harb, hT_deg⟩

/-- Pairwise distances in `reconstructTree d T_int x`. -/
theorem dist_reconstructTree {V : Type*} [Fintype V] {d : V → ℕ}
    (hd_pos : ∀ v : V, 1 ≤ d v) {T_int : SimpleGraph (InternalVert d)}
    (hdefol : IsDefoliatedTree d T_int) {x : LeafVert d → InternalVert d → ℝ}
    (hassign : IsLeafAssignment d T_int x) :
    (∀ k ℓ : InternalVert d,
      (reconstructTree d T_int x).dist k.1 ℓ.1 = T_int.dist k ℓ) ∧
    (∀ (i : LeafVert d) (k ℓ : InternalVert d), x i k = 1 →
      (reconstructTree d T_int x).dist i.1 ℓ.1 = T_int.dist k ℓ + 1) ∧
    (∀ (i j : LeafVert d) (k ℓ : InternalVert d), i ≠ j → x i k = 1 → x j ℓ = 1 →
      (reconstructTree d T_int x).dist i.1 j.1 = T_int.dist k ℓ + 2) := by
  classical
  let T := reconstructTree d T_int x
  obtain ⟨-, htree, hdeg⟩ :=
    (isAdmissibleTree_iff_degree ⊤ d T).mp (isAdmissibleTree_reconstructTree hd_pos hdefol hassign)
  have hdist_path : ∀ {u v : V} (p : T.Walk u v), p.IsPath → T.dist u v = p.length := fun p hp ↦ by
    obtain ⟨r, hr, hlen⟩ := htree.connected.exists_path_of_dist _ _
    exact hlen.symm.trans (congrArg (fun q : T.Path _ _ ↦ q.val.length)
      ((htree.isAcyclic.subsingleton_path _ _).elim ⟨r, hr⟩ ⟨p, hp⟩))
  have hint : ∀ k ℓ : InternalVert d, T.dist k.1 ℓ.1 = T_int.dist k ℓ := fun k ℓ ↦ by
    obtain ⟨p, hp, hlen⟩ := hdefol.1.connected.exists_path_of_dist k ℓ
    let f : T_int →g T :=
      { toFun := Subtype.val
        map_rel' := fun {u w} h ↦ (reconstructTree_adj_internal d T_int x u w).mpr h }
    have hp_map : (p.map f).IsPath := hp.map Subtype.val_injective
    have hdist_f := hdist_path (p.map f) hp_map
    change T.dist k.1 ℓ.1 = (p.map f).length at hdist_f
    rw [hdist_f, Walk.length_map, hlen]
  have hleaf_step : ∀ (i : LeafVert d) (k : InternalVert d) (v : V),
      x i k = 1 → v ≠ i.1 → T.dist i.1 v = T.dist k.1 v + 1 := fun i k v hxik hvi ↦ by
    obtain ⟨q, ⟨hq_mem, hq_dist, -⟩, -⟩ := htree.existsUnique_neighbor_dist_add_one hvi.symm
    obtain ⟨z, _, hz_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hdeg i.1).trans i.2)
    have hqk : q = k.1 := (hz_uniq q ((T.mem_neighborFinset i.1 q).mp hq_mem)).trans
      (hz_uniq k.1 ((reconstructTree_adj_leaf_internal d T_int x i k).mpr hxik)).symm
    rw [hqk] at hq_dist; omega
  refine ⟨hint, fun i k ℓ hxik ↦ ?_, fun i j k ℓ hij hxik hxjℓ ↦ ?_⟩
  · have hne : ℓ.1 ≠ i.1 := fun heq ↦ by have := i.2; have := ℓ.2; rw [heq] at *; omega
    rw [hleaf_step i k ℓ.1 hxik hne, hint k ℓ]
  · have hij_val : j.1 ≠ i.1 := fun heq ↦ hij (Subtype.ext heq.symm)
    have hkj : j.1 ≠ k.1 := fun heq ↦ by have := j.2; have := k.2; rw [heq] at *; omega
    rw [hleaf_step i k j.1 hxik hij_val, T.dist_comm (u := k.1) (v := j.1),
      hleaf_step j ℓ k.1 hxjℓ hkj.symm, T.dist_comm (u := ℓ.1) (v := k.1), hint k ℓ]

end DefoliatedBijection

/-! ### 2. QAP Objectives, Exact Cost Decomposition, and Optimality Equivalence -/

section QAPObjective

/-- Constant internal-to-internal communication cost of a defoliated tree `T_int`. -/
noncomputable def internalCommCost {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d)) : ℝ :=
  ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k, μ k.1 ℓ.1 * (T_int.dist k ℓ : ℝ)

theorem internalCommCost_def {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d)) :
    internalCommCost d μ T_int =
      ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k, μ k.1 ℓ.1 * (T_int.dist k ℓ : ℝ) := rfl

/-- Exact quadratic leaf-assignment objective for Problem `F0Q`, retaining the diagonal `k = ℓ`
summand in the outer sum over `InternalVert d`. -/
noncomputable def f0qObj {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) : ℝ :=
  ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
    (((T_int.dist k ℓ : ℝ) + 2) *
        ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
      2 * ((T_int.dist k ℓ : ℝ) + 1) *
        ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k)

theorem f0qObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) :
    f0qObj d μ T_int x =
      ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
        (((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
          2 * ((T_int.dist k ℓ : ℝ) + 1) *
            ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k) := rfl

/-- Off-diagonal leaf-assignment objective restricting the outer sum over internal vertices to
`k ≠ ℓ`. -/
noncomputable def f0qObjSource {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) : ℝ :=
  ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k,
    (((T_int.dist k ℓ : ℝ) + 2) *
        ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
      2 * ((T_int.dist k ℓ : ℝ) + 1) *
        ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k)

theorem f0qObjSource_def {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) :
    f0qObjSource d μ T_int x =
      ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k,
        (((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
          2 * ((T_int.dist k ℓ : ℝ) + 1) *
            ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k) := rfl

/-- On a linearly ordered vertex type with symmetric `μ`, `f0qObjSource` coincides identically with
the upper-triangular `2 * ∑_{i < j}` form printed in `f0q_obj`. -/
theorem f0qObjSource_eq_upperTriangular {V : Type*} [Fintype V] [LinearOrder V]
    (d : V → ℕ) {μ : V → V → ℝ} (hμ_symm : ∀ u v, μ u v = μ v u)
    (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ) :
    f0qObjSource d μ T_int x =
      ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k,
        (2 * ((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i k * x j ℓ +
          2 * ((T_int.dist k ℓ : ℝ) + 1) *
            ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k) := by
  rw [f0qObjSource_def]
  simp only [Finset.sum_add_distrib]
  congr 1
  have hsplit_ij : ∀ k ℓ : InternalVert d,
      ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ =
        (∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i k * x j ℓ) +
        (∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i ℓ * x j k) := by
    intro k ℓ
    have h1 : ∀ i : LeafVert d,
        ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ =
          (∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i k * x j ℓ) +
          (∑ j ∈ Finset.univ.filter (· < i), μ i.1 j.1 * x i k * x j ℓ) := fun i ↦ by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
      refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ⟨fun hne ↦ hne.lt_or_gt.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    calc ∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (· < i), μ i.1 j.1 * x i k * x j ℓ
        = ∑ j : LeafVert d, ∑ i : LeafVert d, if j < i then μ i.1 j.1 * x i k * x j ℓ else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      _ = ∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i ℓ * x j k := by
          simp_rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hμ_symm j.1 i.1]; ring
  simp_rw [hsplit_ij, mul_add, Finset.sum_add_distrib]
  have hswap_kl :
      ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k,
          ((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i ℓ * x j k =
      ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k,
          ((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.filter (i < ·), μ i.1 j.1 * x i k * x j ℓ := by
    have herase : ∀ (f : InternalVert d → InternalVert d → ℝ),
        ∑ k : InternalVert d, ∑ ℓ ∈ Finset.univ.erase k, f k ℓ =
          ∑ k : InternalVert d, ∑ ℓ : InternalVert d, if ℓ ≠ k then f k ℓ else 0 := fun f ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun ℓ ↦ ?_) fun _ _ ↦ rfl
        simp [Finset.mem_erase, Finset.mem_filter]
    rw [herase, herase, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k = ℓ
    · simp [h]
    · have h' : ℓ ≠ k := Ne.symm h
      simp only [ne_eq, h, h', not_false_eq_true, ↓reduceIte, T_int.dist_comm (u := k) (v := ℓ)]
  rw [hswap_kl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Exact cost decomposition for reconstructed trees: for symmetric `μ`,
`commCost μ (reconstructTree d T_int x) = internalCommCost d μ T_int + f0qObj d μ T_int x`. -/
theorem commCost_reconstructTree_eq_f0qObj_add_internal {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v) {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) {T_int : SimpleGraph (InternalVert d)}
    (hdefol : IsDefoliatedTree d T_int) {x : LeafVert d → InternalVert d → ℝ}
    (hassign : IsLeafAssignment d T_int x) :
    commCost μ (reconstructTree d T_int x) =
      internalCommCost d μ T_int + f0qObj d μ T_int x := by
  classical
  let T := reconstructTree d T_int x
  obtain ⟨hdist_ii, hdist_li, hdist_ll⟩ := dist_reconstructTree hd_pos hdefol hassign
  rw [commCost_eq_sum_univ, sum_univ_eq_sum_leaf_add_internal hd_pos]
  simp_rw [sum_univ_eq_sum_leaf_add_internal hd_pos]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hii : ∑ k : InternalVert d, ∑ ℓ : InternalVert d, μ k.1 ℓ.1 * (T.dist k.1 ℓ.1 : ℝ) =
      internalCommCost d μ T_int := by
    rw [internalCommCost_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), T.dist_self, Nat.cast_zero,
      mul_zero, zero_add]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hdist_ii k ℓ]
  have hil_eq_li :
      ∑ k : InternalVert d, ∑ i : LeafVert d, μ k.1 i.1 * (T.dist k.1 i.1 : ℝ) =
      ∑ i : LeafVert d, ∑ k : InternalVert d, μ i.1 k.1 * (T.dist i.1 k.1 : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hμ_symm k.1 i.1, T.dist_comm (u := k.1) (v := i.1)]
  have hli_f0q :
      2 * (∑ i : LeafVert d, ∑ ℓ : InternalVert d, μ i.1 ℓ.1 * (T.dist i.1 ℓ.1 : ℝ)) =
      ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
        2 * ((T_int.dist k ℓ : ℝ) + 1) * ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k := by
    have h1 : ∀ i ℓ, μ i.1 ℓ.1 * (T.dist i.1 ℓ.1 : ℝ) =
        ∑ k : InternalVert d, ((T_int.dist k ℓ : ℝ) + 1) * (μ i.1 ℓ.1 * x i k) := fun i ℓ ↦ by
      obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hassign.existsUnique_parent i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hrest : ∑ k ∈ Finset.univ.erase k₀,
          ((T_int.dist k ℓ : ℝ) + 1) * (μ i.1 ℓ.1 * x i k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (hassign.1 i k).elim (fun h0 ↦ by simp [h0])
          (fun h1 ↦ absurd (hk₀_uniq k h1) (Finset.mem_erase.mp hk).1)
      rw [hrest, add_zero, hk₀, mul_one, hdist_li i k₀ ℓ hk₀, Nat.cast_add, Nat.cast_one]; ring
    simp_rw [h1]; rw [Finset.mul_sum]
    calc ∑ i : LeafVert d, 2 * ∑ ℓ : InternalVert d, ∑ k : InternalVert d,
            ((T_int.dist k ℓ : ℝ) + 1) * (μ i.1 ℓ.1 * x i k)
        = ∑ i : LeafVert d, ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
            2 * ((T_int.dist k ℓ : ℝ) + 1) * (μ i.1 ℓ.1 * x i k) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
            2 * ((T_int.dist k ℓ : ℝ) + 1) * ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ ↦ (Finset.mul_sum _ _ _).symm
  have hll_f0q :
      ∑ i : LeafVert d, ∑ j : LeafVert d, μ i.1 j.1 * (T.dist i.1 j.1 : ℝ) =
      ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
        ((T_int.dist k ℓ : ℝ) + 2) *
          ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ := by
    have hdiag : ∀ i : LeafVert d,
        ∑ j : LeafVert d, μ i.1 j.1 * (T.dist i.1 j.1 : ℝ) =
          ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * (T.dist i.1 j.1 : ℝ) := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), T.dist_self, Nat.cast_zero,
        mul_zero, zero_add]
    simp_rw [hdiag]
    have hpair : ∀ (i j : LeafVert d), j ≠ i →
        μ i.1 j.1 * (T.dist i.1 j.1 : ℝ) =
          ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
            ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ) := fun i j hji ↦ by
      obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hassign.existsUnique_parent i
      obtain ⟨ℓ₀, hℓ₀, hℓ₀_uniq⟩ := hassign.existsUnique_parent j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hrest_k : ∑ k ∈ Finset.univ.erase k₀, ∑ ℓ : InternalVert d,
          ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun ℓ _ ↦
          (hassign.1 i k).elim (fun h0 ↦ by simp [h0])
            (fun h1 ↦ absurd (hk₀_uniq k h1) (Finset.mem_erase.mp hk).1)
      rw [hrest_k, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
      have hrest_l : ∑ ℓ ∈ Finset.univ.erase ℓ₀,
          ((T_int.dist k₀ ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k₀ * x j ℓ) = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ (hassign.1 j ℓ).elim (fun h0 ↦ by simp [h0])
          (fun h1 ↦ absurd (hℓ₀_uniq ℓ h1) (Finset.mem_erase.mp hℓ).1)
      rw [hrest_l, add_zero, hk₀, hℓ₀, hdist_ll i j k₀ ℓ₀ hji.symm hk₀ hℓ₀]; push_cast; ring
    have hsum1 :
        ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * (T.dist i.1 j.1 : ℝ) =
        ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i,
          ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
            ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
        hpair i j (Finset.mem_erase.mp hj).1
    rw [hsum1]
    calc ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i,
            ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
              ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ)
        = ∑ k : InternalVert d, ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i,
            ∑ ℓ : InternalVert d, ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : InternalVert d, ∑ ℓ : InternalVert d,
            ((T_int.dist k ℓ : ℝ) + 2) *
              ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ :=
          Finset.sum_congr rfl fun k _ ↦ by
            trans ∑ ℓ : InternalVert d, ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i,
                ((T_int.dist k ℓ : ℝ) + 2) * (μ i.1 j.1 * x i k * x j ℓ)
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · exact Finset.sum_congr rfl fun ℓ _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [f0qObj_def]; simp only [Finset.sum_add_distrib]
  linarith [hii, hil_eq_li, hli_f0q, hll_f0q]

/-- For any fixed defoliated tree `T_int` and symmetric requirement weights `μ`, a leaf assignment
`x` minimizes the communication cost `commCost μ (reconstructTree d T_int x)` over all valid leaf
assignments for `T_int` if and only if `x` minimizes the QAP objective `f0qObj d μ T_int x`. -/
theorem min_commCost_reconstructTree_iff_min_f0qObj {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v) {μ : V → V → ℝ}
    (hμ_symm : ∀ u v, μ u v = μ v u) {T_int : SimpleGraph (InternalVert d)}
    (hdefol : IsDefoliatedTree d T_int) {x : LeafVert d → InternalVert d → ℝ}
    (hassign : IsLeafAssignment d T_int x) :
    (∀ x', IsLeafAssignment d T_int x' →
      commCost μ (reconstructTree d T_int x) ≤ commCost μ (reconstructTree d T_int x')) ↔
    (∀ x', IsLeafAssignment d T_int x' →
      f0qObj d μ T_int x ≤ f0qObj d μ T_int x') := by
  have hx := commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol hassign
  refine ⟨fun h x' hassign' ↦ ?_, fun h x' hassign' ↦ ?_⟩ <;>
    have hx' := commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol hassign' <;>
    linarith [h x' hassign']

/-- Global defoliated-tree QAP optimality equivalence over the complete ambient graph `⊤`: on
`|V| ≥ 3` with `∀ v, 1 ≤ d v` and symmetric `μ`, `IsOptimalTree ⊤ d μ T` holds iff `T` is
reconstructed from a defoliated tree and leaf assignment minimizing
`internalCommCost d μ T_int + f0qObj d μ T_int x`. -/
theorem isOptimalTree_top_iff_min_defoliated_f0qObj {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hcard : 3 ≤ Fintype.card V) (hd_pos : ∀ v : V, 1 ≤ d v)
    {μ : V → V → ℝ} (hμ_symm : ∀ u v, μ u v = μ v u) (T : SimpleGraph V) :
    IsOptimalTree ⊤ d μ T ↔
      ∃ (T_int : SimpleGraph (InternalVert d)) (x : LeafVert d → InternalVert d → ℝ),
        IsDefoliatedTree d T_int ∧ IsLeafAssignment d T_int x ∧
        reconstructTree d T_int x = T ∧
        ∀ (T_int' : SimpleGraph (InternalVert d)) (x' : LeafVert d → InternalVert d → ℝ),
          IsDefoliatedTree d T_int' → IsLeafAssignment d T_int' x' →
          internalCommCost d μ T_int + f0qObj d μ T_int x ≤
            internalCommCost d μ T_int' + f0qObj d μ T_int' x' := by
  classical
  constructor
  · rintro ⟨hadm, hopt⟩
    obtain ⟨hdefol, hassign, hrec⟩ := hadm.defoliate_and_assign hcard
    refine ⟨defoliateTree d T, leafAssignOfTree d T, hdefol, hassign, hrec,
      fun T_int' x' hdefol' hassign' ↦ ?_⟩
    rw [← commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol hassign,
      ← commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol' hassign', hrec]
    exact hopt _ (isAdmissibleTree_reconstructTree hd_pos hdefol' hassign')
  · rintro ⟨T_int, x, hdefol, hassign, rfl, hmin⟩
    refine ⟨isAdmissibleTree_reconstructTree hd_pos hdefol hassign, fun T' hadm' ↦ ?_⟩
    obtain ⟨hdefol', hassign', hrec'⟩ := hadm'.defoliate_and_assign hcard
    rw [commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol hassign,
      ← hrec', commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hμ_symm hdefol' hassign']
    exact hmin _ _ hdefol' hassign'

/-- Explicit gap formula between `f0qObj` and the literal printed objective `f0qObjSource` (which
omits the diagonal `k = ℓ` summand). -/
theorem f0qObj_eq_f0qObjSource_add_diag {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (μ : V → V → ℝ) (T_int : SimpleGraph (InternalVert d))
    (x : LeafVert d → InternalVert d → ℝ) :
    f0qObj d μ T_int x = f0qObjSource d μ T_int x +
      ∑ k : InternalVert d,
        (2 * ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j k +
          2 * ∑ i : LeafVert d, μ i.1 k.1 * x i k) := by
  rw [add_comm (f0qObjSource _ _ _ _), f0qObj_def, f0qObjSource_def]
  have hsplit : ∀ k : InternalVert d,
      ∑ ℓ : InternalVert d,
        (((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
          2 * ((T_int.dist k ℓ : ℝ) + 1) * ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k) =
      (2 * ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j k +
        2 * ∑ i : LeafVert d, μ i.1 k.1 * x i k) +
      ∑ ℓ ∈ Finset.univ.erase k,
        (((T_int.dist k ℓ : ℝ) + 2) *
            ∑ i : LeafVert d, ∑ j ∈ Finset.univ.erase i, μ i.1 j.1 * x i k * x j ℓ +
          2 * ((T_int.dist k ℓ : ℝ) + 1) * ∑ i : LeafVert d, μ i.1 ℓ.1 * x i k) := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), T_int.dist_self, Nat.cast_zero,
      zero_add, zero_add, mul_one]
  simp_rw [hsplit]
  exact Finset.sum_add_distrib

end QAPObjective

/-! ### 3. Counterexample to the `k ≠ ℓ` Restriction in Eq. (3a) (`f0qObjSource`) -/

section Counterexample

/-- Degree sequence `d = (1, 1, 1, 2, 3, 2)` on `Fin 6` for the `f0qObjSource` counterexample. -/
def f0qCounterDeg : Fin 6 → ℕ := ![1, 1, 1, 2, 3, 2]

/-- Internal path `3 — 4 — 5` on `InternalVert f0qCounterDeg`. -/
def f0qCounterIntTree : SimpleGraph (InternalVert f0qCounterDeg) where
  Adj a b := (a.1 = 3 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 3) ∨
             (a.1 = 4 ∧ b.1 = 5) ∨ (a.1 = 5 ∧ b.1 = 4)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Nonnegative symmetric requirement matrix on `Fin 6` with `μ(0, 3) = μ(3, 0) = 3`,
`μ(0, 4) = μ(4, 0) = 1`, `μ(0, 5) = μ(5, 0) = 3`, and `0` elsewhere. -/
def f0qCounterReq (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) then 3
  else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 1
  else 0

/-- Leaf assignment attaching leaf `0 ↦ 3`, leaf `1 ↦ 4`, leaf `2 ↦ 5`. -/
def f0qAssignAtThree (i : LeafVert f0qCounterDeg) (k : InternalVert f0qCounterDeg) : ℝ :=
  if (i.1 = 0 ∧ k.1 = 3) ∨ (i.1 = 1 ∧ k.1 = 4) ∨ (i.1 = 2 ∧ k.1 = 5) then 1 else 0

/-- Leaf assignment attaching leaf `0 ↦ 4`, leaf `1 ↦ 3`, leaf `2 ↦ 5`. -/
def f0qAssignAtFour (i : LeafVert f0qCounterDeg) (k : InternalVert f0qCounterDeg) : ℝ :=
  if (i.1 = 0 ∧ k.1 = 4) ∨ (i.1 = 1 ∧ k.1 = 3) ∨ (i.1 = 2 ∧ k.1 = 5) then 1 else 0

private def f0qL0 : LeafVert f0qCounterDeg := ⟨0, by decide⟩
private def f0qL1 : LeafVert f0qCounterDeg := ⟨1, by decide⟩
private def f0qL2 : LeafVert f0qCounterDeg := ⟨2, by decide⟩
private def f0qV3 : InternalVert f0qCounterDeg := ⟨3, by decide⟩
private def f0qV4 : InternalVert f0qCounterDeg := ⟨4, by decide⟩
private def f0qV5 : InternalVert f0qCounterDeg := ⟨5, by decide⟩

private def f0qLeafEquiv : Fin 3 ≃ LeafVert f0qCounterDeg where
  toFun
    | ⟨0, _⟩ => f0qL0
    | ⟨1, _⟩ => f0qL1
    | ⟨2, _⟩ => f0qL2
  invFun a := if a.1 = 0 then 0 else if a.1 = 1 then 1 else 2
  left_inv a := by fin_cases a <;> rfl
  right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> first | exact absurd hv (by decide) | rfl

private def f0qCounterIso : pathGraph 3 ≃g f0qCounterIntTree where
  toFun
    | ⟨0, _⟩ => f0qV3
    | ⟨1, _⟩ => f0qV4
    | ⟨2, _⟩ => f0qV5
  invFun a := if a.1 = 3 then 0 else if a.1 = 4 then 1 else 2
  left_inv a := by fin_cases a <;> rfl
  right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> first | exact absurd hv (by decide) | rfl
  map_rel_iff' := fun {a b} ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [f0qCounterIntTree, f0qV3, f0qV4, f0qV5, pathGraph_adj]

private lemma f0qCounter_sum_leaf (f : LeafVert f0qCounterDeg → ℝ) :
    ∑ i : LeafVert f0qCounterDeg, f i = f f0qL0 + f f0qL1 + f f0qL2 := by
  rw [← Equiv.sum_comp f0qLeafEquiv, Fin.sum_univ_three]; rfl

private lemma f0qCounter_sum_int (f : InternalVert f0qCounterDeg → ℝ) :
    ∑ k : InternalVert f0qCounterDeg, f k = f f0qV3 + f f0qV4 + f f0qV5 := by
  rw [← Equiv.sum_comp f0qCounterIso.toEquiv, Fin.sum_univ_three]; rfl

private lemma f0qCounterIntTree_isTree : f0qCounterIntTree.IsTree := by
  have hpath := isTree_pathGraph_add_one 2
  have : Nonempty (InternalVert f0qCounterDeg) := ⟨f0qV3⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · obtain ⟨p⟩ := hpath.connected (f0qCounterIso.symm a) (f0qCounterIso.symm b)
    exact ⟨(p.map f0qCounterIso.toHom).copy (f0qCounterIso.apply_symm_apply a)
      (f0qCounterIso.apply_symm_apply b)⟩
  · exact hpath.isAcyclic (c.map f0qCounterIso.symm.toHom)
      (hc.map f0qCounterIso.symm.injective)

private lemma f0qLeaf_cases (u : LeafVert f0qCounterDeg) :
    u = f0qL0 ∨ u = f0qL1 ∨ u = f0qL2 := by
  have h := f0qLeafEquiv.apply_symm_apply u
  generalize f0qLeafEquiv.symm u = idx at h
  fin_cases idx
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

private lemma f0qInt_cases (u : InternalVert f0qCounterDeg) :
    u = f0qV3 ∨ u = f0qV4 ∨ u = f0qV5 := by
  have h := f0qCounterIso.apply_symm_apply u
  generalize f0qCounterIso.symm u = idx at h
  fin_cases idx
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

private lemma f0qCounterIntTree_degree (k : InternalVert f0qCounterDeg)
    [DecidableRel f0qCounterIntTree.Adj] :
    f0qCounterIntTree.degree k = if k.1 = 4 then 2 else 1 := by
  have hdeg_iso : f0qCounterIntTree.degree k = (pathGraph 3).degree (f0qCounterIso.symm k) := by
    have h := f0qCounterIso.degree_eq (f0qCounterIso.symm k)
    rwa [f0qCounterIso.apply_symm_apply k] at h
  rw [hdeg_iso]
  rcases f0qInt_cases k with rfl | rfl | rfl <;> decide

private lemma f0qCounterIntTree_dist (k ℓ : InternalVert f0qCounterDeg) :
    f0qCounterIntTree.dist k ℓ = ((k.1 : ℤ) - (ℓ.1 : ℤ)).natAbs := by
  have hdist : ∀ a b : Fin 3,
      f0qCounterIntTree.dist (f0qCounterIso a) (f0qCounterIso b) = (pathGraph 3).dist a b :=
    fun a b ↦ by rw [SimpleGraph.dist, SimpleGraph.dist, f0qCounterIso.edist_eq a b]
  have hpdist : ∀ a b : Fin 3, (pathGraph 3).dist a b = ((a : ℤ) - (b : ℤ)).natAbs := fun a b ↦ by
    have hD := goubko_pathGraph_three_witness.2 a b
    dsimp only at hD
    exact_mod_cast hD.symm
  rw [← f0qCounterIso.apply_symm_apply k, ← f0qCounterIso.apply_symm_apply ℓ, hdist, hpdist]
  rcases f0qInt_cases k with rfl | rfl | rfl <;> rcases f0qInt_cases ℓ with rfl | rfl | rfl <;>
    decide

private lemma f0qCounter_req_leaf_zero (i j : LeafVert f0qCounterDeg) :
    f0qCounterReq i.1 j.1 = 0 := by
  rcases f0qLeaf_cases i with rfl | rfl | rfl <;> rcases f0qLeaf_cases j with rfl | rfl | rfl <;>
    simp [f0qCounterReq, f0qL0, f0qL1, f0qL2]

private lemma f0qCounter_eval_source (x : LeafVert f0qCounterDeg → InternalVert f0qCounterDeg → ℝ) :
    f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree x =
      22 * x f0qL0 f0qV3 + 24 * x f0qL0 f0qV4 + 22 * x f0qL0 f0qV5 := by
  rw [f0qObjSource_def]
  have hq0 : ∀ (k ℓ : InternalVert f0qCounterDeg),
      ∑ i : LeafVert f0qCounterDeg, ∑ j ∈ Finset.univ.erase i,
        f0qCounterReq i.1 j.1 * x i k * x j ℓ = 0 := fun k ℓ ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [f0qCounter_req_leaf_zero i j]; ring
  have herase : ∀ (k : InternalVert f0qCounterDeg) (g : InternalVert f0qCounterDeg → ℝ),
      ∑ ℓ ∈ Finset.univ.erase k, g ℓ = (∑ ℓ : InternalVert f0qCounterDeg, g ℓ) - g k :=
    fun k g ↦ eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ g (Finset.mem_univ k))
  simp_rw [hq0, mul_zero, zero_add, herase, f0qCounter_sum_int, f0qCounter_sum_leaf,
    f0qCounterIntTree_dist]
  norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qCounterReq]; ring

/-- Counterexample to restricting the outer QAP sum to `k ≠ ℓ` (`f0qObjSource`):
on `Fin 6` with arborescent degree sequence `d = (1,1,1,2,3,2)`, internal path `3 — 4 — 5`, and
symmetric nonnegative zero-diagonal requirements `μ(0,3) = μ(0,5) = 3`, `μ(0,4) = 1` (zero
elsewhere), `f0qAssignAtThree` globally minimizes `f0qObjSource` over all valid leaf assignments
(`22 ≤ f0qObjSource ... x`, strictly beating `f0qAssignAtFour` at `24`), whereas its reconstructed
tree has strictly larger true communication cost (`28 > 26`) than `f0qAssignAtFour`. -/
theorem f0qObjSource_counterexample :
    IsArborescent f0qCounterDeg ∧
    (∀ u v : Fin 6, f0qCounterReq u v = f0qCounterReq v u) ∧
    (∀ u v : Fin 6, 0 ≤ f0qCounterReq u v) ∧
    (∀ u : Fin 6, f0qCounterReq u u = 0) ∧
    IsDefoliatedTree f0qCounterDeg f0qCounterIntTree ∧
    IsLeafAssignment f0qCounterDeg f0qCounterIntTree f0qAssignAtThree ∧
    IsLeafAssignment f0qCounterDeg f0qCounterIntTree f0qAssignAtFour ∧
    f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtThree = 22 ∧
    f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtFour = 24 ∧
    commCost f0qCounterReq
      (reconstructTree f0qCounterDeg f0qCounterIntTree f0qAssignAtThree) = 28 ∧
    commCost f0qCounterReq
      (reconstructTree f0qCounterDeg f0qCounterIntTree f0qAssignAtFour) = 26 ∧
    (∀ x : LeafVert f0qCounterDeg → InternalVert f0qCounterDeg → ℝ,
      IsLeafAssignment f0qCounterDeg f0qCounterIntTree x →
      f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtThree ≤
        f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree x) := by
  have harb : IsArborescent f0qCounterDeg := by rw [isArborescent_iff]; decide
  have hd_pos : ∀ v : Fin 6, 1 ≤ f0qCounterDeg v := fun v ↦ by fin_cases v <;> decide
  classical
  have hsymm : ∀ u v : Fin 6, f0qCounterReq u v = f0qCounterReq v u := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [f0qCounterReq]
  have hnonneg : ∀ u v : Fin 6, 0 ≤ f0qCounterReq u v := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> norm_num [f0qCounterReq]
  have hdiag : ∀ u : Fin 6, f0qCounterReq u u = 0 := fun u ↦ by
    fin_cases u <;> simp [f0qCounterReq]
  have hdefol : IsDefoliatedTree f0qCounterDeg f0qCounterIntTree := by
    rw [isDefoliatedTree_iff_degree]
    refine ⟨f0qCounterIntTree_isTree, fun k ↦ ?_⟩
    rw [f0qCounterIntTree_degree k]
    rcases f0qInt_cases k with rfl | rfl | rfl <;> decide
  have hassign_check : ∀ (x : LeafVert f0qCounterDeg → InternalVert f0qCounterDeg → ℝ),
      (∀ i k, x i k = 0 ∨ x i k = 1) →
      (∀ i : LeafVert f0qCounterDeg, x i f0qV3 + x i f0qV4 + x i f0qV5 = 1) →
      (∀ k : InternalVert f0qCounterDeg, x f0qL0 k + x f0qL1 k + x f0qL2 k = 1) →
      IsLeafAssignment f0qCounterDeg f0qCounterIntTree x := fun x hbin hrow hcol ↦ by
    rw [isLeafAssignment_iff_degree]
    refine ⟨hbin, fun i ↦ by rw [f0qCounter_sum_int]; exact hrow i, fun k ↦ ?_⟩
    rw [f0qCounter_sum_leaf, f0qCounterIntTree_degree k, hcol k]
    rcases f0qInt_cases k with rfl | rfl | rfl <;> norm_num [f0qV3, f0qV4, f0qV5, f0qCounterDeg]
  have hassignA : IsLeafAssignment f0qCounterDeg f0qCounterIntTree f0qAssignAtThree :=
    hassign_check f0qAssignAtThree
      (fun i k ↦ by by_cases h : (i.1 = 0 ∧ k.1 = 3) ∨ (i.1 = 1 ∧ k.1 = 4) ∨ (i.1 = 2 ∧ k.1 = 5)
                    · exact Or.inr (by simp [f0qAssignAtThree, h])
                    · exact Or.inl (by simp [f0qAssignAtThree, h]))
      (fun i ↦ by rcases f0qLeaf_cases i with rfl | rfl | rfl <;>
        norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qAssignAtThree])
      (fun k ↦ by rcases f0qInt_cases k with rfl | rfl | rfl <;>
        norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qAssignAtThree])
  have hassignB : IsLeafAssignment f0qCounterDeg f0qCounterIntTree f0qAssignAtFour :=
    hassign_check f0qAssignAtFour
      (fun i k ↦ by by_cases h : (i.1 = 0 ∧ k.1 = 4) ∨ (i.1 = 1 ∧ k.1 = 3) ∨ (i.1 = 2 ∧ k.1 = 5)
                    · exact Or.inr (by simp [f0qAssignAtFour, h])
                    · exact Or.inl (by simp [f0qAssignAtFour, h]))
      (fun i ↦ by rcases f0qLeaf_cases i with rfl | rfl | rfl <;>
        norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qAssignAtFour])
      (fun k ↦ by rcases f0qInt_cases k with rfl | rfl | rfl <;>
        norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qAssignAtFour])
  have hsrcA :
      f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtThree = 22 := by
    rw [f0qCounter_eval_source]; norm_num [f0qL0, f0qV3, f0qV4, f0qV5, f0qAssignAtThree]
  have hsrcB :
      f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtFour = 24 := by
    rw [f0qCounter_eval_source]; norm_num [f0qL0, f0qV3, f0qV4, f0qV5, f0qAssignAtFour]
  have hint_cost : internalCommCost f0qCounterDeg f0qCounterReq f0qCounterIntTree = 0 := by
    rw [internalCommCost_def]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rcases f0qInt_cases k with rfl | rfl | rfl <;> rcases f0qInt_cases ℓ with rfl | rfl | rfl <;>
      simp [f0qCounterReq, f0qV3, f0qV4, f0qV5]
  have hdiag_eval : ∀ x : LeafVert f0qCounterDeg → InternalVert f0qCounterDeg → ℝ,
      f0qObj f0qCounterDeg f0qCounterReq f0qCounterIntTree x =
        f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree x +
        6 * x f0qL0 f0qV3 + 2 * x f0qL0 f0qV4 + 6 * x f0qL0 f0qV5 := fun x ↦ by
    rw [f0qObj_eq_f0qObjSource_add_diag]
    have hq0 : ∀ k : InternalVert f0qCounterDeg,
        ∑ i : LeafVert f0qCounterDeg, ∑ j ∈ Finset.univ.erase i,
          f0qCounterReq i.1 j.1 * x i k * x j k = 0 := fun k ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [f0qCounter_req_leaf_zero i j]; ring
    simp_rw [hq0, mul_zero, zero_add, f0qCounter_sum_int, f0qCounter_sum_leaf]
    norm_num [f0qL0, f0qL1, f0qL2, f0qV3, f0qV4, f0qV5, f0qCounterReq]; ring
  have hcommA : commCost f0qCounterReq
      (reconstructTree f0qCounterDeg f0qCounterIntTree f0qAssignAtThree) = 28 := by
    rw [commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hsymm hdefol hassignA,
      hint_cost, zero_add, hdiag_eval, hsrcA]
    norm_num [f0qL0, f0qV3, f0qV4, f0qV5, f0qAssignAtThree]
  have hcommB : commCost f0qCounterReq
      (reconstructTree f0qCounterDeg f0qCounterIntTree f0qAssignAtFour) = 26 := by
    rw [commCost_reconstructTree_eq_f0qObj_add_internal hd_pos hsymm hdefol hassignB,
      hint_cost, zero_add, hdiag_eval, hsrcB]
    norm_num [f0qL0, f0qV3, f0qV4, f0qV5, f0qAssignAtFour]
  have hminA : ∀ x : LeafVert f0qCounterDeg → InternalVert f0qCounterDeg → ℝ,
      IsLeafAssignment f0qCounterDeg f0qCounterIntTree x →
      f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree f0qAssignAtThree ≤
        f0qObjSource f0qCounterDeg f0qCounterReq f0qCounterIntTree x := by
    rintro x ⟨hbin, hrow, -⟩
    rw [hsrcA, f0qCounter_eval_source]
    have hrow0 := hrow f0qL0
    rw [f0qCounter_sum_int] at hrow0
    have h4 : 0 ≤ x f0qL0 f0qV4 :=
      (hbin f0qL0 f0qV4).elim (fun h ↦ by linarith) (fun h ↦ by linarith)
    linarith
  exact ⟨harb, hsymm, hnonneg, hdiag, hdefol, hassignA, hassignB,
    hsrcA, hsrcB, hcommA, hcommB, hminA⟩

end Counterexample

end Papers.arxiv_2101_03872
