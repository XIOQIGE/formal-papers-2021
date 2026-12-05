module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Generalized Integer Splines and Flow-Up Class Bases

Formalizes generalized integer splines on multigraphs `G : Graph α β` with edge weights
`A : β → ℕ`, the `3`-cycle example, flow-up classes `ℱ_i`, leading terms `L(F)`, minimal flow-up
elements, and the flow-up class basis theorem of Liu, Rose, Sangam, Suzuki, and Zhang (Section 1
and Section 3 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary
Graphs*, `arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.splineSubmodule`, `Papers.arxiv_2111_02471.splineSubmodule_def`,
  `Papers.arxiv_2111_02471.mem_splineSubmodule_iff`,
  `Papers.arxiv_2111_02471.splineSubmodule_congr_weights`,
  `Papers.arxiv_2111_02471.constSpline`, `Papers.arxiv_2111_02471.constSpline_apply`,
  `Papers.arxiv_2111_02471.onesSpline`, `Papers.arxiv_2111_02471.onesSpline_apply`,
  `Papers.arxiv_2111_02471.IsPosWeight`, `Papers.arxiv_2111_02471.isPosWeight_def`,
  `Papers.arxiv_2111_02471.isPosWeight_iff`, `Papers.arxiv_2111_02471.IsPosWeight.pos`:
  the `ℤ`-submodule of generalized integer splines on `(G, A)`, constant and all-ones splines,
  and positive edge-weight predicates.
* `Papers.arxiv_2111_02471.cycleThree`, `Papers.arxiv_2111_02471.cycleThree_simple`,
  `Papers.arxiv_2111_02471.cycleThree_connected`, `Papers.arxiv_2111_02471.cycleThreeWeight`,
  `Papers.arxiv_2111_02471.mem_splineSubmodule_cycleThree_iff`,
  `Papers.arxiv_2111_02471.cycleThree_nontrivial_spline_witness`: the `3`-cycle graph on `Fin 3`
  with arbitrary edge weights `(a, b, c)` and a concrete positive-weight non-constant spline witness
  for `(6, 10, 15)`.
* `Papers.arxiv_2111_02471.flowUpClass`, `Papers.arxiv_2111_02471.mem_flowUpClass_lt_iff`,
  `Papers.arxiv_2111_02471.mem_flowUpClass_le_iff`,
  `Papers.arxiv_2111_02471.flowUpClass_pairwise_disjoint`,
  `Papers.arxiv_2111_02471.exists_unique_mem_flowUpClass`: flow-up classes relative to a vertex
  ordering `v : Fin n ≃ V(G)` and their partition of `splineSubmodule G A`.
* `Papers.arxiv_2111_02471.leadingTerm`, `Papers.arxiv_2111_02471.leadingTerm_def`,
  `Papers.arxiv_2111_02471.leadingTerm_apply`, `Papers.arxiv_2111_02471.leadingTerm_add`,
  `Papers.arxiv_2111_02471.leadingTerm_sub`, `Papers.arxiv_2111_02471.leadingTerm_neg`,
  `Papers.arxiv_2111_02471.leadingTerm_smul`, `Papers.arxiv_2111_02471.leadingTerm_zero`:
  the leading term map and its `ℤ`-linearity.
* `Papers.arxiv_2111_02471.IsMinimalFlowUp`, `Papers.arxiv_2111_02471.isMinimalFlowUp_def`,
  `Papers.arxiv_2111_02471.isMinimalFlowUp_iff`,
  `Papers.arxiv_2111_02471.onesSpline_isMinimalFlowUp`,
  `Papers.arxiv_2111_02471.IsMinimalFlowUp.leadingTerm_eq`,
  `Papers.arxiv_2111_02471.IsMinimalFlowUp.leadingTerm_dvd`: minimal elements in flow-up classes,
  uniqueness of minimal leading terms, and divisibility of leading terms.
* `Papers.arxiv_2111_02471.flowUpBasisOfMinimal`,
  `Papers.arxiv_2111_02471.flowUpBasisOfMinimal_apply`,
  `Papers.arxiv_2111_02471.isMinimalFlowUp_of_flowUpBasis`,
  `Papers.arxiv_2111_02471.cycleThree_flowUpBasis_witness`: construction of a `ℤ`-module basis
  from minimal flow-up elements, the converse minimality property for flow-up bases, and an
  explicit flow-up basis witness on `cycleThree`.

## Source correspondence

Anchored strictly to the compiled text of `journal.tex`:

* Section 1 (`Preliminaries`, lines 147–175): Definition 1.1 (`splineSubmodule`,
  `IsPosWeight`), Example 1.2 and Figure `\label{figure3cycle}` (`cycleThree`,
  `cycleThreeWeight`, `mem_splineSubmodule_cycleThree_iff`,
  `cycleThree_nontrivial_spline_witness`).
* Section 3 (`The Spline Modules $S_G$ and $S_{G'}$`, lines 357–386): Definition 3.1
  (`flowUpClass`), Definition 3.2 (`leadingTerm`), Definition 3.3 (`IsMinimalFlowUp`,
  `onesSpline_isMinimalFlowUp`, `IsMinimalFlowUp.leadingTerm_eq`), and Theorem 3.4 (`\cite{liu}`:
  `flowUpBasisOfMinimal`, `isMinimalFlowUp_of_flowUpBasis`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph
open Graph

section Splines

variable {α β : Type*}

/-- The `ℤ`-submodule of generalized integer splines on a multigraph `G` with edge weights `A`,
consisting of vertex labelings `g : V(G) → ℤ` satisfying `g u ≡ g v [ZMOD (A e : ℤ)]` along
every link `e` joining `u` and `v`. -/
@[expose]
def splineSubmodule (G : Graph α β) (A : β → ℕ) : Submodule ℤ (V(G) → ℤ) where
  carrier := {g : V(G) → ℤ |
    ∀ ⦃e u v⦄ (h : G.IsLink e u v), g ⟨u, h.left_mem⟩ ≡ g ⟨v, h.right_mem⟩ [ZMOD (A e : ℤ)]}
  zero_mem' _ _ _ _ := Int.ModEq.rfl
  add_mem' hg₁ hg₂ := fun _ _ _ h ↦ (hg₁ h).add (hg₂ h)
  smul_mem' c _ hg := fun _ _ _ h ↦ (hg h).mul_left c

/-- Definitional carrier characterization of `splineSubmodule`. -/
theorem splineSubmodule_def (G : Graph α β) (A : β → ℕ) :
    (splineSubmodule G A : Set (V(G) → ℤ)) =
      {g : V(G) → ℤ |
        ∀ ⦃e u v⦄ (h : G.IsLink e u v), g ⟨u, h.left_mem⟩ ≡ g ⟨v, h.right_mem⟩ [ZMOD (A e : ℤ)]} :=
  rfl

/-- Membership characterization for `splineSubmodule`. -/
@[simp, grind =]
theorem mem_splineSubmodule_iff {G : Graph α β} {A : β → ℕ} {g : V(G) → ℤ} :
    g ∈ splineSubmodule G A ↔
      ∀ ⦃e u v⦄ (h : G.IsLink e u v), g ⟨u, h.left_mem⟩ ≡ g ⟨v, h.right_mem⟩ [ZMOD (A e : ℤ)] :=
  Iff.rfl

/-- Spline submodules depend only on the values of the weight function `A` on `E(G)`. -/
theorem splineSubmodule_congr_weights (G : Graph α β) {A₁ A₂ : β → ℕ}
    (hA : ∀ e ∈ E(G), A₁ e = A₂ e) :
    splineSubmodule G A₁ = splineSubmodule G A₂ := by
  ext g
  simp only [mem_splineSubmodule_iff]
  refine forall_congr' fun e ↦ forall_congr' fun u ↦ forall_congr' fun v ↦
    forall_congr' fun h ↦ ?_
  rw [hA e h.edge_mem]

/-- The constant spline assigning the integer `c` to every vertex of `G`. -/
@[expose]
def constSpline (G : Graph α β) (A : β → ℕ) (c : ℤ) : splineSubmodule G A :=
  ⟨fun _ ↦ c, fun _ _ _ _ ↦ Int.ModEq.rfl⟩

@[simp]
theorem constSpline_apply (G : Graph α β) (A : β → ℕ) (c : ℤ) (x : V(G)) :
    (constSpline G A c).1 x = c := rfl

/-- The all-ones spline assigning `1` to every vertex of `G`. -/
@[expose]
def onesSpline (G : Graph α β) (A : β → ℕ) : splineSubmodule G A :=
  constSpline G A 1

@[simp]
theorem onesSpline_apply (G : Graph α β) (A : β → ℕ) (x : V(G)) :
    (onesSpline G A).1 x = 1 := rfl

/-- Predicate asserting that every actual edge of `G` has strictly positive weight under `A`. -/
@[expose]
def IsPosWeight (G : Graph α β) (A : β → ℕ) : Prop :=
  ∀ e ∈ E(G), 0 < A e

/-- Definitional expansion of `IsPosWeight`. -/
theorem isPosWeight_def (G : Graph α β) (A : β → ℕ) :
    IsPosWeight G A = ∀ e ∈ E(G), 0 < A e := rfl

/-- Characterization of `IsPosWeight`. -/
@[simp, grind =]
theorem isPosWeight_iff (G : Graph α β) (A : β → ℕ) :
    IsPosWeight G A ↔ ∀ e ∈ E(G), 0 < A e := Iff.rfl

/-- Positivity of the weight of an actual edge under `IsPosWeight`. -/
theorem IsPosWeight.pos {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A)
    {e : β} (he : e ∈ E(G)) : 0 < A e :=
  hA e he

end Splines

section CycleThree

/-- The `3`-cycle multigraph on `Fin 3` with all three vertices `0, 1, 2` and edges `0 ↔ {0, 1}`,
`1 ↔ {1, 2}`, and `2 ↔ {2, 0}`. -/
@[expose]
def cycleThree : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
    (e = 2 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)))
  isLink_symm e _ := ⟨by
    intro u v h
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases h' with ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp_all
  edge_mem_iff_exists_isLink e := by
    fin_cases e <;> simp only [Set.mem_univ, true_iff]
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 2, by simp⟩
    · exact ⟨2, 0, by simp⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem vertexSet_cycleThree : V(cycleThree) = Set.univ := rfl

@[simp]
theorem edgeSet_cycleThree : E(cycleThree) = Set.univ := rfl

/-- Incidence characterization for `cycleThree`. -/
theorem cycleThree_isLink_iff (e u v : Fin 3) :
    cycleThree.IsLink e u v ↔
      (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) ∨
      (e = 2 ∧ ((u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))) := Iff.rfl

/-- The `3`-cycle graph `cycleThree` is simple. -/
theorem cycleThree_simple : cycleThree.Simple where
  not_isLoopAt e x h := by
    rw [← isLink_self_iff, cycleThree_isLink_iff] at h
    fin_cases x <;> simp_all
  eq_of_isLink e f x y he hf := by
    rw [cycleThree_isLink_iff] at he hf
    rcases he with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hf with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp_all

/-- The `3`-cycle graph `cycleThree` is connected. -/
theorem cycleThree_connected : cycleThree.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have h01 : cycleThree.IsLink 0 0 1 := by simp [cycleThree_isLink_iff]
  have h12 : cycleThree.IsLink 1 1 2 := by simp [cycleThree_isLink_iff]
  have h20 : cycleThree.IsLink 2 2 0 := by simp [cycleThree_isLink_iff]
  fin_cases x <;> fin_cases y
  · exact Reachable.refl (Set.mem_univ 0)
  · exact h01.reachable
  · exact h20.symm.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl (Set.mem_univ 1)
  · exact h12.reachable
  · exact h20.reachable
  · exact h12.symm.reachable
  · exact Reachable.refl (Set.mem_univ 2)

/-- Edge weight assignment `(a, b, c)` on `cycleThree`, assigning `a`, `b`, and `c` to
edges `0`, `1`, and `2`, respectively. -/
@[expose]
def cycleThreeWeight (a b c : ℕ) : Fin 3 → ℕ := ![a, b, c]

/-- Definitional expansion of `cycleThreeWeight`. -/
theorem cycleThreeWeight_def (a b c : ℕ) : cycleThreeWeight a b c = ![a, b, c] := rfl

@[simp]
theorem cycleThreeWeight_zero (a b c : ℕ) : cycleThreeWeight a b c 0 = a := rfl

@[simp]
theorem cycleThreeWeight_one (a b c : ℕ) : cycleThreeWeight a b c 1 = b := rfl

@[simp]
theorem cycleThreeWeight_two (a b c : ℕ) : cycleThreeWeight a b c 2 = c := rfl

/-- Characterization of splines on `cycleThree` with edge weights `(a, b, c)`. -/
theorem mem_splineSubmodule_cycleThree_iff (a b c : ℕ) (g : V(cycleThree) → ℤ) :
    g ∈ splineSubmodule cycleThree (cycleThreeWeight a b c) ↔
      g ⟨0, trivial⟩ ≡ g ⟨1, trivial⟩ [ZMOD (a : ℤ)] ∧
      g ⟨1, trivial⟩ ≡ g ⟨2, trivial⟩ [ZMOD (b : ℤ)] ∧
      g ⟨2, trivial⟩ ≡ g ⟨0, trivial⟩ [ZMOD (c : ℤ)] := by
  rw [mem_splineSubmodule_iff]
  have h01 : cycleThree.IsLink 0 0 1 := by simp [cycleThree_isLink_iff]
  have h12 : cycleThree.IsLink 1 1 2 := by simp [cycleThree_isLink_iff]
  have h20 : cycleThree.IsLink 2 2 0 := by simp [cycleThree_isLink_iff]
  refine ⟨fun hg ↦ ⟨hg h01, hg h12, hg h20⟩, fun ⟨hg01, hg12, hg20⟩ e u v h ↦ ?_⟩
  rw [cycleThree_isLink_iff] at h
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hg01
  · exact hg01.symm
  · exact hg12
  · exact hg12.symm
  · exact hg20
  · exact hg20.symm

/-- Concrete positive-weight non-constant spline witness on `cycleThree` with edge weights
`6, 10, 15` and vertex values `(0, 30, 60)`. -/
theorem cycleThree_nontrivial_spline_witness :
    let A := cycleThreeWeight 6 10 15
    let g : V(cycleThree) → ℤ := fun x ↦ (![0, 30, 60] : Fin 3 → ℤ) x.1
    IsPosWeight cycleThree A ∧
      g ∈ splineSubmodule cycleThree A ∧
      ∀ c : ℤ, g ≠ (constSpline cycleThree A c).1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    fin_cases e <;> decide
  · rw [mem_splineSubmodule_cycleThree_iff]
    decide
  · intro c hc
    have h0 := congrFun hc ⟨0, trivial⟩
    have h1 := congrFun hc ⟨1, trivial⟩
    simp only [constSpline_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega

end CycleThree

section FlowUp

variable {α β : Type*}

/-- The `i`-th flow-up class of splines on `(G, A)` with respect to a vertex ordering
`v : Fin n ≃ V(G)`: for `i < n`, the splines vanishing at `v 0, …, v (i - 1)` and nonzero at
`v i`; for `i ≥ n`, the singleton `{0}`. -/
@[expose]
def flowUpClass (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (i : ℕ) :
    Set (splineSubmodule G A) :=
  if hi : i < n then
    {F | (∀ j : Fin n, (j : ℕ) < i → F.1 (v j) = 0) ∧ F.1 (v ⟨i, hi⟩) ≠ 0}
  else {0}

/-- Membership in `flowUpClass` for `i < n`. -/
theorem mem_flowUpClass_lt_iff {G : Graph α β} {A : β → ℕ} {n : ℕ} {v : Fin n ≃ V(G)}
    {i : ℕ} (hi : i < n) {F : splineSubmodule G A} :
    F ∈ flowUpClass G A v i ↔
      (∀ j : Fin n, (j : ℕ) < i → F.1 (v j) = 0) ∧ F.1 (v ⟨i, hi⟩) ≠ 0 := by
  simp [flowUpClass, hi]

/-- Membership in `flowUpClass` for `n ≤ i`. -/
theorem mem_flowUpClass_le_iff {G : Graph α β} {A : β → ℕ} {n : ℕ} {v : Fin n ≃ V(G)}
    {i : ℕ} (hi : n ≤ i) {F : splineSubmodule G A} :
    F ∈ flowUpClass G A v i ↔ F = 0 := by
  simp [flowUpClass, hi.not_gt]

private theorem mem_flowUpClass_fin_iff {G : Graph α β} {A : β → ℕ} {n : ℕ} {v : Fin n ≃ V(G)}
    {i : Fin n} {F : splineSubmodule G A} :
    F ∈ flowUpClass G A v (i : ℕ) ↔
      (∀ j : Fin n, (j : ℕ) < i → F.1 (v j) = 0) ∧ F.1 (v i) ≠ 0 := by
  simpa using mem_flowUpClass_lt_iff (G := G) (A := A) (v := v) i.isLt (F := F)

/-- Distinct flow-up classes indexed by `i ≤ n` are pairwise disjoint. -/
theorem flowUpClass_pairwise_disjoint (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) :
    (Set.Iic n).PairwiseDisjoint (flowUpClass G A v) := by
  intro i hi j hj hij
  wlog hij_lt : i < j generalizing i j
  · exact (this hj hi hij.symm ((lt_or_gt_of_ne hij).resolve_left hij_lt)).symm
  have hi_lt : i < n := lt_of_lt_of_le hij_lt hj
  refine Set.disjoint_left.mpr fun F hFi hFj ↦ ?_
  have hF_ne : F.1 (v ⟨i, hi_lt⟩) ≠ 0 := ((mem_flowUpClass_lt_iff hi_lt).mp hFi).2
  by_cases hj_lt : j < n
  · exact hF_ne (((mem_flowUpClass_lt_iff hj_lt).mp hFj).1 ⟨i, hi_lt⟩ hij_lt)
  · have hF0 : F = 0 := (mem_flowUpClass_le_iff (Nat.le_of_not_lt hj_lt)).mp hFj
    simp [hF0] at hF_ne

/-- Every spline in `splineSubmodule G A` lies in a unique flow-up class `flowUpClass G A v i`
with `i ≤ n`. -/
theorem exists_unique_mem_flowUpClass (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (F : splineSubmodule G A) :
    ∃! i : ℕ, i ≤ n ∧ F ∈ flowUpClass G A v i := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ F.1 (v j) ≠ 0
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
    have hj₀_ne : F.1 (v j₀) ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hF_in : F ∈ flowUpClass G A v j₀.1 := by
      rw [mem_flowUpClass_fin_iff]
      refine ⟨fun j hj ↦ ?_, hj₀_ne⟩
      by_contra hne
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hle : j₀ ≤ j := Finset.min'_le S j hj_mem
      exact absurd hle (not_le_of_gt hj)
    refine ⟨j₀.1, ⟨j₀.isLt.le, hF_in⟩, fun k ⟨hk_le, hk_mem⟩ ↦ ?_⟩
    by_contra hk_ne
    exact Set.disjoint_left.mp
      ((flowUpClass_pairwise_disjoint G A v)
        (Set.mem_Iic.mpr hk_le) (Set.mem_Iic.mpr j₀.isLt.le) hk_ne)
      hk_mem hF_in
  · have hzero : ∀ j : Fin n, F.1 (v j) = 0 := by
      intro j
      by_contra hne
      exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
    have hF0 : F = 0 := by
      ext x
      have hx := hzero (v.symm x)
      simpa using hx
    have hF_in : F ∈ flowUpClass G A v n := (mem_flowUpClass_le_iff le_rfl).mpr hF0
    refine ⟨n, ⟨le_rfl, hF_in⟩, fun k ⟨hk_le, hk_mem⟩ ↦ ?_⟩
    by_contra hk_ne
    exact Set.disjoint_left.mp
      ((flowUpClass_pairwise_disjoint G A v)
        (Set.mem_Iic.mpr hk_le) (Set.mem_Iic.mpr le_rfl) hk_ne)
      hk_mem hF_in

/-- The leading term of a spline `F` at index `i : Fin n` with respect to a vertex ordering
`v : Fin n ≃ V(G)`, defined as `F.1 (v i)`. -/
@[expose]
def leadingTerm {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (F : splineSubmodule G A) : ℤ :=
  F.1 (v i)

/-- Definitional expansion of `leadingTerm`. -/
theorem leadingTerm_def {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n) :
    leadingTerm (G := G) (A := A) v i = fun F ↦ F.1 (v i) := rfl

@[simp, grind =]
theorem leadingTerm_apply {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (F : splineSubmodule G A) :
    leadingTerm v i F = F.1 (v i) := rfl

/-- Additivity of `leadingTerm`. -/
theorem leadingTerm_add {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (F H : splineSubmodule G A) :
    leadingTerm v i (F + H) = leadingTerm v i F + leadingTerm v i H := by simp

/-- Compatibility of `leadingTerm` with subtraction. -/
theorem leadingTerm_sub {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (F H : splineSubmodule G A) :
    leadingTerm v i (F - H) = leadingTerm v i F - leadingTerm v i H := by simp

/-- Compatibility of `leadingTerm` with negation. -/
theorem leadingTerm_neg {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (F : splineSubmodule G A) :
    leadingTerm v i (-F) = -leadingTerm v i F := by simp

/-- Scalar compatibility of `leadingTerm`. -/
theorem leadingTerm_smul {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (c : ℤ) (F : splineSubmodule G A) :
    leadingTerm v i (c • F) = c * leadingTerm v i F := by simp

/-- `leadingTerm` vanishes on the zero spline. -/
theorem leadingTerm_zero {G : Graph α β} {A : β → ℕ} {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n) :
    leadingTerm v i (0 : splineSubmodule G A) = 0 := by simp

/-- A spline `B` is a minimal element of the `i`-th flow-up class when `B ∈ ℱ_i`,
`0 < leadingTerm v i B`, and `leadingTerm v i B ≤ |leadingTerm v i F|` for all `F ∈ ℱ_i`. -/
@[expose]
def IsMinimalFlowUp (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (B : splineSubmodule G A) : Prop :=
  B ∈ flowUpClass G A v i ∧ 0 < leadingTerm v i B ∧
    ∀ F ∈ flowUpClass G A v i, leadingTerm v i B ≤ |leadingTerm v i F|

/-- Definitional expansion of `IsMinimalFlowUp`. -/
theorem isMinimalFlowUp_def (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (B : splineSubmodule G A) :
    IsMinimalFlowUp G A v i B =
      (B ∈ flowUpClass G A v i ∧ 0 < leadingTerm v i B ∧
        ∀ F ∈ flowUpClass G A v i, leadingTerm v i B ≤ |leadingTerm v i F|) := rfl

@[simp, grind =]
theorem isMinimalFlowUp_iff (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (i : Fin n)
    (B : splineSubmodule G A) :
    IsMinimalFlowUp G A v i B ↔
      B ∈ flowUpClass G A v i ∧ 0 < leadingTerm v i B ∧
        ∀ F ∈ flowUpClass G A v i, leadingTerm v i B ≤ |leadingTerm v i F| := Iff.rfl

/-- On any graph with at least one vertex, the all-ones spline is minimal in the `0`-th flow-up
class. -/
theorem onesSpline_isMinimalFlowUp (G : Graph α β) (A : β → ℕ) {n : ℕ} (hn : 0 < n)
    (v : Fin n ≃ V(G)) :
    IsMinimalFlowUp G A v ⟨0, hn⟩ (onesSpline G A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_flowUpClass_fin_iff]
    refine ⟨fun j hj ↦ by simp at hj, ?_⟩
    simp
  · simp
  · intro F hF
    rw [mem_flowUpClass_fin_iff] at hF
    simp only [leadingTerm_apply, onesSpline_apply]
    exact Int.one_le_abs hF.2

/-- Any two minimal elements of the `i`-th flow-up class have the same leading term. -/
theorem IsMinimalFlowUp.leadingTerm_eq {G : Graph α β} {A : β → ℕ} {n : ℕ} {v : Fin n ≃ V(G)}
    {i : Fin n} {B₁ B₂ : splineSubmodule G A}
    (hB₁ : IsMinimalFlowUp G A v i B₁) (hB₂ : IsMinimalFlowUp G A v i B₂) :
    leadingTerm v i B₁ = leadingTerm v i B₂ := by
  have h1 := hB₁.2.2 B₂ hB₂.1
  rw [abs_of_pos hB₂.2.1] at h1
  have h2 := hB₂.2.2 B₁ hB₁.1
  rw [abs_of_pos hB₁.2.1] at h2
  exact le_antisymm h1 h2

/-- If `B` is minimal in the `i`-th flow-up class and `F` is a spline vanishing on all vertices
preceding `v i`, then `leadingTerm v i B` divides `leadingTerm v i F`. -/
theorem IsMinimalFlowUp.leadingTerm_dvd {G : Graph α β} {A : β → ℕ} {n : ℕ} {v : Fin n ≃ V(G)}
    {i : Fin n} {B : splineSubmodule G A} (hB : IsMinimalFlowUp G A v i B)
    {F : splineSubmodule G A} (hF : ∀ j : Fin n, (j : ℕ) < i → F.1 (v j) = 0) :
    leadingTerm v i B ∣ leadingTerm v i F := by
  set b := leadingTerm v i B
  set f := leadingTerm v i F
  have hb_pos : 0 < b := hB.2.1
  have hr_nonneg : 0 ≤ f % b := Int.emod_nonneg f hb_pos.ne'
  by_contra hdvd
  have hr_ne : f % b ≠ 0 := fun h ↦ hdvd (Int.dvd_of_emod_eq_zero h)
  let H : splineSubmodule G A := F - (f / b) • B
  have hHB := mem_flowUpClass_fin_iff.mp hB.1
  have hH_val : H.1 (v i) = f % b := by
    simp only [H, AddSubgroupClass.coe_sub, Pi.sub_apply, SetLike.val_smul, Pi.smul_apply,
      Int.zsmul_eq_mul]
    have hdiv : f / b * b + f % b = f := Int.ediv_mul_add_emod f b
    change f - f / b * b = f % b
    exact sub_eq_iff_eq_add'.mpr hdiv.symm
  have hH_mem : H ∈ flowUpClass G A v (i : ℕ) := by
    rw [mem_flowUpClass_fin_iff]
    refine ⟨fun j hj ↦ ?_, hH_val ▸ hr_ne⟩
    simp [H, hF j hj, hHB.1 j hj]
  have hle : b ≤ f % b := by
    have hmin := hB.2.2 H hH_mem
    have hH_lead : leadingTerm v i H = f % b := by
      rw [leadingTerm_apply, hH_val]
    have hB_lead : leadingTerm v i B = b := rfl
    rwa [hH_lead, hB_lead, abs_of_nonneg hr_nonneg] at hmin
  have hr_lt : f % b < b := Int.emod_lt_of_pos f hb_pos
  omega

end FlowUp

section Basis

variable {α β : Type*}

private lemma triangular_combo_zero_lt {G : Graph α β} {A : β → ℕ} {n : ℕ}
    {v : Fin n ≃ V(G)} {B : Fin n → splineSubmodule G A}
    (hB : ∀ i : Fin n, B i ∈ flowUpClass G A v (i : ℕ))
    {c : Fin n → ℤ} {k : ℕ}
    (hsum : ∀ j : Fin n, (j : ℕ) < k → (∑ m : Fin n, c m • B m).1 (v j) = 0) :
    ∀ j : Fin n, (j : ℕ) < k → c j = 0 := by
  intro j hjk
  induction hj_val : (j : ℕ) using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    subst m
    have hsum_j := hsum j hjk
    have hBj := (mem_flowUpClass_fin_iff.mp (hB j)).2
    have hsum_eval : (∑ i : Fin n, c i • B i).1 (v j) = c j * (B j).1 (v j) := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, Int.zsmul_eq_mul]
      refine Finset.sum_eq_single j (fun i _ hij ↦ ?_)
        (fun hj_not ↦ absurd (Finset.mem_univ j) hj_not)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hci : c i = 0 := ih i.1 hlt i (hlt.trans hjk) rfl
        simp [hci]
      · have hBi : (B i).1 (v j) = 0 := (mem_flowUpClass_fin_iff.mp (hB i)).1 j hgt
        simp [hBi]
    rw [hsum_eval] at hsum_j
    exact (mul_eq_zero.mp hsum_j).resolve_right hBj

private lemma linearIndependent_of_flowUpClass {G : Graph α β} {A : β → ℕ} {n : ℕ}
    {v : Fin n ≃ V(G)} {B : Fin n → splineSubmodule G A}
    (hB : ∀ i : Fin n, B i ∈ flowUpClass G A v (i : ℕ)) :
    LinearIndependent ℤ B :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦
    triangular_combo_zero_lt hB (fun j _ ↦ by simp [hc]) i i.isLt

private lemma mem_span_of_minimalFlowUp_aux {G : Graph α β} {A : β → ℕ} {n : ℕ}
    {v : Fin n ≃ V(G)} {B : Fin n → splineSubmodule G A}
    (hB : ∀ i : Fin n, IsMinimalFlowUp G A v i (B i)) :
    ∀ d k : ℕ, k + d = n → ∀ F : splineSubmodule G A,
      (∀ j : Fin n, (j : ℕ) < k → F.1 (v j) = 0) →
      F ∈ Submodule.span ℤ (Set.range B) := by
  intro d
  induction d with
  | zero =>
    intro k hk F hF
    have hF0 : F = 0 := by
      ext x
      have hx := hF (v.symm x) (by simpa [← hk] using (v.symm x).isLt)
      simpa using hx
    simp [hF0]
  | succ d ih =>
    intro k hk F hF
    let i : Fin n := ⟨k, by omega⟩
    obtain ⟨c, hc⟩ := (hB i).leadingTerm_dvd hF
    let F' : splineSubmodule G A := F - c • B i
    have hBi_zero := (mem_flowUpClass_fin_iff.mp (hB i).1).1
    have hF' : ∀ j : Fin n, (j : ℕ) < k + 1 → F'.1 (v j) = 0 := by
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
      · simp [F', hF j hj_lt, hBi_zero j hj_lt]
      · have hj_i : j = i := Fin.ext hj_eq
        subst hj_i
        simp only [F', AddSubgroupClass.coe_sub, Pi.sub_apply, SetLike.val_smul, Pi.smul_apply,
          Int.zsmul_eq_mul]
        have hL_F : F.1 (v i) = leadingTerm v i F := rfl
        have hL_B : (B i).1 (v i) = leadingTerm v i (B i) := rfl
        rw [hL_F, hL_B, hc, mul_comm (leadingTerm v i (B i)) c, sub_self]
    have hF'_mem := ih (k + 1) (by omega) F' hF'
    have hBi_mem : c • B i ∈ Submodule.span ℤ (Set.range B) :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
    have hadd : F' + c • B i = F := sub_add_cancel F (c • B i)
    rw [← hadd]
    exact Submodule.add_mem _ hF'_mem hBi_mem

/-- Given a vertex ordering `v : Fin n ≃ V(G)` and a family `B : Fin n → splineSubmodule G A`
consisting of one minimal element from each flow-up class, `B` forms a `ℤ`-module basis for
`splineSubmodule G A`. -/
noncomputable def flowUpBasisOfMinimal (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (B : Fin n → splineSubmodule G A)
    (hB : ∀ i : Fin n, IsMinimalFlowUp G A v i (B i)) :
    Module.Basis (Fin n) ℤ (splineSubmodule G A) :=
  Module.Basis.mk (linearIndependent_of_flowUpClass fun i ↦ (hB i).1)
    fun F _ ↦ mem_span_of_minimalFlowUp_aux hB n 0 (zero_add n) F fun j hj ↦ by simp at hj

@[simp]
theorem flowUpBasisOfMinimal_apply (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (B : Fin n → splineSubmodule G A)
    (hB : ∀ i : Fin n, IsMinimalFlowUp G A v i (B i)) (i : Fin n) :
    flowUpBasisOfMinimal G A v B hB i = B i := by
  rw [flowUpBasisOfMinimal]
  exact Module.Basis.mk_apply _ _ i

/-- Every `ℤ`-module basis of `splineSubmodule G A` consisting of elements `b i ∈ ℱ_i` with
positive leading terms consists of minimal elements of the respective flow-up classes. -/
theorem isMinimalFlowUp_of_flowUpBasis (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (b : Module.Basis (Fin n) ℤ (splineSubmodule G A))
    (hb : ∀ i : Fin n, b i ∈ flowUpClass G A v i ∧ 0 < leadingTerm v i (b i)) :
    ∀ i : Fin n, IsMinimalFlowUp G A v i (b i) := by
  intro i
  refine ⟨(hb i).1, (hb i).2, fun F hF ↦ ?_⟩
  have hF_mem := mem_flowUpClass_fin_iff.mp hF
  have hrepr : ∑ m : Fin n, b.repr F m • b m = F := b.sum_repr F
  have hsum_zero : ∀ j : Fin n, (j : ℕ) < i → (∑ m : Fin n, b.repr F m • b m).1 (v j) = 0 :=
    fun j hj ↦ by rw [hrepr]; exact hF_mem.1 j hj
  have hzero : ∀ j : Fin n, (j : ℕ) < i → b.repr F j = 0 :=
    triangular_combo_zero_lt (fun m ↦ (hb m).1) hsum_zero
  have hlead : leadingTerm v i F = b.repr F i * leadingTerm v i (b i) := by
    change F.1 (v i) = b.repr F i * (b i).1 (v i)
    nth_rw 1 [← hrepr]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, Int.zsmul_eq_mul]
    refine Finset.sum_eq_single i (fun m _ hmi ↦ ?_)
      (fun hi_not ↦ absurd (Finset.mem_univ i) hi_not)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmi) with hlt | hgt
    · simp [hzero m hlt]
    · simp [(mem_flowUpClass_fin_iff.mp (hb m).1).1 i hgt]
  have hF_ne : leadingTerm v i F ≠ 0 := hF_mem.2
  have hc_ne : b.repr F i ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlead
    exact hF_ne hlead
  have hc_abs : 1 ≤ |b.repr F i| := Int.one_le_abs hc_ne
  have hpos : 0 < leadingTerm v i (b i) := (hb i).2
  have hmul : |b.repr F i * leadingTerm v i (b i)| =
      |b.repr F i| * |leadingTerm v i (b i)| := by
    simp [Int.abs_eq_natAbs, Int.natAbs_mul]
  calc
    leadingTerm v i (b i) = 1 * leadingTerm v i (b i) := (one_mul _).symm
    _ ≤ |b.repr F i| * leadingTerm v i (b i) :=
      Int.mul_le_mul_of_nonneg_right hc_abs hpos.le
    _ = |b.repr F i| * |leadingTerm v i (b i)| := by rw [abs_of_pos hpos]
    _ = |b.repr F i * leadingTerm v i (b i)| := hmul.symm
    _ = |leadingTerm v i F| := by rw [hlead]

private def cycleThreeOrdering : Fin 3 ≃ V(cycleThree) :=
  (Equiv.Set.univ (Fin 3)).symm

private def cycleThreeBasisVecs :
    Fin 3 → splineSubmodule cycleThree (cycleThreeWeight 6 10 15)
  | 0 => onesSpline cycleThree (cycleThreeWeight 6 10 15)
  | 1 => ⟨fun x ↦ (![0, 30, 60] : Fin 3 → ℤ) x.1,
    (mem_splineSubmodule_cycleThree_iff 6 10 15 _).mpr (by decide)⟩
  | 2 => ⟨fun x ↦ (![0, 0, 30] : Fin 3 → ℤ) x.1,
    (mem_splineSubmodule_cycleThree_iff 6 10 15 _).mpr (by decide)⟩

private lemma thirty_le_abs_of_eq_thirty_mul {x q : ℤ} (hx : x = 30 * q) (hne : x ≠ 0) :
    30 ≤ |x| := by
  subst hx
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rw [abs_of_neg (by omega)]
    omega
  · simp at hne
  · rw [abs_of_pos (by omega)]
    omega

/-- Explicit non-vacuous minimal flow-up basis on `cycleThree` with edge weights
`(6, 10, 15)` given by `(1, 1, 1)`, `(0, 30, 60)`, and `(0, 0, 30)`. -/
theorem cycleThree_flowUpBasis_witness :
    ∃ (b : Module.Basis (Fin 3) ℤ (splineSubmodule cycleThree (cycleThreeWeight 6 10 15))),
      (∀ i : Fin 3, IsMinimalFlowUp cycleThree (cycleThreeWeight 6 10 15)
        (Equiv.Set.univ (Fin 3)).symm i (b i)) ∧
      (b 0).1 ⟨0, trivial⟩ = 1 ∧
      (b 1).1 ⟨1, trivial⟩ = 30 ∧
      (b 2).1 ⟨2, trivial⟩ = 30 := by
  let v := cycleThreeOrdering
  let B := cycleThreeBasisVecs
  have hmin : ∀ i : Fin 3,
      IsMinimalFlowUp cycleThree (cycleThreeWeight 6 10 15) v i (B i) := by
    intro i
    match i with
    | 0 =>
      exact onesSpline_isMinimalFlowUp cycleThree (cycleThreeWeight 6 10 15) (by decide) v
    | 1 =>
      refine ⟨(mem_flowUpClass_fin_iff).mpr ⟨fun j hj ↦ ?_, ?_⟩, ?_, fun F hF ↦ ?_⟩
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        rfl
      · decide
      · decide
      · obtain ⟨hF0, hF1⟩ := mem_flowUpClass_fin_iff.mp hF
        have hmod := (mem_splineSubmodule_cycleThree_iff 6 10 15 F.1).mp F.2
        have hz0 : F.1 ⟨0, trivial⟩ = 0 := hF0 0 (by decide)
        rw [hz0] at hmod
        obtain ⟨k, hk⟩ := hmod.1.dvd
        obtain ⟨t, ht⟩ := hmod.2.1.dvd
        obtain ⟨m, hm⟩ := hmod.2.2.dvd
        have hF1_eq : leadingTerm v 1 F = F.1 ⟨1, trivial⟩ := rfl
        have hlead_eq : leadingTerm v 1 (B 1) = 30 := rfl
        rw [hF1_eq, hlead_eq]
        have hdvd30 : F.1 ⟨1, trivial⟩ = 30 * (3 * (-m) - 2 * t - k) := by omega
        exact thirty_le_abs_of_eq_thirty_mul hdvd30 hF1
    | 2 =>
      refine ⟨(mem_flowUpClass_fin_iff).mpr ⟨fun j hj ↦ ?_, ?_⟩, ?_, fun F hF ↦ ?_⟩
      · have hj_cases : j = 0 ∨ j = 1 := by
          fin_cases j <;> simp at hj ⊢
        rcases hj_cases with rfl | rfl <;> rfl
      · decide
      · decide
      · obtain ⟨hF0, hF2⟩ := mem_flowUpClass_fin_iff.mp hF
        have hmod := (mem_splineSubmodule_cycleThree_iff 6 10 15 F.1).mp F.2
        have hz0 : F.1 ⟨0, trivial⟩ = 0 := hF0 0 (by decide)
        have hz1 : F.1 ⟨1, trivial⟩ = 0 := hF0 1 (by decide)
        rw [hz0, hz1] at hmod
        obtain ⟨a, ha⟩ := hmod.2.1.dvd
        obtain ⟨b, hb⟩ := hmod.2.2.dvd
        have hF2_eq : leadingTerm v 2 F = F.1 ⟨2, trivial⟩ := rfl
        have hlead_eq : leadingTerm v 2 (B 2) = 30 := rfl
        rw [hF2_eq, hlead_eq]
        have hdvd30 : F.1 ⟨2, trivial⟩ = 30 * (a + b) := by omega
        exact thirty_le_abs_of_eq_thirty_mul hdvd30 hF2
  refine ⟨flowUpBasisOfMinimal cycleThree (cycleThreeWeight 6 10 15) v B hmin,
    fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [flowUpBasisOfMinimal_apply]
    exact hmin i
  · rw [flowUpBasisOfMinimal_apply]; rfl
  · rw [flowUpBasisOfMinimal_apply]; rfl
  · rw [flowUpBasisOfMinimal_apply]; rfl

end Basis

end Papers.arxiv_2111_02471

end
