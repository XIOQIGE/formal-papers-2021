module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Foundations, Extremal Graph Family, and General Comparison Properties (`arXiv:2105.01120v1`)

Foundational constructions, the maximum-degree-`2` extremal graph family $\mathsf{U}_n$, the
illustrative path example $\mathsf{P}_4$, deletion–contraction recurrences, general comparison
propositions for `SimpleGraph.avgColorCount`, complete-graph addition identities, and the cycle
partition recurrence from Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, and
Pierre Hauweele, *Upper bounds on the average number of colors in the non-equivalent colorings of
a graph* (`arXiv:2105.01120v1`).

## Main declarations

- **Replicated disjoint union (`replicateGraph`)**:
  `replicateGraph`, `replicateGraph_def`, `replicateGraph_adj`,
  `instDecidableRelReplicateGraphAdj`, `replicateGraphIsoDisjointUnion`,
  `replicateGraph_zero_isEmpty`, `replicateGraphOneIso`, `replicateGraphSuccIso`,
  `replicateGraphTwoIso`, `replicateGraphThreeIso`, `replicateGraphAddIso`,
  `replicateGraphCongr`, `cycleGraphThreeIsoTop`, `maxDegree_replicateGraph`, `maxDegree_sum`.
- **Extremal $\Delta = 2$ family (`deltaTwoExtremalGraph`, $\mathsf{U}_n$)**:
  `deltaTwoTriCount`, `deltaTwoTriCount_def`, `deltaTwoExtremalGraph`,
  `deltaTwoExtremalGraph_def`, `deltaTwoExtremalGraph_adj`,
  `deltaTwoExtremalGraph_of_lt_three`, `deltaTwoExtremalGraph_iso_mod_zero`,
  `deltaTwoExtremalGraph_iso_four_or_seven`, `deltaTwoExtremalGraph_iso_mod_one`,
  `deltaTwoExtremalGraph_iso_mod_two`, `maxDegree_deltaTwoExtremalGraph`.
- **Section 2 illustrative example and Section 3 general properties**:
  `pathGraph_four_invariants`, `colorPartitionCount_delete_edge`, `colorPartitionCount_add_edge`,
  `graphicalBell_and_twoBell_delete_edge`, `graphicalBell_and_twoBell_add_edge`,
  `avgColorCount_deleteEdges_lt_of_isSimplicial`, `avgColorCount_sum_lt_of_cross_mul`,
  `avgColorCount_lt_of_linear_comb`, `avgColorCount_sum_pathGraph_lt_cycleGraph`,
  `avgColorCount_sum_pathGraph_lt_cycleGraph_of_nonempty_or_ne_four`.
- **Complete-graph addition formula**: `colorPartitionCount_sum_top_eq_sum` and `basic_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 2 (``, ``, lines 237–243): `pathGraph_four_invariants`.
- Section 3 (``, ``, ``, ``,
  lines 249–267): `colorPartitionCount_delete_edge`, `colorPartitionCount_add_edge`,
  `graphicalBell_and_twoBell_delete_edge`, `graphicalBell_and_twoBell_add_edge`.
- Section 3 (``, lines 272–275):
  `avgColorCount_deleteEdges_lt_of_isSimplicial`.
- Section 3 (``, lines 277–279):
  `avgColorCount_sum_lt_of_cross_mul`.
- Section 3 (``, lines 283–290):
  `avgColorCount_lt_of_linear_comb`.
- Section 3 (``, lines 293–295): `avgColorCount_sum_pathGraph_lt_cycleGraph` and
  `avgColorCount_sum_pathGraph_lt_cycleGraph_of_nonempty_or_ne_four`.
- Section 4 (`\eqref{eq_addingKr}`, line 721, and lines 918–927):
  `colorPartitionCount_sum_top_eq_sum` and `deltaTwoExtremalGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph
open scoped Nat

section ReplicateGraph

variable {W W₁ W₂ : Type*}

/-- The `m`-fold replicated disjoint union `m H` on `Fin m × W`: two vertices are adjacent iff
they lie in the same copy `i : Fin m` and their `W`-coordinates are adjacent in `H`. -/
def replicateGraph (m : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin m × W) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, H.adj_symm h.2⟩
  loopless := ⟨fun x h ↦ H.loopless.irrefl x.2 h.2⟩

/-- Definitional expansion of `replicateGraph` adjacency. -/
theorem replicateGraph_def (m : ℕ) (H : SimpleGraph W) :
    (replicateGraph m H).Adj = fun x y ↦ x.1 = y.1 ∧ H.Adj x.2 y.2 := by rfl

/-- Characterization of adjacency in `replicateGraph`. -/
@[simp, grind =]
theorem replicateGraph_adj (m : ℕ) (H : SimpleGraph W) (x y : Fin m × W) :
    (replicateGraph m H).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by rfl

/-- Decidable adjacency for `replicateGraph`. -/
instance instDecidableRelReplicateGraphAdj (m : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel (replicateGraph m H).Adj :=
  fun x y ↦ decidable_of_iff (x.1 = y.1 ∧ H.Adj x.2 y.2) (replicateGraph_adj m H x y).symm

/-- `replicateGraph m H` is isomorphic to `SimpleGraph.disjointUnion (fun _ : Fin m ↦ H)`. -/
def replicateGraphIsoDisjointUnion (m : ℕ) (H : SimpleGraph W) :
    replicateGraph m H ≃g SimpleGraph.disjointUnion (fun _ : Fin m ↦ H) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    rw [SimpleGraph.disjointUnion_adj, replicateGraph_adj]
    exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact ⟨rfl, hadj⟩,
      fun ⟨h, hadj⟩ ↦ ⟨h, by cases h; exact hadj⟩⟩

@[simp]
theorem replicateGraphIsoDisjointUnion_apply (m : ℕ) (H : SimpleGraph W) (x : Fin m × W) :
    replicateGraphIsoDisjointUnion m H x = ⟨x.1, x.2⟩ := by rfl

@[simp]
theorem replicateGraphIsoDisjointUnion_symm_apply (m : ℕ) (H : SimpleGraph W)
    (x : Σ _ : Fin m, W) :
    (replicateGraphIsoDisjointUnion m H).symm x = (x.1, x.2) := by rfl

/-- `replicateGraph 0 H` has an empty vertex type `Fin 0 × W`. -/
theorem replicateGraph_zero_isEmpty (W : Type*) : IsEmpty (Fin 0 × W) := inferInstance

/-- A single copy `replicateGraph 1 H` is isomorphic to `H`. -/
def replicateGraphOneIso (H : SimpleGraph W) : replicateGraph 1 H ≃g H where
  toFun x := x.2
  invFun w := (0, w)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ ⟨Subsingleton.elim _ _, h⟩, fun h ↦ h.2⟩

@[simp]
theorem replicateGraphOneIso_apply (H : SimpleGraph W) (x : Fin 1 × W) :
    replicateGraphOneIso H x = x.2 := by rfl

@[simp]
theorem replicateGraphOneIso_symm_apply (H : SimpleGraph W) (w : W) :
    (replicateGraphOneIso H).symm w = (0, w) := by rfl

/-- Splitting off the last copy gives `replicateGraph (m + 1) H ≃g replicateGraph m H ⊕g H`. -/
def replicateGraphSuccIso (m : ℕ) (H : SimpleGraph W) :
    replicateGraph (m + 1) H ≃g replicateGraph m H ⊕g H where
  toEquiv :=
    { toFun := fun x ↦ if h : x.1.val < m then Sum.inl (⟨x.1.val, h⟩, x.2) else Sum.inr x.2
      invFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun w ↦ (Fin.last m, w))
      left_inv := fun ⟨i, _⟩ ↦ by
        by_cases hi : i.val < m
        · simp [hi]
        · have him : i.val = m := by have := i.isLt; omega
          simp [Fin.ext_iff, him]
      right_inv := fun
        | .inl ⟨j, _⟩ => by simp [Fin.val_castSucc, j.isLt]
        | .inr _ => by simp }
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Equiv.coe_fn_mk]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, ↓reduceDIte, hj, sum_adj_inl, replicateGraph_adj, Fin.ext_iff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [hi, hj, hij]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hi, hj, hij]
    · have him : i.val = m := by have := i.isLt; omega
      have hjm : j.val = m := by have := j.isLt; omega
      have hij : i = j := Fin.ext (him.trans hjm.symm); simp [hj, hij]

@[simp]
theorem replicateGraphSuccIso_apply_castSucc (m : ℕ) (H : SimpleGraph W) (i : Fin m) (w : W) :
    replicateGraphSuccIso m H (i.castSucc, w) = Sum.inl (i, w) := by
  simp [replicateGraphSuccIso, Fin.val_castSucc, i.isLt]

@[simp]
theorem replicateGraphSuccIso_apply_last (m : ℕ) (H : SimpleGraph W) (w : W) :
    replicateGraphSuccIso m H (Fin.last m, w) = Sum.inr w := by simp [replicateGraphSuccIso]

@[simp]
theorem replicateGraphSuccIso_symm_inl (m : ℕ) (H : SimpleGraph W) (p : Fin m × W) :
    (replicateGraphSuccIso m H).symm (Sum.inl p) = (p.1.castSucc, p.2) := by rfl

@[simp]
theorem replicateGraphSuccIso_symm_inr (m : ℕ) (H : SimpleGraph W) (w : W) :
    (replicateGraphSuccIso m H).symm (Sum.inr w) = (Fin.last m, w) := by rfl

/-- Two copies `replicateGraph 2 H` are isomorphic to `H ⊕g H`. -/
def replicateGraphTwoIso (H : SimpleGraph W) : replicateGraph 2 H ≃g H ⊕g H :=
  (replicateGraphSuccIso 1 H).trans (Iso.sumCongr (replicateGraphOneIso H) Iso.refl)

/-- Three copies `replicateGraph 3 H` are isomorphic to `(H ⊕g H) ⊕g H`. -/
def replicateGraphThreeIso (H : SimpleGraph W) : replicateGraph 3 H ≃g (H ⊕g H) ⊕g H :=
  (replicateGraphSuccIso 2 H).trans (Iso.sumCongr (replicateGraphTwoIso H) Iso.refl)

/-- Splitting `m + n` copies into `m` copies and `n` copies:
`replicateGraph (m + n) H ≃g replicateGraph m H ⊕g replicateGraph n H`. -/
def replicateGraphAddIso (m n : ℕ) (H : SimpleGraph W) :
    replicateGraph (m + n) H ≃g replicateGraph m H ⊕g replicateGraph n H where
  toEquiv :=
    { toFun := fun x ↦
        if h : x.1.val < m then Sum.inl (⟨x.1.val, h⟩, x.2)
        else Sum.inr (⟨x.1.val - m, by have := x.1.isLt; omega⟩, x.2)
      invFun := Sum.elim (fun p ↦ (p.1.castAdd n, p.2)) (fun p ↦ (p.1.natAdd m, p.2))
      left_inv := fun ⟨i, _⟩ ↦ by
        by_cases hi : i.val < m
        · simp [hi]
        · simp [hi, Fin.ext_iff]; omega
      right_inv := fun
        | .inl ⟨j, _⟩ => by simp [j.isLt]
        | .inr ⟨_, _⟩ => by simp }
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [Equiv.coe_fn_mk]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, ↓reduceDIte, hj, sum_adj_inl, replicateGraph_adj, Fin.ext_iff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [hi, hj, hij]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj); simp [hi, hj, hij]
    · simp only [hi, ↓reduceDIte, hj, sum_adj_inr, replicateGraph_adj, Fin.ext_iff]
      exact and_congr_left fun _ ↦ by omega

/-- Functorial isomorphism `replicateGraph m H₁ ≃g replicateGraph m H₂` from `e : H₁ ≃g H₂`. -/
def replicateGraphCongr (m : ℕ) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    replicateGraph m H₁ ≃g replicateGraph m H₂ where
  toFun x := (x.1, e x.2)
  invFun y := (y.1, e.symm y.2)
  left_inv x := Prod.ext rfl (e.left_inv x.2)
  right_inv y := Prod.ext rfl (e.right_inv y.2)
  map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; simp [e.map_adj_iff]

@[simp]
theorem replicateGraphCongr_apply (m : ℕ) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (x : Fin m × W₁) :
    replicateGraphCongr m e x = (x.1, e x.2) := by rfl

@[simp]
theorem replicateGraphCongr_symm_apply (m : ℕ) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) (y : Fin m × W₂) :
    (replicateGraphCongr m e).symm y = (y.1, e.symm y.2) := by rfl

/-- Canonical isomorphism `cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3))`. -/
def cycleGraphThreeIsoTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := by rw [cycleGraph_three_eq_top]; exact Iff.rfl

@[simp]
theorem cycleGraphThreeIsoTop_apply (u : Fin 3) : cycleGraphThreeIsoTop u = u := by rfl

@[simp]
theorem cycleGraphThreeIsoTop_symm_apply (u : Fin 3) :
    cycleGraphThreeIsoTop.symm u = u := by rfl

private lemma degree_replicateGraph (m : ℕ) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (i : Fin m) (w : W) : (replicateGraph m H).degree (i, w) = H.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.2, ((replicateGraph_adj m H _ _).1 hx).2⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨(i, v), (replicateGraph_adj m H _ _).2 ⟨rfl, hv⟩⟩
      left_inv := fun ⟨⟨_, _⟩, hv⟩ ↦
        Subtype.ext (Prod.ext ((replicateGraph_adj m H _ _).1 hv).1 rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For `1 ≤ m` and nonempty finite `W`, `(replicateGraph m H).maxDegree = H.maxDegree`. -/
theorem maxDegree_replicateGraph {m : ℕ} (hm : 1 ≤ m) [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] :
    (replicateGraph m H).maxDegree = H.maxDegree := by
  refine le_antisymm ((replicateGraph m H).maxDegree_le_of_forall_degree_le _ fun ⟨i, w⟩ ↦ ?_) ?_
  · rw [degree_replicateGraph]; exact H.degree_le_maxDegree w
  · obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    rw [hw, ← degree_replicateGraph m H ⟨0, hm⟩ w]
    exact (replicateGraph m H).degree_le_maxDegree (⟨0, hm⟩, w)

private lemma degree_sum_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj]
    (v : V) : (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma degree_sum_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]
    (w : W) : (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← ncard_neighborSet, ← ncard_neighborSet, neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- The maximum degree of a binary disjoint sum `G ⊕g H` is `max G.maxDegree H.maxDegree`. -/
theorem maxDegree_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).maxDegree = max G.maxDegree H.maxDegree := by
  refine le_antisymm ((G ⊕g H).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_) (max_le ?_ ?_)
  · rcases x with v | w
    · rw [degree_sum_inl]; exact (G.degree_le_maxDegree v).trans (le_max_left _ _)
    · rw [degree_sum_inr]; exact (H.degree_le_maxDegree w).trans (le_max_right _ _)
  · rcases isEmpty_or_nonempty V with hV | hV; · simp
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← degree_sum_inl G H v]; exact (G ⊕g H).degree_le_maxDegree (.inl v)
  · rcases isEmpty_or_nonempty W with hW | hW; · simp
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    rw [hw, ← degree_sum_inr G H w]; exact (G ⊕g H).degree_le_maxDegree (.inr w)

end ReplicateGraph

section DeltaTwoExtremal

/-- Number of disjoint `K₃` blocks in the extremal graph `U_n` of order `n` and maximum degree
`2`. -/
def deltaTwoTriCount (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3
  else if n = 4 ∨ n = 7 then (n - 1) / 3
  else if n % 3 = 1 then (n - 4) / 3
  else (n - 5) / 3

/-- Definitional expansion of `deltaTwoTriCount`. -/
theorem deltaTwoTriCount_def (n : ℕ) :
    deltaTwoTriCount n =
      if n % 3 = 0 then n / 3
      else if n = 4 ∨ n = 7 then (n - 1) / 3
      else if n % 3 = 1 then (n - 4) / 3
      else (n - 5) / 3 := by rfl

private lemma three_mul_deltaTwoTriCount_le (n : ℕ) : 3 * deltaTwoTriCount n ≤ n := by
  dsimp only [deltaTwoTriCount]; split_ifs <;> omega

private lemma deltaTwoTriCount_mod_zero {n : ℕ} (hmod : n % 3 = 0) :
    deltaTwoTriCount n = n / 3 := by simp [deltaTwoTriCount, hmod]

private lemma deltaTwoTriCount_four_or_seven {n : ℕ} (hn : n = 4 ∨ n = 7) :
    deltaTwoTriCount n = (n - 1) / 3 := by rcases hn with rfl | rfl <;> decide

private lemma deltaTwoTriCount_mod_one {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    deltaTwoTriCount n = (n - 4) / 3 := by
  have h47 : ¬ (n = 4 ∨ n = 7) := by omega
  simp [deltaTwoTriCount, hmod, h47]

private lemma deltaTwoTriCount_mod_two {n : ℕ} (hmod : n % 3 = 2) :
    deltaTwoTriCount n = (n - 5) / 3 := by
  have h47 : ¬ (n = 4 ∨ n = 7) := by omega
  simp [deltaTwoTriCount, hmod, h47]

/-- The extremal graph `U_n` of order `n` and maximum degree `2` (`⊥` for `n < 3`, and for `3 ≤ n`
the disjoint union of `deltaTwoTriCount n` triangles `K₃` with a trailing `K₁`, `C₄`, or `C₅` block
according to `n mod 3` and `n ∈ {4, 7}`). -/
def deltaTwoExtremalGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    3 ≤ n ∧
      let b := 3 * deltaTwoTriCount n
      ((u.val < b ∧ v.val < b ∧ u ≠ v ∧ u.val / 3 = v.val / 3) ∨
        if h : b ≤ u.val ∧ b ≤ v.val then
          (cycleGraph (n - b)).Adj
            ⟨u.val - b, Nat.sub_lt_sub_right h.1 u.isLt⟩
            ⟨v.val - b, Nat.sub_lt_sub_right h.2 v.isLt⟩
        else False)
  symm.symm u v h := by
    refine ⟨h.1, ?_⟩
    dsimp only at h ⊢
    rcases h.2 with ⟨hu, hv, hne, hdiv⟩ | hc
    · exact Or.inl ⟨hv, hu, hne.symm, hdiv.symm⟩
    · refine Or.inr ?_
      split_ifs at hc with huv
      rw [dite_eq_left ⟨huv.2, huv.1⟩]
      exact (cycleGraph (n - 3 * deltaTwoTriCount n)).adj_symm hc
  loopless := ⟨fun u h ↦ by
    dsimp only at h
    rcases h.2 with ⟨_, _, hne, _⟩ | hc
    · exact hne rfl
    · split_ifs at hc with hu
      exact (cycleGraph (n - 3 * deltaTwoTriCount n)).loopless.irrefl _ hc⟩

/-- Definitional expansion of `deltaTwoExtremalGraph` adjacency. -/
theorem deltaTwoExtremalGraph_def (n : ℕ) :
    (deltaTwoExtremalGraph n).Adj = fun u v ↦
      3 ≤ n ∧
        let b := 3 * deltaTwoTriCount n
        ((u.val < b ∧ v.val < b ∧ u ≠ v ∧ u.val / 3 = v.val / 3) ∨
          if h : b ≤ u.val ∧ b ≤ v.val then
            (cycleGraph (n - b)).Adj
              ⟨u.val - b, Nat.sub_lt_sub_right h.1 u.isLt⟩
              ⟨v.val - b, Nat.sub_lt_sub_right h.2 v.isLt⟩
          else False) := by rfl

/-- Characterization of adjacency in `deltaTwoExtremalGraph`. -/
@[simp, grind =]
theorem deltaTwoExtremalGraph_adj {n : ℕ} {u v : Fin n} :
    (deltaTwoExtremalGraph n).Adj u v ↔
      3 ≤ n ∧
        let b := 3 * deltaTwoTriCount n
        ((u.val < b ∧ v.val < b ∧ u ≠ v ∧ u.val / 3 = v.val / 3) ∨
          (∃ (hu : b ≤ u.val) (hv : b ≤ v.val),
            (cycleGraph (n - b)).Adj
              ⟨u.val - b, Nat.sub_lt_sub_right hu u.isLt⟩
              ⟨v.val - b, Nat.sub_lt_sub_right hv v.isLt⟩)) := by
  change (3 ≤ n ∧ _) ↔ _
  refine and_congr_right fun _ ↦ or_congr_right
    ⟨fun h ↦ by split_ifs at h with huv; exact ⟨huv.1, huv.2, h⟩,
      fun ⟨hu, hv, h⟩ ↦ by rwa [dite_eq_left ⟨hu, hv⟩]⟩

/-- Decidable adjacency for `deltaTwoExtremalGraph`. -/
instance instDecidableRelDeltaTwoExtremalGraphAdj (n : ℕ) :
    DecidableRel (deltaTwoExtremalGraph n).Adj :=
  fun u v ↦
    let b := 3 * deltaTwoTriCount n
    have hiff : (3 ≤ n ∧ ((u.val < b ∧ v.val < b ∧ u ≠ v ∧ u.val / 3 = v.val / 3) ∨
        if h : b ≤ u.val ∧ b ≤ v.val then
          (cycleGraph (n - b)).Adj
            ⟨u.val - b, Nat.sub_lt_sub_right h.1 u.isLt⟩
            ⟨v.val - b, Nat.sub_lt_sub_right h.2 v.isLt⟩
        else False)) ↔ (deltaTwoExtremalGraph n).Adj u v := by
      rw [deltaTwoExtremalGraph_def]
    decidable_of_iff _ hiff

/-- For `n < 3`, `deltaTwoExtremalGraph n` is the edgeless graph `⊥`. -/
@[simp]
theorem deltaTwoExtremalGraph_of_lt_three {n : ℕ} (hn : n < 3) :
    deltaTwoExtremalGraph n = ⊥ := by
  ext u v; simp only [deltaTwoExtremalGraph_adj, bot_adj, iff_false, not_and]; omega

private def deltaTwoBlockIso {n k : ℕ} (hn : 3 ≤ n) (hk : deltaTwoTriCount n = k) :
    deltaTwoExtremalGraph n ≃g
      replicateGraph k (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph (n - 3 * k) := by
  have hble : 3 * k ≤ n := hk ▸ three_mul_deltaTwoTriCount_le n
  refine
    { toEquiv :=
        { toFun := fun u ↦ if hu : u.val < 3 * k then
              Sum.inl (⟨u.val / 3, by omega⟩, ⟨u.val % 3, by omega⟩)
            else Sum.inr ⟨u.val - 3 * k, by omega⟩
          invFun := Sum.elim (fun p ↦ ⟨3 * p.1.val + p.2.val, by omega⟩)
            (fun t ↦ ⟨3 * k + t.val, by omega⟩)
          left_inv := fun u ↦ by by_cases hu : u.val < 3 * k <;> simp [hu, Fin.ext_iff] <;> omega
          right_inv := by
            rintro (⟨i, j⟩ | t)
            · have hij : 3 * i.val + j.val < 3 * k := by omega
              simp [hij, Fin.ext_iff]; omega
            · have ht : ¬ (3 * k + t.val < 3 * k) := by omega
              simp [ht] }
      map_rel_iff' := by
        intro u v; simp only [Equiv.coe_fn_mk]; rw [deltaTwoExtremalGraph_adj]; dsimp only; rw [hk]
        by_cases hu : u.val < 3 * k <;> by_cases hv : v.val < 3 * k
        · have hnex : ¬ ∃ (hu' : 3 * k ≤ u.val) (hv' : 3 * k ≤ v.val),
              (cycleGraph (n - 3 * k)).Adj
                ⟨u.val - 3 * k, Nat.sub_lt_sub_right hu' u.isLt⟩
                ⟨v.val - 3 * k, Nat.sub_lt_sub_right hv' v.isLt⟩ := by
            rintro ⟨hu', _, _⟩; omega
          simp only [hu, ↓reduceDIte, hv, sum_adj_inl, replicateGraph_adj, top_adj, ne_eq,
            Fin.ext_iff, true_and, hn, hnex, or_false]
          omega
        · simp [hu, hv]
        · simp [hu, hv]
        · have hu' : 3 * k ≤ u.val := by omega
          have hv' : 3 * k ≤ v.val := by omega
          simp only [hu, ↓reduceDIte, hv, sum_adj_inr, false_and, false_or, hn, true_and]
          exact ⟨fun h ↦ ⟨hu', hv', h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }

private def sumFinEmptyIso {V : Type*} {m : ℕ} (hm : m = 0) (G : SimpleGraph V)
    (H : SimpleGraph (Fin m)) : G ⊕g H ≃g G where
  toEquiv :=
    { toFun := Sum.elim id (fun i ↦ Fin.elim0 (i.cast hm))
      invFun := Sum.inl
      left_inv := fun | .inl _ => rfl | .inr i => Fin.elim0 (i.cast hm)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (a | i) (b | j) <;>
      first | exact Fin.elim0 (i.cast hm) | exact Fin.elim0 (j.cast hm) | (simp; rfl)

private def castSimpleGraphIso {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (H : SimpleGraph (Fin n)) (hGH : ∀ u v : Fin m, G.Adj u v ↔ H.Adj (u.cast h) (v.cast h)) :
    G ≃g H where
  toEquiv := finCongr h
  map_rel_iff' := fun {u v} ↦ (hGH u v).symm

/-- When `3 ≤ n` and `n % 3 = 0`, `deltaTwoExtremalGraph n` is isomorphic to `(n / 3) K₃`. -/
theorem deltaTwoExtremalGraph_iso_mod_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    Nonempty (deltaTwoExtremalGraph n ≃g replicateGraph (n / 3) (⊤ : SimpleGraph (Fin 3))) :=
  ⟨(deltaTwoBlockIso hn (deltaTwoTriCount_mod_zero hmod)).trans (sumFinEmptyIso (by omega) _ _)⟩

/-- When `n = 4 ∨ n = 7`, `deltaTwoExtremalGraph n` is isomorphic to `((n - 1) / 3) K₃ ⊕g K₁`. -/
theorem deltaTwoExtremalGraph_iso_four_or_seven {n : ℕ} (hn : n = 4 ∨ n = 7) :
    Nonempty (deltaTwoExtremalGraph n ≃g
      replicateGraph ((n - 1) / 3) (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) := by
  have hrem : n - 3 * ((n - 1) / 3) = 1 := by rcases hn with rfl | rfl <;> decide
  refine ⟨(deltaTwoBlockIso (by omega) (deltaTwoTriCount_four_or_seven hn)).trans
    (Iso.sumCongr Iso.refl (castSimpleGraphIso hrem (cycleGraph _) ⊤ fun u v ↦ ?_))⟩
  obtain rfl : u = ⟨0, by omega⟩ := Fin.ext (by omega)
  obtain rfl : v = ⟨0, by omega⟩ := Fin.ext (by omega)
  simp [Fin.cast]

private def cycleGraphCongr {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n :=
  castSimpleGraphIso h (cycleGraph m) (cycleGraph n) fun _ _ ↦ by
    have hsub : ∀ a b : Fin m, (a - b).val = (a.cast h - b.cast h).val := fun a b ↦ by
      rcases le_or_gt b a with hba | hab
      · rw [Fin.sub_val_of_le hba, Fin.sub_val_of_le (show b.cast h ≤ a.cast h from hba)]; rfl
      · rw [Fin.coe_sub_iff_lt.2 hab, Fin.coe_sub_iff_lt.2 (show a.cast h < b.cast h from hab)]
        simp [h]
    simp only [cycleGraph_adj', hsub]

/-- When `10 ≤ n` and `n % 3 = 1`, `deltaTwoExtremalGraph n` is isomorphic to
`((n - 4) / 3) K₃ ⊕g C₄`. -/
theorem deltaTwoExtremalGraph_iso_mod_one {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    Nonempty (deltaTwoExtremalGraph n ≃g
      replicateGraph ((n - 4) / 3) (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4) :=
  ⟨(deltaTwoBlockIso (by omega) (deltaTwoTriCount_mod_one hn hmod)).trans
    (Iso.sumCongr Iso.refl (cycleGraphCongr (by omega)))⟩

/-- When `5 ≤ n` and `n % 3 = 2`, `deltaTwoExtremalGraph n` is isomorphic to
`((n - 5) / 3) K₃ ⊕g C₅`. -/
theorem deltaTwoExtremalGraph_iso_mod_two {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    Nonempty (deltaTwoExtremalGraph n ≃g
      replicateGraph ((n - 5) / 3) (⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 5) :=
  ⟨(deltaTwoBlockIso (by omega) (deltaTwoTriCount_mod_two hmod)).trans
    (Iso.sumCongr Iso.refl (cycleGraphCongr (by omega)))⟩

private lemma maxDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).maxDegree = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact IsRegularOfDegree.maxDegree_eq (G := cycleGraph (m + 3)) fun _ ↦ cycleGraph_degree_three_le

/-- For every `n ≥ 3`, `deltaTwoExtremalGraph n` has maximum degree `2`. -/
theorem maxDegree_deltaTwoExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    (deltaTwoExtremalGraph n).maxDegree = 2 := by
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  rcases Nat.lt_trichotomy (n % 3) 1 with hm0 | hm1 | hm2
  · obtain ⟨e⟩ := deltaTwoExtremalGraph_iso_mod_zero hn (by omega)
    rw [Iso.maxDegree_eq e, maxDegree_replicateGraph (by omega), maxDegree_top, Fintype.card_fin]
  · by_cases h47 : n = 4 ∨ n = 7
    · obtain ⟨e⟩ := deltaTwoExtremalGraph_iso_four_or_seven h47
      rw [Iso.maxDegree_eq e, maxDegree_sum, maxDegree_replicateGraph (by omega), maxDegree_top,
        maxDegree_top]; decide
    · obtain ⟨e⟩ := deltaTwoExtremalGraph_iso_mod_one (by omega) hm1
      rw [Iso.maxDegree_eq e, maxDegree_sum, maxDegree_replicateGraph (by omega), maxDegree_top,
        maxDegree_cycleGraph (by decide)]; decide
  · have hm2' : n % 3 = 2 := by omega
    have h5 : 5 ≤ n := by omega
    obtain ⟨e⟩ := deltaTwoExtremalGraph_iso_mod_two h5 hm2'
    rw [Iso.maxDegree_eq e, maxDegree_sum, maxDegree_cycleGraph (by decide)]
    rcases Nat.eq_zero_or_pos ((n - 5) / 3) with h0 | hpos
    · rw [h0]
      have : IsEmpty (Fin 0 × Fin 3) := replicateGraph_zero_isEmpty (Fin 3)
      rw [maxDegree_of_subsingleton]; decide
    · rw [maxDegree_replicateGraph hpos, maxDegree_top]; decide

end DeltaTwoExtremal

section PropertiesAndRecurrences

/-- Exact invariants for the path graph `P₄`: `S(P₄, 2) = 1`, `S(P₄, 3) = 3`, `S(P₄, 4) = 1`,
`B(P₄) = 5`, `T(P₄) = 15`, and `A(P₄) = 3`. -/
theorem pathGraph_four_invariants :
    (pathGraph 4).colorPartitionCount 2 = 1 ∧ (pathGraph 4).colorPartitionCount 3 = 3 ∧
      (pathGraph 4).colorPartitionCount 4 = 1 ∧ (pathGraph 4).graphicalBell = 5 ∧
      (pathGraph 4).graphicalTwoBell = 15 ∧ (pathGraph 4).avgColorCount = 3 := by
  have hS0 : (pathGraph 4).colorPartitionCount 0 = 0 := colorPartitionCount_zero_of_nonempty
  have hS1 : (pathGraph 4).colorPartitionCount 1 = 0 := by
    rw [colorPartitionCount_pathGraph (by decide) 1]; decide
  have hS2 : (pathGraph 4).colorPartitionCount 2 = 1 := by
    rw [colorPartitionCount_pathGraph (by decide) 2]; decide
  have hS3 : (pathGraph 4).colorPartitionCount 3 = 3 := by
    rw [colorPartitionCount_pathGraph (by decide) 3]; decide
  have hS4 : (pathGraph 4).colorPartitionCount 4 = 1 := by
    rw [colorPartitionCount_pathGraph (by decide) 4]; decide
  have hB : (pathGraph 4).graphicalBell = 5 := by
    rw [graphicalBell_eq_sum_colorPartitionCount, Nat.card_fin]
    simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4]
  have hT : (pathGraph 4).graphicalTwoBell = 15 := by
    rw [graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_fin]
    simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4]
  exact ⟨hS2, hS3, hS4, hB, hT, avgColorCount_pathGraph_four⟩

/-- Deletion–contraction recurrence for `S(G, k)` along an existing edge `G.Adj u v`:
`S(G, k) = S(G - uv, k) - S(G_{∣uv}, k)`. -/
theorem colorPartitionCount_delete_edge {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (hadj : G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G.deleteEdges {s(u, v)}).colorPartitionCount k -
        (G.mergeVertices u v).colorPartitionCount k :=
  colorPartitionCount_eq_deleteEdges_sub_mergeVertices G hadj k

/-- Addition–contraction recurrence for `S(G, k)` along a non-edge `u ≠ v`, `¬ G.Adj u v`:
`S(G, k) = S(G + uv, k) + S(G_{∣uv}, k)`. -/
theorem colorPartitionCount_add_edge {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G ⊔ edge u v).colorPartitionCount k + (G.mergeVertices u v).colorPartitionCount k :=
  colorPartitionCount_eq_sup_edge_add_mergeVertices G huv hnadj k

/-- Deletion–contraction recurrences for `B(G)` and `T(G)` along an existing edge `G.Adj u v`. -/
theorem graphicalBell_and_twoBell_delete_edge {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (hadj : G.Adj u v) :
    G.graphicalBell =
        (G.deleteEdges {s(u, v)}).graphicalBell - (G.mergeVertices u v).graphicalBell ∧
      G.graphicalTwoBell =
        (G.deleteEdges {s(u, v)}).graphicalTwoBell - (G.mergeVertices u v).graphicalTwoBell :=
  ⟨graphicalBell_eq_deleteEdges_sub_mergeVertices G hadj,
    graphicalTwoBell_eq_deleteEdges_sub_mergeVertices G hadj⟩

/-- Addition–contraction recurrences for `B(G)` and `T(G)` along a non-edge `u ≠ v`,
`¬ G.Adj u v`. -/
theorem graphicalBell_and_twoBell_add_edge {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalBell = (G ⊔ edge u v).graphicalBell + (G.mergeVertices u v).graphicalBell ∧
      G.graphicalTwoBell =
        (G ⊔ edge u v).graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell :=
  ⟨graphicalBell_eq_sup_edge_add_mergeVertices G huv hnadj,
    graphicalTwoBell_eq_sup_edge_add_mergeVertices G huv hnadj⟩

/-- Deleting an edge incident to a simplicial vertex strictly decreases the average color count:
if `v` is simplicial in `G` and `G.Adj v w`, then `A(G - vw) < A(G)`. -/
theorem avgColorCount_deleteEdges_lt_of_isSimplicial {V : Type*} [Finite V] {G : SimpleGraph V}
    {v w : V} (hv : G.IsSimplicial v) (hadj : G.Adj v w) :
    (G.deleteEdges {s(v, w)}).avgColorCount < G.avgColorCount :=
  SimpleGraph.avgColorCount_deleteEdges_lt_of_isSimplicial G v hv hadj

/-- Cross-product comparison criterion for disjoint unions: if
`S(H₁, k) * S(H₂, k') ≥ S(H₂, k) * S(H₁, k')` for all `k > k'` with strict inequality for at
least one pair `(k, k')`, then `A(G ⊕g H₂) < A(G ⊕g H₁)` for every finite graph `G`. -/
theorem avgColorCount_sum_lt_of_cross_mul {V W₁ W₂ : Type*} [Finite V] [Finite W₁] [Finite W₂]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hle : ∀ ⦃k' k : ℕ⦄, k' < k →
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' ≤
        H₁.colorPartitionCount k * H₂.colorPartitionCount k')
    (hlt : ∃ k' k : ℕ, k' < k ∧
      H₂.colorPartitionCount k * H₁.colorPartitionCount k' <
        H₁.colorPartitionCount k * H₂.colorPartitionCount k') :
    (G ⊕g H₂).avgColorCount < (G ⊕g H₁).avgColorCount := by
  rcases hlt with ⟨k', k, hkk', hstrict⟩
  exact SimpleGraph.avgColorCount_sum_lt_of_stirling_cross G H₁ H₂
    (fun {a b} hba ↦ hle hba) ⟨k, k', hkk', hstrict⟩

/-- Positive linear-combination comparison criterion for `avgColorCount`:
if `1 ≤ r`, `α_i > 0`, `B(G) = B(H) + ∑ i, α_i * B(F_i)`, `T(G) = T(H) + ∑ i, α_i * T(F_i)`,
and `A(F_i) < A(H)` for all `i : Fin r`, then `A(G) < A(H)`. -/
theorem avgColorCount_lt_of_linear_comb {V W : Type*} [Finite V] [Finite W] {r : ℕ} (hr : 1 ≤ r)
    {U : Fin r → Type*} [∀ i, Finite (U i)]
    (G : SimpleGraph V) (H : SimpleGraph W) (F : ∀ i : Fin r, SimpleGraph (U i))
    (α : Fin r → ℝ) (hα : ∀ i : Fin r, 0 < α i)
    (hB : (G.graphicalBell : ℝ) =
      (H.graphicalBell : ℝ) + ∑ i : Fin r, α i * ((F i).graphicalBell : ℝ))
    (hT : (G.graphicalTwoBell : ℝ) =
      (H.graphicalTwoBell : ℝ) + ∑ i : Fin r, α i * ((F i).graphicalTwoBell : ℝ))
    (hlt : ∀ i : Fin r, (F i).avgColorCount < H.avgColorCount) :
    G.avgColorCount < H.avgColorCount :=
  SimpleGraph.avgColorCount_lt_of_eq_add_sum (s := Finset.univ)
    (fun i _ ↦ hα i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩ hB hT (fun i _ ↦ by exact_mod_cast hlt i)

/-- Strict comparison between `G ⊕g pathGraph n` and `G ⊕g cycleGraph n` for `3 ≤ n` and any
nonempty finite graph `G`: `A(G ⊕g P_n) < A(G ⊕g C_n)`. -/
theorem avgColorCount_sum_pathGraph_lt_cycleGraph {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) :
    (G ⊕g pathGraph n).avgColorCount < (G ⊕g cycleGraph n).avgColorCount :=
  SimpleGraph.avgColorCount_sum_pathGraph_lt_sum_cycleGraph G hn (Or.inl ‹Nonempty V›)

/-- General form of `avgColorCount_sum_pathGraph_lt_cycleGraph` for possibly-empty `V` whenever
`Nonempty V ∨ n ≠ 4`. -/
theorem avgColorCount_sum_pathGraph_lt_cycleGraph_of_nonempty_or_ne_four {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (hVn : Nonempty V ∨ n ≠ 4) :
    (G ⊕g pathGraph n).avgColorCount < (G ⊕g cycleGraph n).avgColorCount :=
  SimpleGraph.avgColorCount_sum_pathGraph_lt_sum_cycleGraph G hn hVn

/-- Complete-graph addition formula for `S(G ⊕g K_r, k)`:
`S(G ⊕g K_r, k) = ∑ i ∈ range (min r k + 1), choose (k - i) (r - i) * choose r i * (r - i)! *
S(G, k - i)`. -/
theorem colorPartitionCount_sum_top_eq_sum {V : Type*} [Finite V] (G : SimpleGraph V) (r k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k =
      ∑ i ∈ Finset.range (min r k + 1),
        Nat.choose (k - i) (r - i) * Nat.choose r i * (r - i)! *
          G.colorPartitionCount (k - i) := by
  rw [SimpleGraph.colorPartitionCount_sum]
  simp_rw [SimpleGraph.colorPartitionCount_top, Nat.card_fin]
  rcases lt_or_ge k r with hkr | hrk
  · have hL : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
        Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)! *
          G.colorPartitionCount i * (if k - j = r then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (by omega), mul_zero]
    have hR : ∑ i ∈ Finset.range (min r k + 1),
        Nat.choose (k - i) (r - i) * Nat.choose r i * (r - i)! *
          G.colorPartitionCount (k - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range, min_eq_right hkr.le] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega : k - i < r - i), zero_mul, zero_mul, zero_mul]
    rw [hL, hR]
  · rw [min_eq_left hrk]
    have hinner : ∀ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (i + 1),
          Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)! *
            G.colorPartitionCount i * (if k - j = r then 1 else 0) =
        if k - r ≤ i then
          Nat.choose i (k - r) * Nat.choose r (i - (k - r)) * (i - (k - r))! *
            G.colorPartitionCount i
        else 0 := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hcongr : ∀ j ∈ Finset.range (i + 1),
          Nat.choose i j * Nat.choose (k - j) (i - j) * (i - j)! *
              G.colorPartitionCount i * (if k - j = r then 1 else 0) =
            if j = k - r then
              Nat.choose i (k - r) * Nat.choose r (i - (k - r)) * (i - (k - r))! *
                G.colorPartitionCount i
            else 0 := fun j hj ↦ by
        have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        split_ifs with h1 h2 h2
        · subst h2; rw [show k - (k - r) = r by omega, mul_one]
        · omega
        · omega
        · exact mul_zero _
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp only [Finset.mem_range, Nat.lt_succ_iff]
    rw [Finset.sum_congr rfl hinner]
    have hsplit : k + 1 = (k - r) + (r + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (k - r),
        (if k - r ≤ x then
          Nat.choose x (k - r) * Nat.choose r (x - (k - r)) * (x - (k - r))! *
            G.colorPartitionCount x
        else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_range] at hx; omega)
    rw [hzero, zero_add]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htr : t ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have hidx : k - r + (r + 1 - 1 - t) = k - t := by omega
    rw [hidx, ite_eq_left (by omega), show (k - t) - (k - r) = r - t by omega]
    have hc1 : Nat.choose (k - t) (k - r) = Nat.choose (k - t) (r - t) := by
      rw [← Nat.choose_symm (by omega : k - r ≤ k - t), show (k - t) - (k - r) = r - t by omega]
    have hc2 : Nat.choose r (r - t) = Nat.choose r t := Nat.choose_symm htr
    rw [hc1, hc2]

end PropertiesAndRecurrences

section Witness

/-- Concrete non-vacuity witness on `deltaTwoExtremalGraph`, `pathGraph_four_invariants`, and
`avgColorCount_sum_pathGraph_lt_cycleGraph`: `deltaTwoExtremalGraph 6` and
`deltaTwoExtremalGraph 10` both have maximum degree `2`, `A(P₄) = 3`, and
`A(K₁ ⊕g P₄) < A(K₁ ⊕g C₄)`. -/
theorem basic_witness :
    Nontrivial (Fin 6) ∧ (deltaTwoExtremalGraph 6).maxDegree = 2 ∧
      (deltaTwoExtremalGraph 10).maxDegree = 2 ∧ (pathGraph 4).avgColorCount = 3 ∧
      ((⊤ : SimpleGraph (Fin 1)) ⊕g pathGraph 4).avgColorCount <
        ((⊤ : SimpleGraph (Fin 1)) ⊕g cycleGraph 4).avgColorCount :=
  ⟨inferInstance, maxDegree_deltaTwoExtremalGraph (by decide),
    maxDegree_deltaTwoExtremalGraph (by decide), pathGraph_four_invariants.2.2.2.2.2,
    avgColorCount_sum_pathGraph_lt_cycleGraph (⊤ : SimpleGraph (Fin 1)) (by decide)⟩

end Witness

end Papers.arxiv_2105_01120
