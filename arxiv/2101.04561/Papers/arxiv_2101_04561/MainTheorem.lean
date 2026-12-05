module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner, "Covering
   hypergraphs are eulerian", arXiv:2101.04561 (v1), https://arxiv.org/abs/2101.04561. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04561.Defs
public import Papers.arxiv_2101_04561.SmallOrders
public import Papers.arxiv_2101_04561.OrderSeven

import Mathlib.Data.Finset.Card

/-!
# Main Theorems: Covering Hypergraphs Are Eulerian

This module completes the formalization of Section 3 (``, Theorems
`thm:covering` and `thm:main`) of Mateja Šajna and Andrew Wagner, "Covering hypergraphs are
eulerian" (`arXiv:2101.04561v1`), using only standard Lean axioms.

## Main declarations

- `covering3_isEulerian`: Theorem `thm:covering`, proving that every covering `3`-hypergraph with
  at least two edges is eulerian by combining the small-order and order-at-least-seven cases.
- `covering_isEulerian_iff`, `covering_exists_eulerTour_iff`: Theorem `thm:main`, proving by
  induction on `k ≥ 3` that a covering `k`-hypergraph admits an Euler tour (equivalently, is
  eulerian) if and only if it has at least two edges.
- `completeEraseHypergraph`, `singleEdge3On3`, `complete3On4_isEulerian`,
  `complete4On5_isEulerian`, `singleEdge3On3_not_isEulerian`: concrete intended-domain witnesses
  verifying joint satisfiability for `k = 3` and `k = 4` and edge-count sharpness.

## Source correspondence

- `CoveringPaper.tex`:
  - Introduction (`thm:main`, L65–66) and Section 3 (``, L100–125):
    `covering3_isEulerian`, `covering_isEulerian_iff`, `covering_exists_eulerTour_iff`.
-/

public section

namespace Papers.arxiv_2101_04561

open scoped Finset

section CoveringThreeAndInduction

variable {V E : Type*}

/-- **Theorem `thm:covering`.** Every covering `3`-hypergraph with at least two edges is
eulerian. -/
theorem covering3_isEulerian {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hE : 2 ≤ #H.edges) : IsEulerian H := by
  by_cases h7 : 7 ≤ #H.verts
  · exact covering3_isEulerian_of_seven_le_card_verts hH h7
  · exact covering3_isEulerian_of_card_verts_le_six hH hH.le_card_verts (by omega) hE

private noncomputable def dropVertexForDeletedHypergraph [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (v₀ : V) (e : E) : Finset V :=
  if v₀ ∈ H.inc e then (H.inc e).erase v₀
  else if he : e ∈ H.edges then (H.inc e).erase (hH_pos e he).choose
  else ∅

private noncomputable def deleteVertexHypergraph [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (v₀ : V) : MultiHypergraph V E where
  verts := H.verts.erase v₀
  edges := H.edges
  inc := dropVertexForDeletedHypergraph hH_pos v₀
  inc_subset_verts e he := by
    dsimp only [dropVertexForDeletedHypergraph]
    split_ifs with hv₀
    · exact Finset.erase_subset_erase v₀ (H.inc_subset_verts he)
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨fun hxv ↦ hv₀ (hxv ▸ hx.2), H.inc_subset_verts he hx.2⟩
  inc_eq_empty_of_notMem e he := by
    dsimp only [dropVertexForDeletedHypergraph]
    rw [ite_eq_right (fun hv₀ ↦ he (H.mem_edges_of_mem_inc hv₀)), dite_eq_right he]

private lemma mem_verts_of_deleteVertex [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty}
    {v₀ v : V} (hv : v ∈ (deleteVertexHypergraph hH_pos v₀).verts) : v ∈ H.verts :=
  Finset.erase_subset _ _ hv

private lemma mem_edges_of_deleteVertex [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty}
    {v₀ : V} {e : E} (he : e ∈ (deleteVertexHypergraph hH_pos v₀).edges) : e ∈ H.edges :=
  he

private lemma mem_inc_of_deleteVertex [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty}
    {v₀ v : V} {e : E} (hv : v ∈ (deleteVertexHypergraph hH_pos v₀).inc e) :
    v ∈ H.inc e := by
  change v ∈ dropVertexForDeletedHypergraph hH_pos v₀ e at hv
  dsimp only [dropVertexForDeletedHypergraph] at hv
  split_ifs at hv
  · exact Finset.erase_subset _ _ hv
  · exact Finset.erase_subset _ _ hv
  · exact False.elim (Finset.notMem_empty _ hv)

private lemma deleteVertexHypergraph_isCovering [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {k : ℕ} (hk3 : 3 ≤ k) (hH : IsCovering H (k + 1))
    (v₀ : V) (hv₀ : v₀ ∈ H.verts) :
    IsCovering (deleteVertexHypergraph (fun e he ↦ by
      rw [← Finset.card_pos, hH.isUniform e he]; omega) v₀) k := by
  let hpos : ∀ e ∈ H.edges, (H.inc e).Nonempty := fun e he ↦ by
    rw [← Finset.card_pos, hH.isUniform e he]; omega
  let Hstar := deleteVertexHypergraph hpos v₀
  have hverts_le : k + 1 ≤ #H.verts := hH.le_card_verts
  have hverts_ne : Hstar.verts.Nonempty := by
    rw [← Finset.card_pos]
    change 0 < #(H.verts.erase v₀)
    rw [Finset.card_erase_of_mem hv₀]
    omega
  have hedges_ne : Hstar.edges.Nonempty := hH.edges_nonempty
  have hunif : Hstar.IsUniform k := by
    intro e he
    change #(dropVertexForDeletedHypergraph hpos v₀ e) = k
    dsimp only [dropVertexForDeletedHypergraph]
    split_ifs with hv₀_e he'
    · rw [Finset.card_erase_of_mem hv₀_e, hH.isUniform e he]; omega
    · rw [Finset.card_erase_of_mem (hpos e he').choose_spec, hH.isUniform e he]; omega
    · exact False.elim (he' he)
  have hcov : ∀ S : Finset V, S ⊆ Hstar.verts → #S = k - 1 →
      ∃ e ∈ Hstar.edges, S ⊆ Hstar.inc e := by
    intro S hS hcard
    have hv₀_not : v₀ ∉ S := fun hvS ↦
      (Finset.mem_erase.mp (hS hvS)).1 rfl
    have hS_sub : insert v₀ S ⊆ H.verts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hv₀
      · exact Finset.erase_subset _ _ (hS hxS)
    have hS_card : #(insert v₀ S) = (k + 1) - 1 := by
      rw [Finset.card_insert_of_notMem hv₀_not, hcard]; omega
    obtain ⟨e, he, hinc⟩ := hH.exists_edge_superset hS_sub hS_card
    refine ⟨e, he, fun x hxS ↦ ?_⟩
    change x ∈ dropVertexForDeletedHypergraph hpos v₀ e
    dsimp only [dropVertexForDeletedHypergraph]
    have hv₀_e : v₀ ∈ H.inc e := hinc (Finset.mem_insert_self v₀ S)
    rw [ite_eq_left hv₀_e]
    exact Finset.mem_erase.mpr
      ⟨fun hxv ↦ hv₀_not (hxv ▸ hxS), hinc (Finset.mem_insert_of_mem hxS)⟩
  rw [isCovering_iff]
  exact ⟨hk3, hverts_ne, hedges_ne, hunif, hcov⟩

private def liftHyperWalk [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty) (v₀ : V) :
    ∀ {u v : V}, HyperWalk (deleteVertexHypergraph hH_pos v₀) u v → HyperWalk H u v
  | _, _, .nil hu => .nil (mem_verts_of_deleteVertex hu)
  | _, _, .cons e he hu hv hne rest =>
    .cons e (mem_edges_of_deleteVertex he) (mem_inc_of_deleteVertex hu)
      (mem_inc_of_deleteVertex hv) hne (liftHyperWalk hH_pos v₀ rest)

private lemma liftHyperWalk_edges [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty) (v₀ : V) {u v : V}
    (W : HyperWalk (deleteVertexHypergraph hH_pos v₀) u v) :
    (liftHyperWalk hH_pos v₀ W).edges = W.edges := by
  induction W with
  | nil _ =>
    rw [liftHyperWalk, HyperWalk.edges_nil, HyperWalk.edges_nil]
  | cons _ _ _ _ _ rest ih =>
    rw [liftHyperWalk, HyperWalk.edges_cons, HyperWalk.edges_cons, ih]

private lemma liftHyperWalk_length [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (hH_pos : ∀ e ∈ H.edges, (H.inc e).Nonempty) (v₀ : V) {u v : V}
    (W : HyperWalk (deleteVertexHypergraph hH_pos v₀) u v) :
    (liftHyperWalk hH_pos v₀ W).length = W.length := by
  induction W with
  | nil _ =>
    rw [liftHyperWalk, HyperWalk.length_nil, HyperWalk.length_nil]
  | cons _ _ _ _ _ rest ih =>
    rw [liftHyperWalk, HyperWalk.length_cons, HyperWalk.length_cons, ih]

private theorem covering_isEulerian_of_cards (k : ℕ) :
    ∀ {H : MultiHypergraph V E}, IsCovering H k → 2 ≤ #H.edges → IsEulerian H := by
  classical
  induction k with
  | zero =>
    intro H hH _
    have := hH.three_le
    omega
  | succ k ih =>
    intro H hH hE
    by_cases hk3 : k + 1 = 3
    · exact covering3_isEulerian (hk3 ▸ hH) hE
    · have hk3' : 3 ≤ k := by have := hH.three_le; omega
      obtain ⟨v₀, hv₀⟩ := hH.verts_nonempty
      let hpos : ∀ e ∈ H.edges, (H.inc e).Nonempty := fun e he ↦ by
        rw [← Finset.card_pos, hH.isUniform e he]; omega
      let Hstar := deleteVertexHypergraph hpos v₀
      have hcov_star : IsCovering Hstar k :=
        deleteVertexHypergraph_isCovering hk3' hH v₀ hv₀
      have hE_star : 2 ≤ #Hstar.edges := hE
      have heul_star := ih hcov_star hE_star
      rw [isEulerian_iff] at heul_star
      rcases heul_star with hemp | ⟨u, W, hW⟩
      · exact False.elim (hH.edges_nonempty.ne_empty hemp)
      · rw [isEulerian_iff]
        refine Or.inr ⟨u, liftHyperWalk hpos v₀ W, ?_⟩
        rw [isEulerTour_iff] at hW ⊢
        rw [HyperWalk.isClosedTrail_iff] at hW ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [HyperWalk.isTrail_iff, liftHyperWalk_edges]
          exact HyperWalk.isTrail_iff.mp hW.1.1
        · rw [liftHyperWalk_length]; exact hW.1.2
        · intro e he
          rw [liftHyperWalk_edges]
          exact hW.2 e he

/-- **Theorem `thm:main` (Eulerian equivalence).** A covering `k`-hypergraph (`k ≥ 3`) is
eulerian if and only if it has at least two edges. -/
theorem covering_isEulerian_iff {H : MultiHypergraph V E} {k : ℕ}
    (hH : IsCovering H k) : IsEulerian H ↔ 2 ≤ #H.edges := by
  constructor
  · intro heul
    rw [isEulerian_iff] at heul
    rcases heul with hemp | ⟨_, _, hW⟩
    · exact False.elim (hH.edges_nonempty.ne_empty hemp)
    · exact hW.two_le_card_edges
  · exact covering_isEulerian_of_cards k hH

/-- **Theorem `thm:main` (Euler-tour equivalence).** A covering `k`-hypergraph (`k ≥ 3`) admits
an Euler tour if and only if it has at least two edges. -/
theorem covering_exists_eulerTour_iff {H : MultiHypergraph V E} {k : ℕ}
    (hH : IsCovering H k) :
    (∃ (u : V) (W : HyperWalk H u u), IsEulerTour H W) ↔ 2 ≤ #H.edges := by
  rw [← covering_isEulerian_iff hH, isEulerian_iff]
  exact ⟨Or.inr, fun h ↦ h.resolve_left hH.edges_nonempty.ne_empty⟩

end CoveringThreeAndInduction

section NonVacuityWitnesses

/-- The complete `(n - 1)`-uniform covering hypergraph on `Fin n`, whose `n` edges are
`Finset.univ.erase e` for `e : Fin n`. -/
def completeEraseHypergraph (n : ℕ) : MultiHypergraph (Fin n) (Fin n) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := Finset.univ.erase e
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma completeEraseHypergraph_isCovering {n : ℕ} (hn : 4 ≤ n) :
    IsCovering (completeEraseHypergraph n) (n - 1) := by
  have hne : NeZero n := ⟨by omega⟩
  rw [isCovering_iff]
  refine ⟨by omega, ⟨(0 : Fin n), Finset.mem_univ _⟩, ⟨(0 : Fin n), Finset.mem_univ _⟩, ?_, ?_⟩
  · intro e _
    change #(Finset.univ.erase e) = n - 1
    rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin]
  · intro S _ hS
    have hlt : #S < #(Finset.univ : Finset (Fin n)) := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨e, _, heS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨e, Finset.mem_univ _, fun x hx ↦ ?_⟩
    change x ∈ Finset.univ.erase e
    rw [Finset.mem_erase]
    exact ⟨fun hxe ↦ heS (hxe ▸ hx), Finset.mem_univ _⟩

/-- Intended-domain witness (`k = 3`, `n = 4`): `completeEraseHypergraph 4` is a covering
`3`-hypergraph with `4` edges and therefore admits an Euler tour by `covering3_isEulerian` and
`covering_exists_eulerTour_iff`. -/
theorem complete3On4_isEulerian :
    IsCovering (completeEraseHypergraph 4) 3 ∧
      IsEulerian (completeEraseHypergraph 4) ∧
      ∃ (u : Fin 4) (W : HyperWalk (completeEraseHypergraph 4) u u),
        IsEulerTour (completeEraseHypergraph 4) W := by
  have hcov : IsCovering (completeEraseHypergraph 4) 3 :=
    completeEraseHypergraph_isCovering (by omega)
  have hE : 2 ≤ #(completeEraseHypergraph 4).edges := by decide
  exact ⟨hcov, covering3_isEulerian hcov hE, (covering_exists_eulerTour_iff hcov).mpr hE⟩

/-- Intended-domain witness (`k = 4`, `n = 5`): `completeEraseHypergraph 5` is a covering
`4`-hypergraph with `5` edges and therefore admits an Euler tour by `covering_exists_eulerTour_iff`.
-/
theorem complete4On5_isEulerian :
    IsCovering (completeEraseHypergraph 5) 4 ∧
      ∃ (u : Fin 5) (W : HyperWalk (completeEraseHypergraph 5) u u),
        IsEulerTour (completeEraseHypergraph 5) W := by
  have hcov : IsCovering (completeEraseHypergraph 5) 4 :=
    completeEraseHypergraph_isCovering (by omega)
  have hE : 2 ≤ #(completeEraseHypergraph 5).edges := by decide
  exact ⟨hcov, (covering_exists_eulerTour_iff hcov).mpr hE⟩

/-- Negative intended-domain witness (`k = 3`, `n = 3`, `1` edge): a single-edge covering
`3`-hypergraph is a valid covering `3`-hypergraph but admits no Euler tour. -/
def singleEdge3On3 : MultiHypergraph (Fin 3) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- `singleEdge3On3` satisfies `IsCovering singleEdge3On3 3` and is not eulerian. -/
theorem singleEdge3On3_not_isEulerian :
    IsCovering singleEdge3On3 3 ∧ ¬IsEulerian singleEdge3On3 := by
  have hcov : IsCovering singleEdge3On3 3 := by
    rw [isCovering_iff]
    refine ⟨le_rfl, ⟨(0 : Fin 3), Finset.mem_univ _⟩, ⟨(0 : Fin 1), Finset.mem_univ _⟩, ?_, ?_⟩
    · intro e _
      change #(Finset.univ : Finset (Fin 3)) = 3
      decide
    · intro S _ _
      exact ⟨0, Finset.mem_univ _, fun x _ ↦ Finset.mem_univ x⟩
  have hnotE : ¬(2 ≤ #singleEdge3On3.edges) := by decide
  exact ⟨hcov, fun heul ↦ hnotE ((covering_isEulerian_iff hcov).mp heul)⟩

end NonVacuityWitnesses

end Papers.arxiv_2101_04561
