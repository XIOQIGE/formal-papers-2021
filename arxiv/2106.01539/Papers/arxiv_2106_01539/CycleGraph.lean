module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "Perfect Roman domination in
   middle graphs", arXiv:2106.01539, https://arxiv.org/abs/2106.01539. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01539.Characterization
public import Papers.arxiv_2106_01539.PathGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Card

/-!
# Perfect Middle Roman Domination on Cycle Graphs

Exact evaluation of the perfect middle Roman domination number
`perfectMiddleRomanDomNumber (SimpleGraph.cycleGraph n)` ($\gamma_{pR}^\star(C_n)$) for all
`n ≥ 3`:
- $\gamma_{pR}^\star(C_n) = n$ when $3 \mid n$, realized by transporting `pathPMRDF (n - 2)`
  across `cycleDeleteTwoIsoPath` between $C_n - \{n - 2, n - 1\}$ and $P_{n-2}$ and assigning
  weight `2` to the deleted edge $\{n - 2, n - 1\}$;
- $\gamma_{pR}^\star(C_n) = n + 1$ when $3 \nmid n$, proved by bipartite edge double-counting on
  any witness from `middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff` combined with
  `perfectMiddleRomanDomNumber_cycleGraph_le_add_one`,

all under standard Lean axioms.

## Main declarations

- **Two-vertex deletion isomorphism**: `cycleDeleteTwoIsoPath`, `cycleDeleteTwoIsoPath_def`,
  `cycleDeleteTwoIsoPath_apply_val`, `cycleDeleteTwoIsoPath_symm_apply_coe`,
  `cycleDeleteTwoEdgeToPath`.
- **Divisible-by-3 witness and formula**: `cyclePMRDF`, `cyclePMRDF_def`,
  `cyclePMRDF_isPerfectMiddleRomanDom`, `cyclePMRDF_weight`,
  `perfectMiddleRomanDomNumber_cycleGraph_of_dvd`.
- **Non-divisible-by-3 lower bound and formula**:
  `middleRomanDomNumber_cycleGraph_ne_perfectMiddleRomanDomNumber_of_not_dvd`,
  `perfectMiddleRomanDomNumber_cycleGraph_of_not_dvd`.
- **Main cycle formula and sanity checks**: `perfectMiddleRomanDomNumber_cycleGraph`,
  `perfectMiddleRomanDomNumber_cycleGraph_three`, `perfectMiddleRomanDomNumber_cycleGraph_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.01539v1`, Section 2):
- Proposition 2.4 (`\label{prop-2}`, `main.tex` L316–337): formalized as
  `perfectMiddleRomanDomNumber_cycleGraph` via `cycleDeleteTwoIsoPath`,
  `perfectMiddleRomanDomNumber_cycleGraph_of_dvd`, and
  `perfectMiddleRomanDomNumber_cycleGraph_of_not_dvd`.

## Formalization Notes

In `main.tex` L321–337, the proof invokes Theorem 2.2, whose literal condition (i) lacked the
non-$E_2$ edge restriction (i'). Here
the $3 \nmid n$ lower bound uses the repaired characterization
`middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff` together with
`claim1_vertexLevel_two_eq_empty` and `claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two`.
-/

public section

namespace Papers.arxiv_2106_01539

open SimpleGraph

/-! ### 1. Deleting Two Consecutive Vertices from a Cycle Graph -/

section CycleDeleteTwo

private lemma val_lt_sub_two_of_notMem {n : ℕ} (hn : 3 ≤ n) {v : Fin n}
    (hv : v ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))) :
    v.1 < n - 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Fin.ext_iff] at hv
  omega

private lemma notMem_of_val_lt_sub_two {n : ℕ} {v : Fin n} (hv : v.1 < n - 2) :
    v ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Fin.ext_iff]
  omega

private lemma cycleGraph_adj_of_lt_sub_two {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hu : u.1 < n - 2) (hv : v.1 < n - 2) :
    (cycleGraph n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n, a.1 < n - 2 → b.1 < n - 2 →
      ((a - b).val = 1 ↔ b.1 + 1 = a.1) := by
    intro a b ha hb
    by_cases hle : b ≤ a
    · rw [Fin.coe_sub_iff_le.mpr hle]
      omega
    · have hlt : a < b := lt_of_not_ge hle
      have hval : (a - b).val = n - b.1 + a.1 := by
        rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
      omega
  exact (or_congr (hsub u v hu hv) (hsub v u hv hu)).trans or_comm

/-- Deleting two consecutive vertices `n - 2` and `n - 1` from `cycleGraph n` (`3 ≤ n`) yields a
graph canonically isomorphic to `pathGraph (n - 2)`. -/
def cycleDeleteTwoIsoPath {n : ℕ} (hn : 3 ≤ n) :
    deleteVertices (cycleGraph n) ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) ≃g
      pathGraph (n - 2) where
  toFun x := ⟨x.1.1, val_lt_sub_two_of_notMem hn x.2⟩
  invFun k := ⟨⟨k.1, by omega⟩, notMem_of_val_lt_sub_two k.2⟩
  left_inv x := Subtype.ext (Fin.ext rfl)
  right_inv k := Fin.ext rfl
  map_rel_iff' {x y} := by
    rw [pathGraph_adj, deleteVertices_adj]
    exact (cycleGraph_adj_of_lt_sub_two hn
      (val_lt_sub_two_of_notMem hn x.2) (val_lt_sub_two_of_notMem hn y.2)).symm

/-- Definitional expansion of the forward map of `cycleDeleteTwoIsoPath`. -/
lemma cycleDeleteTwoIsoPath_def {n : ℕ} (hn : 3 ≤ n)
    (x : {v : Fin n // v ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))}) :
    cycleDeleteTwoIsoPath hn x =
      ⟨x.1.1, by
        have hx := x.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Fin.ext_iff] at hx
        omega⟩ := by rfl

/-- The forward map of `cycleDeleteTwoIsoPath` preserves vertex indices. -/
@[simp]
lemma cycleDeleteTwoIsoPath_apply_val {n : ℕ} (hn : 3 ≤ n)
    (x : {v : Fin n // v ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))}) :
    (cycleDeleteTwoIsoPath hn x).1 = x.1.1 := by rfl

/-- The inverse map of `cycleDeleteTwoIsoPath` preserves vertex indices. -/
@[simp]
lemma cycleDeleteTwoIsoPath_symm_apply_coe {n : ℕ} (hn : 3 ≤ n) (k : Fin (n - 2)) :
    ((cycleDeleteTwoIsoPath hn).symm k).1 = ⟨k.1, by omega⟩ := by rfl

/-- Map an edge of `cycleGraph n` whose endpoints both lie below `n - 2` to the corresponding
edge of `pathGraph (n - 2)`. -/
def cycleDeleteTwoEdgeToPath {n : ℕ} (hn : 3 ≤ n) (e : (cycleGraph n).edgeSet)
    (he : ∀ z : Fin n, z ∈ (e : Sym2 (Fin n)) → z.1 < n - 2) :
    (pathGraph (n - 2)).edgeSet :=
  ⟨e.1.map (fun z : Fin n ↦ if hz : z.1 < n - 2 then ⟨z.1, hz⟩ else ⟨0, by omega⟩), by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have ha : a.1 < n - 2 := he a (by simp)
    have hb : b.1 < n - 2 := he b (by simp)
    have hfa : (if hz : a.1 < n - 2 then (⟨a.1, hz⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
        ⟨a.1, ha⟩ := by
      split_ifs
      rfl
    have hfb : (if hz : b.1 < n - 2 then (⟨b.1, hz⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
        ⟨b.1, hb⟩ := by
      split_ifs
      rfl
    change Sym2.map _ s(a, b) ∈ (pathGraph (n - 2)).edgeSet
    simp only [Sym2.map_mk, hfa, hfb, mem_edgeSet, pathGraph_adj]
    exact (cycleGraph_adj_of_lt_sub_two hn ha hb).mp ((cycleGraph n).mem_edgeSet.mp hs)⟩

end CycleDeleteTwo

/-! ### 2. Divisible-by-3 PMRDF Witness and Exact Formula -/

section DivisibleCase

private lemma cycleGraph_adj_sub_two_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj']
  right
  rw [Fin.coe_sub_iff_le.mpr (Fin.mk_le_mk.mpr (by omega))]
  dsimp only
  omega

private lemma cycleGraph_adj_sub_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (u - v).val = 1 → v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = n - 1) := by
  intro huv
  by_cases hle : v ≤ u
  · left
    have hval : (u - v).val = u.val - v.val := Fin.coe_sub_iff_le.mpr hle
    omega
  · right
    have hlt : u < v := lt_of_not_ge hle
    have hval : (u - v).val = n - v.val + u.val := by
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cycleGraph_adj_last_set_neighbor {n : ℕ} (hn : 3 ≤ n) {z w : Fin n}
    (hz : z ∈ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)))
    (hw : w ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)))
    (hzw : (cycleGraph n).Adj z w) :
    w.1 = 0 ∨ w.1 = n - 3 := by
  have hw_lt : w.1 < n - 2 := val_lt_sub_two_of_notMem hn hw
  rw [cycleGraph_adj'] at hzw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hz
  rcases hzw with h | h
  · have h' := cycleGraph_adj_sub_iff hn z w h
    omega
  · have h' := cycleGraph_adj_sub_iff hn w z h
    omega

/-- Explicit perfect middle Roman dominating function on `cycleGraph n` (`3 ≤ n`, used when
`3 ∣ n`): transports `pathPMRDF (n - 2)` across `cycleDeleteTwoIsoPath`, assigns `2` to the edge
`{n - 2, n - 1}`, and assigns `0` to vertices `n - 2`, `n - 1` and the two bridge edges
`{n - 3, n - 2}` and `{n - 1, 0}`. -/
def cyclePMRDF {n : ℕ} (hn : 3 ≤ n) : Fin n ⊕ (cycleGraph n).edgeSet → ℕ
  | .inl v =>
      if hv : v.1 < n - 2 then pathPMRDF (n - 2) (.inl ⟨v.1, hv⟩) else 0
  | .inr e =>
      if e.1 = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 2
      else if he : ∀ z : Fin n, z ∈ (e : Sym2 (Fin n)) → z.1 < n - 2 then
        pathPMRDF (n - 2) (.inr (cycleDeleteTwoEdgeToPath hn e he))
      else 0

/-- Definitional expansion of `cyclePMRDF`. -/
lemma cyclePMRDF_def {n : ℕ} (hn : 3 ≤ n) :
    cyclePMRDF hn = fun
      | .inl v =>
          if hv : v.1 < n - 2 then pathPMRDF (n - 2) (.inl ⟨v.1, hv⟩) else 0
      | .inr e =>
          if e.1 = s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) then 2
          else if he : ∀ z : Fin n, z ∈ (e : Sym2 (Fin n)) → z.1 < n - 2 then
            pathPMRDF (n - 2) (.inr (cycleDeleteTwoEdgeToPath hn e he))
          else 0 := by
  funext x
  rcases x with v | e <;> rfl

private lemma cycleDeleteTwoEdgeToPath_lift {n : ℕ} (hn : 3 ≤ n)
    (e' : (deleteVertices (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))).edgeSet)
    (he : ∀ z : Fin n, z ∈ (deleteVerticesEdgeLift (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) e' : Sym2 (Fin n)) →
      z.1 < n - 2) :
    cycleDeleteTwoEdgeToPath hn (deleteVerticesEdgeLift (cycleGraph n) _ e') he =
      (cycleDeleteTwoIsoPath hn).lineGraph e' := by
  apply Subtype.ext
  rcases e' with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have ha : a.1.1 < n - 2 := val_lt_sub_two_of_notMem hn a.2
  have hb : b.1.1 < n - 2 := val_lt_sub_two_of_notMem hn b.2
  have hfa : (if hz : a.1.1 < n - 2 then (⟨a.1.1, hz⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
      cycleDeleteTwoIsoPath hn a := by
    split_ifs
    exact Fin.ext (cycleDeleteTwoIsoPath_apply_val hn a).symm
  have hfb : (if hz : b.1.1 < n - 2 then (⟨b.1.1, hz⟩ : Fin (n - 2)) else ⟨0, by omega⟩) =
      cycleDeleteTwoIsoPath hn b := by
    split_ifs
    exact Fin.ext (cycleDeleteTwoIsoPath_apply_val hn b).symm
  dsimp only [cycleDeleteTwoEdgeToPath]
  rw [deleteVerticesEdgeLift_coe]
  change Sym2.map _ (Sym2.map Subtype.val s(a, b)) = Sym2.map (cycleDeleteTwoIsoPath hn) s(a, b)
  simp only [Sym2.map_mk, hfa, hfb]

private lemma cyclePMRDF_inl_of_notMem {n : ℕ} (hn : 3 ≤ n) {v : Fin n}
    (hv : v ∉ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))) :
    cyclePMRDF hn (.inl v) =
      (pathPMRDF (n - 2) ∘ (cycleDeleteTwoIsoPath hn).middleGraph) (.inl ⟨v, hv⟩) := by
  have hv_lt : v.1 < n - 2 := val_lt_sub_two_of_notMem hn hv
  dsimp only [cyclePMRDF, Function.comp_apply]
  split_ifs
  rw [Iso.middleGraph_apply_inl]
  rfl

private lemma cyclePMRDF_inl_of_mem {n : ℕ} (hn : 3 ≤ n) {v : Fin n}
    (hv : v ∈ ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))) :
    cyclePMRDF hn (.inl v) = 0 := by
  dsimp only [cyclePMRDF]
  exact dite_eq_right_iff.mpr fun h ↦ absurd hv (notMem_of_val_lt_sub_two h)

private lemma cyclePMRDF_inl_le_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    cyclePMRDF hn (.inl v) ≤ 1 := by
  dsimp only [cyclePMRDF]
  split_ifs
  · rw [pathPMRDF_apply_inl]
    split_ifs <;> omega
  · omega

private lemma cyclePMRDF_inr_last {n : ℕ} (hn : 3 ≤ n) :
    cyclePMRDF hn (.inr ⟨s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩),
      (cycleGraph n).mem_edgeSet.mpr (cycleGraph_adj_sub_two_sub_one hn)⟩) = 2 := by
  dsimp only [cyclePMRDF]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma cyclePMRDF_inr_lift {n : ℕ} (hn : 3 ≤ n)
    (e' : (deleteVertices (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))).edgeSet) :
    cyclePMRDF hn (.inr (deleteVerticesEdgeLift (cycleGraph n)
        ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) e')) =
      (pathPMRDF (n - 2) ∘ (cycleDeleteTwoIsoPath hn).middleGraph) (.inr e') := by
  have hne : (deleteVerticesEdgeLift (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) e').1 ≠
      s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
    intro heq
    have hmem : (⟨n - 2, by omega⟩ : Fin n) ∈
        (deleteVerticesEdgeLift (cycleGraph n)
          ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) e' : Sym2 (Fin n)) := by
      rw [heq]
      simp
    exact notMem_of_mem_deleteVerticesEdgeLift hmem (by simp)
  have hall : ∀ z : Fin n, z ∈ (deleteVerticesEdgeLift (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) e' : Sym2 (Fin n)) →
      z.1 < n - 2 :=
    fun z hz ↦ val_lt_sub_two_of_notMem hn (notMem_of_mem_deleteVerticesEdgeLift hz)
  dsimp only [cyclePMRDF, Function.comp_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  split_ifs
  rw [Iso.middleGraph_apply_inr, cycleDeleteTwoEdgeToPath_lift hn e' hall]

private lemma cyclePMRDF_inr_of_not_lift {n : ℕ} (hn : 3 ≤ n) (e : (cycleGraph n).edgeSet)
    (hne : e.1 ≠ s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩))
    (hnl : ¬ ∃ e' : (deleteVertices (cycleGraph n)
      ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))).edgeSet,
      deleteVerticesEdgeLift (cycleGraph n) _ e' = e) :
    cyclePMRDF hn (.inr e) = 0 := by
  dsimp only [cyclePMRDF]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact dite_eq_right_iff.mpr fun hall ↦
    absurd
      (exists_deleteVerticesEdgeLift_of_forall e fun z hz ↦ notMem_of_val_lt_sub_two (hall z hz))
      hnl

/-- When `3 ≤ n` and `3 ∣ n`, `cyclePMRDF hn` is a perfect middle Roman dominating function on
`cycleGraph n`. -/
theorem cyclePMRDF_isPerfectMiddleRomanDom {n : ℕ} (hn : 3 ≤ n) (hd : 3 ∣ n) :
    IsPerfectMiddleRomanDom (cycleGraph n) (cyclePMRDF hn) := by
  classical
  let S₂ : Set (Fin n) := {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  let H := deleteVertices (cycleGraph n) S₂
  let iso := cycleDeleteTwoIsoPath hn
  let g : {v : Fin n // v ∉ S₂} ⊕ H.edgeSet → ℕ := pathPMRDF (n - 2) ∘ iso.middleGraph
  let e₀ : (cycleGraph n).edgeSet :=
    ⟨s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩),
      (cycleGraph n).mem_edgeSet.mpr (cycleGraph_adj_sub_two_sub_one hn)⟩
  have hg_inl : ∀ x : {v : Fin n // v ∉ S₂}, cyclePMRDF hn (.inl x.1) = g (.inl x) :=
    fun x ↦ cyclePMRDF_inl_of_notMem hn x.2
  have hg_inr : ∀ e' : H.edgeSet,
      cyclePMRDF hn (.inr (deleteVerticesEdgeLift (cycleGraph n) S₂ e')) = g (.inr e') :=
    fun e' ↦ cyclePMRDF_inr_lift hn e'
  have hg_pmrdf : IsPerfectMiddleRomanDom H g :=
    (isPerfectMiddleRomanDom_comp_iso_iff iso (pathPMRDF (n - 2))).mpr
      (pathPMRDF_isPerfectMiddleRomanDom (n - 2))
  have hmod1 : (n - 2) % 3 = 1 := by omega
  have hg_not_two : ∀ (e' : H.edgeSet) (x : {v : Fin n // v ∉ S₂}),
      x.1.1 = 0 ∨ x.1.1 = n - 3 → x ∈ (e' : Sym2 {v : Fin n // v ∉ S₂}) →
      g (.inr e') = 0 := by
    intro e' x hx03 hxe'
    have hmem : iso x ∈ (iso.lineGraph e' : Sym2 (Fin (n - 2))) := by
      rw [← middleGraph_adj_inl_inr, ← Iso.middleGraph_apply_inl iso x,
        ← Iso.middleGraph_apply_inr iso e', iso.middleGraph.map_rel_iff,
        middleGraph_adj_inl_inr]
      exact hxe'
    have hcases : (⟨0, by omega⟩ : Fin (n - 2)) ∈ (iso.lineGraph e' : Sym2 (Fin (n - 2))) ∨
        (⟨(n - 2) - 1, by omega⟩ : Fin (n - 2)) ∈ (iso.lineGraph e' : Sym2 (Fin (n - 2))) := by
      rcases hx03 with h0 | h3
      · left
        rwa [show (⟨0, by omega⟩ : Fin (n - 2)) = iso x from Fin.ext (by simp [iso, h0])]
      · right
        rwa [show (⟨(n - 2) - 1, by omega⟩ : Fin (n - 2)) = iso x from
          Fin.ext (by simp [iso, h3]; omega)]
    have hp := pathPMRDF_not_incident_two_of_mod_one hmod1 (iso.lineGraph e') hcases
    simpa [g, Iso.middleGraph_apply_inr] using hp
  rw [isPerfectMiddleRomanDom_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (v | e)
    · exact (cyclePMRDF_inl_le_one hn v).trans (by decide)
    · by_cases he₀ : e = e₀
      · subst he₀
        rw [cyclePMRDF_inr_last hn]
      · by_cases hex : ∃ e' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e' = e
        · obtain ⟨e', rfl⟩ := hex
          rw [hg_inr e']
          exact hg_pmrdf.le_two (.inr e')
        · rw [cyclePMRDF_inr_of_not_lift hn e (fun h ↦ he₀ (Subtype.ext h)) hex]
          omega
  · intro v hv0
    by_cases hvS : v ∈ S₂
    · refine ⟨e₀, ⟨?_, cyclePMRDF_inr_last hn⟩, fun e₁ ⟨hve₁, he₁2⟩ ↦ ?_⟩
      · rcases hvS with rfl | rfl <;> simp [e₀]
      · by_contra hne
        by_cases hex : ∃ e' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e' = e₁
        · obtain ⟨e', rfl⟩ := hex
          exact notMem_of_mem_deleteVerticesEdgeLift hve₁ hvS
        · rw [cyclePMRDF_inr_of_not_lift hn e₁ (fun h ↦ hne (Subtype.ext h)) hex] at he₁2
          omega
    · have hgv0 : g (.inl ⟨v, hvS⟩) = 0 := by
        rwa [← hg_inl ⟨v, hvS⟩]
      obtain ⟨e', ⟨hve', he'2⟩, huniq⟩ := hg_pmrdf.existsUnique_incident_eq_two hgv0
      refine ⟨deleteVerticesEdgeLift (cycleGraph n) S₂ e',
        ⟨(mem_deleteVerticesEdgeLift_iff e' ⟨v, hvS⟩).mpr hve', ?_⟩, ?_⟩
      · rw [hg_inr e', he'2]
      · intro e₁ ⟨hve₁, he₁2⟩
        have hne₀ : e₁ ≠ e₀ := by
          intro h
          subst h
          simp only [e₀, Sym2.mem_iff] at hve₁
          exact hvS hve₁
        by_cases hex : ∃ e₁' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e₁' = e₁
        · obtain ⟨e₁', rfl⟩ := hex
          rw [hg_inr e₁'] at he₁2
          have heq' : e₁' = e' :=
            huniq e₁' ⟨(mem_deleteVerticesEdgeLift_iff e₁' ⟨v, hvS⟩).mp hve₁, he₁2⟩
          rw [heq']
        · rw [cyclePMRDF_inr_of_not_lift hn e₁ (fun h ↦ hne₀ (Subtype.ext h)) hex] at he₁2
          omega
  · intro e he0
    have hne₀ : e ≠ e₀ := fun h ↦ by
      rw [h, cyclePMRDF_inr_last hn] at he0
      omega
    by_cases hex : ∃ e' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e' = e
    · obtain ⟨e', rfl⟩ := hex
      have hge'0 : g (.inr e') = 0 := by
        rwa [← hg_inr e']
      obtain ⟨y', ⟨hadj', hy'2⟩, huniq⟩ := hg_pmrdf.existsUnique_adj_middleGraph_eq_two hge'0
      have hy'_inr : ∃ e₁' : H.edgeSet, y' = .inr e₁' := by
        rcases y' with x | e₁'
        · have hx1 : g (.inl x) ≤ 1 := by
            rw [← hg_inl x]
            exact cyclePMRDF_inl_le_one hn x.1
          omega
        · exact ⟨e₁', rfl⟩
      obtain ⟨e₁', rfl⟩ := hy'_inr
      obtain ⟨he'_ne, x, hxe', hxe₁'⟩ := ((H.middleGraph_adj_inr_inr e' e₁').mp hadj')
      refine ⟨.inr (deleteVerticesEdgeLift (cycleGraph n) S₂ e₁'), ⟨?_, ?_⟩, ?_⟩
      · refine (middleGraph_adj_inr_inr (cycleGraph n) _ _).mpr ⟨?_, x.1, ?_, ?_⟩
        · exact fun h ↦ he'_ne (deleteVerticesEdgeLift_injective (cycleGraph n) S₂ h)
        · exact (mem_deleteVerticesEdgeLift_iff e' x).mpr hxe'
        · exact (mem_deleteVerticesEdgeLift_iff e₁' x).mpr hxe₁'
      · rw [hg_inr e₁', hy'2]
      · rintro (v | e₂) ⟨hadj₂, hy₂2⟩
        · have hv1 := cyclePMRDF_inl_le_one hn v
          omega
        · obtain ⟨he_ne₂, z, hze, hze₂⟩ := (middleGraph_adj_inr_inr (cycleGraph n) _ e₂).mp hadj₂
          have hzS : z ∉ S₂ := notMem_of_mem_deleteVerticesEdgeLift hze
          have he₂_ne₀ : e₂ ≠ e₀ := fun h ↦ by
            subst h
            simp only [e₀, Sym2.mem_iff] at hze₂
            exact hzS hze₂
          by_cases hex₂ : ∃ e₂' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e₂' = e₂
          · obtain ⟨e₂', rfl⟩ := hex₂
            rw [hg_inr e₂'] at hy₂2
            have hadjH : H.middleGraph.Adj (.inr e') (.inr e₂') :=
              (H.middleGraph_adj_inr_inr e' e₂').mpr ⟨fun h ↦ he_ne₂ (congrArg _ h), ⟨z, hzS⟩,
                (mem_deleteVerticesEdgeLift_iff e' ⟨z, hzS⟩).mp hze,
                (mem_deleteVerticesEdgeLift_iff e₂' ⟨z, hzS⟩).mp hze₂⟩
            have heq := Sum.inr.inj (huniq (.inr e₂') ⟨hadjH, hy₂2⟩)
            rw [heq]
          · rw [cyclePMRDF_inr_of_not_lift hn e₂ (fun h ↦ he₂_ne₀ (Subtype.ext h)) hex₂] at hy₂2
            omega
    · have hex_z₀ : ∃ z₀ ∈ (e : Sym2 (Fin n)), z₀ ∈ S₂ := by
        by_contra! hall
        exact hex (exists_deleteVerticesEdgeLift_of_forall e hall)
      obtain ⟨z₀, hz₀e, hz₀S⟩ := hex_z₀
      refine ⟨.inr e₀, ⟨?_, cyclePMRDF_inr_last hn⟩, ?_⟩
      · refine (middleGraph_adj_inr_inr (cycleGraph n) e e₀).mpr ⟨hne₀, z₀, hz₀e, ?_⟩
        rcases hz₀S with rfl | rfl <;> simp [e₀]
      · rintro (v | e₁) ⟨hadj₁, hy₁2⟩
        · have hv1 := cyclePMRDF_inl_le_one hn v
          omega
        · by_contra hne_e₀
          have he₁_ne₀ : e₁ ≠ e₀ := fun h ↦ hne_e₀ (congrArg Sum.inr h)
          by_cases hex₁ : ∃ e₁' : H.edgeSet, deleteVerticesEdgeLift (cycleGraph n) S₂ e₁' = e₁
          · obtain ⟨e₁', rfl⟩ := hex₁
            rw [hg_inr e₁'] at hy₁2
            obtain ⟨_, w, hwe, hwe₁⟩ := (middleGraph_adj_inr_inr (cycleGraph n) e _).mp hadj₁
            have hwS : w ∉ S₂ := notMem_of_mem_deleteVerticesEdgeLift hwe₁
            have hz₀w : z₀ ≠ w := fun h ↦ hwS (h ▸ hz₀S)
            have hadj_zw : (cycleGraph n).Adj z₀ w := by
              have hs : (e : Sym2 (Fin n)) = s(z₀, w) := by
                rcases e with ⟨s, hs⟩
                induction s using Sym2.ind with | _ a b =>
                rcases Sym2.mem_iff.mp hz₀e with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact absurd rfl hz₀w
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl hz₀w
              exact (cycleGraph n).mem_edgeSet.mp (hs ▸ e.2)
            have hw03 := cycleGraph_adj_last_set_neighbor hn hz₀S hwS hadj_zw
            have h0 := hg_not_two e₁' ⟨w, hwS⟩ hw03
              ((mem_deleteVerticesEdgeLift_iff e₁' ⟨w, hwS⟩).mp hwe₁)
            omega
          · rw [cyclePMRDF_inr_of_not_lift hn e₁ (fun h ↦ he₁_ne₀ (Subtype.ext h)) hex₁] at hy₁2
            omega

/-- The total weight of `cyclePMRDF hn` on `cycleGraph n` equals `n` for every `3 ≤ n`. -/
theorem cyclePMRDF_weight {n : ℕ} (hn : 3 ≤ n) :
    middleWeight (cycleGraph n) (cyclePMRDF hn) = n := by
  classical
  let S₂ : Set (Fin n) := {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  let H := deleteVertices (cycleGraph n) S₂
  let iso := cycleDeleteTwoIsoPath hn
  let g : {v : Fin n // v ∉ S₂} ⊕ H.edgeSet → ℕ := pathPMRDF (n - 2) ∘ iso.middleGraph
  let e₀ : (cycleGraph n).edgeSet :=
    ⟨s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩),
      (cycleGraph n).mem_edgeSet.mpr (cycleGraph_adj_sub_two_sub_one hn)⟩
  let _ : Fintype (cycleGraph n).edgeSet := Fintype.ofFinite (cycleGraph n).edgeSet
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hg_wt : middleWeight H g = n - 2 := by
    rw [middleWeight_comp_iso iso (pathPMRDF (n - 2)), pathPMRDF_weight (n - 2)]
  have hV_sum :
      ∑ v : Fin n, cyclePMRDF hn (.inl v) = ∑ x : {v : Fin n // v ∉ S₂}, g (.inl x) := by
    have hsub : ∑ v : Fin n, cyclePMRDF hn (.inl v) =
        ∑ v ∈ Finset.univ.image (Subtype.val : {v : Fin n // v ∉ S₂} → Fin n),
          cyclePMRDF hn (.inl v) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
      have hvS : v ∈ S₂ := by
        by_contra hvn
        exact hv (Finset.mem_image.mpr ⟨⟨v, hvn⟩, Finset.mem_univ _, rfl⟩)
      exact cyclePMRDF_inl_of_mem hn hvS
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact cyclePMRDF_inl_of_notMem hn x.2
  have hE_sum : ∑ e : (cycleGraph n).edgeSet, cyclePMRDF hn (.inr e) =
      2 + ∑ e' : H.edgeSet, g (.inr e') := by
    let lift := deleteVerticesEdgeLift (cycleGraph n) S₂
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), cyclePMRDF_inr_last hn]
    have hsub_img : Finset.univ.image lift ⊆ Finset.univ.erase e₀ := by
      intro e he
      obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have hu : (⟨n - 2, by omega⟩ : Fin n) ∈ (lift e' : Sym2 (Fin n)) := heq ▸ by simp [e₀]
      exact notMem_of_mem_deleteVerticesEdgeLift hu (by simp [S₂])
    have hsub : ∑ e ∈ Finset.univ.erase e₀, cyclePMRDF hn (.inr e) =
        ∑ e ∈ Finset.univ.image lift, cyclePMRDF hn (.inr e) := by
      refine (Finset.sum_subset hsub_img fun e he_er he_img ↦ ?_).symm
      have hne₀ : e ≠ e₀ := (Finset.mem_erase.mp he_er).1
      have hnl : ¬ ∃ e' : H.edgeSet, lift e' = e :=
        fun ⟨e', heq⟩ ↦ he_img (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, heq⟩)
      exact cyclePMRDF_inr_of_not_lift hn e (fun h ↦ hne₀ (Subtype.ext h)) hnl
    rw [hsub,
      Finset.sum_image (fun _ _ _ _ h ↦ deleteVerticesEdgeLift_injective (cycleGraph n) S₂ h)]
    have hsum_eq : ∑ e' : H.edgeSet, cyclePMRDF hn (.inr (lift e')) =
        ∑ e' : H.edgeSet, g (.inr e') :=
      Finset.sum_congr rfl fun e' _ ↦ cyclePMRDF_inr_lift hn e'
    rw [hsum_eq]
  rw [middleWeight_eq_sum_add (cycleGraph n) (cyclePMRDF hn), hV_sum, hE_sum]
  have hwg_add : middleWeight H g =
      ∑ x : {v : Fin n // v ∉ S₂}, g (.inl x) + ∑ e' : H.edgeSet, g (.inr e') :=
    middleWeight_eq_sum_add H g
  omega

/-- When `3 ≤ n` and `3 ∣ n`, the perfect middle Roman domination number of `cycleGraph n` equals
`n`. -/
theorem perfectMiddleRomanDomNumber_cycleGraph_of_dvd {n : ℕ} (hn : 3 ≤ n) (hd : 3 ∣ n) :
    perfectMiddleRomanDomNumber (cycleGraph n) = n := by
  apply le_antisymm
  · exact (perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom
      (cyclePMRDF_isPerfectMiddleRomanDom hn hd)).trans_eq (cyclePMRDF_weight hn)
  · calc
      n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ = middleRomanDomNumber (cycleGraph n) :=
          (middleRomanDomNumber_eq_card (cycleGraph n)).symm
      _ ≤ perfectMiddleRomanDomNumber (cycleGraph n) :=
          middleRomanDomNumber_le_perfectMiddleRomanDomNumber (cycleGraph n)

end DivisibleCase

/-! ### 3. Non-Divisible-by-3 Lower Bound and Exact Formula -/

section NonDivisibleCase

private lemma exists_adj_eq_of_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) {u : V} (hu : u ∈ (e : Sym2 V)) :
    ∃ w : V, G.Adj u w ∧ (e : Sym2 V) = s(u, w) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact ⟨b, hs, rfl⟩
  · exact ⟨a, hs.symm, Sym2.eq_swap⟩

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

/-- When `3 ≤ n` and `¬ 3 ∣ n`, the middle Roman domination number and perfect middle Roman
domination number of `cycleGraph n` are distinct. -/
theorem middleRomanDomNumber_cycleGraph_ne_perfectMiddleRomanDomNumber_of_not_dvd
    {n : ℕ} (hn : 3 ≤ n) (hnd : ¬ 3 ∣ n) :
    middleRomanDomNumber (cycleGraph n) ≠ perfectMiddleRomanDomNumber (cycleGraph n) := by
  classical
  intro heq
  obtain ⟨f, hf, hi', hii⟩ :=
    (middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff (cycleGraph n)).mp heq
  let _ : Fintype (cycleGraph n).edgeSet := Fintype.ofFinite (cycleGraph n).edgeSet
  let E₂ : Finset (cycleGraph n).edgeSet := Finset.univ.filter fun e ↦ e ∈ edgeLevel f 2
  let S : Finset (Fin n) := Finset.univ.filter fun u ↦ ∃ e ∈ E₂, u ∈ (e : Sym2 (Fin n))
  let V₁ : Finset (Fin n) := Finset.univ.filter fun w ↦ w ∈ vertexLevel f 1
  have hS_zero : ∀ u ∈ S, f (.inl u) = 0 := by
    intro u hu
    obtain ⟨e, he, hue⟩ := (Finset.mem_filter.mp hu).2
    have he2 : e ∈ edgeLevel f 2 := (Finset.mem_filter.mp he).2
    exact (mem_vertexLevel_iff f 0 u).mp
      (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf he2 hue)
  have hdisj : Disjoint S V₁ := Finset.disjoint_left.mpr fun u huS huV₁ ↦ by
    have h0 := hS_zero u huS
    have h1 : f (.inl u) = 1 := (mem_vertexLevel_iff f 1 u).mp (Finset.mem_filter.mp huV₁).2
    omega
  have hunion : S ∪ V₁ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv_le : f (.inl v) ≤ 2 := hf.isMiddleRomanDom.le_two (.inl v)
    have hv_ne2 : f (.inl v) ≠ 2 := fun h2 ↦ by
      have hv2 : v ∈ vertexLevel f 2 := (mem_vertexLevel_iff f 2 v).mpr h2
      rw [claim1_vertexLevel_two_eq_empty hf] at hv2
      exact hv2
    rcases (by omega : f (.inl v) = 0 ∨ f (.inl v) = 1) with hv0 | hv1
    · left
      obtain ⟨e, hve, he2⟩ := hf.isMiddleRomanDom.exists_incident_eq_two hv0
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, (mem_edgeLevel_iff f 2 e).mpr he2⟩, hve⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (mem_vertexLevel_iff f 1 v).mpr hv1⟩
  have hn_split : S.card + V₁.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hE₂_disj : ∀ e₁ ∈ E₂, ∀ e₂ ∈ E₂, e₁ ≠ e₂ →
      ∀ u : Fin n, u ∈ (e₁ : Sym2 (Fin n)) → u ∈ (e₂ : Sym2 (Fin n)) → False := by
    intro e₁ he₁ e₂ he₂ hne u hu₁ hu₂
    obtain ⟨w, huw, he₂_eq⟩ := exists_adj_eq_of_mem_edgeSet e₂ hu₂
    have hs_ne : s(u, w) ≠ (e₁ : Sym2 (Fin n)) :=
      fun h ↦ hne (Subtype.ext (he₂_eq.trans h).symm)
    have hw1 : f (.inl w) = 1 := (mem_vertexLevel_iff f 1 w).mp
      (hi' e₁ u w (Finset.mem_filter.mp he₁).2 hu₁ huw hs_ne)
    have hw0 : f (.inl w) = 0 := (mem_vertexLevel_iff f 0 w).mp
      (claim3_mem_vertexLevel_zero_of_mem_edgeLevel_two hf (Finset.mem_filter.mp he₂).2
        (by simp [he₂_eq]))
    omega
  have hS_card : S.card = 2 * E₂.card := by
    let fiber : (cycleGraph n).edgeSet → Finset (Fin n) :=
      fun e ↦ Finset.univ.filter fun u : Fin n ↦ u ∈ (e : Sym2 (Fin n))
    have hS_eq : S = E₂.biUnion fiber := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    have hdisj_fib : Set.PairwiseDisjoint (E₂ : Set (cycleGraph n).edgeSet) fiber := by
      intro e₁ he₁ e₂ he₂ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      exact hE₂_disj e₁ he₁ e₂ he₂ hne u (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    have hfib_card : ∀ e : (cycleGraph n).edgeSet, (fiber e).card = 2 := by
      intro ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := ((cycleGraph n).mem_edgeSet.mp hs).ne
      have hpair : fiber ⟨s(a, b), hs⟩ = {a, b} := by
        ext u
        simp [fiber, Sym2.mem_iff]
      rw [hpair, Finset.card_pair hab]
    rw [hS_eq, Finset.card_biUnion hdisj_fib]
    calc
      ∑ e ∈ E₂, (fiber e).card = ∑ _ ∈ E₂, 2 := Finset.sum_congr rfl fun e _ ↦ hfib_card e
      _ = 2 * E₂.card := by simp [mul_comm]
  let B : Finset (Fin n × Fin n) := (S ×ˢ V₁).filter fun p ↦ (cycleGraph n).Adj p.1 p.2
  have hB_left : B.card = ∑ u ∈ S, ((cycleGraph n).neighborFinset u ∩ V₁).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hB_right : B.card = ∑ w ∈ V₁, ((cycleGraph n).neighborFinset w ∩ S).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
  have hS_deg : ∀ u ∈ S, ((cycleGraph n).neighborFinset u ∩ V₁).card = 1 := by
    intro u hu
    obtain ⟨e, he, hue⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨v, huv, he_eq⟩ := exists_adj_eq_of_mem_edgeSet e hue
    have hv_nbr : v ∈ (cycleGraph n).neighborFinset u := (mem_neighborFinset _ u v).mpr huv
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he, by simp [he_eq]⟩
    have hv_notV₁ : v ∉ V₁ := Finset.disjoint_left.mp hdisj hvS
    have hinter :
        (cycleGraph n).neighborFinset u ∩ V₁ = ((cycleGraph n).neighborFinset u).erase v := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hw_nbr, hwV₁⟩
        exact ⟨fun h ↦ hv_notV₁ (h ▸ hwV₁), hw_nbr⟩
      · rintro ⟨hwv, hw_nbr⟩
        refine ⟨hw_nbr, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩⟩
        have huw : (cycleGraph n).Adj u w := (mem_neighborFinset _ u w).mp hw_nbr
        have hsw_ne : s(u, w) ≠ (e : Sym2 (Fin n)) := by
          intro h
          rw [he_eq, Sym2.eq_iff] at h
          rcases h with ⟨_, hwv'⟩ | ⟨huv', _⟩
          · exact hwv hwv'
          · exact huv.ne huv'
        exact hi' e u w (Finset.mem_filter.mp he).2 hue huw hsw_ne
    rw [hinter, Finset.card_erase_of_mem hv_nbr, card_neighborFinset_eq_degree,
      cycleGraph_degree_eq_two hn u]
  have hV₁_deg : ∀ w ∈ V₁, ((cycleGraph n).neighborFinset w ∩ S).card = 2 := by
    intro w hw
    let T : Set (Fin n) := {u : Fin n | ∃ e ∈ edgeLevel f 2, u ∈ (e : Sym2 (Fin n))}
    have hw_notS : w ∉ S := Finset.disjoint_right.mp hdisj hw
    have hwT : w ∉ T := fun ⟨e, he, hwe⟩ ↦
      hw_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, hwe⟩)
    have hinter : (cycleGraph n).neighborFinset w ∩ S = (cycleGraph n).neighborFinset w := by
      refine Finset.inter_eq_left.mpr fun u hu_nbr ↦ ?_
      by_contra huS
      have huT : u ∉ T := fun ⟨e, he, hue⟩ ↦
        huS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, e,
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, hue⟩)
      have hadj : (deleteVertices (cycleGraph n) T).Adj ⟨w, hwT⟩ ⟨u, huT⟩ :=
        (deleteVertices_adj (cycleGraph n) T _ _).mpr ((mem_neighborFinset _ w u).mp hu_nbr)
      rw [hii] at hadj
      exact hadj
    rw [hinter, card_neighborFinset_eq_degree, cycleGraph_degree_eq_two hn w]
  have hS_eq_two_V₁ : S.card = 2 * V₁.card := by
    have hL : B.card = S.card := by
      rw [hB_left]
      calc
        ∑ u ∈ S, ((cycleGraph n).neighborFinset u ∩ V₁).card = ∑ _ ∈ S, 1 :=
          Finset.sum_congr rfl hS_deg
        _ = S.card := by simp
    have hR : B.card = 2 * V₁.card := by
      rw [hB_right]
      calc
        ∑ w ∈ V₁, ((cycleGraph n).neighborFinset w ∩ S).card = ∑ _ ∈ V₁, 2 :=
          Finset.sum_congr rfl hV₁_deg
        _ = 2 * V₁.card := by simp [mul_comm]
    omega
  have hdvd : 3 ∣ n := ⟨E₂.card, by omega⟩
  exact hnd hdvd

/-- When `3 ≤ n` and `¬ 3 ∣ n`, the perfect middle Roman domination number of `cycleGraph n`
equals `n + 1`. -/
theorem perfectMiddleRomanDomNumber_cycleGraph_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hnd : ¬ 3 ∣ n) :
    perfectMiddleRomanDomNumber (cycleGraph n) = n + 1 := by
  have hne : middleRomanDomNumber (cycleGraph n) ≠ perfectMiddleRomanDomNumber (cycleGraph n) :=
    middleRomanDomNumber_cycleGraph_ne_perfectMiddleRomanDomNumber_of_not_dvd hn hnd
  have hcard : middleRomanDomNumber (cycleGraph n) = n := by
    rw [middleRomanDomNumber_eq_card, Fintype.card_fin]
  have hle1 : middleRomanDomNumber (cycleGraph n) ≤ perfectMiddleRomanDomNumber (cycleGraph n) :=
    middleRomanDomNumber_le_perfectMiddleRomanDomNumber (cycleGraph n)
  have hle2 : perfectMiddleRomanDomNumber (cycleGraph n) ≤ n + 1 :=
    perfectMiddleRomanDomNumber_cycleGraph_le_add_one hn
  omega

/-- Exact formula for the perfect middle Roman domination number of `cycleGraph n` (`3 ≤ n`):
$\gamma_{pR}^\star(C_n) = n$ if $3 \mid n$, and $n + 1$ otherwise. -/
theorem perfectMiddleRomanDomNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    perfectMiddleRomanDomNumber (cycleGraph n) = if 3 ∣ n then n else n + 1 := by
  split_ifs with hd
  · exact perfectMiddleRomanDomNumber_cycleGraph_of_dvd hn hd
  · exact perfectMiddleRomanDomNumber_cycleGraph_of_not_dvd hn hd

/-- Sanity check on the 3-cycle: `perfectMiddleRomanDomNumber (cycleGraph 3) = 3`. -/
theorem perfectMiddleRomanDomNumber_cycleGraph_three :
    perfectMiddleRomanDomNumber (cycleGraph 3) = 3 :=
  (perfectMiddleRomanDomNumber_cycleGraph (by decide)).trans (by decide)

/-- Sanity check on the 4-cycle: `perfectMiddleRomanDomNumber (cycleGraph 4) = 5`. -/
theorem perfectMiddleRomanDomNumber_cycleGraph_four :
    perfectMiddleRomanDomNumber (cycleGraph 4) = 5 :=
  (perfectMiddleRomanDomNumber_cycleGraph (by decide)).trans (by decide)

end NonDivisibleCase

end Papers.arxiv_2106_01539

end
