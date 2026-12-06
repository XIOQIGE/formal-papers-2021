module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsFamilies

import Papers.arxiv_2112_07524.ExcludedGrid.RectGrid
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Walls `W_r`, Weakly Subdivided Walls `dot(W_r)`, and the Universal Obstruction Set `etwUnivObs`

This module defines `wallSimpleGraph`, `wallGraph`, `dotWall`, `etwUnivObs`, and
`wallImmersionParam`, and establishes degree bounds, `rectGridGraph r r ≤_m W_r`, treewidth
lower bounds, subgraph monotonicity `W_r ⊆ W_{r+1}`, biconnectedness, and boundedness of the
obstruction-family index set.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 4. Walls `W_r` and Weak Subdivisions `dot(W_r)` -/

section WallFamily

/-- Predicate selecting vertices kept in the `r`-wall `W_r` after removing the two degree-`1`
corners of the `(2r × r)` brick-wall grid. -/
@[expose] def wallKeep (r : ℕ) (p : Fin (2 * r) × Fin r) : Bool :=
  !(decide (p.1.1 = 2 * r - 1 ∧ p.2.1 = 0) ||
    decide (p.2.1 = r - 1 ∧ ((r % 2 = 1 ∧ p.1.1 = 0) ∨ (r % 2 = 0 ∧ p.1.1 = 2 * r - 1))))

/-- Raw `(2r × r)` grid with vertical edges `{(x, y), (x, y+1)}` removed for odd `x + y`. -/
@[expose] def wallRawGraph (r : ℕ) : SimpleGraph (Fin (2 * r) × Fin r) where
  Adj p q :=
    (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
    (p.1 = q.1 ∧ ((p.2.1 + 1 = q.2.1 ∧ (p.1.1 + p.2.1) % 2 = 0) ∨
      (q.2.1 + 1 = p.2.1 ∧ (q.1.1 + q.2.1) % 2 = 0)))
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨h2, h1 | h1⟩ | ⟨h1, ⟨h2, hp⟩ | ⟨h2, hp⟩⟩
    · exact Or.inl ⟨h2.symm, Or.inr h1⟩
    · exact Or.inl ⟨h2.symm, Or.inl h1⟩
    · exact Or.inr ⟨h1.symm, Or.inr ⟨h2, hp⟩⟩
    · exact Or.inr ⟨h1.symm, Or.inl ⟨h2, hp⟩⟩⟩
  loopless := ⟨fun p h ↦ by rcases h with ⟨_, h | h⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega⟩

/-- Adjacency characterization of `wallRawGraph r`. -/
lemma wallRawGraph_adj_iff (r : ℕ) (p q : Fin (2 * r) × Fin r) :
    (wallRawGraph r).Adj p q ↔
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) ∨
      (p.1 = q.1 ∧ ((p.2.1 + 1 = q.2.1 ∧ (p.1.1 + p.2.1) % 2 = 0) ∨
        (q.2.1 + 1 = p.2.1 ∧ (q.1.1 + q.2.1) % 2 = 0))) := Iff.rfl

/-- Decidability of adjacency in `wallRawGraph r`. -/
local instance instDecidableRelWallRawGraph (r : ℕ) : DecidableRel (wallRawGraph r).Adj := by
  intro p q; dsimp only [wallRawGraph]; infer_instance

private lemma wallKeep_true_iff (r : ℕ) (x : Fin (2 * r)) (y : Fin r) :
    wallKeep r (x, y) = true ↔
      ¬ (x.1 = 2 * r - 1 ∧ y.1 = 0) ∧
      ¬ (y.1 = r - 1 ∧ ((r % 2 = 1 ∧ x.1 = 0) ∨ (r % 2 = 0 ∧ x.1 = 2 * r - 1))) := by
  simp only [wallKeep, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]

private lemma wallKeep_mk {r x y : ℕ} (hx : x < 2 * r) (hy : y < r)
    (h1 : ¬ (x = 2 * r - 1 ∧ y = 0))
    (h2 : ¬ (y = r - 1 ∧ ((r % 2 = 1 ∧ x = 0) ∨ (r % 2 = 0 ∧ x = 2 * r - 1)))) :
    wallKeep r (⟨x, hx⟩, ⟨y, hy⟩) = true :=
  (wallKeep_true_iff r ⟨x, hx⟩ ⟨y, hy⟩).mpr ⟨h1, h2⟩

/-- The simple `r`-wall graph `W_r` (`r ≥ 2`) on the kept grid vertices `{p // wallKeep r p}`. -/
@[expose] def wallSimpleGraph (r : ℕ) (_hr : 2 ≤ r) :
    SimpleGraph {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
  (wallRawGraph r).induce {p | wallKeep r p = true}

private lemma wallSimpleGraph_adj_iff {r : ℕ} {hr : 2 ≤ r}
    {u v : {p : Fin (2 * r) × Fin r // wallKeep r p = true}} :
    (wallSimpleGraph r hr).Adj u v ↔
      (u.1.2 = v.1.2 ∧ (u.1.1.1 + 1 = v.1.1.1 ∨ v.1.1.1 + 1 = u.1.1.1)) ∨
      (u.1.1 = v.1.1 ∧ ((u.1.2.1 + 1 = v.1.2.1 ∧ (u.1.1.1 + u.1.2.1) % 2 = 0) ∨
        (v.1.2.1 + 1 = u.1.2.1 ∧ (v.1.1.1 + v.1.2.1) % 2 = 0))) := Iff.rfl

/-- Decidability of adjacency in `wallSimpleGraph r hr`. -/
local instance instDecidableRelWallSimpleGraph (r : ℕ) (hr : 2 ≤ r) :
    DecidableRel (wallSimpleGraph r hr).Adj := by
  intro p q; dsimp only [wallSimpleGraph, SimpleGraph.induce]; infer_instance

/-- The `r`-wall `W_r` (`r ≥ 2`) as a `FinMultigraph`. -/
@[expose] noncomputable def wallGraph (r : ℕ) (hr : 2 ≤ r) : FinMultigraph :=
  simpleGraphToFinMultigraph (wallSimpleGraph r hr)

/-- The weak subdivision `dot(W_r)` (`r ≥ 2`) as a `FinMultigraph`. -/
@[expose] noncomputable def dotWall (r : ℕ) (hr : 2 ≤ r) : FinMultigraph :=
  weakSubdiv (wallGraph r hr)

/-- Characterization of `dotWall r hr` as `weakSubdiv (wallGraph r hr)`. -/
lemma dotWall_eq (r : ℕ) (hr : 2 ≤ r) : dotWall r hr = weakSubdiv (wallGraph r hr) := rfl

/-- Every vertex of `wallSimpleGraph r hr` has degree at least `2` and at most `3`. -/
theorem wallSimpleGraph_deg_bounds {r : ℕ} (hr : 2 ≤ r)
    (v : {p : Fin (2 * r) × Fin r // wallKeep r p = true}) :
    2 ≤ ((wallSimpleGraph r hr).neighborSet v).ncard ∧
      ((wallSimpleGraph r hr).neighborSet v).ncard ≤ 3 := by
  classical
  let x := v.1.1.1; let y := v.1.2.1
  have hxLt : x < 2 * r := v.1.1.isLt
  have hyLt : y < r := v.1.2.isLt
  have hkeep : ¬ (x = 2 * r - 1 ∧ y = 0) ∧
      ¬ (y = r - 1 ∧ ((r % 2 = 1 ∧ x = 0) ∨ (r % 2 = 0 ∧ x = 2 * r - 1))) := by
    have hk := v.2
    simp only [wallKeep, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk
    exact hk
  -- Upper bound `≤ 3`: at most left (`x - 1`), right (`x + 1`), and at most one vertical neighbor
  -- (up if `(x + y) % 2 = 0`, down if `(x + y) % 2 = 1`)!
  have hle3 : ((wallSimpleGraph r hr).neighborSet v).ncard ≤ 3 := by
    let pL : Fin (2 * r) × Fin r := (⟨x - 1, by omega⟩, v.1.2)
    let pR : Fin (2 * r) × Fin r := (⟨min (x + 1) (2 * r - 1), by omega⟩, v.1.2)
    let pV : Fin (2 * r) × Fin r :=
      if (x + y) % 2 = 0 then (v.1.1, ⟨min (y + 1) (r - 1), by omega⟩)
      else (v.1.1, ⟨y - 1, by omega⟩)
    have hsub : Subtype.val '' (wallSimpleGraph r hr).neighborSet v ⊆ {pL, pR, pV} := by
      rintro _ ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborSet, wallSimpleGraph_adj_iff] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hw with ⟨h2, h1 | h1⟩ | ⟨h1, ⟨h2, hp⟩ | ⟨h2, hp⟩⟩
      · right; left; exact Prod.ext (Fin.ext (by dsimp only [pR]; omega)) h2.symm
      · left; exact Prod.ext (Fin.ext (by dsimp only [pL]; omega)) h2.symm
      · right; right; dsimp only [pV, x, y]; simp only [hp, ↓reduceIte]
        exact Prod.ext h1.symm (Fin.ext (by dsimp only; omega))
      · right; right
        have hodd : ¬ (x + y) % 2 = 0 := by
          have : w.1.1.1 = x := (congrArg Fin.val h1).symm
          omega
        dsimp only [pV]; simp only [hodd, ↓reduceIte]
        exact Prod.ext h1.symm (Fin.ext (by dsimp only; omega))
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    have h2 := (Set.ncard_insert_le pR ({pV} : Set _)).trans (by rw [Set.ncard_singleton])
    omega
  -- Lower bound `≥ 2`: check horizontal & vertical neighbors explicitly!
  have hge2 : 2 ≤ ((wallSimpleGraph r hr).neighborSet v).ncard := by
    have hpair : ∀ (a b : {p : Fin (2 * r) × Fin r // wallKeep r p = true}),
        a ≠ b → (wallSimpleGraph r hr).Adj v a → (wallSimpleGraph r hr).Adj v b →
        2 ≤ ((wallSimpleGraph r hr).neighborSet v).ncard := by
      intro a b hab hva hvb
      calc 2 = ({a, b} : Set _).ncard := (Set.ncard_pair hab).symm
        _ ≤ _ := Set.ncard_le_ncard (by
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl <;> exact (SimpleGraph.mem_neighborSet _ _ _).mpr ‹_›)
          (Set.toFinite _)
    by_cases hx0 : x = 0
    · -- Right neighbor `(1, y)` always exists!
      let a : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
        ⟨(⟨1, by omega⟩, v.1.2), wallKeep_mk (by omega) hyLt (by omega) (by omega)⟩
      have hva : (wallSimpleGraph r hr).Adj v a :=
        wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only [a]; omega)⟩)
      by_cases hp : (x + y) % 2 = 0
      · -- Vertical up neighbor `(0, y + 1)` exists (`y < r - 1` by `hkeep`).
        have hylt' : y + 1 < r := by omega
        let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
          ⟨(v.1.1, ⟨y + 1, hylt'⟩), wallKeep_mk hxLt hylt' (by omega) (by omega)⟩
        exact hpair a b
          (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
          hva (wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, hp⟩⟩))
      · -- Vertical down neighbor `(0, y - 1)` exists (`y ≥ 1`).
        have hypos : 1 ≤ y := by omega
        let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
          ⟨(v.1.1, ⟨y - 1, by omega⟩), wallKeep_mk hxLt (by omega) (by omega) (by omega)⟩
        exact hpair a b
          (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
          hva (wallSimpleGraph_adj_iff.mpr
            (Or.inr ⟨rfl, Or.inr ⟨by dsimp only [b]; omega, by dsimp only [b]; omega⟩⟩))
    · by_cases hxmax : x = 2 * r - 1
      · -- Left neighbor `(2r - 2, y)` always exists!
        let a : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
          ⟨(⟨2 * r - 2, by omega⟩, v.1.2), wallKeep_mk (by omega) hyLt (by omega) (by omega)⟩
        have hva : (wallSimpleGraph r hr).Adj v a :=
          wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp only [a]; omega)⟩)
        by_cases hp : (x + y) % 2 = 0
        · have hylt' : y + 1 < r := by omega
          let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
            ⟨(v.1.1, ⟨y + 1, hylt'⟩), wallKeep_mk hxLt hylt' (by omega) (by omega)⟩
          exact hpair a b
            (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
            hva (wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, hp⟩⟩))
        · have hypos : 1 ≤ y := by omega
          let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
            ⟨(v.1.1, ⟨y - 1, by omega⟩), wallKeep_mk hxLt (by omega) (by omega) (by omega)⟩
          exact hpair a b
            (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
            hva (wallSimpleGraph_adj_iff.mpr
              (Or.inr ⟨rfl, Or.inr ⟨by dsimp only [b]; omega, by dsimp only [b]; omega⟩⟩))
      · -- Interior column `0 < x < 2r - 1`: check whether both `(x-1, y)` and `(x+1, y)` are kept!
        by_cases hLkeep : wallKeep r (⟨x - 1, by omega⟩, v.1.2) = true
        · let a : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
            ⟨(⟨x - 1, by omega⟩, v.1.2), hLkeep⟩
          have hva : (wallSimpleGraph r hr).Adj v a :=
            wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp only [a]; omega)⟩)
          by_cases hRkeep : wallKeep r (⟨x + 1, by omega⟩, v.1.2) = true
          · let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
              ⟨(⟨x + 1, by omega⟩, v.1.2), hRkeep⟩
            exact hpair a b
              (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
              hva (wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
          · -- `(x + 1, y)` was dropped: `x = 2r - 2` and (`y = 0` or (`y = r - 1` and `r` even)).
            have hdrop : (x + 1 = 2 * r - 1 ∧ y = 0) ∨
                (y = r - 1 ∧ ((r % 2 = 1 ∧ x + 1 = 0) ∨ (r % 2 = 0 ∧ x + 1 = 2 * r - 1))) := by
              by_contra hn
              exact hRkeep (wallKeep_mk (by omega) hyLt (not_or.mp hn).1 (not_or.mp hn).2)
            rcases hdrop with ⟨hx2, hy0⟩ | ⟨hytop, ⟨_, h0⟩ | ⟨hrev, hx2⟩⟩
            · let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
                ⟨(v.1.1, ⟨1, by omega⟩), wallKeep_mk hxLt (by omega) (by omega) (by omega)⟩
              exact hpair a b
                (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
                hva (wallSimpleGraph_adj_iff.mpr
                  (Or.inr ⟨rfl, Or.inl ⟨by dsimp only [b]; omega, by omega⟩⟩))
            · omega
            · let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
                ⟨(v.1.1, ⟨r - 2, by omega⟩), wallKeep_mk hxLt (by omega) (by omega) (by omega)⟩
              exact hpair a b
                (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
                hva (wallSimpleGraph_adj_iff.mpr
                  (Or.inr ⟨rfl, Or.inr ⟨by dsimp only [b]; omega, by dsimp only [b]; omega⟩⟩))
        · -- `(x - 1, y)` was dropped! So `x = 1`, `y = r - 1`, `r` odd.
          have hdrop : (x - 1 = 2 * r - 1 ∧ y = 0) ∨
              (y = r - 1 ∧ ((r % 2 = 1 ∧ x - 1 = 0) ∨ (r % 2 = 0 ∧ x - 1 = 2 * r - 1))) := by
            by_contra hn
            exact hLkeep (wallKeep_mk (by omega) hyLt (not_or.mp hn).1 (not_or.mp hn).2)
          have hxy : x = 1 ∧ y = r - 1 ∧ r % 2 = 1 := by omega
          let a : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
            ⟨(⟨2, by omega⟩, v.1.2), wallKeep_mk (by omega) hyLt (by omega) (by omega)⟩
          let b : {p : Fin (2 * r) × Fin r // wallKeep r p = true} :=
            ⟨(v.1.1, ⟨r - 2, by omega⟩), wallKeep_mk hxLt (by omega) (by omega) (by omega)⟩
          exact hpair a b
            (fun h ↦ by have := congrArg (fun z ↦ z.1.1.1) h; dsimp only [a, b] at this; omega)
            (wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only [a]; omega)⟩))
            (wallSimpleGraph_adj_iff.mpr
              (Or.inr ⟨rfl, Or.inr ⟨by dsimp only [b]; omega, by dsimp only [b]; omega⟩⟩))
  exact ⟨hge2, hle3⟩

/-- Every vertex of `wallGraph r hr` has edge-degree in `{2, 3}`. -/
theorem edeg_wallGraph_bounds {r : ℕ} (hr : 2 ≤ r) (v : Fin (wallGraph r hr).n) :
    2 ≤ edeg (wallGraph r hr).graph v ∧ edeg (wallGraph r hr).graph v ≤ 3 := by
  let v' : Fin (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).n := v
  change 2 ≤ edeg (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).graph v' ∧
    edeg (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).graph v' ≤ 3
  rw [edeg_simpleGraphToFinMultigraph]
  exact wallSimpleGraph_deg_bounds hr _

/-- `wallGraph r hr` is a simple multigraph. -/
theorem isSimpleMultigraph_wallGraph {r : ℕ} (hr : 2 ≤ r) :
    IsSimpleMultigraph (wallGraph r hr) :=
  isSimpleMultigraph_simpleGraphToFinMultigraph (wallSimpleGraph r hr)

/-- Underlying simple-graph isomorphism `(wallGraph r hr).toSimpleGraph ≃g wallSimpleGraph r hr`. -/
noncomputable def wallGraph_iso {r : ℕ} (hr : 2 ≤ r) :
    (wallGraph r hr).graph.toSimpleGraph ≃g wallSimpleGraph r hr :=
  simpleGraphToFinMultigraph_iso (wallSimpleGraph r hr)

/-- Every vertex of `dotWall r hr` has edge-degree in `{2, 3}`. -/
theorem edeg_dotWall_bounds {r : ℕ} (hr : 2 ≤ r) (v : Fin (dotWall r hr).n) :
    2 ≤ edeg (dotWall r hr).graph v ∧ edeg (dotWall r hr).graph v ≤ 3 := by
  classical
  let G := wallGraph r hr
  let S := Finset.univ.filter fun e : Fin G.m ↦ ∀ u ∈ G.graph.ends e, 3 ≤ edeg G.graph u
  have hn : (dotWall r hr).n = G.n + S.card := rfl
  let v' : Fin (G.n + S.card) := ⟨v.1, by have := v.isLt; omega⟩
  change 2 ≤ edeg (subdivideEdges G S).graph v' ∧ edeg (subdivideEdges G S).graph v' ≤ 3
  by_cases hv : v'.1 < G.n
  · have heq := edeg_subdivideEdges_orig G S ⟨v'.1, hv⟩
    have hveq : (⟨v'.1, by omega⟩ : Fin (G.n + S.card)) = v' := Fin.ext rfl
    rw [hveq] at heq; rw [heq]; exact edeg_wallGraph_bounds hr ⟨v'.1, hv⟩
  · have heq := edeg_subdivideEdges_new G S ⟨v'.1 - G.n, by have := v'.isLt; omega⟩
    have hveq : (⟨G.n + (v'.1 - G.n), by have := v'.isLt; omega⟩ : Fin (G.n + S.card)) = v' :=
      Fin.ext (by dsimp only; omega)
    rw [hveq] at heq; omega

/-- `rectGridGraph r r` is a graph minor of `wallSimpleGraph r hr` (contracting horizontal pairs
`{(2c, y), (2c + 1, y)}`). -/
private theorem isMinor_rectGridGraph_wallSimpleGraph {r : ℕ} (hr : 2 ≤ r) :
    IsMinor (ExcludedGrid.rectGridGraph r r) (wallSimpleGraph r hr) := by
  let B : Fin r × Fin r → Set {p : Fin (2 * r) × Fin r // wallKeep r p = true} := fun q ↦
    {v | v.1.2 = q.2 ∧ (v.1.1.1 = 2 * q.1.1 ∨ v.1.1.1 = 2 * q.1.1 + 1)}
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨c, y⟩
    have hcLt := c.isLt; have hyLt := y.isLt
    by_cases h0 : wallKeep r (⟨2 * c.1, by omega⟩, y) = true
    · exact ⟨⟨(⟨2 * c.1, by omega⟩, y), h0⟩, rfl, Or.inl rfl⟩
    · have h1 : wallKeep r (⟨2 * c.1 + 1, by omega⟩, y) = true := by
        have hdrop : (2 * c.1 = 2 * r - 1 ∧ y.1 = 0) ∨
            (y.1 = r - 1 ∧ ((r % 2 = 1 ∧ 2 * c.1 = 0) ∨ (r % 2 = 0 ∧ 2 * c.1 = 2 * r - 1))) := by
          by_contra hn; exact h0 (wallKeep_mk (by omega) hyLt (not_or.mp hn).1 (not_or.mp hn).2)
        exact wallKeep_mk (by omega) hyLt (by omega) (by omega)
      exact ⟨⟨(⟨2 * c.1 + 1, by omega⟩, y), h1⟩, rfl, Or.inr rfl⟩
  · rintro ⟨c, y⟩
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ?_⟩
    · rcases a.2 with ⟨ha2, ha1 | ha1⟩ <;> rcases b.2 with ⟨hb2, hb1 | hb1⟩
      · have hab : a = b := Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (ha1.trans hb1.symm))
          (ha2.trans hb2.symm)))
        rw [hab]
      · have hadj : (wallSimpleGraph r hr).Adj a.1 b.1 :=
          wallSimpleGraph_adj_iff.mpr (Or.inl ⟨ha2.trans hb2.symm, Or.inl (by
            dsimp only at ha1 hb1; omega)⟩)
        exact (show ((wallSimpleGraph r hr).induce (B (c, y))).Adj a b from hadj).reachable
      · have hadj : (wallSimpleGraph r hr).Adj a.1 b.1 :=
          wallSimpleGraph_adj_iff.mpr (Or.inl ⟨ha2.trans hb2.symm, Or.inr (by
            dsimp only at ha1 hb1; omega)⟩)
        exact (show ((wallSimpleGraph r hr).induce (B (c, y))).Adj a b from hadj).reachable
      · have hab : a = b := Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (ha1.trans hb1.symm))
          (ha2.trans hb2.symm)))
        rw [hab]
    · have hcLt := c.isLt; have hyLt := y.isLt
      by_cases h0 : wallKeep r (⟨2 * c.1, by omega⟩, y) = true
      · exact ⟨⟨⟨(⟨2 * c.1, by omega⟩, y), h0⟩, rfl, Or.inl rfl⟩⟩
      · have h1 : wallKeep r (⟨2 * c.1 + 1, by omega⟩, y) = true := by
          have hdrop : (2 * c.1 = 2 * r - 1 ∧ y.1 = 0) ∨
              (y.1 = r - 1 ∧ ((r % 2 = 1 ∧ 2 * c.1 = 0) ∨ (r % 2 = 0 ∧ 2 * c.1 = 2 * r - 1))) := by
            by_contra hn; exact h0 (wallKeep_mk (by omega) hyLt (not_or.mp hn).1 (not_or.mp hn).2)
          exact wallKeep_mk (by omega) hyLt (by omega) (by omega)
        exact ⟨⟨⟨(⟨2 * c.1 + 1, by omega⟩, y), h1⟩, rfl, Or.inr rfl⟩⟩
  · rintro ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ hne
    refine Set.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
    exact Prod.ext (Fin.ext (by rcases hv1.2 with h1 | h1 <;> rcases hv2.2 with h2 | h2 <;> omega))
      (hv1.1.symm.trans hv2.1)
  · rintro ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ hadj
    rw [ExcludedGrid.rectGridGraph_adj_iff] at hadj
    dsimp only at hadj
    have hc1 := c₁.isLt; have hc2 := c₂.isLt; have hy1 := y₁.isLt; have hy2 := y₂.isLt
    rcases hadj with ⟨hc, hy | hy⟩ | ⟨hy, hc | hc⟩
    · subst hc
      by_cases hp : y₁.1 % 2 = 0
      · have hka : wallKeep r (⟨2 * c₁.1, by omega⟩, y₁) = true :=
          wallKeep_mk (by omega) hy1 (by omega) (by omega)
        have hkb : wallKeep r (⟨2 * c₁.1, by omega⟩, y₂) = true :=
          wallKeep_mk (by omega) hy2 (by omega) (by omega)
        exact ⟨⟨_, hka⟩, ⟨rfl, Or.inl rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inl rfl⟩,
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨hy, by dsimp only; omega⟩⟩)⟩
      · have hka : wallKeep r (⟨2 * c₁.1 + 1, by omega⟩, y₁) = true :=
          wallKeep_mk (by omega) hy1 (by omega) (by omega)
        have hkb : wallKeep r (⟨2 * c₁.1 + 1, by omega⟩, y₂) = true :=
          wallKeep_mk (by omega) hy2 (by omega) (by omega)
        exact ⟨⟨_, hka⟩, ⟨rfl, Or.inr rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inr rfl⟩,
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨hy, by dsimp only; omega⟩⟩)⟩
    · subst hc
      by_cases hp : y₂.1 % 2 = 0
      · have hka : wallKeep r (⟨2 * c₁.1, by omega⟩, y₁) = true :=
          wallKeep_mk (by omega) hy1 (by omega) (by omega)
        have hkb : wallKeep r (⟨2 * c₁.1, by omega⟩, y₂) = true :=
          wallKeep_mk (by omega) hy2 (by omega) (by omega)
        exact ⟨⟨_, hka⟩, ⟨rfl, Or.inl rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inl rfl⟩,
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr ⟨hy, by dsimp only; omega⟩⟩)⟩
      · have hka : wallKeep r (⟨2 * c₁.1 + 1, by omega⟩, y₁) = true :=
          wallKeep_mk (by omega) hy1 (by omega) (by omega)
        have hkb : wallKeep r (⟨2 * c₁.1 + 1, by omega⟩, y₂) = true :=
          wallKeep_mk (by omega) hy2 (by omega) (by omega)
        exact ⟨⟨_, hka⟩, ⟨rfl, Or.inr rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inr rfl⟩,
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr ⟨hy, by dsimp only; omega⟩⟩)⟩
    · subst hy
      have hka : wallKeep r (⟨2 * c₁.1 + 1, by omega⟩, y₁) = true :=
        wallKeep_mk (by omega) hy1 (by omega) (by omega)
      have hkb : wallKeep r (⟨2 * c₂.1, by omega⟩, y₁) = true :=
        wallKeep_mk (by omega) hy1 (by omega) (by omega)
      exact ⟨⟨_, hka⟩, ⟨rfl, Or.inr rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inl rfl⟩,
        wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)⟩
    · subst hy
      have hka : wallKeep r (⟨2 * c₁.1, by omega⟩, y₁) = true :=
        wallKeep_mk (by omega) hy1 (by omega) (by omega)
      have hkb : wallKeep r (⟨2 * c₂.1 + 1, by omega⟩, y₁) = true :=
        wallKeep_mk (by omega) hy1 (by omega) (by omega)
      exact ⟨⟨_, hka⟩, ⟨rfl, Or.inl rfl⟩, ⟨_, hkb⟩, ⟨rfl, Or.inr rfl⟩,
        wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩)⟩

/-- Treewidth lower bound `r ≤ tw(W_r)` for every `r ≥ 2`. -/
theorem le_treewidth_wallGraph {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (wallGraph r hr).graph.toSimpleGraph.treewidth := by
  change r ≤ (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).graph.toSimpleGraph.treewidth
  rw [(simpleGraphToFinMultigraph_iso (wallSimpleGraph r hr)).treewidth_eq]
  exact ExcludedGrid.le_treewidth_of_isMinor_rectGridGraph hr
    (isMinor_rectGridGraph_wallSimpleGraph hr)

/-- Treewidth lower bound `r ≤ tw(dot(W_r))` for every `r ≥ 2`. -/
theorem le_treewidth_dotWall {r : ℕ} (hr : 2 ≤ r) :
    r ≤ (dotWall r hr).graph.toSimpleGraph.treewidth :=
  (le_treewidth_wallGraph hr).trans (isMinor_subdivideEdges (wallGraph r hr) _).treewidth_le

/-- `wallSimpleGraph r hr` embeds as a subgraph into `wallSimpleGraph (r + 1) _`. -/
def wallSimpleGraphSubHom {r : ℕ} (hr : 2 ≤ r) :
    wallSimpleGraph r hr →g wallSimpleGraph (r + 1) (by omega) where
  toFun v :=
    ⟨(⟨v.1.1.1, by have := v.1.1.isLt; omega⟩, ⟨v.1.2.1, by have := v.1.2.isLt; omega⟩), by
      have hx := v.1.1.isLt; have hy := v.1.2.isLt
      simp only [wallKeep, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩⟩
  map_rel' := by
    intro a b hab
    rw [wallSimpleGraph_adj_iff] at hab ⊢
    rcases hab with ⟨h2, h1 | h1⟩ | ⟨h1, ⟨h2, hp⟩ | ⟨h2, hp⟩⟩
    · have hv := congrArg Fin.val h2; exact Or.inl ⟨Fin.ext hv, Or.inl h1⟩
    · have hv := congrArg Fin.val h2; exact Or.inl ⟨Fin.ext hv, Or.inr h1⟩
    · have hv := congrArg Fin.val h1; exact Or.inr ⟨Fin.ext hv, Or.inl ⟨h2, hp⟩⟩
    · have hv := congrArg Fin.val h1; exact Or.inr ⟨Fin.ext hv, Or.inr ⟨h2, hp⟩⟩

lemma wallSimpleGraphSubHom_inj {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (wallSimpleGraphSubHom hr) := by
  intro a b h
  have h1 := congrArg (fun z ↦ z.1.1.1) h
  have h2 := congrArg (fun z ↦ z.1.2.1) h
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- `wallGraph r hr` is a subgraph of `wallGraph (r + 1) _`. -/
theorem wallGraph_subgraph_succ {r : ℕ} (hr : 2 ≤ r) :
    IsMultigraphSubgraph (wallGraph r hr).graph (wallGraph (r + 1) (by omega)).graph :=
  simpleGraphToFinMultigraph_subgraph_of_hom (wallSimpleGraphSubHom hr)
    (wallSimpleGraphSubHom_inj hr)

/-- `wallSimpleGraph r hr` is connected for all `r ≥ 2`. -/
theorem wallSimpleGraph_connected {r : ℕ} (hr : 2 ≤ r) : (wallSimpleGraph r hr).Connected := by
  -- Every row is a horizontal path, and adjacent rows share a vertical edge at `x = 1` or `x = 2`!
  have hrow_reach : ∀ (y : Fin r) (x₁ x₂ : ℕ) (h1 : x₁ < 2 * r) (h2 : x₂ < 2 * r)
      (hle : x₁ ≤ x₂) (hk1 : wallKeep r (⟨x₁, h1⟩, y) = true)
      (hk2 : wallKeep r (⟨x₂, h2⟩, y) = true),
      (wallSimpleGraph r hr).Reachable ⟨(⟨x₁, h1⟩, y), hk1⟩ ⟨(⟨x₂, h2⟩, y), hk2⟩ := by
    intro y x₁ x₂ h1 h2 hle hk1 hk2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact Reachable.refl _
    | succ d ih =>
      have hk_mid : wallKeep r (⟨x₁ + d, by omega⟩, y) = true := by
        have h1' := (wallKeep_true_iff r ⟨x₁, h1⟩ y).mp hk1
        have h2' := (wallKeep_true_iff r ⟨x₁ + (d + 1), h2⟩ y).mp hk2
        dsimp only at h1' h2'
        exact wallKeep_mk (by omega) y.isLt (by omega) (by omega)
      have hadj : (wallSimpleGraph r hr).Adj ⟨(⟨x₁ + d, by omega⟩, y), hk_mid⟩
          ⟨(⟨x₁ + (d + 1), h2⟩, y), hk2⟩ :=
        wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)
      exact (ih (by omega) (by omega) hk_mid).trans hadj.reachable
  -- Connect every vertex `(x, y)` to `(1, 0)`!
  have hk10 : wallKeep r (⟨1, by omega⟩, ⟨0, by omega⟩) = true :=
    wallKeep_mk (by omega) (by omega) (by omega) (by omega)
  have hto_col1 : ∀ (y : Fin r),
      (wallSimpleGraph r hr).Reachable ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), hk10⟩
        ⟨(⟨1, by omega⟩, y), wallKeep_mk (by omega) y.isLt (by omega) (by omega)⟩ := by
    intro ⟨y, hy⟩
    induction y with
    | zero => exact Reachable.refl _
    | succ y ih =>
      have hky : wallKeep r (⟨1, by omega⟩, ⟨y, by omega⟩) = true :=
        wallKeep_mk (by omega) (by omega) (by omega) (by omega)
      have hky' : wallKeep r (⟨1, by omega⟩, ⟨y + 1, hy⟩) = true :=
        wallKeep_mk (by omega) hy (by omega) (by omega)
      by_cases hp : y % 2 = 0
      · -- Move `(1, y) → (2, y) → (2, y + 1) → (1, y + 1)`!
        have hk2y : wallKeep r (⟨2, by omega⟩, ⟨y, by omega⟩) = true :=
          wallKeep_mk (by omega) (by omega) (by omega) (by omega)
        have hk2y' : wallKeep r (⟨2, by omega⟩, ⟨y + 1, hy⟩) = true :=
          wallKeep_mk (by omega) hy (by omega) (by omega)
        have h1 : (wallSimpleGraph r hr).Adj ⟨_, hky⟩ ⟨_, hk2y⟩ :=
          wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
        have h2 : (wallSimpleGraph r hr).Adj ⟨_, hk2y⟩ ⟨_, hk2y'⟩ :=
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only; omega⟩⟩)
        have h3 : (wallSimpleGraph r hr).Adj ⟨_, hk2y'⟩ ⟨_, hky'⟩ :=
          wallSimpleGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
        exact ((ih (by omega)).trans h1.reachable).trans (h2.reachable.trans h3.reachable)
      · -- Direct vertical edge `(1, y) → (1, y + 1)` since `(1 + y) % 2 = 0`!
        have h1 : (wallSimpleGraph r hr).Adj ⟨_, hky⟩ ⟨_, hky'⟩ :=
          wallSimpleGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only; omega⟩⟩)
        exact (ih (by omega)).trans h1.reachable
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(⟨1, by omega⟩, ⟨0, by omega⟩), hk10⟩,
    fun v ↦ ?_⟩
  have h1 := hto_col1 v.1.2
  by_cases hx : 1 ≤ v.1.1.1
  · exact h1.trans (hrow_reach v.1.2 1 v.1.1.1 (by omega) v.1.1.isLt hx _ v.2)
  · exact h1.trans (hrow_reach v.1.2 v.1.1.1 1 v.1.1.isLt (by omega) (by omega) v.2 _).symm

/-- `wallSimpleGraph r hr` has no cut vertices for all `r ≥ 2` (in fact it is biconnected). -/
theorem wallSimpleGraph_not_isCutVertex {r : ℕ} (hr : 2 ≤ r)
    (c : {p : Fin (2 * r) × Fin r // wallKeep r p = true}) :
    ¬ (wallSimpleGraph r hr).IsCutVertex c := by
  let G := wallSimpleGraph r hr
  let H := G.induce {v | v ≠ c}
  have hH_adj : ∀ {u v : {v // v ≠ c}}, H.Adj u v ↔
      (u.1.1.2 = v.1.1.2 ∧ (u.1.1.1.1 + 1 = v.1.1.1.1 ∨ v.1.1.1.1 + 1 = u.1.1.1.1)) ∨
      (u.1.1.1 = v.1.1.1 ∧
        ((u.1.1.2.1 + 1 = v.1.1.2.1 ∧ (u.1.1.1.1 + u.1.1.2.1) % 2 = 0) ∨
         (v.1.1.2.1 + 1 = u.1.1.2.1 ∧ (v.1.1.1.1 + v.1.1.2.1) % 2 = 0))) := fun {_ _} ↦ Iff.rfl
  -- Helper: any two vertices on the same row `y ≠ c.1.2` are reachable in `H`.
  have hrow_H : ∀ (y : Fin r) (hy : y ≠ c.1.2)
      (a b : {v : {p : Fin (2 * r) × Fin r // wallKeep r p = true} // v ≠ c}),
      a.1.1.2 = y → b.1.1.2 = y → H.Reachable a b := by
    intro y hy a b ha hb
    have hstep : ∀ (x₁ x₂ : ℕ) (h1 : x₁ < 2 * r) (h2 : x₂ < 2 * r) (hle : x₁ ≤ x₂)
        (hk1 : wallKeep r (⟨x₁, h1⟩, y) = true) (hk2 : wallKeep r (⟨x₂, h2⟩, y) = true),
        H.Reachable ⟨⟨(⟨x₁, h1⟩, y), hk1⟩, fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩
          ⟨⟨(⟨x₂, h2⟩, y), hk2⟩, fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩ := by
      intro x₁ x₂ h1 h2 hle hk1 hk2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => exact Reachable.refl _
      | succ d ih =>
        have hk_mid : wallKeep r (⟨x₁ + d, by omega⟩, y) = true := by
          have h1' := (wallKeep_true_iff r ⟨x₁, h1⟩ y).mp hk1
          have h2' := (wallKeep_true_iff r ⟨x₁ + (d + 1), h2⟩ y).mp hk2
          dsimp only at h1' h2'
          exact wallKeep_mk (by omega) y.isLt (by omega) (by omega)
        have hadj : H.Adj ⟨⟨(⟨x₁ + d, by omega⟩, y), hk_mid⟩,
              fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩
            ⟨⟨(⟨x₁ + (d + 1), h2⟩, y), hk2⟩, fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩ :=
          hH_adj.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)
        exact (ih (by omega) (by omega) hk_mid).trans hadj.reachable
    have ha_eq : a = ⟨⟨(a.1.1.1, y), ha ▸ a.1.2⟩, fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩ :=
      Subtype.ext (Subtype.ext (Prod.ext rfl ha))
    have hb_eq : b = ⟨⟨(b.1.1.1, y), hb ▸ b.1.2⟩, fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩ :=
      Subtype.ext (Subtype.ext (Prod.ext rfl hb))
    rw [ha_eq, hb_eq]
    by_cases hle : a.1.1.1.1 ≤ b.1.1.1.1
    · exact hstep _ _ a.1.1.1.isLt b.1.1.1.isLt hle _ _
    · exact (hstep _ _ b.1.1.1.isLt a.1.1.1.isLt (by omega) _ _).symm
  -- Helper: adjacent rows `y, y + 1` (neither equal to `c.1.2`) are connected in `H`!
  have hrow_adj : ∀ (y : ℕ) (hy : y + 1 < r)
      (h1 : (⟨y, by omega⟩ : Fin r) ≠ c.1.2) (h2 : (⟨y + 1, hy⟩ : Fin r) ≠ c.1.2),
      H.Reachable
        ⟨⟨(⟨1, by omega⟩, ⟨y, by omega⟩), wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩,
          fun h ↦ h1 (congrArg (fun z ↦ z.1.2) h)⟩
        ⟨⟨(⟨1, by omega⟩, ⟨y + 1, hy⟩), wallKeep_mk (by omega) hy (by omega) (by omega)⟩,
          fun h ↦ h2 (congrArg (fun z ↦ z.1.2) h)⟩ := by
    intro y hy h1 h2
    by_cases hp : y % 2 = 0
    · let u1 : {v // v ≠ c} :=
        ⟨⟨(⟨1, by omega⟩, ⟨y, by omega⟩), wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩,
          fun h ↦ h1 (congrArg (fun z ↦ z.1.2) h)⟩
      let u2 : {v // v ≠ c} :=
        ⟨⟨(⟨2, by omega⟩, ⟨y, by omega⟩), wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩,
          fun h ↦ h1 (congrArg (fun z ↦ z.1.2) h)⟩
      let v2 : {v // v ≠ c} :=
        ⟨⟨(⟨2, by omega⟩, ⟨y + 1, hy⟩), wallKeep_mk (by omega) hy (by omega) (by omega)⟩,
          fun h ↦ h2 (congrArg (fun z ↦ z.1.2) h)⟩
      let v1 : {v // v ≠ c} :=
        ⟨⟨(⟨1, by omega⟩, ⟨y + 1, hy⟩), wallKeep_mk (by omega) hy (by omega) (by omega)⟩,
          fun h ↦ h2 (congrArg (fun z ↦ z.1.2) h)⟩
      have huv : H.Adj u2 v2 :=
        hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only [u2]; omega⟩⟩)
      exact ((hrow_H _ h1 u1 u2 rfl rfl).trans huv.reachable).trans
        (hrow_H _ h2 v2 v1 rfl rfl)
    · exact Adj.reachable
        (hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only; omega⟩⟩))
  -- Helper: rows `y - 1` and `y + 1` (bracketing `c.1.2 = y`) are connected in `H`!
  have hrow_skip : ∀ (y : ℕ) (hy1 : 1 ≤ y) (hy2 : y + 1 < r)
      (hcy : c.1.2 = ⟨y, by omega⟩),
      H.Reachable
        ⟨⟨(⟨1, by omega⟩, ⟨y - 1, by omega⟩),
            wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩,
          fun h ↦ by
            have := congrArg (fun z ↦ z.1.2.1) h; rw [hcy] at this; dsimp only at this; omega⟩
        ⟨⟨(⟨1, by omega⟩, ⟨y + 1, hy2⟩), wallKeep_mk (by omega) hy2 (by omega) (by omega)⟩,
          fun h ↦ by
            have := congrArg (fun z ↦ z.1.2.1) h; rw [hcy] at this; dsimp only at this; omega⟩ := by
    intro y hy1 hy2 hcy
    have hne_dn : (⟨y - 1, by omega⟩ : Fin r) ≠ c.1.2 := fun h ↦ by
      rw [hcy] at h; have := congrArg Fin.val h; dsimp only at this; omega
    have hne_up : (⟨y + 1, hy2⟩ : Fin r) ≠ c.1.2 := fun h ↦ by
      rw [hcy] at h; have := congrArg Fin.val h; dsimp only at this; omega
    let base : ℕ := if c.1.1.1 < 2 then 2 else 0
    have hbaseLt : base + 1 < 2 * r := by dsimp only [base]; split_ifs <;> omega
    have hne0 : (⟨(⟨base, by omega⟩, ⟨y, by omega⟩),
        wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩ :
        {p // wallKeep r p = true}) ≠ c := by
      intro h; have := congrArg (fun z ↦ z.1.1.1) h
      dsimp only [base] at this; split_ifs at this <;> omega
    have hne1 : (⟨(⟨base + 1, hbaseLt⟩, ⟨y, by omega⟩),
        wallKeep_mk hbaseLt (by omega) (by omega) (by omega)⟩ :
        {p // wallKeep r p = true}) ≠ c := by
      intro h; have := congrArg (fun z ↦ z.1.1.1) h
      dsimp only [base] at this; split_ifs at this <;> omega
    let m0 : {v // v ≠ c} := ⟨⟨(⟨base, by omega⟩, ⟨y, by omega⟩),
      wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩, hne0⟩
    let m1 : {v // v ≠ c} := ⟨⟨(⟨base + 1, hbaseLt⟩, ⟨y, by omega⟩),
      wallKeep_mk hbaseLt (by omega) (by omega) (by omega)⟩, hne1⟩
    have hm01 : H.Adj m0 m1 := hH_adj.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    by_cases hp : y % 2 = 0
    · let d1 : {v // v ≠ c} := ⟨⟨(⟨base + 1, hbaseLt⟩, ⟨y - 1, by omega⟩),
        wallKeep_mk hbaseLt (by omega) (by omega) (by omega)⟩,
        fun h ↦ hne_dn (congrArg (fun z ↦ z.1.2) h)⟩
      let u0 : {v // v ≠ c} := ⟨⟨(⟨base, by omega⟩, ⟨y + 1, hy2⟩),
        wallKeep_mk (by omega) hy2 (by omega) (by omega)⟩,
        fun h ↦ hne_up (congrArg (fun z ↦ z.1.2) h)⟩
      have hd : H.Adj d1 m1 := hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨by dsimp only [d1, m1]; omega,
        by dsimp only [d1, base]; split_ifs <;> omega⟩⟩)
      have hu : H.Adj m0 u0 :=
        hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only [m0, base]; split_ifs <;> omega⟩⟩)
      exact (((hrow_H _ hne_dn _ d1 rfl rfl).trans hd.reachable).trans hm01.symm.reachable).trans
        (hu.reachable.trans (hrow_H _ hne_up u0 _ rfl rfl))
    · let d0 : {v // v ≠ c} := ⟨⟨(⟨base, by omega⟩, ⟨y - 1, by omega⟩),
        wallKeep_mk (by omega) (by omega) (by omega) (by omega)⟩,
        fun h ↦ hne_dn (congrArg (fun z ↦ z.1.2) h)⟩
      let u1 : {v // v ≠ c} := ⟨⟨(⟨base + 1, hbaseLt⟩, ⟨y + 1, hy2⟩),
        wallKeep_mk hbaseLt hy2 (by omega) (by omega)⟩,
        fun h ↦ hne_up (congrArg (fun z ↦ z.1.2) h)⟩
      have hd : H.Adj d0 m0 := hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨by dsimp only [d0, m0]; omega,
        by dsimp only [d0, base]; split_ifs <;> omega⟩⟩)
      have hu : H.Adj m1 u1 :=
        hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, by dsimp only [m1, base]; split_ifs <;> omega⟩⟩)
      exact (((hrow_H _ hne_dn _ d0 rfl rfl).trans hd.reachable).trans hm01.reachable).trans
        (hu.reachable.trans (hrow_H _ hne_up u1 _ rfl rfl))
  -- All rows `y ≠ c.1.2` are mutually reachable in `H`!
  have hall_other_rows : ∀ (y₁ y₂ : Fin r) (h1 : y₁ ≠ c.1.2) (h2 : y₂ ≠ c.1.2),
      H.Reachable
        ⟨⟨(⟨1, by omega⟩, y₁), wallKeep_mk (by omega) y₁.isLt (by omega) (by omega)⟩,
          fun h ↦ h1 (congrArg (fun z ↦ z.1.2) h)⟩
        ⟨⟨(⟨1, by omega⟩, y₂), wallKeep_mk (by omega) y₂.isLt (by omega) (by omega)⟩,
          fun h ↦ h2 (congrArg (fun z ↦ z.1.2) h)⟩ := by
    have hle : ∀ (a b : ℕ) (ha : a < r) (hb : b < r) (hab : a ≤ b)
        (h1 : (⟨a, ha⟩ : Fin r) ≠ c.1.2) (h2 : (⟨b, hb⟩ : Fin r) ≠ c.1.2),
        H.Reachable
          ⟨⟨(⟨1, by omega⟩, ⟨a, ha⟩), wallKeep_mk (by omega) ha (by omega) (by omega)⟩,
            fun h ↦ h1 (congrArg (fun z ↦ z.1.2) h)⟩
          ⟨⟨(⟨1, by omega⟩, ⟨b, hb⟩), wallKeep_mk (by omega) hb (by omega) (by omega)⟩,
            fun h ↦ h2 (congrArg (fun z ↦ z.1.2) h)⟩ := by
      intro a b ha hb hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro h1 h2
        rcases d with _ | d
        · exact Reachable.refl _
        · by_cases hmid : (⟨a + d, by omega⟩ : Fin r) = c.1.2
          · rcases d with _ | d'
            · exact (h1 hmid).elim
            · have hprev : (⟨a + d', by omega⟩ : Fin r) ≠ c.1.2 := fun h ↦ by
                have := congrArg Fin.val (h.trans hmid.symm); dsimp only at this; omega
              have hsk := hrow_skip (a + d' + 1) (by omega) (by omega) hmid.symm
              refine (ih d' (by omega) (by omega) h1 hprev).trans ?_
              convert hsk using 2
              exact Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
          · exact (ih d (by omega) (by omega) h1 hmid).trans (hrow_adj (a + d) hb hmid h2)
    intro y₁ y₂ h1 h2
    by_cases hab : y₁.1 ≤ y₂.1
    · exact hle y₁.1 y₂.1 y₁.isLt y₂.isLt hab h1 h2
    · exact (hle y₂.1 y₁.1 y₂.isLt y₁.isLt (by omega) h2 h1).symm
  -- Every vertex `v ≠ c` reaches SOME vertex on a row `y ≠ c.1.2` in `H`!
  have hto_other_row : ∀ a : {v // v ≠ c}, ∃ (y : Fin r) (hy : y ≠ c.1.2),
      H.Reachable a ⟨⟨(⟨1, by omega⟩, y), wallKeep_mk (by omega) y.isLt (by omega) (by omega)⟩,
        fun h ↦ hy (congrArg (fun z ↦ z.1.2) h)⟩ := by
    intro a
    by_cases hay : a.1.1.2 ≠ c.1.2
    · exact ⟨a.1.1.2, hay, hrow_H a.1.1.2 hay a _ rfl rfl⟩
    · push Not at hay
      let y := c.1.2
      have hne_x : a.1.1.1.1 ≠ c.1.1.1 := fun h ↦
        a.2 (Subtype.ext (Prod.ext (Fin.ext h) hay))
      have hstep_vert : ∀ (u : {v // v ≠ c}), u.1.1.2 = y →
          ((u.1.1.1.1 + y.1) % 2 = 0 ∧ y.1 + 1 < r) ∨
          ((u.1.1.1.1 + y.1) % 2 = 1 ∧ 1 ≤ y.1) →
          ∃ (y' : Fin r) (hy' : y' ≠ y),
            H.Reachable u ⟨⟨(⟨1, by omega⟩, y'),
                wallKeep_mk (by omega) y'.isLt (by omega) (by omega)⟩,
              fun h ↦ hy' (congrArg (fun z ↦ z.1.2) h)⟩ := by
        intro u huy hdir
        rcases hdir with ⟨hp, hylt⟩ | ⟨hp, hypos⟩
        · have hy' : (⟨y.1 + 1, hylt⟩ : Fin r) ≠ y := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hku : wallKeep r (u.1.1.1, ⟨y.1 + 1, hylt⟩) = true := by
            have hu_keep := (wallKeep_true_iff r u.1.1.1 u.1.1.2).mp u.1.2
            exact wallKeep_mk u.1.1.1.isLt hylt (by omega) (by omega)
          let w : {v // v ≠ c} := ⟨⟨(u.1.1.1, ⟨y.1 + 1, hylt⟩), hku⟩,
            fun h ↦ hy' (congrArg (fun z ↦ z.1.2) h)⟩
          have hadj : H.Adj u w :=
            hH_adj.mpr (Or.inr ⟨rfl, Or.inl ⟨by dsimp only [w]; rw [huy], by rw [huy]; exact hp⟩⟩)
          exact ⟨⟨y.1 + 1, hylt⟩, hy', hadj.reachable.trans (hrow_H _ hy' w _ rfl rfl)⟩
        · have hy' : (⟨y.1 - 1, by omega⟩ : Fin r) ≠ y := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hku : wallKeep r (u.1.1.1, ⟨y.1 - 1, by omega⟩) = true := by
            have hu_keep := (wallKeep_true_iff r u.1.1.1 u.1.1.2).mp u.1.2
            exact wallKeep_mk u.1.1.1.isLt (by omega) (by omega) (by omega)
          let w : {v // v ≠ c} := ⟨⟨(u.1.1.1, ⟨y.1 - 1, by omega⟩), hku⟩,
            fun h ↦ hy' (congrArg (fun z ↦ z.1.2) h)⟩
          have hadj : H.Adj u w :=
            hH_adj.mpr (Or.inr ⟨rfl, Or.inr ⟨by dsimp only [w]; rw [huy]; omega,
              by dsimp only [w]; omega⟩⟩)
          exact ⟨⟨y.1 - 1, by omega⟩, hy', hadj.reachable.trans (hrow_H _ hy' w _ rfl rfl)⟩
      by_cases hdir : ((a.1.1.1.1 + y.1) % 2 = 0 ∧ y.1 + 1 < r) ∨
          ((a.1.1.1.1 + y.1) % 2 = 1 ∧ 1 ≤ y.1)
      · exact hstep_vert a hay hdir
      · have haxLt := a.1.1.1.isLt; have hyLt := y.isLt
        have ha_keep := (wallKeep_true_iff r a.1.1.1 a.1.1.2).mp a.1.2
        rw [hay] at ha_keep
        have hbounds : 1 ≤ a.1.1.1.1 ∧ a.1.1.1.1 + 1 < 2 * r := by omega
        by_cases hL : a.1.1.1.1 - 1 ≠ c.1.1.1
        · have hkL : wallKeep r (⟨a.1.1.1.1 - 1, by omega⟩, y) = true :=
            wallKeep_mk (by omega) hyLt (by omega) (by omega)
          let u : {v // v ≠ c} := ⟨⟨(⟨a.1.1.1.1 - 1, by omega⟩, y), hkL⟩,
            fun h ↦ hL (congrArg (fun z ↦ z.1.1.1) h)⟩
          have hau : H.Adj a u := hH_adj.mpr (Or.inl ⟨hay, Or.inr (by dsimp only [u]; omega)⟩)
          obtain ⟨y', hy', hr'⟩ := hstep_vert u rfl (by dsimp only [u]; omega)
          exact ⟨y', hy', hau.reachable.trans hr'⟩
        · have hR : a.1.1.1.1 + 1 ≠ c.1.1.1 := by omega
          have hkR : wallKeep r (⟨a.1.1.1.1 + 1, by omega⟩, y) = true :=
            wallKeep_mk (by omega) hyLt (by omega) (by omega)
          let u : {v // v ≠ c} := ⟨⟨(⟨a.1.1.1.1 + 1, by omega⟩, y), hkR⟩,
            fun h ↦ hR (congrArg (fun z ↦ z.1.1.1) h)⟩
          have hau : H.Adj a u := hH_adj.mpr (Or.inl ⟨hay, Or.inl rfl⟩)
          obtain ⟨y', hy', hr'⟩ := hstep_vert u rfl (by dsimp only [u]; omega)
          exact ⟨y', hy', hau.reachable.trans hr'⟩
  -- Conclude `¬ G.IsCutVertex c`!
  intro hcut
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  rcases hcut with ⟨x, y, hxc, hyc, _, hsep⟩
  obtain ⟨yx, hyx, hrx⟩ := hto_other_row ⟨x, hxc⟩
  obtain ⟨yy, hyy, hry⟩ := hto_other_row ⟨y, hyc⟩
  have hxy : H.Reachable ⟨x, hxc⟩ ⟨y, hyc⟩ :=
    (hrx.trans (hall_other_rows yx yy hyx hyy)).trans hry.symm
  obtain ⟨p⟩ := hxy
  have hmem : c ∈ (p.map (SimpleGraph.Embedding.induce {v | v ≠ c}).toHom).support :=
    hsep (p.map (SimpleGraph.Embedding.induce {v | v ≠ c}).toHom)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
  rcases hmem with ⟨z, _, hz⟩
  exact z.2 hz

/-- `wallGraph r hr` is biconnected for all `r ≥ 2`. -/
theorem biconnected_wallGraph {r : ℕ} (hr : 2 ≤ r) :
    (wallGraph r hr).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (wallGraph r hr).n, ¬ (wallGraph r hr).graph.toSimpleGraph.IsCutVertex v := by
  let iso := simpleGraphToFinMultigraph_iso (wallSimpleGraph r hr)
  refine ⟨iso.connected_iff.mpr (wallSimpleGraph_connected hr), fun v hv ↦ ?_⟩
  exact wallSimpleGraph_not_isCutVertex hr (iso v) (iso.isCutVertex_iff.mpr hv)

/-- `dotWall r hr` is biconnected for all `r ≥ 2`. -/
theorem biconnected_dotWall {r : ℕ} (hr : 2 ≤ r) :
    (dotWall r hr).graph.toSimpleGraph.Connected ∧
      ∀ v : Fin (dotWall r hr).n, ¬ (dotWall r hr).graph.toSimpleGraph.IsCutVertex v := by
  obtain ⟨hconn, hcut⟩ := biconnected_wallGraph hr
  refine biconnected_subdivideEdges _ hconn hcut fun e _ ↦ ?_
  let G := (wallGraph r hr).graph.toSimpleGraph
  let a := edgeEndA (wallGraph r hr) e
  let b := edgeEndB (wallGraph r hr) e
  have hab : a ≠ b := edgeEnd_ne (wallGraph r hr) e
  have hdeg_b : 2 ≤ (G.neighborSet b).ncard := by
    let b' : Fin (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).n := b
    have h1 : 2 ≤ edeg (simpleGraphToFinMultigraph (wallSimpleGraph r hr)).graph b' :=
      (edeg_wallGraph_bounds hr b).1
    rw [← (isSimpleMultigraph_simpleGraphToFinMultigraph (wallSimpleGraph r hr)).vdeg_eq_edeg b',
      vdeg_eq] at h1
    exact h1
  have hex_c : ∃ c ∈ G.neighborSet b, c ≠ a := by
    by_contra hno; push Not at hno
    have hsub : G.neighborSet b ⊆ {a} := fun z hz ↦ Set.mem_singleton_iff.mpr (hno z hz)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
    omega
  obtain ⟨c, hcb, hca⟩ := hex_c
  rw [SimpleGraph.mem_neighborSet] at hcb
  obtain ⟨p, hp⟩ :=
    (hconn a c).exists_walk_notMem_support_of_not_isCutVertex (hcut b) hab hcb.ne.symm
  refine ⟨p.append (Walk.cons hcb.symm Walk.nil), fun _ _ _ hmem ↦ ?_⟩
  rw [Walk.edges_append, List.mem_append] at hmem
  rcases hmem with hm1 | hm2
  · exact hp (Walk.snd_mem_support_of_mem_edges p hm1)
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases Sym2.eq_iff.mp hm2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hca h1.symm
    · exact hcb.ne h2

end WallFamily

/-! ### 5. The Universal Obstruction Set `etwUnivObs` and `wallImmersionParam` -/

section UniversalSet

/-- The five parameterized obstruction families `A = {H^1, H^2, H^3, H^4, H^5}` of Section 5
(`arXiv:2112.07524`, Theorem 7):
* `0 ↦ θ_{3+i}`
* `1 ↦ dot(θ_{3+i})`
* `2 ↦ tilde(φ_{3+i})`
* `3 ↦ dot(φ_{3+i})`
* `4 ↦ dot(W_{3+i})` -/
@[expose] noncomputable def etwUnivObs : Fin 5 → ParamFamily := fun j i ↦
  match j with
  | ⟨0, _⟩ => thetaGraph (3 + i)
  | ⟨1, _⟩ => dotTheta (3 + i)
  | ⟨2, _⟩ => tildeFan (3 + i)
  | ⟨3, _⟩ => dotFan (3 + i)
  | ⟨4, _⟩ => dotWall (3 + i) (by omega)

/-- Family `0` of `etwUnivObs`: `θ_{3+i}`. -/
lemma etwUnivObs_zero (i : ℕ) : etwUnivObs 0 i = thetaGraph (3 + i) := rfl

/-- Family `1` of `etwUnivObs`: `dot(θ_{3+i})`. -/
lemma etwUnivObs_one (i : ℕ) : etwUnivObs 1 i = dotTheta (3 + i) := rfl

/-- Family `2` of `etwUnivObs`: `tilde(φ_{3+i})`. -/
lemma etwUnivObs_two (i : ℕ) : etwUnivObs 2 i = tildeFan (3 + i) := rfl

/-- Family `3` of `etwUnivObs`: `dot(φ_{3+i})`. -/
lemma etwUnivObs_three (i : ℕ) : etwUnivObs 3 i = dotFan (3 + i) := rfl

/-- Family `4` of `etwUnivObs`: `dot(W_{3+i})`. -/
lemma etwUnivObs_four (i : ℕ) : etwUnivObs 4 i = dotWall (3 + i) (by omega) := rfl

/-- Family `⟨0, _⟩` of `etwUnivObs`: `θ_{3+i}`. -/
lemma etwUnivObs_mk_zero (h : 0 < 5) (i : ℕ) : etwUnivObs ⟨0, h⟩ i = thetaGraph (3 + i) := rfl

/-- Family `⟨1, _⟩` of `etwUnivObs`: `dot(θ_{3+i})`. -/
lemma etwUnivObs_mk_one (h : 1 < 5) (i : ℕ) : etwUnivObs ⟨1, h⟩ i = dotTheta (3 + i) := rfl

/-- Family `⟨2, _⟩` of `etwUnivObs`: `tilde(φ_{3+i})`. -/
lemma etwUnivObs_mk_two (h : 2 < 5) (i : ℕ) : etwUnivObs ⟨2, h⟩ i = tildeFan (3 + i) := rfl

/-- Family `⟨3, _⟩` of `etwUnivObs`: `dot(φ_{3+i})`. -/
lemma etwUnivObs_mk_three (h : 3 < 5) (i : ℕ) : etwUnivObs ⟨3, h⟩ i = dotFan (3 + i) := rfl

/-- Family `⟨4, _⟩` of `etwUnivObs`: `dot(W_{3+i})`. -/
lemma etwUnivObs_mk_four (h : 4 < 5) (i : ℕ) :
    etwUnivObs ⟨4, h⟩ i = dotWall (3 + i) (by omega) := rfl

/-- The wall-immersion parameter `p_{≤_im, {W}}(G) = max {i | W_{2+i} ≤_im G}` used to establish
incomparability between edge-treewidth and tree-cut width (`arXiv:2112.07524`, Section 5,
citing Wollan 2015 `tcw ∼ p_{≤_im, {W}}`). -/
noncomputable def wallImmersionParam (G : FinMultigraph) : ℕ :=
  sSup {i : ℕ | IsImmersion (wallGraph (2 + i) (by omega)) G}

/-- Definitional equation for `wallImmersionParam`. -/
theorem wallImmersionParam_eq (G : FinMultigraph) :
    wallImmersionParam G = sSup {i : ℕ | IsImmersion (wallGraph (2 + i) (by omega)) G} := by rfl

/-- Boundedness of the index set for `etwUnivObs`: every `etwUnivObs j i` has `n + m ≥ 3 + i`. -/
theorem etwUnivObs_size_ge (j : Fin 5) (i : ℕ) :
    3 + i ≤ (etwUnivObs j i).n + (etwUnivObs j i).m := by
  fin_cases j <;> dsimp only
  · rw [etwUnivObs_mk_zero, thetaGraph_n, thetaGraph_m]; omega
  · rw [etwUnivObs_mk_one, dotTheta_eq]
    have hn := le_weakSubdiv_n (thetaGraph (3 + i))
    have hm := le_weakSubdiv_m (thetaGraph (3 + i))
    rw [thetaGraph_n] at hn; rw [thetaGraph_m] at hm; omega
  · rw [etwUnivObs_mk_two, tildeFan_eq, subdivideEdges_n, subdivideEdges_m,
      fanGraph_n]; omega
  · rw [etwUnivObs_mk_three, dotFan_eq]
    have hn := le_weakSubdiv_n (fanGraph (3 + i))
    have hm := le_weakSubdiv_m (fanGraph (3 + i))
    rw [fanGraph_n] at hn; rw [fanGraph_m] at hm; omega
  · rw [etwUnivObs_mk_four, dotWall_eq]
    have hn := le_weakSubdiv_n (wallGraph (3 + i) (by omega))
    have htw := le_treewidth_wallGraph (r := 3 + i) (by omega)
    have htw_le : (wallGraph (3 + i) (by omega)).graph.toSimpleGraph.treewidth ≤
        (wallGraph (3 + i) (by omega)).n := by
      -- Every graph on `n` vertices has treewidth `≤ n` (single bag `Set.univ` of size `n`).
      let G := wallGraph (3 + i) (by omega)
      let T : SimpleGraph (Fin 1) := ⊥
      let X : Fin 1 → Set (Fin G.n) := fun _ ↦ Set.univ
      have hT : T.IsTree := by
        refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨0, fun u ↦ ?_⟩, fun u c hc ↦ ?_⟩
        · fin_cases u; exact Reachable.refl _
        · rcases c with _ | ⟨hab, _⟩
          · exact hc.ne_nil rfl
          · exact hab.elim
      have hTD : G.graph.toSimpleGraph.IsTreeDecomposition T X := by
        rw [SimpleGraph.isTreeDecomposition_iff]
        refine ⟨hT, by ext x; simp [X], fun _ _ _ ↦ ⟨0, trivial, trivial⟩, fun v a b ↦ ?_⟩
        have hab : a = b := Subtype.ext ((Fin.eq_zero a.1).trans (Fin.eq_zero b.1).symm)
        rw [hab]
      exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
        ⟨1, T, X, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr
          ⟨hTD, fun _ ↦ ⟨Set.toFinite _, by
            change (Set.univ : Set (Fin G.n)).ncard ≤ G.n + 1
            rw [Set.ncard_univ, Nat.card_fin]; omega⟩⟩⟩)
    omega

/-- The set `{i | ∃ j : Fin 5, WeakTopMinor (etwUnivObs j i) G}` is always bounded above. -/
theorem bddAbove_etwUnivObs (G : FinMultigraph) :
    BddAbove {i : ℕ | ∃ j : Fin 5, WeakTopMinor (etwUnivObs j i) G} := by
  refine ⟨G.n + G.m, ?_⟩
  rintro i ⟨j, hwtp⟩
  have h1 := etwUnivObs_size_ge j i
  have h2 := hwtp.counts_le
  omega

end UniversalSet

end Papers.arxiv_2112_07524
