module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import PaperLib.RingTheory.StanleyReisner.EdgeIdealPowers

import Mathlib.Tactic.FinCases

/-!
# Concrete Simple Graphs and Invariants

Defines the concrete graphs `\mathbb{G}_1`, `\mathbb{G}_2`, `\mathbb{G}'_1`, `\mathbb{P}_3`,
the triangle-with-tail graph, `\mathbb{G}_3`, `\mathbb{G}_4`, `\mathbb{G}_5`, `\mathbb{E}_k`,
`\mathbb{F}_k`, `\mathbb{G}_6`, and `\mathbb{G}_7` appearing in Chu–Lu (`arXiv:2112.04844`) and
establishes their connectivity, independence numbers, clique numbers, girths, and dominating
triangles.

## Main declarations

* `Papers.«arxiv-2112.04844».graphG1`, `Papers.«arxiv-2112.04844».graphG2`,
  `Papers.«arxiv-2112.04844».graphG1Prime`, `Papers.«arxiv-2112.04844».graphP3`,
  `Papers.«arxiv-2112.04844».graphPawTail`, `Papers.«arxiv-2112.04844».graphG3`,
  `Papers.«arxiv-2112.04844».graphG4`, `Papers.«arxiv-2112.04844».graphG5`,
  `Papers.«arxiv-2112.04844».graphEk`, `Papers.«arxiv-2112.04844».graphFk`,
  `Papers.«arxiv-2112.04844».graphG6`, `Papers.«arxiv-2112.04844».graphG7`: concrete simple graphs
  from Figures 1–3 and Sections 2–3.
* `Papers.«arxiv-2112.04844».graphFkOneIsoG1`: explicit isomorphism `\mathbb{F}_1 \simeq_g
  \mathbb{G}_1`.
* Invariant theorems for each concrete graph (`*_connected`, `*_indepNum`, `*_cliqueNum`,
  `*_egirth`, `*_hasDominatingTriangle`).

## Source correspondence

`main.tex` (`arXiv:2112.04844`):
* Figure 1 (`\label{g4}`): `graphG1`, `graphG2`.
* Section 2 small-order examples: `graphP3`, `graphPawTail`, `graphG1_hasDominatingTriangle`,
  `graphG2_hasDominatingTriangle`, `not_hasDominatingTriangle_graphPawTail`.
* Figure 2 (`\label{g2}`) and Example (`\label{G3G4G5}`): `graphG3`, `graphG4`, `graphG5`.
* Section 3 (`\label{G_2}`, `\label{F_k}`, `\label{3n-2}`, Figure 3 `\label{g3}`): `graphEk`,
  `graphFk`, `graphFkOneIsoG1`, `graphG1Prime`, `graphG6`, `graphG7`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open SimpleGraph

section ConcreteGraphs

/-- Paw graph `\mathbb{G}_1` on `Fin 4`: triangle `{0, 1, 2}` plus pendant edge `{2, 3}`. -/
def graphG1 : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3)}

lemma graphG1_def : graphG1 = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3)} := rfl

@[simp, grind =] lemma graphG1_adj {u v : Fin 4} : graphG1.Adj u v ↔
    u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨ s(u, v) = s(2, 3)) := by
  simp [graphG1, and_comm]

instance instDecidableRelGraphG1Adj : DecidableRel graphG1.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG1_adj

/-- Diamond graph `\mathbb{G}_2` on `Fin 4`: triangle `{0, 1, 2}` plus `{2, 3}` and `{0, 3}`. -/
def graphG2 : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 3)}

lemma graphG2_def : graphG2 = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 3)} := rfl

@[simp, grind =] lemma graphG2_adj {u v : Fin 4} : graphG2.Adj u v ↔ u ≠ v ∧
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 3)) := by simp [graphG2, and_comm]

instance instDecidableRelGraphG2Adj : DecidableRel graphG2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG2_adj

/-- Graph `\mathbb{G}'_1` on `Fin 4`: triangle `{0, 1, 2}` with isolated vertex `3`. -/
def graphG1Prime : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0)}

lemma graphG1Prime_def : graphG1Prime = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0)} := rfl

@[simp, grind =] lemma graphG1Prime_adj {u v : Fin 4} : graphG1Prime.Adj u v ↔
    u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0)) := by
  simp [graphG1Prime, and_comm]

instance instDecidableRelGraphG1PrimeAdj : DecidableRel graphG1Prime.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG1Prime_adj

/-- Path graph `\mathbb{P}_3` on `Fin 4`: edges `{0, 1}`, `{1, 2}`, and `{2, 3}`. -/
def graphP3 : SimpleGraph (Fin 4) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

lemma graphP3_def : graphP3 = fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} := rfl

@[simp, grind =] lemma graphP3_adj {u v : Fin 4} : graphP3.Adj u v ↔
    u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)) := by
  simp [graphP3, and_comm]

instance instDecidableRelGraphP3Adj : DecidableRel graphP3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphP3_adj

/-- Triangle-with-tail graph on `Fin 5`: triangle `{0, 1, 2}` plus path `0 - 3 - 4`. -/
def graphPawTail : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4)}

lemma graphPawTail_def :
    graphPawTail = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4)} := rfl

@[simp, grind =] lemma graphPawTail_adj {u v : Fin 5} : graphPawTail.Adj u v ↔ u ≠ v ∧
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(3, 4)) := by simp [graphPawTail, and_comm]

instance instDecidableRelGraphPawTailAdj : DecidableRel graphPawTail.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphPawTail_adj

/-- Graph `\mathbb{G}_3` on `Fin 7`: two disjoint triangles `{0,1,2}`, `{3,4,5}` plus vertex `6`
adjacent to `{2, 3, 4, 5}`. -/
def graphG3 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
    (u.val = 6 ∧ 2 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 2 ≤ u.val ∧ u.val < 6))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h' | h' | h' | h' <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma graphG3_def (u v : Fin 7) : graphG3.Adj u v = (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
    (u.val = 6 ∧ 2 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 2 ≤ u.val ∧ u.val < 6))) := rfl

@[simp, grind =] lemma graphG3_adj {u v : Fin 7} : graphG3.Adj u v ↔ u ≠ v ∧
    ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
      (u.val = 6 ∧ 2 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 2 ≤ u.val ∧ u.val < 6)) := Iff.rfl

instance instDecidableRelGraphG3Adj : DecidableRel graphG3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG3_adj

/-- Graph `\mathbb{G}_4` on `Fin 7`: `\mathbb{G}_3` together with edge `{1, 6}`. -/
def graphG4 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
    (u.val = 6 ∧ 1 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 1 ≤ u.val ∧ u.val < 6))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h' | h' | h' | h' <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma graphG4_def (u v : Fin 7) : graphG4.Adj u v = (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
    (u.val = 6 ∧ 1 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 1 ≤ u.val ∧ u.val < 6))) := rfl

@[simp, grind =] lemma graphG4_adj {u v : Fin 7} : graphG4.Adj u v ↔ u ≠ v ∧
    ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
      (u.val = 6 ∧ 1 ≤ v.val ∧ v.val < 6) ∨ (v.val = 6 ∧ 1 ≤ u.val ∧ u.val < 6)) := Iff.rfl

instance instDecidableRelGraphG4Adj : DecidableRel graphG4.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG4_adj

/-- Graph `\mathbb{G}_5` on `Fin 7`: `\mathbb{G}_4` together with edge `{0, 6}`. -/
def graphG5 : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨ u.val = 6 ∨ v.val = 6)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h' | h' | h' | h' <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma graphG5_def (u v : Fin 7) : graphG5.Adj u v = (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨ u.val = 6 ∨ v.val = 6)) := rfl

@[simp, grind =] lemma graphG5_adj {u v : Fin 7} : graphG5.Adj u v ↔ u ≠ v ∧
    ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ u.val < 6 ∧ 3 ≤ v.val ∧ v.val < 6) ∨
      u.val = 6 ∨ v.val = 6) := Iff.rfl

instance instDecidableRelGraphG5Adj : DecidableRel graphG5.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG5_adj

/-- Graph `\mathbb{E}_k` on `Fin (k + 2)`: edge `{k, k + 1}` plus `{k, i}` and `{k + 1, i}` for
`i < k`. -/
def graphEk (k : ℕ) : SimpleGraph (Fin (k + 2)) where
  Adj u v := u ≠ v ∧ (k ≤ u.val ∨ k ≤ v.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma graphEk_def (k : ℕ) (u v : Fin (k + 2)) :
    (graphEk k).Adj u v = (u ≠ v ∧ (k ≤ u.val ∨ k ≤ v.val)) := rfl

@[simp, grind =] lemma graphEk_adj {k : ℕ} {u v : Fin (k + 2)} :
    (graphEk k).Adj u v ↔ u ≠ v ∧ (k ≤ u.val ∨ k ≤ v.val) := Iff.rfl

instance instDecidableRelGraphEkAdj (k : ℕ) : DecidableRel (graphEk k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphEk_adj

/-- Graph `\mathbb{F}_k` on `Fin (k + 3)`: edges `{i, j}` (`i < k ≤ j`) together with
`{k, k + 1}`. -/
def graphFk (k : ℕ) : SimpleGraph (Fin (k + 3)) where
  Adj u v := (u.val < k ∧ k ≤ v.val) ∨ (v.val < k ∧ k ≤ u.val) ∨
    (u.val = k ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = k)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

lemma graphFk_def (k : ℕ) (u v : Fin (k + 3)) :
    (graphFk k).Adj u v = ((u.val < k ∧ k ≤ v.val) ∨ (v.val < k ∧ k ≤ u.val) ∨
      (u.val = k ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = k)) := rfl

@[simp, grind =] lemma graphFk_adj {k : ℕ} {u v : Fin (k + 3)} :
    (graphFk k).Adj u v ↔ (u.val < k ∧ k ≤ v.val) ∨ (v.val < k ∧ k ≤ u.val) ∨
      (u.val = k ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = k) := Iff.rfl

instance instDecidableRelGraphFkAdj (k : ℕ) : DecidableRel (graphFk k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphFk_adj

/-- Explicit graph isomorphism `\mathbb{F}_1 \simeq_g \mathbb{G}_1`. -/
def graphFkOneIsoG1 : graphFk 1 ≃g graphG1 where
  toFun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
  invFun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Graph `\mathbb{G}_6` on `Fin 5`: triangle `{0, 1, 2}` plus pendant edges `{2, 3}` and
`{0, 4}`. -/
def graphG6 : SimpleGraph (Fin 5) := fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 4)}

lemma graphG6_def : graphG6 = fromEdgeSet {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(0, 4)} := rfl

@[simp, grind =] lemma graphG6_adj {u v : Fin 5} : graphG6.Adj u v ↔ u ≠ v ∧
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 0) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(0, 4)) := by simp [graphG6, and_comm]

instance instDecidableRelGraphG6Adj : DecidableRel graphG6.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG6_adj

/-- House graph `\mathbb{G}_7` on `Fin 5`: `\mathbb{G}_6` together with edge `{3, 4}`. -/
def graphG7 : SimpleGraph (Fin 5) := graphG6 ⊔ SimpleGraph.edge 3 4

lemma graphG7_def : graphG7 = graphG6 ⊔ SimpleGraph.edge 3 4 := rfl

@[simp, grind =] lemma graphG7_adj {u v : Fin 5} :
    graphG7.Adj u v ↔ graphG6.Adj u v ∨ s(u, v) = s(3, 4) := by
  simp only [graphG7, sup_adj, edge_adj, Sym2.eq_iff]
  refine ⟨fun h ↦ h.imp id And.left, fun h ↦ h.imp id fun h' ↦ ⟨h', ?_⟩⟩
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

instance instDecidableRelGraphG7Adj : DecidableRel graphG7.Adj :=
  fun _ _ ↦ decidable_of_iff' _ graphG7_adj

end ConcreteGraphs

section ConcreteInvariants

/-- Helper: `G.CliqueFree (k + 1)` implies `G.cliqueNum ≤ k`. -/
lemma cliqueNum_le_of_cliqueFree {α : Type*} {G : SimpleGraph α} {k : ℕ}
    (h : G.CliqueFree (k + 1)) : G.cliqueNum ≤ k := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum; by_contra hlt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by rw [hs.2]; omega : k + 1 ≤ s.card)
  exact h t ⟨hs.1.subset (by exact_mod_cast hts), htcard⟩

/-- Helper: `Gᶜ.CliqueFree (k + 1)` implies `G.indepNum ≤ k`. -/
private lemma indepNum_le_of_compl_cliqueFree {α : Type*} {G : SimpleGraph α} {k : ℕ}
    (h : Gᶜ.CliqueFree (k + 1)) : G.indepNum ≤ k := by
  rw [← cliqueNum_compl]; exact cliqueNum_le_of_cliqueFree h

/-- Helper: no triple of pairwise adjacent vertices implies `G.CliqueFree 3`. -/
lemma cliqueFree_three_of_forall {α : Type*} {G : SimpleGraph α}
    (h : ∀ a b c : α, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) : G.CliqueFree 3 := by
  classical intro s hs; obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  exact h a b c ⟨hab, hac, hbc⟩

/-- Helper: no 4-tuple of pairwise adjacent vertices implies `G.CliqueFree 4`. -/
lemma cliqueFree_four_of_forall {α : Type*} {G : SimpleGraph α}
    (h : ∀ a b c d : α,
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)) :
    G.CliqueFree 4 := by
  classical
  intro s hs; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ :=
    Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem ha, hs.2])
  have hb' : b ∈ s.erase a := by rw [heq]; simp
  have hc' : c ∈ s.erase a := by rw [heq]; simp
  have hd' : d ∈ s.erase a := by rw [heq]; simp
  exact h a b c d
    ⟨hs.1 ha (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb').symm,
     hs.1 ha (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc').symm,
     hs.1 ha (Finset.mem_of_mem_erase hd') (Finset.ne_of_mem_erase hd').symm,
     hs.1 (Finset.mem_of_mem_erase hb') (Finset.mem_of_mem_erase hc') hbc,
     hs.1 (Finset.mem_of_mem_erase hb') (Finset.mem_of_mem_erase hd') hbd,
     hs.1 (Finset.mem_of_mem_erase hc') (Finset.mem_of_mem_erase hd') hcd⟩

/-- Helper: a triangle in `G` forces `G.egirth = 3`. -/
lemma egirth_eq_three_of_triangle {α : Type*} {G : SimpleGraph α} {a b c : α}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.egirth = 3 := by
  classical
  refine le_antisymm ?_ three_le_egirth
  obtain ⟨_, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp
    ⟨{a, b, c}, is3Clique_triple_iff.mpr ⟨hab, hca.symm, hbc⟩⟩
  exact hw.egirth_le_length.trans_eq (by simp [hlen])

/-- Helper: `G.CliqueFree 3` implies `4 ≤ G.egirth`. -/
lemma four_le_egirth_of_cliqueFree_three {α : Type*} {G : SimpleGraph α}
    (h : G.CliqueFree 3) : 4 ≤ G.egirth := by
  rw [le_egirth]; intro a w hw; have h3 := hw.three_le_length
  have hne3 : w.length ≠ 3 := fun heq ↦ by
    obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ⟨a, w, hw, heq⟩; exact h s hs
  exact_mod_cast (by omega : 4 ≤ w.length)

/-- Helper: reachability from a base vertex `v₀` implies `G.Connected`. -/
lemma connected_of_base_reach {α : Type*} {G : SimpleGraph α} (v₀ : α)
    (h : ∀ v, G.Reachable v₀ v) : G.Connected :=
  let : Nonempty α := ⟨v₀⟩; ⟨fun u v ↦ (h u).symm.trans (h v)⟩

/-- Helper: two distinct non-adjacent vertices imply `2 ≤ G.indepNum`. -/
lemma two_le_indepNum_of_not_adj {α : Type*} [Finite α]
    {G : SimpleGraph α} {u v : α} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.indepNum := by
  classical
  have hind : G.IsIndepSet ({u, v} : Finset α) := fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals first | exact (hab rfl).elim | exact hnadj | exact fun h ↦ hnadj h.symm
  simpa [Finset.card_pair hne] using hind.card_le_indepNum

/-- Helper: `G.CliqueFree 4` plus a triangle implies `G.cliqueNum = 3`. -/
lemma cliqueNum_eq_three_of_witness {α : Type*} [Finite α]
    {G : SimpleGraph α} (hfree : G.CliqueFree 4) {a b c : α}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : G.cliqueNum = 3 := by
  classical
  refine le_antisymm (cliqueNum_le_of_cliqueFree hfree) ?_
  have hcl : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
  exact hcl.card_eq ▸ hcl.isClique.card_le_cliqueNum

/-- `graphG1` is connected. -/
theorem graphG1_connected : graphG1.Connected := connected_of_base_reach 2 fun v ↦ by
  fin_cases v <;> first | exact Reachable.rfl | exact Adj.reachable (by decide)

/-- `graphG1` has independence number `2`. -/
theorem graphG1_indepNum : graphG1.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree <| cliqueFree_three_of_forall <| by decide)
    (two_le_indepNum_of_not_adj (u := (0 : Fin 4)) (v := 3) (by decide) (by decide))

/-- `graphG1` has clique number `3`. -/
theorem graphG1_cliqueNum : graphG1.cliqueNum = 3 :=
  cliqueNum_eq_three_of_witness (cliqueFree_four_of_forall <| by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG1` has extended girth `3`. -/
theorem graphG1_egirth : graphG1.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG1` has a dominating triangle (`{0, 1, 2}`). -/
theorem graphG1_hasDominatingTriangle : graphG1.HasDominatingTriangle := by
  refine ⟨0, 1, 2, by decide, by decide, by decide, fun v ↦ ?_⟩; fin_cases v <;> decide

/-- `graphG2` is connected. -/
theorem graphG2_connected : graphG2.Connected :=
  graphG1_connected.mono fun _ _ h ↦ graphG2_adj.mpr
    ⟨(graphG1_adj.mp h).1, by rcases (graphG1_adj.mp h).2 with h' | h' | h' | h' <;> tauto⟩

/-- `graphG2` has independence number `2`. -/
theorem graphG2_indepNum : graphG2.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree <| cliqueFree_three_of_forall <| by decide)
    (two_le_indepNum_of_not_adj (u := (1 : Fin 4)) (v := 3) (by decide) (by decide))

/-- `graphG2` has clique number `3`. -/
theorem graphG2_cliqueNum : graphG2.cliqueNum = 3 :=
  cliqueNum_eq_three_of_witness (cliqueFree_four_of_forall <| by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG2` has extended girth `3`. -/
theorem graphG2_egirth : graphG2.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG2` has a dominating triangle (`{0, 1, 2}`). -/
theorem graphG2_hasDominatingTriangle : graphG2.HasDominatingTriangle := by
  refine ⟨0, 1, 2, by decide, by decide, by decide, fun v ↦ ?_⟩; fin_cases v <;> decide

/-- `graphG1Prime` is disconnected. -/
theorem graphG1Prime_not_connected : ¬ graphG1Prime.Connected := fun hc ↦ by
  obtain ⟨w, hw⟩ := (hc 0 3).nonempty_neighborSet_right (by decide : (0 : Fin 4) ≠ 3)
  fin_cases w <;> simp at hw

/-- `graphG1Prime` has clique number `3`. -/
theorem graphG1Prime_cliqueNum : graphG1Prime.cliqueNum = 3 :=
  cliqueNum_eq_three_of_witness (cliqueFree_four_of_forall <| by decide)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG1Prime` has extended girth `3`. -/
theorem graphG1Prime_egirth : graphG1Prime.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphP3` is connected. -/
theorem graphP3_connected : graphP3.Connected := connected_of_base_reach 1 fun v ↦ by
  fin_cases v <;> first
    | exact Reachable.rfl
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := (2 : Fin 4)) (by decide)).trans (Adj.reachable (by decide))

/-- `graphP3` has independence number `2`. -/
theorem graphP3_indepNum : graphP3.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree <| cliqueFree_three_of_forall <| by decide)
    (two_le_indepNum_of_not_adj (u := (0 : Fin 4)) (v := 2) (by decide) (by decide))

/-- `graphP3` is acyclic, so its extended girth is `⊤`. -/
theorem graphP3_egirth : graphP3.egirth = ⊤ := by
  rw [egirth_eq_top]
  exact (show graphP3 = pathGraph 4 by
    ext u v; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]) ▸ isAcyclic_pathGraph 4

/-- `graphPawTail` is connected. -/
theorem graphPawTail_connected : graphPawTail.Connected := connected_of_base_reach 0 fun v ↦ by
  fin_cases v <;> first
    | exact Reachable.rfl
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := (3 : Fin 5)) (by decide)).trans (Adj.reachable (by decide))

/-- `graphPawTail` has independence number `2`. -/
theorem graphPawTail_indepNum : graphPawTail.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree <| cliqueFree_three_of_forall <| by decide)
    (two_le_indepNum_of_not_adj (u := (1 : Fin 5)) (v := 3) (by decide) (by decide))

/-- `graphPawTail` has extended girth `3`. -/
theorem graphPawTail_egirth : graphPawTail.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphPawTail` has no dominating triangle (vertex `4` is only adjacent to `3`). -/
theorem not_hasDominatingTriangle_graphPawTail : ¬ graphPawTail.HasDominatingTriangle := by
  rintro ⟨a, b, c, hab, hbc, hac, hdom⟩
  rcases hdom 4 with h4 | h4 | h4 <;> revert a b c <;> decide

private lemma graphG3_le_graphG4 : graphG3 ≤ graphG4 := fun _ _ h ↦
  ⟨h.1, by rcases h.2 with h' | h' | h' | h' <;> omega⟩

private lemma graphG4_le_graphG5 : graphG4 ≤ graphG5 := fun _ _ h ↦
  ⟨h.1, by rcases h.2 with h' | h' | h' | h' <;> omega⟩

private lemma graphG3_compl_cliqueFree_three : graphG3ᶜ.CliqueFree 3 :=
  cliqueFree_three_of_forall <| by decide

private lemma graphG4_compl_cliqueFree_three : graphG4ᶜ.CliqueFree 3 :=
  graphG3_compl_cliqueFree_three.anti (compl_le_compl graphG3_le_graphG4)

private lemma graphG5_compl_cliqueFree_three : graphG5ᶜ.CliqueFree 3 :=
  graphG4_compl_cliqueFree_three.anti (compl_le_compl graphG4_le_graphG5)

/-- `graphG3` is connected. -/
theorem graphG3_connected : graphG3.Connected := connected_of_base_reach 6 fun v ↦ by
  fin_cases v <;> first
    | exact Reachable.rfl
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := (2 : Fin 7)) (by decide)).trans (Adj.reachable (by decide))

/-- `graphG4` is connected. -/
theorem graphG4_connected : graphG4.Connected := graphG3_connected.mono graphG3_le_graphG4

/-- `graphG5` is connected. -/
theorem graphG5_connected : graphG5.Connected := graphG4_connected.mono graphG4_le_graphG5

/-- `graphG3` has independence number `2`. -/
theorem graphG3_indepNum : graphG3.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree graphG3_compl_cliqueFree_three)
    (two_le_indepNum_of_not_adj (u := (0 : Fin 7)) (v := 3) (by decide) (by decide))

/-- `graphG4` has independence number `2`. -/
theorem graphG4_indepNum : graphG4.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree graphG4_compl_cliqueFree_three)
    (two_le_indepNum_of_not_adj (u := (0 : Fin 7)) (v := 3) (by decide) (by decide))

/-- `graphG5` has independence number `2`. -/
theorem graphG5_indepNum : graphG5.indepNum = 2 :=
  le_antisymm (indepNum_le_of_compl_cliqueFree graphG5_compl_cliqueFree_three)
    (two_le_indepNum_of_not_adj (u := (0 : Fin 7)) (v := 3) (by decide) (by decide))

/-- The complement of `graphG3` has extended girth at least `4`. -/
theorem four_le_egirth_compl_graphG3 : 4 ≤ graphG3ᶜ.egirth :=
  four_le_egirth_of_cliqueFree_three graphG3_compl_cliqueFree_three

/-- The complement of `graphG4` has extended girth at least `4`. -/
theorem four_le_egirth_compl_graphG4 : 4 ≤ graphG4ᶜ.egirth :=
  four_le_egirth_of_cliqueFree_three graphG4_compl_cliqueFree_three

/-- The complement of `graphG5` has extended girth at least `4`. -/
theorem four_le_egirth_compl_graphG5 : 4 ≤ graphG5ᶜ.egirth :=
  four_le_egirth_of_cliqueFree_three graphG5_compl_cliqueFree_three

/-- Every vertex in `graphG3ᶜ` has at least one neighbor. -/
theorem exists_adj_compl_graphG3 : ∀ v : Fin 7, ∃ w, graphG3ᶜ.Adj v w := by decide

/-- Every vertex in `graphG4ᶜ` has at least one neighbor. -/
theorem exists_adj_compl_graphG4 : ∀ v : Fin 7, ∃ w, graphG4ᶜ.Adj v w := by decide

private lemma graphG7_cliqueFree_four : graphG7.CliqueFree 4 :=
  cliqueFree_four_of_forall <| by decide

/-- `graphG6` is connected. -/
theorem graphG6_connected : graphG6.Connected := connected_of_base_reach 2 fun v ↦ by
  fin_cases v <;> first
    | exact Reachable.rfl
    | exact Adj.reachable (by decide)
    | exact (Adj.reachable (v := (0 : Fin 5)) (by decide)).trans (Adj.reachable (by decide))

/-- `graphG6` has clique number `3`. -/
theorem graphG6_cliqueNum : graphG6.cliqueNum = 3 :=
  cliqueNum_eq_three_of_witness (graphG7_cliqueFree_four.anti le_sup_left)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG6` has extended girth `3`. -/
theorem graphG6_egirth : graphG6.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG7` is connected. -/
theorem graphG7_connected : graphG7.Connected := graphG6_connected.mono le_sup_left

/-- `graphG7` has clique number `3`. -/
theorem graphG7_cliqueNum : graphG7.cliqueNum = 3 :=
  cliqueNum_eq_three_of_witness graphG7_cliqueFree_four
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- `graphG7` has extended girth `3`. -/
theorem graphG7_egirth : graphG7.egirth = 3 :=
  egirth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

end ConcreteInvariants

end Papers.arxiv_2112_04844
