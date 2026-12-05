/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Zhang, Huiqiu Lin, "Perfect matching
   and distance spectral radius in graphs and bipartite graphs", arXiv:2101.04324,
   https://arxiv.org/abs/2101.04324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import PaperLib.Combinatorics.SimpleGraph.Tutte
public import PaperLib.Combinatorics.SpectralGraph.DistanceSpectrum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Invariants and Extremal Graph Families (`arXiv:2101.04324v1`)

This module formalizes the graph invariants, introductory observations, and extremal/reduction
graph families studied in Zhang and Lin (`arXiv:2101.04324v1`):

1. **Matching number, balanced bipartite graphs, and Wiener index** (Section 1 & Section 2):
   - `matchingNumber` ($\alpha(G)$, maximum number of edges in a matching of $G$), together with
     `hasPerfectMatching_iff_even_and_matchingNumber_eq` ($\alpha(G) = |V(G)| / 2$ and $|V(G)|$
     even when $G$ has a perfect matching).
   - `IsBalancedBipartite` and `not_hasPerfectMatching_of_isBipartiteWith_ncard_ne` (an unbalanced
     bipartite graph has no perfect matching).
   - `wienerIndex` ($W(G) = \sum_{\{u,v\}} d_G(u,v)$) and the Rayleigh lower bound
     `two_mul_wienerIndex_div_card_le_distanceSpecRadius`
     ($\frac{2W(G)}{n} \le \lambda_1(D(G))$).
2. **General-graph extremal and barrier-reduction families** (Sections 1–2):
   - `splitStarGraph` ($S_{n,k} \cong K_k \vee (n - k)K_1$),
   - `splitCliqueSumGraph` ($K_s \vee (K_a \cup b K_1)$), unifying `generalExtremalGraph`
     ($G^* \cong K_1 \vee (K_{n-3} \cup 2K_1)$), `doubleJoinGraph`
     ($G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$), and `tildeGraph`
     ($\widetilde{G} \cong K_s \vee (K_{n - 2s - 1} \cup (s + 1)K_1)$),
     complementing `SimpleGraph.joinCliqueUnion` from
     `PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin`.
3. **Balanced bipartite extremal and Hall-defect families** (Sections 1–2):
   - `bipartiteDefectGraph` ($B_{s,p} \cong K_{n,n} - e(S, Y \setminus N(S))$),
   - `bipartiteExtremalGraph` ($B_{n-1,n-2}$).

## Main declarations

- `Papers.arxiv_2101_04324.matchingNumber`,
  `Papers.arxiv_2101_04324.hasPerfectMatching_iff_even_and_matchingNumber_eq`.
- `Papers.arxiv_2101_04324.IsBalancedBipartite`,
  `Papers.arxiv_2101_04324.not_hasPerfectMatching_of_isBipartiteWith_ncard_ne`.
- `Papers.arxiv_2101_04324.wienerIndex`,
  `Papers.arxiv_2101_04324.two_mul_wienerIndex_div_card_le_distanceSpecRadius`.
- `Papers.arxiv_2101_04324.splitStarGraph`,
  `Papers.arxiv_2101_04324.splitCliqueSumGraph`,
  `Papers.arxiv_2101_04324.generalExtremalGraph`,
  `Papers.arxiv_2101_04324.doubleJoinGraph`,
  `Papers.arxiv_2101_04324.tildeGraph`,
  `Papers.arxiv_2101_04324.bipartiteDefectGraph`,
  `Papers.arxiv_2101_04324.bipartiteExtremalGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04324v1`):
- Section 1 (lines 116–215, Figs. 1–2): `matchingNumber`, `IsBalancedBipartite`, `splitStarGraph`,
  `generalExtremalGraph`, `bipartiteExtremalGraph`.
- Section 2 (lines 269–382, 493–516, Figs. 3–4): `wienerIndex`, `doubleJoinGraph`,
  `tildeGraph`, `bipartiteDefectGraph`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2101_04324

/-! ### 1. Matching Number, Balanced Bipartite Graphs, and Wiener Index -/

/-- The matching number $\alpha(G)$ of a finite simple graph $G$: the maximum number of edges in a
matching of $G$, equal to half `G.maxMatchedOn Finset.univ`. -/
noncomputable def matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.maxMatchedOn Finset.univ / 2

/-- Definitional expansion of `matchingNumber`. -/
theorem matchingNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    matchingNumber G = G.maxMatchedOn Finset.univ / 2 := by rfl

/-- Twice the matching number of `G` equals `G.maxMatchedOn Finset.univ`. -/
theorem two_mul_matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * matchingNumber G = G.maxMatchedOn Finset.univ := by
  obtain ⟨k, hk⟩ := G.even_maxMatchedOn Finset.univ
  rw [matchingNumber_def, hk]
  omega

/-- The matching number of `G` is at most `Fintype.card V / 2`. -/
theorem matchingNumber_le_half_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    matchingNumber G ≤ Fintype.card V / 2 := by
  have hle := G.maxMatchedOn_le_card (Finset.univ : Finset V)
  simp only [Finset.card_univ] at hle
  rw [matchingNumber_def]
  omega

/-- A finite simple graph `G` has a perfect matching if and only if `|V|` is even and
`matchingNumber G = |V| / 2` (`main.tex`, Section 1, line 116). -/
theorem hasPerfectMatching_iff_even_and_matchingNumber_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      Even (Fintype.card V) ∧ matchingNumber G = Fintype.card V / 2 := by
  rw [SimpleGraph.exists_isPerfectMatching_iff_maxMatchedOn_eq_card]
  have h2 := two_mul_matchingNumber G
  refine ⟨fun heq ↦ ?_, fun ⟨⟨m, hm⟩, hmatch⟩ ↦ ?_⟩
  · refine ⟨⟨matchingNumber G, by omega⟩, ?_⟩
    omega
  · omega

/-- A simple graph `G` on `V` is a balanced bipartite graph if `V` admits a bipartition `X ⊔ Y`
with `X.ncard = Y.ncard` (`main.tex`, Section 1, lines 164–165). -/
def IsBalancedBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard

@[simp]
theorem isBalancedBipartite_iff {V : Type*} (G : SimpleGraph V) :
    IsBalancedBipartite G ↔
      ∃ X Y : Set V, G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard := by rfl

/-- For a connected finite graph `G` on at least `2` vertices, any bipartition
`G.IsBipartiteWith X Y` automatically covers `Set.univ`. -/
theorem isBipartiteWith_union_eq_univ_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {X Y : Set V}
    (hBip : G.IsBipartiteWith X Y) :
    X ∪ Y = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  have hv : ∃ w : V, w ≠ u := by
    by_cases hux : x = u
    · exact ⟨y, fun hyu ↦ hxy (hux.trans hyu.symm)⟩
    · exact ⟨x, hux⟩
  obtain ⟨w, hwu⟩ := hv
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ z _ hadj _ =>
    rcases hBip.mem_of_adj hadj with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact Or.inl hu
    · exact Or.inr hu

/-- If a graph `G` is bipartite with parts `X` and `Y` satisfying `X.ncard ≠ Y.ncard`, then `G`
has no perfect matching (`main.tex`, Section 1, line 165). -/
theorem not_hasPerfectMatching_of_isBipartiteWith_ncard_ne {V : Type*}
    {G : SimpleGraph V} {X Y : Set V} (hBip : G.IsBipartiteWith X Y)
    (hne : X.ncard ≠ Y.ncard) :
    ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rintro ⟨M, hM⟩
  rw [Subgraph.isPerfectMatching_iff] at hM
  choose mate hmate_adj hmate_uniq using hM
  have hmate_inv : ∀ v : V, mate (mate v) = v := fun v ↦
    (hmate_uniq (mate v) v (hmate_adj v).symm).symm
  have htoY : ∀ x ∈ X, mate x ∈ Y := fun x hx ↦
    hBip.mem_of_mem_adj hx (M.adj_sub (hmate_adj x))
  have htoX : ∀ y ∈ Y, mate y ∈ X := fun y hy ↦
    hBip.mem_of_mem_adj' hy (M.adj_sub (hmate_adj y).symm)
  let e : X ≃ Y := {
    toFun := fun x ↦ ⟨mate x.1, htoY x.1 x.2⟩
    invFun := fun y ↦ ⟨mate y.1, htoX y.1 y.2⟩
    left_inv := fun x ↦ Subtype.ext (hmate_inv x.1)
    right_inv := fun y ↦ Subtype.ext (hmate_inv y.1)
  }
  have heq : X.ncard = Y.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  exact hne heq

/-- The Wiener index $W(G) = \frac{1}{2} \sum_{u, v \in V} d_G(u, v)$ of a finite simple graph $G$
(`main.tex`, Section 2, line 269). -/
noncomputable def wienerIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (∑ u : V, G.transmission u) / 2

/-- Definitional expansion of `wienerIndex`. -/
theorem wienerIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    wienerIndex G = (∑ u : V, G.transmission u) / 2 := by rfl

/-- Twice the Wiener index equals the sum of all ordered pairwise distances in `G`. -/
theorem two_mul_wienerIndex_eq_sum_dist {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u : V, ∑ v : V, G.dist u v := by
  classical
  have htrans : (∑ u : V, G.transmission u) = ∑ p : V × V, G.dist p.1 p.2 := by
    simp only [SimpleGraph.transmission_def]
    exact (Fintype.sum_prod_type fun p : V × V ↦ G.dist p.1 p.2).symm
  have heven : Even (∑ p : V × V, G.dist p.1 p.2) := by
    let s : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hdiag : (∑ p : V × V, G.dist p.1 p.2) = ∑ p ∈ s, G.dist p.1 p.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : V × V ↦ p.1 ≠ p.2)]
      have hzero :
          ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ ¬ p.1 ≠ p.2), G.dist p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        rw [hp, SimpleGraph.dist_self]
      dsimp only [s]
      omega
    rw [hdiag]
    let lin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let s₁ := s.filter fun p ↦ lin p.1 < lin p.2
    let s₂ := s.filter fun p ↦ ¬ lin p.1 < lin p.2
    have hsplit : (∑ p ∈ s, G.dist p.1 p.2) =
        (∑ p ∈ s₁, G.dist p.1 p.2) + (∑ p ∈ s₂, G.dist p.1 p.2) :=
      (Finset.sum_filter_add_sum_filter_not s _ (fun p : V × V ↦ G.dist p.1 p.2)).symm
    have hbij : (∑ p ∈ s₁, G.dist p.1 p.2) = ∑ p ∈ s₂, G.dist p.1 p.2 := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [s₁, s₂, s, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, Nat.not_lt.mpr hp.2.le⟩
      · intro a _ b _ hab
        ext <;> [exact (Prod.mk.inj hab).2; exact (Prod.mk.inj hab).1]
      · intro b hb
        refine ⟨(b.2, b.1), ?_, by simp⟩
        simp only [s₁, s₂, s, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨hb.1.symm, ?_⟩
        have hne_lin : lin b.1 ≠ lin b.2 := fun h ↦ hb.1 (lin.injective h)
        omega
      · intro p _
        exact dist_comm
    exact ⟨∑ p ∈ s₁, G.dist p.1 p.2, by omega⟩
  rw [wienerIndex_def]
  have hsum : (∑ u : V, G.transmission u) = ∑ u : V, ∑ v : V, G.dist u v := by
    simp only [SimpleGraph.transmission_def]
  rw [htrans] at hsum
  obtain ⟨k, hk⟩ := heven
  rw [htrans, hk, ← hsum]
  omega

/-- Rayleigh quotient lower bound via the Wiener index (`main.tex`, Section 2, line 272):
$\frac{2W(G)}{|V|} \le \lambda_1(D(G))$. -/
theorem two_mul_wienerIndex_div_card_le_distanceSpecRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (2 * (wienerIndex G : ℝ)) / (Fintype.card V : ℝ) ≤ G.distanceSpecRadius := by
  have h2 : (2 * (wienerIndex G : ℝ)) = ∑ u : V, (G.transmission u : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) (two_mul_wienerIndex_eq_sum_dist G)
    simpa [SimpleGraph.transmission_def] using this
  rw [h2]
  exact G.sum_transmission_div_card_le_distanceSpecRadius

/-! ### 2. General-Graph Extremal and Barrier-Reduction Constructions -/

/-- The split graph $S_{n,k} \cong K_k \vee (n - k)K_1$ on `Fin k ⊕ Fin (n - k)`. -/
def splitStarGraph (n k : ℕ) : SimpleGraph (Fin k ⊕ Fin (n - k)) :=
  SimpleGraph.join (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin (n - k)))

/-- Definitional expansion of `splitStarGraph`. -/
theorem splitStarGraph_def (n k : ℕ) :
    splitStarGraph n k =
      SimpleGraph.join (⊤ : SimpleGraph (Fin k)) (⊥ : SimpleGraph (Fin (n - k))) := by rfl

@[simp]
theorem splitStarGraph_adj_inl_inl {n k : ℕ} (a b : Fin k) :
    (splitStarGraph n k).Adj (.inl a) (.inl b) ↔ a ≠ b := by
  simp [splitStarGraph]

@[simp]
theorem splitStarGraph_adj_inl_inr {n k : ℕ} (a : Fin k) (b : Fin (n - k)) :
    (splitStarGraph n k).Adj (.inl a) (.inr b) := by
  simp [splitStarGraph]

@[simp]
theorem splitStarGraph_adj_inr_inl {n k : ℕ} (a : Fin (n - k)) (b : Fin k) :
    (splitStarGraph n k).Adj (.inr a) (.inl b) := by
  simp [splitStarGraph]

@[simp]
theorem not_splitStarGraph_adj_inr_inr {n k : ℕ} (a b : Fin (n - k)) :
    ¬ (splitStarGraph n k).Adj (.inr a) (.inr b) := by
  simp [splitStarGraph]

/-- `splitStarGraph n k` is connected whenever `1 ≤ k` and `k < n`. -/
theorem connected_splitStarGraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (splitStarGraph n k).Connected := by
  have : Nonempty (Fin k ⊕ Fin (n - k)) := ⟨.inl ⟨0, by omega⟩⟩
  refine Connected.mk fun u v ↦ ?_
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have h1 : (splitStarGraph n k).Adj (.inl a) (.inr ⟨0, by omega⟩) := by simp
      have h2 : (splitStarGraph n k).Adj (.inr ⟨0, by omega⟩) (.inl b) := by simp
      exact h1.reachable.trans h2.reachable
    | inr b => exact Adj.reachable (by simp)
  | inr a =>
    cases v with
    | inl b => exact Adj.reachable (by simp)
    | inr b =>
      have h1 : (splitStarGraph n k).Adj (.inr a) (.inl ⟨0, by omega⟩) := by simp
      have h2 : (splitStarGraph n k).Adj (.inl ⟨0, by omega⟩) (.inr b) := by simp
      exact h1.reachable.trans h2.reachable

/-- The three-block join graph $K_s \vee (K_a \cup b K_1)$ on `Fin s ⊕ (Fin a ⊕ Fin b)`, unifying
$G^* \cong K_1 \vee (K_{n-3} \cup 2K_1)$,
$G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$,
and $\widetilde{G} \cong K_s \vee (K_{n - 2s - 1} \cup (s + 1)K_1)$. -/
def splitCliqueSumGraph (s a b : ℕ) : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b)) :=
  SimpleGraph.join (⊤ : SimpleGraph (Fin s))
    ((⊤ : SimpleGraph (Fin a)) ⊕g (⊥ : SimpleGraph (Fin b)))

/-- Definitional expansion of `splitCliqueSumGraph`. -/
theorem splitCliqueSumGraph_def (s a b : ℕ) :
    splitCliqueSumGraph s a b =
      SimpleGraph.join (⊤ : SimpleGraph (Fin s))
        ((⊤ : SimpleGraph (Fin a)) ⊕g (⊥ : SimpleGraph (Fin b))) := by rfl

@[simp]
theorem splitCliqueSumGraph_adj_inl_inl {s a b : ℕ} (i j : Fin s) :
    (splitCliqueSumGraph s a b).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  simp [splitCliqueSumGraph]

@[simp]
theorem splitCliqueSumGraph_adj_inl_inr {s a b : ℕ} (i : Fin s) (x : Fin a ⊕ Fin b) :
    (splitCliqueSumGraph s a b).Adj (.inl i) (.inr x) := by
  simp [splitCliqueSumGraph]

@[simp]
theorem splitCliqueSumGraph_adj_inr_inl {s a b : ℕ} (x : Fin a ⊕ Fin b) (i : Fin s) :
    (splitCliqueSumGraph s a b).Adj (.inr x) (.inl i) := by
  simp [splitCliqueSumGraph]

@[simp]
theorem splitCliqueSumGraph_adj_inr_inl_inr_inl {s a b : ℕ} (i j : Fin a) :
    (splitCliqueSumGraph s a b).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i ≠ j := by
  simp [splitCliqueSumGraph]

@[simp]
theorem not_splitCliqueSumGraph_adj_inr_inl_inr_inr {s a b : ℕ} (i : Fin a) (j : Fin b) :
    ¬ (splitCliqueSumGraph s a b).Adj (.inr (.inl i)) (.inr (.inr j)) := by
  simp [splitCliqueSumGraph]

@[simp]
theorem not_splitCliqueSumGraph_adj_inr_inr_inr_inl {s a b : ℕ} (i : Fin b) (j : Fin a) :
    ¬ (splitCliqueSumGraph s a b).Adj (.inr (.inr i)) (.inr (.inl j)) := by
  simp [splitCliqueSumGraph]

@[simp]
theorem not_splitCliqueSumGraph_adj_inr_inr_inr_inr {s a b : ℕ} (i j : Fin b) :
    ¬ (splitCliqueSumGraph s a b).Adj (.inr (.inr i)) (.inr (.inr j)) := by
  simp [splitCliqueSumGraph]

/-- `splitCliqueSumGraph s a b` is connected whenever `1 ≤ s`. -/
theorem connected_splitCliqueSumGraph {s a b : ℕ} (hs : 1 ≤ s) :
    (splitCliqueSumGraph s a b).Connected := by
  let c : Fin s ⊕ (Fin a ⊕ Fin b) := .inl ⟨0, by omega⟩
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨c⟩
  refine Connected.mk fun u v ↦ ?_
  have hc : ∀ w : Fin s ⊕ (Fin a ⊕ Fin b), (splitCliqueSumGraph s a b).Reachable c w := fun w ↦ by
    cases w with
    | inl i =>
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (by simp [c, Ne.symm hi])
    | inr y => exact Adj.reachable (by simp [c])
  exact (hc u).symm.trans (hc v)

/-- Parameter congruence isomorphism for `splitCliqueSumGraph`. -/
def splitCliqueSumGraphIsoOfEq {s₁ a₁ b₁ s₂ a₂ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    splitCliqueSumGraph s₁ a₁ b₁ ≃g splitCliqueSumGraph s₂ a₂ b₂ where
  toEquiv := Equiv.sumCongr (finCongr hs) (Equiv.sumCongr (finCongr ha) (finCongr hb))
  map_rel_iff' := by
    subst hs; subst ha; subst hb
    intro u v
    simp

/-- The extremal graph $G^* \cong K_1 \vee (K_{n-3} \cup 2K_1)$ of Theorem 1.1
(`main.tex`, Fig. 1). -/
def generalExtremalGraph (n : ℕ) : SimpleGraph (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) :=
  splitCliqueSumGraph 1 (n - 3) 2

/-- Definitional expansion of `generalExtremalGraph`. -/
theorem generalExtremalGraph_def (n : ℕ) :
    generalExtremalGraph n = splitCliqueSumGraph 1 (n - 3) 2 := by rfl

@[simp]
theorem generalExtremalGraph_adj {n : ℕ} (u v : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) :
    (generalExtremalGraph n).Adj u v ↔ (splitCliqueSumGraph 1 (n - 3) 2).Adj u v := by rfl

/-- `generalExtremalGraph n` is connected for all `n`. -/
theorem connected_generalExtremalGraph (n : ℕ) :
    (generalExtremalGraph n).Connected :=
  connected_splitCliqueSumGraph (by omega)

/-- The graph $G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$ in Claim 1 of the proof
of Theorem 1.1 (`main.tex`, line 276). -/
def doubleJoinGraph (n s q : ℕ) :
    SimpleGraph (Fin s ⊕ (Fin (n - s - (q - 1)) ⊕ Fin (q - 1))) :=
  splitCliqueSumGraph s (n - s - (q - 1)) (q - 1)

/-- Definitional expansion of `doubleJoinGraph`. -/
theorem doubleJoinGraph_def (n s q : ℕ) :
    doubleJoinGraph n s q = splitCliqueSumGraph s (n - s - (q - 1)) (q - 1) := by rfl

@[simp]
theorem doubleJoinGraph_adj {n s q : ℕ}
    (u v : Fin s ⊕ (Fin (n - s - (q - 1)) ⊕ Fin (q - 1))) :
    (doubleJoinGraph n s q).Adj u v ↔
      (splitCliqueSumGraph s (n - s - (q - 1)) (q - 1)).Adj u v := by rfl

/-- `doubleJoinGraph n s q` is connected whenever `1 ≤ s`. -/
theorem connected_doubleJoinGraph {n s q : ℕ} (hs : 1 ≤ s) :
    (doubleJoinGraph n s q).Connected :=
  connected_splitCliqueSumGraph hs

/-- The graph $\widetilde{G} \cong K_s \vee (K_{n - 2s - 1} \cup (s + 1)K_1)$ in Claims 2–3 of the
proof of Theorem 1.1 (`main.tex`, line 322). -/
def tildeGraph (n s : ℕ) :
    SimpleGraph (Fin s ⊕ (Fin (n - 2 * s - 1) ⊕ Fin (s + 1))) :=
  splitCliqueSumGraph s (n - 2 * s - 1) (s + 1)

/-- Definitional expansion of `tildeGraph`. -/
theorem tildeGraph_def (n s : ℕ) :
    tildeGraph n s = splitCliqueSumGraph s (n - 2 * s - 1) (s + 1) := by rfl

@[simp]
theorem tildeGraph_adj {n s : ℕ}
    (u v : Fin s ⊕ (Fin (n - 2 * s - 1) ⊕ Fin (s + 1))) :
    (tildeGraph n s).Adj u v ↔
      (splitCliqueSumGraph s (n - 2 * s - 1) (s + 1)).Adj u v := by rfl

/-- `tildeGraph n s` is connected whenever `1 ≤ s`. -/
theorem connected_tildeGraph {n s : ℕ} (hs : 1 ≤ s) :
    (tildeGraph n s).Connected :=
  connected_splitCliqueSumGraph hs

/-- Boundary isomorphism $G''(n, s, s + 2) \simeq_g \widetilde{G}(n, s)$ (`main.tex`, line 326). -/
theorem doubleJoinGraph_iso_tildeGraph (n s : ℕ) :
    Nonempty (doubleJoinGraph n s (s + 2) ≃g tildeGraph n s) :=
  ⟨splitCliqueSumGraphIsoOfEq rfl (by omega) (by omega)⟩

/-- Boundary isomorphism $\widetilde{G}(n, 1) \simeq_g G^*(n)$ (`main.tex`, line 353). -/
theorem tildeGraph_one_iso_generalExtremalGraph (n : ℕ) :
    Nonempty (tildeGraph n 1 ≃g generalExtremalGraph n) :=
  ⟨splitCliqueSumGraphIsoOfEq rfl (by omega) rfl⟩

/-- When $n = 2s + 2$, $\widetilde{G}(n, s) \simeq_g S_{n, n/2 - 1}$ (`main.tex`, line 382). -/
theorem tildeGraph_iso_splitStarGraph_half_sub_one {n s : ℕ} (hn : n = 2 * s + 2) :
    Nonempty (tildeGraph n s ≃g splitStarGraph n (n / 2 - 1)) := by
  subst hn
  have hk : (2 * s + 2) / 2 - 1 = s := by omega
  have hone : 2 * s + 2 - 2 * s - 1 = 1 := by omega
  have hrem : 2 * s + 2 - ((2 * s + 2) / 2 - 1) = 1 + (s + 1) := by omega
  let eR : Fin (2 * s + 2 - 2 * s - 1) ⊕ Fin (s + 1) ≃
      Fin (2 * s + 2 - ((2 * s + 2) / 2 - 1)) :=
    (Equiv.sumCongr (finCongr hone) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr hrem.symm))
  let φ : (Fin s ⊕ (Fin (2 * s + 2 - 2 * s - 1) ⊕ Fin (s + 1))) ≃
      (Fin ((2 * s + 2) / 2 - 1) ⊕ Fin (2 * s + 2 - ((2 * s + 2) / 2 - 1))) :=
    Equiv.sumCongr (finCongr hk.symm) eR
  refine ⟨{
    toEquiv := φ
    map_rel_iff' := by
      intro u v
      rcases u with i | (a | b)
      · rcases v with j | (c | d)
        · simp [φ, Fin.ext_iff]
        · simp [φ]
        · simp [φ]
      · rcases v with j | (c | d)
        · simp [φ]
        · have hac : a = c := Fin.ext (by omega)
          subst hac
          simp [φ]
        · simp [φ]
      · rcases v with j | (c | d)
        · simp [φ]
        · simp [φ]
        · simp [φ]
  }⟩

/-- For $n = 4$, $S_{4,1} \simeq_g G^*(4)$ (`main.tex`, line 400). -/
theorem splitStarGraph_four_one_iso_generalExtremalGraph_four :
    Nonempty (splitStarGraph 4 1 ≃g generalExtremalGraph 4) := by
  let toF : Fin 1 ⊕ Fin (4 - 1) → Fin 1 ⊕ (Fin (4 - 3) ⊕ Fin 2) := fun u ↦ match u with
    | .inl 0 => .inl 0
    | .inr ⟨0, _⟩ => .inr (.inl 0)
    | .inr ⟨1, _⟩ => .inr (.inr 0)
    | .inr ⟨2, _⟩ => .inr (.inr 1)
  let invF : Fin 1 ⊕ (Fin (4 - 3) ⊕ Fin 2) → Fin 1 ⊕ Fin (4 - 1) := fun v ↦ match v with
    | .inl 0 => .inl 0
    | .inr (.inl 0) => .inr ⟨0, by decide⟩
    | .inr (.inr 0) => .inr ⟨1, by decide⟩
    | .inr (.inr 1) => .inr ⟨2, by decide⟩
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun u ↦ by
      rcases u with i | j
      · fin_cases i; rfl
      · fin_cases j <;> rfl
    right_inv := fun v ↦ by
      rcases v with i | (j | k)
      · fin_cases i; rfl
      · fin_cases j; rfl
      · fin_cases k <;> rfl
    map_rel_iff' := by
      intro a b
      rcases a with i | j <;> rcases b with i' | j'
      · fin_cases i; fin_cases i'
        simp [toF, generalExtremalGraph, splitCliqueSumGraph, splitStarGraph]
      · fin_cases i; fin_cases j' <;>
          simp [toF, generalExtremalGraph, splitCliqueSumGraph, splitStarGraph]
      · fin_cases j <;> fin_cases i' <;>
          simp [toF, generalExtremalGraph, splitCliqueSumGraph, splitStarGraph]
      · fin_cases j <;> fin_cases j' <;>
          simp [toF, generalExtremalGraph, splitCliqueSumGraph, splitStarGraph]
  }⟩

/-! ### 3. Balanced Bipartite Extremal and Hall-Defect Constructions -/

/-- The bipartite graph $B_{s,p} \cong K_{n,n} - e(S, Y \setminus N(S))$ on
`(Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))` (`main.tex`, Fig. 4, line 497). -/
def bipartiteDefectGraph (n s p : ℕ) :
    SimpleGraph ((Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) where
  Adj u v := match u, v with
    | .inl (.inl _), .inr (.inl _) => True
    | .inl (.inr _), .inr _ => True
    | .inr (.inl _), .inl (.inl _) => True
    | .inr _, .inl (.inr _) => True
    | _, _ => False
  symm := ⟨fun u v ↦ by
    rcases u with (a | a) | (a | a) <;> rcases v with (b | b) | (b | b) <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with (a | a) | (a | a) <;> simp⟩

@[simp]
theorem bipartiteDefectGraph_adj {n s p : ℕ}
    (u v : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) :
    (bipartiteDefectGraph n s p).Adj u v ↔
      match u, v with
      | .inl (.inl _), .inr (.inl _) => True
      | .inl (.inr _), .inr _ => True
      | .inr (.inl _), .inl (.inl _) => True
      | .inr _, .inl (.inr _) => True
      | _, _ => False := by
  rcases u with (a | a) | (a | a) <;> rcases v with (b | b) | (b | b) <;> rfl

/-- Parameter congruence isomorphism for `bipartiteDefectGraph`. -/
def bipartiteDefectGraphIsoOfEq {n s₁ p₁ s₂ p₂ : ℕ} (hs : s₁ = s₂) (hp : p₁ = p₂) :
    bipartiteDefectGraph n s₁ p₁ ≃g bipartiteDefectGraph n s₂ p₂ where
  toEquiv := Equiv.sumCongr
    (Equiv.sumCongr (finCongr hs) (finCongr (by omega)))
    (Equiv.sumCongr (finCongr hp) (finCongr (by omega)))
  map_rel_iff' := by
    subst hs; subst hp
    intro u v
    simp

/-- `bipartiteDefectGraph n s p` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteDefectGraph (n s p : ℕ) :
    (bipartiteDefectGraph n s p).IsBipartiteWith
      (Set.range (Sum.inl : Fin s ⊕ Fin (n - s) → _))
      (Set.range (Sum.inr : Fin p ⊕ Fin (n - p) → _)) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inl_ne_inr hy.symm
  mem_of_adj u v hadj := by
    rcases u with x | y <;> rcases v with x' | y'
    · cases x <;> cases x' <;> simp at hadj
    · exact Or.inl ⟨⟨x, rfl⟩, ⟨y', rfl⟩⟩
    · exact Or.inr ⟨⟨y, rfl⟩, ⟨x', rfl⟩⟩
    · cases y <;> cases y' <;> simp at hadj

/-- `bipartiteDefectGraph n s p` is a balanced bipartite graph whenever `s ≤ n` and `p ≤ n`. -/
theorem isBalancedBipartite_bipartiteDefectGraph {n s p : ℕ} (hsn : s ≤ n) (hpn : p ≤ n) :
    IsBalancedBipartite (bipartiteDefectGraph n s p) := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, isBipartiteWith_bipartiteDefectGraph n s p, ?_, ?_⟩
  · ext u; rcases u with x | y <;> simp
  · rw [Set.ncard_range_of_injective Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

/-- `bipartiteDefectGraph n s p` is connected whenever `1 ≤ p` and `s < n`. -/
theorem connected_bipartiteDefectGraph {n s p : ℕ} (hp : 1 ≤ p) (hsn : s < n) :
    (bipartiteDefectGraph n s p).Connected := by
  let p₀ : Fin p := ⟨0, by omega⟩
  let x₀ : Fin (n - s) := ⟨0, by omega⟩
  let base : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) := .inr (.inl p₀)
  have : Nonempty ((Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) := ⟨base⟩
  have hreach : ∀ u, (bipartiteDefectGraph n s p).Reachable base u := fun u ↦ by
    rcases u with (a | b) | y
    · exact Adj.reachable (by simp [base])
    · exact Adj.reachable (by simp [base])
    · have h1 : (bipartiteDefectGraph n s p).Adj base (.inl (.inr x₀)) := by simp [base]
      have h2 : (bipartiteDefectGraph n s p).Adj (.inl (.inr x₀)) (.inr y) := by simp
      exact h1.reachable.trans h2.reachable
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

/-- The extremal balanced bipartite graph $B_{n-1,n-2}$ of Theorem 1.2 (`main.tex`, Fig. 2). -/
def bipartiteExtremalGraph (n : ℕ) :
    SimpleGraph ((Fin (n - 1) ⊕ Fin (n - (n - 1))) ⊕ (Fin (n - 2) ⊕ Fin (n - (n - 2)))) :=
  bipartiteDefectGraph n (n - 1) (n - 2)

/-- Definitional expansion of `bipartiteExtremalGraph`. -/
theorem bipartiteExtremalGraph_def (n : ℕ) :
    bipartiteExtremalGraph n = bipartiteDefectGraph n (n - 1) (n - 2) := by rfl

@[simp]
theorem bipartiteExtremalGraph_adj {n : ℕ}
    (u v : (Fin (n - 1) ⊕ Fin (n - (n - 1))) ⊕ (Fin (n - 2) ⊕ Fin (n - (n - 2)))) :
    (bipartiteExtremalGraph n).Adj u v ↔
      (bipartiteDefectGraph n (n - 1) (n - 2)).Adj u v := by rfl

/-- `bipartiteExtremalGraph n` is balanced bipartite for all `n`. -/
theorem isBalancedBipartite_bipartiteExtremalGraph (n : ℕ) :
    IsBalancedBipartite (bipartiteExtremalGraph n) :=
  isBalancedBipartite_bipartiteDefectGraph (by omega) (by omega)

/-- `bipartiteExtremalGraph n` is connected for `3 ≤ n`. -/
theorem connected_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    (bipartiteExtremalGraph n).Connected :=
  connected_bipartiteDefectGraph (by omega) (by omega)

/-- For every $n \ge 3$, $B_{2,1} \simeq_g B_{n-1,n-2}$ by exchanging the two bipartition
classes. -/
theorem bipartiteDefectGraph_two_one_iso_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (bipartiteDefectGraph n 2 1 ≃g bipartiteExtremalGraph n) := by
  let eL : Fin 1 ⊕ Fin (n - 1) ≃ Fin (n - 1) ⊕ Fin (n - (n - 1)) :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)))
  let eR : Fin 2 ⊕ Fin (n - 2) ≃ Fin (n - 2) ⊕ Fin (n - (n - 2)) :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (finCongr (by omega)))
  let φ : ((Fin 2 ⊕ Fin (n - 2)) ⊕ (Fin 1 ⊕ Fin (n - 1))) ≃
      ((Fin (n - 1) ⊕ Fin (n - (n - 1))) ⊕ (Fin (n - 2) ⊕ Fin (n - (n - 2)))) :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr eL eR)
  refine ⟨{
    toEquiv := φ
    map_rel_iff' := by
      intro u v
      rcases u with (a | b) | (c | d) <;> rcases v with (a' | b') | (c' | d') <;>
        simp [φ, eL, eR]
  }⟩

end Papers.arxiv_2101_04324
