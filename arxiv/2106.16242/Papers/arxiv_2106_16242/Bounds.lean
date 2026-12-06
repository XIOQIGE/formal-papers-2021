module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Armbruster, Jieqi Di,
   Nicholas Hanson, Nathan Shank, "On proportional network connectivity", arXiv:2106.16242 (v2),
   https://arxiv.org/abs/2106.16242. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraphBounds
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2106_16242.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2106_16242.GeneralClasses
import Papers.arxiv_2106_16242.MaxExtremal
import Papers.arxiv_2106_16242.MinExtremal

/-!
# Extremal Bounds, Component Conjecture, and Half-Proportion Upper Bounds

Formalizes Section 4.3.3 of Ashley Armbruster, Jieqi Di, Nicholas Hanson, and Nathan Shank,
*On proportional network connectivity* (`arXiv:2106.16242v2`), covering:

1. The path-graph lower bound for `coeMax` (with its edge-count domain condition `n - 1 ≤ m`).
2. `ComponentConjecture` (the balanced $k$-partition component conjecture for $r = 1 / k$) and its
   equivalence for $k = 2$ with equal-size vertex bipartitions.
3. The bipartite subgraph bounds of Edwards (1973) and Erdős–Gyárfás–Kohayakawa (1997) applied to
   $G(n, m)$ via `SimpleGraph.maxCutSize` and `SimpleGraph.minBipartiteSubgraphSize`.
4. An unconditional proof of the conjectured half-proportion upper bound
   `coeMax (1 / 2) n m ≤ m / 2 + 7 * n / 12` for even `n` (via balanced-bisection averaging,
   which establishes the stronger bound `coeMax (1 / 2) n m ≤ m / 2 + n / 4`), together with
   counterexamples documenting the heuristic discrepancies in the paper's proof outline.

## Main declarations

- **Path-graph lower bound**:
  `Papers.arxiv_2106_16242.exists_supergraph_card_eq`,
  `Papers.arxiv_2106_16242.coeMax_ge_coe_pathGraph`,
  `Papers.arxiv_2106_16242.coeMax_ge_coe_pathGraph_counterexample`.
- **Component-partition conjecture**:
  `Papers.arxiv_2106_16242.ComponentConjecture`,
  `Papers.arxiv_2106_16242.componentConjecture_def`,
  `Papers.arxiv_2106_16242.componentConjecture_iff`,
  `Papers.arxiv_2106_16242.componentConjecture_two_iff`,
  `Papers.arxiv_2106_16242.StrictComponentConjecture`,
  `Papers.arxiv_2106_16242.strictComponentConjecture_def`,
  `Papers.arxiv_2106_16242.strictComponentConjecture_iff`,
  `Papers.arxiv_2106_16242.not_strictComponentConjecture_four_zero`.
- **Bipartite subgraph function bounds**:
  `Papers.arxiv_2106_16242.bipartiteFunction_bounds`.
- **Half-proportion upper bound and outline counterexamples**:
  `Papers.arxiv_2106_16242.coe_half_mul_le_of_even`,
  `Papers.arxiv_2106_16242.two_mul_coe_half_le_of_even`,
  `Papers.arxiv_2106_16242.coeMax_half_le_quarter`,
  `Papers.arxiv_2106_16242.coeMax_half_le_seven_twelfths`,
  `Papers.arxiv_2106_16242.coe_half_gt_quarter_sq_sub_maxCutSize_compl`,
  `Papers.arxiv_2106_16242.completeGraph_four_exceeds_one_twelfth`.

## Source correspondence

- `NetworkConnectivity.tex` (`arXiv:2106.16242v2`),
  Section 4.3.3 (lines 544–662).

## Formalization Notes

- On line 546, the lower bound
  $CO_e^{r^+}(G(n, m)) \ge \lfloor (n - 1) / \lfloor rn \rfloor \rfloor$
  omits the domain requirement $n - 1 \le m$ needed for $P_n$ to embed in some graph in
  $G(n, m)$; `coeMax_ge_coe_pathGraph_counterexample` refutes the unconstrained lower bound at
  $n = 4, m = 0, r = 1 / 2$, and `coeMax_ge_coe_pathGraph` proves it under $n - 1 \le m$.
- In Conjecture 4.12 (lines 550–554), the literal connected-component
  reading fails when $m$ is too small (witnessed by `not_strictComponentConjecture_four_zero` at
  $n = 4, m = 0, k = 2$), whereas the balanced-partition reading from line 554 (`n = 2` for
  $k = 2$) yields `ComponentConjecture` and `componentConjecture_two_iff`.
- In the heuristic proof outline (lines 588–607) for the $r = 1 / 2$ upper bound, line 601 asserts
  $CO_e^{1/2}(G) \le n^2 / 4 - b(\overline{G})$ and line 604 simplifies
  $n^2 / 4 - (\overline{m} + n / 3) / 2$ to $m / 2 + 7n / 12$ (instead of $m / 2 + n / 12$).
  `coe_half_gt_quarter_sq_sub_maxCutSize_compl` refutes line 601 on $K_2 \sqcup K_4$ ($n = 6$),
  `completeGraph_four_exceeds_one_twelfth` shows $K_4$ exceeds $m / 2 + n / 12$, while
  `coeMax_half_le_quarter` and `coeMax_half_le_seven_twelfths` unconditionally prove the stated
  conjecture via balanced-bisection averaging.
-/

public section

namespace Papers.arxiv_2106_16242

open SimpleGraph

/-! ### 1. Path-Graph Lower Bound for `coeMax` -/

/-- Any graph `G₀` on `Fin n` with at most `m ≤ Nat.choose n 2` edges embeds as a spanning
subgraph of some graph in `GraphClass n m`. -/
theorem exists_supergraph_card_eq {n m : ℕ} (G₀ : SimpleGraph (Fin n)) [Fintype G₀.edgeSet]
    (hG₀ : G₀.edgeFinset.card ≤ m) (hm : m ≤ Nat.choose n 2) :
    ∃ G : SimpleGraph (Fin n), G₀ ≤ G ∧ G ∈ GraphClass n m := by
  classical
  have hstep : ∀ d : ℕ, ∀ (H : SimpleGraph (Fin n)) [Fintype H.edgeSet],
      H.edgeFinset.card + d ≤ Nat.choose n 2 →
      ∃ G : SimpleGraph (Fin n), H ≤ G ∧ G ∈ GraphClass n (H.edgeFinset.card + d) := by
    intro d
    induction d with
    | zero =>
      intro H _ _
      refine ⟨H, le_rfl, ?_⟩
      rw [mem_graphClass_iff, add_zero]
    | succ d ih =>
      intro H _ hle
      obtain ⟨G₁, hHG₁, hG₁⟩ := ih H (by omega)
      obtain ⟨G₂, _, hG₂, _, hdel⟩ := exists_supergraph_add_edge G₁ hG₁ (by omega)
      have hG₁₂ : G₁ ≤ G₂ := hdel ▸ SimpleGraph.deleteEdges_le _
      refine ⟨G₂, hHG₁.trans hG₁₂, ?_⟩
      simpa [Nat.add_assoc] using hG₂
  obtain ⟨d, hd⟩ : ∃ d, m = G₀.edgeFinset.card + d := ⟨m - G₀.edgeFinset.card, by omega⟩
  rw [hd]
  exact hstep d G₀ (by omega)

/-- Path-graph lower bound for `coeMax`: for `0 < n`, `0 < r`,
`1 ≤ Nat.floor (r * n)`, and `n - 1 ≤ m ≤ Nat.choose n 2`,
`(n - 1) / Nat.floor (r * n) ≤ coeMax r n m`. -/
theorem coeMax_ge_coe_pathGraph {n m : ℕ} {r : ℝ} (hn : 0 < n) (hr0 : 0 < r)
    (hk : 1 ≤ Nat.floor (r * n)) (hm1 : n - 1 ≤ m) (hm2 : m ≤ Nat.choose n 2) :
    (n - 1) / Nat.floor (r * n) ≤ coeMax r n m := by
  classical
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr hn.ne'
  have hedge : (pathGraph n).edgeFinset.card = n - 1 := by
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨G, hle, hG⟩ := exists_supergraph_card_eq (pathGraph n) (by omega) hm2
  have hr1 : 1 ≤ r * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.one_le_floor_iff _).mp hk
  calc (n - 1) / Nat.floor (r * n)
      = coe r (pathGraph n) := (coe_pathGraph hn hr0 hk).symm
    _ ≤ coe r G := coe_mono_graph r hr1 hle
    _ ≤ coeMax r n m := le_coeMax hG

/-- Counterexample showing `n - 1 ≤ m` is necessary in `coeMax_ge_coe_pathGraph`: at
`n = 4, m = 0, r = 1 / 2`, `coeMax (1 / 2 : ℝ) 4 0 = 0 < 1 = (4 - 1) / ⌊(1 / 2) * 4⌋₊`. -/
theorem coeMax_ge_coe_pathGraph_counterexample :
    coeMax (1 / 2 : ℝ) 4 0 = 0 ∧
      (4 - 1) / Nat.floor ((1 / 2 : ℝ) * 4) = 1 := by
  have hk : Nat.floor ((1 / 2 : ℝ) * ((4 : ℕ) : ℝ)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hk' : Nat.floor ((1 / 2 : ℝ) * 4) = 2 := hk
  refine ⟨?_, ?_⟩
  · exact coeMax_eq_zero_of_lt_floor (by norm_num) (by rw [hk]; omega) (by rw [hk]; omega)
  · rw [hk']

/-! ### 2. Component-Partition Conjecture (Conjecture 4.12) -/

/-- Balanced $k$-partition formulation of the component-partition conjecture: there exists an
extremal graph `G ∈ GraphClass n m` and a minimum edge disconnecting set `E'` at proportion `1 / k`
whose surviving edges respect a balanced `k`-partition of `Fin n` into parts of size `n / k`. -/
@[expose] def ComponentConjecture (k n m : ℕ) : Prop :=
  ∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
    IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
      E'.card = coe (1 / (k : ℝ)) G ∧
      coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
      ∃ f : Fin n → Fin k,
        (∀ i : Fin k, (Finset.univ.filter fun v ↦ f v = i).card = n / k) ∧
        ∀ u v : Fin n, (G.deleteEdges (E' : Set (Sym2 (Fin n)))).Adj u v → f u = f v

/-- Definitional expansion of `ComponentConjecture`. -/
lemma componentConjecture_def (k n m : ℕ) :
    ComponentConjecture k n m =
      (∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
        IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
          E'.card = coe (1 / (k : ℝ)) G ∧
          coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
          ∃ f : Fin n → Fin k,
            (∀ i : Fin k, (Finset.univ.filter fun v ↦ f v = i).card = n / k) ∧
            ∀ u v : Fin n, (G.deleteEdges (E' : Set (Sym2 (Fin n)))).Adj u v → f u = f v) :=
  rfl

/-- Logical characterization of `ComponentConjecture`. -/
@[simp, grind =]
theorem componentConjecture_iff (k n m : ℕ) :
    ComponentConjecture k n m ↔
      ∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
        IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
          E'.card = coe (1 / (k : ℝ)) G ∧
          coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
          ∃ f : Fin n → Fin k,
            (∀ i : Fin k, (Finset.univ.filter fun v ↦ f v = i).card = n / k) ∧
            ∀ u v : Fin n, (G.deleteEdges (E' : Set (Sym2 (Fin n)))).Adj u v → f u = f v :=
  Iff.rfl

private noncomputable def cutEdgesFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Finset (Sym2 V) :=
  (G.interedges A B).image (fun p ↦ s(p.1, p.2))

private lemma card_cutEdgesFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    (cutEdgesFinset G A B).card = G.cutEdgeCount A B := by
  rw [cutEdgesFinset, cutEdgeCount_def, Finset.card_image_of_injOn]
  intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, interedges_def, Finset.mem_filter, Finset.mem_product] at h₁ h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h12, _⟩
  · rfl
  · exact (Finset.disjoint_left.mp hdisj h₁.1.1 (h12 ▸ h₂.1.2)).elim

private lemma cutEdgesFinset_isEdgeDisconnectingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hbip : IsBipartition A B)
    {r : ℝ} (hA : (A.card : ℝ) ≤ r * Fintype.card V)
    (hB : (B.card : ℝ) ≤ r * Fintype.card V) :
    IsEdgeDisconnectingSet r G (cutEdgesFinset G A B) := by
  rw [isEdgeDisconnectingSet_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    rw [Finset.mem_coe, cutEdgesFinset, Finset.mem_image] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    rw [interedges_def, Finset.mem_filter] at hab
    exact hab.2
  · let H := G.deleteEdges (cutEdgesFinset G A B : Set (Sym2 V))
    have hsep : ∀ u v : V, H.Adj u v → (u ∈ A ↔ v ∈ A) := by
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at huv
      constructor
      · intro hu
        by_contra hv
        have hvB : v ∈ B := (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ v)).resolve_left hv
        have hmem : s(u, v) ∈ cutEdgesFinset G A B := by
          rw [cutEdgesFinset, Finset.mem_image]
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvB⟩, huv.1⟩, rfl⟩
        exact huv.2 hmem
      · intro hv
        by_contra hu
        have huB : u ∈ B := (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ u)).resolve_left hu
        have hmem : s(u, v) ∈ cutEdgesFinset G A B := by
          rw [cutEdgesFinset, Finset.mem_image]
          refine ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, huB⟩, huv.1.symm⟩, Sym2.eq_swap⟩
        exact huv.2 hmem
    have hreach : ∀ u v : V, H.Reachable u v → (u ∈ A ↔ v ∈ A) := by
      rintro u v ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hsep _ _ h).trans ih
    rw [hasComponentOrderBound_iff]
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    by_cases hxA : x ∈ A
    · have hsub : (H.connectedComponentMk x).supp ⊆ (A : Set V) := fun w hw ↦ by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
        exact (hreach w x (SimpleGraph.ConnectedComponent.exact hw)).mpr hxA
      have hle : Nat.card (H.connectedComponentMk x).supp ≤ A.card := by
        calc Nat.card (H.connectedComponentMk x).supp
            ≤ Nat.card (A : Set V) := Nat.card_mono (Set.toFinite _) hsub
          _ = A.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact (Nat.cast_le.mpr hle).trans hA
    · have hxB : x ∈ B := (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ x)).resolve_left hxA
      have hsub : (H.connectedComponentMk x).supp ⊆ (B : Set V) := fun w hw ↦ by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
        have hwA : w ∉ A :=
          fun hwA ↦ hxA ((hreach w x (SimpleGraph.ConnectedComponent.exact hw)).mp hwA)
        exact (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ w)).resolve_left hwA
      have hle : Nat.card (H.connectedComponentMk x).supp ≤ B.card := by
        calc Nat.card (H.connectedComponentMk x).supp
            ≤ Nat.card (B : Set V) := Nat.card_mono (Set.toFinite _) hsub
          _ = B.card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact (Nat.cast_le.mpr hle).trans hB

/-- Characterization of `ComponentConjecture 2 n m`: for even `n`, it is equivalent to the
existence of `G ∈ GraphClass n m` achieving `coe (1 / 2) G = coeMax (1 / 2) n m` and an
equal-sized bipartition `(A, B)` of `Fin n` whose cut has size `coe (1 / 2) G`. -/
theorem componentConjecture_two_iff {n m : ℕ} (hn : Even n) :
    ComponentConjecture 2 n m ↔
      ∃ G ∈ GraphClass n m, coe (1 / (2 : ℝ)) G = coeMax (1 / (2 : ℝ)) n m ∧
        ∃ A B : Finset (Fin n), IsBipartition A B ∧ A.card = n / 2 ∧ B.card = n / 2 ∧
          let _ := Classical.decRel G.Adj
          G.cutEdgeCount A B = coe (1 / (2 : ℝ)) G := by
  classical
  obtain ⟨t, rfl⟩ := hn
  have hn_div : (t + t) / 2 = t := by omega
  constructor
  · rintro ⟨G, hG, E', hE', hE'card, hmax, f, hf_card, hf_adj⟩
    let A : Finset (Fin (t + t)) := Finset.univ.filter fun v ↦ f v = 0
    let B : Finset (Fin (t + t)) := Finset.univ.filter fun v ↦ f v = 1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      simp only [A, B, Finset.mem_filter] at hvA hvB
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases f v with ⟨val, hval⟩
      have h01 : val = 0 ∨ val = 1 := by omega
      rcases h01 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hbip : IsBipartition A B := ⟨hdisj, hunion⟩
    have hAcard : A.card = (t + t) / 2 := hf_card 0
    have hBcard : B.card = (t + t) / 2 := hf_card 1
    have hsub_cut : cutEdgesFinset G A B ⊆ E' := by
      intro e he
      rw [cutEdgesFinset, Finset.mem_image] at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      rw [interedges_def, Finset.mem_filter, Finset.mem_product] at hab
      by_contra hnotE'
      have hadj : (G.deleteEdges (E' : Set (Sym2 (Fin (t + t))))).Adj a b := by
        rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
        exact ⟨hab.2, hnotE'⟩
      have hfeq := hf_adj a b hadj
      have ha : f a = 0 := (Finset.mem_filter.mp hab.1.1).2
      have hb : f b = 1 := (Finset.mem_filter.mp hab.1.2).2
      exact absurd (ha.symm.trans (hfeq.trans hb)) (by decide)
    have hcut_le : G.cutEdgeCount A B ≤ coe (1 / (2 : ℝ)) G := by
      have hE'card' : E'.card = coe (1 / (2 : ℝ)) G := by simpa using hE'card
      rw [← card_cutEdgesFinset G hdisj, ← hE'card']
      exact Finset.card_le_card hsub_cut
    have hle_cut : coe (1 / (2 : ℝ)) G ≤ G.cutEdgeCount A B := by
      rw [← card_cutEdgesFinset G hdisj]
      refine coe_le_card (cutEdgesFinset_isEdgeDisconnectingSet G hbip ?_ ?_)
      · rw [Fintype.card_fin, hAcard, hn_div]
        push_cast
        linarith
      · rw [Fintype.card_fin, hBcard, hn_div]
        push_cast
        linarith
    refine ⟨G, hG, by simpa using hmax, A, B, hbip, hAcard, hBcard, ?_⟩
    dsimp only
    have heq := le_antisymm hcut_le hle_cut
    simpa using heq
  · rintro ⟨G, hG, hmax, A, B, hbip, hAcard, hBcard, hcut⟩
    dsimp only at hcut
    let E' := cutEdgesFinset G A B
    have hE' : IsEdgeDisconnectingSet (1 / ((2 : ℕ) : ℝ)) G E' := by
      refine cutEdgesFinset_isEdgeDisconnectingSet G hbip ?_ ?_
      · rw [Fintype.card_fin, hAcard, hn_div]
        push_cast
        linarith
      · rw [Fintype.card_fin, hBcard, hn_div]
        push_cast
        linarith
    have hE'card : E'.card = coe (1 / ((2 : ℕ) : ℝ)) G := by
      have h1 : E'.card = G.cutEdgeCount A B := card_cutEdgesFinset G hbip.1
      simpa [h1] using hcut
    let f : Fin (t + t) → Fin 2 := fun v ↦ if v ∈ A then 0 else 1
    have hf0 : (Finset.univ.filter fun v ↦ f v = 0) = A := by
      ext v
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hv <;> simp [hv]
    have hf1 : (Finset.univ.filter fun v ↦ f v = 1) = B := by
      ext v
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hv
      · simp only [zero_ne_one, false_iff]
        exact fun hB ↦ Finset.disjoint_left.mp hbip.1 hv hB
      · simp only [true_iff]
        exact (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ v)).resolve_left hv
    refine ⟨G, hG, E', hE', hE'card, by simpa using hmax, f, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [hf0] using hAcard
      · simpa [hf1] using hBcard
    · intro u v huv
      rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at huv
      dsimp only [f]
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp [hu, hv]
      · exfalso
        have hvB : v ∈ B := (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ v)).resolve_left hv
        exact huv.2 (Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvB⟩, huv.1⟩, rfl⟩)
      · exfalso
        have huB : u ∈ B := (Finset.mem_union.mp (hbip.2 ▸ Finset.mem_univ u)).resolve_left hu
        exact huv.2 (Finset.mem_image.mpr ⟨(v, u),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, huB⟩, huv.1.symm⟩, Sym2.eq_swap⟩)
      · simp [hu, hv]

/-- Strict literal connected-component reading of the component-partition conjecture requiring
every connected component of the optimal failure state to have order exactly `n / k`. -/
@[expose] def StrictComponentConjecture (k n m : ℕ) : Prop :=
  ∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
    IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
      E'.card = coe (1 / (k : ℝ)) G ∧
      coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
      ∀ C : (G.deleteEdges (E' : Set (Sym2 (Fin n)))).ConnectedComponent,
        Nat.card C.supp = n / k

/-- Definitional expansion of `StrictComponentConjecture`. -/
lemma strictComponentConjecture_def (k n m : ℕ) :
    StrictComponentConjecture k n m =
      (∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
        IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
          E'.card = coe (1 / (k : ℝ)) G ∧
          coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
          ∀ C : (G.deleteEdges (E' : Set (Sym2 (Fin n)))).ConnectedComponent,
            Nat.card C.supp = n / k) :=
  rfl

/-- Logical characterization of `StrictComponentConjecture`. -/
@[simp, grind =]
theorem strictComponentConjecture_iff (k n m : ℕ) :
    StrictComponentConjecture k n m ↔
      ∃ G ∈ GraphClass n m, ∃ E' : Finset (Sym2 (Fin n)),
        IsEdgeDisconnectingSet (1 / (k : ℝ)) G E' ∧
          E'.card = coe (1 / (k : ℝ)) G ∧
          coe (1 / (k : ℝ)) G = coeMax (1 / (k : ℝ)) n m ∧
          ∀ C : (G.deleteEdges (E' : Set (Sym2 (Fin n)))).ConnectedComponent,
            Nat.card C.supp = n / k :=
  Iff.rfl

/-- Counterexample showing `StrictComponentConjecture` fails when `m` is too small (`n = 4, m = 0,
k = 2`), since every graph in `GraphClass 4 0` is edgeless and has only singleton components. -/
theorem not_strictComponentConjecture_four_zero : ¬StrictComponentConjecture 2 4 0 := by
  classical
  rintro ⟨G, hG, E', _, _, _, hcomp⟩
  rw [mem_graphClass_iff] at hG
  have hGbot : G = ⊥ := SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hG)
  have hdel : G.deleteEdges (E' : Set (Sym2 (Fin 4))) = ⊥ := by
    rw [hGbot]
    ext u v
    simp [SimpleGraph.deleteEdges_adj]
  let C := (G.deleteEdges (E' : Set (Sym2 (Fin 4)))).connectedComponentMk (0 : Fin 4)
  have hC := hcomp C
  have hsupp : C.supp = {(0 : Fin 4)} := by
    ext x
    simp only [C, SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    rw [hdel]
    simp [SimpleGraph.ConnectedComponent.eq]
  change C.supp.ncard = 4 / 2 at hC
  rw [hsupp, Set.ncard_singleton] at hC
  omega

/-! ### 3. Bipartite Subgraph Function Bounds (Theorem 4.14) -/

/-- The bipartite subgraph bounds of Edwards (1973) and Erdős–Gyárfás–Kohayakawa (1997)
for `GraphClass n m`, instantiated from
`PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraphBounds`. -/
theorem bipartiteFunction_bounds (n m : ℕ) :
    (m ≤ Nat.choose n 2 →
      Nat.ceil ((m : ℝ) / 2 + (Real.sqrt (8 * (m : ℝ) + 1) - 1) / 8) ≤
        minBipartiteSubgraphSize n m) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G ∈ GraphClass n m → (∀ v : Fin n, 0 < G.degree v) →
      ((m : ℝ) + (n : ℝ) / 3) / 2 ≤ G.maxCutSize) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G ∈ GraphClass n m → G.Connected →
      ((m : ℝ) + ((n : ℝ) - 1) / 2) / 2 ≤ G.maxCutSize) := by
  refine ⟨fun hm ↦ edwards_minBipartiteSubgraphSize hm, ?_, ?_⟩
  · intro G _ hG hdeg
    rw [mem_graphClass_iff] at hG
    simpa [hG, Fintype.card_fin] using egk_no_isolated_maxCutSize_real G hdeg
  · intro G _ hG hconn
    rw [mem_graphClass_iff] at hG
    simpa [hG, Fintype.card_fin] using egk_connected_maxCutSize_real G hconn

/-! ### 4. Half-Proportion Upper Bound and Proof-Outline Counterexamples -/

private lemma card_filter_powersetCard_mem_notMem_univ {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (q : ℕ) (hq : 1 ≤ q) :
    (((Finset.univ : Finset V).powersetCard q).filter fun X ↦ u ∈ X ∧ v ∉ X).card =
      Nat.choose (Fintype.card V - 2) (q - 1) := by
  have hfilt : ((Finset.univ : Finset V).powersetCard q).filter (fun X ↦ u ∈ X ∧ v ∉ X) =
      (((Finset.univ : Finset V).erase v).powersetCard q).filter ({u} ⊆ ·) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff,
      Finset.subset_erase]
    tauto
  rw [hfilt, Finset.card_filter_powersetCard_subset {u} ((Finset.univ : Finset V).erase v) q
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩))
    (by simpa using hq), Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    Finset.card_singleton, Nat.sub_sub]

private lemma sum_powersetCard_cutEdgeCount_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 1 ≤ q) :
    ∑ X ∈ (Finset.univ : Finset V).powersetCard q, G.cutEdgeCount X Xᶜ =
      2 * Nat.choose (Fintype.card V - 2) (q - 1) * G.edgeFinset.card := by
  let P := (Finset.univ : Finset V).powersetCard q
  let crosses (X : Finset V) (e : Sym2 V) : Prop :=
    ∃ u ∈ X, ∃ v ∈ Xᶜ, e = s(u, v)
  have hcut_eq : ∀ X : Finset V,
      G.cutEdgeCount X Xᶜ = (G.edgeFinset.filter (crosses X)).card := by
    intro X
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [interedges_def, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp.2, u, hp.1.1, v, hp.1.2, rfl⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      rw [interedges_def, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h12, _⟩
      · rfl
      · exact (Finset.mem_compl.mp hp₂.1.2 (h12 ▸ hp₁.1.1)).elim
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      obtain ⟨u, hu, v, hv, rfl⟩ := he.2
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, he.1⟩, rfl⟩
  have hswap : ∑ X ∈ P, G.cutEdgeCount X Xᶜ =
      ∑ e ∈ G.edgeFinset, (P.filter fun X ↦ crosses X e).card := by
    have h1 : ∑ X ∈ P, G.cutEdgeCount X Xᶜ =
        ∑ X ∈ P, ∑ e ∈ G.edgeFinset, if crosses X e then 1 else 0 := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [hcut_eq X, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_filter]
  rw [hswap]
  have hterm : ∀ e ∈ G.edgeFinset,
      (P.filter fun X ↦ crosses X e).card = 2 * Nat.choose (Fintype.card V - 2) (q - 1) := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he
    have hunion : (P.filter fun X ↦ crosses X s(a, b)) =
        (P.filter fun X ↦ a ∈ X ∧ b ∉ X) ∪ (P.filter fun X ↦ b ∈ X ∧ a ∉ X) := by
      ext X
      simp only [Finset.mem_union, Finset.mem_filter, crosses, Finset.mem_compl, Sym2.eq_iff]
      constructor
      · rintro ⟨hX, u, hu, v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨hX, hu, hv⟩
        · exact Or.inr ⟨hX, hu, hv⟩
      · rintro (⟨hX, ha, hb⟩ | ⟨hX, hb, ha⟩)
        · exact ⟨hX, a, ha, b, hb, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hX, b, hb, a, ha, Or.inr ⟨rfl, rfl⟩⟩
    have hdisj : Disjoint (P.filter fun X ↦ a ∈ X ∧ b ∉ X)
        (P.filter fun X ↦ b ∈ X ∧ a ∉ X) := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      card_filter_powersetCard_mem_notMem_univ hab q hq,
      card_filter_powersetCard_mem_notMem_univ hab.symm q hq, two_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma choose_two_mul_succ' (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [show 2 * k + 1 = (k + 1) + k by omega]
    exact Nat.choose_symm_add
  have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.succ_eq_add_one, hsym, ← two_mul]
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  nlinarith

/-- Averaging bound for `coe (1 / 2)`: every simple graph `G` on `2 * t` (`1 ≤ t`) vertices
satisfies `(2 * t - 1) * coe (1 / 2 : ℝ) G ≤ t * G.edgeFinset.card`. -/
theorem coe_half_mul_le_of_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hV : Fintype.card V = 2 * t) :
    (2 * t - 1) * coe (1 / (2 : ℝ)) G ≤ t * G.edgeFinset.card := by
  classical
  set N := Nat.choose (2 * t) t
  have hN_pos : 0 < N := Nat.choose_pos (by omega)
  have hcut : ∀ X ∈ (Finset.univ : Finset V).powersetCard t,
      coe (1 / (2 : ℝ)) G ≤ G.cutEdgeCount X Xᶜ := by
    intro X hX
    have hX_card : X.card = t := (Finset.mem_powersetCard.mp hX).2
    have hXc_card : Xᶜ.card = t := by
      have hadd := (isBipartition_compl X).card_add_card
      omega
    rw [← card_cutEdgesFinset G disjoint_compl_right]
    refine coe_le_card (cutEdgesFinset_isEdgeDisconnectingSet G (isBipartition_compl X) ?_ ?_)
    · rw [hX_card, hV]
      push_cast
      linarith
    · rw [hXc_card, hV]
      push_cast
      linarith
  have hsum_le : N * coe (1 / (2 : ℝ)) G ≤
      2 * Nat.choose (2 * t - 2) (t - 1) * G.edgeFinset.card := by
    have h1 : N * coe (1 / (2 : ℝ)) G ≤
        ∑ X ∈ (Finset.univ : Finset V).powersetCard t, G.cutEdgeCount X Xᶜ := by
      calc N * coe (1 / (2 : ℝ)) G
          = ∑ _X ∈ (Finset.univ : Finset V).powersetCard t, coe (1 / (2 : ℝ)) G := by
            simp [N, hV]
        _ ≤ ∑ X ∈ (Finset.univ : Finset V).powersetCard t, G.cutEdgeCount X Xᶜ :=
            Finset.sum_le_sum hcut
    have h2 := sum_powersetCard_cutEdgeCount_univ G t ht
    rw [hV] at h2
    exact h1.trans_eq h2
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hid := choose_two_mul_succ' k
  have hmul : N * ((2 * (k + 1) - 1) * coe (1 / (2 : ℝ)) G) ≤
      N * ((k + 1) * G.edgeFinset.card) := by
    calc N * ((2 * (k + 1) - 1) * coe (1 / (2 : ℝ)) G)
        = (2 * k + 1) * (N * coe (1 / (2 : ℝ)) G) := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          ring
      _ ≤ (2 * k + 1) * (2 * Nat.choose (2 * (k + 1) - 2) (k + 1 - 1) * G.edgeFinset.card) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) * G.edgeFinset.card := by
          rw [show 2 * (k + 1) - 2 = 2 * k by omega, show k + 1 - 1 = k by omega]
          ring
      _ = ((k + 1) * N) * G.edgeFinset.card := by
          dsimp [N]
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← hid]
      _ = N * ((k + 1) * G.edgeFinset.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hN_pos

/-- Integer half-proportion upper bound on `coe (1 / 2)` for every graph in `GraphClass n m`
when `n` is even: `2 * coe (1 / 2 : ℝ) G ≤ m + n / 2`. -/
theorem two_mul_coe_half_le_of_even {n m : ℕ} (hn : Even n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ GraphClass n m) :
    2 * coe (1 / (2 : ℝ)) G ≤ m + n / 2 := by
  classical
  obtain ⟨t, rfl⟩ := hn
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm0 : m = 0 := by
      have hm_le := (graphClass_nonempty_iff 0 m).mp ⟨G, hG⟩
      simpa using hm_le
    have hverts : coe (1 / (2 : ℝ)) G = 0 := by
      refine Nat.eq_zero_of_le_zero ((coe_le_card ?_).trans_eq Finset.card_empty)
      rw [isEdgeDisconnectingSet_iff]
      refine ⟨by simp, ?_⟩
      intro C
      obtain ⟨v⟩ := C.exists_rep
      exact Fin.elim0 v
    rw [hverts]
    omega
  · have havg := coe_half_mul_le_of_even G ht ((Fintype.card_fin (t + t)).trans (by omega))
    rw [mem_graphClass_iff] at hG
    rw [hG] at havg
    have hm_le : m ≤ Nat.choose (t + t) 2 := (graphClass_nonempty_iff (t + t) m).mp ⟨G, by
      rw [mem_graphClass_iff]; exact hG⟩
    have hchoose : 2 * Nat.choose (t + t) 2 = (t + t) * (t + t - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (t + t)).two_dvd]
    rw [show t + t = 2 * t by omega] at hchoose hm_le
    have h2m : 2 * m ≤ 2 * (t * (2 * t - 1)) := by
      have hmul := Nat.mul_le_mul_left 2 hm_le
      rw [hchoose] at hmul
      linarith
    have hm_t : m ≤ t * (2 * t - 1) := by omega
    have hprod : (2 * t - 1) * (2 * coe (1 / (2 : ℝ)) G) ≤ (2 * t - 1) * (m + t) := by
      calc (2 * t - 1) * (2 * coe (1 / (2 : ℝ)) G)
          = 2 * ((2 * t - 1) * coe (1 / (2 : ℝ)) G) := by ring
        _ ≤ 2 * (t * m) := Nat.mul_le_mul_left 2 havg
        _ = (2 * t - 1) * m + m := by
          have h1 : 1 ≤ 2 * t := by omega
          zify [h1]
          ring
        _ ≤ (2 * t - 1) * m + t * (2 * t - 1) := Nat.add_le_add_left hm_t _
        _ = (2 * t - 1) * (m + t) := by ring
    have hdiv := Nat.le_of_mul_le_mul_left hprod (by omega : 0 < 2 * t - 1)
    omega

/-- Unconditional sharp half-proportion upper bound for even `n`:
`(coeMax (1 / 2 : ℝ) n m : ℝ) ≤ m / 2 + n / 4`. -/
theorem coeMax_half_le_quarter {n m : ℕ} (hn : Even n) (hm : m ≤ Nat.choose n 2) :
    (coeMax (1 / (2 : ℝ)) n m : ℝ) ≤ (m : ℝ) / 2 + (n : ℝ) / 4 := by
  obtain ⟨t, rfl⟩ := hn
  obtain ⟨G, hG, hcoe⟩ := exists_coe_eq_coeMax (1 / (2 : ℝ)) (t + t) m hm
  have hnat := two_mul_coe_half_le_of_even ⟨t, rfl⟩ hG
  rw [hcoe] at hnat
  have hdiv : (t + t) / 2 = t := by omega
  rw [hdiv] at hnat
  have hreal : (2 : ℝ) * (coeMax (1 / (2 : ℝ)) (t + t) m : ℝ) ≤ (m : ℝ) + (t : ℝ) := by
    exact_mod_cast hnat
  push_cast
  linarith

/-- Unconditional proof of the half-proportion upper-bound conjecture for even `n`:
`(coeMax (1 / 2 : ℝ) n m : ℝ) ≤ m / 2 + 7 * n / 12`. -/
theorem coeMax_half_le_seven_twelfths {n m : ℕ} (hn : Even n) (hm : m ≤ Nat.choose n 2) :
    (coeMax (1 / (2 : ℝ)) n m : ℝ) ≤ (m : ℝ) / 2 + 7 * (n : ℝ) / 12 := by
  have hq := coeMax_half_le_quarter hn hm
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Counterexample refuting the inequality $CO_e^{1/2}(G) \le n^2 / 4 - b(\overline{G})$: for
$G = K_2 \sqcup K_4$ on $n = 6$ vertices (which has no isolated vertices and whose complement
$\overline{G} = K_{2, 4}$ also has no isolated vertices),
`coe (1 / 2) G = 3 > 1 = 6^2 / 4 - Gᶜ.maxCutSize`. -/
theorem coe_half_gt_quarter_sq_sub_maxCutSize_compl :
    let G : SimpleGraph (Fin 6) :=
      { Adj := fun u v ↦ u ≠ v ∧ ((u.1 < 2 ∧ v.1 < 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    (∀ v : Fin 6, 0 < G.degree v) ∧
      (∀ v : Fin 6, 0 < Gᶜ.degree v) ∧
      coe (1 / (2 : ℝ)) G = 3 ∧
      Gᶜ.maxCutSize = 8 ∧
      6 ^ 2 / 4 - Gᶜ.maxCutSize < coe (1 / (2 : ℝ)) G := by
  intro G
  have hdegG : ∀ v : Fin 6, 0 < G.degree v := by
    intro v
    fin_cases v
    · exact Finset.card_pos.mpr ⟨1, (G.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨0, (G.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨3, (G.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨2, (G.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨2, (G.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨2, (G.mem_neighborFinset _ _).mpr (by decide)⟩
  have hdegGc : ∀ v : Fin 6, 0 < Gᶜ.degree v := by
    intro v
    fin_cases v
    · exact Finset.card_pos.mpr ⟨2, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨2, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨0, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨0, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨0, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
    · exact Finset.card_pos.mpr ⟨0, (Gᶜ.mem_neighborFinset _ _).mpr (by decide)⟩
  have hGc_max : Gᶜ.maxCutSize = 8 := by
    let X : Finset (Fin 6) := {0, 1}
    have hGc_edges : Gᶜ.edgeFinset.card = 8 := by
      have hsub : Gᶜ.edgeFinset =
          ((Finset.univ : Finset (Sym2 (Fin 6))).filter fun e ↦
            ∃ u v : Fin 6, e = s(u, v) ∧ u ≠ v ∧
              ¬((u.1 < 2 ∧ v.1 < 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))) := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, SimpleGraph.compl_adj, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          exact ⟨u, v, rfl, h.1, fun hG ↦ h.2 ⟨h.1, hG⟩⟩
        · rintro ⟨u', v', heq, hne, hnG⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, fun h ↦ hnG h.2⟩
          · exact ⟨hne.symm, fun h ↦ hnG (by tauto)⟩
      rw [hsub]
      decide
    have hcut_eq : Gᶜ.cutEdgeCount X Xᶜ = 8 := by
      have hcard_le := Gᶜ.cutEdgeCount_le_card_edgeFinset (disjoint_compl_right : Disjoint X Xᶜ)
      have hlb : 8 ≤ Gᶜ.cutEdgeCount X Xᶜ := by
        have hsum : Gᶜ.cutEdgeCount X Xᶜ = ∑ x ∈ X, Gᶜ.degreeIn Xᶜ x :=
          Gᶜ.cutEdgeCount_eq_sum_degreeIn_left X Xᶜ
        have h0 : Gᶜ.degreeIn Xᶜ (0 : Fin 6) = 4 := by
          have hs : Gᶜ.neighborFinsetIn Xᶜ (0 : Fin 6) = {2, 3, 4, 5} := by
            ext w
            fin_cases w <;> simp [mem_neighborFinsetIn, X, G, SimpleGraph.compl_adj]
          rw [degreeIn_def, hs]
          decide
        have h1 : Gᶜ.degreeIn Xᶜ (1 : Fin 6) = 4 := by
          have hs : Gᶜ.neighborFinsetIn Xᶜ (1 : Fin 6) = {2, 3, 4, 5} := by
            ext w
            fin_cases w <;> simp [mem_neighborFinsetIn, X, G, SimpleGraph.compl_adj]
          rw [degreeIn_def, hs]
          decide
        have hXeq : X = {0, 1} := rfl
        have hsum2 : ∑ x ∈ ({0, 1} : Finset (Fin 6)), Gᶜ.degreeIn Xᶜ x =
            Gᶜ.degreeIn Xᶜ 0 + Gᶜ.degreeIn Xᶜ 1 := by
          rw [Finset.sum_pair (by decide)]
        rw [hsum, hXeq, hsum2, h0, h1]
      omega
    exact le_antisymm
      (Finset.sup_le fun Y _ ↦
        (Gᶜ.cutEdgeCount_le_card_edgeFinset disjoint_compl_right).trans_eq hGc_edges)
      (hcut_eq ▸ Gᶜ.cutEdgeCount_compl_le_maxCutSize X)
  have hcoe_G : coe (1 / (2 : ℝ)) G = 3 := by
    classical
    have hrn : 0 ≤ (1 / (2 : ℝ)) * Fintype.card (Fin 6) := by norm_num
    have hr1 : 1 ≤ (1 / (2 : ℝ)) * Fintype.card (Fin 6) := by
      rw [Fintype.card_fin]
      norm_num
    have hk3 : Nat.floor ((1 / (2 : ℝ)) * ((6 : ℕ) : ℝ)) = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    refine le_antisymm ?_ ?_
    · let E₀ : Finset (Sym2 (Fin 6)) := {s(2, 3), s(2, 4), s(2, 5)}
      have hsub : (E₀ : Set (Sym2 (Fin 6))) ⊆ G.edgeSet := by
        intro e he
        simp only [E₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> decide
      have hbound : HasComponentOrderBound (G.deleteEdges (E₀ : Set (Sym2 (Fin 6))))
          ((1 / (2 : ℝ)) * Fintype.card (Fin 6)) := by
        rw [hasComponentOrderBound_floor_iff _ hrn, Fintype.card_fin, hk3,
          hasComponentOrderBound_nat_iff]
        intro C
        obtain ⟨x, rfl⟩ := C.exists_rep
        let H := G.deleteEdges (E₀ : Set (Sym2 (Fin 6)))
        have hreach_box : ∀ w : Fin 6, H.Reachable x w →
            (x.1 < 2 ↔ w.1 < 2) ∧ (x = 2 ↔ w = 2) := by
          rintro w ⟨p⟩
          induction p with
          | nil => exact ⟨Iff.rfl, Iff.rfl⟩
          | @cons a b c hadj _ ih =>
            have hstep : (a.1 < 2 ↔ b.1 < 2) ∧ (a = 2 ↔ b = 2) := by
              rw [SimpleGraph.deleteEdges_adj] at hadj
              have hadjG : G.Adj a b := hadj.1
              have hnotE : s(a, b) ∉ (E₀ : Set (Sym2 (Fin 6))) := hadj.2
              have h23 : s(a, b) ≠ s((2 : Fin 6), 3) := fun h ↦
                hnotE (h ▸ by simp [E₀])
              have h24 : s(a, b) ≠ s((2 : Fin 6), 4) := fun h ↦
                hnotE (h ▸ by simp [E₀])
              have h25 : s(a, b) ≠ s((2 : Fin 6), 5) := fun h ↦
                hnotE (h ▸ by simp [E₀])
              have hlt : a.1 < 2 ↔ b.1 < 2 := by
                rcases hadjG.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
              refine ⟨hlt, ?_⟩
              constructor
              · rintro rfl
                have hb2 : 2 ≤ b.1 := by
                  rcases hadjG.2 with ⟨ha, _⟩ | ⟨_, hb⟩
                  · exfalso; exact (by decide : ¬ (2 : Fin 6).1 < 2) ha
                  · exact hb
                have hne2 : b ≠ 2 := hadjG.1.symm
                have hb345 : b.1 = 3 ∨ b.1 = 4 ∨ b.1 = 5 := by
                  have hne' : b.1 ≠ 2 := fun h ↦ hne2 (Fin.ext h)
                  omega
                rcases hb345 with hb3 | hb4 | hb5
                · exact absurd (congrArg (fun t ↦ s((2 : Fin 6), t)) (Fin.ext hb3)) h23
                · exact absurd (congrArg (fun t ↦ s((2 : Fin 6), t)) (Fin.ext hb4)) h24
                · exact absurd (congrArg (fun t ↦ s((2 : Fin 6), t)) (Fin.ext hb5)) h25
              · rintro rfl
                have ha2 : 2 ≤ a.1 := by
                  rcases hadjG.2 with ⟨_, hb⟩ | ⟨ha, _⟩
                  · exfalso; exact (by decide : ¬ (2 : Fin 6).1 < 2) hb
                  · exact ha
                have hne2 : a ≠ 2 := hadjG.1
                have ha345 : a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 := by
                  have hne' : a.1 ≠ 2 := fun h ↦ hne2 (Fin.ext h)
                  omega
                rcases ha345 with ha3 | ha4 | ha5
                · exact absurd ((congrArg (fun t ↦ s(t, (2 : Fin 6))) (Fin.ext ha3)).trans
                    Sym2.eq_swap) h23
                · exact absurd ((congrArg (fun t ↦ s(t, (2 : Fin 6))) (Fin.ext ha4)).trans
                    Sym2.eq_swap) h24
                · exact absurd ((congrArg (fun t ↦ s(t, (2 : Fin 6))) (Fin.ext ha5)).trans
                    Sym2.eq_swap) h25
            exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩
        by_cases hx1 : x.1 < 2
        · have hsub01 : (H.connectedComponentMk x).supp ⊆ ({0, 1} : Set (Fin 6)) := by
            intro w hw
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
            have hw1 : w.1 < 2 :=
              (hreach_box w (SimpleGraph.ConnectedComponent.exact hw).symm).1.mp hx1
            have hw01 : w.1 = 0 ∨ w.1 = 1 := by omega
            rcases hw01 with hw0 | hw1'
            · left; exact Fin.ext hw0
            · right; exact Fin.ext hw1'
          have hle := Nat.card_mono (Set.toFinite _) hsub01
          change (H.connectedComponentMk x).supp.ncard ≤ 3
          have hnc : ({(0 : Fin 6), 1} : Set (Fin 6)).ncard ≤ 2 := by
            have hset : ({(0 : Fin 6), 1} : Set (Fin 6)) =
                (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
              ext w; simp
            rw [hset, Set.ncard_coe_finset]
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)
          exact hle.trans (hnc.trans (by omega))
        · by_cases hx2 : x = 2
          · have hsub2 : (H.connectedComponentMk x).supp ⊆ ({2} : Set (Fin 6)) := by
              intro w hw
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
              exact Set.mem_singleton_iff.mpr
                ((hreach_box w (SimpleGraph.ConnectedComponent.exact hw).symm).2.mp hx2)
            have hle := Nat.card_mono (Set.toFinite _) hsub2
            change (H.connectedComponentMk x).supp.ncard ≤
              ({(2 : Fin 6)} : Set (Fin 6)).ncard at hle
            rw [Set.ncard_singleton] at hle
            change (H.connectedComponentMk x).supp.ncard ≤ 3
            omega
          · have hsub345 : (H.connectedComponentMk x).supp ⊆ ({3, 4, 5} : Set (Fin 6)) := by
              intro w hw
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw
              have hbox := hreach_box w (SimpleGraph.ConnectedComponent.exact hw).symm
              have hw1 : ¬ w.1 < 2 := fun h ↦ hx1 (hbox.1.mpr h)
              have hw2 : w ≠ 2 := fun h ↦ hx2 (hbox.2.mpr h)
              have hw2' : w.1 ≠ 2 := fun h ↦ hw2 (Fin.ext h)
              have hw345 : w.1 = 3 ∨ w.1 = 4 ∨ w.1 = 5 := by omega
              rcases hw345 with hw3 | hw4 | hw5
              · left; exact Fin.ext hw3
              · right; left; exact Fin.ext hw4
              · right; right; exact Fin.ext hw5
            have hle := Nat.card_mono (Set.toFinite _) hsub345
            change (H.connectedComponentMk x).supp.ncard ≤ 3
            have hnc : ({(3 : Fin 6), 4, 5} : Set (Fin 6)).ncard ≤ 3 := by
              have hset : ({(3 : Fin 6), 4, 5} : Set (Fin 6)) =
                  (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
                ext w; simp
              rw [hset, Set.ncard_coe_finset]
              exact (Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                  (Nat.succ_le_succ (Finset.card_singleton _).le)))
            exact hle.trans hnc
      have hcardE₀ : E₀.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_singleton _).le)))
      exact (coe_le_card ⟨hsub, hbound⟩).trans hcardE₀
    · rw [le_coe_iff (1 / (2 : ℝ)) G hr1]
      intro E' hE'
      by_contra hlt
      push Not at hlt
      let emb : Fin 4 ↪ Fin 6 := ⟨fun i ↦ ⟨i.1 + 2, by omega⟩, fun i j h ↦
        Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp h))⟩
      let E₄ : Finset (Sym2 (Fin 4)) :=
        (Finset.univ : Finset (Sym2 (Fin 4))).filter fun e ↦ Sym2.map emb e ∈ E'
      have hinj_map : Function.Injective (Sym2.map emb) := by
        intro a b hab
        induction a using Sym2.ind with | _ x₁ y₁ =>
        induction b using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff, emb.injective.eq_iff] at hab ⊢
        exact hab
      have hE₄_card : E₄.card ≤ 2 := by
        have hle : E₄.card ≤ E'.card := Finset.card_le_card_of_injOn (Sym2.map emb)
          (fun e he ↦ (Finset.mem_filter.mp he).2) hinj_map.injOn
        omega
      let H₄ := (⊤ : SimpleGraph (Fin 4)).deleteEdges (E₄ : Set (Sym2 (Fin 4)))
      have hmiss : ((⊤ : SimpleGraph (Fin 4)).edgeFinset \ H₄.edgeFinset).card < 4 - 1 := by
        have hsub : (⊤ : SimpleGraph (Fin 4)).edgeFinset \ H₄.edgeFinset ⊆ E₄ := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet,
            SimpleGraph.deleteEdges_adj, Finset.mem_coe] at he
          by_contra hnot
          exact he.2 ⟨he.1, hnot⟩
        exact (Finset.card_le_card hsub).trans_lt (by omega)
      have hpre4 : H₄.Preconnected := by
        by_contra hnot
        rw [SimpleGraph.Preconnected] at hnot
        push Not at hnot
        obtain ⟨x, y, hxy⟩ := hnot
        let A : Finset (Fin 4) := Finset.univ.filter fun w ↦ H₄.Reachable x w
        let B : Finset (Fin 4) := Finset.univ \ A
        have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩
        have hyB : y ∈ B := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hyA ↦ hxy (Finset.mem_filter.mp hyA).2⟩
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
        have hsum : A.card + B.card = 4 := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          have hsdiff : Finset.univ \ A = B := rfl
          rw [hsdiff, Finset.card_univ, Fintype.card_fin] at hadd
          omega
        have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H₄.Adj a b := fun a ha b hb hadj ↦
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
        let φ : Fin 4 × Fin 4 → Sym2 (Fin 4) := fun p ↦ s(p.1, p.2)
        have hmap : ∀ p ∈ A ×ˢ B, φ p ∈ E₄ := by
          rintro ⟨a, b⟩ hp
          rw [Finset.mem_product] at hp
          have hab_ne : a ≠ b := fun heq ↦ (Finset.mem_sdiff.mp hp.2).2 (heq ▸ hp.1)
          have hnadj := hno a hp.1 b hp.2
          rw [SimpleGraph.deleteEdges_adj, top_adj, Finset.mem_coe] at hnadj
          by_contra hnotE
          exact hnadj ⟨hab_ne, hnotE⟩
        have hinj : Set.InjOn φ ↑(A ×ˢ B) := by
          rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · rfl
          · exact ((Finset.mem_sdiff.mp hp₂.2).2 (h1 ▸ hp₁.1)).elim
        have hprod_le : A.card * B.card ≤ E₄.card := by
          rw [← Finset.card_product]
          exact Finset.card_le_card_of_injOn φ hmap hinj
        have hprod2 : A.card * B.card ≤ 2 := hprod_le.trans hE₄_card
        have hA_cases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
        rcases hA_cases with hA | hA | hA
        · have hB : B.card = 3 := by omega
          rw [hA, hB] at hprod2
          omega
        · have hB : B.card = 2 := by omega
          rw [hA, hB] at hprod2
          omega
        · have hB : B.card = 1 := by omega
          rw [hA, hB] at hprod2
          omega
      let H := G.deleteEdges (E' : Set (Sym2 (Fin 6)))
      let ψ : H₄ →g H :=
        { toFun := emb
          map_rel' := by
            intro a b hab
            rw [SimpleGraph.deleteEdges_adj, top_adj, Finset.mem_coe] at hab
            rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
            refine ⟨⟨fun h ↦ hab.1 (emb.injective h),
              Or.inr ⟨Nat.le_add_left 2 a.1, Nat.le_add_left 2 b.1⟩⟩, ?_⟩
            intro hmem
            exact hab.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩) }
      let C := H.connectedComponentMk (emb 0)
      have hbound := hE'.2
      rw [Fintype.card_fin, hasComponentOrderBound_floor_iff _ (by norm_num), hk3,
        hasComponentOrderBound_nat_iff] at hbound
      let f : Fin 4 → C.supp := fun i ↦ ⟨emb i, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact SimpleGraph.ConnectedComponent.sound ((hpre4 i 0).map ψ)⟩
      have hf_inj : Function.Injective f := fun i j h ↦
        emb.injective (Subtype.ext_iff.mp h)
      have hcard4 : 4 ≤ Nat.card C.supp :=
        (Nat.card_fin 4).symm.trans_le (Nat.card_le_card_of_injective f hf_inj)
      have hC := hbound C
      omega
  refine ⟨hdegG, hdegGc, hcoe_G, hGc_max, ?_⟩
  rw [hcoe_G, hGc_max]
  norm_num

/-- Counterexample showing why the simplified expression $m / 2 + n / 12$ obtained by expanding
$n^2 / 4 - (\overline{m} + n / 3) / 2$ fails for $K_4$ ($n = 4, m = 6$):
`coeMax (1 / 2) 4 6 = 4 > 6 / 2 + 4 / 12 = 10 / 3`. -/
theorem completeGraph_four_exceeds_one_twelfth :
    (coeMax (1 / (2 : ℝ)) 4 6 : ℝ) = 4 ∧
      (6 : ℝ) / 2 + (4 : ℝ) / 12 < (coeMax (1 / (2 : ℝ)) 4 6 : ℝ) := by
  have hk : Nat.floor ((1 / (2 : ℝ)) * ((4 : ℕ) : ℝ)) = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hval : coeMax (1 / (2 : ℝ)) 4 6 = 4 := by
    have h := coeMax_choose_two (n := 4) (p := 2) (q := 0) (r := 1 / 2) (by norm_num)
      (by rw [hk]) (by rw [hk]; omega)
    have hc4 : Nat.choose 4 2 = 6 := by decide
    have hc2 : Nat.choose 2 2 = 1 := by decide
    have hc0 : Nat.choose 0 2 = 0 := by decide
    rw [hc4, hk, hc2, hc0] at h
    exact h
  refine ⟨by rw [hval]; norm_num, ?_⟩
  rw [hval]
  norm_num

end Papers.arxiv_2106_16242
