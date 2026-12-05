module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2109_02830.CanonicalUnicyclic
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.EvenGirthSingleton
public import Papers.arxiv_2109_02830.EvenGirthStructure
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.LowerBound
public import Papers.arxiv_2109_02830.NonbipartiteRankFour
public import Papers.arxiv_2109_02830.PathCyclePendant
public import Papers.arxiv_2109_02830.RankFourCatalog
public import Papers.arxiv_2109_02830.SmallRank
public import Papers.arxiv_2109_02830.SpecialGraphs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Characterization of Connected Signed Graphs with `r(G, σ) = g(G)`

This module completes Section 3 of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of
girth"* (`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.lemma_3_8`: Lemma 3.8 (`\label{le:3.8}`), characterizing connected
  signed graphs with `G.girth % 4 = 2` and `signedRank G σ = G.girth`.
* `Papers.arxiv_2109_02830.lemma_3_9`: Lemma 3.9 (`\label{le:3.9}`), characterizing connected
  non-acyclic signed graphs with `G.girth % 4 = 0` and `signedRank G σ = G.girth`.
* `Papers.arxiv_2109_02830.theorem_3_10`: Theorem 3.10 (`\label{th:3.10}`), full 8-branch
  necessary and sufficient characterization of connected non-acyclic signed graphs with
  `signedRank G σ = G.girth`.
* `Papers.arxiv_2109_02830.theorem_3_10_branch_witnesses`: concrete joint non-vacuity witnesses
  for every branch and subcase of `theorem_3_10`.

## Source correspondence

* Section 3, Lemmas 3.8–3.9 and Theorem 3.10 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`,
  lines 341–417), `arXiv:2109.02830v1`.
  Note: `theorem_3_10` and `lemma_3_9` include the tacit non-acyclicity guard `¬ G.IsAcyclic`
  (equivalently `G.girth ≠ 0`), avoiding Mathlib's totalization `girth = 0` on trees and forests.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Reduction Connectedness, Iso Transfer, and Cycle-Star Join Rank -/

section Helpers

private lemma switching_push_iso {V W : Type*} {G₁ : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsSwitchingEquiv G₁ σ G₂ (fun ed ↦ σ (ed.map e.symm)) :=
  (isSwitchingEquiv_def _ _ _ _).mpr ⟨e, fun _ ↦ 1, fun u v _ ↦ by
    change σ (Sym2.map e.symm (Sym2.map e s(u, v))) = 1 * σ s(u, v) * 1
    rw [Sym2.map_map]
    simp⟩

private lemma reducesTo_connected {V : Type*} {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {S : Set V} (hConn : G.Connected) (hRed : ReducesTo G σ S) : (G.induce S).Connected := by
  induction hRed with
  | refl =>
    let e : G ≃g G.induce Set.univ :=
      { toFun := fun v ↦ ⟨v, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp hConn
  | @step T _ x y hxy ih =>
    classical
    rcases (isMultiple_def _ _ x y).mp hxy with ⟨hne, hN, _⟩
    let U : Set V := T \ {x.1}
    let yU : U := ⟨y.1, y.2, fun h ↦ hne (Subtype.ext h.symm)⟩
    let φ : G.induce T →g G.induce U :=
      { toFun := fun z ↦ if hz : z = x then yU else ⟨z.1, z.2, fun h ↦ hz (Subtype.ext h)⟩
        map_rel' := fun {a b} hab ↦ by
          by_cases ha : a = x <;> by_cases hb : b = x
          · rw [ha, hb] at hab
            exact False.elim ((G.induce T).loopless.irrefl x hab)
          · have hbN : b ∈ (G.induce T).neighborSet x := ha ▸ hab
            rw [hN] at hbN
            simpa [ha, hb, yU] using hbN
          · have haN : a ∈ (G.induce T).neighborSet x := (hb ▸ hab).symm
            rw [hN] at haN
            simpa [ha, hb, yU] using haN.symm
          · simpa [ha, hb] using hab }
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨yU⟩ }
    obtain ⟨p⟩ := ih ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩
    have hu : φ ⟨u.1, u.2.1⟩ = u := by
      have hne' : (⟨u.1, u.2.1⟩ : T) ≠ x := fun h ↦ u.2.2 (congrArg Subtype.val h)
      apply Subtype.ext
      simp [φ, hne']
    have hv : φ ⟨v.1, v.2.1⟩ = v := by
      have hne' : (⟨v.1, v.2.1⟩ : T) ≠ x := fun h ↦ v.2.2 (congrArg Subtype.val h)
      apply Subtype.ext
      simp [φ, hne']
    exact ⟨(p.map φ).copy hu hv⟩

private lemma hasNoIsolatedVertices_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) : HasNoIsolatedVertices G := by
  classical
  rw [hasNoIsolatedVertices_def]
  intro v
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w₀, hne⟩ : ∃ w₀ : V, v ≠ w₀ := if h : v = x then ⟨y, h ▸ hxy⟩ else ⟨x, h⟩
  obtain ⟨p⟩ := hConn v w₀
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ b _ h _ => exact ⟨b, h⟩

private lemma inCanonicalF1_or_F2_not_isCycleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : InCanonicalF1 G ∨ InCanonicalF2WithOddGaps G) : ¬ IsCycleGraph G := by
  intro hC
  have hAux : ∀ (g : ℕ) (hg : 3 ≤ g) (count : Fin g → ℕ),
      (∃ u : Fin g, 0 < count u) →
      Nonempty (G ≃g (SimpleGraph.cycleGraph g).attachPendants count) → False := by
    intro g hg count ⟨u, hu⟩ ⟨e⟩
    have hCA : IsCycleGraph ((SimpleGraph.cycleGraph g).attachPendants count) := by
      rw [isCycleGraph_def] at hC ⊢
      rw [← Fintype.card_congr e.toEquiv]
      exact ⟨hC.1, ⟨e.symm.trans hC.2.some⟩⟩
    have h0 := (attachPendants_cycleGraph_isCycleGraph_iff hg count).mp hCA u
    omega
  rcases h with h1 | h2
  · rcases (inCanonicalF1_def G).mp h1 with ⟨g, hg, count, ⟨u, hu, _⟩, he⟩
    exact hAux g hg count ⟨u, hu⟩ he
  · rcases (inCanonicalF2WithOddGaps_def G).mp h2 with ⟨g, hg, count, ⟨u, _, _, hu, _⟩, _, he⟩
    exact hAux g hg count ⟨u, hu⟩ he

private lemma IsSignedCompleteTripartite.three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} (hT : IsSignedCompleteTripartite G σ) :
    3 ≤ Fintype.card V := by
  classical
  obtain ⟨V₁, V₂, V₃, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩, h12, h13, h23, _, _, _⟩ :=
    (isSignedCompleteTripartite_def G σ).mp hT
  have hne12 : u₁ ≠ u₂ := fun h ↦ Set.disjoint_left.mp h12 hu₁ (h ▸ hu₂)
  have hne13 : u₁ ≠ u₃ := fun h ↦ Set.disjoint_left.mp h13 hu₁ (h ▸ hu₃)
  have hne23 : u₂ ≠ u₃ := fun h ↦ Set.disjoint_left.mp h23 hu₂ (h ▸ hu₃)
  have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({u₁, u₂, u₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  exact hcard ▸ Finset.card_le_card hsub

private lemma signedRank_cycleJoinedStarGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Sym2 V → ℤˣ} {g : ℕ} {bal : Bool}
    (hJ : IsCycleJoinedToStar G σ g bal)
    (hmod : if bal then g % 4 = 0 else g % 4 = 2) :
    signedRank G σ = g := by
  classical
  rcases (isCycleJoinedToStar_def G σ g bal).mp hJ with ⟨hg, k, hk, e, hbal⟩
  let σ' : Sym2 (Fin g ⊕ (Unit ⊕ Fin k)) → ℤˣ := fun ed ↦ σ (ed.map e.symm)
  have hr_eq : signedRank G σ = signedRank (cycleJoinedStarGraph g k) σ' :=
    (switching_push_iso e).signedRank_eq
  let leaf : Fin g ⊕ (Unit ⊕ Fin k) := Sum.inr (Sum.inr ⟨0, hk⟩)
  let ctr : Fin g ⊕ (Unit ⊕ Fin k) := Sum.inr (Sum.inl ())
  have hleaf : ∀ w : Fin g ⊕ (Unit ⊕ Fin k),
      (cycleJoinedStarGraph g k).Adj leaf w ↔ w = ctr := fun w ↦ by
    rcases w with u | (⟨⟩ | j)
    · exact iff_of_false (cycleJoinedStarGraph_adj_leaf_inl g k ⟨0, hk⟩ u) (by simp [ctr])
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      dsimp only [leaf]
      rw [cycleJoinedStarGraph_adj_inr_inr]
      simp [SimpleGraph.starGraph_adj]
    · refine iff_of_false ?_ (by simp [ctr])
      dsimp only [leaf]
      rw [cycleJoinedStarGraph_adj_inr_inr]
      simp [SimpleGraph.starGraph_adj]
  have h23 := lemma_2_3 (cycleJoinedStarGraph g k) σ' hleaf
  let Cset : Set ({leaf, ctr}ᶜ : Set (Fin g ⊕ (Unit ⊕ Fin k))) :=
    {z | ∃ u : Fin g, z.1 = Sum.inl u}
  have hdisc : ∀ a ∈ Cset, ∀ b ∉ Cset,
      ¬ ((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).Adj a b := by
    rintro a ⟨u, ha⟩ b hb hab
    rcases hb_eq : b.1 with v | (⟨⟩ | j)
    · exact hb ⟨v, hb_eq⟩
    · exact b.2 (Or.inr hb_eq)
    · change (cycleJoinedStarGraph g k).Adj a.1 b.1 at hab
      rw [ha, hb_eq] at hab
      exact cycleJoinedStarGraph_adj_inl_leaf g k u j hab
  have hdisc_add := signedRank_eq_add_of_disconnect
    ((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ))
    (induceSign σ' ({leaf, ctr}ᶜ)) Cset hdisc
  have hr_rest : signedRank
      (((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).induce (Csetᶜ : Set _))
      (induceSign (induceSign σ' ({leaf, ctr}ᶜ)) (Csetᶜ : Set _)) = 0 := by
    have hzero : signedAdjMatrix
        (((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).induce (Csetᶜ : Set _))
        (induceSign (induceSign σ' ({leaf, ctr}ᶜ)) (Csetᶜ : Set _)) = 0 := by
      ext a b
      refine signedAdjMatrix_apply_of_not_adj ?_
      change ¬ (cycleJoinedStarGraph g k).Adj a.1.1 b.1.1
      rcases ha_eq : a.1.1 with u | (⟨⟩ | i)
      · exact False.elim (a.2 ⟨u, ha_eq⟩)
      · exact False.elim (a.1.2 (Or.inr ha_eq))
      · rcases hb_eq : b.1.1 with v | (⟨⟩ | j)
        · exact False.elim (b.2 ⟨v, hb_eq⟩)
        · exact False.elim (b.1.2 (Or.inr hb_eq))
        · rw [cycleJoinedStarGraph_adj_inr_inr]
          simp [SimpleGraph.starGraph_adj]
    rw [signedRank_def, hzero, Matrix.rank_zero]
  let toC : ↥Cset → Fin g := fun z ↦ Classical.choose z.2
  have htoC (z : ↥Cset) : z.1.1 = Sum.inl (toC z) := Classical.choose_spec z.2
  let invC : Fin g → ↥Cset := fun u ↦
    ⟨⟨Sum.inl u, by
      dsimp only [leaf, ctr]
      rintro (h | h) <;> cases h⟩, ⟨u, rfl⟩⟩
  let eC : (((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).induce Cset) ≃g
      SimpleGraph.cycleGraph g :=
    { toFun := toC
      invFun := invC
      left_inv := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact (htoC z).symm
      right_inv := fun u ↦ Sum.inl.inj (htoC (invC u)).symm
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.cycleGraph g).Adj (toC a) (toC b) ↔
          (cycleJoinedStarGraph g k).Adj a.1.1 b.1.1
        rw [htoC a, htoC b, cycleJoinedStarGraph_adj_inl_inl] }
  let σC : Sym2 (Fin g) → ℤˣ := fun ed ↦ σ (ed.map fun u ↦ e.symm (Sum.inl u))
  have hswC : IsSwitchingEquiv
      (((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).induce Cset)
      (induceSign (induceSign σ' ({leaf, ctr}ᶜ)) Cset)
      (SimpleGraph.cycleGraph g) σC :=
    (isSwitchingEquiv_def _ _ _ _).mpr ⟨eC, fun _ ↦ 1, fun a b _ ↦ by
      dsimp only [σC]
      rw [one_mul, mul_one, induceSign_mk, induceSign_mk, Sym2.map_mk]
      dsimp only [σ']
      have ha : Sum.inl (eC a) = a.1.1 := (htoC a).symm
      have hb : Sum.inl (eC b) = b.1.1 := (htoC b).symm
      rw [Sym2.map_mk, ha, hb]⟩
  have hr_C : signedRank (((cycleJoinedStarGraph g k).induce ({leaf, ctr}ᶜ)).induce Cset)
      (induceSign (induceSign σ' ({leaf, ctr}ᶜ)) Cset) = g - 2 := by
    rw [hswC.signedRank_eq]
    cases bal
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbal hmod
      rw [lemma_2_2_b_cycleGraph hg σC hbal]
      simp [hmod]
    · simp only [↓reduceIte] at hbal hmod
      rw [lemma_2_2_a_cycleGraph hg σC hbal]
      simp [hmod]
  omega

end Helpers

/-! ### 2. Lemmas 3.8, 3.9, and Theorem 3.10 -/

section MainResults

/-- **Lemma 3.8** (`\label{le:3.8}`, lines 341–350): let `(G, σ)` be a connected signed graph with
girth `g ≡ 2 (mod 4)`. If `signedRank G σ = G.girth`, then `(G, σ)` falls into one of five
families: (a) a balanced cycle with `g ≡ 2 (mod 4)`; (b) a canonical unicyclic graph; (c) a
cycle-star join `(C_g, σ) + (S_{k+1}, σ)` with `(C_g, σ)` unbalanced and `g ≡ 2 (mod 4)`;
(d) `(θ(5, 3, 5), σ)` with all `6`-cycles unbalanced (`g = 6`); or (e) `T₁` with all `6`-cycles
unbalanced (`g = 6`). -/
theorem lemma_3_8 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hg2 : G.girth % 4 = 2) (hrk : signedRank G σ = G.girth) :
    (IsCycleGraph G ∧ IsSignedBalanced G σ ∧ G.girth % 4 = 2) ∨
    IsCanonicalUnicyclic G ∨
    (IsCycleJoinedToStar G σ G.girth false ∧ G.girth % 4 = 2) ∨
    (G.girth = 6 ∧ Nonempty (G ≃g thetaGraph 5 3 5) ∧ AllCyclesOfLengthUnbalanced G σ 6) ∨
    (G.girth = 6 ∧ Nonempty (G ≃g tricyclicT1) ∧ AllCyclesOfLengthUnbalanced G σ 6) := by
  have hAcyc : ¬ G.IsAcyclic := fun hA ↦ by
    rw [hA.girth_eq_zero] at hg2
    omega
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  have hg6 : 6 ≤ G.girth := by omega
  have hEv : Even G.girth := ⟨G.girth / 2, by omega⟩
  by_cases hCyc : IsCycleGraph G
  · have hcard := (isCycleGraph_girth hCyc).2
    have hbal : IsSignedBalanced G σ := by
      by_contra hunbal
      have h2 := lemma_2_2_b G σ hCyc hunbal
      rw [← hcard] at h2
      simp only [hg2, ↓reduceIte] at h2
      omega
    exact Or.inl ⟨hCyc, hbal, hg2⟩
  · rcases even_girth_structure_case G σ hConn hAcyc hg6 hEv hrk with
        hCanon | hJoin | ⟨hg6', ⟨e⟩⟩ | ⟨hg8', _⟩ | ⟨hg6', ⟨e⟩⟩
    · exact Or.inr (Or.inl hCanon)
    · have hdec : decide (G.girth % 4 = 0) = false := decide_eq_false (by omega)
      rw [hdec] at hJoin
      exact Or.inr (Or.inr (Or.inl ⟨hJoin, hg2⟩))
    · have hsw := switching_push_iso (σ := σ) e
      have hrkθ : signedRank (thetaGraph 5 3 5) (fun ed ↦ σ (ed.map e.symm)) = 6 := by
        rw [← hsw.signedRank_eq, hrk, hg6']
      have hall := (lemma_3_6_a_535 _).mp hrkθ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hg6', ⟨e⟩,
        (hsw.allCyclesOfLengthUnbalanced_iff 6).mpr hall⟩)))
    · omega
    · have hsw := switching_push_iso (σ := σ) e
      have hrkT : signedRank tricyclicT1 (fun ed ↦ σ (ed.map e.symm)) = 6 := by
        rw [← hsw.signedRank_eq, hrk, hg6']
      have hall := (lemma_3_6_b _).mp hrkT
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hg6', ⟨e⟩,
        (hsw.allCyclesOfLengthUnbalanced_iff 6).mpr hall⟩)))

/-- **Lemma 3.9** (`\label{le:3.9}`, lines 384–397): let `(G, σ)` be a connected non-acyclic
signed graph with girth `g ≡ 0 (mod 4)`. If `signedRank G σ = G.girth`, then `(G, σ)` falls into
one of five families: (a) `g = 4` and its reduced graph is switching equivalent to one of the
graphs in Figure 2 except `(G₁, σ) = 2K₂`; (b) an unbalanced cycle with `g ≡ 0 (mod 4)`;
(c) a canonical unicyclic graph; (d) a cycle-star join `(C_g, σ) + (S_{k+1}, σ)` with `(C_g, σ)`
balanced and `g ≡ 0 (mod 4)`; or (e) a balanced `(θ(5, 5, 5), σ)` (`g = 8`). -/
theorem lemma_3_9 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) (hg0 : G.girth % 4 = 0)
    (hrk : signedRank G σ = G.girth) :
    (G.girth = 4 ∧ ∃ (S : Set V) (_ : Fintype S),
      IsReducedSubgraph G σ S ∧ IsSwitchingEquivFigure2ExceptG1 (G.induce S) (induceSign σ S)) ∨
    (IsCycleGraph G ∧ ¬ IsSignedBalanced G σ ∧ G.girth % 4 = 0) ∨
    IsCanonicalUnicyclic G ∨
    (IsCycleJoinedToStar G σ G.girth true ∧ G.girth % 4 = 0) ∨
    (G.girth = 8 ∧ Nonempty (G ≃g thetaGraph 5 5 5) ∧ IsSignedBalanced G σ) := by
  classical
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  rcases (by omega : G.girth = 4 ∨ 8 ≤ G.girth) with hg4 | hg8
  · have hrk4 : signedRank G σ = 4 := by omega
    have hBip : G.IsBipartite := by
      by_contra hNB
      have hg3' := (nonbipartite_signedRank_four_girth_eq_three G σ hNB hrk4).2
      omega
    obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
    let Cset : Set V := {v : V | v ∈ c.support}
    let _ : Fintype Cset := Fintype.ofFinite Cset
    have hcardC := (shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm).2
    have hleV : 3 ≤ Fintype.card V := by
      have hle := Fintype.card_le_of_injective (Subtype.val : Cset → V) Subtype.val_injective
      rw [show Fintype.card Cset = G.girth from hcardC] at hle
      omega
    have hNoIso := hasNoIsolatedVertices_of_connected hConn (by omega)
    obtain ⟨S, hRed⟩ := exists_isReducedSubgraph G σ
    let _ : Fintype S := Fintype.ofFinite S
    have hFig2 := (lemma_2_5 G σ hBip hNoIso hRed).mp hrk4
    rw [isSwitchingEquivFigure2_def] at hFig2
    rcases hFig2 with ⟨i, hi⟩
    have hConnS : (G.induce S).Connected :=
      reducesTo_connected hConn ((isReducedSubgraph_def _ _ _).mp hRed).1
    have hConnF : (figure2Graph i).Connected := by
      rcases (isSwitchingEquiv_def _ _ _ _).mp hi with ⟨eIso, _, _⟩
      exact eIso.connected_iff.mp hConnS
    have hi0 : i ≠ 0 := (figure2_connected_iff i).mp hConnF
    exact Or.inl ⟨hg4, S, inferInstance, hRed,
      (isSwitchingEquivFigure2ExceptG1_def _ _).mpr ⟨i, hi0, hi⟩⟩
  · have hEv : Even G.girth := ⟨G.girth / 2, by omega⟩
    by_cases hCyc : IsCycleGraph G
    · have hcard := (isCycleGraph_girth hCyc).2
      have hunbal : ¬ IsSignedBalanced G σ := by
        intro hbal
        have h2 := lemma_2_2_a G σ hCyc hbal
        rw [← hcard] at h2
        simp only [hg0, ↓reduceIte] at h2
        omega
      exact Or.inr (Or.inl ⟨hCyc, hunbal, hg0⟩)
    · rcases even_girth_structure_case G σ hConn hAcyc (by omega) hEv hrk with
          hCanon | hJoin | ⟨hg6', _⟩ | ⟨hg8', ⟨e⟩⟩ | ⟨hg6', _⟩
      · exact Or.inr (Or.inr (Or.inl hCanon))
      · have hdec : decide (G.girth % 4 = 0) = true := decide_eq_true hg0
        rw [hdec] at hJoin
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hJoin, hg0⟩)))
      · omega
      · have hsw := switching_push_iso (σ := σ) e
        have hrkθ : signedRank (thetaGraph 5 5 5) (fun ed ↦ σ (ed.map e.symm)) = 8 := by
          rw [← hsw.signedRank_eq, hrk, hg8']
        have hbal := (lemma_3_6_a_555 _).mp hrkθ
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hg8', ⟨e⟩, hsw.isSignedBalanced_iff.mpr hbal⟩)))
      · omega

/-- **Theorem 3.10** (`\label{th:3.10}`, lines 399–417): let `(G, σ)` be a connected
non-acyclic signed graph with girth `g = G.girth`. Then `signedRank G σ = G.girth` if and only if
`(G, σ)` belongs to one of the 8 extremal classes (a)–(h). -/
theorem theorem_3_10 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) :
    signedRank G σ = G.girth ↔
      (IsCycleGraph G ∧ Odd (Fintype.card V)) ∨
      (IsCycleGraph G ∧
        ((IsSignedBalanced G σ ∧ G.girth % 4 = 2) ∨
         (¬ IsSignedBalanced G σ ∧ G.girth % 4 = 0))) ∨
      (IsSignedCompleteTripartite G σ ∧ G.girth = 3) ∨
      (IsCanonicalUnicyclic G ∧ Even G.girth ∧
        (InCanonicalF1 G ∨ InCanonicalF2WithOddGaps G)) ∨
      ((IsCycleJoinedToStar G σ G.girth false ∧ G.girth % 4 = 2) ∨
       (IsCycleJoinedToStar G σ G.girth true ∧ G.girth % 4 = 0)) ∨
      (G.girth = 4 ∧ ∃ (S : Set V) (_ : Fintype S),
        IsReducedSubgraph G σ S ∧
        IsSwitchingEquivFigure2ExceptG1 (G.induce S) (induceSign σ S)) ∨
      ((G.girth = 8 ∧ Nonempty (G ≃g thetaGraph 5 5 5) ∧ IsSignedBalanced G σ) ∨
       (G.girth = 6 ∧ Nonempty (G ≃g thetaGraph 5 3 5) ∧
         AllCyclesOfLengthUnbalanced G σ 6)) ∨
      (G.girth = 6 ∧ Nonempty (G ≃g tricyclicT1) ∧ AllCyclesOfLengthUnbalanced G σ 6) := by
  classical
  constructor
  · intro hrk
    have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
    rcases Nat.even_or_odd G.girth with ⟨k, hk⟩ | hOdd
    · have hmod : G.girth % 4 = 2 ∨ G.girth % 4 = 0 := by omega
      rcases hmod with hg2 | hg0
      · rcases lemma_3_8 G σ hConn hg2 hrk with
            ⟨hCyc, hBal, h2⟩ | hCanon | ⟨hJoin, h2⟩ | h535 | hT1
        · exact Or.inr (Or.inl ⟨hCyc, Or.inl ⟨hBal, h2⟩⟩)
        · by_cases hCyc : IsCycleGraph G
          · have hcard := (isCycleGraph_girth hCyc).2
            have hBal : IsSignedBalanced G σ := by
              by_contra hunbal
              have hr2 := lemma_2_2_b G σ hCyc hunbal
              rw [← hcard] at hr2
              simp only [hg2, ↓reduceIte] at hr2
              omega
            exact Or.inr (Or.inl ⟨hCyc, Or.inl ⟨hBal, hg2⟩⟩)
          · obtain ⟨hEv, hF⟩ := (lemma_3_7 G σ hCanon hCyc).mp hrk
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCanon, hEv, hF⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hJoin, h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h535)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hT1))))))
      · rcases lemma_3_9 G σ hConn hAcyc hg0 hrk with
            hFig2 | ⟨hCyc, hUnbal, h0⟩ | hCanon | ⟨hJoin, h0⟩ | h555
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hFig2)))))
        · exact Or.inr (Or.inl ⟨hCyc, Or.inr ⟨hUnbal, h0⟩⟩)
        · by_cases hCyc : IsCycleGraph G
          · have hcard := (isCycleGraph_girth hCyc).2
            have hUnbal : ¬ IsSignedBalanced G σ := by
              intro hBal
              have hr2 := lemma_2_2_a G σ hCyc hBal
              rw [← hcard] at hr2
              simp only [hg0, ↓reduceIte] at hr2
              omega
            exact Or.inr (Or.inl ⟨hCyc, Or.inr ⟨hUnbal, hg0⟩⟩)
          · obtain ⟨hEv, hF⟩ := (lemma_3_7 G σ hCanon hCyc).mp hrk
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hCanon, hEv, hF⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hJoin, h0⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h555)))))))
    · rcases lemma_3_4 G σ hConn hAcyc hrk hOdd with hCyc | hTri
      · exact Or.inl hCyc
      · exact Or.inr (Or.inr (Or.inl hTri))
  · rintro (⟨hCyc, hOdd⟩ | ⟨hCyc, ⟨hBal, hg2⟩ | ⟨hUnbal, hg0⟩⟩ | ⟨hTri, hg3⟩ |
        ⟨hCanon, hEv, hF⟩ | (⟨hJoin, hg2⟩ | ⟨hJoin, hg0⟩) | ⟨hg4, S, instS, hRed, hFig⟩ |
        (⟨hg8, ⟨e⟩, hBal⟩ | ⟨hg6, ⟨e⟩, hUnbal⟩) | ⟨hg6, ⟨e⟩, hUnbal⟩)
    · have hcard := (isCycleGraph_girth hCyc).2
      rcases hOdd with ⟨k, hk⟩
      by_cases hbal : IsSignedBalanced G σ
      · rw [lemma_2_2_a G σ hCyc hbal]; simp [show Fintype.card V % 4 ≠ 0 by omega, hcard]
      · rw [lemma_2_2_b G σ hCyc hbal]; simp [show Fintype.card V % 4 ≠ 2 by omega, hcard]
    · have hcard := (isCycleGraph_girth hCyc).2
      rw [lemma_2_2_a G σ hCyc hBal]; simp [show Fintype.card V % 4 ≠ 0 by omega, hcard]
    · have hcard := (isCycleGraph_girth hCyc).2
      rw [lemma_2_2_b G σ hCyc hUnbal]; simp [show Fintype.card V % 4 ≠ 2 by omega, hcard]
    · have h3 := hTri.three_le_card
      rw [(lemma_2_4_b G σ hConn (by omega)).mpr hTri, hg3]
    · have hNotCyc := inCanonicalF1_or_F2_not_isCycleGraph hF
      exact (lemma_3_7 G σ hCanon hNotCyc).mpr ⟨hEv, hF⟩
    · exact signedRank_cycleJoinedStarGraph hJoin (by simpa using hg2)
    · exact signedRank_cycleJoinedStarGraph hJoin (by simpa using hg0)
    · rw [isReducedSubgraph_def] at hRed
      rw [isSwitchingEquivFigure2ExceptG1_def] at hFig
      rcases hFig with ⟨i, _, hi⟩
      rw [← @ReducesTo.signedRank_eq V _ G σ S hRed.1 instS,
        @IsSwitchingEquiv.signedRank_eq S _ instS _ _ _ _ _ hi, figure2_signedRank, hg4]
    · have hsw := switching_push_iso (σ := σ) e
      have hBal' := hsw.isSignedBalanced_iff.mp hBal
      rw [hsw.signedRank_eq, (lemma_3_6_a_555 _).mpr hBal', hg8]
    · have hsw := switching_push_iso (σ := σ) e
      have hUnbal' := (hsw.allCyclesOfLengthUnbalanced_iff 6).mp hUnbal
      rw [hsw.signedRank_eq, (lemma_3_6_a_535 _).mpr hUnbal', hg6]
    · have hsw := switching_push_iso (σ := σ) e
      have hUnbal' := (hsw.allCyclesOfLengthUnbalanced_iff 6).mp hUnbal
      rw [hsw.signedRank_eq, (lemma_3_6_b _).mpr hUnbal', hg6]

end MainResults

/-! ### 3. Joint Non-Vacuity Witnesses for All Branches of Theorem 3.10 -/

section NonVacuity

private lemma attachPendants_connected {W : Type*} {B : SimpleGraph W}
    (hB : B.Connected) (count : W → ℕ) : (B.attachPendants count).Connected := by
  let f : B →g B.attachPendants count :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h }
  obtain ⟨w₀⟩ := hB.nonempty
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨Sum.inl w₀⟩ }
  have hReach : ∀ z : W ⊕ Σ w : W, Fin (count w),
      (B.attachPendants count).Reachable (Sum.inl w₀) z := by
    rintro (w | p)
    · exact (hB w₀ w).map f
    · have hadj : (B.attachPendants count).Adj (Sum.inl p.1) (Sum.inr p) :=
        (attachPendants_adj_inl_inr B count p.1 p).mpr rfl
      exact ((hB w₀ p.1).map f).trans hadj.reachable
  exact (hReach a).symm.trans (hReach b)

private def pullCycleJoinedWalk {g k : ℕ} :
    ∀ (n : ℕ) {x y : Fin g ⊕ (Unit ⊕ Fin k)} (w : (cycleJoinedStarGraph g k).Walk x y)
      {u v : Fin g}, w.length = n → x = Sum.inl u → y = Sum.inl v →
      (∀ z ∈ w.support, ∃ r : Fin g, z = Sum.inl r) →
      { q : (SimpleGraph.cycleGraph g).Walk u v //
        q.length = w.length ∧ q.support.map Sum.inl = w.support ∧
        q.edges.map (Sym2.map Sum.inl) = w.edges }
  | 0, _, _, .nil, u, v, _, hx, hy, _ => by
    subst hx
    cases Sum.inl.inj hy
    exact ⟨.nil, rfl, rfl, rfl⟩
  | 0, _, _, .cons _ _, _, _, hlen, _, _, _ => by simp at hlen
  | n + 1, _, _, .nil, _, _, hlen, _, _, _ => by simp at hlen
  | n + 1, _, _, @Walk.cons _ _ _ y₀ _ hadj rest, u, v, hlen, hx, hy, hsupp => by
    subst hx
    cases y₀ with
    | inl r =>
      have hadjC : (SimpleGraph.cycleGraph g).Adj u r :=
        (cycleJoinedStarGraph_adj_inl_inl g k u r).mp hadj
      have hlen' : rest.length = n := by simpa using hlen
      obtain ⟨q, hql, hqs, hqe⟩ := pullCycleJoinedWalk n rest hlen' rfl hy fun z hz ↦
        hsupp z (List.mem_cons_of_mem _ hz)
      exact ⟨.cons hadjC q, by simp [hql], by simp [hqs], by simp [hqe]⟩
    | inr p =>
      exact False.elim <| by
        have hmem : (Sum.inr p : Fin g ⊕ (Unit ⊕ Fin k)) ∈ (Walk.cons hadj rest).support :=
          Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ rest.start_mem_support
        rcases hsupp (Sum.inr p) hmem with ⟨r, hr⟩
        cases hr

private lemma pullCycleJoinedWalk_isCycle {g k : ℕ} {a : Fin g}
    {w : (cycleJoinedStarGraph g k).Walk (Sum.inl a) (Sum.inl a)} (hw : w.IsCycle)
    (hsupp : ∀ z ∈ w.support, ∃ r : Fin g, z = Sum.inl r) :
    ∃ q : (SimpleGraph.cycleGraph g).Walk a a, q.IsCycle ∧ q.length = w.length := by
  obtain ⟨q, hql, hqs, hqe⟩ := pullCycleJoinedWalk w.length w rfl rfl rfl hsupp
  refine ⟨q, ?_, hql⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨List.Nodup.of_map (Sym2.map Sum.inl) (hqe ▸ hw.isTrail.edges_nodup), ?_, ?_⟩
  · intro hq0
    have hl : q.length = 0 := by simp [hq0]
    have h3 : 3 ≤ w.length := hw.three_le_length
    omega
  · refine List.Nodup.of_map (Sum.inl : Fin g → Fin g ⊕ (Unit ⊕ Fin k)) ?_
    rw [List.map_tail, hqs]
    exact hw.support_nodup

private lemma cycleJoinedStarGraph_connected_and_girth {g k : ℕ} (hg : 3 ≤ g) :
    (cycleJoinedStarGraph g k).Connected ∧ ¬ (cycleJoinedStarGraph g k).IsAcyclic ∧
      (cycleJoinedStarGraph g k).girth = g := by
  classical
  let f : SimpleGraph.cycleGraph g →g cycleJoinedStarGraph g k :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ (cycleJoinedStarGraph_adj_inl_inl g k _ _).mpr h }
  have hCg : (SimpleGraph.cycleGraph g).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    exact connected_cycleGraph_add_one
  have hConn : (cycleJoinedStarGraph g k).Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨Sum.inl ⟨0, by omega⟩⟩ }
    have hReach : ∀ z : Fin g ⊕ (Unit ⊕ Fin k),
        (cycleJoinedStarGraph g k).Reachable (Sum.inl ⟨0, by omega⟩) z := by
      rintro (u | (⟨⟩ | j))
      · exact (hCg ⟨0, by omega⟩ u).map f
      · exact Adj.reachable ((cycleJoinedStarGraph_adj_inl_center g k ⟨0, by omega⟩).mpr rfl)
      · have h0 : (cycleJoinedStarGraph g k).Adj (Sum.inl ⟨0, by omega⟩)
            (Sum.inr (Sum.inl ())) :=
          (cycleJoinedStarGraph_adj_inl_center g k ⟨0, by omega⟩).mpr rfl
        have hj : (cycleJoinedStarGraph g k).Adj (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr j)) := by
          rw [cycleJoinedStarGraph_adj_inr_inr]
          simp [SimpleGraph.starGraph_adj]
        exact h0.reachable.trans hj.reachable
    exact (hReach a).symm.trans (hReach b)
  have hCg_na := (cycleGraph_girth hg).1
  have hna : ¬ (cycleJoinedStarGraph g k).IsAcyclic := fun hA ↦
    hCg_na fun u c hc ↦ hA (c.map f) (hc.map Sum.inl_injective)
  have hle : (cycleJoinedStarGraph g k).girth ≤ g := by
    obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr hCg_na
    rw [(cycleGraph_girth hg).2] at hlen
    exact ((hc.map (f := f) Sum.inl_injective).girth_le_length).trans
      (by simpa using hlen.symm.le)
  have hge : g ≤ (cycleJoinedStarGraph g k).girth := by
    obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
    rw [hlen]
    have hno_leaf : ∀ (j : Fin k), Sum.inr (Sum.inr j) ∉ c.support := fun j hj ↦ by
      have hdeg := two_le_degree_of_mem_cycle_support hc hj
      have hsub : ((cycleJoinedStarGraph g k).neighborFinset (Sum.inr (Sum.inr j))) ⊆
          {Sum.inr (Sum.inl ())} := fun w hw ↦ by
        rw [mem_neighborFinset] at hw
        rcases w with u | (_ | j')
        · exact False.elim (cycleJoinedStarGraph_adj_leaf_inl g k j u hw)
        · exact Finset.mem_singleton.mpr rfl
        · simp [SimpleGraph.starGraph_adj] at hw
      have hcard : (cycleJoinedStarGraph g k).degree (Sum.inr (Sum.inr j)) ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      omega
    have hno_ctr : Sum.inr (Sum.inl ()) ∉ c.support := fun hctr ↦ by
      obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ :
          ∃ w₁ w₂ : Fin g ⊕ (Unit ⊕ Fin k), w₁ ≠ w₂ ∧ w₁ ∈ c.support ∧ w₂ ∈ c.support ∧
            (cycleJoinedStarGraph g k).Adj (Sum.inr (Sum.inl ())) w₁ ∧
            (cycleJoinedStarGraph g k).Adj (Sum.inr (Sum.inl ())) w₂ := by
        have hcrot := hc.rotate hctr
        cases hcr : c.rotate (Sum.inr (Sum.inl ())) hctr with
        | nil => exact False.elim (hcrot.ne_nil hcr)
        | @cons _ w₁ _ hw₁ p =>
          have hplen : 2 ≤ p.length := by
            have := hcrot.three_le_length
            rw [hcr, Walk.length_cons] at this
            omega
          cases hpr : p.reverse with
          | nil =>
            have h0 := congrArg Walk.length hpr
            rw [Walk.length_reverse, Walk.length_nil] at h0
            omega
          | @cons _ w₂ _ hw₂ q =>
            have hne : w₁ ≠ w₂ := fun heq ↦ by
              have hed2 : s(Sum.inr (Sum.inl ()), w₂) ∈ p.edges := by
                rw [← List.mem_reverse, ← Walk.edges_reverse, hpr]
                exact .head _
              have hnod := hcrot.edges_nodup
              rw [hcr, Walk.edges_cons, List.nodup_cons] at hnod
              exact hnod.1 (heq ▸ hed2)
            have hw₁m : w₁ ∈ c.support := by
              rw [← c.mem_support_rotate_iff _ hctr, hcr, Walk.support_cons]
              exact List.mem_cons_of_mem _ p.start_mem_support
            have hw₂m : w₂ ∈ c.support := by
              rw [← c.mem_support_rotate_iff _ hctr, hcr, Walk.support_cons]
              refine List.mem_cons_of_mem _ ?_
              rw [← List.mem_reverse, ← Walk.support_reverse, hpr, Walk.support_cons]
              exact List.mem_cons_of_mem _ q.start_mem_support
            exact ⟨w₁, w₂, hne, hw₁m, hw₂m, hw₁, hw₂⟩
      rcases hw₂ with ⟨hw₂m, had₁, had₂⟩
      rcases w₁ with u₁ | (_ | j₁) <;> rcases w₂ with u₂ | (_ | j₂)
      · have h1 : u₁.1 = 0 := (cycleJoinedStarGraph_adj_center_inl g k u₁).mp had₁
        have h2 : u₂.1 = 0 := (cycleJoinedStarGraph_adj_center_inl g k u₂).mp had₂
        exact hne (congrArg Sum.inl (Fin.ext (h1.trans h2.symm)))
      · exact False.elim ((cycleJoinedStarGraph g k).loopless.irrefl _ had₂)
      · exact hno_leaf j₂ hw₂m
      · exact False.elim ((cycleJoinedStarGraph g k).loopless.irrefl _ had₁)
      · exact False.elim ((cycleJoinedStarGraph g k).loopless.irrefl _ had₁)
      · exact False.elim ((cycleJoinedStarGraph g k).loopless.irrefl _ had₁)
      · exact hno_leaf j₁ hw₁
      · exact False.elim ((cycleJoinedStarGraph g k).loopless.irrefl _ had₂)
      · exact hno_leaf j₁ hw₁
    have hsupp : ∀ z ∈ c.support, ∃ u : Fin g, z = Sum.inl u := fun z hz ↦ by
      rcases z with u | (_ | j)
      · exact ⟨u, rfl⟩
      · exact False.elim (hno_ctr hz)
      · exact False.elim (hno_leaf j hz)
    obtain ⟨a₀, rfl⟩ := hsupp a c.start_mem_support
    obtain ⟨q, hqc, hql⟩ := pullCycleJoinedWalk_isCycle hc hsupp
    have hge' : (SimpleGraph.cycleGraph g).girth ≤ q.length := hqc.girth_le_length
    rw [(cycleGraph_girth hg).2, hql] at hge'
    exact hge'
  exact ⟨hConn, hna, le_antisymm hle hge⟩

private def witnessK112 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (2 ≤ u.1 ∧ 2 ≤ v.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨hv, hu⟩ ↦ h ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel witnessK112.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

private def witnessCycleUnbalSign (n : ℕ) [NeZero n] : Sym2 (Fin n) → ℤˣ :=
  fun ed ↦ if ed = s(0, ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) then -1 else 1

private lemma cycle4_unbal_witness :
    ¬ IsSignedBalanced (SimpleGraph.cycleGraph 4) (witnessCycleUnbalSign 4) := by
  intro hbal
  rw [isSignedBalanced_def] at hbal
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  let c : (SimpleGraph.cycleGraph 4).Walk 0 0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨{ edges_nodup := ?_ }, by dsimp only [c]; rintro ⟨⟩, ?_⟩
    · simp [c, Fin.ext_iff]
    · simp [c, Fin.ext_iff]
  have h1 := hbal c hc
  have s01 : witnessCycleUnbalSign 4 s(0, 1) = 1 := by decide
  have s12 : witnessCycleUnbalSign 4 s(1, 2) = 1 := by decide
  have s23 : witnessCycleUnbalSign 4 s(2, 3) = 1 := by decide
  have s30 : witnessCycleUnbalSign 4 s(3, 0) = -1 := by decide
  simp only [c, walkSign_cons, walkSign_nil, s01, s12, s23, s30] at h1
  cases h1

private lemma cycle6_unbal_witness :
    ¬ IsSignedBalanced (SimpleGraph.cycleGraph 6) (witnessCycleUnbalSign 6) := by
  intro hbal
  rw [isSignedBalanced_def] at hbal
  have h01 : (SimpleGraph.cycleGraph 6).Adj 0 1 := by decide
  have h12 : (SimpleGraph.cycleGraph 6).Adj 1 2 := by decide
  have h23 : (SimpleGraph.cycleGraph 6).Adj 2 3 := by decide
  have h34 : (SimpleGraph.cycleGraph 6).Adj 3 4 := by decide
  have h45 : (SimpleGraph.cycleGraph 6).Adj 4 5 := by decide
  have h50 : (SimpleGraph.cycleGraph 6).Adj 5 0 := by decide
  let c : (SimpleGraph.cycleGraph 6).Walk 0 0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil)))))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨{ edges_nodup := ?_ }, by dsimp only [c]; rintro ⟨⟩, ?_⟩
    · simp [c, Fin.ext_iff]
    · simp [c, Fin.ext_iff]
  have h1 := hbal c hc
  have s01 : witnessCycleUnbalSign 6 s(0, 1) = 1 := by decide
  have s12 : witnessCycleUnbalSign 6 s(1, 2) = 1 := by decide
  have s23 : witnessCycleUnbalSign 6 s(2, 3) = 1 := by decide
  have s34 : witnessCycleUnbalSign 6 s(3, 4) = 1 := by decide
  have s45 : witnessCycleUnbalSign 6 s(4, 5) = 1 := by decide
  have s50 : witnessCycleUnbalSign 6 s(5, 0) = -1 := by decide
  simp only [c, walkSign_cons, walkSign_nil, s01, s12, s23, s34, s45, s50] at h1
  cases h1

private def witnessSigma535 : Sym2 (ThetaVert 5 3 5) → ℤˣ :=
  fun ed ↦
    if ed = s(Sum.inl 1, Sum.inr (Sum.inl 2)) ∨
       ed = s(Sum.inl 1, Sum.inr (Sum.inr (Sum.inr 2)))
    then -1 else 1

private lemma theta535_adj_eval (u v : ThetaVert 5 3 5) :
    (thetaGraph 5 3 5).Adj u v ↔
      s(u, v) ∈ ([s(.inl 0, .inr (.inl 0)), s(.inr (.inl 0), .inr (.inl 1)),
        s(.inr (.inl 1), .inr (.inl 2)), s(.inr (.inl 2), .inl 1),
        s(.inl 0, .inr (.inr (.inl 0))), s(.inr (.inr (.inl 0)), .inl 1),
        s(.inl 0, .inr (.inr (.inr 0))), s(.inr (.inr (.inr 0)), .inr (.inr (.inr 1))),
        s(.inr (.inr (.inr 1)), .inr (.inr (.inr 2))), s(.inr (.inr (.inr 2)), .inl 1)] :
        List (Sym2 (ThetaVert 5 3 5))) := by
  rcases u with i | (a | a | a) <;> rcases v with j | (b | b | b) <;> (try fin_cases i) <;>
    (try fin_cases a) <;> (try fin_cases j) <;> (try fin_cases b) <;>
    simp only [thetaGraph_adj, thetaStrandAdj_inl_inr, thetaStrandAdj_inr_inl,
      thetaStrandAdj_inr_inr] <;> decide

private lemma theta535_witness_all_unbal :
    AllCyclesOfLengthUnbalanced (thetaGraph 5 3 5) witnessSigma535 6 := by
  rw [← lemma_3_6_a_535]
  let val (f : Fin 3 → ℝ) : ThetaVert 5 3 5 → ℝ :=
    Sum.elim ![f 0, -f 0]
      (Sum.elim ![f 1, -f 0, -f 1]
        (Sum.elim ![f 2] ![-f 1 - f 2, -f 0, f 1 + f 2]))
  have hsum_expand (x : ThetaVert 5 3 5 → ℝ) (v : ThetaVert 5 3 5) :
      signedAdjLin (thetaGraph 5 3 5) witnessSigma535 x v =
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inl 0) * x (Sum.inl 0) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inl 1) * x (Sum.inl 1) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 0)) *
          x (Sum.inr (Sum.inl 0)) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 1)) *
          x (Sum.inr (Sum.inl 1)) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 2)) *
          x (Sum.inr (Sum.inl 2)) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inl 0))) *
          x (Sum.inr (Sum.inr (Sum.inl 0))) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 0))) *
          x (Sum.inr (Sum.inr (Sum.inr 0))) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 1))) *
          x (Sum.inr (Sum.inr (Sum.inr 1))) +
        signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 2))) *
          x (Sum.inr (Sum.inr (Sum.inr 2))) := by
    rw [signedAdjLin_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_three]
    ring
  have hker_val (f : Fin 3 → ℝ) :
      val f ∈ LinearMap.ker (signedAdjLin (thetaGraph 5 3 5) witnessSigma535) := by
    ext v
    rw [Pi.zero_apply, hsum_expand]
    rcases v with i | (a | b | c)
    · fin_cases i <;>
        simp [theta535_adj_eval, witnessSigma535, val, Fin.reduceEq]
    · fin_cases a <;>
        simp [theta535_adj_eval, witnessSigma535, val, Fin.reduceEq]
    · fin_cases b
      simp [theta535_adj_eval, witnessSigma535, val, Fin.reduceEq]
    · fin_cases c <;>
        simp [theta535_adj_eval, witnessSigma535, val, Fin.reduceEq]
  let equiv : LinearMap.ker (signedAdjLin (thetaGraph 5 3 5) witnessSigma535) ≃ₗ[ℝ]
      (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x.1 (Sum.inl 0), x.1 (Sum.inr (Sum.inl 0)),
        x.1 (Sum.inr (Sum.inr (Sum.inl 0)))]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun f ↦ ⟨val f, hker_val f⟩
      left_inv := fun x ↦ by
        have eqAt (v : ThetaVert 5 3 5) :
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inl 0) * x.1 (Sum.inl 0) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inl 1) * x.1 (Sum.inl 1) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 0)) *
              x.1 (Sum.inr (Sum.inl 0)) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 1)) *
              x.1 (Sum.inr (Sum.inl 1)) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inl 2)) *
              x.1 (Sum.inr (Sum.inl 2)) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inl 0))) *
              x.1 (Sum.inr (Sum.inr (Sum.inl 0))) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 0))) *
              x.1 (Sum.inr (Sum.inr (Sum.inr 0))) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 1))) *
              x.1 (Sum.inr (Sum.inr (Sum.inr 1))) +
            signedAdjMatrix (thetaGraph 5 3 5) witnessSigma535 v (Sum.inr (Sum.inr (Sum.inr 2))) *
              x.1 (Sum.inr (Sum.inr (Sum.inr 2))) = 0 := by
          have h := congrFun x.2 v
          simp only [Pi.zero_apply] at h
          rwa [← hsum_expand x.1 v]
        have hb0 := eqAt (Sum.inr (Sum.inr (Sum.inl 0)))
        have ha1 := eqAt (Sum.inr (Sum.inl 1))
        have ha2 := eqAt (Sum.inr (Sum.inl 2))
        have hc1 := eqAt (Sum.inr (Sum.inr (Sum.inr 1)))
        have hc2 := eqAt (Sum.inr (Sum.inr (Sum.inr 2)))
        have hp0 := eqAt (Sum.inl 0)
        simp [theta535_adj_eval, witnessSigma535, Fin.reduceEq] at hb0 ha1 ha2
        simp [theta535_adj_eval, witnessSigma535, Fin.reduceEq] at hc1 hc2 hp0
        ext v
        rcases v with i | (a | b | c)
        · fin_cases i <;> simp [val]; linarith
        · fin_cases a <;> simp [val] <;> linarith
        · fin_cases b; simp [val]
        · fin_cases c <;> simp [val] <;> linarith
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have hnull : signedNullity (thetaGraph 5 3 5) witnessSigma535 = 3 := by
    rw [signedNullity_def, equiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hrn := signedRank_add_signedNullity (thetaGraph 5 3 5) witnessSigma535
  have hcard : Fintype.card (ThetaVert 5 3 5) = 9 := by decide
  omega

private def witnessSigmaT1 : Sym2 (Fin 10) → ℤˣ :=
  fun ed ↦ if ed = s(5, 0) ∨ ed = s(2, 7) then -1 else 1

private lemma tricyclicT1_adj_eval (u v : Fin 10) :
    tricyclicT1.Adj u v ↔
      s(u, v) ∈ ([s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0),
        s(0, 6), s(2, 7), s(4, 8), s(9, 6), s(9, 7), s(9, 8)] : List (Sym2 (Fin 10))) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma sum_fin_10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma tricyclicT1_witness_all_unbal :
    AllCyclesOfLengthUnbalanced tricyclicT1 witnessSigmaT1 6 := by
  rw [← lemma_3_6_b]
  let val (f : Fin 4 → ℝ) : Fin 10 → ℝ :=
    ![f 0, f 1, -f 0, -f 1 + f 3, f 0, f 2, -f 1 + f 2, f 3, f 1 - f 2 - f 3, -f 0]
  have hker_val (f : Fin 4 → ℝ) :
      val f ∈ LinearMap.ker (signedAdjLin tricyclicT1 witnessSigmaT1) := by
    ext u
    rw [Pi.zero_apply, signedAdjLin_apply, sum_fin_10]
    fin_cases u <;>
      simp [tricyclicT1_adj_eval, witnessSigmaT1, val, Fin.reduceEq]; ring
  let equiv : LinearMap.ker (signedAdjLin tricyclicT1 witnessSigmaT1) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x ↦ ![x.1 0, x.1 1, x.1 5, x.1 7]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      invFun := fun f ↦ ⟨val f, hker_val f⟩
      left_inv := fun x ↦ by
        have eqAt (u : Fin 10) := congrFun x.2 u
        simp only [Pi.zero_apply, signedAdjLin_apply, sum_fin_10] at eqAt
        have h0 := eqAt 0; have h1 := eqAt 1; have h2 := eqAt 2
        have h3 := eqAt 3; have h4 := eqAt 4; have h6 := eqAt 6
        simp [tricyclicT1_adj_eval, witnessSigmaT1, Fin.reduceEq] at h0 h1 h2
        simp [tricyclicT1_adj_eval, witnessSigmaT1, Fin.reduceEq] at h3 h4 h6
        ext u
        fin_cases u <;> simp [val] <;> linarith
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have hnull : signedNullity tricyclicT1 witnessSigmaT1 = 4 := by
    rw [signedNullity_def, equiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hrn := signedRank_add_signedNullity tricyclicT1 witnessSigmaT1
  rw [Fintype.card_fin] at hrn
  omega

private instance instDecidableRelFig2Adj (i : Fin 7) : DecidableRel (figure2Graph i).Adj :=
  fun u v ↦ instDecidableRelSpecGraphAdj (figure2Spec i).1 (figure2Spec i).2 u v

private lemma fig2_4_no_triangle :
    ¬ ∃ a b c : Fin (figure2Spec 4).1,
      (figure2Graph 4).Adj a b ∧ (figure2Graph 4).Adj b c ∧ (figure2Graph 4).Adj c a := by
  have hall : (List.finRange (figure2Spec 4).1).all (fun a ↦
      (List.finRange (figure2Spec 4).1).all (fun b ↦
        (List.finRange (figure2Spec 4).1).all (fun c ↦
          !(decide ((figure2Graph 4).Adj a b) &&
            decide ((figure2Graph 4).Adj b c) &&
            decide ((figure2Graph 4).Adj c a))))) = true := by
    decide
  rintro ⟨a, b, c, hab, hbc, hca⟩
  simp only [List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, forall_true_left] at hall
  rcases hall a b c with (h | h) | h <;> contradiction

private lemma fig2_4_cycle4 :
    ∃ (a : Fin (figure2Spec 4).1) (c : (figure2Graph 4).Walk a a),
      c.IsCycle ∧ c.length = 4 := by
  have had01 : (figure2Graph 4).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have had12 : (figure2Graph 4).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
  have had23 : (figure2Graph 4).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := by decide
  have had30 : (figure2Graph 4).Adj ⟨3, by decide⟩ ⟨0, by decide⟩ := by decide
  let c : (figure2Graph 4).Walk ⟨0, by decide⟩ ⟨0, by decide⟩ :=
    .cons had01 (.cons had12 (.cons had23 (.cons had30 .nil)))
  refine ⟨⟨0, by decide⟩, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨{ edges_nodup := ?_ }, by dsimp only [c]; rintro ⟨⟩, ?_⟩
  · simp [c, Fin.ext_iff]
  · simp [c, Fin.ext_iff]

/-- Concrete joint non-vacuity witnesses for all 8 branches (and subcases) of `theorem_3_10`. -/
theorem theorem_3_10_branch_witnesses :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCycleGraph G ∧ Odd (Fintype.card V)) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCycleGraph G ∧ IsSignedBalanced G σ ∧ G.girth % 4 = 2) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCycleGraph G ∧ ¬ IsSignedBalanced G σ ∧ G.girth % 4 = 0) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsSignedCompleteTripartite G σ ∧ G.girth = 3) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCanonicalUnicyclic G ∧ Even G.girth ∧ InCanonicalF1 G) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCanonicalUnicyclic G ∧ Even G.girth ∧ InCanonicalF2WithOddGaps G) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCycleJoinedToStar G σ G.girth false ∧ G.girth % 4 = 2) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      IsCycleJoinedToStar G σ G.girth true ∧ G.girth % 4 = 0) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      G.girth = 4 ∧ ∃ (S : Set V) (_ : Fintype S),
        IsReducedSubgraph G σ S ∧
        IsSwitchingEquivFigure2ExceptG1 (G.induce S) (induceSign σ S)) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      G.girth = 8 ∧ Nonempty (G ≃g thetaGraph 5 5 5) ∧ IsSignedBalanced G σ) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      G.girth = 6 ∧ Nonempty (G ≃g thetaGraph 5 3 5) ∧ AllCyclesOfLengthUnbalanced G σ 6) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth ∧
      G.girth = 6 ∧ Nonempty (G ≃g tricyclicT1) ∧ AllCyclesOfLengthUnbalanced G σ 6) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 3) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 3).Connected := connected_cycleGraph_add_one
    have hna := (cycleGraph_girth (by decide : 3 ≤ 3)).1
    have hodd : Odd (Fintype.card (Fin 3)) := ⟨1, by decide⟩
    exact ⟨Fin 3, inferInstance, SimpleGraph.cycleGraph 3, fun _ ↦ 1, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr (Or.inl ⟨hC, hodd⟩), hC, hodd⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 6) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 6).Connected := connected_cycleGraph_add_one
    have hcg := cycleGraph_girth (by decide : 3 ≤ 6)
    have hbal : IsSignedBalanced (SimpleGraph.cycleGraph 6) (fun _ ↦ 1) :=
      (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
    have hmod : (SimpleGraph.cycleGraph 6).girth % 4 = 2 := by rw [hcg.2]
    exact ⟨Fin 6, inferInstance, SimpleGraph.cycleGraph 6, fun _ ↦ 1, hconn, hcg.1,
      (theorem_3_10 _ _ hconn hcg.1).mpr (Or.inr (Or.inl ⟨hC, Or.inl ⟨hbal, hmod⟩⟩)),
      hC, hbal, hmod⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 4) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 4).Connected := connected_cycleGraph_add_one
    have hcg := cycleGraph_girth (by decide : 3 ≤ 4)
    have hunbal := cycle4_unbal_witness
    have hmod : (SimpleGraph.cycleGraph 4).girth % 4 = 0 := by rw [hcg.2]
    exact ⟨Fin 4, inferInstance, SimpleGraph.cycleGraph 4, witnessCycleUnbalSign 4, hconn, hcg.1,
      (theorem_3_10 _ _ hconn hcg.1).mpr (Or.inr (Or.inl ⟨hC, Or.inr ⟨hunbal, hmod⟩⟩)),
      hC, hunbal, hmod⟩
  · have hconn : witnessK112.Connected := by
      rw [connected_iff_exists_forall_reachable]
      exact ⟨0, fun v ↦ by fin_cases v <;> [exact .rfl; exact Adj.reachable (by decide);
        exact Adj.reachable (by decide); exact Adj.reachable (by decide)]⟩
    have htri : IsSignedCompleteTripartite witnessK112 (fun _ ↦ 1) := by
      rw [isSignedCompleteTripartite_def]
      refine ⟨{0}, {1}, {2, 3}, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, Or.inl rfl⟩,
        Set.disjoint_left.mpr (fun z h1 h2 ↦ by fin_cases z <;> simp at h1 h2),
        Set.disjoint_left.mpr (fun z h1 h2 ↦ by fin_cases z <;> simp at h1 h2),
        Set.disjoint_left.mpr (fun z h1 h2 ↦ by fin_cases z <;> simp at h1 h2),
        by ext x; fin_cases x <;> simp, ?_, ?_⟩
      · intro x y
        fin_cases x <;> fin_cases y <;> decide
      · intro P hP
        rcases hP with rfl | rfl | rfl
        · exact ⟨0, rfl, fun v hv hne ↦ absurd hv hne⟩
        · exact ⟨1, rfl, fun v hv hne ↦ absurd hv hne⟩
        · refine ⟨2, Or.inl rfl, fun v hv hne ↦ Or.inl ⟨?_, ?_⟩⟩
          · rcases hv with rfl | rfl
            · exact absurd rfl hne
            · ext w
              simp only [mem_posNeighborSet_iff]
              fin_cases w <;> decide
          · ext w
            simp only [mem_negNeighborSet_iff]
            simp
    obtain ⟨hna, hg3⟩ := htri.girth_eq_three
    exact ⟨Fin 4, inferInstance, witnessK112, fun _ ↦ 1, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr (Or.inr (Or.inr (Or.inl ⟨htri, hg3⟩))), htri, hg3⟩
  · let count : Fin 4 → ℕ := ![1, 0, 0, 0]
    let G := (SimpleGraph.cycleGraph 4).attachPendants count
    have hconn : G.Connected := attachPendants_connected connected_cycleGraph_add_one count
    have hg := attachPendants_girth (SimpleGraph.cycleGraph 4)
      (cycleGraph_girth (by decide : 3 ≤ 4)).1 count
    have hg4 : G.girth = 4 := hg.2.trans (cycleGraph_girth (by decide : 3 ≤ 4)).2
    have hCanon : IsCanonicalUnicyclic G :=
      (isCanonicalUnicyclic_def G).mpr ⟨4, by decide, count, ⟨Iso.refl⟩⟩
    have hEv : Even G.girth := ⟨2, by omega⟩
    have hF1 : InCanonicalF1 G :=
      (inCanonicalF1_def G).mpr ⟨4, by decide, count,
        ⟨0, by decide, fun u hu ↦ by fin_cases u <;> simp [count] at hu ⊢⟩, ⟨Iso.refl⟩⟩
    exact ⟨_, inferInstance, G, fun _ ↦ 1, hconn, hg.1,
      (theorem_3_10 _ _ hconn hg.1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCanon, hEv, Or.inl hF1⟩)))),
      hCanon, hEv, hF1⟩
  · let count : Fin 6 → ℕ := ![1, 0, 1, 0, 0, 0]
    let G := (SimpleGraph.cycleGraph 6).attachPendants count
    have hconn : G.Connected := attachPendants_connected connected_cycleGraph_add_one count
    have hg := attachPendants_girth (SimpleGraph.cycleGraph 6)
      (cycleGraph_girth (by decide : 3 ≤ 6)).1 count
    have hg6 : G.girth = 6 := hg.2.trans (cycleGraph_girth (by decide : 3 ≤ 6)).2
    have hCanon : IsCanonicalUnicyclic G :=
      (isCanonicalUnicyclic_def G).mpr ⟨6, by decide, count, ⟨Iso.refl⟩⟩
    have hEv : Even G.girth := ⟨3, by omega⟩
    have hoddG : HasConsecutiveOddGaps count := by
      rw [hasConsecutiveOddGaps_def]
      intro u d hd1 hdg hcu hcd hmid
      have hu02 : u = 0 ∨ u = 2 := by fin_cases u <;> simp [count] at hcu ⊢
      have hd' : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases hu02 with rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
        simp [count] at hcd <;> (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)
    have hF2 : InCanonicalF2WithOddGaps G :=
      (inCanonicalF2WithOddGaps_def G).mpr
        ⟨6, by decide, count, ⟨0, 2, by decide, by decide, by decide⟩, hoddG, ⟨Iso.refl⟩⟩
    exact ⟨_, inferInstance, G, fun _ ↦ 1, hconn, hg.1,
      (theorem_3_10 _ _ hconn hg.1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hCanon, hEv, Or.inr hF2⟩)))),
      hCanon, hEv, hF2⟩
  · let G := cycleJoinedStarGraph 6 1
    let σ : Sym2 (Fin 6 ⊕ (Unit ⊕ Fin 1)) → ℤˣ := fun ed ↦
      if ed = s(Sum.inl 0, Sum.inl 5) then -1 else 1
    obtain ⟨hconn, hna, hg6⟩ := cycleJoinedStarGraph_connected_and_girth (by decide : 3 ≤ 6)
    have hJoin : IsCycleJoinedToStar G σ G.girth false := by
      rw [isCycleJoinedToStar_def, hg6]
      refine ⟨by decide, 1, le_rfl, Iso.refl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : (fun ed : Sym2 (Fin 6) ↦ σ (ed.map fun u ↦ (Iso.refl (G := G)).symm (Sum.inl u))) =
          witnessCycleUnbalSign 6 := by
        funext ed
        induction ed using Sym2.ind with | _ a b =>
          change σ s(Sum.inl a, Sum.inl b) = witnessCycleUnbalSign 6 s(a, b)
          have h5 : (⟨6 - 1, Nat.sub_lt (NeZero.pos 6) one_pos⟩ : Fin 6) = 5 := rfl
          dsimp only [σ, witnessCycleUnbalSign]
          rw [h5]
          by_cases h : s(a, b) = s((0 : Fin 6), (5 : Fin 6))
          · have h' : s((Sum.inl a : Fin 6 ⊕ (Unit ⊕ Fin 1)), Sum.inl b) =
                s(Sum.inl 0, Sum.inl 5) := by
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
            simp only [h', h, ↓reduceIte]
          · have h' : s((Sum.inl a : Fin 6 ⊕ (Unit ⊕ Fin 1)), Sum.inl b) ≠
                s(Sum.inl 0, Sum.inl 5) := by
              intro heq
              apply h
              rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
                [rw [Sum.inl.inj ha, Sum.inl.inj hb];
                 rw [Sum.inl.inj ha, Sum.inl.inj hb, Sym2.eq_swap]]
            simp only [h', h, ↓reduceIte]
      rw [hEq]
      exact cycle6_unbal_witness
    have hmod : G.girth % 4 = 2 := by rw [hg6]
    exact ⟨_, inferInstance, G, σ, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hJoin, hmod⟩)))))),
      hJoin, hmod⟩
  · let G := cycleJoinedStarGraph 4 1
    obtain ⟨hconn, hna, hg4⟩ := cycleJoinedStarGraph_connected_and_girth (by decide : 3 ≤ 4)
    have hJoin : IsCycleJoinedToStar G (fun _ ↦ 1) G.girth true := by
      rw [isCycleJoinedToStar_def, hg4]
      refine ⟨by decide, 1, le_rfl, Iso.refl, ?_⟩
      simp only [↓reduceIte]
      exact (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
    have hmod : G.girth % 4 = 0 := by rw [hg4]
    exact ⟨_, inferInstance, G, fun _ ↦ 1, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hJoin, hmod⟩)))))),
      hJoin, hmod⟩
  · let G := figure2Graph 4
    let σ := figure2Sign 4
    have hconn : G.Connected := (figure2_connected_iff 4).mpr (by decide)
    have hno3 := fig2_4_no_triangle
    rcases fig2_4_cycle4 with ⟨a4, c4, hc4, hlen4⟩
    have hna : ¬ G.IsAcyclic := fun ha ↦ ha c4 hc4
    have hg_le : G.girth ≤ 4 := hc4.girth_le_length.trans hlen4.le
    have hg_ge : 4 ≤ G.girth := by
      by_contra hlt
      have hg3 : G.girth = 3 := by have := three_le_girth hna; omega
      obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
      have hc3 : c.length = 3 := by omega
      exact hno3 ⟨c.getVert 0, c.getVert 1, c.getVert 2,
        c.adj_getVert_succ (by omega), c.adj_getVert_succ (by omega), by
          have h := c.adj_getVert_succ (by omega : 2 < c.length)
          rw [show 2 + 1 = c.length by omega, Walk.getVert_length] at h
          rwa [Walk.getVert_zero]⟩
    have hg4 : G.girth = 4 := le_antisymm hg_le hg_ge
    let eUniv : G.induce Set.univ ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, trivial⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hRed : IsReducedSubgraph G σ Set.univ := by
      rw [isReducedSubgraph_def]
      refine ⟨ReducesTo.refl, ?_⟩
      rw [isMultipleFree_def]
      rintro ⟨x, _⟩ ⟨y, _⟩ hxy
      rcases (isMultiple_def _ _ _ _).mp hxy with ⟨hne, hN, k, hk⟩
      refine (isMultipleFree_def _ _).mp (figure2_isMultipleFree 4) x y
        ((isMultiple_def _ _ x y).mpr ⟨fun h ↦ hne (Subtype.ext h),
          Set.ext fun z ↦ by simpa using congrArg (⟨z, trivial⟩ ∈ ·) hN,
          k, fun z hz ↦ by simpa [induceSign_mk] using hk ⟨z, trivial⟩ hz⟩)
    have hFig : IsSwitchingEquivFigure2ExceptG1 (G.induce Set.univ) (induceSign σ Set.univ) :=
      (isSwitchingEquivFigure2ExceptG1_def _ _).mpr ⟨4, by decide,
        (isSwitchingEquiv_def _ _ _ _).mpr ⟨eUniv, fun _ ↦ 1,
          fun _ _ _ ↦ by simp [induceSign_mk]; rfl⟩⟩
    exact ⟨_, inferInstance, G, σ, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hg4, Set.univ, inferInstance, hRed, hFig⟩)))))),
      hg4, Set.univ, inferInstance, hRed, hFig⟩
  · have hconn := thetaGraph_555_connected
    have hna := thetaGraph_555_not_isAcyclic
    have hg8 := thetaGraph_555_girth
    have hbal : IsSignedBalanced (thetaGraph 5 5 5) (fun _ ↦ 1) :=
      (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
    exact ⟨_, inferInstance, thetaGraph 5 5 5, fun _ ↦ 1, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inl ⟨hg8, ⟨Iso.refl⟩, hbal⟩)))))))),
      hg8, ⟨Iso.refl⟩, hbal⟩
  · have hconn := thetaGraph_535_connected
    have hna := thetaGraph_535_not_isAcyclic
    have hg6 := thetaGraph_535_girth
    have hunbal := theta535_witness_all_unbal
    exact ⟨_, inferInstance, thetaGraph 5 3 5, witnessSigma535, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Or.inr ⟨hg6, ⟨Iso.refl⟩, hunbal⟩)))))))),
      hg6, ⟨Iso.refl⟩, hunbal⟩
  · have hconn := tricyclicT1_connected
    have hna := tricyclicT1_not_isAcyclic
    have hg6 := tricyclicT1_girth
    have hunbal := tricyclicT1_witness_all_unbal
    exact ⟨Fin 10, inferInstance, tricyclicT1, witnessSigmaT1, hconn, hna,
      (theorem_3_10 _ _ hconn hna).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hg6, ⟨Iso.refl⟩, hunbal⟩))))))),
      hg6, ⟨Iso.refl⟩, hunbal⟩

end NonVacuity

end Papers.arxiv_2109_02830
