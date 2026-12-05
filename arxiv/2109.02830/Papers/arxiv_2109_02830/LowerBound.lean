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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2109_02830.CanonicalUnicyclic
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.PathCyclePendant
public import Papers.arxiv_2109_02830.SmallRank

/-!
# Lower Bounds and Extremal Girth-Rank Characterizations (Lemma 3.1 – Lemma 3.4)

Formalizes Lemma 3.1, Theorem 3.2, Lemma 3.3, and Lemma 3.4 from Section 3 of Yong Lu and Qi Wu,
*"The rank of a signed graph in terms of girth"* (`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.lemma_3_1`: neighborhood domination from rank proximity
  ($r(G, \sigma) \in \{r(H, \sigma), r(H, \sigma) + 1\}$).
* `Papers.arxiv_2109_02830.signedRank_cycle_union_single_neighbor`: exact rank of a shortest
  cycle extended by a vertex with a unique cycle neighbor.
* `Papers.arxiv_2109_02830.theorem_3_2_bound`, `theorem_3_2`,
  `theorem_3_2_branch_witnesses`: general lower bound $r(G, \sigma) \ge g - 2$, characterization
  of equality, and joint non-vacuity witnesses.
* `Papers.arxiv_2109_02830.lemma_3_3`: improved lower bound $r(G, \sigma) \ge g$ outside the
  three extremal cases of Theorem 3.2.
* `Papers.arxiv_2109_02830.IsSignedCompleteTripartite.girth_eq_three`, `lemma_3_4`: girth of
  complete tripartite graphs and classification of $r(G, \sigma) = g$ for odd girth $g$.

## Source correspondence

* Section 3, Lemma 3.1 (`\label{le:3.1}`), Theorem 3.2 (`\label{th:3.2}`), Lemma 3.3
  (`\label{le:3.3}`), and Lemma 3.4 (`\label{le:3.4}`), lines 202–269 of
  `The_rank_of_a_signed_graph_in_terms_of_girth.tex`, `arXiv:2109.02830v1`.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Lemma 3.1 and Cycle-Plus-One-Neighbor Rank Helper -/

section Helpers

private lemma signedRank_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedRank G₁ σ₁ = signedRank G₂ σ₂ :=
  IsSwitchingEquiv.signedRank_eq <| by
    rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩

private lemma walk_exists_step_pred {V : Type*} {G : SimpleGraph V} (P : V → Prop) {a b : V}
    (p : G.Walk a b) (ha : ¬ P a) (hb : P b) :
    ∃ u₁ u₂ : V, G.Adj u₁ u₂ ∧ ¬ P u₁ ∧ P u₂ := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy rest ih =>
    by_cases hy : P y
    · exact ⟨x, y, hxy, ha, hy⟩
    · exact ih hy hb

/-- **Lemma 3.1** (`\label{le:3.1}`, lines 202–207): if `(G, σ)` is connected and `H = G[S]` is a
nonempty induced subgraph with `signedRank G σ = signedRank H σ` or
`signedRank G σ = signedRank H σ + 1`, then every vertex outside `S` has a neighbor in `S`. -/
theorem lemma_3_1 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) {S : Set V} [Fintype S] (hS : S.Nonempty)
    (hr : signedRank G σ = signedRank (G.induce S) (induceSign σ S) ∨
      signedRank G σ = signedRank (G.induce S) (induceSign σ S) + 1) :
    ∀ u : V, u ∉ S → ∃ w ∈ S, G.Adj u w := by
  classical
  intro u huS
  by_contra hno
  let D₂ : V → Prop := fun x ↦ x ∉ S ∧ ¬ ∃ w ∈ S, G.Adj x w
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨p⟩ := hConn s₀ u
  obtain ⟨u₁, u₂, hadj, hnotD1, hD2⟩ :=
    walk_exists_step_pred D₂ p (fun h ↦ h.1 hs₀) ⟨huS, hno⟩
  have hu₁S : u₁ ∉ S := fun hmem ↦ hD2.2 ⟨u₁, hmem, hadj.symm⟩
  have hu₁_nbr : ∃ w ∈ S, G.Adj u₁ w := by
    by_contra hno1
    exact hnotD1 ⟨hu₁S, hno1⟩
  have hne12 : u₁ ≠ u₂ := hadj.ne
  let T : Set V := S ∪ {u₁, u₂}
  let _ : Fintype T := Fintype.ofFinite T
  let u₁T : T := ⟨u₁, Or.inr (Or.inl rfl)⟩
  let u₂T : T := ⟨u₂, Or.inr (Or.inr rfl)⟩
  have hu₂_uniq : ∀ w : T, (G.induce T).Adj u₂T w ↔ w = u₁T := fun w ↦ by
    constructor
    · intro hwt
      rcases w with ⟨w₀, hw₀ | hw₀ | hw₀⟩
      · exact False.elim (hD2.2 ⟨w₀, hw₀, hwt⟩)
      · exact Subtype.ext hw₀
      · rw [Set.mem_singleton_iff] at hw₀
        have hwt' : G.Adj u₂ w₀ := hwt
        rw [hw₀] at hwt'
        exact False.elim (G.loopless.irrefl u₂ hwt')
    · intro hw
      rw [hw]
      exact hadj.symm
  have h23 := lemma_2_3 (G.induce T) (induceSign σ T) hu₂_uniq
  let e : (G.induce T).induce ({u₂T, u₁T}ᶜ : Set T) ≃g G.induce S :=
    { toFun := fun z ↦ ⟨z.1.1, by
        rcases z with ⟨⟨z₀, hS' | h12⟩, hz⟩
        · exact hS'
        · exfalso
          rcases h12 with rfl | rfl
          · exact hz (Or.inr rfl)
          · exact hz (Or.inl rfl)⟩
      invFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, fun hmem ↦ by
        rcases hmem with h2 | h1
        · have hz2 : z.1 = u₂ := congrArg (Subtype.val : T → V) h2
          exact hD2.1 (hz2 ▸ z.2)
        · have hz1 : z.1 = u₁ := congrArg (Subtype.val : T → V) h1
          exact hu₁S (hz1 ▸ z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso : signedRank ((G.induce T).induce ({u₂T, u₁T}ᶜ : Set T))
      (induceSign (induceSign σ T) ({u₂T, u₁T}ᶜ : Set T)) =
      signedRank (G.induce S) (induceSign σ S) :=
    signedRank_eq_of_iso e fun _ _ _ ↦ by
      simp only [induceSign_mk]
      rfl
  have hmono := lemma_2_8 G σ T
  rw [h23, hiso] at hmono
  omega

theorem cycleGraph_induce_compl_iso {g : ℕ} (hg : 3 ≤ g) (u₀ : Fin g) :
    Nonempty ((cycleGraph g).induce ({u₀}ᶜ : Set (Fin g)) ≃g pathGraph (g - 1)) := by
  have hg1 : 0 < g := by omega
  let f : Fin (g - 1) → ({u₀}ᶜ : Set (Fin g)) := fun i ↦
    ⟨⟨(u₀.1 + (i.1 + 1)) % g, Nat.mod_lt _ hg1⟩, by
      intro hmem
      have hv : (u₀.1 + (i.1 + 1)) % g = u₀.1 := congrArg Fin.val hmem
      have hi := i.2; have hu := u₀.2
      by_cases hlt : u₀.1 + (i.1 + 1) < g
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega⟩
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hv : (u₀.1 + (i.1 + 1)) % g = (u₀.1 + (j.1 + 1)) % g := congrArg (fun x ↦ x.1.1) hij
    have hi := i.2; have hj := j.2; have hu := u₀.2
    have hmod (a : ℕ) (ha : a < g - 1) : (u₀.1 + (a + 1)) % g =
        if u₀.1 + (a + 1) < g then u₀.1 + (a + 1) else u₀.1 + (a + 1) - g := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod i.1 hi, hmod j.1 hj] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hfsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    have hne : v.1 ≠ u₀.1 := fun h ↦ hv (Fin.ext h)
    let d := if u₀.1 < v.1 then v.1 - u₀.1 else g + v.1 - u₀.1
    have hd : 1 ≤ d ∧ d ≤ g - 1 := by
      have hvlt := v.2; have hult := u₀.2
      dsimp only [d]; split_ifs <;> omega
    refine ⟨⟨d - 1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    change (u₀.1 + (d - 1 + 1)) % g = v.1
    have hult := u₀.2; have hvlt := v.2
    dsimp only [d]; split_ifs with hlt
    · rw [show u₀.1 + (v.1 - u₀.1 - 1 + 1) = v.1 by omega, Nat.mod_eq_of_lt hvlt]
    · rw [show u₀.1 + (g + v.1 - u₀.1 - 1 + 1) = v.1 + g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
  refine ⟨({
    toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    map_rel_iff' := fun {i j} ↦ by
      rw [pathGraph_adj]
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      change (cycleGraph ((m + 1) + 2)).Adj (f i).1 (f j).1 ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
      rw [cycleGraph_adj]
      have hdiff (a b : Fin (m + 3 - 1)) : (f a).1 - (f b).1 = 1 ↔ b.1 + 1 = a.1 := by
        have hval : ((f a).1 : Fin (m + 3)) = u₀ + ⟨a.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        have hvalb : ((f b).1 : Fin (m + 3)) = u₀ + ⟨b.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        rw [hval, hvalb, sub_eq_iff_eq_add', eq_comm, Fin.ext_iff]
        have ha := a.2; have hb := b.2
        simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_add_mod, Nat.add_assoc u₀.1]
        have hmod3 (x : ℕ) (hx : x ≤ m + 3) :
            (u₀.1 + x) % (m + 3) = if u₀.1 + x < m + 3 then u₀.1 + x else u₀.1 + x - (m + 3) := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod3 (b.1 + 1 + 1) (by omega), hmod3 (a.1 + 1) (by omega)]
        split_ifs <;> omega
      rw [hdiff j i, hdiff i j]
      exact or_comm
  } : pathGraph (g - 1) ≃g (cycleGraph g).induce ({u₀}ᶜ : Set (Fin g))).symm⟩

/-- Exact rank of a shortest cycle `C` augmented with a vertex `u ∉ V(C)` having a unique
neighbor `w ∈ V(C)`: `G.girth + 1` for odd `G.girth`, and `G.girth` for even `G.girth`. -/
theorem signedRank_cycle_union_single_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    (σ : Sym2 V → ℤˣ) (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth) {u w : V} (hu : u ∉ c.support) (hw : w ∈ c.support)
    (hAdj : ∀ z ∈ c.support, G.Adj u z ↔ z = w) [Fintype ({v : V | v ∈ c.support ∨ v = u})] :
    signedRank (G.induce {v : V | v ∈ c.support ∨ v = u})
      (induceSign σ {v : V | v ∈ c.support ∨ v = u}) =
      (if Odd G.girth then G.girth + 1 else G.girth) := by
  classical
  have hg : 3 ≤ G.girth := three_le_girth hAcyc
  let S : Set V := {v : V | v ∈ c.support ∨ v = u}
  let H := G.induce S
  let uS : S := ⟨u, Or.inr rfl⟩
  let wS : S := ⟨w, Or.inl hw⟩
  have hu_uniq : ∀ z : S, H.Adj uS z ↔ z = wS := fun z ↦ by
    rcases z with ⟨z₀, hz₀ | hz₀⟩
    · constructor
      · intro hadj
        exact Subtype.ext ((hAdj z₀ hz₀).mp hadj)
      · intro heq
        exact (hAdj z₀ hz₀).mpr (congrArg Subtype.val heq)
    · change G.Adj u z₀ ↔ (⟨z₀, Or.inr hz₀⟩ : S) = ⟨w, Or.inl hw⟩
      rw [Subtype.ext_iff]
      dsimp only
      have hzu : z₀ = u := hz₀
      rw [hzu]
      refine iff_of_false (G.loopless.irrefl u) fun huw ↦ hu ?_
      rw [huw]
      exact hw
  have h23 := lemma_2_3 H (induceSign σ S) hu_uniq
  let SC : Set V := {v : V | v ∈ c.support}
  let _ : Fintype SC := Fintype.ofFinite SC
  let wC : SC := ⟨w, hw⟩
  let _ : Fintype ({wC}ᶜ : Set SC) := Fintype.ofFinite _
  let e₁ : H.induce ({uS, wS}ᶜ : Set S) ≃g (G.induce SC).induce ({wC}ᶜ : Set SC) :=
    { toFun := fun z ↦ ⟨⟨z.1.1, by
        rcases z with ⟨⟨z₀, hmem | hzu⟩, hz⟩
        · exact hmem
        · exact False.elim (hz (Or.inl (Subtype.ext hzu)))⟩, fun hw' ↦
        z.2 (Or.inr (Subtype.ext (congrArg (Subtype.val : SC → V) hw')))⟩
      invFun := fun z ↦ ⟨⟨z.1.1, Or.inl z.1.2⟩, fun hmem ↦ by
        rcases hmem with hu' | hw'
        · have hzu : z.1.1 = u := congrArg (Subtype.val : S → V) hu'
          exact hu (hzu ▸ z.1.2)
        · exact z.2 (Subtype.ext (congrArg (Subtype.val : S → V) hw'))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rcases shortest_cycle_isCycleGraph hAcyc hc hlen with ⟨eC⟩
  let e₂ : (G.induce SC).induce ({wC}ᶜ : Set SC) ≃g
      (cycleGraph G.girth).induce ({eC wC}ᶜ : Set (Fin G.girth)) :=
    { toFun := fun z ↦ ⟨eC z.1, fun hw' ↦ z.2 (eC.injective hw')⟩
      invFun := fun z ↦ ⟨eC.symm z.1, fun hw' ↦ z.2 (by
        have h := congrArg eC hw'
        simpa using h)⟩
      left_inv := fun z ↦ Subtype.ext (eC.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (eC.apply_symm_apply z.1)
      map_rel_iff' := fun {a b} ↦ eC.map_rel_iff }
  rcases cycleGraph_induce_compl_iso hg (eC wC) with ⟨e₃⟩
  let e := (e₁.trans e₂).trans e₃
  let σ' : Sym2 (Fin (G.girth - 1)) → ℤˣ := fun ed ↦
    induceSign (induceSign σ S) ({uS, wS}ᶜ : Set S) (ed.map e.symm)
  have hiso : signedRank (H.induce ({uS, wS}ᶜ : Set S))
      (induceSign (induceSign σ S) ({uS, wS}ᶜ : Set S)) =
      signedRank (pathGraph (G.girth - 1)) σ' :=
    signedRank_eq_of_iso e fun a b _ ↦ by
      change induceSign (induceSign σ S) ({uS, wS}ᶜ : Set S)
          (Sym2.map e.symm (Sym2.map e s(a, b))) =
        induceSign (induceSign σ S) ({uS, wS}ᶜ : Set S) s(a, b)
      rw [Sym2.map_map]; simp
  rw [h23, hiso, lemma_2_1_pathGraph (G.girth - 1) (by omega) σ']
  by_cases hodd : Odd G.girth
  · rcases id hodd with ⟨k, hk⟩
    have hev : ¬ Odd (G.girth - 1) := by
      intro ⟨m, hm⟩
      omega
    simp only [hodd, ite_true, hev, ite_false]
    omega
  · have hodd1 : Odd (G.girth - 1) := by
      rcases Nat.even_or_odd G.girth with ⟨k, hk⟩ | h
      · exact ⟨k - 1, by omega⟩
      · exact False.elim (hodd h)
    simp only [hodd, ite_false, hodd1, ite_true]
    omega

end Helpers

/-! ### 2. Theorem 3.2 and Lemmas 3.3 – 3.4 -/

section Bounds

private lemma induce_univ_iso_switching {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) {S : Set V} [Fintype S] (hS : S = Set.univ) :
    IsSwitchingEquiv G σ (G.induce S) (induceSign σ S) ∧
    (IsCycleGraph G ↔ IsCycleGraph (G.induce S)) := by
  let e : G ≃g G.induce S :=
    { toFun := fun v ↦ ⟨v, hS ▸ Set.mem_univ v⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨?_, ?_⟩
  · rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ _ ↦ by simp [induceSign_mk]; rfl⟩
  · rw [isCycleGraph_def, isCycleGraph_def, Fintype.card_congr e.toEquiv]
    exact ⟨fun ⟨hn, ⟨e'⟩⟩ ↦ ⟨hn, ⟨e.symm.trans e'⟩⟩, fun ⟨hn, ⟨e'⟩⟩ ↦ ⟨hn, ⟨e.trans e'⟩⟩⟩

private lemma exists_unique_or_two_neighbors {V : Type*} {G : SimpleGraph V}
    (S : Set V) {u : V} (hex : ∃ w ∈ S, G.Adj u w) :
    (∃ w ∈ S, ∀ z ∈ S, G.Adj u z ↔ z = w) ∨
    (∃ x y : V, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y) := by
  rcases hex with ⟨w, hwS, huw⟩
  by_cases huniq : ∀ z ∈ S, G.Adj u z → z = w
  · exact Or.inl ⟨w, hwS, fun z hzS ↦ ⟨huniq z hzS, fun hzw ↦ hzw ▸ huw⟩⟩
  · push Not at huniq
    rcases huniq with ⟨z, hzS, huz, hzw⟩
    exact Or.inr ⟨w, z, hwS, hzS, hzw.symm, huw, huz⟩

private lemma three_le_card_of_shortest_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hAcyc : ¬ G.IsAcyclic) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
  have hcard := (shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm).2
  rw [Fintype.card_eq_nat_card] at hcard
  have hg3 := three_le_girth hAcyc
  have hle : Nat.card {v : V | v ∈ c.support} ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card (α := V)]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

private lemma shortest_cycle_unique_neighbor_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth) {u : V} (hu : u ∉ c.support)
    (h1 : ∃ w ∈ c.support, ∀ z ∈ c.support, G.Adj u z ↔ z = w) :
    (if Odd G.girth then G.girth + 1 else G.girth) ≤ signedRank G σ := by
  classical
  rcases h1 with ⟨w, hw, hAdj⟩
  let _ : Fintype ({v : V | v ∈ c.support ∨ v = u}) := Fintype.ofFinite _
  rw [← signedRank_cycle_union_single_neighbor σ hAcyc hc hlen hu hw hAdj]
  exact lemma_2_8 G σ _

private lemma shortest_cycle_univ_of_five_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth)
    [Fintype {v : V | v ∈ c.support}] (hg5 : 5 ≤ G.girth)
    (hr : signedRank G σ = signedRank (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support}) ∨
      signedRank G σ = signedRank (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support}) + 1)
    (hlt : signedRank G σ < if Odd G.girth then G.girth + 1 else G.girth) :
    {v : V | v ∈ c.support} = Set.univ := by
  by_contra hUniv
  obtain ⟨u, huS⟩ := Set.ne_univ_iff_exists_notMem {v : V | v ∈ c.support} |>.mp hUniv
  have huNbr := lemma_3_1 G σ hConn ⟨a, c.start_mem_support⟩ hr u huS
  rcases exists_unique_or_two_neighbors {v : V | v ∈ c.support} huNbr with
    h1 | ⟨x, y, hxS, hyS, hxy, hux, huy⟩
  · have hge := shortest_cycle_unique_neighbor_ge G σ hAcyc hc hlen huS h1
    omega
  · have hg34 := lemma_2_7 hAcyc hc hlen huS hxS hyS hxy hux huy
    omega

private lemma shortest_cycle_rank_ge {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hAcyc : ¬ G.IsAcyclic) {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hlen : c.length = G.girth)
    [Fintype {v : V | v ∈ c.support}] :
    G.girth - 2 ≤ signedRank (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support}) := by
  obtain ⟨hC, hcard⟩ := shortest_cycle_induce_isCycleGraph hAcyc hc hlen
  by_cases hbal : IsSignedBalanced (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support})
  · have hrk := lemma_2_2_a (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support}) hC hbal
    rw [hcard] at hrk
    split_ifs at hrk <;> omega
  · have hrk := lemma_2_2_b (G.induce {v : V | v ∈ c.support})
      (induceSign σ {v : V | v ∈ c.support}) hC hbal
    rw [hcard] at hrk
    split_ifs at hrk <;> omega

/-- **Theorem 3.2** (lower bound, `\label{th:3.2}`, lines 208–218): for any non-acyclic signed
graph `(G, σ)`, `G.girth - 2 ≤ signedRank G σ`. -/
theorem theorem_3_2_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hAcyc : ¬ G.IsAcyclic) : G.girth - 2 ≤ signedRank G σ := by
  classical
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
  let _ : Fintype {v : V | v ∈ c.support} := Fintype.ofFinite _
  exact (shortest_cycle_rank_ge G σ hAcyc hc hlen.symm).trans (lemma_2_8 G σ _)

/-- **Theorem 3.2** (`\label{th:3.2}`, lines 208–236): `signedRank G σ = G.girth - 2` if and only
if `(G, σ)` is a balanced complete bipartite graph with girth `4`, a balanced cycle with girth
`0 (mod 4)`, or an unbalanced cycle with girth `2 (mod 4)`. -/
theorem theorem_3_2 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) :
    signedRank G σ = G.girth - 2 ↔
      (IsCompleteBipartiteGraph G ∧ IsSignedBalanced G σ ∧ G.girth = 4) ∨
      (IsCycleGraph G ∧ IsSignedBalanced G σ ∧ G.girth % 4 = 0) ∨
      (IsCycleGraph G ∧ ¬ IsSignedBalanced G σ ∧ G.girth % 4 = 2) := by
  classical
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  have hV3 := three_le_card_of_shortest_cycle hAcyc
  constructor
  · intro hrk
    obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
    let S : Set V := {v : V | v ∈ c.support}
    let _ : Fintype S := Fintype.ofFinite S
    obtain ⟨hC, hcard⟩ := shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm
    have hmono := lemma_2_8 G σ S
    by_cases hbal : IsSignedBalanced (G.induce S) (induceSign σ S)
    · have hrC := lemma_2_2_a (G.induce S) (induceSign σ S) hC hbal
      rw [hcard] at hrC
      have hmod0 : G.girth % 4 = 0 := by by_contra hne; simp [hne] at hrC; omega
      simp [hmod0] at hrC
      have hev : ¬ Odd G.girth := by rintro ⟨k, hk⟩; omega
      by_cases hUniv : S = Set.univ
      · obtain ⟨hsw, hcyc_iff⟩ := induce_univ_iso_switching G σ hUniv
        exact Or.inr (Or.inl ⟨hcyc_iff.mpr hC, hsw.isSignedBalanced_iff.mpr hbal, hmod0⟩)
      · have hAllNbr := lemma_3_1 G σ hConn (S := S) ⟨a, c.start_mem_support⟩ (Or.inl (by omega))
        by_cases hAllTwo : ∀ u : V, u ∉ S →
            ∃ x y : V, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y
        · obtain ⟨u, huS⟩ := Set.ne_univ_iff_exists_notMem S |>.mp hUniv
          obtain ⟨x, y, hxS, hyS, hxy, hux, huy⟩ := hAllTwo u huS
          have hg34 := lemma_2_7 hAcyc hc hlen.symm huS hxS hyS hxy hux huy
          have hg4 : G.girth = 4 := by omega
          have hrk2 : signedRank G σ = 2 := by omega
          exact Or.inl ⟨(lemma_2_4_a G σ hConn (by omega)).mp hrk2 |>.1,
            (lemma_2_4_a G σ hConn (by omega)).mp hrk2 |>.2, hg4⟩
        · push Not at hAllTwo
          obtain ⟨u, huS, hno2⟩ := hAllTwo
          rcases exists_unique_or_two_neighbors S (hAllNbr u huS) with
            h1 | ⟨x, y, hxS, hyS, hxy, hux, huy⟩
          · have hge := shortest_cycle_unique_neighbor_ge G σ hAcyc hc hlen.symm huS h1
            simp [hev] at hge
            omega
          · exact False.elim (hno2 x y hxS hyS hxy hux huy)
    · have hrC := lemma_2_2_b (G.induce S) (induceSign σ S) hC hbal
      rw [hcard] at hrC
      have hmod2 : G.girth % 4 = 2 := by by_contra hne; simp [hne] at hrC; omega
      simp [hmod2] at hrC
      have hev : ¬ Odd G.girth := by rintro ⟨k, hk⟩; omega
      dsimp only [S] at hrC
      have hUniv := shortest_cycle_univ_of_five_le G σ hConn hAcyc hc hlen.symm (by omega)
        (Or.inl (by omega)) (by simp [hev]; omega)
      obtain ⟨hsw, hcyc_iff⟩ := induce_univ_iso_switching G σ hUniv
      exact Or.inr (Or.inr ⟨hcyc_iff.mpr hC,
        fun hb ↦ hbal (hsw.isSignedBalanced_iff.mp hb), hmod2⟩)
  · rintro (⟨hBip, hbal, hg4⟩ | ⟨hC, hbal, hmod0⟩ | ⟨hC, hunbal, hmod2⟩)
    · rw [(lemma_2_4_a G σ hConn (by omega)).mpr ⟨hBip, hbal⟩, hg4]
    · have hc := (isCycleGraph_girth hC).2
      rw [lemma_2_2_a G σ hC hbal, ← hc]
      simp [hmod0]
    · have hc := (isCycleGraph_girth hC).2
      rw [lemma_2_2_b G σ hC hunbal, ← hc]
      simp [hmod2]

/-- Every `IsSignedCompleteTripartite G σ` contains a triangle, so `¬ G.IsAcyclic ∧ G.girth = 3`. -/
theorem IsSignedCompleteTripartite.girth_eq_three {V : Type*} {G : SimpleGraph V}
    {σ : Sym2 V → ℤˣ} (hT : IsSignedCompleteTripartite G σ) :
    ¬ G.IsAcyclic ∧ G.girth = 3 := by
  obtain ⟨V₁, V₂, V₃, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩, _, _, _, _, hadj, _⟩ :=
    (isSignedCompleteTripartite_def G σ).mp hT
  have h12 : G.Adj u₁ u₂ := (hadj u₁ u₂).mpr (Or.inl ⟨hu₁, Or.inl hu₂⟩)
  have h23 : G.Adj u₂ u₃ := (hadj u₂ u₃).mpr (Or.inr (Or.inl ⟨hu₂, Or.inr hu₃⟩))
  have h31 : G.Adj u₃ u₁ := (hadj u₃ u₁).mpr (Or.inr (Or.inr ⟨hu₃, Or.inl hu₁⟩))
  let c : G.Walk u₁ u₁ := Walk.cons h12 (Walk.cons h23 (Walk.cons h31 Walk.nil))
  have hc : c.IsCycle := by
    have hne12 := h12.ne
    have hne23 := h23.ne
    have hne31 := h31.ne
    rw [Walk.isCycle_def]
    refine ⟨{ edges_nodup := ?_ }, by simp [c], ?_⟩
    · simp [c, hne23, hne31, hne12.symm, hne31.symm]
    · simp [c, hne23, hne31, hne12.symm]
  have hna : ¬ G.IsAcyclic := fun ha ↦ ha c hc
  have h3 : 3 ≤ G.girth := three_le_girth hna
  have hle : G.girth ≤ 3 := by simpa [c] using hc.girth_le_length
  exact ⟨hna, by omega⟩

/-- **Lemma 3.3** (`\label{le:3.3}`, lines 238–251): outside the three equality families of
Theorem 3.2, every connected non-acyclic signed graph satisfies `G.girth ≤ signedRank G σ`. -/
theorem lemma_3_3 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic)
    (hNotBip : ¬ (IsCompleteBipartiteGraph G ∧ IsSignedBalanced G σ ∧ G.girth = 4))
    (hNotBalCyc : ¬ (IsCycleGraph G ∧ IsSignedBalanced G σ ∧ G.girth % 4 = 0))
    (hNotUnbalCyc : ¬ (IsCycleGraph G ∧ ¬ IsSignedBalanced G σ ∧ G.girth % 4 = 2)) :
    G.girth ≤ signedRank G σ := by
  classical
  have hlb := theorem_3_2_bound G σ hAcyc
  have hne2 : signedRank G σ ≠ G.girth - 2 := fun heq ↦ by
    rcases (theorem_3_2 G σ hConn hAcyc).mp heq with h | h | h
    exacts [hNotBip h, hNotBalCyc h, hNotUnbalCyc h]
  by_contra! hlt
  have hge3 : 3 ≤ G.girth := three_le_girth hAcyc
  have hrk_eq : signedRank G σ = G.girth - 1 := by omega
  have hV3 := three_le_card_of_shortest_cycle hAcyc
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
  let S : Set V := {v : V | v ∈ c.support}
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨hC, hcard⟩ := shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm
  have hmono := lemma_2_8 G σ S
  by_cases hbal : IsSignedBalanced (G.induce S) (induceSign σ S)
  · have hrC := lemma_2_2_a (G.induce S) (induceSign σ S) hC hbal
    rw [hcard] at hrC
    have hmod0 : G.girth % 4 = 0 := by by_contra hne; simp [hne] at hrC; omega
    simp [hmod0] at hrC
    by_cases hg4 : G.girth = 4
    · have hrk3 : signedRank G σ = 3 := by omega
      have hTri := (lemma_2_4_b G σ hConn (by omega)).mp hrk3
      have hg3 := hTri.girth_eq_three.2
      omega
    · have hev : ¬ Odd G.girth := by rintro ⟨k, hk⟩; omega
      dsimp only [S] at hrC
      have hUniv := shortest_cycle_univ_of_five_le G σ hConn hAcyc hc hlen.symm (by omega)
        (Or.inr (by omega)) (by simp [hev]; omega)
      obtain ⟨hsw, hcyc_iff⟩ := induce_univ_iso_switching G σ hUniv
      exact hNotBalCyc ⟨hcyc_iff.mpr hC, hsw.isSignedBalanced_iff.mpr hbal, hmod0⟩
  · have hrC := lemma_2_2_b (G.induce S) (induceSign σ S) hC hbal
    rw [hcard] at hrC
    have hmod2 : G.girth % 4 = 2 := by by_contra hne; simp [hne] at hrC; omega
    simp [hmod2] at hrC
    have hev : ¬ Odd G.girth := by rintro ⟨k, hk⟩; omega
    dsimp only [S] at hrC
    have hUniv := shortest_cycle_univ_of_five_le G σ hConn hAcyc hc hlen.symm (by omega)
      (Or.inr (by omega)) (by simp [hev]; omega)
    obtain ⟨hsw, hcyc_iff⟩ := induce_univ_iso_switching G σ hUniv
    exact hNotUnbalCyc ⟨hcyc_iff.mpr hC, fun hb ↦ hbal (hsw.isSignedBalanced_iff.mp hb), hmod2⟩

/-- **Lemma 3.4** (`\label{le:3.4}`, lines 254–269): if `(G, σ)` is connected with odd girth `g`
and `signedRank G σ = G.girth`, then either `(G, σ)` is an odd cycle or it is a signed complete
tripartite graph with `g = 3`. -/
theorem lemma_3_4 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) (hrk : signedRank G σ = G.girth)
    (hOdd : Odd G.girth) :
    (IsCycleGraph G ∧ Odd (Fintype.card V)) ∨ (IsSignedCompleteTripartite G σ ∧ G.girth = 3) := by
  classical
  have hg3 : 3 ≤ G.girth := three_le_girth hAcyc
  have hV3 := three_le_card_of_shortest_cycle hAcyc
  by_cases hg3_eq : G.girth = 3
  · have hrk3 : signedRank G σ = 3 := by omega
    exact Or.inr ⟨(lemma_2_4_b G σ hConn (by omega)).mp hrk3, hg3_eq⟩
  · obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
    let S : Set V := {v : V | v ∈ c.support}
    let _ : Fintype S := Fintype.ofFinite S
    obtain ⟨hC, hcard⟩ := shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm
    have hg5 : 5 ≤ G.girth := by rcases hOdd with ⟨k, hk⟩; omega
    have hrC : signedRank (G.induce S) (induceSign σ S) = G.girth := by
      have hne0 : G.girth % 4 ≠ 0 := by rcases hOdd with ⟨k, hk⟩; omega
      have hne2 : G.girth % 4 ≠ 2 := by rcases hOdd with ⟨k, hk⟩; omega
      by_cases hbal : IsSignedBalanced (G.induce S) (induceSign σ S)
      · have h2 := lemma_2_2_a (G.induce S) (induceSign σ S) hC hbal
        rw [hcard] at h2
        simpa [hne0] using h2
      · have h2 := lemma_2_2_b (G.induce S) (induceSign σ S) hC hbal
        rw [hcard] at h2
        simpa [hne2] using h2
    dsimp only [S] at hrC
    have hUniv := shortest_cycle_univ_of_five_le G σ hConn hAcyc hc hlen.symm hg5
      (Or.inl (by omega)) (by simp [hOdd]; omega)
    obtain ⟨_, hcyc_iff⟩ := induce_univ_iso_switching G σ hUniv
    have hC_G := hcyc_iff.mpr hC
    have hcardV := (isCycleGraph_girth hC_G).2
    exact Or.inl ⟨hC_G, hcardV.symm ▸ hOdd⟩

/-- Concrete joint non-vacuity witnesses for all three equality branches (a)–(c) of
`theorem_3_2`. -/
theorem theorem_3_2_branch_witnesses :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth - 2 ∧
      IsCompleteBipartiteGraph G ∧ IsSignedBalanced G σ ∧ G.girth = 4) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth - 2 ∧
      IsCycleGraph G ∧ IsSignedBalanced G σ ∧ G.girth % 4 = 0) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      G.Connected ∧ ¬ G.IsAcyclic ∧ signedRank G σ = G.girth - 2 ∧
      IsCycleGraph G ∧ ¬ IsSignedBalanced G σ ∧ G.girth % 4 = 2) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 4) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 4).Connected := connected_cycleGraph_add_one
    have hcg := cycleGraph_girth (by decide : 3 ≤ 4)
    have hbal : IsSignedBalanced (SimpleGraph.cycleGraph 4) (fun _ ↦ 1) :=
      (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
    have hmod : (SimpleGraph.cycleGraph 4).girth % 4 = 0 := by rw [hcg.2]
    have hbip : IsCompleteBipartiteGraph (SimpleGraph.cycleGraph 4) := by
      rw [isCompleteBipartiteGraph_def]
      refine ⟨{0, 2}, {1, 3}, ⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩,
        by ext x; fin_cases x <;> simp, ⟨?_, ?_⟩, ?_⟩
      · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp at h1 h2
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> revert hxy <;> decide
      · intro x hx y hy
        fin_cases x <;> fin_cases y <;> simp at hx hy <;> decide
    exact ⟨Fin 4, inferInstance, SimpleGraph.cycleGraph 4, fun _ ↦ 1, hconn, hcg.1,
      (theorem_3_2 _ _ hconn hcg.1).mpr (Or.inl ⟨hbip, hbal, hcg.2⟩), hbip, hbal, hcg.2⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 4) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 4).Connected := connected_cycleGraph_add_one
    have hcg := cycleGraph_girth (by decide : 3 ≤ 4)
    have hbal : IsSignedBalanced (SimpleGraph.cycleGraph 4) (fun _ ↦ 1) :=
      (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩
    have hmod : (SimpleGraph.cycleGraph 4).girth % 4 = 0 := by rw [hcg.2]
    exact ⟨Fin 4, inferInstance, SimpleGraph.cycleGraph 4, fun _ ↦ 1, hconn, hcg.1,
      (theorem_3_2 _ _ hconn hcg.1).mpr (Or.inr (Or.inl ⟨hC, hbal, hmod⟩)), hC, hbal, hmod⟩
  · have hC : IsCycleGraph (SimpleGraph.cycleGraph 6) :=
      (isCycleGraph_def _).mpr ⟨by decide, ⟨Iso.refl⟩⟩
    have hconn : (SimpleGraph.cycleGraph 6).Connected := connected_cycleGraph_add_one
    have hcg := cycleGraph_girth (by decide : 3 ≤ 6)
    let σ6 : Sym2 (Fin 6) → ℤˣ := fun ed ↦ if ed = s(0, 5) then -1 else 1
    have hunbal : ¬ IsSignedBalanced (SimpleGraph.cycleGraph 6) σ6 := by
      intro hb
      rw [isSignedBalanced_def] at hb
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
      have h1 := hb c hc
      have s01 : σ6 s(0, 1) = 1 := by decide
      have s12 : σ6 s(1, 2) = 1 := by decide
      have s23 : σ6 s(2, 3) = 1 := by decide
      have s34 : σ6 s(3, 4) = 1 := by decide
      have s45 : σ6 s(4, 5) = 1 := by decide
      have s50 : σ6 s(5, 0) = -1 := by decide
      simp only [c, walkSign_cons, walkSign_nil, s01, s12, s23, s34, s45, s50] at h1
      cases h1
    have hmod : (SimpleGraph.cycleGraph 6).girth % 4 = 2 := by rw [hcg.2]
    exact ⟨Fin 6, inferInstance, SimpleGraph.cycleGraph 6, σ6, hconn, hcg.1,
      (theorem_3_2 _ _ hconn hcg.1).mpr (Or.inr (Or.inr ⟨hC, hunbal, hmod⟩)), hC, hunbal, hmod⟩

end Bounds

end Papers.arxiv_2109_02830
