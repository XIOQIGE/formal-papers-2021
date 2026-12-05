module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

public import Papers.arxiv_2108_12264.Cycles
import Papers.arxiv_2108_12264.SmallValuesAndCliques
import Papers.arxiv_2108_12264.CliqueWithLeaves

/-!
# Vertex Removal Bounds and Problem 3

Formalization of Section 4.2 and Conclusion Problem 3 of Rebekah Herrman and Stephen G. Z. Smith,
*On the length of L-Grundy sequences* (`arXiv:2108.12264v1`,
`main.tex`), establishing the vertex-deletion bounds
$\gamma_{\mathrm{gr}}^L(G) - 2 \le \gamma_{\mathrm{gr}}^L(G - u) \le \gamma_{\mathrm{gr}}^L(G)$,
sharpness families achieving drops `0`, `-1`, and `-2`, and a connected 5-vertex positive solution
to Conclusion Problem 3 (`k4WithLeaf`).

## Main declarations

- **Vertex removal bounds**:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_le_induce_compl_singleton_add_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_induce_compl_singleton_bounds`.
- **Tightness examples (`0`, `-1`, `-2`)**:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_top_induce_compl_singleton`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_top_induce_compl_singleton_eq_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_pathGraph_induce_compl_zero`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_pathGraph_induce_compl_zero_eq`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf_eq`.
- **Conclusion Problem 3 (`k4WithLeaf`)**:
  `Papers.arxiv_2108_12264.k4WithLeaf`,
  `Papers.arxiv_2108_12264.k4WithLeaf_def`,
  `Papers.arxiv_2108_12264.k4WithLeaf_connected`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4WithLeaf`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4WithLeaf_induce_zero`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4WithLeaf_induce_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4WithLeaf_induce_leaf`,
  `Papers.arxiv_2108_12264.exists_connected_graph_realizing_all_vertex_removal_bounds`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`):
- Section 4.2, `` (`main.tex:403-405`,
  `lGrundyDominationNumber_le_induce_compl_singleton_add_two`,
  `lGrundyDominationNumber_induce_compl_singleton_bounds`);
- Section 4.2 tightness examples (`main.tex:412`,
  `lGrundyDominationNumber_top_induce_compl_singleton`,
  `lGrundyDominationNumber_top_induce_compl_singleton_eq_two`,
  `lGrundyDominationNumber_pathGraph_induce_compl_zero`,
  `lGrundyDominationNumber_pathGraph_induce_compl_zero_eq`,
  `lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf`,
  `lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf_eq`);
- Conclusion Problem 3 (`main.tex:429-431`, `k4WithLeaf`, `k4WithLeaf_connected`,
  `lGrundyDominationNumber_k4WithLeaf`, `lGrundyDominationNumber_k4WithLeaf_induce_zero`,
  `lGrundyDominationNumber_k4WithLeaf_induce_two`,
  `lGrundyDominationNumber_k4WithLeaf_induce_leaf`,
  `exists_connected_graph_realizing_all_vertex_removal_bounds`).

## Formalization Notes

None (in Problem 3 at `main.tex:430`, the vertices $u_i$ in $G - u_i$ lie in $V(G)$ rather than
the typographical $E(G)$).
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Vertex Removal Bounds -/

section VertexRemoval

/-- Deleting a single vertex `u` from a finite graph `G` decreases $\gamma_{\mathrm{gr}}^L(G)$ by
at most `2`. -/
theorem lGrundyDominationNumber_le_induce_compl_singleton_add_two {V : Type*} [Finite V]
    (G : SimpleGraph V) (u : V) :
    G.lGrundyDominationNumber ≤ (G.induce ({u}ᶜ : Set V)).lGrundyDominationNumber + 2 := by
  classical
  obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
  let B : Finset (Fin S.length) :=
    Finset.univ.filter fun i ↦ S[i] = u ∨ u ∈ G.lGrundyFootprint S i
  have hB_le : B.card ≤ 2 := by
    by_contra hlt
    have hgt : 2 < B.card := Nat.lt_of_not_ge hlt
    have h1 : B.Nonempty := Finset.card_pos.mp (by omega)
    let a := B.min' h1
    have ha_mem : a ∈ B := B.min'_mem h1
    have h2 : (B.erase a).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha_mem]; omega)
    let b := (B.erase a).min' h2
    have hb_erase : b ∈ B.erase a := (B.erase a).min'_mem h2
    have hb_mem : b ∈ B := Finset.mem_of_mem_erase hb_erase
    have hab : a < b := lt_of_le_of_ne (B.min'_le b hb_mem)
      (Finset.ne_of_mem_erase hb_erase).symm
    have h3 : ((B.erase a).erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem ha_mem]; omega)
    let c := ((B.erase a).erase b).min' h3
    have hc_erase2 : c ∈ (B.erase a).erase b := ((B.erase a).erase b).min'_mem h3
    have hc_erase1 : c ∈ B.erase a := Finset.mem_of_mem_erase hc_erase2
    have hc_mem : c ∈ B := Finset.mem_of_mem_erase hc_erase1
    have hbc : b < c := lt_of_le_of_ne ((B.erase a).min'_le c hc_erase1)
      (Finset.ne_of_mem_erase hc_erase2).symm
    have hac : a < c := lt_trans hab hbc
    have hget_inj := List.nodup_iff_injective_getElem.mp hS.nodup
    have ha' : S[a] = u ∨ u ∈ G.lGrundyFootprint S a := (Finset.mem_filter.mp ha_mem).2
    have hb' : S[b] = u ∨ u ∈ G.lGrundyFootprint S b := (Finset.mem_filter.mp hb_mem).2
    have hc' : S[c] = u ∨ u ∈ G.lGrundyFootprint S c := (Finset.mem_filter.mp hc_mem).2
    have hstep : ∀ {i j : Fin S.length}, i < j → u ∈ G.lGrundyFootprint S i →
        u ∈ G.lGrundyFootprint S j → S[i] = u :=
      fun hij hi hj ↦ (eq_getElem_of_lt_of_mem_lGrundyFootprint hS.nodup hij hi hj).1
    rcases hb' with hb_eq | hb_foot
    · have ha_ne : S[a] ≠ u := fun h ↦ (ne_of_lt hab) (hget_inj (h.trans hb_eq.symm))
      have hc_ne : S[c] ≠ u := fun h ↦ (ne_of_lt hbc).symm (hget_inj (h.trans hb_eq.symm))
      exact ha_ne (hstep hac (ha'.resolve_left ha_ne) (hc'.resolve_left hc_ne))
    · rcases hc' with hc_eq | hc_foot
      · have ha_ne : S[a] ≠ u := fun h ↦ (ne_of_lt hac) (hget_inj (h.trans hc_eq.symm))
        have hb_ne : S[b] ≠ u := fun h ↦ (ne_of_lt hbc) (hget_inj (h.trans hc_eq.symm))
        exact ha_ne (hstep hab (ha'.resolve_left ha_ne) hb_foot)
      · have hb_eq := hstep hbc hb_foot hc_foot
        have ha_ne : S[a] ≠ u := fun h ↦ (ne_of_lt hab) (hget_inj (h.trans hb_eq.symm))
        exact ha_ne (hstep hac (ha'.resolve_left ha_ne) hc_foot)
  let keepIdx : List (Fin S.length) := (List.finRange S.length).filter (fun i ↦ decide (i ∉ B))
  let T : List V := keepIdx.map fun i ↦ S[i]
  have hkeep_nodup : keepIdx.Nodup := (List.nodup_finRange S.length).filter _
  have hkeep_pair : keepIdx.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun i j _ _ h ↦ by simpa using h).filter _
  have hT_nodup : T.Nodup := hkeep_nodup.map (List.nodup_iff_injective_getElem.mp hS.nodup)
  have hT_mem : ∀ v ∈ T, v ∈ ({u}ᶜ : Set V) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hiB : i ∉ B := by simpa [keepIdx] using hi
    intro hvu
    exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hvu⟩)
  have hT_foot : ∀ j : Fin T.length, (G.lGrundyFootprint T j ∩ ({u}ᶜ : Set V)).Nonempty := by
    intro j
    have hj : j.1 < keepIdx.length := by simpa [T] using j.2
    let i : Fin S.length := keepIdx[j.1]'hj
    have hiB : i ∉ B := by
      have hi_mem : i ∈ keepIdx := List.getElem_mem hj
      simpa [keepIdx] using hi_mem
    have hnot_u : u ∉ G.lGrundyFootprint S i :=
      fun hfu ↦ hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hfu⟩)
    obtain ⟨w, hw⟩ := hS.2 i
    have hwu : w ≠ u := fun h ↦ hnot_u (h ▸ hw)
    rw [mem_lGrundyFootprint_iff] at hw
    refine ⟨w, (mem_lGrundyFootprint_iff G T j w).mpr ⟨?_, fun k hk hm ↦ ?_⟩, hwu⟩
    · simpa [T, i] using hw.1
    · have hk' : k.1 < keepIdx.length := lt_trans hk hj
      let i' : Fin S.length := keepIdx[k.1]'hk'
      have hii' : i' < i := (List.pairwise_iff_getElem.mp hkeep_pair) k.1 j.1 hk' hj hk
      have hTk : T[k] = S[i'] := by simp [T, i']
      rw [hTk] at hm
      exact hw.2 i' hii' hm
  have hT_ind := IsLGrundySeq.induce_of_subset hT_nodup hT_mem hT_foot
  have hle := hT_ind.length_le_lGrundyDominationNumber
  have hlen : (T.attach.map fun v ↦ (⟨v.1, hT_mem v.1 v.2⟩ : ({u}ᶜ : Set V))).length =
      keepIdx.length := by
    simp [T]
  have hkeep_len : S.length ≤ keepIdx.length + 2 := by
    have hcard : keepIdx.length = (Finset.univ \ B).card := by
      rw [← List.toFinset_card_of_nodup hkeep_nodup]
      congr 1
      ext i
      simp [keepIdx]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [← hSlen]
  omega

/-- Deleting a single vertex `u` from a finite graph `G` changes $\gamma_{\mathrm{gr}}^L(G)$ by
at most `2` downward and never increases it:
$\gamma_{\mathrm{gr}}^L(G) - 2 \le \gamma_{\mathrm{gr}}^L(G - u) \le
\gamma_{\mathrm{gr}}^L(G)$. -/
theorem lGrundyDominationNumber_induce_compl_singleton_bounds {V : Type*} [Finite V]
    (G : SimpleGraph V) (u : V) :
    G.lGrundyDominationNumber - 2 ≤ (G.induce ({u}ᶜ : Set V)).lGrundyDominationNumber ∧
      (G.induce ({u}ᶜ : Set V)).lGrundyDominationNumber ≤ G.lGrundyDominationNumber :=
  ⟨Nat.sub_le_of_le_add (lGrundyDominationNumber_le_induce_compl_singleton_add_two G u),
    G.lGrundyDominationNumber_induce_le ({u}ᶜ : Set V)⟩

end VertexRemoval

/-! ### 2. Tightness Examples (`0`, `-1`, `-2`) -/

section TightnessExamples

/-- Deleting any vertex from a complete graph $K_n$ (`3 ≤ n`) leaves the L-Grundy domination
number unchanged (drop of `0`). -/
theorem lGrundyDominationNumber_top_induce_compl_singleton {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).induce ({u}ᶜ : Set (Fin n))).lGrundyDominationNumber =
      (⊤ : SimpleGraph (Fin n)).lGrundyDominationNumber := by
  have hnt_fin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hcard : 1 < Fintype.card ({u}ᶜ : Set (Fin n)) := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hnt_sub : Nontrivial ({u}ᶜ : Set (Fin n)) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hind : (⊤ : SimpleGraph (Fin n)).induce ({u}ᶜ : Set (Fin n)) = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp [Subtype.ext_iff]
  rw [hind, lGrundyDominationNumber_top, lGrundyDominationNumber_top]

/-- Deleting any vertex from a complete graph $K_n$ (`3 ≤ n`) yields a graph with L-Grundy
domination number `2`. -/
theorem lGrundyDominationNumber_top_induce_compl_singleton_eq_two {n : ℕ} (hn : 3 ≤ n)
    (u : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).induce ({u}ᶜ : Set (Fin n))).lGrundyDominationNumber = 2 := by
  have hnt_fin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [lGrundyDominationNumber_top_induce_compl_singleton hn u, lGrundyDominationNumber_top]

/-- Deleting the end vertex `0` from `pathGraph n` (`2 ≤ n`) lowers the L-Grundy domination number
by `1`. -/
theorem lGrundyDominationNumber_pathGraph_induce_compl_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((pathGraph n).induce ({(0 : Fin n)}ᶜ : Set (Fin n))).lGrundyDominationNumber =
      (pathGraph n).lGrundyDominationNumber - 1 := by
  have h0val : (0 : Fin n).1 = 0 := rfl
  let e : (pathGraph n).induce ({(0 : Fin n)}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1 - 1, by
        have hx0 : x.1 ≠ 0 := fun h ↦ hx (Fin.ext (h.trans h0val.symm))
        omega⟩
      invFun := fun y ↦ ⟨⟨y.1 + 1, by omega⟩, by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega⟩
      left_inv := by
        rintro ⟨⟨x, hxlt⟩, hx⟩
        apply Subtype.ext
        apply Fin.ext
        have hx0 : x ≠ 0 := fun h ↦ hx (Fin.ext (h.trans h0val.symm))
        dsimp
        omega
      right_inv := by
        intro ⟨y, hylt⟩
        apply Fin.ext
        dsimp
      map_rel_iff' := by
        rintro ⟨⟨a, halt⟩, ha⟩ ⟨⟨b, hblt⟩, hb⟩
        have ha0 : a ≠ 0 := fun h ↦ ha (Fin.ext (h.trans h0val.symm))
        have hb0 : b ≠ 0 := fun h ↦ hb (Fin.ext (h.trans h0val.symm))
        simp only [induce_adj, pathGraph_adj]
        dsimp
        omega }
  rw [e.lGrundyDominationNumber_eq, lGrundyDominationNumber_pathGraph,
    lGrundyDominationNumber_pathGraph]

/-- Deleting the end vertex `0` from `pathGraph n` (`2 ≤ n`) leaves L-Grundy domination number
`n - 1`. -/
theorem lGrundyDominationNumber_pathGraph_induce_compl_zero_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((pathGraph n).induce ({(0 : Fin n)}ᶜ : Set (Fin n))).lGrundyDominationNumber = n - 1 := by
  rw [lGrundyDominationNumber_pathGraph_induce_compl_zero hn, lGrundyDominationNumber_pathGraph]

/-- Deleting the pendant leaf `.inr ()` from `cycleWithLeaf k` (`3 ≤ k`) lowers the L-Grundy
domination number by `2`. -/
theorem lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ((cycleWithLeaf k).induce ({.inr ()}ᶜ : Set (Fin k ⊕ Unit))).lGrundyDominationNumber =
      (cycleWithLeaf k).lGrundyDominationNumber - 2 := by
  let e : (cycleWithLeaf k).induce ({.inr ()}ᶜ : Set (Fin k ⊕ Unit)) ≃g cycleGraph k :=
    { toFun := fun
        | ⟨.inl a, _⟩ => a
        | ⟨.inr (), h⟩ => absurd rfl h
      invFun := fun a ↦ ⟨.inl a, by simp⟩
      left_inv := by
        rintro ⟨x | ⟨⟩, hx⟩
        · rfl
        · exact absurd rfl hx
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨x | ⟨⟩, hx⟩ ⟨y | ⟨⟩, hy⟩
        · simp
        · exact absurd rfl hy
        · exact absurd rfl hx
        · exact absurd rfl hx }
  rw [e.lGrundyDominationNumber_eq, lGrundyDominationNumber_cycleGraph hk,
    lGrundyDominationNumber_cycleWithLeaf hk]
  omega

/-- Deleting the pendant leaf `.inr ()` from `cycleWithLeaf k` (`3 ≤ k`) leaves L-Grundy
domination number `k - 1`. -/
theorem lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf_eq {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) :
    ((cycleWithLeaf k).induce ({.inr ()}ᶜ : Set (Fin k ⊕ Unit))).lGrundyDominationNumber =
      k - 1 := by
  rw [lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf hk,
    lGrundyDominationNumber_cycleWithLeaf hk]
  omega

end TightnessExamples

/-! ### 3. Conclusion Problem 3: Connected 5-Vertex Solution -/

section Problem3

/-- The 5-vertex graph obtained by attaching a single pendant leaf `.inr ()` to vertex `2` of
$K_4$. -/
@[expose] def k4WithLeaf : SimpleGraph (Fin 4 ⊕ Unit) :=
  attachSingleLeaf (⊤ : SimpleGraph (Fin 4)) (2 : Fin 4)

lemma k4WithLeaf_def :
    k4WithLeaf = attachSingleLeaf (⊤ : SimpleGraph (Fin 4)) (2 : Fin 4) := rfl

@[simp, grind =] lemma k4WithLeaf_adj_inl_inl (a b : Fin 4) :
    k4WithLeaf.Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] lemma k4WithLeaf_adj_inl_inr (a : Fin 4) (u : Unit) :
    k4WithLeaf.Adj (.inl a) (.inr u) ↔ a = 2 := Iff.rfl

@[simp, grind =] lemma k4WithLeaf_adj_inr_inl (u : Unit) (b : Fin 4) :
    k4WithLeaf.Adj (.inr u) (.inl b) ↔ b = 2 := Iff.rfl

@[grind =] lemma k4WithLeaf_adj_inr_inr (u v : Unit) :
    k4WithLeaf.Adj (.inr u) (.inr v) ↔ False := Iff.rfl

instance instDecidableRelK4WithLeafAdj : DecidableRel k4WithLeaf.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((attachSingleLeaf (⊤ : SimpleGraph (Fin 4)) (2 : Fin 4)).Adj x y))

/-- The 5-vertex graph `k4WithLeaf` is connected. -/
theorem k4WithLeaf_connected : k4WithLeaf.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl 2, fun x ↦ ?_⟩
  rcases x with a | ⟨⟩
  · by_cases ha : a = 2
    · exact ha ▸ Reachable.rfl
    · exact Adj.reachable ((k4WithLeaf_adj_inl_inl 2 a).mpr (Ne.symm ha))
  · exact Adj.reachable ((k4WithLeaf_adj_inl_inr 2 ()).mpr rfl)

/-- The 5-vertex graph `k4WithLeaf` has L-Grundy domination number `4`. -/
theorem lGrundyDominationNumber_k4WithLeaf : k4WithLeaf.lGrundyDominationNumber = 4 := by
  have hle_card : k4WithLeaf.lGrundyDominationNumber ≤ 5 := by
    simpa [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
      k4WithLeaf.lGrundyDominationNumber_le_card
  let K : Finset (Fin 4 ⊕ Unit) := {.inl 0, .inl 1, .inl 2, .inl 3}
  let S₃ : Finset (Fin 4 ⊕ Unit) := {.inl 0, .inl 1, .inl 3}
  have hK : k4WithLeaf.IsClique (K : Set (Fin 4 ⊕ Unit)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, K] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | decide
  have hsub : S₃ ⊆ K := by decide
  have hcard : 3 ≤ S₃.card := by decide
  have hKcard : K.card = 4 := by decide
  have hdeg : ∀ v ∈ S₃, k4WithLeaf.degree v = K.card - 1 := by
    intro v hv
    rw [hKcard, ← card_neighborFinset_eq_degree]
    simp only [Finset.mem_insert, Finset.mem_singleton, S₃] at hv
    rcases hv with rfl | rfl | rfl
    · have hnf : k4WithLeaf.neighborFinset (.inl 0) = {.inl 1, .inl 2, .inl 3} := by
        ext w
        rcases w with a | u
        · fin_cases a <;> decide
        · cases u; decide
      rw [hnf]; decide
    · have hnf : k4WithLeaf.neighborFinset (.inl 1) = {.inl 0, .inl 2, .inl 3} := by
        ext w
        rcases w with a | u
        · fin_cases a <;> decide
        · cases u; decide
      rw [hnf]; decide
    · have hnf : k4WithLeaf.neighborFinset (.inl 3) = {.inl 0, .inl 1, .inl 2} := by
        ext w
        rcases w with a | u
        · fin_cases a <;> decide
        · cases u; decide
      rw [hnf]; decide
  have hne : k4WithLeaf.lGrundyDominationNumber ≠ 5 := by
    simpa [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] using
      lGrundyDominationNumber_ne_card_of_isClique_three_deg hK hsub hcard hdeg
  have hseq : k4WithLeaf.IsLGrundySeq ([.inl 0, .inl 1, .inr (), .inl 2] : List (Fin 4 ⊕ Unit)) :=
    by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨.inl 0, (mem_lGrundyFootprint_iff ..).mpr ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
    · refine ⟨.inl 0, (mem_lGrundyFootprint_iff ..).mpr ⟨Or.inr (by decide), fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      all_goals (exfalso; simp at hj)
    · refine ⟨.inr (), (mem_lGrundyFootprint_iff ..).mpr ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      all_goals (exfalso; simp at hj)
    · refine ⟨.inr (), (mem_lGrundyFootprint_iff ..).mpr ⟨Or.inr (by decide), fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      · exfalso; simp at hj
  have hge : 4 ≤ k4WithLeaf.lGrundyDominationNumber := by
    simpa using hseq.length_le_lGrundyDominationNumber
  omega

/-- Deleting vertex `.inl 0` from `k4WithLeaf` leaves a graph with L-Grundy domination number
`4` (drop of `0`). -/
theorem lGrundyDominationNumber_k4WithLeaf_induce_zero :
    (k4WithLeaf.induce ({.inl 0}ᶜ : Set (Fin 4 ⊕ Unit))).lGrundyDominationNumber = 4 := by
  let toV : Fin 4 → ({.inl 0}ᶜ : Set (Fin 4 ⊕ Unit))
    | 0 => ⟨.inl 1, by simp⟩
    | 1 => ⟨.inl 3, by simp⟩
    | 2 => ⟨.inl 2, by simp⟩
    | 3 => ⟨.inr (), by simp⟩
  let invV : ({.inl 0}ᶜ : Set (Fin 4 ⊕ Unit)) → Fin 4
    | ⟨.inl 0, h⟩ => absurd rfl h
    | ⟨.inl 1, _⟩ => 0
    | ⟨.inl 2, _⟩ => 2
    | ⟨.inl 3, _⟩ => 1
    | ⟨.inr (), _⟩ => 3
  let e : cliqueExampleGraph ≃g k4WithLeaf.induce ({.inl 0}ᶜ : Set (Fin 4 ⊕ Unit)) :=
    { toFun := toV
      invFun := invV
      left_inv := fun a ↦ by fin_cases a <;> rfl
      right_inv := by
        rintro ⟨a | ⟨⟩, ha⟩
        · fin_cases a
          · exact absurd rfl ha
          · rfl
          · rfl
          · rfl
        · rfl
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> decide }
  rw [← e.lGrundyDominationNumber_eq, lGrundyDominationNumber_cliqueExampleGraph]

/-- Deleting vertex `.inl 2` from `k4WithLeaf` leaves a graph with L-Grundy domination number
`3` (drop of `1`). -/
theorem lGrundyDominationNumber_k4WithLeaf_induce_two :
    (k4WithLeaf.induce ({.inl 2}ᶜ : Set (Fin 4 ⊕ Unit))).lGrundyDominationNumber = 3 := by
  let toV : Fin 3 ⊕ Unit → ({.inl 2}ᶜ : Set (Fin 4 ⊕ Unit))
    | .inl 0 => ⟨.inl 0, by simp⟩
    | .inl 1 => ⟨.inl 1, by simp⟩
    | .inl 2 => ⟨.inl 3, by simp⟩
    | .inr () => ⟨.inr (), by simp⟩
  let invV : ({.inl 2}ᶜ : Set (Fin 4 ⊕ Unit)) → Fin 3 ⊕ Unit
    | ⟨.inl 0, _⟩ => .inl 0
    | ⟨.inl 1, _⟩ => .inl 1
    | ⟨.inl 2, h⟩ => absurd rfl h
    | ⟨.inl 3, _⟩ => .inl 2
    | ⟨.inr (), _⟩ => .inr ()
  let e : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph Unit)) ≃g
      k4WithLeaf.induce ({.inl 2}ᶜ : Set (Fin 4 ⊕ Unit)) :=
    { toFun := toV
      invFun := invV
      left_inv := by
        rintro (a | ⟨⟩)
        · fin_cases a <;> rfl
        · rfl
      right_inv := by
        rintro ⟨a | ⟨⟩, ha⟩
        · fin_cases a
          · rfl
          · rfl
          · exact absurd rfl ha
          · rfl
        · rfl
      map_rel_iff' := by
        rintro (a | ⟨⟩) (b | ⟨⟩)
        · fin_cases a <;> fin_cases b <;> simp [toV]
        · fin_cases a <;> simp [toV]
        · fin_cases b <;> simp [toV]
        · simp [toV] }
  rw [← e.lGrundyDominationNumber_eq, lGrundyDominationNumber_sum, lGrundyDominationNumber_top,
    lGrundyDominationNumber_top_of_subsingleton]
  simp

/-- Deleting the leaf `.inr ()` from `k4WithLeaf` leaves a graph with L-Grundy domination number
`2` (drop of `2`). -/
theorem lGrundyDominationNumber_k4WithLeaf_induce_leaf :
    (k4WithLeaf.induce ({.inr ()}ᶜ : Set (Fin 4 ⊕ Unit))).lGrundyDominationNumber = 2 := by
  let e : (⊤ : SimpleGraph (Fin 4)) ≃g k4WithLeaf.induce ({.inr ()}ᶜ : Set (Fin 4 ⊕ Unit)) :=
    { toFun := fun a ↦ ⟨.inl a, by simp⟩
      invFun := fun
        | ⟨.inl a, _⟩ => a
        | ⟨.inr (), h⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨a | ⟨⟩, ha⟩
        · rfl
        · exact absurd rfl ha
      map_rel_iff' := by intro a b; simp }
  rw [← e.lGrundyDominationNumber_eq, lGrundyDominationNumber_top]

/-- Positive answer to the vertex-removal realization problem: there exists a finite connected
graph `G` realizing every value from $\gamma_{\mathrm{gr}}^L(G) - 2$ to
$\gamma_{\mathrm{gr}}^L(G)$ upon single-vertex deletion. -/
theorem exists_connected_graph_realizing_all_vertex_removal_bounds :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧
        ∀ k : ℕ, G.lGrundyDominationNumber - 2 ≤ k → k ≤ G.lGrundyDominationNumber →
          ∃ u : V, (G.induce ({u}ᶜ : Set V)).lGrundyDominationNumber = k := by
  refine ⟨Fin 4 ⊕ Unit, inferInstance, k4WithLeaf, k4WithLeaf_connected, fun k hk1 hk2 ↦ ?_⟩
  rw [lGrundyDominationNumber_k4WithLeaf] at hk1 hk2
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact ⟨.inr (), lGrundyDominationNumber_k4WithLeaf_induce_leaf⟩
  · exact ⟨.inl 2, lGrundyDominationNumber_k4WithLeaf_induce_two⟩
  · exact ⟨.inl 0, lGrundyDominationNumber_k4WithLeaf_induce_zero⟩

end Problem3

end Papers.arxiv_2108_12264
