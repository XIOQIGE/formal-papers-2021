module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02555.CubicVertexCover
public import Papers.arxiv_2110_02555.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Short-List Gadget Reduction from Cubic Vertex Cover (Section 3, Figure 1)

Unified 18-agent-per-vertex gadget construction `cubicToGadgetSRI G right` (`main.tex:208-440`,
`main.tex:569-583`, `main.tex:624-659`) reducing `CubicVertexCover` to SRI instances with
preference lists of length at most `3`.

* `right = true` (Figure 1, right): used for `3-FC-DEC-SRI` (Theorem 1), `3-RM-DEC-SRI`
  (Theorem 2), and `3-EGAL-SRI-DEC` (Theorem 5).
* `right = false` (Figure 1, left): used for `3-LC-DEC-SRI` (Theorem 4) and `3-GEN-DEC-SRI`
  (Theorem 3).

## Main definitions

* `gadgetMate`, `cubicToGadgetSRI`, `gadgetMatchingOfCover`.

## Main results

* `cubicToGadgetSRI_isWellFormed`, `cubicToGadgetSRI_hasMaxPrefLen`,
  `gadgetMatchingOfCover_isStable`.
* `gadget_stable_classification`: every stable matching of `cubicToGadgetSRI G right` places
  each vertex block in Case 1 or Case 2, inducing a vertex cover of `G`.
* Exact rank-count, cost, profile, regret, and reverse-profile identities for both variants.
* `computableInPolyTime_cubicToGadgetSRI`.
-/

public section

namespace Papers.arxiv_2110_02555

open Cslib.Complexity Turing.MultiTapeTM SRIInstance

private theorem poly_congr_slg {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Construction of the 18-agent-per-vertex gadget -/

/-- External mate of agent `v^{2 c + 1}_i` (index `18 * i + 2 * c`, `c ∈ {0, 1, 2}`): if `j` is the
`c`-th neighbor index of `i` in `nbrsIdx G i` and `i` is the `s`-th neighbor index of `j`, this
returns `18 * j + 2 * s`. -/
@[expose] def gadgetMate (G : Cslib.Complexity.Graph) (i c : ℕ) : ℕ :=
  let j := (nbrsIdx G i).getD c 0
  let s := (nbrsIdx G j).idxOf i
  18 * j + 2 * s

/-- Preference list for agent `18 * i + r` (`0 ≤ r < 18`) in the Section 3 gadget (`right = true`
gives Figure 1 Right for FC/RM/Egal; `right = false` gives Figure 1 Left for LC/Generous). -/
@[expose] def gadgetRow (G : Cslib.Complexity.Graph) (right : Bool) (i r : ℕ) : List ℕ :=
  let b := 18 * i
  match r with
  | 0 => [b + 1, gadgetMate G i 0, b + 7]
  | 1 => [b + 2, b + 8, b + 0]
  | 2 => [b + 3, gadgetMate G i 1, b + 1]
  | 3 => [b + 4, b + 9, b + 2]
  | 4 => [b + 5, gadgetMate G i 2, b + 3]
  | 5 => [b + 6, b + 10, b + 4]
  | 6 => if right then [b + 11, b + 7, b + 5] else [b + 7, b + 5, b + 11]
  | 7 => [b + 0, b + 12, b + 6]
  | 8 => [b + 13, b + 1]
  | 9 => [b + 14, b + 3]
  | 10 => [b + 15, b + 5]
  | 11 => [b + 16, b + 6]
  | 12 => [b + 17, b + 7]
  | 13 => [b + 8]
  | 14 => [b + 9]
  | 15 => [b + 10]
  | 16 => [b + 11]
  | _ => [b + 12]

/-- The `18 * n`-agent SRI instance constructed from a cubic graph `G` (`main.tex:387-440`,
`main.tex:569-572`, `main.tex:627-630`). -/
@[expose] def cubicToGadgetSRI (G : Cslib.Complexity.Graph) (right : Bool) : SRIInstance :=
  ⟨(List.range G.distinctVertices.length).flatMap fun i =>
    (List.range 18).map fun r => gadgetRow G right i r⟩

/-- Stable matching of `cubicToGadgetSRI G right` induced by a vertex cover `C` of `G`: Case 1
(`v¹v², v³v⁴, v⁵v⁶, v⁷v⁸`) on blocks `u_i ∈ C` and Case 2 (`v²v³, v⁴v⁵, v⁶v⁷, v⁸v¹`) on blocks
`u_i ∉ C`, with `{w^j_i, x^j_i}` matched in every block. -/
@[expose] def gadgetMatchingOfCover (G : Cslib.Complexity.Graph) (C : Finset ℕ) : SRIMatching :=
  ⟨(List.range G.distinctVertices.length).flatMap fun i =>
    let b := 18 * i
    if G.distinctVertices.getD i 0 ∈ C then
      [some (b + 1), some (b + 0), some (b + 3), some (b + 2),
       some (b + 5), some (b + 4), some (b + 7), some (b + 6),
       some (b + 13), some (b + 14), some (b + 15), some (b + 16), some (b + 17),
       some (b + 8), some (b + 9), some (b + 10), some (b + 11), some (b + 12)]
    else
      [some (b + 7), some (b + 2), some (b + 1), some (b + 4),
       some (b + 3), some (b + 6), some (b + 5), some (b + 0),
       some (b + 13), some (b + 14), some (b + 15), some (b + 16), some (b + 17),
       some (b + 8), some (b + 9), some (b + 10), some (b + 11), some (b + 12)]⟩

/-! ### Basic properties of `nbrsIdx` on cubic graphs and `gadgetMate` -/

theorem length_nbrsIdx_eq_three {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    {i : ℕ} (hi : i < G.distinctVertices.length) : (nbrsIdx G i).length = 3 := by
  have hmem : G.distinctVertices[i] ∈ G.vertices :=
    Graph.mem_distinctVertices.mp (List.getElem_mem hi)
  have hdeg := length_graphNeighbors_eq_degree G ⟨G.distinctVertices[i], hmem⟩
  have hreg : G.induced.degree ⟨G.distinctVertices[i], hmem⟩ = 3 := hcub _
  rw [hreg] at hdeg
  have hnodup_i : (nbrsIdx G i).Nodup := List.nodup_range.filter _
  have hnodup_g : (graphNeighbors G G.distinctVertices[i]).Nodup :=
    G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnodup_g] at hdeg
  rw [← List.toFinset_card_of_nodup hnodup_i]
  rw [← hdeg]
  refine Finset.card_bij (fun j _ => G.distinctVertices.getD j 0) ?_ ?_ ?_
  · intro j hj
    rw [List.mem_toFinset, mem_nbrsIdx_iff] at hj
    rw [List.mem_toFinset, mem_graphNeighbors_iff]
    rw [List.getD_eq_getElem _ _ hi] at hj
    rw [List.getD_eq_getElem _ _ hj.1] at hj ⊢
    exact ⟨List.getElem_mem hj.1, hj.2⟩
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [List.mem_toFinset, mem_nbrsIdx_iff] at hj₁ hj₂
    rw [List.getD_eq_getElem _ _ hj₁.1, List.getD_eq_getElem _ _ hj₂.1] at hEq
    exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
  · intro w hw
    rw [List.mem_toFinset, mem_graphNeighbors_iff] at hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw.1
    refine ⟨j, ?_, List.getD_eq_getElem _ _ hj⟩
    rw [List.mem_toFinset, mem_nbrsIdx_iff]
    refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact hw.2

theorem gadgetMate_spec {G : Cslib.Complexity.Graph} (hcub : IsCubicGraph G)
    {i c : ℕ} (hi : i < G.distinctVertices.length) (hc : c < 3) :
    let j := (nbrsIdx G i).getD c 0
    let s := (nbrsIdx G j).idxOf i
    j < G.distinctVertices.length ∧ j ≠ i ∧
    G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) ∧
    s < 3 ∧ gadgetMate G i c = 18 * j + 2 * s ∧ gadgetMate G j s = 18 * i + 2 * c := by
  have hlen_i : (nbrsIdx G i).length = 3 := length_nbrsIdx_eq_three hcub hi
  have hc_lt : c < (nbrsIdx G i).length := by omega
  set j := (nbrsIdx G i).getD c 0
  have hj_eq : j = (nbrsIdx G i)[c]'hc_lt := List.getD_eq_getElem _ _ hc_lt
  have hj_mem : j ∈ nbrsIdx G i := hj_eq ▸ List.getElem_mem hc_lt
  have ⟨hj_lt, hadj⟩ := mem_nbrsIdx_iff.mp hj_mem
  have hne : j ≠ i := fun hEq => G.toSimpleGraph.loopless.irrefl _ (hEq ▸ hadj)
  have hi_mem : i ∈ nbrsIdx G j := mem_nbrsIdx_iff.mpr ⟨hi, hadj.symm⟩
  have hlen_j : (nbrsIdx G j).length = 3 := length_nbrsIdx_eq_three hcub hj_lt
  set s := (nbrsIdx G j).idxOf i
  have hs_lt : s < 3 := by rw [← hlen_j]; exact List.idxOf_lt_length_of_mem hi_mem
  have hs_get : (nbrsIdx G j).getD s 0 = i := by
    rw [List.getD_eq_getElem _ _ (by omega : s < (nbrsIdx G j).length)]
    exact List.getElem_idxOf (by omega)
  have hidx_i : (nbrsIdx G i).idxOf j = c := by
    have hnodup : (nbrsIdx G i).Nodup := List.nodup_range.filter _
    rw [hj_eq]
    exact List.Nodup.idxOf_getElem hnodup c hc_lt
  refine ⟨hj_lt, hne, hadj, hs_lt, rfl, ?_⟩
  unfold gadgetMate
  dsimp only
  rw [hs_get, hidx_i]

/-! ### Structural accessors, well-formedness, and list-length bound -/

theorem cubicToGadgetSRI_numAgents (G : Cslib.Complexity.Graph) (right : Bool) :
    (cubicToGadgetSRI G right).numAgents = 18 * G.distinctVertices.length := by
  unfold cubicToGadgetSRI numAgents
  have hlen : ∀ m (f : ℕ → List (List ℕ)), (∀ i, (f i).length = 18) →
      ((List.range m).flatMap f).length = 18 * m := by
    intro m f hf
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        hf k]
      ring
  exact hlen _ _ fun i => by simp

theorem cubicToGadgetSRI_prefList {G : Cslib.Complexity.Graph} (right : Bool)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 18) :
    (cubicToGadgetSRI G right).prefList (18 * i + r) = gadgetRow G right i r := by
  have hflat : ∀ (m : ℕ) (f : ℕ → ℕ → List ℕ) (i r : ℕ), i < m → r < 18 →
      ((List.range m).flatMap fun a => (List.range 18).map fun b => f a b).getD (18 * i + r) [] =
        f i r := by
    intro m f
    induction m with
    | zero => intro _ _ hi; cases hi
    | succ k ih =>
      intro i r hi hr
      rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton]
      have hpre_len :
          ((List.range k).flatMap fun a => (List.range 18).map fun b => f a b).length = 18 * k := by
        clear ih i r hi hr
        induction k with
        | zero => simp
        | succ t iht =>
          rw [List.range_succ (n := t), List.flatMap_append, List.length_append, iht,
            List.flatMap_singleton]
          simp; ring
      by_cases hik : i < k
      · have hlt : 18 * i + r <
            ((List.range k).flatMap fun a => (List.range 18).map fun b => f a b).length := by
          rw [hpre_len]; omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
        exact ih i r hik hr
      · have heq : i = k := by omega
        subst heq
        have htot : 18 * i + r <
            (((List.range i).flatMap fun a => (List.range 18).map fun b => f a b) ++
              (List.range 18).map fun b => f i b).length := by
          rw [List.length_append, hpre_len, List.length_map, List.length_range]; omega
        rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right (by rw [hpre_len]; omega)]
        simp only [hpre_len, show 18 * i + r - 18 * i = r by omega, List.getElem_map,
          List.getElem_range]
  exact hflat G.distinctVertices.length (gadgetRow G right) i r hi hr

theorem cubicToGadgetSRI_hasMaxPrefLen (G : Cslib.Complexity.Graph) (right : Bool) :
    (cubicToGadgetSRI G right).HasMaxPrefLen 3 := by
  intro l hl
  simp only [cubicToGadgetSRI, List.mem_flatMap, List.mem_map, List.mem_range] at hl
  obtain ⟨i, _, r, hr, rfl⟩ := hl
  unfold gadgetRow
  interval_cases r <;> cases right <;> simp

theorem cubicToGadgetSRI_maxPrefLen {G : Cslib.Complexity.Graph} (right : Bool)
    (hne : 0 < G.distinctVertices.length) :
    (cubicToGadgetSRI G right).maxPrefLen = 3 := by
  apply le_antisymm
  · have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), acc ≤ 3 → (∀ l ∈ ls, l.length ≤ 3) →
        ls.foldl (fun a x => max a x.length) acc ≤ 3 := by
      intro ls; induction ls with
      | nil => intro acc h _; exact h
      | cons y ys ih =>
        intro acc hacc hall
        exact ih (max acc y.length) (max_le hacc (hall y (List.mem_cons_self ..)))
          fun l hl => hall l (List.mem_cons_of_mem _ hl)
    exact hfold _ 0 (by omega) (cubicToGadgetSRI_hasMaxPrefLen G right)
  · have h0 : 0 < (cubicToGadgetSRI G right).numAgents := by
      rw [cubicToGadgetSRI_numAgents]; omega
    have hmem : (cubicToGadgetSRI G right).prefList 0 ∈ (cubicToGadgetSRI G right).prefs := by
      rw [prefList_eq_getElem h0]; exact List.getElem_mem h0
    have hlen : ((cubicToGadgetSRI G right).prefList 0).length = 3 := by
      have := cubicToGadgetSRI_prefList right hne (by omega : 0 < 18)
      simpa [gadgetRow] using congrArg List.length this
    have hfold : ∀ (ls : List (List ℕ)) (acc : ℕ), ∀ l ∈ ls,
        l.length ≤ ls.foldl (fun a x => max a x.length) acc := by
      intro ls; induction ls with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
        intro acc l hl
        rcases List.mem_cons.mp hl with rfl | hys
        · have hge : ∀ (zs : List (List ℕ)) (m : ℕ),
              m ≤ zs.foldl (fun a x => max a x.length) m := by
            intro zs; induction zs with
            | nil => intro _; exact le_rfl
            | cons z zs ihz => intro m; exact le_trans (le_max_left _ _) (ihz _)
          exact le_trans (le_max_right acc l.length) (hge ys _)
        · exact ih _ l hys
    rw [← hlen]
    exact hfold _ 0 _ hmem

theorem cubicToGadgetSRI_isWellFormed {G : Cslib.Complexity.Graph} (right : Bool)
    (hcub : IsCubicGraph G) : (cubicToGadgetSRI G right).IsWellFormed := by
  set I := cubicToGadgetSRI G right
  set n := G.distinctVertices.length
  have hn : I.numAgents = 18 * n := cubicToGadgetSRI_numAgents G right
  have hdecom : ∀ a < I.numAgents, ∃ i < n, ∃ r < 18, a = 18 * i + r := fun a ha =>
    ⟨a / 18, by omega, a % 18, by omega, by omega⟩
  have hmate : ∀ i < n, ∀ c < 3,
      ∃ j < n, j ≠ i ∧ ∃ s < 3,
        gadgetMate G i c = 18 * j + 2 * s ∧ gadgetMate G j s = 18 * i + 2 * c := by
    intro i hi c hc
    obtain ⟨hj_lt, hne, _, hs_lt, h1, h2⟩ := gadgetMate_spec hcub hi hc
    exact ⟨_, hj_lt, hne, _, hs_lt, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
    rw [cubicToGadgetSRI_prefList right hi hr]
    unfold gadgetRow
    interval_cases r
    · obtain ⟨j, _, hne, s, hs, hm, _⟩ := hmate i hi 0 (by omega)
      rw [hm]; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    · obtain ⟨j, _, hne, s, hs, hm, _⟩ := hmate i hi 1 (by omega)
      rw [hm]; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    · obtain ⟨j, _, hne, s, hs, hm, _⟩ := hmate i hi 2 (by omega)
      rw [hm]; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true, not_or]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    · cases right <;>
        (simp only [↓reduceIte, Bool.false_eq_true, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or];
          refine ⟨⟨by omega, by omega⟩, by omega⟩)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]; refine ⟨⟨by omega, by omega⟩, by omega⟩
    all_goals
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]
    all_goals omega
  · intro a ha b hb
    obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
    rw [cubicToGadgetSRI_prefList right hi hr] at hb
    unfold gadgetRow at hb
    rw [hn]
    interval_cases r
    · obtain ⟨j, hj, hne, s, hs, hm, _⟩ := hmate i hi 0 (by omega)
      rw [hm] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · obtain ⟨j, hj, hne, s, hs, hm, _⟩ := hmate i hi 1 (by omega)
      rw [hm] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · obtain ⟨j, hj, hne, s, hs, hm, _⟩ := hmate i hi 2 (by omega)
      rw [hm] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
    · cases right <;>
        (simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
          List.not_mem_nil, or_false] at hb;
          omega)
    all_goals
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega)
  · have hdir : ∀ a < I.numAgents, ∀ b < I.numAgents, b ∈ I.prefList a → a ∈ I.prefList b := by
      intro a ha b _ hb
      obtain ⟨i, hi, r, hr, rfl⟩ := hdecom a ha
      rw [cubicToGadgetSRI_prefList right hi hr] at hb
      unfold gadgetRow at hb
      interval_cases r
      · obtain ⟨j, hj, _, s, hs, hm1, hm2⟩ := hmate i hi 0 (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)]; simp [gadgetRow]
        · rw [hm1, cubicToGadgetSRI_prefList right hj (by omega : 2 * s < 18)]
          interval_cases s <;> simp [gadgetRow, hm2]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 7 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 2 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 8 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 0 < 18)]; simp [gadgetRow]
      · obtain ⟨j, hj, _, s, hs, hm1, hm2⟩ := hmate i hi 1 (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)]; simp [gadgetRow]
        · rw [hm1, cubicToGadgetSRI_prefList right hj (by omega : 2 * s < 18)]
          interval_cases s <;> simp [gadgetRow, hm2]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 4 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 9 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 2 < 18)]; simp [gadgetRow]
      · obtain ⟨j, hj, _, s, hs, hm1, hm2⟩ := hmate i hi 2 (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 5 < 18)]; simp [gadgetRow]
        · rw [hm1, cubicToGadgetSRI_prefList right hj (by omega : 2 * s < 18)]
          interval_cases s <;> simp [gadgetRow, hm2]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)]
          cases right <;> simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 10 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 4 < 18)]; simp [gadgetRow]
      · cases right
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hb
          rcases hb with rfl | rfl | rfl
          · rw [cubicToGadgetSRI_prefList false hi (by omega : 7 < 18)]; simp [gadgetRow]
          · rw [cubicToGadgetSRI_prefList false hi (by omega : 5 < 18)]; simp [gadgetRow]
          · rw [cubicToGadgetSRI_prefList false hi (by omega : 11 < 18)]; simp [gadgetRow]
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · rw [cubicToGadgetSRI_prefList true hi (by omega : 11 < 18)]; simp [gadgetRow]
          · rw [cubicToGadgetSRI_prefList true hi (by omega : 7 < 18)]; simp [gadgetRow]
          · rw [cubicToGadgetSRI_prefList true hi (by omega : 5 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 0 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 12 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)]
          cases right <;> simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 13 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 14 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 15 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 5 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 16 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)]
          cases right <;> simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 17 < 18)]; simp [gadgetRow]
        · rw [cubicToGadgetSRI_prefList right hi (by omega : 7 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        rw [cubicToGadgetSRI_prefList right hi (by omega : 8 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        rw [cubicToGadgetSRI_prefList right hi (by omega : 9 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        rw [cubicToGadgetSRI_prefList right hi (by omega : 10 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        rw [cubicToGadgetSRI_prefList right hi (by omega : 11 < 18)]; simp [gadgetRow]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        rw [cubicToGadgetSRI_prefList right hi (by omega : 12 < 18)]; simp [gadgetRow]
    intro a ha b hb
    exact ⟨hdir a ha b hb, hdir b hb a ha⟩

/-! ### Forward direction: stability of `gadgetMatchingOfCover` -/

/-- Partner assignments for the 18 agents in a single vertex gadget starting at offset `b`,
depending on whether the vertex belongs to the cover (`inC = true`) or not (`inC = false`). -/
@[expose] def blockPartnerList (b : ℕ) (inC : Bool) : List (Option ℕ) :=
  if inC then
    [some (b + 1), some (b + 0), some (b + 3), some (b + 2),
     some (b + 5), some (b + 4), some (b + 7), some (b + 6),
     some (b + 13), some (b + 14), some (b + 15), some (b + 16), some (b + 17),
     some (b + 8), some (b + 9), some (b + 10), some (b + 11), some (b + 12)]
  else
    [some (b + 7), some (b + 2), some (b + 1), some (b + 4),
     some (b + 3), some (b + 6), some (b + 5), some (b + 0),
     some (b + 13), some (b + 14), some (b + 15), some (b + 16), some (b + 17),
     some (b + 8), some (b + 9), some (b + 10), some (b + 11), some (b + 12)]

theorem gadgetMatchingOfCover_ofPartner {G : Cslib.Complexity.Graph} (C : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 18) :
    (gadgetMatchingOfCover G C).ofPartner (18 * i + r) =
      (blockPartnerList (18 * i) (decide (G.distinctVertices.getD i 0 ∈ C))).getD r none := by
  have hlen : ∀ b inC, (blockPartnerList b inC).length = 18 := by
    intro b inC; cases inC <;> rfl
  have hflat : ∀ (m : ℕ) (f : ℕ → List (Option ℕ)), (∀ a, (f a).length = 18) →
      ∀ i < m, ∀ r < 18, ((List.range m).flatMap f).getD (18 * i + r) none = (f i).getD r none := by
    intro m f hf
    induction m with
    | zero => intro _ hi; cases hi
    | succ k ih =>
      intro i hi r hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpre : ((List.range k).flatMap f).length = 18 * k := by
        clear ih i hi r hr
        induction k with
        | zero => simp
        | succ t iht =>
          rw [List.range_succ, List.flatMap_append, List.length_append, iht, List.flatMap_singleton,
            hf t]; ring
      by_cases hik : i < k
      · have hlt : 18 * i + r < ((List.range k).flatMap f).length := by rw [hpre]; omega
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
        exact ih i hik r hr
      · have heq : i = k := by omega
        subst heq
        have htot : 18 * i + r < (((List.range i).flatMap f) ++ f i).length := by
          rw [List.length_append, hpre, hf i]; omega
        rw [List.getD_eq_getElem _ _ htot, List.getElem_append_right (by rw [hpre]; omega)]
        simp only [hpre, show 18 * i + r - 18 * i = r by omega]
        exact (List.getD_eq_getElem (f i) none (by rw [hf i]; exact hr)).symm
  have hmatch_eq : gadgetMatchingOfCover G C =
      ⟨(List.range G.distinctVertices.length).flatMap fun a =>
        blockPartnerList (18 * a) (decide (G.distinctVertices.getD a 0 ∈ C))⟩ := by
    unfold gadgetMatchingOfCover blockPartnerList
    congr 1
    refine List.flatMap_congr fun a _ => ?_
    by_cases h : G.distinctVertices.getD a 0 ∈ C <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [hmatch_eq, SRIMatching.ofPartner_mk]
  exact hflat _ _ (fun a => hlen _ _) i hi r hr

private theorem gadgetMatchingOfCover_ofPartner_mem {G : Cslib.Complexity.Graph} (C : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 18)
    (hiC : G.distinctVertices.getD i 0 ∈ C) :
    (gadgetMatchingOfCover G C).ofPartner (18 * i + r) =
      (blockPartnerList (18 * i) true).getD r none := by
  rw [gadgetMatchingOfCover_ofPartner C hi hr, decide_eq_true hiC]

private theorem gadgetMatchingOfCover_ofPartner_notMem {G : Cslib.Complexity.Graph} (C : Finset ℕ)
    {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 18)
    (hiC : G.distinctVertices.getD i 0 ∉ C) :
    (gadgetMatchingOfCover G C).ofPartner (18 * i + r) =
      (blockPartnerList (18 * i) false).getD r none := by
  rw [gadgetMatchingOfCover_ofPartner C hi hr, decide_eq_false hiC]

/-- Helper: if `a` is matched to the 0-th element of its preference list, `a` cannot prefer any `b`
over its partner. -/
private theorem not_prefersOpt_of_first {I : SRIInstance} {M : SRIMatching} {a x b : ℕ}
    {xs : List ℕ} (hpref : I.prefList a = x :: xs) (hM : M.ofPartner a = some x) :
    ¬ I.PrefersOpt a b (M.ofPartner a) := by
  intro hpo
  rw [hM] at hpo
  have hlt := hpo.2.2.2
  rw [hpref] at hlt
  simp at hlt

/-- Helper: if `I.prefList a = [x, y, z]` with `x ≠ y`, `M.ofPartner a = some y`, and
`I.PrefersOpt a b (M.ofPartner a)`, then `b = x`. -/
private theorem eq_first_of_prefersOpt_second {I : SRIInstance} {M : SRIMatching} {a x y z b : ℕ}
    (hpref : I.prefList a = [x, y, z]) (hxy : x ≠ y) (hM : M.ofPartner a = some y)
    (hpo : I.PrefersOpt a b (M.ofPartner a)) : b = x := by
  rw [hM] at hpo
  have hmem := hpo.1
  have hlt := hpo.2.2.2
  rw [hpref] at hmem hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · rfl
  · exact absurd hlt (Nat.lt_irrefl _)
  · rw [List.idxOf_cons_ne _ hxy, List.idxOf_cons_self] at hlt
    by_cases hbx : x = b
    · exact hbx.symm
    · rw [List.idxOf_cons_ne _ hbx] at hlt
      by_cases hby : y = b
      · rw [List.idxOf_cons_eq _ hby] at hlt; omega
      · rw [List.idxOf_cons_ne _ hby, List.idxOf_cons_self] at hlt; omega

/-- **Forward direction (Claims 1, 3, 5)**: if `C` is a vertex cover of a cubic graph `G`, then
`gadgetMatchingOfCover G C` is a stable matching of `cubicToGadgetSRI G right`. -/
theorem gadgetMatchingOfCover_isStable {G : Cslib.Complexity.Graph} (right : Bool)
    (hcub : IsCubicGraph G) {C : Finset ℕ}
    (hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) :
    (cubicToGadgetSRI G right).IsStable (gadgetMatchingOfCover G C) := by
  set I := cubicToGadgetSRI G right
  set M := gadgetMatchingOfCover G C
  set n := G.distinctVertices.length
  have hwf := cubicToGadgetSRI_isWellFormed right hcub
  have hn : I.numAgents = 18 * n := cubicToGadgetSRI_numAgents G right
  have hM_len : M.partner.length = I.numAgents := by
    rw [hn]
    have hmatch_eq : M.partner =
        (List.range n).flatMap fun a =>
          blockPartnerList (18 * a) (decide (G.distinctVertices.getD a 0 ∈ C)) := by
      unfold M gadgetMatchingOfCover blockPartnerList
      refine List.flatMap_congr fun a _ => ?_
      by_cases h : G.distinctVertices.getD a 0 ∈ C <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hmatch_eq]
    clear hmatch_eq
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
      have : (blockPartnerList (18 * k)
          (decide (G.distinctVertices.getD k 0 ∈ C))).length = 18 := by
        cases decide (G.distinctVertices.getD k 0 ∈ C) <;> rfl
      rw [this]; ring
  have hM_match : I.IsMatching M := by
    refine ⟨hM_len, fun a ha b hab => ?_⟩
    have hi : a / 18 < n := by omega
    have hr : a % 18 < 18 := by omega
    have ha_eq : a = 18 * (a / 18) + a % 18 := by omega
    set i := a / 18
    set r := a % 18
    rw [ha_eq] at ha hab ⊢
    rw [gadgetMatchingOfCover_ofPartner C hi hr] at hab
    have hcase : ∀ (b' : ℕ), b = b' →
        (18 * i + r ≠ b' ∧ b' ∈ I.prefList (18 * i + r) ∧ M.ofPartner b' = some (18 * i + r)) →
        18 * i + r ≠ b ∧ I.Acceptable (18 * i + r) b ∧ M.ofPartner b = some (18 * i + r) := by
      intro b' hEq ⟨hne, hmem, hsym⟩
      subst hEq
      exact ⟨hne, (hwf.acceptable_iff ha).mpr hmem, hsym⟩
    by_cases hiC : G.distinctVertices.getD i 0 ∈ C
    · simp only [hiC, decide_true, blockPartnerList, ↓reduceIte] at hab
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hab
      all_goals
        refine hcase _ hab.symm ⟨by omega, ?_, ?_⟩
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 0 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 1 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 0 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 2 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 3 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 2 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 4 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 5 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 5 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 4 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)]
        cases right <;> simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 7 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 7 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 6 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 8 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 13 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 9 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 14 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 10 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 15 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 11 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 16 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 12 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 17 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 13 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 8 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 14 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 9 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 15 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 10 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 16 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 11 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 17 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 12 < 18) hiC]; rfl
    · simp only [hiC, decide_false, blockPartnerList, Bool.false_eq_true, ↓reduceIte] at hab
      interval_cases r <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, Option.some.injEq] at hab
      all_goals
        refine hcase _ hab.symm ⟨by omega, ?_, ?_⟩
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 0 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 7 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 2 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 2 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 1 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 4 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 4 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 3 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 5 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 6 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)]
        cases right <;> simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 5 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 7 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 0 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 8 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 13 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 9 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 14 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 10 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 15 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 11 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 16 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 12 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 17 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 13 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 8 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 14 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 9 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 15 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 10 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 16 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 11 < 18) hiC]; rfl
      · rw [cubicToGadgetSRI_prefList right hi (by omega : 17 < 18)]; simp [gadgetRow]
      · rw [gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 12 < 18) hiC]; rfl
  refine ⟨hM_match, fun a ha b hb hbp => ?_⟩
  have hi : a / 18 < n := by omega
  have hr : a % 18 < 18 := by omega
  have ha_eq : a = 18 * (a / 18) + a % 18 := by omega
  set i := a / 18
  set r := a % 18
  rw [ha_eq] at hbp
  have hpa := hbp.2.2.1
  have hpb := hbp.2.2.2
  have hpref_a := cubicToGadgetSRI_prefList right hi hr
  have hMa := gadgetMatchingOfCover_ofPartner C hi hr
  -- Helper for first-choice agents in block `i`:
  have hfirst_w : ∀ k (hk : k < 5), ¬ I.PrefersOpt (18 * i + (8 + k)) (18 * i + r)
      (M.ofPartner (18 * i + (8 + k))) := by
    intro k hk
    have hpw := cubicToGadgetSRI_prefList right hi (by omega : 8 + k < 18)
    by_cases hiC : G.distinctVertices.getD i 0 ∈ C
    · have hMw := gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 8 + k < 18) hiC
      interval_cases k <;>
        exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpw) (by exact hMw)
    · have hMw := gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 8 + k < 18) hiC
      interval_cases k <;>
        exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpw) (by exact hMw)
  by_cases hiC : G.distinctVertices.getD i 0 ∈ C
  · simp only [hiC, decide_true, blockPartnerList, ↓reduceIte] at hMa
    interval_cases r
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 2, 18 * i + 8, 18 * i + 0] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 2 < 18))
          (gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 2 < 18) hiC) hpb
      · exact hfirst_w 0 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 1) = some (18 * i + 0) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 4, 18 * i + 9, 18 * i + 2] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 4 < 18))
          (gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 4 < 18) hiC) hpb
      · exact hfirst_w 1 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 3) = some (18 * i + 2) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 6, 18 * i + 10, 18 * i + 4] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · have hp6 := cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)
        have hM6 := gadgetMatchingOfCover_ofPartner C hi (by omega : 6 < 18)
        simp only [hiC, decide_true, blockPartnerList, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero] at hM6
        cases right
        · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hp6) hM6 hpb
        · have hb_eq := eq_first_of_prefersOpt_second (by simpa [I, gadgetRow] using hp6) (by omega)
            hM6 hpb
          omega
      · exact hfirst_w 2 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 5) = some (18 * i + 4) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · cases right
      · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a)
          (by simpa using hMa) hpa
      · have hb_eq := eq_first_of_prefersOpt_second (by simpa [I, gadgetRow] using hpref_a)
          (by omega) (by simpa using hMa) hpa
        subst hb_eq
        exact hfirst_w 3 (by omega) hpb
    · have hb_mem : b ∈ [18 * i + 0, 18 * i + 12, 18 * i + 6] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 0 < 18))
          (gadgetMatchingOfCover_ofPartner_mem C hi (by omega : 0 < 18) hiC) hpb
      · exact hfirst_w 4 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 7) = some (18 * i + 6) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    all_goals
      exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
  · simp only [hiC, decide_false, blockPartnerList, Bool.false_eq_true, ↓reduceIte] at hMa
    -- Helper for external edge blocking check on `v^{2c+1}_i` in Case 2 (`u_i ∉ C`):
    have hext_no_bp : ∀ c (hc : c < 3),
        ¬ I.PrefersOpt (gadgetMate G i c) (18 * i + 2 * c)
            (M.ofPartner (gadgetMate G i c)) := by
      intro c hc
      obtain ⟨hj_lt, _, hadj, hs_lt, hmate_eq, _⟩ := gadgetMate_spec hcub hi hc
      have hu_mem : G.distinctVertices.getD i 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem _ _ hi]; exact Graph.mem_distinctVertices.mp (List.getElem_mem hi)
      have hv_mem : G.distinctVertices.getD ((nbrsIdx G i).getD c 0) 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hj_lt)
      have hjC : G.distinctVertices.getD ((nbrsIdx G i).getD c 0) 0 ∈ C :=
        (hcov _ hu_mem _ hv_mem hadj).resolve_left hiC
      rw [hmate_eq]
      have hpj := cubicToGadgetSRI_prefList right hj_lt
        (by omega : 2 * (nbrsIdx G ((nbrsIdx G i).getD c 0)).idxOf i < 18)
      have hMj := gadgetMatchingOfCover_ofPartner_mem C hj_lt
        (by omega : 2 * (nbrsIdx G ((nbrsIdx G i).getD c 0)).idxOf i < 18) hjC
      set s := (nbrsIdx G ((nbrsIdx G i).getD c 0)).idxOf i
      interval_cases s <;>
        exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpj) hMj
    interval_cases r
    · have hb_mem : b ∈ [18 * i + 1, gadgetMate G i 0, 18 * i + 7] := by
        have h1 := hpa.1
        rw [show I.prefList (18 * i + 0) = gadgetRow G right i 0 from hpref_a, gadgetRow] at h1
        exact h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 1 < 18))
          (gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 1 < 18) hiC) hpb
      · exact hext_no_bp 0 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 0) = some (18 * i + 7) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 3, gadgetMate G i 1, 18 * i + 1] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 3 < 18))
          (gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 3 < 18) hiC) hpb
      · exact hext_no_bp 1 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 2) = some (18 * i + 1) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 5, gadgetMate G i 2, 18 * i + 3] := by
        simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 5 < 18))
          (gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 5 < 18) hiC) hpb
      · exact hext_no_bp 2 (by omega) hpb
      · rw [show M.ofPartner (18 * i + 4) = some (18 * i + 3) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    · exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa
    · have hb_mem : b ∈ [18 * i + 11, 18 * i + 7, 18 * i + 5] := by
        cases right
        · have := hpa.1
          rw [show I.prefList (18 * i + 6) = gadgetRow G false i 6 from hpref_a, gadgetRow] at this
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at this ⊢
          tauto
        · simpa [I, hpref_a, gadgetRow] using hpa.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
      rcases hb_mem with rfl | rfl | rfl
      · exact hfirst_w 3 (by omega) hpb
      · exact not_prefersOpt_of_first
          (by simpa [I, gadgetRow] using cubicToGadgetSRI_prefList right hi (by omega : 7 < 18))
          (gadgetMatchingOfCover_ofPartner_notMem C hi (by omega : 7 < 18) hiC) hpb
      · rw [show M.ofPartner (18 * i + 6) = some (18 * i + 5) by simpa using hMa] at hpa
        exact hpa.2.ne rfl
    all_goals
      exact not_prefersOpt_of_first (by simpa [I, gadgetRow] using hpref_a) (by simpa using hMa) hpa

/-! ### Reverse direction: exact structural classification of every stable matching -/

/-- Mutual first choices must be matched to each other in any stable matching. -/
private theorem partner_of_mutual_first {I : SRIInstance} {M : SRIMatching}
    (hwf : I.IsWellFormed) (hM : I.IsStable M) {a b : ℕ} {xs ys : List ℕ}
    (ha : a < I.numAgents) (hne : a ≠ b)
    (hpa : I.prefList a = b :: xs) (hpb : I.prefList b = a :: ys) :
    M.ofPartner a = some b := by
  have hacc : I.Acceptable a b := (hwf.acceptable_iff ha).mpr (by rw [hpa]; simp)
  by_contra hne_m
  have hpo_a : I.PrefersOpt a b (M.ofPartner a) := by
    cases hMa : M.ofPartner a with
    | none => exact ⟨by rw [hpa]; simp, trivial⟩
    | some c =>
      have hc_mem : c ∈ I.prefList a := (hM.1.acceptable hMa).mem_left
      have hcb : c ≠ b := fun hEq => hne_m (hEq ▸ hMa)
      refine ⟨by rw [hpa]; simp, by rw [hpa]; simp, hc_mem, ?_⟩
      rw [hpa]
      simp only [List.idxOf_cons_self]
      rw [List.idxOf_cons_ne _ hcb.symm]
      exact Nat.zero_lt_succ _
  have hpo_b : I.PrefersOpt b a (M.ofPartner b) := by
    cases hMb : M.ofPartner b with
    | none => exact ⟨by rw [hpb]; simp, trivial⟩
    | some c =>
      have hc_mem : c ∈ I.prefList b := (hM.1.acceptable hMb).mem_left
      have hca : c ≠ a := fun hEq => hne_m (hM.1.symm (hEq ▸ hMb))
      refine ⟨by rw [hpb]; simp, by rw [hpb]; simp, hc_mem, ?_⟩
      rw [hpb]
      simp only [List.idxOf_cons_self]
      rw [List.idxOf_cons_ne _ hca.symm]
      exact Nat.zero_lt_succ _
  exact hM.not_blockingPair ⟨hne, hacc, hpo_a, hpo_b⟩

/-- Every stable matching of `cubicToGadgetSRI G right` equals `gadgetMatchingOfCover G C` for a
unique vertex cover `C ⊆ G.vertices` of `G` (`main.tex:460-490`, `main.tex:589-597`,
`main.tex:649-657`). -/
theorem gadget_stable_classification {G : Cslib.Complexity.Graph} (right : Bool)
    (hcub : IsCubicGraph G) {M : SRIMatching} (hM : (cubicToGadgetSRI G right).IsStable M) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) ∧
      M = gadgetMatchingOfCover G C := by
  set I := cubicToGadgetSRI G right
  set n := G.distinctVertices.length
  have hwf := cubicToGadgetSRI_isWellFormed right hcub
  have hn : I.numAgents = 18 * n := cubicToGadgetSRI_numAgents G right
  -- Reference stable matching `M_all` matching every agent (via cover `G.vertices.toFinset`).
  have hM_all : I.IsStable (gadgetMatchingOfCover G G.vertices.toFinset) :=
    gadgetMatchingOfCover_isStable right hcub fun u hu _ _ _ => Or.inl (List.mem_toFinset.mpr hu)
  have hmatched : ∀ i < n, ∀ r < 18, ∃ p, M.ofPartner (18 * i + r) = some p := by
    intro i hi r hr
    have ha : 18 * i + r < I.numAgents := by omega
    have hmem : 18 * i + r ∈ I.matchedSet (gadgetMatchingOfCover G G.vertices.toFinset) := by
      rw [mem_matchedSet_iff]
      refine ⟨ha, ?_⟩
      rw [gadgetMatchingOfCover_ofPartner G.vertices.toFinset hi hr]
      cases decide (G.distinctVertices.getD i 0 ∈ G.vertices.toFinset) <;>
        interval_cases r <;> exact ⟨_, rfl⟩
    rw [← matchedSet_eq_of_isStable hM hM_all] at hmem
    exact (mem_matchedSet_iff.mp hmem).2
  -- Step 1: Every `{w^j_i, x^j_i}` pair is forced in `M`.
  have hwx : ∀ i < n, ∀ k < 5,
      M.ofPartner (18 * i + (8 + k)) = some (18 * i + (13 + k)) ∧
      M.ofPartner (18 * i + (13 + k)) = some (18 * i + (8 + k)) := by
    intro i hi k hk
    have hpw := cubicToGadgetSRI_prefList right hi (by omega : 8 + k < 18)
    have hpx := cubicToGadgetSRI_prefList right hi (by omega : 13 + k < 18)
    have h1 : M.ofPartner (18 * i + (8 + k)) = some (18 * i + (13 + k)) := by
      interval_cases k <;>
        exact partner_of_mutual_first hwf hM (by rw [cubicToGadgetSRI_numAgents]; omega) (by omega)
          (by simpa [gadgetRow] using hpw) (by simpa [gadgetRow] using hpx)
    exact ⟨h1, hM.1.symm h1⟩
  -- Step 2: Every `v^2, v^4, v^6, v^7, v^8` can only match its two cycle neighbors.
  have htwo : ∀ i < n, ∀ (r p1 p2 w : ℕ), r < 8 → w < 5 →
      (∀ z ∈ I.prefList (18 * i + r), z = p1 ∨ z = p2 ∨ z = 18 * i + (8 + w)) →
      M.ofPartner (18 * i + r) = some p1 ∨ M.ofPartner (18 * i + r) = some p2 := by
    intro i hi r p1 p2 w hr hw hmem_all
    obtain ⟨z, hz⟩ := hmatched i hi r (by omega)
    rcases hmem_all z (hM.1.acceptable hz).mem_left with rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
    · exfalso
      have hsym := hM.1.symm hz
      rw [(hwx i hi w hw).1] at hsym
      have := Option.some.inj hsym
      omega
  have hv2 : ∀ i < n, M.ofPartner (18 * i + 1) = some (18 * i + 0) ∨
      M.ofPartner (18 * i + 1) = some (18 * i + 2) := fun i hi =>
    htwo i hi 1 (18 * i + 0) (18 * i + 2) 0 (by omega) (by omega) fun z hz => by
      rw [cubicToGadgetSRI_prefList right hi (by omega : 1 < 18)] at hz
      simp only [gadgetRow, List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  have hv4 : ∀ i < n, M.ofPartner (18 * i + 3) = some (18 * i + 2) ∨
      M.ofPartner (18 * i + 3) = some (18 * i + 4) := fun i hi =>
    htwo i hi 3 (18 * i + 2) (18 * i + 4) 1 (by omega) (by omega) fun z hz => by
      rw [cubicToGadgetSRI_prefList right hi (by omega : 3 < 18)] at hz
      simp only [gadgetRow, List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  have hv6 : ∀ i < n, M.ofPartner (18 * i + 5) = some (18 * i + 4) ∨
      M.ofPartner (18 * i + 5) = some (18 * i + 6) := fun i hi =>
    htwo i hi 5 (18 * i + 4) (18 * i + 6) 2 (by omega) (by omega) fun z hz => by
      rw [cubicToGadgetSRI_prefList right hi (by omega : 5 < 18)] at hz
      simp only [gadgetRow, List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  have hv7 : ∀ i < n, M.ofPartner (18 * i + 6) = some (18 * i + 5) ∨
      M.ofPartner (18 * i + 6) = some (18 * i + 7) := fun i hi =>
    htwo i hi 6 (18 * i + 5) (18 * i + 7) 3 (by omega) (by omega) fun z hz => by
      rw [cubicToGadgetSRI_prefList right hi (by omega : 6 < 18)] at hz
      cases right <;>
        (simp only [gadgetRow, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
          or_false] at hz; omega)
  have hv8 : ∀ i < n, M.ofPartner (18 * i + 7) = some (18 * i + 6) ∨
      M.ofPartner (18 * i + 7) = some (18 * i + 0) := fun i hi =>
    htwo i hi 7 (18 * i + 6) (18 * i + 0) 4 (by omega) (by omega) fun z hz => by
      rw [cubicToGadgetSRI_prefList right hi (by omega : 7 < 18)] at hz
      simp only [gadgetRow, List.mem_cons, List.not_mem_nil, or_false] at hz; omega
  -- Step 3: Dichotomy on each block `i < n` (Case 1 vs Case 2).
  have hcase1 : ∀ i < n, M.ofPartner (18 * i + 0) = some (18 * i + 1) →
      M.ofPartner (18 * i + 1) = some (18 * i + 0) ∧
      M.ofPartner (18 * i + 2) = some (18 * i + 3) ∧
      M.ofPartner (18 * i + 3) = some (18 * i + 2) ∧
      M.ofPartner (18 * i + 4) = some (18 * i + 5) ∧
      M.ofPartner (18 * i + 5) = some (18 * i + 4) ∧
      M.ofPartner (18 * i + 6) = some (18 * i + 7) ∧
      M.ofPartner (18 * i + 7) = some (18 * i + 6) := by
    intro i hi h01
    have h10 := hM.1.symm h01
    have h76 : M.ofPartner (18 * i + 7) = some (18 * i + 6) := by
      rcases hv8 i hi with h | h
      · exact h
      · have := hM.1.symm h; rw [h01] at this; exact absurd (Option.some.inj this) (by omega)
    have h67 := hM.1.symm h76
    have h54 : M.ofPartner (18 * i + 5) = some (18 * i + 4) := by
      rcases hv6 i hi with h | h
      · exact h
      · have := hM.1.symm h; rw [h67] at this; exact absurd (Option.some.inj this) (by omega)
    have h45 := hM.1.symm h54
    have h32 : M.ofPartner (18 * i + 3) = some (18 * i + 2) := by
      rcases hv4 i hi with h | h
      · exact h
      · have := hM.1.symm h; rw [h45] at this; exact absurd (Option.some.inj this) (by omega)
    exact ⟨h10, hM.1.symm h32, h32, h45, h54, h67, h76⟩
  have hcase2 : ∀ i < n, M.ofPartner (18 * i + 0) ≠ some (18 * i + 1) →
      M.ofPartner (18 * i + 0) = some (18 * i + 7) ∧
      M.ofPartner (18 * i + 1) = some (18 * i + 2) ∧
      M.ofPartner (18 * i + 2) = some (18 * i + 1) ∧
      M.ofPartner (18 * i + 3) = some (18 * i + 4) ∧
      M.ofPartner (18 * i + 4) = some (18 * i + 3) ∧
      M.ofPartner (18 * i + 5) = some (18 * i + 6) ∧
      M.ofPartner (18 * i + 6) = some (18 * i + 5) ∧
      M.ofPartner (18 * i + 7) = some (18 * i + 0) := by
    intro i hi hne01
    have h12 : M.ofPartner (18 * i + 1) = some (18 * i + 2) := by
      rcases hv2 i hi with h | h
      · exact absurd (hM.1.symm h) hne01
      · exact h
    have h21 := hM.1.symm h12
    have h34 : M.ofPartner (18 * i + 3) = some (18 * i + 4) := by
      rcases hv4 i hi with h | h
      · have := hM.1.symm h; rw [h21] at this; exact absurd (Option.some.inj this) (by omega)
      · exact h
    have h43 := hM.1.symm h34
    have h56 : M.ofPartner (18 * i + 5) = some (18 * i + 6) := by
      rcases hv6 i hi with h | h
      · have := hM.1.symm h; rw [h43] at this; exact absurd (Option.some.inj this) (by omega)
      · exact h
    have h65 := hM.1.symm h56
    have h70 : M.ofPartner (18 * i + 7) = some (18 * i + 0) := by
      rcases hv8 i hi with h | h
      · have := hM.1.symm h; rw [h65] at this; exact absurd (Option.some.inj this) (by omega)
      · exact h
    exact ⟨hM.1.symm h70, h12, h21, h34, h43, h56, h65, h70⟩
  -- Step 4: Define `C` as the vertices whose blocks are in Case 1.
  let Ci : Finset ℕ := (Finset.range n).filter fun i => M.ofPartner (18 * i + 0) = some (18 * i + 1)
  let C : Finset ℕ := Ci.image fun i => G.distinctVertices.getD i 0
  have hmem_C : ∀ i < n,
      G.distinctVertices.getD i 0 ∈ C ↔ M.ofPartner (18 * i + 0) = some (18 * i + 1) := by
    intro i hi
    constructor
    · intro h
      obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp h
      have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ hi] at hEq
      have hji : j = i := (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq
      subst hji
      exact (Finset.mem_filter.mp hj).2
    · intro h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩, rfl⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [List.getD_eq_getElem _ _ hi_lt]
    exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
  · intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hv)
    by_contra hnot
    push Not at hnot
    have hi_not : M.ofPartner (18 * i + 0) ≠ some (18 * i + 1) := by
      intro h; apply hnot.1
      rw [← List.getD_eq_getElem _ _ hi]; exact (hmem_C i hi).mpr h
    have hj_not : M.ofPartner (18 * j + 0) ≠ some (18 * j + 1) := by
      intro h; apply hnot.2
      rw [← List.getD_eq_getElem _ _ hj]; exact (hmem_C j hj).mpr h
    have hj_nbr : j ∈ nbrsIdx G i := mem_nbrsIdx_iff.mpr
      ⟨hj, by rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]; exact huv⟩
    set c := (nbrsIdx G i).idxOf j
    have hlen_i := length_nbrsIdx_eq_three hcub hi
    have hc_lt : c < 3 := by rw [← hlen_i]; exact List.idxOf_lt_length_of_mem hj_nbr
    have hgetc : (nbrsIdx G i).getD c 0 = j := by
      rw [List.getD_eq_getElem _ _ (by omega : c < (nbrsIdx G i).length)]
      exact List.getElem_idxOf (by omega)
    obtain ⟨_, hne_ji, _, hs_lt, hmate_i, hmate_j⟩ := gadgetMate_spec hcub hi hc_lt
    rw [hgetc] at hs_lt hmate_i hmate_j hne_ji
    set s := (nbrsIdx G j).idxOf i
    have hci := hcase2 i hi hi_not
    have hcj := hcase2 j hj hj_not
    -- `(18 * i + 2 * c, 18 * j + 2 * s)` is a blocking pair!
    have ha_lt : 18 * i + 2 * c < I.numAgents := by omega
    have hpo_case2 : ∀ (k d partner target : ℕ), k < n → d < 3 →
        I.prefList (18 * k + 2 * d) = [18 * k + (2 * d + 1), target, partner] →
        target ≠ 18 * k + (2 * d + 1) → partner ≠ 18 * k + (2 * d + 1) → target ≠ partner →
        M.ofPartner (18 * k + 2 * d) = some partner →
        I.PrefersOpt (18 * k + 2 * d) target (M.ofPartner (18 * k + 2 * d)) := by
      intro k d partner target _ _ hpl h1 h2 h3 hMk
      rw [hMk]
      refine ⟨by rw [hpl]; simp, by rw [hpl]; simp, by rw [hpl]; simp, ?_⟩
      rw [hpl, List.idxOf_cons_ne _ (Ne.symm h1), List.idxOf_cons_self,
        List.idxOf_cons_ne _ (Ne.symm h2), List.idxOf_cons_ne _ h3, List.idxOf_cons_self]
      omega
    have hpo_i : I.PrefersOpt (18 * i + 2 * c) (18 * j + 2 * s)
        (M.ofPartner (18 * i + 2 * c)) := by
      have hpl := cubicToGadgetSRI_prefList right hi (by omega : 2 * c < 18)
      interval_cases c
      · exact hpo_case2 i 0 (18 * i + 7) (18 * j + 2 * s) hi (by omega)
          (by simpa [gadgetRow, hmate_i] using hpl) (by omega) (by omega) (by omega) hci.1
      · exact hpo_case2 i 1 (18 * i + 1) (18 * j + 2 * s) hi (by omega)
          (by simpa [gadgetRow, hmate_i] using hpl) (by omega) (by omega) (by omega) hci.2.2.1
      · exact hpo_case2 i 2 (18 * i + 3) (18 * j + 2 * s) hi (by omega)
          (by simpa [gadgetRow, hmate_i] using hpl) (by omega) (by omega) (by omega) hci.2.2.2.2.1
    have hpo_j : I.PrefersOpt (18 * j + 2 * s) (18 * i + 2 * c)
        (M.ofPartner (18 * j + 2 * s)) := by
      have hpl := cubicToGadgetSRI_prefList right hj (by omega : 2 * s < 18)
      interval_cases s
      · exact hpo_case2 j 0 (18 * j + 7) (18 * i + 2 * c) hj (by omega)
          (by simpa [gadgetRow, hmate_j] using hpl) (by omega) (by omega) (by omega) hcj.1
      · exact hpo_case2 j 1 (18 * j + 1) (18 * i + 2 * c) hj (by omega)
          (by simpa [gadgetRow, hmate_j] using hpl) (by omega) (by omega) (by omega) hcj.2.2.1
      · exact hpo_case2 j 2 (18 * j + 3) (18 * i + 2 * c) hj (by omega)
          (by simpa [gadgetRow, hmate_j] using hpl) (by omega) (by omega) (by omega) hcj.2.2.2.2.1
    exact hM.not_blockingPair ⟨by omega, (hwf.acceptable_iff ha_lt).mpr hpo_i.1, hpo_i, hpo_j⟩
  · -- Show `M = gadgetMatchingOfCover G C` agent by agent.
    apply SRIMatching.ext
    have hlen_MC : (gadgetMatchingOfCover G C).partner.length = 18 * n := by
      have hmatch_eq : (gadgetMatchingOfCover G C).partner =
          (List.range n).flatMap fun a =>
            blockPartnerList (18 * a) (decide (G.distinctVertices.getD a 0 ∈ C)) := by
        unfold gadgetMatchingOfCover blockPartnerList
        refine List.flatMap_congr fun a _ => ?_
        by_cases h : G.distinctVertices.getD a 0 ∈ C <;>
          simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hmatch_eq]; clear hmatch_eq
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
        have : (blockPartnerList (18 * k)
            (decide (G.distinctVertices.getD k 0 ∈ C))).length = 18 := by
          cases decide (G.distinctVertices.getD k 0 ∈ C) <;> rfl
        rw [this]; ring
    apply List.ext_getElem (by rw [hM.1.1, hn, hlen_MC])
    intro a ha₁ ha₂
    rw [← List.getD_eq_getElem M.partner none ha₁,
      ← List.getD_eq_getElem (gadgetMatchingOfCover G C).partner none ha₂]
    change M.ofPartner a = (gadgetMatchingOfCover G C).ofPartner a
    have ha_lt : a < 18 * n := by omega
    have hi : a / 18 < n := by omega
    have hr : a % 18 < 18 := by omega
    have ha_eq : a = 18 * (a / 18) + a % 18 := by omega
    set i := a / 18
    set r := a % 18
    rw [ha_eq, gadgetMatchingOfCover_ofPartner C hi hr]
    by_cases h01 : M.ofPartner (18 * i + 0) = some (18 * i + 1)
    · have hiC : G.distinctVertices.getD i 0 ∈ C := (hmem_C i hi).mpr h01
      rw [decide_eq_true hiC]
      have hc1 := hcase1 i hi h01
      have hw0 := hwx i hi 0 (by omega)
      have hw1 := hwx i hi 1 (by omega)
      have hw2 := hwx i hi 2 (by omega)
      have hw3 := hwx i hi 3 (by omega)
      have hw4 := hwx i hi 4 (by omega)
      interval_cases r
      · exact h01
      · exact hc1.1
      · exact hc1.2.1
      · exact hc1.2.2.1
      · exact hc1.2.2.2.1
      · exact hc1.2.2.2.2.1
      · exact hc1.2.2.2.2.2.1
      · exact hc1.2.2.2.2.2.2
      · exact hw0.1
      · exact hw1.1
      · exact hw2.1
      · exact hw3.1
      · exact hw4.1
      · exact hw0.2
      · exact hw1.2
      · exact hw2.2
      · exact hw3.2
      · exact hw4.2
    · have hiC : G.distinctVertices.getD i 0 ∉ C := fun h => h01 ((hmem_C i hi).mp h)
      rw [decide_eq_false hiC]
      have hc2 := hcase2 i hi h01
      have hw0 := hwx i hi 0 (by omega)
      have hw1 := hwx i hi 1 (by omega)
      have hw2 := hwx i hi 2 (by omega)
      have hw3 := hwx i hi 3 (by omega)
      have hw4 := hwx i hi 4 (by omega)
      interval_cases r
      · exact hc2.1
      · exact hc2.2.1
      · exact hc2.2.2.1
      · exact hc2.2.2.2.1
      · exact hc2.2.2.2.2.1
      · exact hc2.2.2.2.2.2.1
      · exact hc2.2.2.2.2.2.2.1
      · exact hc2.2.2.2.2.2.2.2
      · exact hw0.1
      · exact hw1.1
      · exact hw2.1
      · exact hw3.1
      · exact hw4.1
      · exact hw0.2
      · exact hw1.2
      · exact hw2.2
      · exact hw3.2
      · exact hw4.2

/-! ### Per-agent rank formula for `gadgetMatchingOfCover` -/

/-- Exact rank of each agent `18 * i + r` in `gadgetMatchingOfCover G C` within
`cubicToGadgetSRI G right`. -/
theorem block_rank_val {G : Cslib.Complexity.Graph} (right : Bool) (hcub : IsCubicGraph G)
    (C : Finset ℕ) {i r : ℕ} (hi : i < G.distinctVertices.length) (hr : r < 18) :
    (match (gadgetMatchingOfCover G C).ofPartner (18 * i + r) with
      | some b => (cubicToGadgetSRI G right).rank (18 * i + r) b
      | none => 0) =
    if G.distinctVertices.getD i 0 ∈ C then
      if r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 then 3
      else if r = 6 then (if right then 2 else 1)
      else 1
    else
      if r = 0 ∨ r = 2 ∨ r = 4 then 3
      else if r = 6 then (if right then 3 else 2)
      else 1 := by
  have hrank : ∀ {r' : ℕ}, r' < 18 → ∀ b,
      (cubicToGadgetSRI G right).rank (18 * i + r') b =
        if b ∈ gadgetRow G right i r' then (gadgetRow G right i r').idxOf b + 1 else 0 := by
    intro r' hr' b
    change (if b ∈ (cubicToGadgetSRI G right).prefList (18 * i + r') then
      ((cubicToGadgetSRI G right).prefList (18 * i + r')).idxOf b + 1 else 0) = _
    rw [cubicToGadgetSRI_prefList right hi hr']
  set j0 := (nbrsIdx G i).getD 0 0; set s0 := (nbrsIdx G j0).idxOf i
  obtain ⟨_, hne0, _, hs0, hm0, _⟩ := gadgetMate_spec hcub hi (by omega : 0 < 3)
  set j1 := (nbrsIdx G i).getD 1 0; set s1 := (nbrsIdx G j1).idxOf i
  obtain ⟨_, hne1, _, hs1, hm1, _⟩ := gadgetMate_spec hcub hi (by omega : 1 < 3)
  set j2 := (nbrsIdx G i).getD 2 0; set s2 := (nbrsIdx G j2).idxOf i
  obtain ⟨_, hne2, _, hs2, hm2, _⟩ := gadgetMate_spec hcub hi (by omega : 2 < 3)
  rw [gadgetMatchingOfCover_ofPartner C hi hr]
  have h1 : ∀ a b : ℕ, (if b ∈ [a] then [a].idxOf b + 1 else 0) = if b = a then 1 else 0 := by
    intro a b; by_cases h : b = a <;> simp [h]
  have h2 : ∀ a b : ℕ, a ≠ b →
      (if a ∈ [a, b] then [a, b].idxOf a + 1 else 0) = 1 := by
    intro a b _; simp
  have h3_1 : ∀ a b c : ℕ, (if a ∈ [a, b, c] then [a, b, c].idxOf a + 1 else 0) = 1 := by
    intro a b c; simp
  have h3_2 : ∀ a b c : ℕ, a ≠ b → (if b ∈ [a, b, c] then [a, b, c].idxOf b + 1 else 0) = 2 := by
    intro a b c hab; simp [List.idxOf_cons_ne _ hab]
  have h3_3 : ∀ a b c : ℕ, a ≠ c → b ≠ c →
      (if c ∈ [a, b, c] then [a, b, c].idxOf c + 1 else 0) = 3 := by
    intro a b c hac hbc; simp [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc]
  by_cases hiC : G.distinctVertices.getD i 0 ∈ C
  · simp only [hiC, decide_true, ↓reduceIte]
    interval_cases r <;>
      simp only [blockPartnerList, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        hrank (by omega), gadgetRow, hm0, hm1, hm2,
        Nat.reduceEqDiff, or_self, false_or, or_false]
    all_goals first
      | exact h3_1 _ _ _
      | exact h3_3 _ _ _ (by omega) (by omega)
      | exact h2 _ _ (by omega)
      | (rw [h1]; simp)
      | (cases right <;> [exact h3_1 _ _ _; exact h3_2 _ _ _ (by omega)])
  · simp only [hiC, decide_false, ↓reduceIte]
    interval_cases r <;>
      simp only [blockPartnerList, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
        List.getD_cons_succ, hrank (by omega), gadgetRow, hm0, hm1, hm2,
        Nat.reduceEqDiff, or_self, false_or, or_false]
    all_goals first
      | exact h3_1 _ _ _
      | exact h3_3 _ _ _ (by omega) (by omega)
      | exact h2 _ _ (by omega)
      | (rw [h1]; simp)
      | (cases right <;> [exact h3_2 _ _ _ (by omega); exact h3_3 _ _ _ (by omega) (by omega)])

/-! ### Polynomial-time certificate for `cubicToGadgetSRI` -/

private theorem computableInPolyTime_gadgetMate (c : ℕ) :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => gadgetMate p.1 p.2 c)
      (encPair encGraph encUnary) encNat := by
  unfold gadgetMate
  let E := encPair encGraph encUnary
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1) E encGraph :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hj_u : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (nbrsIdx p.1 p.2).getD c 0) E encUnary :=
    ComputableInPolyTime.listGetDWithInput computableInPolyTime_nbrsIdx
      (ComputableInPolyTime.const c) 0
  have hnb_j : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => nbrsIdx p.1 ((nbrsIdx p.1 p.2).getD c 0))
      E (encList encUnary) :=
    poly_congr_slg (computableInPolyTime_nbrsIdx.comp (hG.prod hj_u))
      fun _ => by dsimp only [Function.comp_def]
  have hs_u : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => (nbrsIdx p.1 ((nbrsIdx p.1 p.2).getD c 0)).idxOf p.2)
      E encUnary :=
    ComputableInPolyTime.idxOfWithInput hnb_j hi
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 18)
      (ComputableInPolyTime.unary_to_binary.comp hj_u))
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_to_binary.comp hs_u))

/-- **Polynomial-time certificate for `cubicToGadgetSRI`**. -/
@[fun_prop]
theorem computableInPolyTime_cubicToGadgetSRI (right : Bool) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph => cubicToGadgetSRI G right)
      encGraph encSRIInstance := by
  unfold cubicToGadgetSRI
  have hrn : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices)
  have hblock : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range 18).map fun r => gadgetRow p.1 right p.2 r)
      (encPair encGraph encUnary) (encList (encList encNat)) := by
    let E := encPair encGraph encUnary
    have hb : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 18 * p.2) E encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 18)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    have addk : ∀ k : ℕ,
        ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 18 * p.2 + k) E encNat :=
      fun k => ComputableInPolyTime.binary_add' hb (ComputableInPolyTime.const k)
    have mk1 := fun (f : Cslib.Complexity.Graph × ℕ → ℕ)
        (hf : ComputableInPolyTime f E encNat) =>
      ComputableInPolyTime.cons' hf (ComputableInPolyTime.const [])
    have mk2 := fun (f1 f2 : Cslib.Complexity.Graph × ℕ → ℕ)
        (h1 : ComputableInPolyTime f1 E encNat) (h2 : ComputableInPolyTime f2 E encNat) =>
      ComputableInPolyTime.cons' h1 (mk1 f2 h2)
    have mk3 := fun (f1 f2 f3 : Cslib.Complexity.Graph × ℕ → ℕ)
        (h1 : ComputableInPolyTime f1 E encNat) (h2 : ComputableInPolyTime f2 E encNat)
        (h3 : ComputableInPolyTime f3 E encNat) =>
      ComputableInPolyTime.cons' h1 (mk2 f2 f3 h2 h3)
    have hr0 := mk3 _ _ _ (addk 1) (computableInPolyTime_gadgetMate 0) (addk 7)
    have hr1 := mk3 _ _ _ (addk 2) (addk 8) (addk 0)
    have hr2 := mk3 _ _ _ (addk 3) (computableInPolyTime_gadgetMate 1) (addk 1)
    have hr3 := mk3 _ _ _ (addk 4) (addk 9) (addk 2)
    have hr4 := mk3 _ _ _ (addk 5) (computableInPolyTime_gadgetMate 2) (addk 3)
    have hr5 := mk3 _ _ _ (addk 6) (addk 10) (addk 4)
    have hr6 : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => gadgetRow p.1 right p.2 6)
        E (encList encNat) := by
      cases right
      · exact poly_congr_slg (mk3 _ _ _ (addk 7) (addk 5) (addk 11)) fun _ => rfl
      · exact poly_congr_slg (mk3 _ _ _ (addk 11) (addk 7) (addk 5)) fun _ => rfl
    have hr7 := mk3 _ _ _ (addk 0) (addk 12) (addk 6)
    have hr8 := mk2 _ _ (addk 13) (addk 1)
    have hr9 := mk2 _ _ (addk 14) (addk 3)
    have hr10 := mk2 _ _ (addk 15) (addk 5)
    have hr11 := mk2 _ _ (addk 16) (addk 6)
    have hr12 := mk2 _ _ (addk 17) (addk 7)
    have hr13 := mk1 _ (addk 8)
    have hr14 := mk1 _ (addk 9)
    have hr15 := mk1 _ (addk 10)
    have hr16 := mk1 _ (addk 11)
    have hr17 := mk1 _ (addk 12)
    have hlist :=
      ComputableInPolyTime.cons' hr0 (ComputableInPolyTime.cons' hr1
      (ComputableInPolyTime.cons' hr2 (ComputableInPolyTime.cons' hr3
      (ComputableInPolyTime.cons' hr4 (ComputableInPolyTime.cons' hr5
      (ComputableInPolyTime.cons' hr6 (ComputableInPolyTime.cons' hr7
      (ComputableInPolyTime.cons' hr8 (ComputableInPolyTime.cons' hr9
      (ComputableInPolyTime.cons' hr10 (ComputableInPolyTime.cons' hr11
      (ComputableInPolyTime.cons' hr12 (ComputableInPolyTime.cons' hr13
      (ComputableInPolyTime.cons' hr14 (ComputableInPolyTime.cons' hr15
      (ComputableInPolyTime.cons' hr16 (ComputableInPolyTime.cons' hr17
        (ComputableInPolyTime.const []))))))))))))))))))
    exact poly_congr_slg hlist fun p => rfl
  exact poly_congr_slg (computableInPolyTime_mkSRIInstance.comp
    (ComputableInPolyTime.flatMapWith
      (f := fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range 18).map fun r => gadgetRow p.1 right p.2 r)
      hblock ComputableInPolyTime.id' hrn)) fun _ => by dsimp only [Function.comp_def]

end Papers.arxiv_2110_02555
