module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Tom Gur, Igor Shinkar,
   "Derandomization of Cell Sampling", arXiv:2108.05970, https://arxiv.org/abs/2108.05970.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2108_05970.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_05970.MultigraphOps
import Papers.arxiv_2108_05970.Tadpole

/-!
# Dense Subgraphs in Multigraphs (Lemmas 5 & 6, Theorem 2 Part 1)

This module proves the multigraph density lemmas of Alexander Golovnev, Tom Gur, and Igor
Shinkar, *Derandomization of Cell Sampling* (`arXiv:2108.05970`):

* **Lemma 5 (``)**: Every multigraph on `s ≥ 2` vertices with
  `m ≥ s * (1 + ε)` edges (`ε > 0`) contains a subset `S` of at most `8 * log₂(s) * ⌈1 / ε⌉`
  vertices spanning at least `|S| + 1` edges.
* **Theorem 2, Part 1 (``)**: Specialization of Lemma 5 to `ε ∈ (0, 1]`.
* **Lemma 6 (``)**: Every multigraph on `s ≥ 2` vertices with
  `m ≥ 2s + g + 1` edges (`g ≥ 1`) contains a subset `S` of at most `8 * g * log₂(s)` vertices
  spanning at least `|S| + g` edges, together with a sharp `5 * g * log₂(s)` variant for `s ≥ 32`
  used in the `t = 2` base case of Theorem 2 Part 2, and a concrete `1`-vertex, `4`-self-loop
  counterexample showing the need for the `s ≥ 2` hypothesis omitted in Lemma 6's text.

## Main results

* `Papers.arxiv_2108_05970.lemma_S_plus_one_edges`: Lemma 5 (``).
* `Papers.arxiv_2108_05970.thm_main_graph_part1`: Theorem 2, Part 1 (``).
* `Papers.arxiv_2108_05970.lemma_gap`: Lemma 6 (``, with `s ≥ 2`).
* `Papers.arxiv_2108_05970.lemma_gap_sharp`: `5 * g * log₂(s)` tightening for `s ≥ 32`.
* `Papers.arxiv_2108_05970.lemma_gap_counterexample_card_one`: counterexample for `s = 1`.
-/

public section

namespace Papers.arxiv_2108_05970

open Finset
open scoped BigOperators

section LemmaFive

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- Core dense-subgraph construction on a minimum-degree-`≥ 3` multigraph `G₁` with `|V₁| ≤ s`:
produces a subset `S' ⊆ V₁` spanning at least `|S'| + 1` edges with
`|S'| + 1 ≤ 8 * log₂(s)` (and `|S'| ≤ 5 * log₂(s)` when `s ≥ 32`). -/
private lemma dense_subset_of_minDegree_three {V₁ E₁ : Type*} [Fintype V₁] [Fintype E₁]
    (G₁ : Combinatorics.Multigraph V₁ E₁) [Nonempty V₁]
    (hmin3 : ∀ u : V₁, 3 ≤ G₁.vertexDegree u) {s : ℕ} (hs : 2 ≤ s) (hV₁_le : Fintype.card V₁ ≤ s) :
    ∃ S' : Finset V₁, S'.card + 1 ≤ spannedEdgeCount G₁ S' ∧
      ((S'.card : ℝ) + 1 ≤ 8 * Real.logb 2 s) ∧
      (32 ≤ s → (S'.card : ℝ) ≤ 5 * Real.logb 2 s) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
    exact_mod_cast hs
  have hlog_mono : ∀ {n : ℕ}, 2 ≤ n → n ≤ s → Real.logb 2 n ≤ Real.logb 2 s := fun hn hns ↦
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hns)
  have hlog32 : 32 ≤ s → (5 : ℝ) ≤ Real.logb 2 s := fun h32 ↦ by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos]
    have : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
    rw [this]; exact_mod_cast h32
  rcases Nat.lt_or_ge (Fintype.card V₁) 2 with hV1_lt | hV1_ge
  · have hcard1 : Fintype.card V₁ = 1 := by
      have : 0 < Fintype.card V₁ := Fintype.card_pos
      omega
    obtain ⟨v₁⟩ := ‹Nonempty V₁›
    have hhand := G₁.handshaking_sum_degree
    have hsum : 3 ≤ ∑ u : V₁, G₁.vertexDegree u := by
      calc 3 ≤ G₁.vertexDegree v₁ := hmin3 v₁
        _ ≤ ∑ u : V₁, G₁.vertexDegree u :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₁)
    have hm2 : 2 ≤ Fintype.card E₁ := by omega
    refine ⟨Finset.univ, ?_, ?_, ?_⟩
    · rw [spannedEdgeCount_univ, Finset.card_univ, hcard1]; omega
    · rw [Finset.card_univ, hcard1]; norm_num; linarith
    · intro _; rw [Finset.card_univ, hcard1]; norm_num; linarith
  · obtain ⟨v₁⟩ := ‹Nonempty V₁›
    obtain ⟨pV₁, pE₁, cV₁, cE₁, htad₁, hsharp₁, h4log₁⟩ :=
      claim_bfs_tadpole_sharp G₁ v₁ hV1_ge (by have := hmin3 v₁; omega) (fun u _ ↦ hmin3 u)
    let C : Finset V₁ := cV₁.toFinset
    have hC_card : C.card = cV₁.length := htad₁.cycle.card_toFinset_verts
    have hC_pos : 1 ≤ C.card := hC_card ▸ htad₁.cycle.length_pos
    have hp1_pos : 1 ≤ pV₁.length := by rw [htad₁.path.length_eq]; omega
    have hC_le_4log : (C.card : ℝ) ≤ 4 * Real.logb 2 s - 1 := by
      have h1 : Real.logb 2 (Fintype.card V₁) ≤ Real.logb 2 s := hlog_mono hV1_ge hV₁_le
      have hp1_r : (1 : ℝ) ≤ pV₁.length := by exact_mod_cast hp1_pos
      rw [hC_card]; linarith
    have hC_sharp : 32 ≤ s → (C.card : ℝ) ≤ 2 * Real.logb 2 s + 3 := by
      intro h32
      have h5 := hlog32 h32
      have h1 : Real.logb 2 (Fintype.card V₁) ≤ Real.logb 2 s := hlog_mono hV1_ge hV₁_le
      have hmax : max (4 : ℝ) (2 * Real.logb 2 (Fintype.card V₁) + 4) ≤
          2 * Real.logb 2 s + 4 := max_le (by linarith) (by linarith)
      have hp1_r : (1 : ℝ) ≤ pV₁.length := by exact_mod_cast hp1_pos
      rw [hC_card]; linarith
    by_cases hcross : (cutEdges G₁ C).Nonempty
    · -- Case 2: C is not a connected component; contract C into `none` in G₂.
      let G₂ := contractSubset G₁ C
      obtain ⟨e₀, he₀⟩ := hcross
      have hcross' : ∃ e : E₁, (∃ u ∈ C, u ∈ G₁.ends e) ∧ (∃ w ∉ C, w ∈ G₁.ends e) :=
        ⟨e₀, mem_cutEdges_iff.mp he₀⟩
      obtain ⟨_, ⟨w₀, hw₀, _⟩⟩ := mem_cutEdges_iff.mp he₀
      have hC_lt : C.card < Fintype.card V₁ := by
        have hsub : C ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun h ↦ hw₀ (h ▸ Finset.mem_univ _)
        simpa using Finset.card_lt_card hsub
      have hV2_card : Fintype.card (Option {u : V₁ // u ∉ C}) = Fintype.card V₁ - C.card + 1 :=
        contractSubset_card_verts C
      have hV2_ge : 2 ≤ Fintype.card (Option {u : V₁ // u ∉ C}) := by omega
      have hV2_le : Fintype.card (Option {u : V₁ // u ∉ C}) ≤ s := by omega
      have hdeg_none : 1 ≤ G₂.vertexDegree none :=
        contractSubset_vertexDegree_none_pos G₁ C hcross'
      have hdeg_some : ∀ u : Option {u : V₁ // u ∉ C}, u ≠ none → 3 ≤ G₂.vertexDegree u := by
        intro u hu
        cases u with
        | none => exact absurd rfl hu
        | some w =>
          rw [contractSubset_vertexDegree_some]
          exact hmin3 w.1
      obtain ⟨pV₂, pE₂, cV₂, cE₂, htad₂, hsharp₂, h4log₂⟩ :=
        claim_bfs_tadpole_sharp G₂ none hV2_ge hdeg_none hdeg_some
      let S₂ : Finset (Option {u : V₁ // u ∉ C}) := pV₂.toFinset ∪ cV₂.toFinset
      have hnone_mem : none ∈ S₂ := by
        apply Finset.mem_union_left
        rw [List.mem_toFinset]
        exact List.mem_of_head? htad₂.start_eq
      let S' : Finset V₁ := liftContractSet C S₂
      have hS2_card : S₂.card = pV₂.length + cV₂.length - 1 := htad₂.card_union_verts
      have hS'_card : S'.card = C.card + pV₂.length + cV₂.length - 2 := by
        rw [card_liftContractSet, ite_eq_left_iff.mpr fun h ↦ absurd hnone_mem h, hS2_card]
        have hp2 : 1 ≤ pV₂.length := by rw [htad₂.path.length_eq]; omega
        have hc2 : 1 ≤ cV₂.length := htad₂.cycle.length_pos
        omega
      have hS2_edges : pV₂.length + cV₂.length - 1 ≤ spannedEdgeCount G₂ S₂ := by
        rw [← htad₂.card_union_edges, spannedEdgeCount_eq_card]
        refine Finset.card_le_card fun e he ↦ ?_
        rcases Finset.mem_union.mp he with hp | hc
        · exact spannedEdges_mono Finset.subset_union_left
            (htad₂.path.mem_spannedEdges (List.mem_toFinset.mp hp))
        · exact spannedEdges_mono Finset.subset_union_right
            (htad₂.cycle.mem_spannedEdges (List.mem_toFinset.mp hc))
      have hC_edges : C.card ≤ spannedEdgeCount G₁ C := by
        rw [hC_card]; exact htad₁.cycle.length_le_spannedEdgeCount
      have hS'_edges : S'.card + 1 ≤ spannedEdgeCount G₁ S' := by
        have hlift : spannedEdgeCount G₁ C + spannedEdgeCount G₂ S₂ ≤ spannedEdgeCount G₁ S' :=
          liftContractSet_spannedEdgeCount G₁ C S₂
        have hp2 : 1 ≤ pV₂.length := by rw [htad₂.path.length_eq]; omega
        have hc2 : 1 ≤ cV₂.length := htad₂.cycle.length_pos
        omega
      have h4log₂_s : (pV₂.length + cV₂.length : ℝ) ≤ 4 * Real.logb 2 s :=
        h4log₂.trans (by linarith [hlog_mono hV2_ge hV2_le])
      have hS'_card_r : (S'.card : ℝ) = (C.card : ℝ) + (pV₂.length + cV₂.length : ℝ) - 2 := by
        have hp2 : 1 ≤ pV₂.length := by rw [htad₂.path.length_eq]; omega
        have hc2 : 1 ≤ cV₂.length := htad₂.cycle.length_pos
        rw [hS'_card]
        have h2le : 2 ≤ C.card + pV₂.length + cV₂.length := by omega
        rw [Nat.cast_sub h2le, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        ring
      refine ⟨S', hS'_edges, by linarith, fun h32 ↦ ?_⟩
      have h5 := hlog32 h32
      have hC_sh := hC_sharp h32
      have h2_sh : (pV₂.length + cV₂.length : ℝ) ≤ 2 * Real.logb 2 s + 4 :=
        hsharp₂.trans (max_le (by linarith) (by linarith [hlog_mono hV2_ge hV2_le]))
      linarith
    · -- Case 1: C is a connected component of G₁, so handshaking gives ≥ 3|C|/2 ≥ |C| + 1 edges.
      have hsum := sum_vertexDegree_eq_two_mul_spanned_add_cut G₁ C
      have hcut0 : (cutEdges G₁ C).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hcross)
      rw [hcut0, add_zero] at hsum
      have hdeg_sum : 3 * C.card ≤ ∑ w ∈ C, G₁.vertexDegree w := by
        calc 3 * C.card = ∑ _w ∈ C, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ C, G₁.vertexDegree w := Finset.sum_le_sum fun w _ ↦ hmin3 w
      have hC_edges : C.card + 1 ≤ spannedEdgeCount G₁ C := by omega
      refine ⟨C, hC_edges, by linarith, fun h32 ↦ ?_⟩
      have h5 := hlog32 h32
      have hC_sh := hC_sharp h32
      linarith

/-- Degree-2 contraction and expansion for a minimal dense induced submultigraph `H = G[U]`. -/
private lemma dense_subset_of_minimal_dense (G : Combinatorics.Multigraph V E)
    {ε : ℝ} (hε : 0 < ε) (hs : 2 ≤ Fintype.card V)
    (hm : (Fintype.card V : ℝ) * (1 + ε) ≤ (Fintype.card E : ℝ)) :
    ∃ S : Finset V, S.card + 1 ≤ spannedEdgeCount G S ∧
      (S.card : ℝ) ≤ 8 * Real.logb 2 (Fintype.card V) * (Nat.ceil (1 / ε) : ℝ) ∧
      (ε = 1 → 32 ≤ Fintype.card V → (S.card : ℝ) ≤ 5 * Real.logb 2 (Fintype.card V)) := by
  classical
  let fam : Finset (Finset V) := Finset.univ.powerset.filter fun U ↦
    U.Nonempty ∧ (U.card : ℝ) * (1 + ε) ≤ (spannedEdgeCount G U : ℝ)
  have huniv_mem : Finset.univ ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    · rw [Finset.card_univ, spannedEdgeCount_univ]; exact hm
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image fam Finset.card ⟨Finset.univ, huniv_mem⟩
  obtain ⟨_, hU_ne, hU_dense⟩ := Finset.mem_filter.mp hU_mem
  let H := induceMultigraph G U
  have : Nonempty U := Finset.Nonempty.coe_sort hU_ne
  have hmin_sub : ∀ W : Finset V, W ⊆ U → W.Nonempty → W.card < U.card →
      (spannedEdgeCount G W : ℝ) < (W.card : ℝ) * (1 + ε) := by
    intro W hWU hWne hWlt
    by_contra hge
    push Not at hge
    have hWmem : W ∈ fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hWne, hge⟩
    have := hU_min W hWmem
    omega
  -- Property 1 & 2: Every vertex in `H = G[U]` has degree `≥ 2`.
  have hdeg_ge_two : ∀ u : U, 2 ≤ H.vertexDegree u := by
    intro u
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hU_ne) with hU1 | hU2
    · have hhand := H.handshaking_sum_degree
      have hcardU : Fintype.card U = 1 := by simpa using hU1.symm
      have hE : (1 : ℝ) + ε ≤ (Fintype.card (spannedEdges G U) : ℝ) := by
        have h1 : (U.card : ℝ) = 1 := by exact_mod_cast hU1.symm
        rw [Fintype.card_coe, ← spannedEdgeCount_eq_card]
        rw [h1, one_mul] at hU_dense; exact hU_dense
      have hE2 : 2 ≤ Fintype.card (spannedEdges G U) := by
        have : (1 : ℝ) < (Fintype.card (spannedEdges G U) : ℝ) := by linarith
        exact_mod_cast this
      have hsum_eq : ∑ w : U, H.vertexDegree w = H.vertexDegree u := by
        have huniv_eq : (Finset.univ : Finset U) = {u} := by
          ext w
          have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w u),
            fun _ ↦ Finset.mem_univ _⟩
        rw [huniv_eq, Finset.sum_singleton]
      omega
    · let W : Finset V := U.erase u.1
      have hW_sub : W ⊆ U := Finset.erase_subset _ _
      have hW_card : W.card = U.card - 1 := Finset.card_erase_of_mem u.2
      have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
      have hW_lt : W.card < U.card := by omega
      have hdiff_le : spannedEdgeCount G U - spannedEdgeCount G W ≤ H.vertexDegree u := by
        have hsubE : spannedEdges G W ⊆ spannedEdges G U := spannedEdges_mono hW_sub
        rw [spannedEdgeCount_eq_card, spannedEdgeCount_eq_card, ← Finset.card_sdiff_of_subset hsubE,
          induceMultigraph_vertexDegree]
        calc (spannedEdges G U \ spannedEdges G W).card
            = ∑ _e ∈ spannedEdges G U \ spannedEdges G W, 1 := by simp
          _ ≤ ∑ e ∈ spannedEdges G U \ spannedEdges G W, G.edgeIncidenceCount u.1 e := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              rw [Finset.mem_sdiff] at he
              have hu_mem : u.1 ∈ G.ends e := by
                by_contra hnot
                apply he.2
                rw [mem_spannedEdges_iff]
                intro v hv
                exact Finset.mem_erase.mpr
                  ⟨fun hvu ↦ hnot (hvu ▸ hv), mem_spannedEdges_iff.mp he.1 v hv⟩
              exact (G.edgeIncidenceCount_pos_iff).mpr hu_mem
          _ ≤ ∑ e ∈ spannedEdges G U, G.edgeIncidenceCount u.1 e :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hW_bad := hmin_sub W hW_sub hW_ne hW_lt
      have hcard_r : (W.card : ℝ) = (U.card : ℝ) - 1 := by
        rw [hW_card, Nat.cast_sub (by omega), Nat.cast_one]
      have hdiff_r : (spannedEdgeCount G U : ℝ) - (spannedEdgeCount G W : ℝ) ≤ 1 := by
        have hle : spannedEdgeCount G W ≤ spannedEdgeCount G U := spannedEdgeCount_mono hW_sub
        have h1 : (spannedEdgeCount G U - spannedEdgeCount G W : ℕ) ≤ 1 := by omega
        have h2 : ((spannedEdgeCount G U - spannedEdgeCount G W : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast h1
        rwa [Nat.cast_sub hle] at h2
      nlinarith
  -- Property 3: No nonempty `P ⊆ U` with `∀ w ∈ P, deg_H(w) = 2` has empty cut in `H`.
  have hno_deg2_comp : ∀ P : Finset U, P.Nonempty → (∀ w ∈ P, H.vertexDegree w = 2) →
      (cutEdges H P).Nonempty := by
    intro P hPne hPdeg
    by_contra hno
    have hsum := sum_vertexDegree_eq_two_mul_spanned_add_cut H P
    have hcut0 : (cutEdges H P).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hno)
    rw [hcut0, add_zero] at hsum
    have hsum2 : ∑ w ∈ P, H.vertexDegree w = 2 * P.card := by
      calc ∑ w ∈ P, H.vertexDegree w = ∑ _w ∈ P, 2 := Finset.sum_congr rfl hPdeg
        _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hEP : spannedEdgeCount H P = P.card := by omega
    let Pv : Finset V := P.map ⟨Subtype.val, Subtype.val_injective⟩
    have hPv_sub : Pv ⊆ U := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact w.2
    have hPv_card : Pv.card = P.card := Finset.card_map _
    have hEPv : spannedEdgeCount G Pv = P.card := by
      rw [← induceMultigraph_spannedEdgeCount G U P, hEP]
    let W : Finset V := U \ Pv
    have hW_sub : W ⊆ U := Finset.sdiff_subset
    have hW_card : W.card = U.card - P.card := by
      rw [Finset.card_sdiff_of_subset hPv_sub, hPv_card]
    have hW_ne : W.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hEq : Pv = U := Finset.Subset.antisymm hPv_sub hempty
      rw [← hEq, hEPv, hPv_card] at hU_dense
      have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
      nlinarith
    have hW_lt : W.card < U.card := by
      have := Finset.card_pos.mpr hPne
      have : P.card ≤ U.card := hPv_card ▸ Finset.card_le_card hPv_sub
      omega
    have hE_split : spannedEdgeCount G U ≤ spannedEdgeCount G Pv + spannedEdgeCount G W := by
      have hsub : spannedEdges G U ⊆ spannedEdges G Pv ∪ spannedEdges G W := by
        intro e heU
        by_cases htouch : ∃ w ∈ P, w ∈ H.ends ⟨e, heU⟩
        · apply Finset.mem_union_left
          rw [mem_spannedEdges_iff]
          intro v hv
          have hvU : v ∈ U := mem_spannedEdges_iff.mp heU v hv
          have hvP : (⟨v, hvU⟩ : U) ∈ P := by
            by_contra hvnot
            exact hno ⟨⟨e, heU⟩, mem_cutEdges_iff.mpr
              ⟨htouch, ⟨⟨v, hvU⟩, hvnot, mem_induceMultigraph_ends_iff.mpr hv⟩⟩⟩
          exact Finset.mem_map.mpr ⟨⟨v, hvU⟩, hvP, rfl⟩
        · apply Finset.mem_union_right
          rw [mem_spannedEdges_iff]
          intro v hv
          have hvU : v ∈ U := mem_spannedEdges_iff.mp heU v hv
          refine Finset.mem_sdiff.mpr ⟨hvU, fun hvPv ↦ ?_⟩
          rcases Finset.mem_map.mp hvPv with ⟨w, hwP, hwv⟩
          have hw_eq : w = ⟨v, hvU⟩ := Subtype.ext hwv
          exact htouch ⟨w, hwP, hw_eq ▸ mem_induceMultigraph_ends_iff.mpr hv⟩
      rw [spannedEdgeCount_eq_card, spannedEdgeCount_eq_card, spannedEdgeCount_eq_card]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hW_bad := hmin_sub W hW_sub hW_ne hW_lt
    have hPU_le : P.card ≤ U.card := hPv_card ▸ Finset.card_le_card hPv_sub
    have hW_card_r : (W.card : ℝ) = (U.card : ℝ) - (P.card : ℝ) := by
      rw [hW_card, Nat.cast_sub hPU_le]
    have hE_r : (spannedEdgeCount G U : ℝ) ≤ (P.card : ℝ) + (spannedEdgeCount G W : ℝ) := by
      rw [← hEPv]; exact_mod_cast hE_split
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
    nlinarith
  -- Partition `U` into `V₁ = {u ∈ U | deg_H(u) ≥ 3}` and `V₂ = {u ∈ U | deg_H(u) = 2}`.
  let V₁ : Finset U := Finset.univ.filter fun u ↦ 3 ≤ H.vertexDegree u
  let V₂ : Finset U := Finset.univ.filter fun u ↦ H.vertexDegree u = 2
  have hV₁_ne : V₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall2 : ∀ w ∈ (Finset.univ : Finset U), H.vertexDegree w = 2 := by
      intro w _
      have hge := hdeg_ge_two w
      have hnot3 : ¬ 3 ≤ H.vertexDegree w := fun h3 ↦ by
        have : w ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      omega
    obtain ⟨e, he⟩ := hno_deg2_comp Finset.univ Finset.univ_nonempty hall2
    obtain ⟨_, ⟨z, hz, _⟩⟩ := mem_cutEdges_iff.mp he
    exact hz (Finset.mem_univ z)
  have : Nonempty V₁ := Finset.Nonempty.coe_sort hV₁_ne
  let H₂ := induceMultigraph H V₂
  let Comp := H₂.toSimpleGraph.ConnectedComponent
  have : Finite Comp := Finite.of_surjective H₂.toSimpleGraph.connectedComponentMk Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  let compVerts : Comp → Finset U := fun C ↦
    (Finset.univ.filter fun w : V₂ ↦ H₂.toSimpleGraph.connectedComponentMk w = C).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hcomp_ne : ∀ C : Comp, (compVerts C).Nonempty := by
    intro C
    obtain ⟨w, hw⟩ := C.exists_rep
    exact ⟨w.1, Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩⟩
  have hcomp_sub_V2 : ∀ C : Comp, compVerts C ⊆ V₂ := fun C x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact w.2
  have hcomp_deg2 : ∀ C : Comp, ∀ w ∈ compVerts C, H.vertexDegree w = 2 := fun C w hw ↦
    (Finset.mem_filter.mp (hcomp_sub_V2 C hw)).2
  have hcomp_cut_in_V1 : ∀ C : Comp, ∀ e : spannedEdges G U,
      e ∈ cutEdges H (compVerts C) → ∀ z ∈ H.ends e, z ∉ compVerts C → z ∈ V₁ := by
    intro C e he z hze hzC
    obtain ⟨⟨w, hwC, hwe⟩, _⟩ := mem_cutEdges_iff.mp he
    have hne : w ≠ z := fun h ↦ hzC (h ▸ hwC)
    have hlink : H.ends e = s(w, z) := by
      rcases H.exists_isLink e with ⟨a, b, hab⟩
      rw [hab.ends_eq] at hwe hze ⊢
      rw [Sym2.mem_iff] at hwe hze
      rcases hwe with rfl | rfl <;> rcases hze with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    by_contra hz1
    have hzV2 : z ∈ V₂ := by
      have hge := hdeg_ge_two z
      have hlt3 : ¬ 3 ≤ H.vertexDegree z := fun h3 ↦
        hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hwV2 : w ∈ V₂ := hcomp_sub_V2 C hwC
    have heV2 : e ∈ spannedEdges H V₂ := by
      rw [mem_spannedEdges_iff, hlink]
      intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hadj : H₂.Adj ⟨w, hwV2⟩ ⟨z, hzV2⟩ := by
      rw [H₂.adj_iff]
      refine ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, heV2⟩, ?_⟩
      rw [induceMultigraph_ends_eq]
      have hmem' : ∀ x ∈ s(w, z), x ∈ V₂ := by
        intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      have heq : restrictSym2 (H.ends e) (mem_spannedEdges_iff.mp heV2) =
          restrictSym2 s(w, z) hmem' := by congr 1
      rw [heq, restrictSym2_mk]
    have hreach : H₂.toSimpleGraph.Reachable ⟨w, hwV2⟩ ⟨z, hzV2⟩ :=
      SimpleGraph.Adj.reachable ((H₂.toSimpleGraph_adj).mpr hadj)
    have hcomp_eq : H₂.toSimpleGraph.connectedComponentMk ⟨z, hzV2⟩ = C := by
      rcases Finset.mem_map.mp hwC with ⟨w', hw', hww'⟩
      have hw_eq : w' = ⟨w, hwV2⟩ := Subtype.ext hww'
      have hwC' : H₂.toSimpleGraph.connectedComponentMk ⟨w, hwV2⟩ = C :=
        hw_eq ▸ (Finset.mem_filter.mp hw').2
      rw [← hwC']
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
    exact hzC (Finset.mem_map.mpr
      ⟨⟨z, hzV2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_eq⟩, rfl⟩)
  -- For each component `C` of `H₂`: `|E(H[C])| = |C| - 1`, `|cut(C, V₁)| = 2`, and `|C| < 1 / ε`.
  have hcomp_struct : ∀ C : Comp,
      spannedEdgeCount H (compVerts C) = (compVerts C).card - 1 ∧
      (cutEdges H (compVerts C)).card = 2 ∧
      ((compVerts C).card : ℝ) < 1 / ε := by
    intro C
    have hsum := sum_vertexDegree_eq_two_mul_spanned_add_cut H (compVerts C)
    have hsum2 : ∑ w ∈ compVerts C, H.vertexDegree w = 2 * (compVerts C).card := by
      calc ∑ w ∈ compVerts C, H.vertexDegree w
          = ∑ _w ∈ compVerts C, 2 := Finset.sum_congr rfl (hcomp_deg2 C)
        _ = 2 * (compVerts C).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcut_pos : 1 ≤ (cutEdges H (compVerts C)).card :=
      Finset.card_pos.mpr (hno_deg2_comp (compVerts C) (hcomp_ne C) (hcomp_deg2 C))
    have hconn_C : (induceMultigraph H (compVerts C)).toSimpleGraph.Connected := by
      have : Nonempty (compVerts C) := Finset.Nonempty.coe_sort (hcomp_ne C)
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have haV2 : a.1 ∈ V₂ := hcomp_sub_V2 C a.2
      have hbV2 : b.1 ∈ V₂ := hcomp_sub_V2 C b.2
      have haC : H₂.toSimpleGraph.connectedComponentMk ⟨a.1, haV2⟩ = C := by
        rcases Finset.mem_map.mp a.2 with ⟨w, hw, hwa⟩
        have : w = ⟨a.1, haV2⟩ := Subtype.ext hwa
        exact this ▸ (Finset.mem_filter.mp hw).2
      have hbC : H₂.toSimpleGraph.connectedComponentMk ⟨b.1, hbV2⟩ = C := by
        rcases Finset.mem_map.mp b.2 with ⟨w, hw, hwb⟩
        have : w = ⟨b.1, hbV2⟩ := Subtype.ext hwb
        exact this ▸ (Finset.mem_filter.mp hw).2
      obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
      have hwalk_lift : ∀ {x y : V₂} (w : H₂.toSimpleGraph.Walk x y),
          H₂.toSimpleGraph.connectedComponentMk x = C →
          ∃ hx : x.1 ∈ compVerts C, ∃ hy : y.1 ∈ compVerts C,
            (induceMultigraph H (compVerts C)).toSimpleGraph.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
        intro x y w
        induction w with
        | nil =>
          intro hxC
          have hx : _ ∈ compVerts C := Finset.mem_map.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
          exact ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
        | @cons x y z hadj w' ih =>
          intro hxC
          have hyC : H₂.toSimpleGraph.connectedComponentMk y = C :=
            (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hxC
          obtain ⟨hy, hz, hreach'⟩ := ih hyC
          have hx : x.1 ∈ compVerts C := Finset.mem_map.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
          obtain ⟨hne, e, he⟩ := (H₂.adj_iff).mp ((H₂.toSimpleGraph_adj).mp hadj)
          have hxe : x.1 ∈ H.ends e.1 :=
            mem_induceMultigraph_ends_iff.mp (he ▸ Sym2.mem_mk_left x y)
          have hye : y.1 ∈ H.ends e.1 :=
            mem_induceMultigraph_ends_iff.mp (he ▸ Sym2.mem_mk_right x y)
          have hxy_ne : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
          have he_ends : H.ends e.1 = s(x.1, y.1) := by
            rcases H.exists_isLink e.1 with ⟨p, q, hpq⟩
            rw [hpq.ends_eq] at hxe hye ⊢
            rw [Sym2.mem_iff] at hxe hye
            rcases hxe with hx_eq | hx_eq <;> rcases hye with hy_eq | hy_eq
            · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
            · rw [← hx_eq, ← hy_eq]
            · rw [← hx_eq, ← hy_eq, Sym2.eq_swap]
            · exact absurd (hx_eq.trans hy_eq.symm) hxy_ne
          have heC : e.1 ∈ spannedEdges H (compVerts C) := by
            rw [mem_spannedEdges_iff, he_ends]
            intro t ht; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption
          have hadjC :
              (induceMultigraph H (compVerts C)).toSimpleGraph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
            rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff]
            refine ⟨fun h ↦ hxy_ne (congrArg (fun p : compVerts C ↦ p.1) h), ⟨e.1, heC⟩, ?_⟩
            rw [induceMultigraph_ends_eq]
            have hmem' : ∀ t ∈ s(x.1, y.1), t ∈ compVerts C := by
              intro t ht; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption
            have heq : restrictSym2 (H.ends e.1) (mem_spannedEdges_iff.mp heC) =
                restrictSym2 s(x.1, y.1) hmem' := by congr 1
            rw [heq, restrictSym2_mk]
          exact ⟨hx, hz, hadjC.reachable.trans hreach'⟩
      obtain ⟨_, _, hr⟩ := hwalk_lift walk haC
      exact hr
    have hE_ge : (compVerts C).card - 1 ≤ spannedEdgeCount H (compVerts C) := by
      have h := card_verts_sub_one_le_card_edges_of_connected (induceMultigraph H (compVerts C))
        hconn_C
      rw [Fintype.card_coe, Fintype.card_coe, ← spannedEdgeCount_eq_card] at h
      exact h
    have hposC : 1 ≤ (compVerts C).card := Finset.card_pos.mpr (hcomp_ne C)
    have hE_eq : spannedEdgeCount H (compVerts C) = (compVerts C).card - 1 := by omega
    have hcut_eq : (cutEdges H (compVerts C)).card = 2 := by omega
    have hcard_lt : ((compVerts C).card : ℝ) < 1 / ε := by
      by_contra hge
      push Not at hge
      let Pv : Finset V := (compVerts C).map ⟨Subtype.val, Subtype.val_injective⟩
      have hPv_sub : Pv ⊆ U := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact w.2
      have hPv_card : Pv.card = (compVerts C).card := Finset.card_map _
      let W : Finset V := U \ Pv
      have hW_sub : W ⊆ U := Finset.sdiff_subset
      have hW_ne : W.Nonempty := by
        obtain ⟨u₁, hu₁⟩ := hV₁_ne
        refine ⟨u₁.1, Finset.mem_sdiff.mpr ⟨u₁.2, fun hmem ↦ ?_⟩⟩
        rcases Finset.mem_map.mp hmem with ⟨w, hwC, hwu⟩
        have hw_eq : w = u₁ := Subtype.ext hwu
        have h3 := (Finset.mem_filter.mp hu₁).2
        have h2 := hcomp_deg2 C w hwC
        rw [hw_eq] at h2; omega
      have hW_card : W.card = U.card - (compVerts C).card := by
        rw [Finset.card_sdiff_of_subset hPv_sub, hPv_card]
      have hW_lt : W.card < U.card := by
        have : (compVerts C).card ≤ U.card := hPv_card ▸ Finset.card_le_card hPv_sub
        omega
      have hE_le : spannedEdgeCount G U ≤
          spannedEdgeCount G W + spannedEdgeCount H (compVerts C) +
            (cutEdges H (compVerts C)).card := by
        let E_inc : Finset E :=
          (spannedEdges H (compVerts C) ∪ cutEdges H (compVerts C)).map
            ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : spannedEdges G U ⊆ spannedEdges G W ∪ E_inc := by
          intro e heU
          by_cases htouch : ∃ w ∈ compVerts C, w ∈ H.ends ⟨e, heU⟩
          · apply Finset.mem_union_right
            refine Finset.mem_map.mpr ⟨⟨e, heU⟩, ?_, rfl⟩
            by_cases hout : ∃ z ∉ compVerts C, z ∈ H.ends ⟨e, heU⟩
            · exact Finset.mem_union_right _ (mem_cutEdges_iff.mpr ⟨htouch, hout⟩)
            · push Not at hout
              exact Finset.mem_union_left _
                (mem_spannedEdges_iff.mpr fun z hz ↦ by_contra fun h ↦ hout z h hz)
          · apply Finset.mem_union_left
            rw [mem_spannedEdges_iff]
            intro v hv
            have hvU : v ∈ U := mem_spannedEdges_iff.mp heU v hv
            refine Finset.mem_sdiff.mpr ⟨hvU, fun hvPv ↦ ?_⟩
            rcases Finset.mem_map.mp hvPv with ⟨w, hwC, hwv⟩
            have hw_eq : w = ⟨v, hvU⟩ := Subtype.ext hwv
            exact htouch ⟨w, hwC, hw_eq ▸ mem_induceMultigraph_ends_iff.mpr hv⟩
        rw [spannedEdgeCount_eq_card, spannedEdgeCount_eq_card, spannedEdgeCount_eq_card]
        calc (spannedEdges G U).card
            ≤ (spannedEdges G W ∪ E_inc).card := Finset.card_le_card hsub
          _ ≤ (spannedEdges G W).card + E_inc.card := Finset.card_union_le _ _
          _ ≤ (spannedEdges G W).card +
                ((spannedEdges H (compVerts C)).card + (cutEdges H (compVerts C)).card) := by
              rw [Finset.card_map]
              exact Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = (spannedEdges G W).card + (spannedEdges H (compVerts C)).card +
                (cutEdges H (compVerts C)).card := by omega
      have hE_rem : spannedEdgeCount G U ≤ spannedEdgeCount G W + (compVerts C).card + 1 := by omega
      have hW_bad := hmin_sub W hW_sub hW_ne hW_lt
      have hCU_le : (compVerts C).card ≤ U.card := hPv_card ▸ Finset.card_le_card hPv_sub
      have hW_card_r : (W.card : ℝ) = (U.card : ℝ) - ((compVerts C).card : ℝ) := by
        rw [hW_card, Nat.cast_sub hCU_le]
      have hE_rem_r : (spannedEdgeCount G U : ℝ) ≤
          (spannedEdgeCount G W : ℝ) + ((compVerts C).card : ℝ) + 1 := by exact_mod_cast hE_rem
      have h1_le : (1 : ℝ) ≤ ((compVerts C).card : ℝ) * ε := by
        have := (div_le_iff₀ hε).mp hge; linarith
      nlinarith
    exact ⟨hE_eq, hcut_eq, hcard_lt⟩
  have hcut_endpoint : ∀ (C : Comp) (e : spannedEdges G U), e ∈ cutEdges H (compVerts C) →
      ∃! z : V₁, z.1 ∈ H.ends e := by
    intro C e he
    obtain ⟨⟨w, hwC, hwe⟩, ⟨z, hzC, hze⟩⟩ := mem_cutEdges_iff.mp he
    have hzV1 : z ∈ V₁ := hcomp_cut_in_V1 C e he z hze hzC
    refine ⟨⟨z, hzV1⟩, hze, fun y hy ↦ Subtype.ext ?_⟩
    have hne : w ≠ z := fun h ↦ hzC (h ▸ hwC)
    rcases H.exists_isLink e with ⟨a, b, hab⟩
    rw [hab.ends_eq, Sym2.mem_iff] at hwe hze hy
    have hy_ne_w : y.1 ≠ w := by
      intro h; have h3 := (Finset.mem_filter.mp y.2).2
      have h2 := hcomp_deg2 C w hwC; rw [h] at h3; omega
    rcases hwe with rfl | rfl <;> rcases hze with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hy_ne_w
    · rfl
    · rfl
    · exact absurd rfl hy_ne_w
    · exact absurd rfl hne
    · exact absurd rfl hne
  let compPair : Comp → Sym2 V₁ := fun C ↦
    let h2 := Finset.card_eq_two.mp (hcomp_struct C).2.1
    let e₁ := h2.choose
    let e₂ := h2.choose_spec.choose
    have hspec := h2.choose_spec.choose_spec
    have he₁ : e₁ ∈ cutEdges H (compVerts C) := hspec.2 ▸ Finset.mem_insert_self _ _
    have he₂ : e₂ ∈ cutEdges H (compVerts C) :=
      hspec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    s((hcut_endpoint C e₁ he₁).choose, (hcut_endpoint C e₂ he₂).choose)
  let G₁ : Combinatorics.Multigraph V₁ (spannedEdges H V₁ ⊕ Comp) :=
    { ends := fun e ↦ match e with
        | Sum.inl e₀ => restrictSym2 (H.ends e₀.1) (mem_spannedEdges_iff.mp e₀.2)
        | Sum.inr C => compPair C }
  have hG1_deg : ∀ u : V₁, G₁.vertexDegree u = H.vertexDegree u.1 := by
    intro u
    rw [Combinatorics.Multigraph.vertexDegree_def, Fintype.sum_sum_type]
    have hsum_inl : ∑ e₀ : spannedEdges H V₁, G₁.edgeIncidenceCount u (Sum.inl e₀) =
        ∑ e ∈ spannedEdges H V₁, H.edgeIncidenceCount u.1 e := by
      have hterm : ∀ e₀ : spannedEdges H V₁,
          G₁.edgeIncidenceCount u (Sum.inl e₀) = H.edgeIncidenceCount u.1 e₀.1 := by
        intro e₀
        rcases H.exists_isLink e₀.1 with ⟨a, b, hab⟩
        have hmem : ∀ w ∈ s(a, b), w ∈ V₁ := hab.ends_eq ▸ mem_spannedEdges_iff.mp e₀.2
        have hlink : G₁.IsLink (Sum.inl e₀)
            ⟨a, hmem a (Sym2.mem_mk_left a b)⟩ ⟨b, hmem b (Sym2.mem_mk_right a b)⟩ := by
          rw [Combinatorics.Multigraph.isLink_iff]
          change restrictSym2 (H.ends e₀.1) (mem_spannedEdges_iff.mp e₀.2) = _
          have heq : restrictSym2 (H.ends e₀.1) (mem_spannedEdges_iff.mp e₀.2) =
              restrictSym2 s(a, b) hmem := by congr 1; exact hab.ends_eq
          rw [heq, restrictSym2_mk]
        rw [G₁.edgeIncidenceCount_of_isLink hlink u, H.edgeIncidenceCount_of_isLink hab u.1]
        simp only [Subtype.ext_iff]
      simp_rw [hterm]
      exact Finset.sum_coe_sort (spannedEdges H V₁) fun e ↦ H.edgeIncidenceCount u.1 e
    have hsum_inr : ∀ C : Comp,
        G₁.edgeIncidenceCount u (Sum.inr C) =
          ∑ e ∈ cutEdges H (compVerts C), H.edgeIncidenceCount u.1 e := by
      intro C
      let h2 := Finset.card_eq_two.mp (hcomp_struct C).2.1
      set e₁ := h2.choose
      set e₂ := h2.choose_spec.choose
      have hne12 : e₁ ≠ e₂ := h2.choose_spec.choose_spec.1
      have hcut_eq : cutEdges H (compVerts C) = {e₁, e₂} := h2.choose_spec.choose_spec.2
      have he₁ : e₁ ∈ cutEdges H (compVerts C) := hcut_eq ▸ Finset.mem_insert_self _ _
      have he₂ : e₂ ∈ cutEdges H (compVerts C) :=
        hcut_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      set z₁ := (hcut_endpoint C e₁ he₁).choose
      set z₂ := (hcut_endpoint C e₂ he₂).choose
      have hlinkC : G₁.IsLink (Sum.inr C) z₁ z₂ :=
        (Combinatorics.Multigraph.isLink_iff _).mpr rfl
      rw [G₁.edgeIncidenceCount_of_isLink hlinkC u, hcut_eq, Finset.sum_pair hne12]
      have hinc_cut : ∀ (e : spannedEdges G U) (he : e ∈ cutEdges H (compVerts C)) (z : V₁),
          z = (hcut_endpoint C e he).choose →
          H.edgeIncidenceCount u.1 e = if z = u then 1 else 0 := by
        intro e he z hz_eq
        obtain ⟨⟨w, hwC, hwe⟩, _⟩ := mem_cutEdges_iff.mp he
        have hze : z.1 ∈ H.ends e := hz_eq ▸ (hcut_endpoint C e he).choose_spec.1
        have hw_ne_z : w ≠ z.1 := by
          intro h; have h3 := (Finset.mem_filter.mp z.2).2
          have h2' := hcomp_deg2 C w hwC; rw [← h] at h3; omega
        have hw_ne_u : w ≠ u.1 := by
          intro h; have h3 := (Finset.mem_filter.mp u.2).2
          have h2' := hcomp_deg2 C w hwC; rw [← h] at h3; omega
        have hlink_e : H.IsLink e w z.1 := by
          rw [Combinatorics.Multigraph.isLink_iff]
          rcases H.exists_isLink e with ⟨a, b, hab⟩
          rw [hab.ends_eq] at hwe hze ⊢
          rw [Sym2.mem_iff] at hwe hze
          rcases hwe with rfl | rfl <;> rcases hze with rfl | rfl
          · exact absurd rfl hw_ne_z
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hw_ne_z
        rw [H.edgeIncidenceCount_of_isLink hlink_e u.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne_u, zero_add]
        by_cases hzu : z = u
        · subst hzu; simp
        · have hzu' : z.1 ≠ u.1 := fun h ↦ hzu (Subtype.ext h)
          simp [hzu, hzu']
      rw [hinc_cut e₁ he₁ z₁ rfl, hinc_cut e₂ he₂ z₂ rfl]
    rw [hsum_inl]
    simp_rw [hsum_inr]
    have hcut_pw : ((Finset.univ : Finset Comp) : Set Comp).PairwiseDisjoint
        (fun C ↦ cutEdges H (compVerts C)) := by
      intro C₁ _ C₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        obtain ⟨⟨w₁, hw₁, hw₁e⟩, _⟩ := mem_cutEdges_iff.mp he₁
        obtain ⟨⟨w₂, hw₂, hw₂e⟩, _⟩ := mem_cutEdges_iff.mp he₂
        obtain ⟨z, hze, _⟩ := hcut_endpoint C₁ e he₁
        have hw1_ne : w₁ ≠ z.1 := by
          intro h; have := (Finset.mem_filter.mp z.2).2
          have := hcomp_deg2 C₁ w₁ hw₁; rw [← h] at *; omega
        have hw2_ne : w₂ ≠ z.1 := by
          intro h; have := (Finset.mem_filter.mp z.2).2
          have := hcomp_deg2 C₂ w₂ hw₂; rw [← h] at *; omega
        have hw12 : w₁ = w₂ := by
          rcases H.exists_isLink e with ⟨a, b, hab⟩
          rw [hab.ends_eq, Sym2.mem_iff] at hw₁e hw₂e hze
          rcases hze with rfl | rfl <;> rcases hw₁e with rfl | rfl <;> rcases hw₂e with rfl | rfl
          all_goals first | rfl | exact absurd rfl hw1_ne | exact absurd rfl hw2_ne
        subst hw12
        rcases Finset.mem_map.mp hw₁ with ⟨x₁, hx₁, hx₁w⟩
        rcases Finset.mem_map.mp hw₂ with ⟨x₂, hx₂, hx₂w⟩
        have hx12 : x₁ = x₂ := Subtype.ext (hx₁w.trans hx₂w.symm)
        have hc1 := (Finset.mem_filter.mp hx₁).2
        have hc2 := (Finset.mem_filter.mp hx₂).2
        exact hne (hc1.symm.trans (hx12 ▸ hc2))
    rw [← Finset.sum_biUnion hcut_pw]
    have hdisj_v1_cut : Disjoint (spannedEdges H V₁)
        (Finset.univ.biUnion fun C ↦ cutEdges H (compVerts C)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_biUnion.mp he2 with ⟨C, _, heC⟩
      obtain ⟨⟨w, hwC, hwe⟩, _⟩ := mem_cutEdges_iff.mp heC
      have hw1 : w ∈ V₁ := mem_spannedEdges_iff.mp he1 w hwe
      have h3 := (Finset.mem_filter.mp hw1).2
      have h2 := hcomp_deg2 C w hwC
      omega
    rw [← Finset.sum_union hdisj_v1_cut, Combinatorics.Multigraph.vertexDegree_def]
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he_not ↦ ?_
    rw [H.edgeIncidenceCount_eq_zero_iff]
    intro hu_mem
    apply he_not
    rcases H.exists_isLink e with ⟨a, b, hab⟩
    have hother : ∃ w : U, H.ends e = s(u.1, w) := by
      rw [hab.ends_eq, Sym2.mem_iff] at hu_mem
      rcases hu_mem with rfl | rfl
      · exact ⟨b, hab.ends_eq⟩
      · exact ⟨a, hab.ends_eq.trans Sym2.eq_swap⟩
    obtain ⟨w, hw_eq⟩ := hother
    by_cases hw1 : w ∈ V₁
    · apply Finset.mem_union_left
      rw [mem_spannedEdges_iff, hw_eq]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact u.2
      · exact hw1
    · apply Finset.mem_union_right
      have hw2 : w ∈ V₂ := by
        have hge := hdeg_ge_two w
        have hlt3 : ¬ 3 ≤ H.vertexDegree w := fun h3 ↦
          hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      let C := H₂.toSimpleGraph.connectedComponentMk ⟨w, hw2⟩
      refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, mem_cutEdges_iff.mpr ⟨?_, ?_⟩⟩
      · exact ⟨w, Finset.mem_map.mpr
          ⟨⟨w, hw2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩,
          hw_eq ▸ Sym2.mem_mk_right _ _⟩
      · refine ⟨u.1, fun huC ↦ ?_, hu_mem⟩
        have h3 := (Finset.mem_filter.mp u.2).2
        have h2 := hcomp_deg2 C u.1 huC
        omega
  have hmin3_G1 : ∀ u : V₁, 3 ≤ G₁.vertexDegree u := fun u ↦ by
    rw [hG1_deg u]; exact (Finset.mem_filter.mp u.2).2
  have hV1_le : Fintype.card V₁ ≤ Fintype.card V := by
    calc Fintype.card V₁ = V₁.card := Fintype.card_coe _
      _ ≤ Fintype.card U := Finset.card_le_univ _
      _ = U.card := Fintype.card_coe _
      _ ≤ Fintype.card V := Finset.card_le_univ _
  obtain ⟨S', hS'_edges, hS'_8log, hS'_5log⟩ :=
    dense_subset_of_minDegree_three G₁ hmin3_G1 hs hV1_le
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq
    (spannedEdgeCount_eq_card G₁ S' ▸ hS'_edges)
  let expandVerts : (spannedEdges H V₁ ⊕ Comp) → Finset U := fun e ↦ match e with
    | Sum.inl _ => ∅
    | Sum.inr C => compVerts C
  let expandEdges : (spannedEdges H V₁ ⊕ Comp) → Finset (spannedEdges G U) := fun e ↦ match e with
    | Sum.inl e₀ => {e₀.1}
    | Sum.inr C => spannedEdges H (compVerts C) ∪ cutEdges H (compVerts C)
  let S_U : Finset U := S'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ F.biUnion expandVerts
  let S : Finset V := S_U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hpw_verts : (F : Set (spannedEdges H V₁ ⊕ Comp)).PairwiseDisjoint expandVerts := by
    intro e₁ _ e₂ _ hne
    cases e₁ with
    | inl _ => simp [expandVerts]
    | inr C₁ =>
      cases e₂ with
      | inl _ => simp [expandVerts]
      | inr C₂ =>
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          rcases Finset.mem_map.mp hx₁ with ⟨w₁, hw₁, hw₁x⟩
          rcases Finset.mem_map.mp hx₂ with ⟨w₂, hw₂, hw₂x⟩
          have hw12 : w₁ = w₂ := Subtype.ext (hw₁x.trans hw₂x.symm)
          exact hne (congrArg Sum.inr
            ((Finset.mem_filter.mp hw₁).2.symm.trans (hw12 ▸ (Finset.mem_filter.mp hw₂).2)))
  have hdisj_S'_exp : Disjoint (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
      (F.biUnion expandVerts) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨e, _, hxe⟩
    cases e with
    | inl _ => simp [expandVerts] at hxe
    | inr C =>
      have h3 := (Finset.mem_filter.mp u.2).2
      have h2 := hcomp_deg2 C u.1 hxe
      omega
  have hSU_card : S_U.card = S'.card + ∑ e ∈ F, (expandVerts e).card := by
    rw [Finset.card_union_of_disjoint hdisj_S'_exp, Finset.card_map, Finset.card_biUnion hpw_verts]
  have hS_card : S.card = S_U.card := Finset.card_map _
  have hexp_edge_card : ∀ e : spannedEdges H V₁ ⊕ Comp,
      (expandEdges e).card = (expandVerts e).card + 1 := by
    intro e
    cases e with
    | inl e₀ => simp [expandEdges, expandVerts]
    | inr C =>
      have hdisj : Disjoint (spannedEdges H (compVerts C)) (cutEdges H (compVerts C)) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        obtain ⟨_, ⟨z, hzC, hze⟩⟩ := mem_cutEdges_iff.mp hf2
        exact hzC (mem_spannedEdges_iff.mp hf1 z hze)
      rw [Finset.card_union_of_disjoint hdisj]
      have ⟨hE_eq, hcut_eq, _⟩ := hcomp_struct C
      have hpos := Finset.card_pos.mpr (hcomp_ne C)
      rw [spannedEdgeCount_eq_card] at hE_eq
      dsimp [expandVerts]; omega
  have hpw_edges : (F : Set (spannedEdges H V₁ ⊕ Comp)).PairwiseDisjoint expandEdges := by
    intro e₁ _ e₂ _ hne
    cases e₁ with
    | inl a₁ =>
      cases e₂ with
      | inl a₂ =>
        exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
          simp only [expandEdges, Finset.mem_singleton] at hf₁ hf₂
          exact hne (congrArg Sum.inl (Subtype.ext (hf₁.symm.trans hf₂)))
      | inr C₂ =>
        exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
          simp only [expandEdges, Finset.mem_singleton] at hf₁
          subst hf₁
          rcases Finset.mem_union.mp hf₂ with hsp | hcut
          · rcases H.exists_isLink a₁.1 with ⟨x, _, hxa⟩
            have hx1 : x ∈ V₁ := mem_spannedEdges_iff.mp a₁.2 x hxa.left_mem
            have hxC : x ∈ compVerts C₂ := mem_spannedEdges_iff.mp hsp x hxa.left_mem
            have h3 := (Finset.mem_filter.mp hx1).2; have h2 := hcomp_deg2 C₂ x hxC; omega
          · obtain ⟨⟨w, hwC, hwe⟩, _⟩ := mem_cutEdges_iff.mp hcut
            have hw1 : w ∈ V₁ := mem_spannedEdges_iff.mp a₁.2 w hwe
            have h3 := (Finset.mem_filter.mp hw1).2; have h2 := hcomp_deg2 C₂ w hwC; omega
    | inr C₁ =>
      cases e₂ with
      | inl a₂ =>
        exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
          simp only [expandEdges, Finset.mem_singleton] at hf₂
          subst hf₂
          rcases Finset.mem_union.mp hf₁ with hsp | hcut
          · rcases H.exists_isLink a₂.1 with ⟨x, _, hxa⟩
            have hx1 : x ∈ V₁ := mem_spannedEdges_iff.mp a₂.2 x hxa.left_mem
            have hxC : x ∈ compVerts C₁ := mem_spannedEdges_iff.mp hsp x hxa.left_mem
            have h3 := (Finset.mem_filter.mp hx1).2; have h2 := hcomp_deg2 C₁ x hxC; omega
          · obtain ⟨⟨w, hwC, hwe⟩, _⟩ := mem_cutEdges_iff.mp hcut
            have hw1 : w ∈ V₁ := mem_spannedEdges_iff.mp a₂.2 w hwe
            have h3 := (Finset.mem_filter.mp hw1).2; have h2 := hcomp_deg2 C₁ w hwC; omega
      | inr C₂ =>
        exact Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
          have htouch : ∀ C, f ∈ expandEdges (Sum.inr C) → ∃ w ∈ compVerts C, w ∈ H.ends f := by
            intro C hf
            rcases Finset.mem_union.mp hf with hsp | hcut
            · rcases H.exists_isLink f with ⟨x, _, hxf⟩
              exact ⟨x, mem_spannedEdges_iff.mp hsp x hxf.left_mem, hxf.left_mem⟩
            · exact (mem_cutEdges_iff.mp hcut).1
          obtain ⟨w₁, hw₁, hw₁f⟩ := htouch C₁ hf₁
          obtain ⟨w₂, hw₂, hw₂f⟩ := htouch C₂ hf₂
          have hw12 : w₁ = w₂ := by
            by_contra hne_w
            have hw2_notC1 : w₂ ∉ compVerts C₁ := fun h ↦ by
              rcases Finset.mem_map.mp hw₂ with ⟨x₂, hx₂, hx₂w⟩
              rcases Finset.mem_map.mp h with ⟨x₁, hx₁, hx₁w⟩
              have hx12 : x₁ = x₂ := Subtype.ext (hx₁w.trans hx₂w.symm)
              exact hne (congrArg Sum.inr
                ((Finset.mem_filter.mp hx₁).2.symm.trans (hx12 ▸ (Finset.mem_filter.mp hx₂).2)))
            have hf_cut : f ∈ cutEdges H (compVerts C₁) :=
              mem_cutEdges_iff.mpr ⟨⟨w₁, hw₁, hw₁f⟩, ⟨w₂, hw2_notC1, hw₂f⟩⟩
            have hw2_V1 : w₂ ∈ V₁ := hcomp_cut_in_V1 C₁ f hf_cut w₂ hw₂f hw2_notC1
            have h3 := (Finset.mem_filter.mp hw2_V1).2; have h2 := hcomp_deg2 C₂ w₂ hw₂; omega
          subst hw12
          rcases Finset.mem_map.mp hw₁ with ⟨x₁, hx₁, hx₁w⟩
          rcases Finset.mem_map.mp hw₂ with ⟨x₂, hx₂, hx₂w⟩
          have hx12 : x₁ = x₂ := Subtype.ext (hx₁w.trans hx₂w.symm)
          exact hne (congrArg Sum.inr
            ((Finset.mem_filter.mp hx₁).2.symm.trans (hx12 ▸ (Finset.mem_filter.mp hx₂).2)))
  have hexp_sub : F.biUnion expandEdges ⊆ spannedEdges H S_U := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨e, heF, hfe⟩
    have heS' : e ∈ spannedEdges G₁ S' := hF_sub heF
    rw [mem_spannedEdges_iff] at heS' ⊢
    cases e with
    | inl e₀ =>
      simp only [expandEdges, Finset.mem_singleton] at hfe
      subst hfe
      intro u hu
      have huV1 : u ∈ V₁ := mem_spannedEdges_iff.mp e₀.2 u hu
      have huS' : (⟨u, huV1⟩ : V₁) ∈ S' := heS' ⟨u, huV1⟩ ((mem_restrictSym2_iff _).mpr hu)
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨u, huV1⟩, huS', rfl⟩)
    | inr C =>
      intro u hu
      rcases Finset.mem_union.mp hfe with hsp | hcut
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨Sum.inr C, heF, mem_spannedEdges_iff.mp hsp u hu⟩)
      · by_cases huC : u ∈ compVerts C
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Sum.inr C, heF, huC⟩)
        · have huV1 : u ∈ V₁ := hcomp_cut_in_V1 C f hcut u hu huC
          have hu_eq : ⟨u, huV1⟩ = (hcut_endpoint C f hcut).choose :=
            (hcut_endpoint C f hcut).choose_spec.2 ⟨u, huV1⟩ hu
          have hmem_pair : (⟨u, huV1⟩ : V₁) ∈ compPair C := by
            let h2 := Finset.card_eq_two.mp (hcomp_struct C).2.1
            have hcut_eq : cutEdges H (compVerts C) = {h2.choose, h2.choose_spec.choose} :=
              h2.choose_spec.choose_spec.2
            have hf_cases : f = h2.choose ∨ f = h2.choose_spec.choose := by
              rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at hcut; exact hcut
            dsimp [compPair]
            rw [Sym2.mem_iff]
            rcases hf_cases with rfl | rfl
            · left; exact hu_eq
            · right; exact hu_eq
          have huS' : (⟨u, huV1⟩ : V₁) ∈ S' := heS' ⟨u, huV1⟩ hmem_pair
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨u, huV1⟩, huS', rfl⟩)
  have hS_edges : S.card + 1 ≤ spannedEdgeCount G S := by
    rw [← induceMultigraph_spannedEdgeCount G U S_U, hS_card, hSU_card, spannedEdgeCount_eq_card]
    calc S'.card + ∑ e ∈ F, (expandVerts e).card + 1
        = F.card + ∑ e ∈ F, (expandVerts e).card := by rw [hF_card]; omega
      _ = ∑ e ∈ F, ((expandVerts e).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
      _ = ∑ e ∈ F, (expandEdges e).card := Finset.sum_congr rfl fun e _ ↦ (hexp_edge_card e).symm
      _ = (F.biUnion expandEdges).card := (Finset.card_biUnion hpw_edges).symm
      _ ≤ (spannedEdges H S_U).card := Finset.card_le_card hexp_sub
  have hexp_le : ∀ e ∈ F, (expandVerts e).card ≤ Nat.ceil (1 / ε) - 1 := by
    intro e _
    cases e with
    | inl _ => simp [expandVerts]
    | inr C =>
      have hlt := (hcomp_struct C).2.2
      have hceil_pos : 1 ≤ Nat.ceil (1 / ε) := Nat.ceil_pos.mpr (by positivity)
      have hle_ceil : (compVerts C).card < Nat.ceil (1 / ε) := by
        by_contra hge
        push Not at hge
        have h1 : (1 / ε : ℝ) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ ((compVerts C).card : ℝ) := by exact_mod_cast hge
        linarith
      dsimp [expandVerts]; omega
  have hS_bound : S.card ≤ (S'.card + 1) * Nat.ceil (1 / ε) := by
    rw [hS_card, hSU_card]
    have hsum_le : ∑ e ∈ F, (expandVerts e).card ≤ (S'.card + 1) * (Nat.ceil (1 / ε) - 1) := by
      calc ∑ e ∈ F, (expandVerts e).card
          ≤ ∑ _e ∈ F, (Nat.ceil (1 / ε) - 1) := Finset.sum_le_sum hexp_le
        _ = (S'.card + 1) * (Nat.ceil (1 / ε) - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hF_card]
    have hceil_pos : 1 ≤ Nat.ceil (1 / ε) := Nat.ceil_pos.mpr (by positivity)
    have hmul : (S'.card + 1) * (Nat.ceil (1 / ε) - 1) + (S'.card + 1) =
        (S'.card + 1) * Nat.ceil (1 / ε) := by
      rw [← mul_add_one, Nat.sub_add_cancel hceil_pos]
    omega
  refine ⟨S, hS_edges, ?_, ?_⟩
  · have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.cast_nonneg _
    have h1 : (S.card : ℝ) ≤ ((S'.card : ℝ) + 1) * (Nat.ceil (1 / ε) : ℝ) := by
      exact_mod_cast hS_bound
    exact h1.trans (mul_le_mul_of_nonneg_right hS'_8log hceil_nn)
  · intro hε1 h32
    subst hε1
    have hceil1 : Nat.ceil (1 / (1 : ℝ)) = 1 := by norm_num
    have h0 : ∀ e ∈ F, (expandVerts e).card = 0 := fun e he ↦ by
      have := hexp_le e he; rw [hceil1] at this; omega
    have hcard_eq : S.card = S'.card := by
      rw [hS_card, hSU_card, Finset.sum_eq_zero h0, add_zero]
    rw [hcard_eq]
    exact hS'_5log h32

/-- **Lemma 5 (``)**: For every `ε > 0` and every multigraph `G = (V, E)`
with `|V| = s ≥ 2` vertices and `|E| = m ≥ s * (1 + ε)` edges, there exists a subset `S ⊆ V`
of size `|S| ≤ 8 * log₂(s) * ⌈1 / ε⌉` spanning at least `|S| + 1` edges. -/
theorem lemma_S_plus_one_edges (G : Combinatorics.Multigraph V E)
    {ε : ℝ} (hε : 0 < ε) (hs : 2 ≤ Fintype.card V)
    (hm : (Fintype.card V : ℝ) * (1 + ε) ≤ (Fintype.card E : ℝ)) :
    ∃ S : Finset V, (S.card : ℝ) ≤ 8 * Real.logb 2 (Fintype.card V) * (Nat.ceil (1 / ε) : ℝ) ∧
      S.card + 1 ≤ spannedEdgeCount G S := by
  obtain ⟨S, hedges, h8log, _⟩ := dense_subset_of_minimal_dense G hε hs hm
  exact ⟨S, h8log, hedges⟩

/-- **Theorem 2, Part 1 (``)**: Let `G = (V, E)` be a multigraph with
`|V| = s ≥ 2` vertices and `|E| = m ≥ s * (1 + ε)` edges for some `ε ∈ (0, 1]`.
Then there exists `S ⊆ V` of size `|S| ≤ 8 * log₂(s) * ⌈1 / ε⌉` spanning at least `|S| + 1`
edges. -/
theorem thm_main_graph_part1 (G : Combinatorics.Multigraph V E)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hs : 2 ≤ Fintype.card V)
    (hm : (Fintype.card V : ℝ) * (1 + ε) ≤ (Fintype.card E : ℝ)) :
    ∃ S : Finset V, (S.card : ℝ) ≤ 8 * Real.logb 2 (Fintype.card V) * (Nat.ceil (1 / ε) : ℝ) ∧
      S.card + 1 ≤ spannedEdgeCount G S :=
  lemma_S_plus_one_edges G hε.1 hs hm

/-- Parameterized induction core for Lemma 6 (``), supporting both the
paper's `c = 8` bound (`s ≥ 2`) and the sharp `c = 5` bound (`s ≥ 32`). -/
private lemma lemma_gap_param {c : ℝ} (hc : 0 < c)
    (hbase : ∀ {W : Type u} {F : Type v} [Fintype W] [Fintype F]
      (H : Combinatorics.Multigraph W F),
      2 ≤ Fintype.card W → Fintype.card W ≤ Fintype.card V →
      2 * Fintype.card W ≤ Fintype.card F →
      ∃ S : Finset W, (S.card : ℝ) ≤ c * Real.logb 2 (Fintype.card V) ∧
        S.card + 1 ≤ spannedEdgeCount H S)
    (G : Combinatorics.Multigraph V E) (hs : 2 ≤ Fintype.card V) :
    ∀ {g : ℕ}, 1 ≤ g → 2 * Fintype.card V + g + 1 ≤ Fintype.card E →
      ∃ S : Finset V, (S.card : ℝ) ≤ c * g * Real.logb 2 (Fintype.card V) ∧
        S.card + g ≤ spannedEdgeCount G S := by
  classical
  intro g
  induction g with
  | zero => intro hg; omega
  | succ k ih =>
    intro _ hm
    rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · obtain ⟨S, hS_card, hS_edges⟩ := hbase G hs le_rfl (by omega)
      refine ⟨S, ?_, hS_edges⟩
      simpa using hS_card
    · obtain ⟨Sprev, hSprev_card, hSprev_edges⟩ := ih hk (by omega)
      by_cases hdone : Sprev.card + (k + 1) ≤ spannedEdgeCount G Sprev
      · refine ⟨Sprev, ?_, hdone⟩
        have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card V) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
        have hinc : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have hmul : c * (k : ℝ) * Real.logb 2 (Fintype.card V) ≤
            c * ((k + 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card V) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc hc.le) hlog_nn
        exact hSprev_card.trans hmul
      · have hexact : spannedEdgeCount G Sprev = Sprev.card + k := by omega
        have hSprev_pos : 1 ≤ Sprev.card := by
          by_contra h0
          have hE0 : Sprev = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hE0, spannedEdgeCount_empty, Finset.card_empty] at hexact
          omega
        have hSprev_lt : Sprev.card < Fintype.card V := by
          by_contra hge
          have hEq : Sprev = Finset.univ := Finset.eq_univ_of_card Sprev (by
            have := Finset.card_le_univ Sprev; omega)
          rw [hEq, spannedEdgeCount_univ, Finset.card_univ] at hexact
          omega
        let G' := contractSubset G Sprev
        have hs' : Fintype.card (Option {u : V // u ∉ Sprev}) =
            Fintype.card V - Sprev.card + 1 := contractSubset_card_verts Sprev
        have hm' : Fintype.card {e : E // e ∉ spannedEdges G Sprev} =
            Fintype.card E - spannedEdgeCount G Sprev := contractSubset_card_edges G Sprev
        have hs'_ge2 : 2 ≤ Fintype.card (Option {u : V // u ∉ Sprev}) := by omega
        have hs'_le : Fintype.card (Option {u : V // u ∉ Sprev}) ≤ Fintype.card V := by omega
        have hm'_ge : 2 * Fintype.card (Option {u : V // u ∉ Sprev}) ≤
            Fintype.card {e : E // e ∉ spannedEdges G Sprev} := by omega
        obtain ⟨S', hS'_card, hS'_edges⟩ := hbase G' hs'_ge2 hs'_le hm'_ge
        let S := liftContractSet Sprev S'
        have hcard_S : S.card = Sprev.card + S'.card - (if none ∈ S' then 1 else 0) :=
          card_liftContractSet Sprev S'
        have hedges_S : S.card + (k + 1) ≤ spannedEdgeCount G S := by
          have hlift : spannedEdgeCount G Sprev + spannedEdgeCount G' S' ≤ spannedEdgeCount G S :=
            liftContractSet_spannedEdgeCount G Sprev S'
          by_cases hnone : none ∈ S' <;> simp only [hnone, ↓reduceIte] at hcard_S <;> omega
        have hcard_S_le : (S.card : ℝ) ≤ (Sprev.card : ℝ) + (S'.card : ℝ) := by
          have hnat : S.card ≤ Sprev.card + S'.card := by omega
          exact_mod_cast hnat
        refine ⟨S, ?_, hedges_S⟩
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith

/-- **Lemma 6 (``, with `s ≥ 2`)**: Let `G = (V, E)` be a multigraph with
`|V| = s ≥ 2` vertices and `|E| = m` edges. For every `g ≥ 1` satisfying `m ≥ 2s + g + 1`,
there exists `S ⊆ V` of size `|S| ≤ 8 * g * log₂(s)` spanning at least `|S| + g` edges. -/
theorem lemma_gap (G : Combinatorics.Multigraph V E) (hs : 2 ≤ Fintype.card V)
    {g : ℕ} (hg : 1 ≤ g) (hm : 2 * Fintype.card V + g + 1 ≤ Fintype.card E) :
    ∃ S : Finset V, (S.card : ℝ) ≤ 8 * g * Real.logb 2 (Fintype.card V) ∧
      S.card + g ≤ spannedEdgeCount G S := by
  refine lemma_gap_param (by norm_num) (fun {W F} _ _ H hW2 hWle hFm ↦ ?_) G hs hg hm
  have hm' : (Fintype.card W : ℝ) * (1 + 1) ≤ (Fintype.card F : ℝ) := by
    have : (2 * Fintype.card W : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFm
    linarith
  obtain ⟨S, hS_card, hS_edges⟩ := lemma_S_plus_one_edges H (by norm_num) hW2 hm'
  have hceil1 : (Nat.ceil (1 / (1 : ℝ)) : ℝ) = 1 := by norm_num
  rw [hceil1, mul_one] at hS_card
  have hlog_le : Real.logb 2 (Fintype.card W) ≤ Real.logb 2 (Fintype.card V) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hWle)
  exact ⟨S, by linarith, hS_edges⟩

/-- Sharp `5 * g * log₂(s)` version of Lemma 6 for `s ≥ 32`, used to bridge the `t = 2` base
case of Theorem 2 Part 2 across integer rounding of `g = ⌈k / (8 log₂ s)⌉`. -/
theorem lemma_gap_sharp (G : Combinatorics.Multigraph V E) (hs : 32 ≤ Fintype.card V)
    {g : ℕ} (hg : 1 ≤ g) (hm : 2 * Fintype.card V + g + 1 ≤ Fintype.card E) :
    ∃ S : Finset V, (S.card : ℝ) ≤ 5 * g * Real.logb 2 (Fintype.card V) ∧
      S.card + g ≤ spannedEdgeCount G S := by
  classical
  refine lemma_gap_param (by norm_num) (fun {W F} _ _ H hW2 hWle hFm ↦ ?_) G (by omega) hg hm
  have hm' : (Fintype.card W : ℝ) * (1 + 1) ≤ (Fintype.card F : ℝ) := by
    have : (2 * Fintype.card W : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hFm
    linarith
  let famH : Finset (Finset W) := Finset.univ.powerset.filter fun U ↦
    U.Nonempty ∧ (U.card : ℝ) * (1 + 1) ≤ (spannedEdgeCount H U : ℝ)
  have hunivH : Finset.univ ∈ famH := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)), ?_⟩
    rw [Finset.card_univ, spannedEdgeCount_univ]; exact hm'
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image famH Finset.card ⟨Finset.univ, hunivH⟩
  obtain ⟨_, hU_ne, hU_dense⟩ := Finset.mem_filter.mp hU_mem
  let HU := induceMultigraph H U
  have : Nonempty U := Finset.Nonempty.coe_sort hU_ne
  have hmin3_HU : ∀ u : U, 3 ≤ HU.vertexDegree u := by
    intro u
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_or_lt_of_le (Finset.card_pos.mpr hU_ne) with hU1 | hU2
    · have hhand := HU.handshaking_sum_degree
      have hcardU : Fintype.card U = 1 := by simpa using hU1.symm
      have hE : (2 : ℝ) ≤ (Fintype.card (spannedEdges H U) : ℝ) := by
        have h1 : (U.card : ℝ) = 1 := by exact_mod_cast hU1.symm
        rw [Fintype.card_coe, ← spannedEdgeCount_eq_card]
        rw [h1] at hU_dense; linarith
      have hE2 : 2 ≤ Fintype.card (spannedEdges H U) := by exact_mod_cast hE
      have hsum_eq : ∑ w : U, HU.vertexDegree w = HU.vertexDegree u := by
        have huniv_eq : (Finset.univ : Finset U) = {u} := by
          ext w
          have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w u),
            fun _ ↦ Finset.mem_univ _⟩
        rw [huniv_eq, Finset.sum_singleton]
      omega
    · let W' : Finset W := U.erase u.1
      have hW'_sub : W' ⊆ U := Finset.erase_subset _ _
      have hW'_card : W'.card = U.card - 1 := Finset.card_erase_of_mem u.2
      have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
      have hdiff_le : spannedEdgeCount H U - spannedEdgeCount H W' ≤ HU.vertexDegree u := by
        have hsubE : spannedEdges H W' ⊆ spannedEdges H U := spannedEdges_mono hW'_sub
        rw [spannedEdgeCount_eq_card, spannedEdgeCount_eq_card,
          ← Finset.card_sdiff_of_subset hsubE, induceMultigraph_vertexDegree]
        calc (spannedEdges H U \ spannedEdges H W').card
            = ∑ _e ∈ spannedEdges H U \ spannedEdges H W', 1 := by simp
          _ ≤ ∑ e ∈ spannedEdges H U \ spannedEdges H W', H.edgeIncidenceCount u.1 e := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              rw [Finset.mem_sdiff] at he
              have hu_mem : u.1 ∈ H.ends e := by
                by_contra hnot; apply he.2; rw [mem_spannedEdges_iff]
                intro v hv
                exact Finset.mem_erase.mpr
                  ⟨fun hvu ↦ hnot (hvu ▸ hv), mem_spannedEdges_iff.mp he.1 v hv⟩
              exact (H.edgeIncidenceCount_pos_iff).mpr hu_mem
          _ ≤ ∑ e ∈ spannedEdges H U, H.edgeIncidenceCount u.1 e :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hW'_dense : (W'.card : ℝ) * (1 + 1) ≤ (spannedEdgeCount H W' : ℝ) := by
        have hle : spannedEdgeCount H W' ≤ spannedEdgeCount H U := spannedEdgeCount_mono hW'_sub
        have h1 : (spannedEdgeCount H U - spannedEdgeCount H W' : ℕ) ≤ 2 := by omega
        have h2 : ((spannedEdgeCount H U - spannedEdgeCount H W' : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast h1
        rw [Nat.cast_sub hle] at h2
        have hc' : (W'.card : ℝ) = (U.card : ℝ) - 1 := by
          rw [hW'_card, Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hW'_mem : W' ∈ famH := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hW'_ne, hW'_dense⟩
      have := hU_min W' hW'_mem
      omega
  have hU_le_V : Fintype.card U ≤ Fintype.card V := by
    calc Fintype.card U = U.card := Fintype.card_coe _
      _ ≤ Fintype.card W := Finset.card_le_univ _
      _ ≤ Fintype.card V := hWle
  obtain ⟨S', hS'_edges, _, hS'_5log⟩ :=
    dense_subset_of_minDegree_three HU hmin3_HU (by omega) hU_le_V
  refine ⟨S'.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rw [Finset.card_map]; exact hS'_5log hs
  · rw [Finset.card_map, ← induceMultigraph_spannedEdgeCount H U S']; exact hS'_edges

/-- **Formalization Note (Lemma 6, `s = 1` counterexample)**: On the `1`-vertex multigraph
with `4` self-loops (`s = 1`, `m = 4`, `g = 1`), the hypothesis `m ≥ 2s + g + 1` holds
(`4 ≥ 4`), yet no subset `S` satisfies `|S| ≤ 8 * g * log₂(s) = 0` and
`spannedEdgeCount G S ≥ |S| + g = 1`. Thus the explicit hypothesis `s ≥ 2` (present in
Claim 4, Lemma 5, and Theorem 2) is required in Lemma 6 (``). -/
theorem lemma_gap_counterexample_card_one :
    let G : Combinatorics.Multigraph Unit (Fin 4) := { ends := fun _ ↦ s((), ()) }
    Fintype.card Unit = 1 ∧
    Fintype.card (Fin 4) = 4 ∧
    2 * Fintype.card Unit + 1 + 1 ≤ Fintype.card (Fin 4) ∧
    ¬ ∃ S : Finset Unit,
        (S.card : ℝ) ≤ 8 * (1 : ℕ) * Real.logb 2 (Fintype.card Unit) ∧
        S.card + 1 ≤ spannedEdgeCount G S := by
  refine ⟨rfl, rfl, by norm_num, ?_⟩
  rintro ⟨S, hcard, hedges⟩
  simp only [Fintype.card_unique, Nat.cast_one, Real.logb_one, mul_zero] at hcard
  have hS0 : S.card = 0 := by
    have hle : (S.card : ℝ) ≤ 0 := hcard
    have : S.card ≤ 0 := by exact_mod_cast hle
    omega
  rw [Finset.card_eq_zero.mp hS0, spannedEdgeCount_empty, Finset.card_empty] at hedges
  omega

end LemmaFive

end Papers.arxiv_2108_05970
