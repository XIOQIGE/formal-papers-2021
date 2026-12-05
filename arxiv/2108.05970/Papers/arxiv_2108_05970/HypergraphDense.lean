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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2108_05970.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_05970.MultigraphDense

/-!
# Dense Subgraphs in Hypergraphs (Theorem 2 Part 2 & Proposition 3)

This module proves the main hypergraph density theorem and its random-hypergraph tightness
counterpart from Alexander Golovnev, Tom Gur, and Igor Shinkar, *Derandomization of Cell
Sampling* (`arXiv:2108.05970`):

* **Theorem 2, Part 2 (``, ``)**: For every
  integer `t ≥ 3`, every `t`-hypergraph `G = (V, E)` on `|V| = s ≥ 2` vertices with `|E| = m`
  hyperedges, and every `k ∈ ℕ` with `2^(t+2) * log₂(s) ≤ k ≤ s`, if
  `m ≥ 3 * s * ((2^(t+3) * s * log₂(s)) / k)^(t - 2)`, then there exists `S ⊆ V` of size
  `|S| ≤ k` spanning at least `|S| + k / (2^(t+1) * log₂(s))` hyperedges.
* **Proposition 3**: For `t ≥ 3` and `t ≤ s`, a uniformly random `t`-uniform hypergraph on `s`
  vertices with `m` hyperedges has, with strictly positive probability, no `k`-subset of
  vertices spanning at least `k` hyperedges for every `k ≥ t` satisfying
  `s ≥ e^3 * k * (m / k)^(1 / (t - 1))`.

## Main results

* `Papers.arxiv_2108_05970.thm_main_graph_part2`: Theorem 2, Part 2.
* `Papers.arxiv_2108_05970.UniformHypergraphSample`: uniform sample space of `m`-edge
  `t`-uniform multi-hypergraphs on `Fin s`.
* `Papers.arxiv_2108_05970.prop_random_hypergraph_tight`: Proposition 3 (simultaneous
  positive-probability tightness bound, plus per-`k` exponential tail bound).
-/

public section

namespace Papers.arxiv_2108_05970

open Finset
open scoped BigOperators

section HypergraphTheorem

variable {V E : Type*}

/-- Extend every hyperedge of a `t`-hypergraph `H` (with `t ≤ |V(H)|`) to cardinality exactly `t`
inside `H.verts`. Any vertex subset `S` spanning an extended edge also spans the original edge. -/
private lemma exists_uniform_extension {t : ℕ} (H : MultiHypergraph V E)
    (ht : IsTHypergraph t H) (hts : t ≤ H.verts.card) :
    ∃ H' : MultiHypergraph V E,
      H'.verts = H.verts ∧ H'.edges = H.edges ∧ H'.IsUniform t ∧
      ∀ S : Finset V, spannedHyperedgeCount H' S ≤ spannedHyperedgeCount H S := by
  classical
  have hext : ∀ e : E, ∃ A : Finset V,
      (e ∈ H.edges → H.inc e ⊆ A ∧ A ⊆ H.verts ∧ A.card = t) ∧ (e ∉ H.edges → A = ∅) := by
    intro e
    by_cases he : e ∈ H.edges
    · have hsub : H.inc e ⊆ H.verts := H.inc_subset_verts he
      have hcard_le : (H.inc e).card ≤ t := ht.card_inc_le he
      have hdiff_ge : t - (H.inc e).card ≤ (H.verts \ H.inc e).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        omega
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hdiff_ge
      have hdisj : Disjoint (H.inc e) B :=
        Finset.disjoint_sdiff.mono_right hB_sub
      refine ⟨H.inc e ∪ B, fun _ ↦ ⟨Finset.subset_union_left,
        Finset.union_subset hsub (hB_sub.trans Finset.sdiff_subset), ?_⟩, fun h ↦ absurd he h⟩
      rw [Finset.card_union_of_disjoint hdisj, hB_card]
      omega
    · exact ⟨∅, fun h ↦ absurd h he, fun _ ↦ rfl⟩
  let H' : MultiHypergraph V E :=
    { verts := H.verts
      edges := H.edges
      inc := fun e ↦ (hext e).choose
      inc_subset_verts := fun _ he ↦ ((hext _).choose_spec.1 he).2.1
      inc_eq_empty_of_notMem := fun _ he ↦ (hext _).choose_spec.2 he }
  refine ⟨H', rfl, rfl, fun e he ↦ ((hext e).choose_spec.1 he).2.2, fun S ↦ ?_⟩
  rw [spannedHyperedgeCount_eq_card, spannedHyperedgeCount_eq_card]
  refine Finset.card_le_card fun e he ↦ ?_
  rw [mem_spannedHyperedges_iff] at he ⊢
  exact ⟨he.1, ((hext e).choose_spec.1 he.1).1.trans he.2⟩

/-- Double-counting lemma: in any `t`-uniform multi-hypergraph `H` (`1 ≤ t`) with `s = |V(H)|`
vertices and `m = |E(H)|` hyperedges, for every `1 ≤ ℓ ≤ s` there exists `L ⊆ V(H)` of size `ℓ`
touching at least `ℓ * m / s` hyperedges (stated integrally as `s * |E_L| ≥ ℓ * m`). -/
private lemma exists_subset_incident_edges_ge [DecidableEq V] {t ℓ : ℕ} (H : MultiHypergraph V E)
    (hunif : H.IsUniform t) (ht : 1 ≤ t) (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ H.verts.card) :
    ∃ L ⊆ H.verts, L.card = ℓ ∧
      ℓ * H.edges.card ≤
        H.verts.card * (H.edges.filter fun e ↦ (H.inc e ∩ L).Nonempty).card := by
  classical
  set s := H.verts.card
  set m := H.edges.card
  -- Step 1: `∑ v ∈ H.verts, H.degree v = t * m`.
  have hsum_deg : ∑ v ∈ H.verts, H.degree v = t * m := by
    rw [H.sum_degree_eq_sum_card_inc]
    calc ∑ e ∈ H.edges, (H.inc e).card
        = ∑ _e ∈ H.edges, t := Finset.sum_congr rfl fun e he ↦ hunif e he
      _ = t * m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 2: Average `∑ v ∈ L, H.degree v` over all `L ∈ H.verts.powersetCard ℓ`.
  have hdouble :
      ∑ L ∈ H.verts.powersetCard ℓ, ∑ v ∈ L, H.degree v =
        (s - 1).choose (ℓ - 1) * (t * m) := by
    have hswap :
        ∑ L ∈ H.verts.powersetCard ℓ, ∑ v ∈ L, H.degree v =
          ∑ v ∈ H.verts, ((H.verts.powersetCard ℓ).filter fun L ↦ v ∈ L).card * H.degree v := by
      calc ∑ L ∈ H.verts.powersetCard ℓ, ∑ v ∈ L, H.degree v
          = ∑ L ∈ H.verts.powersetCard ℓ,
              ∑ v ∈ H.verts, if v ∈ L then H.degree v else 0 := by
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hL).1]
        _ = ∑ v ∈ H.verts,
              ∑ L ∈ H.verts.powersetCard ℓ, if v ∈ L then H.degree v else 0 := Finset.sum_comm
        _ = ∑ v ∈ H.verts,
              ((H.verts.powersetCard ℓ).filter fun L ↦ v ∈ L).card * H.degree v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hcount : ∀ v ∈ H.verts,
        ((H.verts.powersetCard ℓ).filter fun L ↦ v ∈ L).card = (s - 1).choose (ℓ - 1) := by
      intro v hv
      have hbij : ((H.verts.powersetCard ℓ).filter fun L ↦ v ∈ L).card =
          ((H.verts.erase v).powersetCard (ℓ - 1)).card := by
        refine Finset.card_bij (fun L _ ↦ L.erase v) ?_ ?_ ?_
        · intro L hL
          rcases Finset.mem_filter.mp hL with ⟨hLp, hvL⟩
          rcases Finset.mem_powersetCard.mp hLp with ⟨hsub, hcard⟩
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase v hsub, by rw [Finset.card_erase_of_mem hvL, hcard]⟩
        · intro L₁ hL₁ L₂ hL₂ hEq
          have hv1 := (Finset.mem_filter.mp hL₁).2
          have hv2 := (Finset.mem_filter.mp hL₂).2
          rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hEq]
        · intro K hK
          rcases Finset.mem_powersetCard.mp hK with ⟨hsub, hcard⟩
          have hvK : v ∉ K := fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
          refine ⟨insert v K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset hv (hsub.trans (Finset.erase_subset _ _)), ?_⟩,
            Finset.mem_insert_self v K⟩, Finset.erase_insert hvK⟩
          rw [Finset.card_insert_of_notMem hvK, hcard]
          omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]
    calc ∑ v ∈ H.verts, ((H.verts.powersetCard ℓ).filter fun L ↦ v ∈ L).card * H.degree v
        = ∑ v ∈ H.verts, (s - 1).choose (ℓ - 1) * H.degree v :=
          Finset.sum_congr rfl fun v hv ↦ by rw [hcount v hv]
      _ = (s - 1).choose (ℓ - 1) * ∑ v ∈ H.verts, H.degree v := (Finset.mul_sum _ _ _).symm
      _ = (s - 1).choose (ℓ - 1) * (t * m) := by rw [hsum_deg]
  have hchoose_id : s * (s - 1).choose (ℓ - 1) = s.choose ℓ * ℓ := by
    have hs1 : 1 ≤ s := by omega
    have h := Nat.add_one_mul_choose_eq (s - 1) (ℓ - 1)
    have hs_eq : s - 1 + 1 = s := by omega
    have hℓ_eq : ℓ - 1 + 1 = ℓ := by omega
    rw [hs_eq, hℓ_eq] at h
    simpa [Nat.mul_comm] using h
  have hpc_ne : (H.verts.powersetCard ℓ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hℓs
  have hsum_scaled :
      (H.verts.powersetCard ℓ).card * (ℓ * t * m) ≤
        ∑ L ∈ H.verts.powersetCard ℓ, s * ∑ v ∈ L, H.degree v := by
    rw [← Finset.mul_sum, hdouble, Finset.card_powersetCard]
    refine le_of_eq ?_
    calc s.choose ℓ * (ℓ * t * m)
        = (s.choose ℓ * ℓ) * (t * m) := by ring
      _ = (s * (s - 1).choose (ℓ - 1)) * (t * m) := by rw [hchoose_id]
      _ = s * ((s - 1).choose (ℓ - 1) * (t * m)) := by ring
  -- Pigeonhole over `H.verts.powersetCard ℓ`:
  have hexL : ∃ L ∈ H.verts.powersetCard ℓ, ℓ * t * m ≤ s * ∑ v ∈ L, H.degree v := by
    by_contra hno
    push Not at hno
    have hlt : ∑ L ∈ H.verts.powersetCard ℓ, s * ∑ v ∈ L, H.degree v <
        ∑ _L ∈ H.verts.powersetCard ℓ, (ℓ * t * m) :=
      Finset.sum_lt_sum_of_nonempty hpc_ne hno
    rw [Finset.sum_const, smul_eq_mul] at hlt
    omega
  obtain ⟨L, hL_mem, hL_deg⟩ := hexL
  rcases Finset.mem_powersetCard.mp hL_mem with ⟨hL_sub, hL_card⟩
  -- Step 3: `∑ v ∈ L, H.degree v ≤ t * |E_L|`.
  let E_L := H.edges.filter fun e ↦ (H.inc e ∩ L).Nonempty
  have hdeg_le_tEL : ∑ v ∈ L, H.degree v ≤ t * E_L.card := by
    have hsum_eq : ∑ v ∈ L, H.degree v = ∑ e ∈ E_L, (H.inc e ∩ L).card := by
      calc ∑ v ∈ L, H.degree v
          = ∑ v ∈ L, ∑ e ∈ H.edges, if v ∈ H.inc e then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [H.degree_def, H.incEdges_def, Finset.card_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by simp
        _ = ∑ e ∈ H.edges, ∑ v ∈ L, if v ∈ H.inc e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ H.edges, (H.inc e ∩ L).card := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1; ext v
            simp [Finset.mem_inter, and_comm]
        _ = ∑ e ∈ E_L, (H.inc e ∩ L).card := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun e he henot ↦ ?_
            have hemp : ¬ (H.inc e ∩ L).Nonempty := fun h ↦
              henot (Finset.mem_filter.mpr ⟨he, h⟩)
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    rw [hsum_eq]
    calc ∑ e ∈ E_L, (H.inc e ∩ L).card
        ≤ ∑ e ∈ E_L, (H.inc e).card :=
          Finset.sum_le_sum fun e _ ↦ Finset.card_le_card Finset.inter_subset_left
      _ = ∑ _e ∈ E_L, t :=
          Finset.sum_congr rfl fun e he ↦ hunif e (Finset.mem_filter.mp he).1
      _ = t * E_L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmul : t * (ℓ * m) ≤ t * (s * E_L.card) := by
    calc t * (ℓ * m) = ℓ * t * m := by ring
      _ ≤ s * ∑ v ∈ L, H.degree v := hL_deg
      _ ≤ s * (t * E_L.card) := Nat.mul_le_mul_left s hdeg_le_tEL
      _ = t * (s * E_L.card) := by ring
  exact ⟨L, hL_sub, hL_card, Nat.le_of_mul_le_mul_left hmul ht⟩

/-- Base case `t = 2` of the hypergraph induction, via `lemma_gap_sharp` on `s ≥ 32` vertices. -/
private lemma thm_main_graph_ind_base (H : MultiHypergraph V E)
    (hunif : H.IsUniform 2) (hs32 : 32 ≤ H.verts.card)
    {k : ℕ} (hk_lo : 16 * Real.logb 2 H.verts.card ≤ (k : ℝ)) (hk_hi : k ≤ H.verts.card)
    (hm : 3 * H.verts.card ≤ H.edges.card) :
    ∃ S ⊆ H.verts, S.card ≤ k ∧
      (S.card : ℝ) + (k : ℝ) / (8 * Real.logb 2 H.verts.card) ≤
        (spannedHyperedgeCount H S : ℝ) := by
  classical
  set s := H.verts.card
  -- Build a multigraph `G` on `H.verts` with edge set `H.edges`.
  let G : Combinatorics.Multigraph H.verts H.edges :=
    { ends := fun e ↦
        let h2 := Finset.card_eq_two.mp (hunif e.1 e.2)
        have hinc : H.inc e.1 = {h2.choose, h2.choose_spec.choose} :=
          h2.choose_spec.choose_spec.2
        have ha : h2.choose ∈ H.verts :=
          H.inc_subset_verts e.2
            ((Finset.ext_iff.mp hinc h2.choose).mpr (Finset.mem_insert_self _ _))
        have hb : h2.choose_spec.choose ∈ H.verts :=
          H.inc_subset_verts e.2
            ((Finset.ext_iff.mp hinc h2.choose_spec.choose).mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        s(⟨h2.choose, ha⟩, ⟨h2.choose_spec.choose, hb⟩) }
  have hlog5 : (5 : ℝ) ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
    rw [this]; exact_mod_cast hs32
  have hlog_pos : (0 : ℝ) < Real.logb 2 s := by linarith
  let g : ℕ := Nat.ceil ((k : ℝ) / (8 * Real.logb 2 s))
  have hx_ge2 : (2 : ℝ) ≤ (k : ℝ) / (8 * Real.logb 2 s) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hg_ge2 : 2 ≤ g := by
    have h1 : (2 : ℝ) ≤ (g : ℝ) := hx_ge2.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hg_lt : (g : ℝ) < 3 * (k : ℝ) / (16 * Real.logb 2 s) := by
    have hlt1 : (g : ℝ) < (k : ℝ) / (8 * Real.logb 2 s) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (k : ℝ) / (16 * Real.logb 2 s) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have heq : (k : ℝ) / (8 * Real.logb 2 s) + (k : ℝ) / (16 * Real.logb 2 s) =
        3 * (k : ℝ) / (16 * Real.logb 2 s) := by ring
    linarith
  have hg_small : g + 1 ≤ s := by
    have hks : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hk_hi
    have hlt_s : (g : ℝ) + 1 < (s : ℝ) := by
      have h1 : 3 * (k : ℝ) / (16 * Real.logb 2 s) ≤ 3 * (s : ℝ) / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hs_r : (32 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs32
      linarith
    have : (g + 1 : ℕ) < s := by exact_mod_cast hlt_s
    omega
  have hV_card : Fintype.card H.verts = s := Fintype.card_coe _
  have hE_card : Fintype.card H.edges = H.edges.card := Fintype.card_coe _
  obtain ⟨S₀, hS₀_card, hS₀_edges⟩ := lemma_gap_sharp G (g := g) (by omega) (by omega) (by omega)
  let S : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_sub : S ⊆ H.verts := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hS_card : S.card = S₀.card := Finset.card_map _
  have hS_le_k : S.card ≤ k := by
    have h1 : (S.card : ℝ) ≤ 5 * (g : ℝ) * Real.logb 2 s := by
      rw [hS_card]; simpa [hV_card] using hS₀_card
    have h2 : 5 * (g : ℝ) * Real.logb 2 s < (15 : ℝ) / 16 * (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hg_lt (by norm_num : (0 : ℝ) < 5)) hlog_pos
      have heq : 5 * (3 * (k : ℝ) / (16 * Real.logb 2 s)) * Real.logb 2 s =
          (15 : ℝ) / 16 * (k : ℝ) := by field_simp; ring
      linarith
    have h3 : (S.card : ℝ) ≤ (k : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact_mod_cast h3
  have hS_edges_eq : spannedEdgeCount G S₀ ≤ spannedHyperedgeCount H S := by
    rw [spannedEdgeCount_eq_card, spannedHyperedgeCount_eq_card]
    have hmap : ((spannedEdges G S₀).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆
        spannedHyperedges H S := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      rw [mem_spannedEdges_iff] at he₀
      rw [mem_spannedHyperedges_iff]
      refine ⟨e₀.2, fun v hv ↦ ?_⟩
      dsimp only [Function.Embedding.coeFn_mk] at hv
      let h2 := Finset.card_eq_two.mp (hunif e₀.1 e₀.2)
      have hinc_eq : H.inc e₀.1 = {h2.choose, h2.choose_spec.choose} :=
        h2.choose_spec.choose_spec.2
      rw [hinc_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      have ha : h2.choose ∈ H.verts :=
        H.inc_subset_verts e₀.2
          ((Finset.ext_iff.mp hinc_eq h2.choose).mpr (Finset.mem_insert_self _ _))
      have hb : h2.choose_spec.choose ∈ H.verts :=
        H.inc_subset_verts e₀.2
          ((Finset.ext_iff.mp hinc_eq h2.choose_spec.choose).mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases hv with rfl | rfl
      · have hmem : (⟨h2.choose, ha⟩ : H.verts) ∈ S₀ :=
          he₀ ⟨h2.choose, ha⟩ (Sym2.mem_mk_left _ _)
        exact Finset.mem_map.mpr ⟨⟨h2.choose, ha⟩, hmem, rfl⟩
      · have hmem : (⟨h2.choose_spec.choose, hb⟩ : H.verts) ∈ S₀ :=
          he₀ ⟨h2.choose_spec.choose, hb⟩ (Sym2.mem_mk_right _ _)
        exact Finset.mem_map.mpr ⟨⟨h2.choose_spec.choose, hb⟩, hmem, rfl⟩
    calc (spannedEdges G S₀).card
        = ((spannedEdges G S₀).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (Finset.card_map _).symm
      _ ≤ (spannedHyperedges H S).card := Finset.card_le_card hmap
  refine ⟨S, hS_sub, hS_le_k, ?_⟩
  have h1 : (S.card : ℝ) + (g : ℝ) ≤ (spannedHyperedgeCount H S : ℝ) := by
    have : S.card + g ≤ spannedHyperedgeCount H S := by omega
    exact_mod_cast this
  have h2 : (k : ℝ) / (8 * Real.logb 2 s) ≤ (g : ℝ) := Nat.le_ceil _
  linarith

/-- Inductive core for Theorem 2 Part 2 across all `t ≥ 2` on `s ≥ 32` vertices. -/
private lemma thm_main_graph_ind :
    ∀ t : ℕ, 2 ≤ t →
      ∀ (H : MultiHypergraph V E), H.IsUniform t → 32 ≤ H.verts.card →
        ∀ k : ℕ, (2 : ℝ) ^ (t + 2) * Real.logb 2 H.verts.card ≤ (k : ℝ) →
          k ≤ H.verts.card →
          3 * (H.verts.card : ℝ) *
              ((2 : ℝ) ^ (t + 3) * (H.verts.card : ℝ) * Real.logb 2 H.verts.card / (k : ℝ)) ^
                (t - 2) ≤ (H.edges.card : ℝ) →
          ∃ S ⊆ H.verts, S.card ≤ k ∧
            (S.card : ℝ) + (k : ℝ) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 H.verts.card) ≤
              (spannedHyperedgeCount H S : ℝ) := by
  classical
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht1 H hunif hs32 k hk_lo hk_hi hm
    rcases Nat.eq_or_lt_of_le ht1 with ht_eq | ht_gt
    · -- Base case `t + 1 = 2` (i.e. `t = 1`).
      have ht1_eq : t = 1 := by omega
      subst ht1_eq
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one] at hk_lo hm ⊢
      have hm_nat : 3 * H.verts.card ≤ H.edges.card := by exact_mod_cast hm
      have hk16 : 16 * Real.logb 2 H.verts.card ≤ (k : ℝ) := by norm_num at hk_lo; linarith
      obtain ⟨S, hS_sub, hS_le, hS_edges⟩ :=
        thm_main_graph_ind_base H hunif hs32 hk16 hk_hi hm_nat
      exact ⟨S, hS_sub, hS_le, by norm_num; exact hS_edges⟩
    · -- Induction step from `t ≥ 2` to `t + 1 ≥ 3`.
      have ht2 : 2 ≤ t := by omega
      set s := H.verts.card
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      have hlog5 : (5 : ℝ) ≤ Real.logb 2 s := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos]
        have : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
        rw [this]; exact_mod_cast hs32
      have hlog_pos : (0 : ℝ) < Real.logb 2 s := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (t + 3) := by positivity
        nlinarith
      -- Choose `ℓ = ⌈k / (2^(t+4) * log₂ s)⌉`.
      set x : ℝ := (k : ℝ) / ((2 : ℝ) ^ (t + 4) * Real.logb 2 s)
      have hx_ge_half : (1 : ℝ) / 2 ≤ x := by
        dsimp [x]
        rw [le_div_iff₀ (by positivity)]
        have hpow : (2 : ℝ) ^ (t + 4) = 2 * (2 : ℝ) ^ (t + 3) := by rw [pow_succ]; ring
        rw [hpow]
        linarith
      let ℓ : ℕ := Nat.ceil x
      have hℓ_pos : 1 ≤ ℓ := Nat.ceil_pos.mpr (by linarith)
      have hx_le_ℓ : x ≤ (ℓ : ℝ) := Nat.le_ceil x
      have hℓ_le_2x : (ℓ : ℝ) ≤ 2 * x := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have hℓ1 : ℓ = 1 := le_antisymm (Nat.ceil_le.mpr (by simpa using hx1)) hℓ_pos
          rw [hℓ1, Nat.cast_one]; linarith
        · have hlt : (ℓ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
      have hℓ_le_k4 : (ℓ : ℝ) ≤ (k : ℝ) / 4 := by
        have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ (t + 3) := by
          have : (2 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (t + 3) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at this; linarith
        have hden : (4 : ℝ) ≤ (2 : ℝ) ^ (t + 3) * Real.logb 2 s := by nlinarith
        have h2x : 2 * x = (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) := by
          dsimp [x]; rw [pow_succ]; field_simp
        have hdiv : (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) ≤ (k : ℝ) / 4 :=
          div_le_div_of_nonneg_left hk_pos.le (by norm_num) hden
        linarith
      have hℓ_le_k : ℓ ≤ k := by
        have : (ℓ : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      have hℓ_le_s : ℓ ≤ s := hℓ_le_k.trans hk_hi
      -- Step 1: Double-counting gives `L ⊆ H.verts` of size `ℓ` touching `≥ ℓ * m / s` edges.
      obtain ⟨L, hL_sub, hL_card, hEL_ge⟩ :=
        exists_subset_incident_edges_ge H hunif (by omega) hℓ_pos hℓ_le_s
      let E_L : Finset E := H.edges.filter fun e ↦ (H.inc e ∩ L).Nonempty
      -- Step 2: Delete one vertex `v_e ∈ H.inc e ∩ L` from each `e ∈ E_L` to form `t`-uniform `H*`.
      let pickVert : ∀ e : E, e ∈ E_L → V := fun e he ↦
        (Finset.mem_filter.mp he).2.choose
      have hpick_mem : ∀ e (he : e ∈ E_L), pickVert e he ∈ H.inc e ∧ pickVert e he ∈ L :=
        fun e he ↦ Finset.mem_inter.mp (Finset.mem_filter.mp he).2.choose_spec
      let Hstar : MultiHypergraph V E :=
        { verts := H.verts
          edges := E_L
          inc := fun e ↦ if he : e ∈ E_L then (H.inc e).erase (pickVert e he) else ∅
          inc_subset_verts := fun e he ↦ by
            simp only [he, ↓reduceDIte]
            exact (Finset.erase_subset _ _).trans (H.inc_subset_verts (Finset.mem_filter.mp he).1)
          inc_eq_empty_of_notMem := fun e he ↦ by simp [he] }
      have hHstar_unif : Hstar.IsUniform t := by
        intro e he
        simp only [Hstar, he, ↓reduceDIte]
        rw [Finset.card_erase_of_mem (hpick_mem e he).1, hunif e (Finset.mem_filter.mp he).1]
        omega
      -- Step 3: Verify IH hypotheses for `Hstar` with `k' = k - ℓ`.
      have hk'_r : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓ_le_k
      have hk'_ge_34 : 3 * (k : ℝ) / 4 ≤ ((k - ℓ : ℕ) : ℝ) := by rw [hk'_r]; linarith
      have hk'_ge_half : (k : ℝ) / 2 ≤ ((k - ℓ : ℕ) : ℝ) := by linarith
      have hk'_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by linarith
      have hk'_lo : (2 : ℝ) ^ (t + 2) * Real.logb 2 s ≤ ((k - ℓ : ℕ) : ℝ) := by
        have hpow : (2 : ℝ) ^ (t + 1 + 2) = 2 * (2 : ℝ) ^ (t + 2) := by
          rw [show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]; ring
        rw [hpow] at hk_lo
        linarith
      have hk'_hi : k - ℓ ≤ s := (Nat.sub_le k ℓ).trans hk_hi
      have hm_star :
          3 * (s : ℝ) *
              ((2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / ((k - ℓ : ℕ) : ℝ)) ^ (t - 2) ≤
            (E_L.card : ℝ) := by
        have hEL_r : (ℓ : ℝ) * (H.edges.card : ℝ) / (s : ℝ) ≤ (E_L.card : ℝ) := by
          rw [div_le_iff₀ hs_pos]
          have h1 : ((ℓ * H.edges.card : ℕ) : ℝ) ≤ ((s * E_L.card : ℕ) : ℝ) := by
            exact_mod_cast hEL_ge
          push_cast at h1; linarith
        have hbase_le :
            (2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / ((k - ℓ : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ) := by
          have heq : (2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ) =
              (2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / ((k : ℝ) / 2) := by
            rw [pow_succ]; field_simp
          rw [heq]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk'_ge_half
        have hpow_le :
            ((2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / ((k - ℓ : ℕ) : ℝ)) ^ (t - 2) ≤
              ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) :=
          pow_le_pow_left₀ (by positivity) hbase_le (t - 2)
        have hpow_split :
            ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t + 1 - 2) =
              ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) *
                ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) := by
          have hexp : t + 1 - 2 = (t - 2) + 1 := by omega
          rw [hexp, pow_succ]
        have hstep1 :
            3 * (s : ℝ) *
                ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) ≤
              (ℓ : ℝ) * (H.edges.card : ℝ) / (s : ℝ) := by
          have hmul_x :
              x * (3 * (s : ℝ) *
                ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t + 1 - 2)) / (s : ℝ) =
              3 * (s : ℝ) *
                ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) := by
            rw [hpow_split]; dsimp [x]; field_simp
          rw [← hmul_x]
          refine div_le_div_of_nonneg_right ?_ hs_pos.le
          exact mul_le_mul hx_le_ℓ hm (by positivity) (by positivity)
        calc 3 * (s : ℝ) *
                ((2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / ((k - ℓ : ℕ) : ℝ)) ^ (t - 2)
            ≤ 3 * (s : ℝ) *
                ((2 : ℝ) ^ (t + 4) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (ℓ : ℝ) * (H.edges.card : ℝ) / (s : ℝ) := hstep1
          _ ≤ (E_L.card : ℝ) := hEL_r
      -- Step 4: Apply IH to `Hstar` and set `S = Sstar ∪ L`.
      obtain ⟨Sstar, hSstar_sub, hSstar_le, hSstar_edges⟩ :=
        ih ht2 Hstar hHstar_unif hs32 (k - ℓ) hk'_lo hk'_hi hm_star
      let S : Finset V := Sstar ∪ L
      have hS_sub : S ⊆ H.verts := Finset.union_subset hSstar_sub hL_sub
      have hS_le_k : S.card ≤ k := by
        calc S.card ≤ Sstar.card + L.card := Finset.card_union_le Sstar L
          _ ≤ (k - ℓ) + ℓ := by rw [hL_card]; omega
          _ = k := Nat.sub_add_cancel hℓ_le_k
      have hS_edges_ge : spannedHyperedgeCount Hstar Sstar ≤ spannedHyperedgeCount H S := by
        rw [spannedHyperedgeCount_eq_card, spannedHyperedgeCount_eq_card]
        refine Finset.card_le_card fun e he ↦ ?_
        rw [mem_spannedHyperedges_iff] at he ⊢
        rcases he with ⟨heL, hinc_sub⟩
        refine ⟨(Finset.mem_filter.mp heL).1, fun v hv ↦ ?_⟩
        by_cases hvp : v = pickVert e heL
        · subst hvp; exact Finset.mem_union_right _ (hpick_mem e heL).2
        · apply Finset.mem_union_left
          apply hinc_sub
          simp only [Hstar, heL, ↓reduceDIte]
          exact Finset.mem_erase.mpr ⟨hvp, hv⟩
      have hS_card_le : (S.card : ℝ) ≤ (Sstar.card : ℝ) + (ℓ : ℝ) := by
        have hnat : S.card ≤ Sstar.card + ℓ := by
          rw [← hL_card]; exact Finset.card_union_le Sstar L
        exact_mod_cast hnat
      have hgap :
          -(ℓ : ℝ) + ((k - ℓ : ℕ) : ℝ) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 s) ≥
            (k : ℝ) / ((2 : ℝ) ^ (t + 2) * Real.logb 2 s) := by
        have h1 : (ℓ : ℝ) ≤ (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) := by
          have h2x : 2 * x = (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) := by
            dsimp [x]; rw [pow_succ]; field_simp
          linarith
        have h2 : 3 * (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) ≤
            ((k - ℓ : ℕ) : ℝ) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 s) := by
          have heq : 3 * (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) =
              (3 * (k : ℝ) / 4) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 s) := by
            rw [show t + 3 = (t + 1) + 2 by omega, pow_add]; field_simp; ring
          rw [heq]
          exact div_le_div_of_nonneg_right hk'_ge_34 (by positivity)
        have h3 : (k : ℝ) / ((2 : ℝ) ^ (t + 2) * Real.logb 2 s) =
            2 * (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) := by
          rw [pow_succ]; field_simp; ring
        have h4 : 3 * (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) -
            (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) =
            2 * (k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s) := by ring
        linarith
      refine ⟨S, hS_sub, hS_le_k, ?_⟩
      have hS_edges_r : (spannedHyperedgeCount Hstar Sstar : ℝ) ≤
          (spannedHyperedgeCount H S : ℝ) := by exact_mod_cast hS_edges_ge
      linarith

/-- **Theorem 2, Part 2 (``, ``)**:
Let `t ≥ 3` be an integer and `H = (V, E)` be a `t`-hypergraph with `|V| = s ≥ 2` vertices and
`|E| = m` hyperedges. Let `k ∈ ℕ` satisfy `2^(t+2) * log₂(s) ≤ k ≤ s`. If
`m ≥ 3 * s * ((2^(t+3) * s * log₂(s)) / k)^(t - 2)`, then there exists a subset `S ⊆ V` of
size `|S| ≤ k` spanning at least `|S| + k / (2^(t+1) * log₂(s))` hyperedges. -/
theorem thm_main_graph_part2 {t : ℕ} (ht : 3 ≤ t) (H : MultiHypergraph V E)
    (hH : IsTHypergraph t H) (hs : 2 ≤ H.verts.card)
    {k : ℕ} (hk_lo : (2 : ℝ) ^ (t + 2) * Real.logb 2 H.verts.card ≤ (k : ℝ))
    (hk_hi : k ≤ H.verts.card)
    (hm : 3 * (H.verts.card : ℝ) *
        ((2 : ℝ) ^ (t + 3) * (H.verts.card : ℝ) * Real.logb 2 H.verts.card / (k : ℝ)) ^ (t - 2) ≤
      (H.edges.card : ℝ)) :
    ∃ S ⊆ H.verts, S.card ≤ k ∧
      (S.card : ℝ) + (k : ℝ) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 H.verts.card) ≤
        (spannedHyperedgeCount H S : ℝ) := by
  have hs_pos : (0 : ℝ) < (H.verts.card : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 H.verts.card := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
    exact_mod_cast hs
  have hpow32 : (32 : ℝ) ≤ (2 : ℝ) ^ (t + 2) := by
    have : (2 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (t + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith
  have hs32 : 32 ≤ H.verts.card := by
    have hks : (k : ℝ) ≤ (H.verts.card : ℝ) := by exact_mod_cast hk_hi
    have h32 : (32 : ℝ) ≤ (H.verts.card : ℝ) := by nlinarith
    exact_mod_cast h32
  have hts : t ≤ H.verts.card := by
    have hpow_gt : (t : ℝ) < (2 : ℝ) ^ (t + 2) := by
      have : t < 2 ^ (t + 2) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by omega) (by omega))
      exact_mod_cast this
    have hks : (k : ℝ) ≤ (H.verts.card : ℝ) := by exact_mod_cast hk_hi
    have : (t : ℝ) ≤ (H.verts.card : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨H', hV', hE', hunif', hspan'⟩ := exists_uniform_extension H hH hts
  rw [← hV'] at hs32 hk_lo hk_hi hm
  rw [← hE'] at hm
  obtain ⟨S, hS_sub, hS_le, hS_edges⟩ :=
    thm_main_graph_ind t (by omega) H' hunif' hs32 k hk_lo hk_hi hm
  refine ⟨S, hV' ▸ hS_sub, hS_le, ?_⟩
  have hmono : (spannedHyperedgeCount H' S : ℝ) ≤ (spannedHyperedgeCount H S : ℝ) := by
    exact_mod_cast hspan' S
  rw [hV'] at hS_edges
  linarith

end HypergraphTheorem

section PropositionThree

/-- Sample space of `t`-uniform multi-hypergraphs on `Fin s` with `m` indexed edges:
each of the `m` edges is chosen independently from all `t`-element subsets of `Fin s`. -/
abbrev UniformHypergraphSample (s m t : ℕ) : Type :=
  Fin m → {e : Finset (Fin s) // e.card = t}

/-- View a sample `G : UniformHypergraphSample s m t` as a `t`-uniform `MultiHypergraph`. -/
def sampleToHypergraph {s m t : ℕ} (G : UniformHypergraphSample s m t) :
    MultiHypergraph (Fin s) (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc i := (G i).1
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := absurd (Finset.mem_univ _) h

/-- Every sampled hypergraph is `t`-uniform. -/
theorem isUniform_sampleToHypergraph {s m t : ℕ} (G : UniformHypergraphSample s m t) :
    (sampleToHypergraph G).IsUniform t :=
  fun i _ ↦ (G i).2

/-- Event that a sampled hypergraph contains a `k`-subset of vertices spanning at least `k`
hyperedges. -/
def HasDenseKSubset {s m t : ℕ} (G : UniformHypergraphSample s m t) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin s), S.card = k ∧ k ≤ spannedHyperedgeCount (sampleToHypergraph G) S

/-- Classic upper bound `C(a, b) ≤ (a * e / b)^b` for `1 ≤ b`. -/
private lemma choose_le_mul_exp_div_pow (a b : ℕ) (hb : 1 ≤ b) :
    (a.choose b : ℝ) ≤ ((a : ℝ) * Real.exp 1 / (b : ℝ)) ^ b := by
  have hfact_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hdesc : (a.choose b : ℝ) * (b.factorial : ℝ) ≤ (a : ℝ) ^ b := by
    have h1 : a.choose b * b.factorial = a.descFactorial b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have h2 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
    have h3 : a.choose b * b.factorial ≤ a ^ b := by rw [h1]; exact h2
    exact_mod_cast h3
  have hexp_term : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (b : ℝ)) (by positivity) (b + 1)
    have hmem : b ∈ Finset.range (b + 1) := Finset.mem_range.mpr (Nat.lt_succ_self b)
    exact (Finset.single_le_sum (fun j _ ↦ by positivity) hmem).trans hsum
  have hexp_pow : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ (Real.exp 1) ^ b := by
    rw [← Real.exp_nat_mul, mul_one]; exact hexp_term
  have h1 : (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := (le_div_iff₀ hfact_pos).mpr hdesc
  have h2 : (a : ℝ) ^ b / (b.factorial : ℝ) ≤ ((a : ℝ) * Real.exp 1 / (b : ℝ)) ^ b := by
    rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
    calc (a : ℝ) ^ b / (b.factorial : ℝ) * (b : ℝ) ^ b
        = (a : ℝ) ^ b * ((b : ℝ) ^ b / (b.factorial : ℝ)) := by ring
      _ ≤ (a : ℝ) ^ b * (Real.exp 1) ^ b :=
          mul_le_mul_of_nonneg_left hexp_pow (by positivity)
  exact h1.trans h2

/-- Ratio of binomial coefficients: `C(k, t) / C(s, t) ≤ (k / s)^t` for `t ≤ k ≤ s`. -/
private lemma choose_div_choose_le_pow {t k s : ℕ} (htk : t ≤ k) (hks : k ≤ s) (hs : 1 ≤ s) :
    (k.choose t : ℝ) / (s.choose t : ℝ) ≤ ((k : ℝ) / (s : ℝ)) ^ t := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hct_pos : (0 : ℝ) < (s.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (htk.trans hks))
  rw [div_pow, div_le_div_iff₀ hct_pos (by positivity)]
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  suffices h : (k.descFactorial t : ℝ) * (s : ℝ) ^ t ≤ (k : ℝ) ^ t * (s.descFactorial t : ℝ) by
    have hk_eq : (k.descFactorial t : ℝ) = (t.factorial : ℝ) * (k.choose t : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k t
    have hs_eq : (s.descFactorial t : ℝ) = (t.factorial : ℝ) * (s.choose t : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose s t
    rw [hk_eq, hs_eq] at h
    nlinarith
  have hnat : k.descFactorial t * s ^ t ≤ k ^ t * s.descFactorial t := by
    clear hct_pos hfact_pos hs_pos
    induction t with
    | zero => simp
    | succ r ih =>
      have h1 : k.descFactorial (r + 1) = (k - r) * k.descFactorial r := by
        rw [Nat.descFactorial_succ]
      have h2 : s.descFactorial (r + 1) = (s - r) * s.descFactorial r := by
        rw [Nat.descFactorial_succ]
      have hstep : (k - r) * s ≤ k * (s - r) := by
        have hrk : r ≤ k := by omega
        have hrs : r ≤ s := by omega
        zify [hrk, hrs]
        nlinarith
      rw [h1, h2, pow_succ, pow_succ]
      calc (k - r) * k.descFactorial r * (s ^ r * s)
          = ((k - r) * s) * (k.descFactorial r * s ^ r) := by ring
        _ ≤ (k * (s - r)) * (k ^ r * s.descFactorial r) :=
            Nat.mul_le_mul hstep (ih (by omega))
        _ = k ^ r * k * ((s - r) * s.descFactorial r) := by ring
  exact_mod_cast hnat

/-- Exact per-`k` union bound in the proof of Proposition 3: for fixed `k ≥ t ≥ 3` with
`s ≥ e^3 * k * (m / k)^(1 / (t - 1))`, the fraction of `t`-uniform hypergraphs having a
`k`-subset spanning at least `k` edges is at most `exp (-k)`. -/
theorem prop_random_hypergraph_per_k {s m t k : ℕ} (ht : 3 ≤ t) (hts : t ≤ s)
    (hkt : t ≤ k)
    (hs_bound : Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ)) :
    (Nat.card {G : UniformHypergraphSample s m t // HasDenseKSubset G k} : ℝ) /
        (Nat.card (UniformHypergraphSample s m t) : ℝ) ≤
      Real.exp (-(k : ℝ)) := by
  classical
  let Ω := UniformHypergraphSample s m t
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let E_t := {e : Finset (Fin s) // e.card = t}
  have hEt_card : Fintype.card E_t = s.choose t := by
    have heq : Fintype.card E_t = ((Finset.univ : Finset (Fin s)).powersetCard t).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun e ↦ ⟨e.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩⟩
          invFun := fun e ↦ ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hΩ_card : Fintype.card Ω = (s.choose t) ^ m := by
    simp only [Ω, UniformHypergraphSample, Fintype.card_fun, Fintype.card_fin]
    exact congrArg (· ^ m) hEt_card
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hΩ_card]
    have : 0 < s.choose t := Nat.choose_pos hts
    positivity
  -- If `k > s` or `k > m`, no hypergraph can have a `k`-set spanning `k` edges.
  by_cases hks : s < k
  · have hemp : (Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G _ ⟨S, hScard, _⟩
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  by_cases hkm : m < k
  · have hemp : (Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G _ ⟨S, _, hSedges⟩
      have hle := spannedHyperedgeCount_le_card_edges (sampleToHypergraph G) S
      have hcard_e : (sampleToHypergraph G).edges.card = m := by
        simp [sampleToHypergraph]
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  push Not at hks hkm
  -- Union bound over `S ∈ powersetCard k univ` and `I ∈ powersetCard k univ`.
  let badPair : Finset (Fin s) → Finset (Fin m) → Finset Ω := fun S I ↦
    Finset.univ.filter fun G : Ω ↦ ∀ i ∈ I, (G i).1 ⊆ S
  have hcover : (Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k) ⊆
      ((Finset.univ : Finset (Fin s)).powersetCard k ×ˢ
        (Finset.univ : Finset (Fin m)).powersetCard k).biUnion fun p ↦ badPair p.1 p.2 := by
    intro G hG
    obtain ⟨S, hScard, hSedges⟩ := (Finset.mem_filter.mp hG).2
    rw [spannedHyperedgeCount_eq_card] at hSedges
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hSedges
    refine Finset.mem_biUnion.mpr ⟨(S, I), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
    exact (mem_spannedHyperedges_iff.mp (hI_sub hi)).2
  -- Exact cardinality of `badPair S I`: `(k.choose t)^k * (s.choose t)^(m - k)`.
  have hbadPair_card : ∀ S ∈ (Finset.univ : Finset (Fin s)).powersetCard k,
      ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (badPair S I).card = (k.choose t) ^ k * (s.choose t) ^ (m - k) := by
    intro S hS I hI
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have hIcard := (Finset.mem_powersetCard.mp hI).2
    let E_S := {e : E_t // e.1 ⊆ S}
    have hES_card : Fintype.card E_S = k.choose t := by
      have heq : Fintype.card E_S = (S.powersetCard t).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun e ↦ ⟨e.1.1, Finset.mem_powersetCard.mpr ⟨e.2, e.1.2⟩⟩
            invFun := fun e ↦ ⟨⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩,
              (Finset.mem_powersetCard.mp e.2).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Finset.card_powersetCard, hScard]
    have hcard_eq :
        (badPair S I).card = Fintype.card ((I → E_S) × (({i : Fin m // i ∉ I}) → E_t)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun G ↦
            (fun i ↦ ⟨G.1 i.1, (Finset.mem_filter.mp G.2).2 i.1 i.2⟩,
             fun i ↦ G.1 i.1)
          invFun := fun p ↦
            ⟨fun i ↦ if hi : i ∈ I then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [hi, (p.1 ⟨i, hi⟩).2]⟩⟩
          left_inv := fun G ↦ by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ I <;> simp [hi]
          right_inv := fun p ↦ by
            apply Prod.ext
            · funext ⟨i, hi⟩; simp [hi]
            · funext ⟨i, hi⟩; simp [hi] }
    rw [hcard_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hIcard, hES_card, hEt_card]
  have hcount_le :
      ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ) ≤
        (s.choose k : ℝ) * (m.choose k : ℝ) *
          ((k.choose t : ℝ) ^ k * (s.choose t : ℝ) ^ (m - k)) := by
    have hnat : (Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card ≤
        s.choose k * m.choose k * ((k.choose t) ^ k * (s.choose t) ^ (m - k)) := by
      calc (Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card
          ≤ (((Finset.univ : Finset (Fin s)).powersetCard k ×ˢ
                (Finset.univ : Finset (Fin m)).powersetCard k).biUnion
                fun p ↦ badPair p.1 p.2).card := Finset.card_le_card hcover
        _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin s)).powersetCard k ×ˢ
                (Finset.univ : Finset (Fin m)).powersetCard k,
              (badPair p.1 p.2).card := Finset.card_biUnion_le
        _ = ∑ _p ∈ (Finset.univ : Finset (Fin s)).powersetCard k ×ˢ
                (Finset.univ : Finset (Fin m)).powersetCard k,
              ((k.choose t) ^ k * (s.choose t) ^ (m - k)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rcases Finset.mem_product.mp hp with ⟨hS, hI⟩
            exact hbadPair_card p.1 hS p.2 hI
        _ = s.choose k * m.choose k * ((k.choose t) ^ k * (s.choose t) ^ (m - k)) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Finset.card_powersetCard,
              Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hnat
  -- Divide by `|Ω| = (s.choose t)^m` and apply the binomial inequalities.
  have hprob_le :
      ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        (s.choose k : ℝ) * (m.choose k : ℝ) * ((k.choose t : ℝ) / (s.choose t : ℝ)) ^ k := by
    rw [div_le_iff₀ hΩ_pos]
    have hpow_m : (Fintype.card Ω : ℝ) = (s.choose t : ℝ) ^ k * (s.choose t : ℝ) ^ (m - k) := by
      rw [hΩ_card, Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hkm]
    have hct_ne : (s.choose t : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hts).ne'
    calc ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ)
        ≤ (s.choose k : ℝ) * (m.choose k : ℝ) *
            ((k.choose t : ℝ) ^ k * (s.choose t : ℝ) ^ (m - k)) := hcount_le
      _ = (s.choose k : ℝ) * (m.choose k : ℝ) * ((k.choose t : ℝ) / (s.choose t : ℝ)) ^ k *
            ((s.choose t : ℝ) ^ k * (s.choose t : ℝ) ^ (m - k)) := by
          rw [div_pow]; field_simp
      _ = (s.choose k : ℝ) * (m.choose k : ℝ) * ((k.choose t : ℝ) / (s.choose t : ℝ)) ^ k *
            (Fintype.card Ω : ℝ) := by rw [← hpow_m]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1 : (s.choose k : ℝ) ≤ ((s : ℝ) * Real.exp 1 / (k : ℝ)) ^ k :=
    choose_le_mul_exp_div_pow s k (by omega)
  have hb2 : (m.choose k : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k :=
    choose_le_mul_exp_div_pow m k (by omega)
  have hb3 : ((k.choose t : ℝ) / (s.choose t : ℝ)) ^ k ≤ (((k : ℝ) / (s : ℝ)) ^ t) ^ k :=
    pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow hkt hks (by omega)) k
  have hprod_eq :
      ((s : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
          (((k : ℝ) / (s : ℝ)) ^ t) ^ k =
        (Real.exp 2 * (m : ℝ) * (k : ℝ) ^ (t - 2) / (s : ℝ) ^ (t - 1)) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    have ht_eq1 : (k : ℝ) ^ t = (k : ℝ) ^ (t - 2) * (k : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have ht_eq2 : (s : ℝ) ^ t = (s : ℝ) ^ (t - 1) * (s : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    rw [div_pow, ht_eq1, ht_eq2]
    field_simp
    rw [sq, hexp2]
    ring
  -- Use `hs_bound` raised to the `(t - 1)`-th power to bound the base by `exp (-1)`.
  have hbase_le :
      Real.exp 2 * (m : ℝ) * (k : ℝ) ^ (t - 2) / (s : ℝ) ^ (t - 1) ≤ Real.exp (-1) := by
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hpow_r :
        (Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))) ^ (t - 1) ≤
          (s : ℝ) ^ (t - 1) :=
      pow_le_pow_left₀ (by positivity) hs_bound (t - 1)
    have hcast_t1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hrpow_cancel :
        (((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))) ^ (t - 1) = (m : ℝ) / (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast_t1,
        one_div_mul_cancel ht1_pos.ne', Real.rpow_one]
    rw [mul_pow, mul_pow, hrpow_cancel] at hpow_r
    have hexp_t1 : (Real.exp 3) ^ (t - 1) = Real.exp (3 * ((t - 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hk_pow : (k : ℝ) ^ (t - 1) * ((m : ℝ) / (k : ℝ)) = (m : ℝ) * (k : ℝ) ^ (t - 2) := by
      have : (k : ℝ) ^ (t - 1) = (k : ℝ) ^ (t - 2) * (k : ℝ) := by
        rw [← pow_succ, show t - 2 + 1 = t - 1 by omega]
      rw [this]; field_simp
    have hs_ge : Real.exp (3 * ((t - 1 : ℕ) : ℝ)) * ((m : ℝ) * (k : ℝ) ^ (t - 2)) ≤
        (s : ℝ) ^ (t - 1) := by
      rw [← hexp_t1, ← hk_pow]; linarith
    rw [div_le_iff₀ (by positivity)]
    have hexp_ge : Real.exp 2 ≤ Real.exp (-1) * Real.exp (3 * ((t - 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t - 1 by omega)
      linarith
    calc Real.exp 2 * (m : ℝ) * (k : ℝ) ^ (t - 2)
        = Real.exp 2 * ((m : ℝ) * (k : ℝ) ^ (t - 2)) := by ring
      _ ≤ (Real.exp (-1) * Real.exp (3 * ((t - 1 : ℕ) : ℝ))) * ((m : ℝ) * (k : ℝ) ^ (t - 2)) :=
          mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      _ = Real.exp (-1) * (Real.exp (3 * ((t - 1 : ℕ) : ℝ)) * ((m : ℝ) * (k : ℝ) ^ (t - 2))) := by
          ring
      _ ≤ Real.exp (-1) * (s : ℝ) ^ (t - 1) :=
          mul_le_mul_of_nonneg_left hs_ge (Real.exp_pos _).le
  calc ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ) / (Fintype.card Ω : ℝ)
      ≤ (s.choose k : ℝ) * (m.choose k : ℝ) * ((k.choose t : ℝ) / (s.choose t : ℝ)) ^ k := hprob_le
    _ ≤ ((s : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
          (((k : ℝ) / (s : ℝ)) ^ t) ^ k :=
        mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hb3
          (by positivity) (by positivity)
    _ = (Real.exp 2 * (m : ℝ) * (k : ℝ) ^ (t - 2) / (s : ℝ) ^ (t - 1)) ^ k := hprod_eq
    _ ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
    _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Proposition 3**: Let `t ≥ 3`, `t ≤ s`, and `G = (V, E)` be a uniformly random `t`-uniform
multi-hypergraph with `|V| = s` vertices and `|E| = m` edges. Then with strictly positive
probability (in fact `> 0` under `PMF.uniformOfFintype`, and in particular there exists such a
hypergraph), simultaneously for EVERY `k ≥ t` satisfying
`s ≥ e^3 * k * (m / k)^(1 / (t - 1))`, `G` has no `k`-subset of vertices spanning at least `k`
hyperedges. -/
theorem prop_random_hypergraph_tight {s m t : ℕ} (ht : 3 ≤ t) (hts : t ≤ s) :
    0 < (Nat.card {G : UniformHypergraphSample s m t //
          ∀ k : ℕ, t ≤ k →
            Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
            ¬ HasDenseKSubset G k} : ℝ) /
        (Nat.card (UniformHypergraphSample s m t) : ℝ) := by
  classical
  let Ω := UniformHypergraphSample s m t
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let K : Finset ℕ := (Finset.Icc t s).filter fun k ↦
    Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ)
  let bad : Finset Ω := Finset.univ.filter fun G : Ω ↦
    ∃ k : ℕ, t ≤ k ∧
      Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) ∧
      HasDenseKSubset G k
  have hbad_sub : bad ⊆ K.biUnion fun k ↦ Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k := by
    intro G hG
    obtain ⟨k, hkt, hsb, hdense⟩ := (Finset.mem_filter.mp hG).2
    have ⟨S, hScard, _⟩ := hdense
    have hks : k ≤ s := by
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this; omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkt, hks⟩, hsb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdense⟩⟩
  have hEt_pos : 0 < Fintype.card {e : Finset (Fin s) // e.card = t} := by
    have ⟨A, _, hAc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin s)))
      (n := t) (by simpa using hts)
    exact Fintype.card_pos_iff.mpr ⟨⟨A, hAc⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    simp only [Ω, UniformHypergraphSample, Fintype.card_fun, Fintype.card_fin]
    positivity
  -- Bound `|bad| / |Ω| ≤ ∑ k ∈ K, exp (-k) < 1`.
  have hbad_lt : (bad.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by
    have hsum_bound : (bad.card : ℝ) / (Fintype.card Ω : ℝ) ≤ ∑ k ∈ K, Real.exp (-(k : ℝ)) := by
      calc (bad.card : ℝ) / (Fintype.card Ω : ℝ)
          ≤ ((K.biUnion fun k ↦
                Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ) /
              (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hbad_sub) hΩ_pos.le
        _ ≤ (∑ k ∈ K, ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ)) /
              (Fintype.card Ω : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
            exact_mod_cast (Finset.card_biUnion_le : _ ≤ ∑ k ∈ K, _)
        _ = ∑ k ∈ K, ((Finset.univ.filter fun G : Ω ↦ HasDenseKSubset G k).card : ℝ) /
              (Fintype.card Ω : ℝ) := by simp_rw [div_eq_mul_inv, Finset.sum_mul]
        _ ≤ ∑ k ∈ K, Real.exp (-(k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rcases Finset.mem_filter.mp hk with ⟨hkIcc, hsb⟩
            have hpk := prop_random_hypergraph_per_k (s := s) (m := m) ht hts
              (Finset.mem_Icc.mp hkIcc).1 hsb
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpk
            exact hpk
    have hK_sub : K ⊆ Finset.Ico 3 (s + 1) := fun k hk ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1 with ⟨hkt, hks⟩
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hgeom : ∑ k ∈ Finset.Ico 3 (s + 1), Real.exp (-(k : ℝ)) < 1 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      have hr_lt : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hr_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hsum_le : ∑ k ∈ Finset.Ico 3 (s + 1), Real.exp (-(k : ℝ)) ≤
          ∑ k ∈ Finset.range (s + 1), (1 / 2 : ℝ) ^ (k + 3) := by
        have h1 : ∑ k ∈ Finset.Ico 3 (s + 1), Real.exp (-(k : ℝ)) ≤
            ∑ k ∈ Finset.Ico 3 (s + 1), (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [show Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k by rw [← Real.exp_nat_mul]; ring_nf]
          exact pow_le_pow_left₀ hr_pos.le hr_lt.le k
        refine h1.trans ?_
        have hshift : ∑ k ∈ Finset.Ico 3 (s + 1), (1 / 2 : ℝ) ^ k ≤
            ∑ k ∈ Finset.Ico 3 (s + 4), (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
            (fun _ _ _ ↦ by positivity)
        refine hshift.trans (le_of_eq ?_)
        rw [Finset.sum_Ico_eq_sum_range]
        have heq : s + 4 - 3 = s + 1 := by omega
        rw [heq]
        exact Finset.sum_congr rfl fun k _ ↦ by ring_nf
      have hgeom_val : ∑ k ∈ Finset.range (s + 1), (1 / 2 : ℝ) ^ (k + 3) < 1 / 4 := by
        have hfac : ∑ k ∈ Finset.range (s + 1), (1 / 2 : ℝ) ^ (k + 3) =
            (1 / 8 : ℝ) * ∑ k ∈ Finset.range (s + 1), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; norm_num; ring
        rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 1) := by positivity
        have hsimp : (1 / 8 : ℝ) * (((1 / 2 : ℝ) ^ (s + 1) - 1) / (1 / 2 - 1)) =
            (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (s + 1)) := by ring
        linarith
      linarith
    have hK_le : ∑ k ∈ K, Real.exp (-(k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 3 (s + 1), Real.exp (-(k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦ (Real.exp_pos _).le
    linarith
  -- Good event is the complement of `bad`, so its probability is `1 - |bad| / |Ω| > 0`.
  have hcompl :
      (Finset.univ.filter fun G : Ω ↦
        ∀ k : ℕ, t ≤ k →
          Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
          ¬ HasDenseKSubset G k).card + bad.card = Fintype.card Ω := by
    let good := Finset.univ.filter fun G : Ω ↦
      ∀ k : ℕ, t ≤ k →
        Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
        ¬ HasDenseKSubset G k
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro G hGgood hGbad
      obtain ⟨k, hkt, hsb, hdense⟩ := (Finset.mem_filter.mp hGbad).2
      exact (Finset.mem_filter.mp hGgood).2 k hkt hsb hdense
    have hunion : good ∪ bad = Finset.univ := by
      ext G
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, good, bad, Finset.mem_filter,
        true_and]
      by_cases h : ∀ k : ℕ, t ≤ k →
          Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
          ¬ HasDenseKSubset G k
      · exact Or.inl h
      · push Not at h; exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hcompl_r :
      ((Finset.univ.filter fun G : Ω ↦
        ∀ k : ℕ, t ≤ k →
          Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
          ¬ HasDenseKSubset G k).card : ℝ) / (Fintype.card Ω : ℝ) =
      1 - (bad.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have h1 : ((Finset.univ.filter fun G : Ω ↦
        ∀ k : ℕ, t ≤ k →
          Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
          ¬ HasDenseKSubset G k).card : ℝ) + (bad.card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcompl
    rw [eq_sub_iff_add_eq, ← add_div, h1, div_self hΩ_pos.ne']
  linarith

/-- Existential corollary of Proposition 3: for every `t ≥ 3` and `t ≤ s`, there exists a
`t`-uniform multi-hypergraph on `Fin s` with `m` hyperedges having no `k`-subset spanning at
least `k` hyperedges for all `k ≥ t` with `s ≥ e^3 * k * (m / k)^(1 / (t - 1))`. -/
theorem exists_sparse_hypergraph {s m t : ℕ} (ht : 3 ≤ t) (hts : t ≤ s) :
    ∃ G : UniformHypergraphSample s m t,
      ∀ k : ℕ, t ≤ k →
        Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
        ¬ HasDenseKSubset G k := by
  have hpos := prop_random_hypergraph_tight (s := s) (m := m) ht hts
  have hnum_pos :
      0 < Nat.card {G : UniformHypergraphSample s m t //
            ∀ k : ℕ, t ≤ k →
              Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
              ¬ HasDenseKSubset G k} := by
    by_contra h0
    have hzero : Nat.card {G : UniformHypergraphSample s m t //
            ∀ k : ℕ, t ≤ k →
              Real.exp 3 * (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (s : ℝ) →
              ¬ HasDenseKSubset G k} = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨⟨G, hG⟩⟩ := Nat.card_pos_iff.mp hnum_pos |>.1
  exact ⟨G, hG⟩

end PropositionThree

end Papers.arxiv_2108_05970
