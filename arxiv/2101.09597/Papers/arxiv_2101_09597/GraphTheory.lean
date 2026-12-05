module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2101_09597.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ramsey Numbers, Triangle-Free Self-Complementary Graphs, Turán's Bound, and Orthogonality Graphs

This module establishes the graph-theoretic preparations and extremal bounds used in
`arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis, *Almost orthogonal subsets of vector
spaces over finite fields*), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.card_lt_cliqueRamsey_of_cliqueFree`: any finite graph avoiding $K_s$
  whose complement avoids $K_t$ has strictly fewer than $R(s, t)$ vertices.
* `Papers.arxiv_2101_09597.cliqueRamsey_three_sixteen_le`: the refined triangle-free Ramsey
  upper bound $R(3, 16) \le 127$ obtained by neighbourhood-triple double counting.
* `Papers.arxiv_2101_09597.iso_cycleGraph_five_or_card_le_four`: any finite triangle-free graph
  whose complement is also triangle-free is either isomorphic to $C_5$ or has at most $4$
  vertices.
* `Papers.arxiv_2101_09597.mul_card_edgeFinset_le_of_cliqueFree` and
  `Papers.arxiv_2101_09597.card_edgeFinset_le_of_cliqueFree`: Turán's edge upper bound
  $|E(G)| \le (1 - 1 / r)(n^2 / 2)$ for $K_{r + 1}$-free graphs on $n$ vertices.
* `Papers.arxiv_2101_09597.cliqueFree_nonOrthGraph_of_isKLOrthogonal`,
  `Papers.arxiv_2101_09597.cliqueFree_compl_nonOrthGraph_iff`,
  `Papers.arxiv_2101_09597.cliqueFree_compl_nonOrthGraph_iff_isOrthogonalSet`, and
  `Papers.arxiv_2101_09597.card_lt_cliqueRamsey_of_isKLOrthogonal`: correspondence between
  cliques/independent sets of `nonOrthGraph B S` and $(k, 2)$-orthogonal / orthogonal subsets.

## Source correspondence

* Section 3 (`main.tex` lines 358–374): Ramsey display `` (reusing
  `SimpleGraph.cliqueRamsey_*` from `PaperLib.Combinatorics.Ramsey.DiagonalBounds`) and
  ``.
* Section 3 & Section 6 (`main.tex` lines 512–531, 1150–1167): `nonOrthGraph` clique-freeness and
  the $n = 18$ threshold bound $R(3, 16) \le 127$.
* Section 7 (`main.tex` lines 1240–1252): `` and its application to
  `nonOrthGraph`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)
open scoped Nat

/-! ### Clique Ramsey numbers and triangle-free neighbourhood double counting -/

section RamseyBounds

/-- Every finite graph $G$ that is $K_s$-free and whose complement $G^c$ is $K_t$-free has
strictly fewer than $R(s, t)$ vertices. -/
theorem card_lt_cliqueRamsey_of_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V} {s t : ℕ}
    (hs : G.CliqueFree s) (ht : Gᶜ.CliqueFree t) :
    Fintype.card V < SimpleGraph.cliqueRamsey s t := by
  classical
  rw [SimpleGraph.cliqueRamsey_comm, SimpleGraph.lt_cliqueRamsey_iff]
  intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin t)) (⊤ : SimpleGraph (Fin s)) :=
    (SimpleGraph.Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp hR' G.toTopEdgeLabeling with h0 | h1
  · rw [G.toTopEdgeLabeling_labelGraph_compl,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h0
    exact h0 ht
  · rw [G.toTopEdgeLabeling_labelGraph,
      ← SimpleGraph.not_cliqueFree_iff_top_isContained] at h1
    exact h1 hs

private lemma cliqueFree_induce_of_cliqueFree {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hG : G.CliqueFree s) (S : Set V) : (G.induce S).CliqueFree s := by
  classical
  intro K hK
  refine hG (K.map (Function.Embedding.subtype _)) ⟨fun x hx y hy hxy ↦ ?_, by simp [hK.2]⟩
  rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
  exact hK.1 hx' hy' (Subtype.coe_ne_coe.mp hxy)

private lemma card_lt_of_isClique_of_cliqueFree {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hG : G.CliqueFree m) {A : Finset V} (hA : G.IsClique (A : Set V)) : A.card < m := by
  by_contra! hm
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hm
  exact hG B ⟨fun x hx y hy hxy ↦ hA (hBA hx) (hBA hy) hxy, hBcard⟩

private lemma isClique_compl_neighborFinset_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  classical
  intro x hx y hy hxy
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
  refine (G.compl_adj x y).mpr ⟨hxy, fun hxy_adj ↦ ?_⟩
  have hcard : ({v, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx.ne, hy.ne]), Finset.card_pair hxy]
  refine hG {v, x, y} ⟨fun a ha b hb hab ↦ ?_, hcard⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> subst ha <;> subst hb
  exacts [(hab rfl).elim, hx, hy, hx.symm, (hab rfl).elim, hxy_adj, hy.symm, hxy_adj.symm,
    (hab rfl).elim]

private lemma degree_lt_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hG : G.CliqueFree 3) (hGm : Gᶜ.CliqueFree m) (v : V) :
    G.degree v < m :=
  G.card_neighborFinset_eq_degree v ▸ card_lt_of_isClique_of_cliqueFree hGm
    (isClique_compl_neighborFinset_of_cliqueFree_three hG v)

private lemma card_le_degree_add_ramsey {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m R₁ : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ Fintype.card V) (hG : G.CliqueFree 3)
    (hGm : Gᶜ.CliqueFree m) (hR₁ : SimpleGraph.cliqueRamsey 3 (m - 1) ≤ R₁) (u : V) :
    Fintype.card V ≤ G.degree u + R₁ := by
  classical
  let M : Finset V := (Finset.univ.erase u) \ G.neighborFinset u
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
  have hMcard : M.card = Fintype.card V - 1 - G.degree u := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, G.card_neighborFinset_eq_degree]
  have hdu : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hMc_cf : (G.induce (M : Set V))ᶜ.CliqueFree (m - 1) := by
    intro K hK
    let K' : Finset V := K.map (Function.Embedding.subtype _)
    have huK' : u ∉ K' := fun hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨⟨w, hw⟩, -, hwu⟩
      exact (Finset.mem_erase.mp (Finset.sdiff_subset hw)).1 hwu
    have hcard : (insert u K').card = m := by
      rw [Finset.card_insert_of_notMem huK', Finset.card_map, hK.2]; omega
    refine hGm (insert u K') ⟨fun a ha b hb hab ↦ ?_, hcard⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · rcases Finset.mem_map.mp hb with ⟨⟨w, hw⟩, -, rfl⟩
      rw [ha] at hab ⊢
      exact (G.compl_adj u w).mpr
        ⟨hab, fun hadj ↦ (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset u w).mpr hadj)⟩
    · rcases Finset.mem_map.mp ha with ⟨⟨w, hw⟩, -, rfl⟩
      rw [hb] at hab ⊢
      exact (G.compl_adj w u).mpr
        ⟨hab, fun hadj ↦ (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset u w).mpr hadj.symm)⟩
    · rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
      exact (G.compl_adj _ _).mpr ⟨hab, ((_ : SimpleGraph _).compl_adj x y).mp
        (hK.1 hx hy (Subtype.coe_ne_coe.mp hab)) |>.2⟩
  have hlt := card_lt_cliqueRamsey_of_cliqueFree
    (cliqueFree_induce_of_cliqueFree hG (M : Set V)) hMc_cf
  simp only [Finset.coe_sort_coe, Fintype.card_coe, hMcard] at hlt
  omega

private lemma choose_three_convex_ineq {d : ℕ} (hd : 3 ≤ d) (c : ℕ) :
    (d - 1).choose 3 + (d - 2).choose 2 ≤ (d - c).choose 3 + (d - 2).choose 2 * c := by
  rcases c with _ | _ | c
  · rw [Nat.sub_zero]
    have hmono : (d - 2).choose 2 ≤ (d - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hpasc : d.choose 3 = (d - 1).choose 3 + (d - 1).choose 2 := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, add_comm]
    omega
  · simp
  · induction c with
    | zero =>
      change (d - 1).choose 3 + (d - 2).choose 2 ≤ (d - 2).choose 3 + (d - 2).choose 2 * 2
      have hpasc : (d - 1).choose 3 = (d - 2).choose 3 + (d - 2).choose 2 := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
        rw [Nat.choose_succ_succ, add_comm]
      omega
    | succ k ih =>
      have hstep : (d - (k + 2)).choose 3 ≤ (d - (k + 3)).choose 3 + (d - 2).choose 2 := by
        by_cases hlt : k + 2 < d
        · have hpasc : (d - (k + 2)).choose 3 =
              (d - (k + 3)).choose 3 + (d - (k + 3)).choose 2 := by
            conv_lhs => rw [show d - (k + 2) = (d - (k + 3)) + 1 by omega]
            rw [Nat.choose_succ_succ, add_comm]
          have hmono := Nat.choose_le_choose 2 (show d - (k + 3) ≤ d - 2 by omega)
          omega
        · rw [show d - (k + 2) = 0 by omega]; simp
      refine ih.trans ((Nat.add_le_add_right hstep _).trans_eq (by ring))

private def validMaxDeg (N R₁ R₃ d : ℕ) : Bool :=
  decide (N ≤ d + R₁) && decide (¬ (N = d + R₁ ∧ (N * d) % 2 = 1)) &&
    (decide (d < 3) || (decide (d - 2 ≤ R₃) &&
      decide ((N - 1 - d) * ((d - 1).choose 3 + (d - 2).choose 2) ≤
        d.choose 3 * (R₃ + 2 - d) + (d - 2).choose 2 * d * (d - 1))))

private lemma exists_validMaxDeg_of_cliqueFree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m R₁ R₃ : ℕ} (hm : 4 ≤ m) (hN : 1 ≤ Fintype.card V) (hG : G.CliqueFree 3)
    (hGm : Gᶜ.CliqueFree m) (hR₁ : SimpleGraph.cliqueRamsey 3 (m - 1) ≤ R₁)
    (hR₃ : SimpleGraph.cliqueRamsey 3 (m - 3) ≤ R₃) :
    ∃ d ∈ Finset.range (min (Fintype.card V) m),
      validMaxDeg (Fintype.card V) R₁ R₃ d = true := by
  classical
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u)
    (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  set d := G.degree v; set N := Fintype.card V
  refine ⟨d, Finset.mem_range.mpr (lt_min (G.degree_lt_card_verts v)
    (degree_lt_of_cliqueFree_three hG hGm v)), ?_⟩
  have hdR₁ : N ≤ d + R₁ := card_le_degree_add_ramsey (by omega) hN hG hGm hR₁ v
  have hpar : ¬ (N = d + R₁ ∧ (N * d) % 2 = 1) := by
    rintro ⟨heq, hodd⟩
    have hreg : ∀ u : V, G.degree u = d := fun u ↦ by
      have := hvmax u (Finset.mem_univ u)
      have := card_le_degree_add_ramsey (by omega) hN hG hGm hR₁ u; omega
    have hhand := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhand
    change N * d = 2 * G.edgeFinset.card at hhand; omega
  have htriple : d < 3 ∨ (d - 2 ≤ R₃ ∧
      (N - 1 - d) * ((d - 1).choose 3 + (d - 2).choose 2) ≤
        d.choose 3 * (R₃ + 2 - d) + (d - 2).choose 2 * d * (d - 1)) := by
    by_cases hd3 : d < 3
    · exact Or.inl hd3
    · right; push Not at hd3
      let Nv : Finset V := G.neighborFinset v
      have hNv_card : Nv.card = d := G.card_neighborFinset_eq_degree v
      let M : Finset V := (Finset.univ.erase v) \ Nv
      have hNv_sub : Nv ⊆ Finset.univ.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
      have hM_card : M.card = N - 1 - d := by
        rw [Finset.card_sdiff_of_subset hNv_sub, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, hNv_card]
      let UM : Finset V → Finset V := fun A ↦ M.filter fun w ↦ Disjoint (G.neighborFinset w) A
      have hUM_bound : ∀ A ∈ Nv.powersetCard 3, (d - 3) + (UM A).card + 1 ≤ R₃ := by
        intro A hA
        obtain ⟨hANv, hAcard⟩ := Finset.mem_powersetCard.mp hA
        let Z : Finset V := (Nv \ A) ∪ UM A
        have hdisj_Z : Disjoint (Nv \ A) (UM A) := Finset.disjoint_left.mpr fun x hx hUM ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hUM).1).2 (Finset.sdiff_subset hx)
        have hZ_card : Z.card = (d - 3) + (UM A).card := by
          rw [Finset.card_union_of_disjoint hdisj_Z, Finset.card_sdiff_of_subset hANv,
            hNv_card, hAcard]
        have hdisj_ZA : Disjoint Z A := Finset.disjoint_left.mpr fun z hz ha ↦ by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          exacts [(Finset.mem_sdiff.mp hz1).2 ha,
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2).1).2 (hANv ha)]
        have hNv_clq : Gᶜ.IsClique (Nv : Set V) :=
          isClique_compl_neighborFinset_of_cliqueFree_three hG v
        have hZA_adj : ∀ z ∈ Z, ∀ a ∈ A, Gᶜ.Adj z a := fun z hz a ha ↦ by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · exact hNv_clq (Finset.sdiff_subset hz1) (hANv ha)
              (fun h ↦ (Finset.mem_sdiff.mp hz1).2 (h ▸ ha))
          · obtain ⟨hzM, hdisj_z⟩ := Finset.mem_filter.mp hz2
            exact (G.compl_adj z a).mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hzM).2 (h ▸ hANv ha),
              fun hadj ↦ Finset.disjoint_left.mp hdisj_z ((G.mem_neighborFinset z a).mpr hadj) ha⟩
        have hZc_cf : (G.induce (Z : Set V))ᶜ.CliqueFree (m - 3) := by
          intro K hK
          let K' : Finset V := K.map (Function.Embedding.subtype _)
          have hK'Z : K' ⊆ Z := fun x hx ↦ by
            rcases Finset.mem_map.mp hx with ⟨⟨z, hz⟩, -, rfl⟩; exact hz
          have hcard : (K' ∪ A).card = m := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hK'Z hdisj_ZA),
              Finset.card_map, hK.2, hAcard]; omega
          refine hGm (K' ∪ A) ⟨fun x hx y hy hxy ↦ ?_, hcard⟩
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
            exact (G.compl_adj _ _).mpr ⟨hxy,
              ((_ : SimpleGraph _).compl_adj x' y').mp (hK.1 hx' hy' (Subtype.coe_ne_coe.mp hxy))
              |>.2⟩
          · exact hZA_adj x (hK'Z hx) y hy
          · exact (hZA_adj y (hK'Z hy) x hx).symm
          · exact hNv_clq (hANv hx) (hANv hy) hxy
        have hlt := card_lt_cliqueRamsey_of_cliqueFree
          (cliqueFree_induce_of_cliqueFree hG (Z : Set V)) hZc_cf
        simp only [Finset.coe_sort_coe, Fintype.card_coe, hZ_card] at hlt; omega
      obtain ⟨A₀, hA₀Nv, hA₀card⟩ := Finset.exists_subset_card_eq (hNv_card ▸ hd3)
      have hd2R₃ : d - 2 ≤ R₃ := by
        have := hUM_bound A₀ (Finset.mem_powersetCard.mpr ⟨hA₀Nv, hA₀card⟩); omega
      let c : V → ℕ := fun w ↦ (G.neighborFinset w ∩ Nv).card
      have hsum_c : ∑ w ∈ M, c w ≤ d * (d - 1) := by
        have hswap : ∑ w ∈ M, c w = ∑ u ∈ Nv, (G.neighborFinset u ∩ M).card := by
          have hl : ∀ w ∈ M, c w = ∑ u ∈ Nv, if G.Adj w u then 1 else 0 := fun w _ ↦ by
            have heq : G.neighborFinset w ∩ Nv = Nv.filter (G.Adj w) := by
              ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
            change (G.neighborFinset w ∩ Nv).card = _; rw [heq, Finset.card_filter]
          have hr : ∀ u ∈ Nv, (G.neighborFinset u ∩ M).card =
              ∑ w ∈ M, if G.Adj w u then 1 else 0 := fun u _ ↦ by
            have heq : G.neighborFinset u ∩ M = M.filter (fun w ↦ G.Adj w u) := by
              ext w; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
            rw [heq, Finset.card_filter]
          rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
        rw [hswap]
        refine (Finset.sum_le_sum (g := fun _ ↦ d - 1) fun u hu ↦ ?_).trans_eq (by simp [hNv_card])
        have hvu : v ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
        have hsub_er : G.neighborFinset u ∩ M ⊆ (G.neighborFinset u).erase v := fun w hw ↦
          Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (Finset.sdiff_subset (Finset.mem_inter.mp hw).2)).1,
             (Finset.mem_inter.mp hw).1⟩
        have hle1 := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem hvu, G.card_neighborFinset_eq_degree] at hle1
        have hle2 := hvmax u (Finset.mem_univ u); omega
      have hsum_ch : ∑ w ∈ M, (d - c w).choose 3 ≤ d.choose 3 * (R₃ + 2 - d) := by
        have hch_eq : ∀ w ∈ M, (d - c w).choose 3 =
            ((Nv.powersetCard 3).filter fun A ↦ Disjoint (G.neighborFinset w) A).card := by
          intro w _
          have hsdiff_c : (Nv \ G.neighborFinset w).card = d - c w := by
            have hs := Finset.card_sdiff_add_card_inter Nv (G.neighborFinset w)
            rw [hNv_card, Finset.inter_comm] at hs
            change (Nv \ G.neighborFinset w).card + c w = d at hs; omega
          rw [← hsdiff_c, ← Finset.card_powersetCard 3 (Nv \ G.neighborFinset w)]
          congr 1; ext A
          simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_sdiff,
            Finset.disjoint_left]
          exact ⟨fun ⟨⟨hANv, hdisj⟩, hcard⟩ ↦ ⟨⟨hANv, hcard⟩, fun x hxw hxA ↦ hdisj hxA hxw⟩,
            fun ⟨⟨hANv, hcard⟩, hdisj⟩ ↦ ⟨⟨hANv, fun x hxA hxW ↦ hdisj hxW hxA⟩, hcard⟩⟩
        rw [Finset.sum_congr rfl hch_eq]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
        calc ∑ A ∈ Nv.powersetCard 3, ∑ w ∈ M, (if Disjoint (G.neighborFinset w) A then 1 else 0)
            = ∑ A ∈ Nv.powersetCard 3, (UM A).card := by simp only [UM, Finset.card_filter]
          _ ≤ ∑ _A ∈ Nv.powersetCard 3, (R₃ + 2 - d) := Finset.sum_le_sum fun A hA ↦ by
              have := hUM_bound A hA; omega
          _ = d.choose 3 * (R₃ + 2 - d) := by simp [Finset.card_powersetCard, hNv_card]
      refine ⟨hd2R₃, ?_⟩
      calc (N - 1 - d) * ((d - 1).choose 3 + (d - 2).choose 2)
          = ∑ _w ∈ M, ((d - 1).choose 3 + (d - 2).choose 2) := by simp [hM_card]
        _ ≤ ∑ w ∈ M, ((d - c w).choose 3 + (d - 2).choose 2 * c w) :=
            Finset.sum_le_sum fun w _ ↦ choose_three_convex_ineq hd3 (c w)
        _ = (∑ w ∈ M, (d - c w).choose 3) + (d - 2).choose 2 * ∑ w ∈ M, c w := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ d.choose 3 * (R₃ + 2 - d) + (d - 2).choose 2 * (d * (d - 1)) :=
            Nat.add_le_add hsum_ch (Nat.mul_le_mul_left _ hsum_c)
        _ = d.choose 3 * (R₃ + 2 - d) + (d - 2).choose 2 * d * (d - 1) := by ring
  unfold validMaxDeg
  rcases htriple with hd3 | ⟨hd2R₃, hineq⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨hdR₁, hpar⟩, Or.inl hd3⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨hdR₁, hpar⟩, Or.inr ⟨hd2R₃, hineq⟩⟩

private lemma cliqueRamsey_three_step {m R₁ R₃ N : ℕ} (hm : 4 ≤ m) (hN : 1 ≤ N)
    (hR₁ : SimpleGraph.cliqueRamsey 3 (m - 1) ≤ R₁)
    (hR₃ : SimpleGraph.cliqueRamsey 3 (m - 3) ≤ R₃)
    (hcheck : ∀ d ∈ Finset.range (min N m), validMaxDeg N R₁ R₃ d = false) :
    SimpleGraph.cliqueRamsey 3 m ≤ N := by
  rw [SimpleGraph.cliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey₂_iff]
  intro C; by_contra hno; rw [not_or] at hno
  have hcf0 : (C.labelGraph 0).CliqueFree 3 := fun K hK ↦
    hno.1 ((SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp fun hcf ↦ hcf K hK)
  have hcf1 : (C.labelGraph 0)ᶜ.CliqueFree m := by
    rw [← SimpleGraph.TopEdgeLabeling.labelGraph_one_eq_compl]
    exact fun K hK ↦
      hno.2 ((SimpleGraph.not_cliqueFree_iff_top_isContained m).mp fun hcf ↦ hcf K hK)
  have hN' : 1 ≤ Fintype.card (Fin N) := by simpa using hN
  obtain ⟨d, hdmem, hdval⟩ := exists_validMaxDeg_of_cliqueFree hm hN' hcf0 hcf1 hR₁ hR₃
  rw [Fintype.card_fin] at hdmem hdval
  exact Bool.noConfusion (hdval.symm.trans (hcheck d hdmem))

/-- Refined off-diagonal Ramsey upper bound $R(3, 16) \le 127$. -/
theorem cliqueRamsey_three_sixteen_le : SimpleGraph.cliqueRamsey 3 16 ≤ 127 := by
  have h2 : SimpleGraph.cliqueRamsey 3 2 ≤ 3 :=
    (SimpleGraph.cliqueRamsey_two_right (by decide)).le
  have h3 : SimpleGraph.cliqueRamsey 3 3 ≤ 6 := SimpleGraph.cliqueRamsey_three_three.le
  have h4 : SimpleGraph.cliqueRamsey 3 4 ≤ 9 := SimpleGraph.cliqueRamsey_three_four.le
  have h5 := cliqueRamsey_three_step (m := 5) (N := 14) (by decide) (by decide) h4 h2 (by decide)
  have h6 := cliqueRamsey_three_step (m := 6) (N := 19) (by decide) (by decide) h5 h3 (by decide)
  have h7 := cliqueRamsey_three_step (m := 7) (N := 25) (by decide) (by decide) h6 h4 (by decide)
  have h8 := cliqueRamsey_three_step (m := 8) (N := 33) (by decide) (by decide) h7 h5 (by decide)
  have h9 := cliqueRamsey_three_step (m := 9) (N := 41) (by decide) (by decide) h8 h6 (by decide)
  have h10 :=
    cliqueRamsey_three_step (m := 10) (N := 50) (by decide) (by decide) h9 h7 (by decide)
  have h11 :=
    cliqueRamsey_three_step (m := 11) (N := 61) (by decide) (by decide) h10 h8 (by decide)
  have h12 :=
    cliqueRamsey_three_step (m := 12) (N := 72) (by decide) (by decide) h11 h9 (by decide)
  have h13 :=
    cliqueRamsey_three_step (m := 13) (N := 84) (by decide) (by decide) h12 h10 (by decide)
  have h14 :=
    cliqueRamsey_three_step (m := 14) (N := 97) (by decide) (by decide) h13 h11 (by decide)
  have h15 :=
    cliqueRamsey_three_step (m := 15) (N := 112) (by decide) (by decide) h14 h12 (by decide)
  exact cliqueRamsey_three_step (by decide) (by decide) h15 h13 (by decide)

end RamseyBounds

/-! ### Characterization of finite graphs with $K_3$-free graph and complement -/

section FiveCycleCharacterization

/-- Every finite triangle-free graph whose complement is also triangle-free is either isomorphic
to the $5$-cycle $C_5$ or has at most $4$ vertices. -/
theorem iso_cycleGraph_five_or_card_le_four {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hH : H.CliqueFree 3) (hHc : Hᶜ.CliqueFree 3) :
    Nonempty (H ≃g SimpleGraph.cycleGraph 5) ∨ Fintype.card V ≤ 4 := by
  classical
  have hlt6 : Fintype.card V < 6 := by
    simpa [SimpleGraph.cliqueRamsey_three_three] using card_lt_cliqueRamsey_of_cliqueFree hH hHc
  by_cases hle4 : Fintype.card V ≤ 4
  · exact Or.inr hle4
  · left
    have hcard5 : Fintype.card V = 5 := by omega
    have hdeg2 : ∀ u : V, H.degree u = 2 := fun u ↦ by
      have hd1 : H.degree u < 3 := degree_lt_of_cliqueFree_three hH hHc u
      have hd2 : Hᶜ.degree u < 3 := degree_lt_of_cliqueFree_three hHc (by simpa using hH) u
      have hsum : H.degree u + Hᶜ.degree u + 1 = Fintype.card V := by
        rw [SimpleGraph.degree_compl]; omega
      omega
    obtain ⟨v₀, -⟩ := Finset.card_pos.mp (show 0 < (Finset.univ : Finset V).card by simp [hcard5])
    obtain ⟨v₁, v₄, hv14, hNv₀⟩ := Finset.card_eq_two.mp
      (by rw [H.card_neighborFinset_eq_degree, hdeg2] : (H.neighborFinset v₀).card = 2)
    have hadj01 : H.Adj v₀ v₁ := (H.mem_neighborFinset v₀ v₁).mp (by simp [hNv₀])
    have hadj04 : H.Adj v₀ v₄ := (H.mem_neighborFinset v₀ v₄).mp (by simp [hNv₀])
    have hv01 : v₀ ≠ v₁ := hadj01.ne
    have hv04 : v₀ ≠ v₄ := hadj04.ne
    have hnadj14 : ¬ H.Adj v₁ v₄ := fun h14 ↦
      ((H.compl_adj v₁ v₄).mp (isClique_compl_neighborFinset_of_cliqueFree_three hH v₀
        (by simp [hNv₀]) (by simp [hNv₀]) hv14)).2 h14
    have hv0_in_N1 : v₀ ∈ H.neighborFinset v₁ := (H.mem_neighborFinset v₁ v₀).mpr hadj01.symm
    obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hv0_in_N1, H.card_neighborFinset_eq_degree, hdeg2] :
        ((H.neighborFinset v₁).erase v₀).card = 1)
    have hv2_mem : v₂ ∈ (H.neighborFinset v₁).erase v₀ := by simp [hv2_eq]
    have hv20 : v₂ ≠ v₀ := (Finset.mem_erase.mp hv2_mem).1
    have hadj12 : H.Adj v₁ v₂ :=
      (H.mem_neighborFinset v₁ v₂).mp (Finset.mem_erase.mp hv2_mem).2
    have hv12 : v₁ ≠ v₂ := hadj12.ne
    have hv24 : v₂ ≠ v₄ := fun h ↦ hnadj14 (h ▸ hadj12)
    have hNv₁ : H.neighborFinset v₁ = {v₀, v₂} := by
      rw [← Finset.insert_erase hv0_in_N1, hv2_eq]
    have hv0_in_N4 : v₀ ∈ H.neighborFinset v₄ := (H.mem_neighborFinset v₄ v₀).mpr hadj04.symm
    obtain ⟨v₃, hv3_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hv0_in_N4, H.card_neighborFinset_eq_degree, hdeg2] :
        ((H.neighborFinset v₄).erase v₀).card = 1)
    have hv3_mem : v₃ ∈ (H.neighborFinset v₄).erase v₀ := by simp [hv3_eq]
    have hv30 : v₃ ≠ v₀ := (Finset.mem_erase.mp hv3_mem).1
    have hadj43 : H.Adj v₄ v₃ :=
      (H.mem_neighborFinset v₄ v₃).mp (Finset.mem_erase.mp hv3_mem).2
    have hv43 : v₄ ≠ v₃ := hadj43.ne
    have hv31 : v₃ ≠ v₁ := fun h ↦ hnadj14 (h ▸ hadj43).symm
    have hNv₄ : H.neighborFinset v₄ = {v₀, v₃} := by
      rw [← Finset.insert_erase hv0_in_N4, hv3_eq]
    have hv23 : v₂ ≠ v₃ := by
      intro h23
      let S₄ : Finset V := {v₀, v₁, v₂, v₄}
      have hS₄_card : S₄.card = 4 := by
        simp only [S₄]
        rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm, hv04]),
          Finset.card_insert_of_notMem (by simp [hv12, hv14]), Finset.card_pair hv24]
      have hNv₂_4 : H.neighborFinset v₂ = {v₁, v₄} := by
        have hsub4 : ({v₁, v₄} : Finset V) ⊆ H.neighborFinset v₂ := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx <;> rw [hx]
          exacts [(H.mem_neighborFinset v₂ v₁).mpr hadj12.symm,
            (H.mem_neighborFinset v₂ v₄).mpr (h23 ▸ hadj43).symm]
        exact (Finset.eq_of_subset_of_card_le hsub4
          (by rw [H.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hv14])).symm
      have hS₄_closed : ∀ x ∈ S₄, H.neighborFinset x ⊆ S₄ := by
        intro x hx y hy
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx | hx | hx | hx <;> rw [hx] at hy
        · rw [hNv₀] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> simp [hy]
        · rw [hNv₁] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> simp [hy]
        · rw [hNv₂_4] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> simp [hy]
        · rw [hNv₄, ← h23] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy <;> simp [hy]
      have hsdiff_card : (Finset.univ \ S₄).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₄), Finset.card_univ, hcard5,
          hS₄_card]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_not : w ∉ S₄ := (Finset.mem_sdiff.mp (show w ∈ Finset.univ \ S₄ by simp [hw])).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by rw [H.card_neighborFinset_eq_degree, hdeg2]; decide : 0 < (H.neighborFinset w).card)
      have hadj_wu : H.Adj w u := (H.mem_neighborFinset w u).mp hu
      have hu_not : u ∉ S₄ := fun huS ↦
        hw_not (hS₄_closed u huS ((H.mem_neighborFinset u w).mpr hadj_wu.symm))
      have hu_sdiff : u ∈ Finset.univ \ S₄ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
      rw [hw, Finset.mem_singleton] at hu_sdiff
      exact hadj_wu.ne hu_sdiff.symm
    have huniv_eq : (Finset.univ : Finset V) = {v₀, v₁, v₂, v₃, v₄} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard5,
        Finset.card_insert_of_notMem (by simp [hv01, hv20.symm, hv30.symm, hv04]),
        Finset.card_insert_of_notMem (by simp [hv12, hv31.symm, hv14]),
        Finset.card_insert_of_notMem (by simp [hv23, hv24]), Finset.card_pair hv43.symm]
    have hNv₂ : H.neighborFinset v₂ = {v₁, v₃} := by
      have hsub : H.neighborFinset v₂ ⊆ {v₁, v₃} := fun x hx ↦ by
        have hmem : x ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset V) := huniv_eq ▸ Finset.mem_univ x
        have hadj2x : H.Adj v₂ x := (H.mem_neighborFinset v₂ x).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with hx0 | hx1 | hx2 | hx3 | hx4
        · rw [hx0] at hadj2x
          have h := (H.mem_neighborFinset v₀ v₂).mpr hadj2x.symm
          rw [hNv₀] at h; simp [hv12.symm, hv24] at h
        · exact Or.inl hx1
        · exact (hadj2x.ne hx2.symm).elim
        · exact Or.inr hx3
        · rw [hx4] at hadj2x
          have h := (H.mem_neighborFinset v₄ v₂).mpr hadj2x.symm
          rw [hNv₄] at h; simp [hv20, hv23] at h
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [H.card_neighborFinset_eq_degree, hdeg2]; exact Finset.card_le_two)
    have hadj23 : H.Adj v₂ v₃ := (H.mem_neighborFinset v₂ v₃).mp (by simp [hNv₂])
    have hNv₃ : H.neighborFinset v₃ = {v₂, v₄} := by
      have hsub3 : ({v₂, v₄} : Finset V) ⊆ H.neighborFinset v₃ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        exacts [(H.mem_neighborFinset v₃ v₂).mpr hadj23.symm,
          (H.mem_neighborFinset v₃ v₄).mpr hadj43.symm]
      exact (Finset.eq_of_subset_of_card_le hsub3
        (by rw [H.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hv24])).symm
    let f : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
    have hf_inj : Function.Injective f := by
      intro i j hij; by_contra hne; revert hij hne
      fin_cases i <;> fin_cases j <;> intro hij hne
      all_goals first
        | exact hne rfl | exact hv01 hij | exact hv01 hij.symm
        | exact hv20 hij.symm | exact hv20 hij | exact hv30 hij.symm | exact hv30 hij
        | exact hv04 hij | exact hv04 hij.symm | exact hv12 hij | exact hv12 hij.symm
        | exact hv31 hij.symm | exact hv31 hij | exact hv14 hij | exact hv14 hij.symm
        | exact hv23 hij | exact hv23 hij.symm | exact hv24 hij | exact hv24 hij.symm
        | exact hv43 hij | exact hv43 hij.symm
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard5]⟩
    have hN_f : ∀ (i : Fin 5) (x : V), H.Adj (f i) x ↔ x = f (i - 1) ∨ x = f (i + 1) := by
      intro i x; rw [← H.mem_neighborFinset (f i) x]
      fin_cases i
      · change x ∈ H.neighborFinset v₀ ↔ x = v₄ ∨ x = v₁; rw [hNv₀]; simp [or_comm]
      · change x ∈ H.neighborFinset v₁ ↔ x = v₀ ∨ x = v₂; rw [hNv₁]; simp
      · change x ∈ H.neighborFinset v₂ ↔ x = v₁ ∨ x = v₃; rw [hNv₂]; simp
      · change x ∈ H.neighborFinset v₃ ↔ x = v₂ ∨ x = v₄; rw [hNv₃]; simp
      · change x ∈ H.neighborFinset v₄ ↔ x = v₃ ∨ x = v₀; rw [hNv₄]; simp [or_comm]
    let e : SimpleGraph.cycleGraph 5 ≃g H :=
      { Equiv.ofBijective f hf_bij with
        map_rel_iff' := by
          intro i j
          change H.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j
          rw [hN_f i (f j), hf_inj.eq_iff, hf_inj.eq_iff,
            ← (SimpleGraph.cycleGraph 5).mem_neighborFinset i j,
            SimpleGraph.cycleGraph_neighborFinset]
          simp }
    exact ⟨e.symm⟩

end FiveCycleCharacterization

/-! ### Turán's edge upper bound -/

section TuranBound

/-- Clearing-denominators form of Turán's theorem: every finite $K_{r + 1}$-free graph $G$ on $n$
vertices satisfies $2 r |E(G)| \le (r - 1) n^2$. -/
theorem mul_card_edgeFinset_le_of_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hG : G.CliqueFree (r + 1)) :
    2 * r * G.edgeFinset.card ≤ (r - 1) * Fintype.card V ^ 2 :=
  (Nat.mul_le_mul_left (2 * r) hG.card_edgeFinset_le).trans SimpleGraph.mul_turanNumber_le

/-- Turán's edge upper bound: for $r \ge 1$, every finite $K_{r + 1}$-free graph $G$ on $n$
vertices has at most $(1 - 1 / r)(n^2 / 2)$ edges. -/
theorem card_edgeFinset_le_of_cliqueFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hG : G.CliqueFree (r + 1)) :
    (G.edgeFinset.card : ℝ) ≤ (1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) := by
  have hnat := mul_card_edgeFinset_le_of_cliqueFree G hG
  have hreal :
      (2 : ℝ) * r * G.edgeFinset.card ≤ ((r - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hr, Nat.cast_one] at hreal
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hr_pos)
  calc (2 * (r : ℝ)) * (G.edgeFinset.card : ℝ)
      = 2 * r * G.edgeFinset.card := by ring
    _ ≤ ((r : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 := hreal
    _ = (2 * (r : ℝ)) * ((1 - 1 / (r : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2)) := by field_simp

end TuranBound

/-! ### Bridge lemmas for the non-orthogonality graph -/

section NonOrthGraphBridges

variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- If $S$ is $(k, 2)$-orthogonal with respect to a symmetric bilinear form $B$, then the
non-orthogonality graph `nonOrthGraph B S` is $K_k$-free. -/
theorem cliqueFree_nonOrthGraph_of_isKLOrthogonal {B : BilinForm F V} (hB : B.IsSymm)
    {S : Finset V} {k : ℕ} (hS : IsKLOrthogonal B k 2 (S : Set V)) :
    (nonOrthGraph B S).CliqueFree k := by
  classical
  intro K hK
  let T : Finset V := K.map (Function.Embedding.subtype _)
  have hTS : (T : Set V) ⊆ (S : Set V) := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨⟨w, hw⟩, -, rfl⟩; exact hw
  obtain ⟨U, hUT, hUcard, hUpair⟩ := (isKLOrthogonal_iff.mp hS).2 T hTS (by simp [T, hK.2])
  obtain ⟨u, w, huw, hUeq⟩ := Finset.card_eq_two.mp hUcard
  rcases Finset.mem_map.mp (hUT (show u ∈ U by simp [hUeq])) with ⟨x, hxK, rfl⟩
  rcases Finset.mem_map.mp (hUT (show w ∈ U by simp [hUeq])) with ⟨y, hyK, rfl⟩
  have hadj : (nonOrthGraph B S).Adj x y := hK.1 hxK hyK (Subtype.coe_ne_coe.mp huw)
  rw [nonOrthGraph_adj_iff hB] at hadj
  exact hadj.2 (hUpair (by rw [hUeq]; simp) (by rw [hUeq]; simp) huw)

/-- The complement of `nonOrthGraph B S` is $K_t$-free if and only if every pairwise orthogonal
subset $U \subseteq S$ has cardinality strictly less than $t$. -/
theorem cliqueFree_compl_nonOrthGraph_iff {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V}
    {t : ℕ} :
    (nonOrthGraph B S)ᶜ.CliqueFree t ↔
      ∀ U : Finset V, U ⊆ S → ((U : Set V).Pairwise fun x y ↦ B x y = 0) → U.card < t := by
  classical
  constructor
  · intro hcf U hUS hUpair
    by_contra! htU
    obtain ⟨W, hWU, hWcard⟩ := Finset.exists_subset_card_eq htU
    have hWS : W ⊆ S := hWU.trans hUS
    let K : Finset S := S.attach.filter fun x ↦ (x : V) ∈ W
    have hKmap : K.map (Function.Embedding.subtype _) = W := by
      ext v
      simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.subtype_apply, Subtype.exists]
      exact ⟨fun ⟨_, _, hvW, rfl⟩ ↦ hvW, fun hvW ↦ ⟨v, hWS hvW, hvW, rfl⟩⟩
    have hKcard : K.card = t := by
      rw [← Finset.card_map (Function.Embedding.subtype _), hKmap, hWcard]
    refine hcf K ⟨fun x hx y hy hxy ↦ ?_, hKcard⟩
    rw [SimpleGraph.compl_adj, nonOrthGraph_adj_iff hB]
    exact ⟨hxy, fun ⟨_, hBne⟩ ↦ hBne (hUpair (hWU (Finset.mem_filter.mp hx).2)
      (hWU (Finset.mem_filter.mp hy).2) (Subtype.coe_injective.ne hxy))⟩
  · intro h K hK
    let U : Finset V := K.map (Function.Embedding.subtype _)
    have hUS : U ⊆ S := fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨⟨w, hw⟩, -, rfl⟩; exact hw
    have hUpair : (U : Set V).Pairwise fun x y ↦ B x y = 0 := by
      intro u hu w hw huw
      rcases Finset.mem_map.mp hu with ⟨x, hxK, rfl⟩
      rcases Finset.mem_map.mp hw with ⟨y, hyK, rfl⟩
      have hxy : x ≠ y := Subtype.coe_ne_coe.mp huw
      have hadj := hK.1 hxK hyK hxy
      rw [SimpleGraph.compl_adj, nonOrthGraph_adj_iff hB] at hadj
      by_contra hBne; exact hadj.2 ⟨hxy, hBne⟩
    exact (lt_irrefl t) ((by simp [U, hK.2] : U.card = t) ▸ h U hUS hUpair)

/-- For a subset $S \subseteq V \setminus \{0\}$, the complement of `nonOrthGraph B S` is
$K_t$-free if and only if every orthogonal subset $U \subseteq S$ has cardinality strictly less
than $t$. -/
theorem cliqueFree_compl_nonOrthGraph_iff_isOrthogonalSet {B : BilinForm F V} (hB : B.IsSymm)
    {S : Finset V} (hne0 : ∀ v ∈ S, v ≠ 0) {t : ℕ} :
    (nonOrthGraph B S)ᶜ.CliqueFree t ↔
      ∀ U : Finset V, U ⊆ S → IsOrthogonalSet B (U : Set V) → U.card < t := by
  rw [cliqueFree_compl_nonOrthGraph_iff hB]
  exact ⟨fun h U hUS hU ↦ h U hUS (isOrthogonalSet_iff.mp hU).2,
    fun h U hUS hUpair ↦ h U hUS (isOrthogonalSet_iff.mpr ⟨fun v hv ↦ hne0 v (hUS hv), hUpair⟩)⟩

/-- Any finite $(k, 2)$-orthogonal subset $S$ with respect to a symmetric bilinear form $B$ in
which every orthogonal subset has size strictly less than $t$ satisfies $|S| < R(k, t)$. -/
theorem card_lt_cliqueRamsey_of_isKLOrthogonal {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V}
    {k t : ℕ} (hS : IsKLOrthogonal B k 2 (S : Set V))
    (ht : ∀ U : Finset V, U ⊆ S → IsOrthogonalSet B (U : Set V) → U.card < t) :
    S.card < SimpleGraph.cliqueRamsey k t := by
  have hne0 : ∀ v ∈ S, v ≠ 0 := (isKLOrthogonal_iff.mp hS).1
  have hcf1 := cliqueFree_nonOrthGraph_of_isKLOrthogonal hB hS
  have hcf2 := (cliqueFree_compl_nonOrthGraph_iff_isOrthogonalSet hB hne0).mpr ht
  simpa using card_lt_cliqueRamsey_of_cliqueFree hcf1 hcf2

end NonOrthGraphBridges

end Papers.arxiv_2101_09597
