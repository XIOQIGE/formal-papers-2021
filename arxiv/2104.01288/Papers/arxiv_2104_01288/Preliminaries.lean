module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.Hall.MasterMap
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Analysis.Polynomial.Order
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries on Matchings, Rayleigh Quotients, Monotonicity, and Equitable Partitions

This module formalizes the background theorems from Section 1 and Section 2 of Chang Liu and
Jianping Li, *Distance signless Laplacian spectral radius and perfect matching in graphs and
bipartite graphs* (`arXiv:2104.01288`), together with shared graph-theoretic and distance signless
Laplacian bridges used in the proofs of the two main theorems.

## Main declarations

- **Tutte's 1-factor theorem and odd-component reduction**: `oddComponentCount`,
  `oddComponentCount_def`, `oddComponentCount_eq_card_filter`, `sum_ncard_supp_deleteVerts`,
  `even_oddComponentCount_add_card_iff`, `tutte_one_factor`, `exists_tutte_violator_all_odd`,
  `exists_tutte_violator_all_odd_of_connected`, `exists_sorted_odd_components`.
- **Hall's marriage theorem and balanced bipartite bridges**: `neighborsOf`, `neighborsOf_def`,
  `mem_neighborsOf`, `neighborsOf_eq_neighborsIn`, `iUnion_neighborSet_eq_coe_neighborsIn`,
  `hall_matching_covers_neighborsIn`, `hall_matching_covers`, `hall_perfectMatching_of_balanced`,
  `exists_hall_violator_of_connected_balanced`.
- **Rayleigh quotient characterization**: `rayleighQuotient`, `rayleighQuotient_def`,
  `rayleighQuotient_le_maxEigenvalue`, `isGreatest_rayleighQuotient_maxEigenvalue`,
  `maxEigenvalue_eq_sSup_rayleighQuotient`,
  `realSpectralRadius_eq_sSup_rayleighQuotient_of_nonneg`,
  `le_distSignlessLapSpectralRadius_of_rayleigh`.
- **Nonnegative matrix monotonicity and distance signless Laplacian monotonicity**:
  `realSpectralRadius_mono_of_nonneg`, `realSpectralRadius_mono_of_le`,
  `maxEigenvalue_mono_of_nonneg_of_isSymm`, `distSignlessLapMatrix_le_of_le`,
  `distSignlessLapSpectralRadius_anti`, `distSignlessLapSpectralRadius_strictAnti`.
- **Quotient matrices, equitable partitions, polynomial bounds, and twin symmetry**:
  `quotientMatrix`, `quotientMatrix_def`, `quotientMatrix_apply`, `IsPartition`,
  `isPartition_def`, `isPartition_iff`, `IsEquitableBlockPartition`,
  `isEquitableBlockPartition_def`, `isEquitableBlockPartition_iff`,
  `IsPartition.isEquitablePartition_quotientMatrix`, `equitable_realSpectralRadius_eq`,
  `quotientMatrix_realSpectralRadius_eq`, `equitable_isGreatest_isRoot_charpoly`,
  `exists_root_gt_of_monic_eval_lt_zero`, `lt_of_eval_lt_zero_of_isGreatest_isRoot`,
  `lt_realSpectralRadius_of_eval_charpoly_lt_zero`,
  `lt_distSignlessLapSpectralRadius_of_det_smul_one_sub_lt_zero`,
  `lt_distSignlessLapSpectralRadius_of_eval_charpoly_lt_zero`,
  `distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot`, `AreTwins`, `areTwins_def`,
  `areTwins_iff`, `swapIsoOfTwin`, `Connected.distSignlessLapPerronVec_eq_of_twins`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (``): `oddComponentCount`, `tutte_one_factor`,
  `exists_tutte_violator_all_odd`, `exists_tutte_violator_all_odd_of_connected`,
  `exists_sorted_odd_components`.
- Section 1 (``): `neighborsOf`, `neighborsOf_eq_neighborsIn`,
  `hall_matching_covers`, `hall_perfectMatching_of_balanced`,
  `exists_hall_violator_of_connected_balanced`.
- Section 2 (``): `rayleighQuotient`, `isGreatest_rayleighQuotient_maxEigenvalue`,
  `maxEigenvalue_eq_sSup_rayleighQuotient`,
  `realSpectralRadius_eq_sSup_rayleighQuotient_of_nonneg`.
- Section 2 (``): `realSpectralRadius_mono_of_nonneg`,
  `realSpectralRadius_mono_of_le`, `maxEigenvalue_mono_of_nonneg_of_isSymm`,
  `distSignlessLapSpectralRadius_anti`, `distSignlessLapSpectralRadius_strictAnti`.
- Section 2 (``, ``): `quotientMatrix`, `IsPartition`,
  `IsEquitableBlockPartition`, `IsPartition.isEquitablePartition_quotientMatrix`,
  `equitable_realSpectralRadius_eq`, `quotientMatrix_realSpectralRadius_eq`,
  `equitable_isGreatest_isRoot_charpoly`,
  `lt_distSignlessLapSpectralRadius_of_det_smul_one_sub_lt_zero`,
  `distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2104_01288

/-! ### 1. Tutte's 1-Factor Theorem and Odd-Component Reduction -/

section Tutte

open SimpleGraph

variable {V : Type*}

/-- Number of odd connected components `o(G - S)` obtained by deleting vertex set `S` from `G`. -/
noncomputable def oddComponentCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard

/-- Definitional unfolding of `oddComponentCount`. -/
theorem oddComponentCount_def (G : SimpleGraph V) (S : Finset V) :
    oddComponentCount G S =
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard :=
  rfl

/-- `Finset.card` characterization of `oddComponentCount` when `ConnectedComponent` has a `Fintype`
instance. -/
theorem oddComponentCount_eq_card_filter (G : SimpleGraph V) (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent]
    [DecidablePred fun c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent ↦
      Odd c.supp.ncard] :
    oddComponentCount G S = (Finset.univ.filter fun
      c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent ↦
        Odd c.supp.ncard).card := by
  rw [oddComponentCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- Partition identity for deleting `S : Finset V`:
`|S| + ∑ c, |V(c)| = |V|` where `c` ranges over connected components of `G - S`. -/
theorem sum_ncard_supp_deleteVerts [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent] :
    S.card + ∑ c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
      c.supp.ncard = Fintype.card V := by
  classical
  let Gsub := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  rw [SimpleGraph.sum_connectedComponent_ncard_supp Gsub.coe, Nat.card_eq_fintype_card]
  have hverts : Gsub.verts = ((Sᶜ : Finset V) : Set V) := by
    ext v
    simp [Gsub]
  have hcard : Fintype.card Gsub.verts = (Sᶜ : Finset V).card := by
    rw [hverts, Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [hcard, Finset.card_compl]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- Parity identity for Tutte's theorem: `o(G - S) + |S|` is even if and only if `|V|` is even. -/
theorem even_oddComponentCount_add_card_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Even (oddComponentCount G S + S.card) ↔ Even (Fintype.card V) := by
  classical
  let Gsub := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  have hodd : Odd (oddComponentCount G S) ↔ Odd (Nat.card Gsub.verts) := by
    simpa only [oddComponentCount_def] using SimpleGraph.odd_ncard_oddComponents Gsub.coe
  have hparity_verts : Even (Nat.card Gsub.verts) ↔ Even (oddComponentCount G S) := by
    rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hodd]
  have hsum : S.card + Nat.card Gsub.verts = Fintype.card V := by
    have hs := sum_ncard_supp_deleteVerts G S
    rwa [SimpleGraph.sum_connectedComponent_ncard_supp Gsub.coe] at hs
  rw [← hsum, Nat.even_add, Nat.even_add, ← hparity_verts]
  tauto

/-- **Tutte's 1-factor theorem**: a finite graph `G` has a perfect matching if and only if
`o(G - S) ≤ |S|` for every `S : Finset V`. -/
theorem tutte_one_factor [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S : Finset V, oddComponentCount G S ≤ S.card := by
  rw [SimpleGraph.tutte]
  constructor
  · intro h S
    have hnot := h (S : Set V)
    simp only [SimpleGraph.IsTutteViolator, Set.ncard_coe_finset, not_lt] at hnot
    exact hnot
  · intro h u
    classical
    let S : Finset V := (Set.toFinite u).toFinset
    have hS : (S : Set V) = u := Set.Finite.coe_toFinset _
    have hnot : oddComponentCount G S ≤ S.card := h S
    rw [oddComponentCount_def, ← Set.ncard_coe_finset, hS] at hnot
    simpa [SimpleGraph.IsTutteViolator] using hnot

private lemma reachable_lift_deleteVerts [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {v : V} {a b : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts}
    (p : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Walk a b)
    (hp : ∀ z ∈ p.support, z.1 ≠ v)
    (ha : a.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).verts)
    (hb : b.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).verts) :
    ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).coe.Reachable
      ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a m b hadj q ih =>
      have hm_ne : m.1 ≠ v :=
        hp m (List.mem_cons_of_mem a q.start_mem_support)
      have hm : m.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).verts := by
        have hmS : m.1 ∉ (S : Set V) := m.2.2
        exact ⟨trivial, by simp [hm_ne, hmS]⟩
      have hadj' : ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).coe.Adj
          ⟨a.1, ha⟩ ⟨m.1, hm⟩ := by
        change ((⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)).Adj a.1 m.1
        rw [Subgraph.deleteVerts_adj]
        exact ⟨ha.1, ha.2, hm.1, hm.2, SimpleGraph.Subgraph.coe_adj_sub _ _ _ hadj⟩
      exact hadj'.reachable.trans
        (ih (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) hm hb)

private lemma oddComponentCount_add_one_le_insert [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent)
    (hc : Even c.supp.ncard) {v : V}
    (hv : ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, ⟨v, h⟩ ∈ c.supp) :
    oddComponentCount G S + 1 ≤ oddComponentCount G (insert v S) := by
  classical
  cases nonempty_fintype V
  let Gsub := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  let Gsub' := (⊤ : G.Subgraph).deleteVerts ((insert v S : Finset V) : Set V)
  let H := Gsub.coe
  let H' := Gsub'.coe
  obtain ⟨hv_mem, hv_supp⟩ := hv
  have hle : Gsub' ≤ Gsub :=
    Subgraph.deleteVerts_anti (Finset.coe_subset.mpr (Finset.subset_insert v S))
  let ι : H' →g H := Subgraph.inclusion hle
  let φ : H'.ConnectedComponent → H.ConnectedComponent := ConnectedComponent.map ι
  have hφ_supp : ∀ (c' : H'.ConnectedComponent) (x : Gsub'.verts),
      x ∈ c'.supp → ι x ∈ (φ c').supp := fun c' x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    dsimp only [φ]
    rw [← hx, ConnectedComponent.map_mk]
  have hLift : ∀ c₀ ∈ H.oddComponents, ∃ c₀' : H'.ConnectedComponent,
      φ c₀' = c₀ ∧ c₀' ∈ H'.oddComponents := by
    intro c₀ hc₀
    have hc₀_ne : c₀ ≠ c := fun heq ↦ by
      rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq] at hc₀
      exact (Nat.not_odd_iff_even.mpr (heq ▸ hc)) hc₀
    have hv_notMem : (⟨v, hv_mem⟩ : Gsub.verts) ∉ c₀.supp := fun hmem ↦
      hc₀_ne (ConnectedComponent.eq_of_common_vertex hmem hv_supp)
    obtain ⟨w₀, hw₀⟩ := c₀.nonempty_supp
    have hw₀_ne : w₀.1 ≠ v := fun heq ↦ hv_notMem <| by
      have : (⟨v, hv_mem⟩ : Gsub.verts) = w₀ := Subtype.ext heq.symm
      rwa [this]
    have hw₀' : w₀.1 ∈ Gsub'.verts := ⟨trivial, by simp [hw₀_ne, w₀.2.2]⟩
    let c₀' := H'.connectedComponentMk ⟨w₀.1, hw₀'⟩
    have hφc₀ : φ c₀' = c₀ := by
      dsimp only [φ, c₀']
      rw [ConnectedComponent.map_mk]
      have hιeq : ι ⟨w₀.1, hw₀'⟩ = w₀ := Subtype.ext rfl
      rw [hιeq]
      exact (ConnectedComponent.mem_supp_iff c₀ w₀).mp hw₀
    have himg : Subtype.val '' c₀'.supp = Subtype.val '' c₀.supp := by
      ext u
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u', hu', rfl⟩
        exact ⟨ι u', hφc₀ ▸ hφ_supp c₀' u' hu', rfl⟩
      · rintro ⟨u₀, hu₀, rfl⟩
        have hu₀_ne : u₀.1 ≠ v := fun heq ↦ hv_notMem <| by
          have : (⟨v, hv_mem⟩ : Gsub.verts) = u₀ := Subtype.ext heq.symm
          rwa [this]
        have hu₀' : u₀.1 ∈ Gsub'.verts := ⟨trivial, by simp [hu₀_ne, u₀.2.2]⟩
        refine ⟨⟨u₀.1, hu₀'⟩, ?_, rfl⟩
        have hreach : H.Reachable w₀ u₀ := c₀.reachable_of_mem_supp hw₀ hu₀
        obtain ⟨p⟩ := hreach
        have hp_ne : ∀ z ∈ p.support, z.1 ≠ v := fun z hz heq ↦ by
          have hz_reach : H.Reachable w₀ z :=
            Walk.reachable_of_mem_support p.start_mem_support hz
          have hz_supp : z ∈ c₀.supp := by
            rw [ConnectedComponent.mem_supp_iff] at hw₀ ⊢
            rw [← hw₀]
            exact (ConnectedComponent.sound hz_reach).symm
          have hzeq : z = ⟨v, hv_mem⟩ := Subtype.ext heq
          exact hv_notMem (hzeq ▸ hz_supp)
        have hreach' := reachable_lift_deleteVerts p hp_ne hw₀' hu₀'
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound hreach').symm
    have hcard_eq : c₀'.supp.ncard = c₀.supp.ncard := by
      rw [← Set.ncard_image_of_injective c₀'.supp Subtype.val_injective, himg,
        Set.ncard_image_of_injective c₀.supp Subtype.val_injective]
    refine ⟨c₀', hφc₀, ?_⟩
    rw [SimpleGraph.oddComponents, Set.mem_ofPred_eq, hcard_eq]
    exact hc₀
  have hT_card : Odd ((Subtype.val '' c.supp \ {v} : Set V)).ncard := by
    have hv_img : v ∈ Subtype.val '' c.supp := ⟨⟨v, hv_mem⟩, hv_supp, rfl⟩
    have hc_img : (Subtype.val '' c.supp).ncard = c.supp.ncard :=
      Set.ncard_image_of_injective c.supp Subtype.val_injective
    have hpos : 1 ≤ c.supp.ncard := by
      rw [← hc_img, Nat.succ_le_iff, Set.ncard_pos (Set.toFinite _)]
      exact ⟨v, hv_img⟩
    rw [Set.ncard_sdiff (by simpa using hv_img), Set.ncard_singleton, hc_img]
    rcases hc with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    omega
  let S_fib : Finset H'.ConnectedComponent := Finset.univ.filter fun c' ↦ φ c' = c
  have hT_eq_fib : (Subtype.val '' c.supp \ {v} : Set V) =
      ⋃ c' ∈ (S_fib : Set H'.ConnectedComponent), Subtype.val '' c'.supp := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, S_fib]
    constructor
    · rintro ⟨⟨u₀, hu₀, rfl⟩, huv⟩
      have hu₀' : u₀.1 ∈ Gsub'.verts := ⟨trivial, by simp [huv, u₀.2.2]⟩
      refine ⟨H'.connectedComponentMk ⟨u₀.1, hu₀'⟩, ?_, ⟨u₀.1, hu₀'⟩, rfl, rfl⟩
      rw [show φ (H'.connectedComponentMk ⟨u₀.1, hu₀'⟩) = H.connectedComponentMk u₀ from by
        change H.connectedComponentMk (ι ⟨u₀.1, hu₀'⟩) = H.connectedComponentMk u₀
        congr 1]
      exact (ConnectedComponent.mem_supp_iff c u₀).mp hu₀
    · rintro ⟨c', hφc', u', hu', rfl⟩
      refine ⟨⟨ι u', hφc' ▸ hφ_supp c' u' hu', rfl⟩, ?_⟩
      intro heq
      have hu'_mem := u'.2.2
      simp [heq] at hu'_mem
  have hsum_odd : Odd (∑ c' ∈ S_fib, c'.supp.ncard) := by
    have hcard_sum :
        (Subtype.val '' c.supp \ {v} : Set V).ncard = ∑ c' ∈ S_fib, c'.supp.ncard := by
      have hdisj : (S_fib : Set H'.ConnectedComponent).PairwiseDisjoint
          (fun c' ↦ Subtype.val '' c'.supp) := by
        intro a _ b _ hab
        exact Set.disjoint_image_of_injective Subtype.val_injective
          (SimpleGraph.pairwise_disjoint_supp_connectedComponent H' hab)
      have hnc : (⋃ c' ∈ (S_fib : Set H'.ConnectedComponent), Subtype.val '' c'.supp).ncard =
          ∑ c' ∈ S_fib, (Subtype.val '' c'.supp).ncard := by
        have hbi : Finset.biUnion S_fib (fun c' ↦ (Subtype.val '' c'.supp).toFinset) =
            (⋃ c' ∈ (S_fib : Set H'.ConnectedComponent), Subtype.val '' c'.supp).toFinset := by
          ext u
          simp [Set.mem_iUnion]
        have hcoe : (⋃ c' ∈ (S_fib : Set H'.ConnectedComponent), Subtype.val '' c'.supp) =
            ((⋃ c' ∈ (S_fib : Set H'.ConnectedComponent), Subtype.val '' c'.supp).toFinset :
              Set V) :=
          (Set.coe_toFinset _).symm
        conv_lhs => rw [hcoe]
        rw [Set.ncard_coe_finset, ← hbi,
          Finset.card_biUnion (fun a ha b hb hab ↦ Set.disjoint_toFinset.mpr (hdisj ha hb hab))]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [hT_eq_fib, hnc]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      exact Set.ncard_image_of_injective c'.supp Subtype.val_injective
    rwa [← hcard_sum]
  have hex_extra : ∃ c_ex : H'.ConnectedComponent, φ c_ex = c ∧ c_ex ∈ H'.oddComponents := by
    by_contra hnone
    push Not at hnone
    have heven_all : ∀ c' ∈ S_fib, Even c'.supp.ncard := fun c' hc' ↦ by
      rw [← Nat.not_odd_iff_even]
      exact hnone c' (Finset.mem_filter.mp hc').2
    have hsum_even : Even (∑ c' ∈ S_fib, c'.supp.ncard) :=
      Finset.sum_induction (fun c' : H'.ConnectedComponent ↦ c'.supp.ncard) (fun x ↦ Even x)
        (fun _ _ ha hb ↦ ha.add hb) Even.zero (fun c' hc' ↦ heven_all c' hc')
    exact (Nat.not_odd_iff_even.mpr hsum_even) hsum_odd
  obtain ⟨c_ex, hc_ex_φ, hc_ex_odd⟩ := hex_extra
  let F := Finset.univ.filter fun c₀ : H.ConnectedComponent ↦ c₀ ∈ H.oddComponents
  let F' := Finset.univ.filter fun c' : H'.ConnectedComponent ↦ c' ∈ H'.oddComponents
  choose g hgφ hgodd using fun (c₀ : H.ConnectedComponent) (hc₀ : c₀ ∈ F) ↦
    hLift c₀ (Finset.mem_filter.mp hc₀).2
  let emb : F ↪ F' :=
    { toFun := fun ⟨c₀, hc₀⟩ ↦ ⟨g c₀ hc₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgodd c₀ hc₀⟩⟩
      inj' := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
        have h1 : g a ha = g b hb := congrArg Subtype.val hab
        have h2 := congrArg φ h1
        rw [hgφ a ha, hgφ b hb] at h2
        exact Subtype.ext h2 }
  let c_ex_sub : F' := ⟨c_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ex_odd⟩⟩
  have hc_ex_notMem : c_ex_sub ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
    rintro ⟨a, ha, hab⟩
    have h1 : g a ha = c_ex := congrArg Subtype.val hab
    have h2 : a = c := by rw [← hgφ a ha, h1, hc_ex_φ]
    have ha_odd : a ∈ H.oddComponents := (Finset.mem_filter.mp ha).2
    rw [h2, SimpleGraph.oddComponents, Set.mem_ofPred_eq] at ha_odd
    exact (Nat.not_odd_iff_even.mpr hc) ha_odd
  have hle_card : (insert c_ex_sub (Finset.univ.map emb)).card ≤ Fintype.card F' :=
    Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hc_ex_notMem, Finset.card_map, Finset.card_univ] at hle_card
  have hF_set : H.oddComponents = (F : Set H.ConnectedComponent) := by
    ext x
    simp [F]
  have hF'_set : H'.oddComponents = (F' : Set H'.ConnectedComponent) := by
    ext x
    simp [F']
  have hF : oddComponentCount G S = Fintype.card F := by
    rw [oddComponentCount_def]
    change H.oddComponents.ncard = Fintype.card F
    rw [hF_set, Set.ncard_coe_finset, Fintype.card_coe]
  have hF' : oddComponentCount G (insert v S) = Fintype.card F' := by
    rw [oddComponentCount_def]
    change H'.oddComponents.ncard = Fintype.card F'
    rw [hF'_set, Set.ncard_coe_finset, Fintype.card_coe]
  rw [hF, hF']
  omega

/-- **Even-order Tutte reduction**: if a finite graph `G` on an even number of vertices has no
perfect matching, then there exists `S : Finset V` such that every connected component of `G - S`
has odd order and `|S| + 2 ≤ o(G - S)`. -/
theorem exists_tutte_violator_all_odd [Fintype V] {G : SimpleGraph V}
    (hno : ∀ M : G.Subgraph, ¬ M.IsPerfectMatching) (heven : Even (Fintype.card V)) :
    ∃ S : Finset V,
      S.card + 2 ≤ oddComponentCount G S ∧
      ∀ c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
        Odd c.supp.ncard := by
  classical
  have hnot_tutte : ¬ ∀ S : Finset V, oddComponentCount G S ≤ S.card := by
    rw [← tutte_one_factor]
    push Not
    exact hno
  push Not at hnot_tutte
  obtain ⟨S₀, hS₀⟩ := hnot_tutte
  let weight : Finset V → ℤ := fun S ↦
    ((Fintype.card V : ℤ) + 1) * ((oddComponentCount G S : ℤ) - (S.card : ℤ)) + (S.card : ℤ)
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) weight
    Finset.univ_nonempty
  have hS₀_ge : (Fintype.card V : ℤ) + 1 ≤ weight S₀ := by
    have hdiff : (1 : ℤ) ≤ (oddComponentCount G S₀ : ℤ) - (S₀.card : ℤ) := by omega
    have hmul : (Fintype.card V : ℤ) + 1 ≤
        ((Fintype.card V : ℤ) + 1) * ((oddComponentCount G S₀ : ℤ) - (S₀.card : ℤ)) := by
      nlinarith
    have hs0_nn : (0 : ℤ) ≤ (S₀.card : ℤ) := Int.natCast_nonneg _
    linarith
  have hS_ge : (Fintype.card V : ℤ) + 1 ≤ weight S := hS₀_ge.trans (hSmax S₀ (Finset.mem_univ _))
  have hS_lt : S.card < oddComponentCount G S := by
    by_contra hle
    have hdiff : ((oddComponentCount G S : ℤ) - (S.card : ℤ)) ≤ 0 := by omega
    have hmul :
        ((Fintype.card V : ℤ) + 1) * ((oddComponentCount G S : ℤ) - (S.card : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff
    have hsc : (S.card : ℤ) ≤ (Fintype.card V : ℤ) := Int.ofNat_le.mpr (Finset.card_le_univ S)
    linarith
  have hparity : Even (oddComponentCount G S + S.card) :=
    (even_oddComponentCount_add_card_iff G S).mpr heven
  have hdiff2 : S.card + 2 ≤ oddComponentCount G S := by
    rcases hparity with ⟨k, hk⟩
    omega
  have hall_odd : ∀ c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
      Odd c.supp.ncard := by
    intro c
    by_contra hnot_odd
    have hc_even : Even c.supp.ncard := Nat.not_odd_iff_even.mp hnot_odd
    obtain ⟨⟨v, hv⟩, hvc⟩ := c.nonempty_supp
    have hvS : v ∉ S := hv.2
    have hcard_ins : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
    have hodd_ins : oddComponentCount G S + 1 ≤ oddComponentCount G (insert v S) :=
      oddComponentCount_add_one_le_insert G S c hc_even ⟨hv, hvc⟩
    have hweight_lt : weight S < weight (insert v S) := by
      dsimp only [weight]
      have hdiff_le : (oddComponentCount G S : ℤ) - (S.card : ℤ) ≤
          (oddComponentCount G (insert v S) : ℤ) - ((insert v S).card : ℤ) := by omega
      have hmul : ((Fintype.card V : ℤ) + 1) * ((oddComponentCount G S : ℤ) - (S.card : ℤ)) ≤
          ((Fintype.card V : ℤ) + 1) *
            ((oddComponentCount G (insert v S) : ℤ) - ((insert v S).card : ℤ)) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      have hsc_lt : (S.card : ℤ) < ((insert v S).card : ℤ) := by omega
      linarith
    exact (hSmax (insert v S) (Finset.mem_univ _)).not_gt hweight_lt
  exact ⟨S, hdiff2, hall_odd⟩

/-- For a connected finite graph of even order with no perfect matching, the Tutte violator `S`
with all components odd satisfies `1 ≤ |S|` and `|S| + 2 ≤ o(G - S)`. -/
theorem exists_tutte_violator_all_odd_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hno : ∀ M : G.Subgraph, ¬ M.IsPerfectMatching)
    (heven : Even (Fintype.card V)) :
    ∃ S : Finset V,
      1 ≤ S.card ∧
      S.card + 2 ≤ oddComponentCount G S ∧
      ∀ c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
        Odd c.supp.ncard := by
  classical
  obtain ⟨S, hdiff2, hall_odd⟩ := exists_tutte_violator_all_odd hno heven
  refine ⟨S, ?_, hdiff2, hall_odd⟩
  by_contra h0
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hS0
  have hdel_eq : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)) = ⊤ := by simp
  have hiso : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).coe ≃g G := by
    rw [hdel_eq]
    exact Subgraph.topIso
  have hconn' : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).coe.Connected :=
    hiso.connected_iff.mpr hconn
  obtain ⟨c₀⟩ := SimpleGraph.nonempty_connectedComponent_iff.mpr hconn'.nonempty
  have hc₀_odd := hall_odd c₀
  have hc₀_univ : c₀.supp = Set.univ := by
    ext x
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    have hreach : ((⊤ : G.Subgraph).deleteVerts ((∅ : Finset V) : Set V)).coe.Reachable x c₀.out :=
      hconn' x c₀.out
    exact (ConnectedComponent.sound hreach).trans c₀.out_eq
  have hc₀_sum : c₀.supp.ncard = Fintype.card V := by
    rw [hc₀_univ, Set.ncard_univ, Nat.card_congr hiso.toEquiv, Nat.card_eq_fintype_card]
  exact (Nat.not_odd_iff_even.mpr heven) (hc₀_sum ▸ hc₀_odd)

/-- Sorted enumeration of all odd components of `G - S` in nonincreasing order of cardinality. -/
theorem exists_sorted_odd_components [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hall_odd : ∀ c : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
      Odd c.supp.ncard) :
    ∃ (c : Fin (oddComponentCount G S) ≃
        ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent),
      Antitone (fun i ↦ (c i).supp.ncard) ∧
      (∀ i, Odd (c i).supp.ncard) ∧
      S.card + ∑ i : Fin (oddComponentCount G S), (c i).supp.ncard = Fintype.card V := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  have hq : Fintype.card H.ConnectedComponent = oddComponentCount G S := by
    rw [oddComponentCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun c : H.ConnectedComponent ↦ Odd c.supp.ncard) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall_odd c
    rw [hfilt, Finset.card_univ]
  let e₀ : Fin (oddComponentCount G S) ≃ H.ConnectedComponent :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hq])).symm
  let f : Fin (oddComponentCount G S) → ℕ := fun i ↦ (e₀ i).supp.ncard
  let σ : Equiv.Perm (Fin (oddComponentCount G S)) := Tuple.sortDesc f
  let c : Fin (oddComponentCount G S) ≃ H.ConnectedComponent := σ.trans e₀
  refine ⟨c, Tuple.antitone_sortDesc f, fun i ↦ hall_odd (c i), ?_⟩
  have hsum_eq : ∑ i : Fin (oddComponentCount G S), (c i).supp.ncard =
      ∑ comp : H.ConnectedComponent, comp.supp.ncard :=
    Fintype.sum_equiv c _ _ fun _ ↦ rfl
  rw [hsum_eq]
  exact sum_ncard_supp_deleteVerts G S

end Tutte

/-! ### 2. Hall's Marriage Theorem and Balanced Bipartite Bridges -/

section Hall

open SimpleGraph

variable {V : Type*}

/-- The finite neighborhood `N(S)` of `S : Finset V` in a finite simple graph `G`. -/
noncomputable def neighborsOf [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  G.neighborsIn Finset.univ S

/-- Definitional characterization of `neighborsOf` via `Finset.biUnion` of `neighborFinset`. -/
theorem neighborsOf_def [Fintype V] (G : SimpleGraph V) (S : Finset V) [DecidableEq V]
    [DecidableRel G.Adj] :
    neighborsOf G S = S.biUnion (fun x ↦ G.neighborFinset x) := by
  ext y
  simp [neighborsOf, SimpleGraph.mem_neighborsIn, SimpleGraph.mem_neighborFinset]

/-- Membership characterization of `neighborsOf`. -/
@[simp, grind =]
theorem mem_neighborsOf [Fintype V] {G : SimpleGraph V} {S : Finset V} {y : V} :
    y ∈ neighborsOf G S ↔ ∃ x ∈ S, G.Adj x y := by
  simp [neighborsOf, SimpleGraph.mem_neighborsIn]

/-- In a bipartite graph `(X, Y)`, the neighborhood `N(S)` of `S ⊆ X` equals `G.neighborsIn Y S`. -/
theorem neighborsOf_eq_neighborsIn [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) {S : Finset V} (hSX : S ⊆ X) :
    neighborsOf G S = G.neighborsIn Y S := by
  ext y
  simp only [mem_neighborsOf, SimpleGraph.mem_neighborsIn]
  exact ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨hG.mem_of_mem_adj (hSX hxS) hxy, x, hxS, hxy⟩,
    fun ⟨_, x, hxS, hxy⟩ ↦ ⟨x, hxS, hxy⟩⟩

/-- Set-union neighbor characterization for `S ⊆ X` in a bipartite graph `(X, Y)`. -/
theorem iUnion_neighborSet_eq_coe_neighborsIn {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) {S : Finset V} (hSX : S ⊆ X) :
    (⋃ x ∈ (S : Set V), G.neighborSet x) = (G.neighborsIn Y S : Set V) := by
  ext y
  simp only [Set.mem_iUnion, SimpleGraph.mem_neighborSet, Finset.mem_coe,
    SimpleGraph.mem_neighborsIn]
  exact ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨hG.mem_of_mem_adj (hSX hxS) hxy, x, hxS, hxy⟩,
    fun ⟨_, x, hxS, hxy⟩ ↦ ⟨x, hxS, hxy⟩⟩

/-- **Hall's marriage theorem**: a bipartite graph `G = (X, Y)` has a matching covering every vertex
in `X` if and only if `|S| ≤ |G.neighborsIn Y S|` for every subset `S ⊆ X`. -/
theorem hall_matching_covers_neighborsIn [Finite V] {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    (∃ M : G.Subgraph, (X : Set V) ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ S ⊆ X, S.card ≤ (G.neighborsIn Y S).card := by
  classical
  cases nonempty_fintype V
  constructor
  · rintro ⟨M, hXM, hM⟩ S hSX
    have hex : ∀ x : S, ∃ y, M.Adj x.1 y := fun x ↦ by
      obtain ⟨y, hy, -⟩ := hM (hXM (hSX x.2))
      exact ⟨y, hy⟩
    let f : S → G.neighborsIn Y S := fun x ↦
      ⟨(hex x).choose, SimpleGraph.mem_neighborsIn.mpr
        ⟨hG.mem_of_mem_adj (hSX x.2) (M.adj_sub (hex x).choose_spec), x.1, x.2,
          M.adj_sub (hex x).choose_spec⟩⟩
    have hf_inj : Function.Injective f := fun x₁ x₂ heq ↦ by
      have hval : (hex x₁).choose = (hex x₂).choose := congrArg Subtype.val heq
      have hadj₁ : M.Adj x₁.1 (hex x₁).choose := (hex x₁).choose_spec
      have hadj₂ : M.Adj x₂.1 (hex x₁).choose := hval ▸ (hex x₂).choose_spec
      exact Subtype.ext (hM.eq_of_adj_right hadj₁ hadj₂)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  · intro hhall
    refine SimpleGraph.exists_isMatching_of_forall_ncard_le hG fun s hsX ↦ ?_
    let S : Finset V := (Set.toFinite s).toFinset
    have hSX : S ⊆ X := by
      intro x hx
      exact hsX (Set.Finite.mem_toFinset _ |>.mp hx)
    have hsS : s = (S : Set V) := (Set.Finite.coe_toFinset _).symm
    rw [hsS, iUnion_neighborSet_eq_coe_neighborsIn hG hSX, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    exact hhall S hSX

/-- **Hall's marriage theorem** in terms of `neighborsOf`. -/
theorem hall_matching_covers [Fintype V] {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    (∃ M : G.Subgraph, (X : Set V) ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ S ⊆ X, S.card ≤ (neighborsOf G S).card := by
  rw [hall_matching_covers_neighborsIn hG]
  exact ⟨fun h S hSX ↦ by rw [neighborsOf_eq_neighborsIn hG hSX]; exact h S hSX,
    fun h S hSX ↦ by rw [← neighborsOf_eq_neighborsIn hG hSX]; exact h S hSX⟩

/-- **Balanced bipartite Hall theorem**: for a balanced bipartite graph `G = (X, Y)` covering `V`
with `|X| = |Y|`, `G` has a perfect matching if and only if `|S| ≤ |G.neighborsIn Y S|` for every
`S ⊆ X`. -/
theorem hall_perfectMatching_of_balanced [Finite V] {G : SimpleGraph V} {X Y : Finset V}
    (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hXY : (X : Set V) ∪ (Y : Set V) = Set.univ) (hbal : X.card = Y.card) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S ⊆ X, S.card ≤ (G.neighborsIn Y S).card := by
  rw [← hall_matching_covers_neighborsIn hG]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun v _ ↦ hM.2 v, hM.1⟩
  · rintro ⟨M, hXM, hM⟩
    refine ⟨M, hM, fun v ↦ ?_⟩
    have hvXY : v ∈ X ∨ v ∈ Y := by
      have hv : v ∈ (X : Set V) ∪ (Y : Set V) := hXY.symm ▸ Set.mem_univ v
      simpa using hv
    rcases hvXY with hvX | hvY
    · exact hXM hvX
    · have hex : ∀ x : X, ∃ y, M.Adj x.1 y := fun x ↦ by
        obtain ⟨y, hy, -⟩ := hM (hXM x.2)
        exact ⟨y, hy⟩
      let f : X → Y := fun x ↦
        ⟨(hex x).choose, hG.mem_of_mem_adj x.2 (M.adj_sub (hex x).choose_spec)⟩
      have hf_inj : Function.Injective f := fun x₁ x₂ heq ↦ by
        have hval : (hex x₁).choose = (hex x₂).choose := congrArg Subtype.val heq
        exact Subtype.ext (hM.eq_of_adj_right (hex x₁).choose_spec (hval ▸ (hex x₂).choose_spec))
      have hf_surj : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simpa using hbal⟩ |>.2
      obtain ⟨x, hx⟩ := hf_surj ⟨v, hvY⟩
      have hadj : M.Adj x.1 v := by
        have hval : (hex x).choose = v := congrArg Subtype.val hx
        exact hval ▸ (hex x).choose_spec
      exact hadj.snd_mem

/-- For a connected balanced bipartite graph `G = (X, Y)` without a perfect matching, there exists
a Hall violator `S ⊆ X` satisfying `1 ≤ |N(S)| < |S| ≤ |X| - 1`. -/
theorem exists_hall_violator_of_connected_balanced [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {X Y : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hXY : (X : Set V) ∪ (Y : Set V) = Set.univ) (hbal : X.card = Y.card)
    (hno : ∀ M : G.Subgraph, ¬ M.IsPerfectMatching) :
    ∃ S ⊆ X,
      1 ≤ (G.neighborsIn Y S).card ∧
      (G.neighborsIn Y S).card < S.card ∧
      S.card ≤ X.card - 1 := by
  have hnot : ¬ ∀ S ⊆ X, S.card ≤ (G.neighborsIn Y S).card := by
    rw [← hall_perfectMatching_of_balanced hG hXY hbal]
    push Not
    exact hno
  push Not at hnot
  obtain ⟨S, hSX, hlt⟩ := hnot
  have hSne : S.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlt)
  have hXne : X.Nonempty := hSne.mono hSX
  have hYne : Y.Nonempty := Finset.card_pos.mp (hbal ▸ hXne.card_pos)
  have hnt : Nontrivial V := by
    obtain ⟨x, hx⟩ := hXne
    obtain ⟨y, hy⟩ := hYne
    refine ⟨⟨x, y, fun heq ↦ ?_⟩⟩
    exact Set.disjoint_left.mp hG.disjoint hx (heq ▸ hy)
  have hk_pos : 1 ≤ (G.neighborsIn Y S).card := by
    obtain ⟨x, hxS⟩ := hSne
    obtain ⟨y, hxy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
    have hyY : y ∈ Y := hG.mem_of_mem_adj (hSX hxS) hxy
    exact Finset.card_pos.mpr ⟨y, SimpleGraph.mem_neighborsIn.mpr ⟨hyY, x, hxS, hxy⟩⟩
  have hs_le : S.card ≤ X.card - 1 := by
    by_contra hs_gt
    have hs_eq : S.card = X.card := le_antisymm (Finset.card_le_card hSX) (by omega)
    have hSX_eq : S = X := Finset.eq_of_subset_of_card_le hSX hs_eq.ge
    have hNX_eq : G.neighborsIn Y S = Y := by
      ext y
      simp only [SimpleGraph.mem_neighborsIn, and_iff_left_iff_imp]
      intro hyY
      obtain ⟨x, hxy⟩ := hconn.preconnected.exists_adj_of_nontrivial y
      have hxX : x ∈ X := hG.mem_of_mem_adj' hyY hxy.symm
      exact ⟨x, hSX_eq ▸ hxX, hxy.symm⟩
    rw [hNX_eq, hSX_eq, ← hbal] at hlt
    exact (lt_irrefl _) hlt
  exact ⟨S, hSX, hk_pos, hlt, hs_le⟩

end Hall

/-! ### 3. Rayleigh Quotients and Symmetric Largest Eigenvalues -/

section Rayleigh

variable {ι V : Type*}

/-- The Rayleigh quotient `(x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)` of a finite real square matrix `M` at `x`.
-/
noncomputable def rayleighQuotient [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)

/-- Definitional unfolding of `rayleighQuotient`. -/
theorem rayleighQuotient_def [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    rayleighQuotient M x = (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x) := rfl

/-- Rayleigh quotient upper bound for any real symmetric matrix on a nonempty finite type. -/
theorem rayleighQuotient_le_maxEigenvalue [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {x : ι → ℝ} (hx : x ≠ 0) :
    rayleighQuotient M x ≤ hM.maxEigenvalue := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  rw [rayleighQuotient_def, div_le_iff₀ hx_pos]
  exact hM.dotProduct_mulVec_le_maxEigenvalue_mul x

/-- Rayleigh quotient attainment characterization of the largest eigenvalue of a real symmetric
matrix on a nonempty finite type. -/
theorem isGreatest_rayleighQuotient_maxEigenvalue [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) :
    IsGreatest {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = rayleighQuotient M x} hM.maxEigenvalue := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    refine ⟨v, hv_ne, ?_⟩
    rw [rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, div_one]
  · rintro r ⟨x, hx, rfl⟩
    exact rayleighQuotient_le_maxEigenvalue hM hx

/-- Supremum characterization of the largest eigenvalue of a real symmetric matrix. -/
theorem maxEigenvalue_eq_sSup_rayleighQuotient [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) :
    hM.maxEigenvalue = sSup {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = rayleighQuotient M x} :=
  (isGreatest_rayleighQuotient_maxEigenvalue hM).csSup_eq.symm

/-- Supremum characterization of the real spectral radius of an entrywise nonnegative symmetric
matrix. -/
theorem realSpectralRadius_eq_sSup_rayleighQuotient_of_nonneg [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hnn : ∀ i j, 0 ≤ M i j) :
    M.realSpectralRadius = sSup {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧ r = rayleighQuotient M x} := by
  rw [hM.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn]
  exact maxEigenvalue_eq_sSup_rayleighQuotient hM

/-- Rayleigh quotient lower bound for `SimpleGraph.distSignlessLapSpectralRadius`. -/
theorem le_distSignlessLapSpectralRadius_of_rayleigh [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V → ℝ} (hx : x ≠ 0) :
    rayleighQuotient (G.distSignlessLapMatrix ℝ) x ≤ G.distSignlessLapSpectralRadius := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  rw [rayleighQuotient_def, div_le_iff₀ hx_pos]
  exact G.distSignlessLapSpectralRadius_dotProduct_mulVec_le x

end Rayleigh

/-! ### 4. Monotonicity of Spectral Radii for Nonnegative Matrices and Graphs -/

section Monotonicity

variable {ι V : Type*}

private lemma mulVec_le_mulVec_of_le [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (hle : ∀ i j, M₂ i j ≤ M₁ i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    M₂ *ᵥ v ≤ M₁ *ᵥ v := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv j)

/-- **Entrywise monotonicity of spectral radius for nonnegative matrices**: if `M₁, M₂` are
nonnegative real square matrices and `M₁ - M₂` is entrywise nonnegative, then `ρ(M₂) ≤ ρ(M₁)`. -/
theorem realSpectralRadius_mono_of_nonneg [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (hM₂ : ∀ i j, 0 ≤ M₂ i j) (hsub : ∀ i j, 0 ≤ (M₁ - M₂) i j) :
    M₂.realSpectralRadius ≤ M₁.realSpectralRadius := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [Matrix.realSpectralRadius_isEmpty]
  · have hle : ∀ i j, M₂ i j ≤ M₁ i j := fun i j ↦ sub_nonneg.mp (hsub i j)
    have hM₁ : ∀ i j, 0 ≤ M₁ i j := fun i j ↦ (hM₂ i j).trans (hle i j)
    obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hM₂v⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM₂
    have hM₂_eq : M₂.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (M₂.map Complex.ofReal : Matrix ι ι ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    have hcol : r • v ≤ M₁ *ᵥ v := hM₂v ▸ mulVec_le_mulVec_of_le hle hv0
    have hle_spec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM₁ hv0 hv_ne hcol
    change ENNReal.ofReal r ≤ spectralRadius ℂ (M₁.map Complex.ofRealHom : Matrix ι ι ℂ) at hle_spec
    rw [← M₁.ofReal_realSpectralRadius_eq] at hle_spec
    rw [hM₂_eq]
    exact (ENNReal.ofReal_le_ofReal_iff M₁.realSpectralRadius_nonneg).mp hle_spec

/-- Entrywise comparison form of `realSpectralRadius_mono_of_nonneg`. -/
theorem realSpectralRadius_mono_of_le [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (hM₂ : ∀ i j, 0 ≤ M₂ i j) (hle : ∀ i j, M₂ i j ≤ M₁ i j) :
    M₂.realSpectralRadius ≤ M₁.realSpectralRadius :=
  realSpectralRadius_mono_of_nonneg hM₂ fun i j ↦ sub_nonneg.mpr (hle i j)

/-- Symmetric largest-eigenvalue form of entrywise nonnegative matrix monotonicity. -/
theorem maxEigenvalue_mono_of_nonneg_of_isSymm [Fintype ι] [Nonempty ι] {M₁ M₂ : Matrix ι ι ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (hM₂ : ∀ i j, 0 ≤ M₂ i j)
    (hsub : ∀ i j, 0 ≤ (M₁ - M₂) i j) :
    h₂.maxEigenvalue ≤ h₁.maxEigenvalue := by
  have hM₁ : ∀ i j, 0 ≤ M₁ i j := fun i j ↦ (hM₂ i j).trans (sub_nonneg.mp (hsub i j))
  rw [← h₁.realSpectralRadius_eq_maxEigenvalue_of_nonneg hM₁,
    ← h₂.realSpectralRadius_eq_maxEigenvalue_of_nonneg hM₂]
  exact realSpectralRadius_mono_of_nonneg hM₂ hsub

/-- Entrywise comparison of distance signless Laplacian matrices under subgraph inclusion
`H ≤ G` when `H` is connected: adding edges cannot increase `Q_D`. -/
theorem distSignlessLapMatrix_le_of_le [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    (hH : H.Connected) (hHG : H ≤ G) (u v : V) :
    G.distSignlessLapMatrix ℝ u v ≤ H.distSignlessLapMatrix ℝ u v := by
  by_cases huv : u = v
  · subst huv
    rw [SimpleGraph.distSignlessLapMatrix_apply_eq, SimpleGraph.distSignlessLapMatrix_apply_eq]
    norm_cast
    exact Finset.sum_le_sum fun w _ ↦ (hH u w).dist_anti hHG
  · rw [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv,
      SimpleGraph.distSignlessLapMatrix_apply_ne H ℝ huv]
    norm_cast
    exact (hH u v).dist_anti hHG

/-- Monotonicity of the distance signless Laplacian spectral radius under adding edges to a
connected graph `H ≤ G`: `ρ_Q(G) ≤ ρ_Q(H)`. -/
theorem distSignlessLapSpectralRadius_anti [Fintype V] {H G : SimpleGraph V} (hH : H.Connected)
    (hHG : H ≤ G) :
    G.distSignlessLapSpectralRadius ≤ H.distSignlessLapSpectralRadius := by
  classical
  rw [SimpleGraph.distSignlessLapSpectralRadius_def,
    SimpleGraph.distSignlessLapSpectralRadius_def]
  exact realSpectralRadius_mono_of_le (SimpleGraph.distSignlessLapMatrix_nonneg G)
    (distSignlessLapMatrix_le_of_le hH hHG)

/-- Strict monotonicity of the distance signless Laplacian spectral radius under strict supergraph
inclusion `H < G` when `H` is connected: `ρ_Q(G) < ρ_Q(H)`. -/
theorem distSignlessLapSpectralRadius_strictAnti [Fintype V] {H G : SimpleGraph V}
    (hH : H.Connected) (hHG : H < G) :
    G.distSignlessLapSpectralRadius < H.distSignlessLapSpectralRadius := by
  classical
  have hG : G.Connected := hH.mono hHG.le
  obtain ⟨u, v, hGuv, hnHuv⟩ : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hHG.ne (le_antisymm hHG.le fun a b hab ↦ hnone a b hab)
  have huv_ne : u ≠ v := G.ne_of_adj hGuv
  have hdG : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hGuv
  have hdH : 1 < H.dist u v := hH.one_lt_dist_of_ne_of_not_adj huv_ne hnHuv
  let x := hG.distSignlessLapPerronVec
  have hdist_le : ∀ a b : V, (0 : ℝ) ≤ (H.dist a b : ℝ) - (G.dist a b : ℝ) := fun a b ↦
    sub_nonneg.mpr (Nat.cast_le.mpr ((hH a b).dist_anti hHG.le))
  have hpos_diff :
      0 < x ⬝ᵥ ((H.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x) := by
    rw [SimpleGraph.dotProduct_sub_distSignlessLapMatrix_mulVec]
    have hterm_pos :
        0 < ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2 := by
      have hd_pos : (0 : ℝ) < (H.dist u v : ℝ) - (G.dist u v : ℝ) := by
        rw [hdG, Nat.cast_one]
        have : (1 : ℝ) < (H.dist u v : ℝ) := by exact_mod_cast hdH
        linarith
      have hx_pos : 0 < x u + x v :=
        add_pos (hG.distSignlessLapPerronVec_pos u) (hG.distSignlessLapPerronVec_pos v)
      exact mul_pos hd_pos (sq_pos_of_pos hx_pos)
    have hle_sum : ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2 ≤
        ∑ a : V, ∑ b : V, ((H.dist a b : ℝ) - (G.dist a b : ℝ)) * (x a + x b) ^ 2 := by
      have hterm_b : ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2 ≤
          ∑ b : V, ((H.dist u b : ℝ) - (G.dist u b : ℝ)) * (x u + x b) ^ 2 :=
        Finset.single_le_sum (fun b _ ↦ mul_nonneg (hdist_le u b) (sq_nonneg (x u + x b)))
          (Finset.mem_univ v)
      exact hterm_b.trans <| Finset.single_le_sum
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hdist_le a b) (sq_nonneg (x a + x b)))
        (Finset.mem_univ u)
    linarith
  exact SimpleGraph.distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hG.distSignlessLapPerronVec_dotProduct_self hG.distSignlessLapMatrix_mulVec_perronVec hpos_diff

end Monotonicity

/-! ### 5. Quotient Matrices, Equitable Partitions, Polynomial Bounds, and Twins -/

section EquitableAndSymmetry

variable {ι κ V : Type*}

/-- The **quotient matrix** `B = (b_{a,b})` of `M : Matrix ι ι ℝ` with respect to an indexed family
of blocks `P : κ → Finset ι`, where `b_{a,b}` is the average row sum of the `(a, b)`-block. -/
noncomputable def quotientMatrix (P : κ → Finset ι) (M : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun a b ↦ (∑ i ∈ P a, ∑ j ∈ P b, M i j) / ((P a).card : ℝ)

/-- Definitional unfolding of `quotientMatrix`. -/
theorem quotientMatrix_def (P : κ → Finset ι) (M : Matrix ι ι ℝ) :
    quotientMatrix P M =
      Matrix.of fun a b ↦ (∑ i ∈ P a, ∑ j ∈ P b, M i j) / ((P a).card : ℝ) :=
  rfl

/-- Entrywise formula for `quotientMatrix`. -/
@[simp, grind =]
theorem quotientMatrix_apply (P : κ → Finset ι) (M : Matrix ι ι ℝ) (a b : κ) :
    quotientMatrix P M a b = (∑ i ∈ P a, ∑ j ∈ P b, M i j) / ((P a).card : ℝ) :=
  rfl

/-- `IsPartition P` asserts that `P : κ → Finset ι` is a partition of `ι` into nonempty disjoint
blocks. -/
def IsPartition (P : κ → Finset ι) : Prop :=
  (∀ a, (P a).Nonempty) ∧ (Pairwise fun a b ↦ Disjoint (P a) (P b)) ∧ (∀ i : ι, ∃ a : κ, i ∈ P a)

/-- Definitional unfolding of `IsPartition`. -/
theorem isPartition_def (P : κ → Finset ι) :
    IsPartition P =
      ((∀ a, (P a).Nonempty) ∧ (Pairwise fun a b ↦ Disjoint (P a) (P b)) ∧
        (∀ i : ι, ∃ a : κ, i ∈ P a)) :=
  rfl

/-- Characterization of `IsPartition`. -/
@[simp, grind =]
theorem isPartition_iff (P : κ → Finset ι) :
    IsPartition P ↔
      (∀ a, (P a).Nonempty) ∧ (Pairwise fun a b ↦ Disjoint (P a) (P b)) ∧
        (∀ i : ι, ∃ a : κ, i ∈ P a) :=
  Iff.rfl

/-- `IsEquitableBlockPartition P M` asserts that every submatrix `M_{a,b}` induced by `P` has
constant row sum. -/
def IsEquitableBlockPartition (P : κ → Finset ι) (M : Matrix ι ι ℝ) : Prop :=
  ∀ a b : κ, ∀ i₁ ∈ P a, ∀ i₂ ∈ P a, ∑ j ∈ P b, M i₁ j = ∑ j ∈ P b, M i₂ j

/-- Definitional unfolding of `IsEquitableBlockPartition`. -/
theorem isEquitableBlockPartition_def (P : κ → Finset ι) (M : Matrix ι ι ℝ) :
    IsEquitableBlockPartition P M =
      (∀ a b : κ, ∀ i₁ ∈ P a, ∀ i₂ ∈ P a, ∑ j ∈ P b, M i₁ j = ∑ j ∈ P b, M i₂ j) :=
  rfl

/-- Characterization of `IsEquitableBlockPartition`. -/
@[simp, grind =]
theorem isEquitableBlockPartition_iff (P : κ → Finset ι) (M : Matrix ι ι ℝ) :
    IsEquitableBlockPartition P M ↔
      ∀ a b : κ, ∀ i₁ ∈ P a, ∀ i₂ ∈ P a, ∑ j ∈ P b, M i₁ j = ∑ j ∈ P b, M i₂ j :=
  Iff.rfl

/-- A partition `P` with constant block row sums yields a surjective `Matrix.IsEquitablePartition`
whose quotient matrix is `quotientMatrix P M`. -/
theorem IsPartition.isEquitablePartition_quotientMatrix [Fintype ι]
    [DecidableEq κ] {P : κ → Finset ι} {M : Matrix ι ι ℝ} (hP : IsPartition P)
    (heq : IsEquitableBlockPartition P M) :
    ∃ π : ι → κ, Function.Surjective π ∧
      Matrix.IsEquitablePartition π (quotientMatrix P M) M := by
  classical
  let π : ι → κ := fun i ↦ (hP.2.2 i).choose
  have hπ_mem : ∀ i : ι, i ∈ P (π i) := fun i ↦ (hP.2.2 i).choose_spec
  have hπ_eq : ∀ i a, π i = a ↔ i ∈ P a := fun i a ↦ by
    refine ⟨fun h ↦ h ▸ hπ_mem i, fun ha ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 hne) (hπ_mem i) ha
  have hfilt : ∀ b : κ, Finset.univ.filter (fun j : ι ↦ π j = b) = P b := fun b ↦ by
    ext j
    simp [hπ_eq j b]
  refine ⟨π, fun a ↦ ?_, fun i b ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hP.1 a
    exact ⟨i, (hπ_eq i a).mpr hi⟩
  · rw [hfilt b, quotientMatrix_apply]
    have hi : i ∈ P (π i) := hπ_mem i
    have hsum : ∑ i' ∈ P (π i), ∑ j ∈ P b, M i' j =
        ((P (π i)).card : ℝ) * ∑ j ∈ P b, M i j := by
      have hcongr : ∑ i' ∈ P (π i), ∑ j ∈ P b, M i' j =
          ∑ _i' ∈ P (π i), ∑ j ∈ P b, M i j :=
        Finset.sum_congr rfl fun i' hi' ↦ heq (π i) b i' hi' i hi
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : ((P (π i)).card : ℝ) ≠ 0 := by
      exact_mod_cast (hP.1 (π i)).card_pos.ne'
    rw [hsum, mul_div_cancel_left₀ _ hcard_ne]

/-- **Equitable quotient spectral radius theorem** for nonnegative matrices: if `π : ι → κ` is a
surjective equitable partition of an entrywise nonnegative real matrix `A` with quotient matrix `B`,
then `B.realSpectralRadius = A.realSpectralRadius`. -/
theorem equitable_realSpectralRadius_eq [Fintype ι] [Fintype κ] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ} {A : Matrix ι ι ℝ}
    (h : Matrix.IsEquitablePartition π B A) (hA_nn : ∀ i j, 0 ≤ A i j) :
    B.realSpectralRadius = A.realSpectralRadius := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have : IsEmpty κ := ⟨fun a ↦ isEmptyElim (hπ a).choose⟩
    simp [Matrix.realSpectralRadius_isEmpty]
  · have : Nonempty κ := Nonempty.map π hNE
    have hB_nn : ∀ a b, 0 ≤ B a b := fun a b ↦ by
      obtain ⟨i, rfl⟩ := hπ a
      rw [← h i b]
      exact Finset.sum_nonneg fun j _ ↦ hA_nn i j
    have hB_le_A : B.realSpectralRadius ≤ A.realSpectralRadius := by
      obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB_nn
      have hr_eq : B.realSpectralRadius = r := by
        rw [Matrix.realSpectralRadius_def]
        change (spectralRadius ℂ (B.map Complex.ofReal : Matrix κ κ ℂ)).toReal = r
        rw [hρ, ENNReal.toReal_ofReal hr0]
      let u : ι → ℝ := v ∘ π
      have hu0 : 0 ≤ u := fun i ↦ hv0 (π i)
      have hu_ne : u ≠ 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
        obtain ⟨i, rfl⟩ := hπ a
        exact Function.ne_iff.mpr ⟨i, ha⟩
      have hAu : A *ᵥ u = r • u := by
        rw [h.mulVec_comp v, hBv]
        rfl
      have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA_nn hu0 hu_ne hAu.ge
      change ENNReal.ofReal r ≤ spectralRadius ℂ (A.map Complex.ofRealHom : Matrix ι ι ℂ)
        at hspec
      rw [← A.ofReal_realSpectralRadius_eq] at hspec
      rw [hr_eq]
      exact (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hspec
    have hA_le_B : A.realSpectralRadius ≤ B.realSpectralRadius := by
      have hAT_nn : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA_nn j i
      obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hATw⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hAT_nn
      have hr_eq : A.realSpectralRadius = r := by
        rw [← A.realSpectralRadius_transpose, Matrix.realSpectralRadius_def]
        change (spectralRadius ℂ (Aᵀ.map Complex.ofReal : Matrix ι ι ℂ)).toReal = r
        rw [hρ, ENNReal.toReal_ofReal hr0]
      let y : κ → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a), w i
      have hy0 : 0 ≤ y := fun a ↦ Finset.sum_nonneg fun i _ ↦ hw0 i
      have hy_ne : y ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
        have hpos : 0 < w i₀ := (hw0 i₀).lt_of_ne' hi₀
        have hmem : i₀ ∈ Finset.univ.filter (fun i : ι ↦ π i = π i₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
        exact Function.ne_iff.mpr ⟨π i₀,
          (lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ ↦ hw0 i) hmem)).ne'⟩
      have hBTy : Bᵀ *ᵥ y = r • y := by
        ext b
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, y]
        calc
          ∑ a : κ, B a b * ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a), w i
              = ∑ a : κ, ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = a), B (π i) b * w i :=
                Finset.sum_congr rfl fun a _ ↦ by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ i : ι, B (π i) b * w i :=
                Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset κ))
                  (fun i _ ↦ Finset.mem_univ (π i)) _
          _ = ∑ i : ι, (∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), A i j) * w i :=
                Finset.sum_congr rfl fun i _ ↦ by rw [h i b]
          _ = ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), ∑ i : ι, Aᵀ j i * w i := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm (f := fun i j ↦ A i j * w i)]
                rfl
          _ = ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), r * w j :=
                Finset.sum_congr rfl fun j _ ↦ by
                  simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
                    congrFun hATw j
          _ = r * ∑ j ∈ Finset.univ.filter (fun j : ι ↦ π j = b), w j := by rw [Finset.mul_sum]
      have hBT_nn : ∀ a b, 0 ≤ Bᵀ a b := fun a b ↦ hB_nn b a
      have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hBT_nn hy0 hy_ne hBTy.ge
      change ENNReal.ofReal r ≤ spectralRadius ℂ (Bᵀ.map Complex.ofRealHom : Matrix κ κ ℂ)
        at hspec
      rw [← Bᵀ.ofReal_realSpectralRadius_eq, B.realSpectralRadius_transpose] at hspec
      rw [hr_eq]
      exact (ENNReal.ofReal_le_ofReal_iff B.realSpectralRadius_nonneg).mp hspec
    exact le_antisymm hB_le_A hA_le_B

/-- **Equitable quotient spectral radius theorem** for block partitions `P : κ → Finset ι`. -/
theorem quotientMatrix_realSpectralRadius_eq [Fintype ι] [Fintype κ]
    {P : κ → Finset ι} {M : Matrix ι ι ℝ} (hP : IsPartition P)
    (heq : IsEquitableBlockPartition P M) (hM_nn : ∀ i j, 0 ≤ M i j) :
    (quotientMatrix P M).realSpectralRadius = M.realSpectralRadius := by
  classical
  obtain ⟨π, hπ, hEquit⟩ := hP.isEquitablePartition_quotientMatrix heq
  exact equitable_realSpectralRadius_eq hπ hEquit hM_nn

/-- For an entrywise nonnegative real symmetric matrix `A` on a nonempty finite type with
surjective equitable partition `π` and quotient matrix `B`, `A.realSpectralRadius` is the greatest
real root of `B.charpoly`. -/
theorem equitable_isGreatest_isRoot_charpoly [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ} {A : Matrix ι ι ℝ}
    (h : Matrix.IsEquitablePartition π B A) (hA : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} A.realSpectralRadius := by
  rw [hA.realSpectralRadius_eq_maxEigenvalue_of_nonneg hA_nn]
  exact h.isGreatest_isRoot_charpoly_maxEigenvalue hπ (Matrix.isHermitian_iff_isSymm.mpr hA) hA_nn

/-- Any monic real polynomial `p` with `p.eval t < 0` has a real root strictly greater than `t`. -/
theorem exists_root_gt_of_monic_eval_lt_zero {p : ℝ[X]} (hp : p.Monic) {t : ℝ}
    (ht : p.eval t < 0) :
    ∃ μ : ℝ, p.IsRoot μ ∧ t < μ := by
  by_contra hno
  push Not at hno
  have hle : ∀ μ : ℝ, p.IsRoot μ → μ ≤ t := fun μ hμ ↦ hno μ hμ
  have hlc : 0 ≤ p.leadingCoeff := by
    rw [hp.leadingCoeff]
    norm_num
  have h0 : 0 ≤ p.eval t :=
    Polynomial.zero_le_eval_of_roots_le_of_leadingCoeff_nonneg hle hlc
  linarith

/-- If `r` is the greatest real root of a monic real polynomial `p` and `p.eval t < 0`, then
`t < r`. -/
theorem lt_of_eval_lt_zero_of_isGreatest_isRoot {p : ℝ[X]} (hp : p.Monic) {r t : ℝ}
    (hr : IsGreatest {μ : ℝ | p.IsRoot μ} r) (ht : p.eval t < 0) :
    t < r := by
  obtain ⟨μ, hμ_root, ht_lt⟩ := exists_root_gt_of_monic_eval_lt_zero hp ht
  exact lt_of_lt_of_le ht_lt (hr.2 hμ_root)

/-- Strict spectral radius lower bound from evaluating the equitable quotient characteristic
polynomial: if `B.charpoly.eval t < 0`, then `t < A.realSpectralRadius`. -/
theorem lt_realSpectralRadius_of_eval_charpoly_lt_zero [Fintype ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] {π : ι → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    {A : Matrix ι ι ℝ} (h : Matrix.IsEquitablePartition π B A) (hA : A.IsSymm)
    (hA_nn : ∀ i j, 0 ≤ A i j) {t : ℝ} (ht : B.charpoly.eval t < 0) :
    t < A.realSpectralRadius :=
  lt_of_eval_lt_zero_of_isGreatest_isRoot (Matrix.charpoly_monic B)
    (equitable_isGreatest_isRoot_charpoly hπ h hA hA_nn) ht

/-- Determinant form of the spectral radius lower bound for a connected graph `G` with equitable
quotient matrix `B` of `Q_D(G)`: if `(t • 1 - B).det < 0`, then `t < ρ_Q(G)`. -/
theorem lt_distSignlessLapSpectralRadius_of_det_smul_one_sub_lt_zero [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} (hG : G.Connected) {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) {t : ℝ}
    (ht : (t • (1 : Matrix κ κ ℝ) - B).det < 0) :
    t < G.distSignlessLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  have hscalar : Matrix.scalar κ t = t • (1 : Matrix κ κ ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have heval : B.charpoly.eval t = (t • (1 : Matrix κ κ ℝ) - B).det := by
    rw [Matrix.eval_charpoly, hscalar]
  rw [SimpleGraph.distSignlessLapSpectralRadius_def]
  exact lt_realSpectralRadius_of_eval_charpoly_lt_zero hπ h
    (G.isSymm_distSignlessLapMatrix ℝ) (SimpleGraph.distSignlessLapMatrix_nonneg G)
    (heval ▸ ht)

/-- Polynomial-evaluation form of `lt_distSignlessLapSpectralRadius_of_det_smul_one_sub_lt_zero`. -/
theorem lt_distSignlessLapSpectralRadius_of_eval_charpoly_lt_zero [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} (hG : G.Connected) {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) {t : ℝ}
    (ht : B.charpoly.eval t < 0) :
    t < G.distSignlessLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  rw [SimpleGraph.distSignlessLapSpectralRadius_def]
  exact lt_realSpectralRadius_of_eval_charpoly_lt_zero hπ h
    (G.isSymm_distSignlessLapMatrix ℝ) (SimpleGraph.distSignlessLapMatrix_nonneg G) ht

/-- Exact identification of `ρ_Q(G)` with the greatest real root of an equitable quotient matrix
`B` of `Q_D(G)`. -/
theorem distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} (hG : G.Connected) {π : V → κ}
    (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) {r : ℝ}
    (hr : IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} r) :
    G.distSignlessLapSpectralRadius = r := by
  have : Nonempty V := hG.nonempty
  have hQ : IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.distSignlessLapSpectralRadius := by
    rw [SimpleGraph.distSignlessLapSpectralRadius_def]
    exact equitable_isGreatest_isRoot_charpoly hπ h (G.isSymm_distSignlessLapMatrix ℝ)
      (SimpleGraph.distSignlessLapMatrix_nonneg G)
  exact hQ.unique hr

/-- Two vertices `u, v : V` in `G` are *twins* if they have the same neighbors outside `{u, v}`.
This encompasses both true twins (adjacent) and false twins (non-adjacent). -/
def AreTwins (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Definitional unfolding of `AreTwins`. -/
theorem areTwins_def (G : SimpleGraph V) (u v : V) :
    AreTwins G u v = (∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) :=
  rfl

/-- Characterization of `AreTwins`. -/
@[simp, grind =]
theorem areTwins_iff (G : SimpleGraph V) (u v : V) :
    AreTwins G u v ↔ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  Iff.rfl

/-- Swapping two twin vertices yields a graph automorphism `G ≃g G`. -/
def swapIsoOfTwin [DecidableEq V] {G : SimpleGraph V} {u v : V} (h : AreTwins G u v) :
    G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' := by
    intro a b
    by_cases hau : a = u
    · by_cases hbu : b = u
      · simp [hau, hbu]
      · by_cases hbv : b = v
        · simp [hau, hbv, G.adj_comm]
        · simp only [hau, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbu hbv]
          exact (h b hbu hbv).symm
    · by_cases hav : a = v
      · by_cases hbu : b = u
        · simp [hav, hbu, G.adj_comm]
        · by_cases hbv : b = v
          · simp [hav, hbv]
          · simp only [hav, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hbv]
            exact h b hbu hbv
      · by_cases hbu : b = u
        · simp only [hbu, Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
          rw [G.adj_comm a v, G.adj_comm a u]
          exact (h a hau hav).symm
        · by_cases hbv : b = v
          · simp only [hbv, Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
            rw [G.adj_comm a u, G.adj_comm a v]
            exact h a hau hav
          · simp [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]

/-- Twin vertices in a connected finite simple graph take equal values on the distance signless
Laplacian Perron eigenvector. -/
theorem Connected.distSignlessLapPerronVec_eq_of_twins [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (h : AreTwins G u v) :
    hG.distSignlessLapPerronVec u = hG.distSignlessLapPerronVec v := by
  classical
  have haut := hG.distSignlessLapPerronVec_comp_aut (swapIsoOfTwin h) u
  simpa [swapIsoOfTwin] using haut.symm

end EquitableAndSymmetry

end Papers.arxiv_2104_01288
