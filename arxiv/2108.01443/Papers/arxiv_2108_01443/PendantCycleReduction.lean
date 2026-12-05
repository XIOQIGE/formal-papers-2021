module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.PendantCycles

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pendant-Cycle Reduction and Pullback Optimality (`le:3.7`)

This module proves graph-isomorphism invariance of all four optimality predicates and Lemma 3.7
from Section 3 of Lu and Wu (*Inertia indices of a complex unit gain graph in
terms of matching number*, `arXiv:2108.01443v1`), all inside `Papers.arxiv_2108_01443`.

## Main declarations

* `Papers.arxiv_2108_01443.isPLowerOptimal_pullback_iso_iff`,
  `Papers.arxiv_2108_01443.isPUpperOptimal_pullback_iso_iff`,
  `Papers.arxiv_2108_01443.isNLowerOptimal_pullback_iso_iff`,
  `Papers.arxiv_2108_01443.isNUpperOptimal_pullback_iso_iff`.
* `Papers.arxiv_2108_01443.lemma_3_7_a`, `Papers.arxiv_2108_01443.lemma_3_7_b`,
  `Papers.arxiv_2108_01443.lemma_3_7_c`, `Papers.arxiv_2108_01443.lemma_3_7_d`,
  `Papers.arxiv_2108_01443.lemma_3_7_e`, `Papers.arxiv_2108_01443.lemma_3_7_f`,
  `Papers.arxiv_2108_01443.lemma_3_7`.

## Source correspondence

Corresponds to Lemma 3.7 (`\label{le:3.7}`, `main.tex:312-355`) of
`main.tex`.

## Formalization notes

In `main.tex:321`, the statement of Lemma 3.7(f) writes `$V(H)\cup{x}$` for the vertex set of
`$K^\varphi$`; as confirmed by `$H^\varphi + u = K^\varphi$` in the proof (`main.tex:354`), this
refers to `$V(H) \cup \{u\}$`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Pendant-Cycle Reduction (`le:3.7`) -/

section Lemma37

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma simpleCycle_cycleGraph_vertSet_eq_univ {n : ℕ} (hn : 3 ≤ n)
    (γ : SimpleCycle (cycleGraph n)) : γ.vertSet = Set.univ := by
  classical
  have hdeg2 : ∀ i : Fin n, (cycleGraph n).degree i = 2 :=
    fun i ↦ cycleGraph_degree_eq_two hn i
  have hstep : ∀ {i j : Fin n}, (cycleGraph n).Adj i j → i ∈ γ.vertSet → j ∈ γ.vertSet :=
    fun {i j} hij hi ↦ by
      obtain ⟨e, he, hie⟩ := γ.mem_vertSet_iff.mp hi
      have hcard := γ.card_edges_incident_of_mem ⟨e, he, hie⟩
      let S : Finset (Fin n) := Finset.univ.filter fun w ↦ s(i, w) ∈ γ.edges
      have hsub : S ⊆ (cycleGraph n).neighborFinset i := fun w hw ↦
        ((cycleGraph n).mem_neighborFinset i w).mpr
          (γ.edges_subset_edgeSet (Finset.mem_filter.mp hw).2)
      have hcard_S : S.card = 2 := by
        rw [← hcard]
        refine Finset.card_bij (fun w _ ↦ s(i, w))
          (fun w hw ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left _ _⟩)
          (fun w₁ hw₁ w₂ hw₂ heq ↦ by
            have hadj := ((cycleGraph n).mem_neighborFinset i w₁).mp (hsub hw₁)
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h hadj.ne.symm)
          fun f hf ↦ by
            obtain ⟨hf_ed, hif⟩ := Finset.mem_filter.mp hf
            induction f using Sym2.ind with | _ a b =>
            rcases Sym2.mem_iff.mp hif with rfl | rfl
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ed⟩, rfl⟩
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ hf_ed⟩,
                Sym2.eq_swap⟩
      have heq : S = (cycleGraph n).neighborFinset i := Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard_S, card_neighborFinset_eq_degree, hdeg2 i])
      have hj_in : j ∈ S := heq ▸ ((cycleGraph n).mem_neighborFinset i j).mpr hij
      exact γ.mem_vertSet_iff.mpr
        ⟨s(i, j), (Finset.mem_filter.mp hj_in).2, Sym2.mem_mk_right _ _⟩
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    subst hm; exact connected_cycleGraph_add_one
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hu : u ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr (Walk.start_mem_support _)
  exact Set.eq_univ_iff_forall.mpr fun j ↦ by
    obtain ⟨p⟩ := hconn u j
    suffices ∀ {a b : Fin n} (q : (cycleGraph n).Walk a b),
        a ∈ (SimpleCycle.ofWalk c hc).vertSet → b ∈ (SimpleCycle.ofWalk c hc).vertSet from
      this p hu
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hstep hxy hx)

private lemma simpleCycle_cycleGraph_length_eq {n : ℕ} (hn : 3 ≤ n)
    (γ : SimpleCycle (cycleGraph n)) : γ.length = n := by
  rw [← γ.card_vertSet, simpleCycle_cycleGraph_vertSet_eq_univ hn γ, Nat.card_coe_set_eq,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma exists_isCycle_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ (u : Fin n) (c : (cycleGraph n).Walk u u), c.IsCycle := by
  classical
  have hnot_acyc : ¬ (cycleGraph n).IsAcyclic := not_isAcyclic_of_card_le_card_edgeFinset
    (by obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; subst hm
        exact connected_cycleGraph_add_one)
    (by
      have hhand := (cycleGraph n).sum_degrees_eq_twice_card_edges
      have hdeg : ∑ x : Fin n, (cycleGraph n).degree x = 2 * n := by
        calc ∑ x : Fin n, (cycleGraph n).degree x
            = ∑ _x : Fin n, 2 := Finset.sum_congr rfl fun x _ ↦ cycleGraph_degree_eq_two hn x
          _ = 2 * n := by simp [mul_comm]
      rw [Fintype.card_fin]; omega)
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  exact hnot_acyc

/-- **Lemma 3.7(a)**: if `(C + uv + H)^φ` is `p`-lower optimal, then every
simple cycle in `C + uv + H` is of Type A. -/
theorem lemma_3_7_a {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z)) :
    ∀ γ : SimpleCycle (joinByEdge C H u v),
      cycleType (joinByEdgeGain φ_C φ_H u v z) γ = .typeA :=
  cycleType_eq_typeA_of_isPLowerOptimal hopt

private lemma even_of_lemma_3_7 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z)) : Even n := by
  obtain ⟨w, c, hc⟩ := exists_isCycle_cycleGraph hn
  have hlen := simpleCycle_cycleGraph_length_eq hn (SimpleCycle.ofWalk c hc)
  have hlen_c : c.length = n := by simpa [SimpleCycle.length_ofWalk] using hlen
  let emb : cycleGraph n ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inl ∘ eC.symm, Sum.inl_injective.comp eC.symm.injective⟩,
      fun {_ _} ↦ (joinByEdge_adj_inl_inl C H u v _ _).trans eC.symm.map_rel_iff⟩
  let γ := SimpleCycle.ofWalk (c.map emb.toHom) (hc.map emb.injective)
  have hev := even_length_of_cycleType_eq_typeA (lemma_3_7_a φ_C φ_H u v z hopt γ)
  simpa [γ, SimpleCycle.length_ofWalk, hlen_c] using hev

/-- **Lemma 3.7(b)**: the bridge edge `uv` does not belong to any maximum
matching of `C + uv + H`. -/
theorem lemma_3_7_b {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z))
    {M : Finset (Sym2 (V₁ ⊕ V₂))}
    (hM : (joinByEdge C H u v).IsMatchingSet (M : Set (Sym2 (V₁ ⊕ V₂))))
    (hcard : M.card = (joinByEdge C H u v).maxMatchingSize) :
    s(Sum.inl u, Sum.inr v) ∉ M := by
  classical
  intro hmem
  have heven := even_of_lemma_3_7 hn eC φ_C φ_H u v z hopt
  let S : Finset (V₁ ⊕ V₂) :=
    (Finset.univ.filter fun w : V₁ ↦ w ≠ u).image Sum.inl
  have hS_odd : Odd S.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      show (Finset.univ.filter fun w : V₁ ↦ w ≠ u) = Finset.univ.erase u from
        Finset.ext fun w ↦ by simp [Finset.mem_erase, and_comm],
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_congr eC.toEquiv, Fintype.card_fin]
    obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
  let M_C : Finset (Sym2 (V₁ ⊕ V₂)) := M.filter fun e ↦ ∀ x ∈ e, x ∈ S
  have hdisj_MC : (M_C : Set (Sym2 (V₁ ⊕ V₂))).PairwiseDisjoint Sym2.toFinset :=
    fun _ he₁ _ he₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      Set.disjoint_left.mp (hM.2 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne)
        (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂)
  have hcov_card : (M_C.biUnion Sym2.toFinset).card = 2 * M_C.card := by
    calc (M_C.biUnion Sym2.toFinset).card
        = ∑ e ∈ M_C, e.toFinset.card := Finset.card_biUnion hdisj_MC
      _ = ∑ _e ∈ M_C, 2 := Finset.sum_congr rfl fun e he ↦ by
          induction e using Sym2.ind with | _ a b =>
          exact Sym2.card_toFinset_of_not_isDiag s(a, b)
            (Sym2.mk_isDiag_iff.not.mpr (hM.1 (Finset.mem_filter.mp he).1).ne)
      _ = 2 * M_C.card := by simp [mul_comm]
  have hsub_S : M_C.biUnion Sym2.toFinset ⊆ S := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp he).2 x (Sym2.mem_toFinset.mp hxe)
  have hne_cov : M_C.biUnion Sym2.toFinset ≠ S := fun heq ↦ by
    have hev_S : Even S.card := heq ▸ hcov_card ▸ even_two_mul _
    exact Nat.not_even_iff_odd.mpr hS_odd hev_S
  obtain ⟨x₀, hx₀_S, hx₀_not⟩ :=
    Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub_S, hne_cov⟩)
  obtain ⟨w, hw_ne, rfl⟩ := Finset.mem_image.mp hx₀_S
  have hw_u : w ≠ u := (Finset.mem_filter.mp hw_ne).2
  have hno_hit : ∀ e ∈ M, Sum.inl w ∉ e := fun e he hwe ↦ by
    have hne_br : e ≠ s(Sum.inl u, Sum.inr v) := fun heq ↦ by
      rw [heq] at hwe
      rcases Sym2.mem_iff.mp hwe with h | h
      · exact hw_u (Sum.inl.inj h)
      · cases h
    have hno_u : Sum.inl u ∉ e := fun hu_e ↦
      hne_br (hM.eq_of_mem he hmem hu_e (Sym2.mem_mk_left _ _))
    have he_S : e ∈ M_C := Finset.mem_filter.mpr ⟨he, fun y hy ↦ by
      obtain ⟨⟨a, b⟩, hab_eq⟩ := Quot.exists_rep e
      change s(a, b) = e at hab_eq
      rw [← hab_eq] at he hwe hno_u hy
      have hadj := hM.1 he
      have hab_w : Sum.inl w = a ∨ Sum.inl w = b := Sym2.mem_iff.mp hwe
      have hab_u : a ≠ Sum.inl u ∧ b ≠ Sum.inl u :=
        ⟨fun ha ↦ hno_u (ha ▸ Sym2.mem_mk_left _ _),
         fun hb ↦ hno_u (hb ▸ Sym2.mem_mk_right _ _)⟩
      have hy_ab : y = a ∨ y = b := Sym2.mem_iff.mp hy
      rcases a with a1 | a2 <;> rcases b with b1 | b2
      · have ha1 : a1 ≠ u := fun h ↦ hab_u.1 (congrArg Sum.inl h)
        have hb1 : b1 ≠ u := fun h ↦ hab_u.2 (congrArg Sum.inl h)
        rcases hy_ab with rfl | rfl
        · exact Finset.mem_image.mpr ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨b1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, rfl⟩
      · obtain ⟨ha1, _⟩ := (joinByEdge_adj_inl_inr _ _ _ _ _ _).mp hadj
        exact absurd (congrArg Sum.inl ha1) hab_u.1
      · obtain ⟨_, hb1⟩ := (joinByEdge_adj_inr_inl _ _ _ _ _ _).mp hadj
        exact absurd (congrArg Sum.inl hb1) hab_u.2
      · rcases hab_w with h | h <;> cases h⟩
    exact hx₀_not (Finset.mem_biUnion.mpr ⟨e, he_S, Sym2.mem_toFinset.mpr hwe⟩)
  obtain ⟨u₀, c, hc⟩ := exists_isCycle_cycleGraph hn
  let emb : cycleGraph n ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inl ∘ eC.symm, Sum.inl_injective.comp eC.symm.injective⟩,
      fun {_ _} ↦ (joinByEdge_adj_inl_inl C H u v _ _).trans eC.symm.map_rel_iff⟩
  have hwin : eC w ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (simpleCycle_cycleGraph_vertSet_eq_univ hn (SimpleCycle.ofWalk c hc)).symm ▸ Set.mem_univ _
  have hwin_supp : eC w ∈ c.support := (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hwin
  have hw_cyc : Sum.inl w ∈ cycleVertSet (joinByEdge C H u v) := by
    refine mem_cycleVertSet_iff_exists_walk.mpr
      ⟨emb u₀, c.map emb.toHom, hc.map emb.injective, ?_⟩
    rw [Walk.support_map, List.mem_map]
    exact ⟨eC w, hwin_supp, by simp [emb]⟩
  have _ : Fintype ({Sum.inl w}ᶜ : Set (V₁ ⊕ V₂)) := Fintype.ofFinite _
  have h34 := (lemma_3_4_a (joinByEdgeGain φ_C φ_H u v z) hw_cyc hopt).2.2.2
  have hle : M.card ≤
      ((joinByEdge C H u v).induce ({Sum.inl w}ᶜ : Set (V₁ ⊕ V₂))).maxMatchingSize :=
    card_le_maxMatchingSize_induce ({Sum.inl w}ᶜ : Set (V₁ ⊕ V₂)) hM
      fun e he x hx hxw ↦ hno_hit e he (hxw ▸ hx)
  omega

private lemma mem_cycleVertSet_joinByEdge_inl {V₁ V₂ : Type*} {C : SimpleGraph V₁}
    {H : SimpleGraph V₂} {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n) (u w : V₁) (v : V₂) :
    Sum.inl w ∈ cycleVertSet (joinByEdge C H u v) := by
  obtain ⟨u₀, c, hc⟩ := exists_isCycle_cycleGraph hn
  let emb : cycleGraph n ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inl ∘ eC.symm, Sum.inl_injective.comp eC.symm.injective⟩,
      fun {_ _} ↦ (joinByEdge_adj_inl_inl C H u v _ _).trans eC.symm.map_rel_iff⟩
  have hwin : eC w ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (simpleCycle_cycleGraph_vertSet_eq_univ hn (SimpleCycle.ofWalk c hc)).symm ▸ Set.mem_univ _
  refine mem_cycleVertSet_iff_exists_walk.mpr
    ⟨emb u₀, c.map emb.toHom, hc.map emb.injective, ?_⟩
  rw [Walk.support_map, List.mem_map]
  exact ⟨eC w, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hwin, by simp [emb]⟩

/-- Graph isomorphisms preserve `p`-lower optimality under pullback. -/
theorem isPLowerOptimal_pullback_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) :
    IsPLowerOptimal (φ.pullback e.toHom) ↔ IsPLowerOptimal φ := by
  rw [isPLowerOptimal_def, isPLowerOptimal_def, posInertiaIndex_pullback_iso,
    maxMatchingSize_congr e]
  have hc : G₁.cyclomaticNumber = G₂.cyclomaticNumber := by
    classical
    convert e.cyclomaticNumber_eq
  rw [hc]

/-- Graph isomorphisms preserve `p`-upper optimality under pullback. -/
theorem isPUpperOptimal_pullback_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) :
    IsPUpperOptimal (φ.pullback e.toHom) ↔ IsPUpperOptimal φ := by
  rw [isPUpperOptimal_def, isPUpperOptimal_def, posInertiaIndex_pullback_iso,
    maxMatchingSize_congr e]
  have hc : G₁.cyclomaticNumber = G₂.cyclomaticNumber := by
    classical
    convert e.cyclomaticNumber_eq
  rw [hc]

/-- Graph isomorphisms preserve `n`-lower optimality under pullback. -/
theorem isNLowerOptimal_pullback_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) :
    IsNLowerOptimal (φ.pullback e.toHom) ↔ IsNLowerOptimal φ := by
  rw [isNLowerOptimal_iff_isPLowerOptimal_neg, isNLowerOptimal_iff_isPLowerOptimal_neg,
    ← UnitGain.pullback_neg]
  exact isPLowerOptimal_pullback_iso_iff e (-φ)

/-- Graph isomorphisms preserve `n`-upper optimality under pullback. -/
theorem isNUpperOptimal_pullback_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) :
    IsNUpperOptimal (φ.pullback e.toHom) ↔ IsNUpperOptimal φ := by
  rw [isNUpperOptimal_iff_isPUpperOptimal_neg, isNUpperOptimal_iff_isPUpperOptimal_neg,
    ← UnitGain.pullback_neg]
  exact isPUpperOptimal_pullback_iso_iff e (-φ)

/-- **Lemma 3.7(c)**: every maximum matching of `H` saturates `v`. -/
theorem lemma_3_7_c {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z))
    {M_H : Finset (Sym2 V₂)} (hM_H : H.IsMatchingSet (M_H : Set (Sym2 V₂)))
    (hcard_H : M_H.card = H.maxMatchingSize) :
    ∃ e ∈ M_H, v ∈ e := by
  classical
  by_contra! hno
  have heven := even_of_lemma_3_7 hn eC φ_C φ_H u v z hopt
  have _ : Fintype ({u}ᶜ : Set V₁) := Fintype.ofFinite _
  let eCu : C.induce ({u}ᶜ : Set V₁) ≃g (cycleGraph n).induce ({eC u}ᶜ : Set (Fin n)) :=
    ⟨⟨fun ⟨x, hx⟩ ↦ ⟨eC x, fun h ↦ hx (eC.injective h)⟩,
      fun ⟨y, hy⟩ ↦ ⟨eC.symm y, fun h ↦ hy (by simpa using congrArg eC h)⟩,
      fun _ ↦ Subtype.ext (eC.symm_apply_apply _), fun _ ↦ Subtype.ext (eC.apply_symm_apply _)⟩,
      eC.map_rel_iff⟩
  obtain ⟨eP⟩ := cycleGraph_induce_compl_singleton_iso_pathGraph hn (eC u)
  have hmP : (C.induce ({u}ᶜ : Set V₁)).maxMatchingSize = (n - 1) / 2 :=
    (maxMatchingSize_congr (eCu.trans eP)).trans (maxMatchingSize_pathGraph (n - 1))
  have hmC : C.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr eC).trans (maxMatchingSize_cycleGraph n)
  obtain ⟨M_P, hM_P, hcard_P⟩ :=
    (C.induce ({u}ᶜ : Set V₁)).exists_isMatchingSet_card_eq_maxMatchingSize
  let emb₁ : C.induce ({u}ᶜ : Set V₁) ↪g joinByEdge C H u v :=
    ⟨⟨fun a ↦ .inl a.1, Sum.inl_injective.comp Subtype.val_injective⟩,
      fun {_ _} ↦ joinByEdge_adj_inl_inl C H u v _ _⟩
  let emb₂ : H ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {_ _} ↦ joinByEdge_adj_inr_inr C H u v _ _⟩
  let M₁ := M_P.map (mapSym2Emb emb₁.toEmbedding)
  let M₂ := M_H.map (mapSym2Emb emb₂.toEmbedding)
  have hM₁ : (joinByEdge C H u v).IsMatchingSet (M₁ : Set (Sym2 (V₁ ⊕ V₂))) :=
    isMatchingSet_map_emb emb₁ hM_P
  have hM₂ : (joinByEdge C H u v).IsMatchingSet (M₂ : Set (Sym2 (V₁ ⊕ V₂))) :=
    isMatchingSet_map_emb emb₂ hM_H
  have hdisj₁₂ : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, ∀ x ∈ e₁, x ∉ e₂ := fun e₁ he₁ e₂ he₂ x hx₁ hx₂ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₂
    obtain ⟨_, _, h1⟩ := Sym2.mem_map.mp hx₁
    obtain ⟨_, _, h2⟩ := Sym2.mem_map.mp hx₂
    cases h1.trans h2.symm
  let M_12 := M₁ ∪ M₂
  have hM_12 : (joinByEdge C H u v).IsMatchingSet (M_12 : Set (Sym2 (V₁ ⊕ V₂))) :=
    isMatchingSet_union_of_disjoint hM₁ hM₂ hdisj₁₂
  have hno_u : ∀ e ∈ M_12, Sum.inl u ∉ e := fun e he hu_e ↦ by
    rcases Finset.mem_union.mp he with he₁ | he₂
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hu_e
      exact w.2 (Sum.inl.inj hw)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₂
      obtain ⟨_, _, hw⟩ := Sym2.mem_map.mp hu_e
      cases hw
  have hno_v : ∀ e ∈ M_12, Sum.inr v ∉ e := fun e he hv_e ↦ by
    rcases Finset.mem_union.mp he with he₁ | he₂
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he₁
      obtain ⟨_, _, hw⟩ := Sym2.mem_map.mp hv_e
      cases hw
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he₂
      obtain ⟨w, hw, hwe⟩ := Sym2.mem_map.mp hv_e
      exact hno e' he' ((Sum.inr.inj hwe) ▸ hw)
  let br : Sym2 (V₁ ⊕ V₂) := s(Sum.inl u, Sum.inr v)
  have hbr_not : br ∉ M_12 := fun hmem ↦ hno_u br hmem (Sym2.mem_mk_left _ _)
  let M_tot := insert br M_12
  have hM_tot : (joinByEdge C H u v).IsMatchingSet (M_tot : Set (Sym2 (V₁ ⊕ V₂))) := by
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | h
      · exact (joinByEdge_adj_inl_inr C H u v u v).mpr ⟨rfl, rfl⟩
      · exact hM_12.1 h
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | h₁ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | h₂
      · exact absurd rfl hne
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Sym2.mem_iff.mp hx₁).elim
          (fun h ↦ hno_u e₂ h₂ (h ▸ hx₂)) (fun h ↦ hno_v e₂ h₂ (h ▸ hx₂))
      · exact Set.disjoint_right.mpr fun x hx₂ hx₁ ↦ (Sym2.mem_iff.mp hx₂).elim
          (fun h ↦ hno_u e₁ h₁ (h ▸ hx₁)) (fun h ↦ hno_v e₁ h₁ (h ▸ hx₁))
      · exact hM_12.2 h₁ h₂ hne
  have hcard_tot : M_tot.card = (joinByEdge C H u v).maxMatchingSize := by
    have h22 := lemma_2_2 C H u v hn heven ⟨eC⟩
    rw [Finset.card_insert_of_notMem hbr_not,
      Finset.card_union_of_disjoint (disjoint_finset_sym2_of_verts hdisj₁₂),
      Finset.card_map, Finset.card_map, hcard_P, hmP, hcard_H, h22, hmC]
    obtain ⟨k, hk⟩ := heven; omega
  exact lemma_3_7_b hn eC φ_C φ_H u v z hopt hM_tot hcard_tot (Finset.mem_insert_self _ _)

/-- **Lemma 3.7(d)**: `m(H + u) = m(H)`, where `H + u` is the induced subgraph
of `C + uv + H` on `V(H) ∪ {u}`. -/
theorem lemma_3_7_d {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z))
    [Fintype (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))] :
    ((joinByEdge C H u v).induce
      (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))).maxMatchingSize =
      H.maxMatchingSize := by
  classical
  let S_K : Set (V₁ ⊕ V₂) := insert (Sum.inl u) (Set.range Sum.inr)
  let K := (joinByEdge C H u v).induce S_K
  let embH : H ↪g K :=
    ⟨⟨fun y ↦ ⟨Sum.inr y, Or.inr ⟨y, rfl⟩⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩,
      fun {_ _} ↦ joinByEdge_adj_inr_inr C H u v _ _⟩
  have hle_lower : H.maxMatchingSize ≤ K.maxMatchingSize := by
    obtain ⟨M_H, hM_H, hcard_H⟩ := H.exists_isMatchingSet_card_eq_maxMatchingSize
    simpa [hcard_H] using (isMatchingSet_map_emb embH hM_H).card_le_maxMatchingSize
  let uK : S_K := ⟨Sum.inl u, Or.inl rfl⟩
  let vK : S_K := ⟨Sum.inr v, Or.inr ⟨v, rfl⟩⟩
  have h_compl_iso : K.induce ({uK}ᶜ : Set S_K) ≃g H :=
    { toFun := fun ⟨⟨x, hx⟩, hxu⟩ ↦ match x with
        | .inl _ => False.elim <| by
            rcases hx with hw | ⟨_, hc⟩
            · exact hxu (Subtype.ext hw)
            · cases hc
        | .inr y => y
      invFun := fun y ↦ ⟨⟨Sum.inr y, Or.inr ⟨y, rfl⟩⟩, fun h ↦ by cases congrArg Subtype.val h⟩
      left_inv := fun ⟨⟨x, hx⟩, hxu⟩ ↦ by
        rcases x with w | y
        · rcases hx with hw | ⟨_, hc⟩
          · exact absurd (Subtype.ext hw) hxu
          · cases hc
        · rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨⟨x₁, hx₁⟩, h₁⟩ ⟨⟨x₂, hx₂⟩, h₂⟩
        rcases x₁ with w₁ | y₁
        · rcases hx₁ with hw₁ | ⟨_, hc⟩
          · exact absurd (Subtype.ext hw₁) h₁
          · cases hc
        · rcases x₂ with w₂ | y₂
          · rcases hx₂ with hw₂ | ⟨_, hc⟩
            · exact absurd (Subtype.ext hw₂) h₂
            · cases hc
          · simp [K] }
  obtain ⟨M, hM, hcard⟩ := K.exists_isMatchingSet_card_eq_maxMatchingSize
  by_cases hhit : ∃ e ∈ M, uK ∈ e
  · obtain ⟨e₀, he₀, hu₀⟩ := hhit
    have he₀_eq : e₀ = s(uK, vK) := by
      obtain ⟨⟨a, b⟩, hab_eq⟩ := Quot.exists_rep e₀
      change s(a, b) = e₀ at hab_eq
      rw [← hab_eq] at he₀ hu₀
      have hadj : K.Adj a b := hM.1 he₀
      have hother : ∀ {w : S_K}, K.Adj uK w → w = vK := fun {w} hwu ↦ by
        rcases w with ⟨x | y, hx⟩
        · rcases hx with hw | ⟨_, hc⟩
          · exact absurd (Subtype.ext hw.symm) hwu.ne
          · cases hc
        · have hadj' : (joinByEdge C H u v).Adj (.inl u) (.inr y) := hwu
          obtain ⟨_, rfl⟩ := (joinByEdge_adj_inl_inr C H u v u y).mp hadj'
          rfl
      rcases Sym2.mem_iff.mp hu₀ with rfl | rfl
      · rw [← hab_eq, hother hadj]
      · rw [← hab_eq, Sym2.eq_swap, hother hadj.symm]
    subst he₀_eq
    let M' := M.erase s(uK, vK)
    have hM' : K.IsMatchingSet (M' : Set (Sym2 S_K)) :=
      ⟨fun _ h ↦ hM.1 (Finset.mem_erase.mp h).2,
        fun _ h₁ _ h₂ ↦ hM.2 (Finset.mem_erase.mp h₁).2 (Finset.mem_erase.mp h₂).2⟩
    have hno_uv : ∀ e ∈ M', uK ∉ e ∧ vK ∉ e := fun e he ↦
      ⟨fun hu_e ↦ (Finset.mem_erase.mp he).1
          (hM.eq_of_mem (Finset.mem_erase.mp he).2 he₀ hu_e (Sym2.mem_mk_left _ _)),
       fun hv_e ↦ (Finset.mem_erase.mp he).1
          (hM.eq_of_mem (Finset.mem_erase.mp he).2 he₀ hv_e (Sym2.mem_mk_right _ _))⟩
    let g := mapSym2Emb embH.toEmbedding
    let M_H : Finset (Sym2 V₂) := Finset.univ.filter fun e ↦ g e ∈ M'
    have hM_H : H.IsMatchingSet (M_H : Set (Sym2 V₂)) :=
      ⟨fun e he ↦ by
          induction e using Sym2.ind
          exact embH.map_rel_iff.mp (hM'.1 (Finset.mem_filter.mp he).2),
       fun _ he₁ _ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ Set.disjoint_left.mp
          (hM'.2 (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2 (g.injective.ne hne))
          (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩) (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)⟩
    have hcard_MH : M_H.card = M'.card := Finset.card_bij (fun e _ ↦ g e)
      (fun _ he ↦ (Finset.mem_filter.mp he).2) (fun _ _ _ _ h ↦ g.injective h) fun e he ↦ by
        obtain ⟨⟨a, b⟩, hab_eq⟩ := Quot.exists_rep e
        change s(a, b) = e at hab_eq
        have hex : ∀ x : S_K, x ∈ e → ∃ y : V₂, embH y = x := fun x hx ↦ by
          have hx_ne : x ≠ uK := fun h ↦ (hno_uv e he).1 (h ▸ hx)
          rcases x with ⟨w | y, hx'⟩
          · rcases hx' with hw | ⟨_, hc⟩
            · exact absurd (Subtype.ext hw) hx_ne
            · cases hc
          · exact ⟨y, rfl⟩
        obtain ⟨a', ha'⟩ := hex a (hab_eq ▸ Sym2.mem_mk_left _ _)
        obtain ⟨b', hb'⟩ := hex b (hab_eq ▸ Sym2.mem_mk_right _ _)
        exact ⟨s(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [g, ha', hb', hab_eq] using he⟩, by simp [g, ha', hb', hab_eq]⟩
    have hno_v_MH : ∀ e ∈ M_H, v ∉ e := fun e he hv_e ↦
      (hno_uv (g e) (Finset.mem_filter.mp he).2).2 (Sym2.mem_map.mpr ⟨v, hv_e, rfl⟩)
    have hcard_M' : M'.card + 1 = M.card := Finset.card_erase_add_one he₀
    have hMH_le := hM_H.card_le_maxMatchingSize
    by_cases heq : M_H.card = H.maxMatchingSize
    · obtain ⟨e, he, hv_e⟩ := lemma_3_7_c hn eC φ_C φ_H u v z hopt hM_H heq
      exact absurd hv_e (hno_v_MH e he)
    · have : K.maxMatchingSize ≤ H.maxMatchingSize := by omega
      exact le_antisymm this hle_lower
  · push Not at hhit
    have _ : Fintype ({uK}ᶜ : Set S_K) := Fintype.ofFinite _
    have hle := card_le_maxMatchingSize_induce ({uK}ᶜ : Set S_K) hM
      fun e he x hx hxu ↦ hhit e he (hxu ▸ hx)
    rw [maxMatchingSize_congr h_compl_iso, hcard] at hle
    exact le_antisymm hle hle_lower

/-- **Lemma 3.7(e)**: `H^φ` is `p`-lower optimal. -/
theorem lemma_3_7_e {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z)) :
    IsPLowerOptimal φ_H := by
  classical
  have _ : Fintype ({Sum.inl u}ᶜ : Set (V₁ ⊕ V₂)) := Fintype.ofFinite _
  have _ : Fintype ({u}ᶜ : Set V₁) := Fintype.ofFinite _
  have hu_cyc : Sum.inl u ∈ cycleVertSet (joinByEdge C H u v) :=
    mem_cycleVertSet_joinByEdge_inl hn eC u u v
  have hopt_del := (lemma_3_4_a (joinByEdgeGain φ_C φ_H u v z) hu_cyc hopt).2.1
  let eqv : ({u}ᶜ : Set V₁) ⊕ V₂ ≃ ({Sum.inl u}ᶜ : Set (V₁ ⊕ V₂)) :=
    { toFun := fun
        | .inl x => ⟨Sum.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
        | .inr y => ⟨Sum.inr y, by simp⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl w => .inl ⟨w, fun h ↦ hx (congrArg Sum.inl h)⟩
        | .inr y => .inr y
      left_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl
      right_inv := fun ⟨x, _⟩ ↦ match x with
        | .inl _ => rfl
        | .inr _ => rfl }
  let iso : (C.induce ({u}ᶜ : Set V₁)) ⊕g H ≃g
      (joinByEdge C H u v).induce ({Sum.inl u}ᶜ : Set (V₁ ⊕ V₂)) :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · simp [eqv]
        · simp only [eqv, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inl_inr, sum_adj,
            iff_false, not_and]
          exact fun h ↦ absurd h a.2
        · simp only [eqv, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inr_inl, sum_adj,
            iff_false, not_and]
          exact fun _ h ↦ absurd h b.2
        · simp [eqv] }
  have hpb :
      (unitGainInduce (joinByEdgeGain φ_C φ_H u v z) ({Sum.inl u}ᶜ : Set (V₁ ⊕ V₂))).pullback
          iso.toHom =
        unitGainSum (unitGainInduce φ_C ({u}ᶜ : Set V₁)) φ_H := by
    refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
    rcases a with a | a <;> rcases b with b | b
    · have h' : (C.induce ({u}ᶜ : Set V₁)).Adj a b := hab
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      dsimp only [iso, eqv]
      rw [unitGainSum_apply_inl]
      exact (joinByEdgeGain_apply_inl_inl φ_C φ_H u v z _).trans
        ((unitGainInduce_apply φ_C ({u}ᶜ : Set V₁) h').symm)
    · cases hab
    · cases hab
    · have h' : H.Adj a b := hab
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      dsimp only [iso, eqv]
      rw [unitGainSum_apply_inr]
      exact joinByEdgeGain_apply_inr_inr φ_C φ_H u v z _
  have hopt_sum : IsPLowerOptimal (unitGainSum (unitGainInduce φ_C ({u}ᶜ : Set V₁)) φ_H) :=
    hpb ▸ (isPLowerOptimal_pullback_iso_iff iso _).mpr hopt_del
  exact (isPLowerOptimal_unitGainSum_iff _ _).mp hopt_sum |>.2

private noncomputable def cycleGraphComplIsoPath {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).induce ({u}ᶜ : Set (Fin n)) ≃g pathGraph (n - 1) := by
  let _ : NeZero n := ⟨by omega⟩
  have hpos : ∀ a : ({u}ᶜ : Set (Fin n)), 0 < (a.1 - u).val := fun a ↦
    Nat.pos_iff_ne_zero.mpr fun h0 ↦ a.2 (sub_eq_zero.mp (Fin.ext h0))
  let toFun : ({u}ᶜ : Set (Fin n)) → Fin (n - 1) :=
    fun x ↦ ⟨(x.1 - u).val - 1, by have := (x.1 - u).isLt; have := hpos x; omega⟩
  let invFun : Fin (n - 1) → ({u}ᶜ : Set (Fin n)) := fun i ↦ ⟨u + ⟨i.1 + 1, by omega⟩,
    fun hmem ↦ by have hv := congrArg Fin.val (add_eq_left.mp hmem); simp at hv⟩
  refine ⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ Subtype.ext (by
    dsimp [invFun, toFun]; have hx0 : 0 < (x - u).val := hpos ⟨x, hx⟩; have := (x - u).isLt
    rw [show (⟨(x - u).val - 1 + 1, by omega⟩ : Fin n) = x - u from Fin.ext (by dsimp; omega),
      add_sub_cancel]), fun i ↦ Fin.ext (by dsimp [invFun, toFun]; rw [add_sub_cancel_left]; simp)⟩,
    fun {x y} ↦ ?_⟩
  have hone : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hsucc : ∀ a b : ({u}ᶜ : Set (Fin n)), (toFun a).1 + 1 = (toFun b).1 ↔ b.1 = a.1 + 1 := by
    intro a b; have ha0 := hpos a; have hb0 := hpos b
    have hba : b.1 = a.1 + 1 ↔ b.1 - u = a.1 - u + 1 := by
      rw [sub_eq_iff_eq_add, add_right_comm, sub_add_cancel]
    rw [hba, Fin.ext_iff]; dsimp [toFun]; simp only [Fin.val_add, hone]
    have hlt := (a.1 - u).isLt; have hltb := (b.1 - u).isLt; constructor <;> intro h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rcases lt_or_eq_of_le (by omega : (a.1 - u).val + 1 ≤ n) with hw | hw <;>
        [rw [Nat.mod_eq_of_lt hw] at h; rw [hw, Nat.mod_self] at h] <;> omega
  exact pathGraph_adj.trans ⟨fun h ↦ show (cycleGraph n).Adj x.1 y.1 from
      h.elim (fun hxy ↦ (hsucc x y).mp hxy ▸ TauCeti.cycleGraph_adj_add_one hn x.1)
        (fun hyx ↦ ((hsucc y x).mp hyx ▸ TauCeti.cycleGraph_adj_add_one hn y.1).symm),
    fun hadj ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).elim
      (fun h ↦ Or.inl ((hsucc x y).mpr h)) (fun h ↦ Or.inr ((hsucc y x).mpr h))⟩

private lemma cycleGraphComplIsoPath_apply_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n)
    (hmem : u + 1 ∈ ({u}ᶜ : Set (Fin n))) :
    cycleGraphComplIsoPath hn u ⟨u + 1, hmem⟩ = ⟨0, by omega⟩ := by
  ext
  dsimp [cycleGraphComplIsoPath]
  rw [add_sub_cancel_left, Fin.val_one' n, Nat.mod_eq_of_lt (by omega), Nat.sub_self]

private lemma isPLowerOptimal_joinByEdge_pathGraph_odd (s : ℕ) :
    ∀ {V₂ : Type*} [Fintype V₂] [DecidableEq V₂] {H : SimpleGraph V₂} [DecidableRel H.Adj]
      (φ_P : (pathGraph (2 * s + 1)).UnitGain) (φ_H : H.UnitGain) (v : V₂) (z : Circle)
      [DecidableRel (joinByEdge (pathGraph (2 * s + 1)) H (0 : Fin (2 * s + 1)) v).Adj],
      IsPLowerOptimal (joinByEdgeGain φ_P φ_H 0 v z) →
      IsPLowerOptimal (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z) := by
  induction s with
  | zero =>
    intro V₂ _ _ H _ φ_P φ_H v z _ hopt
    classical
    let eqv : Unit ⊕ V₂ ≃ Fin (2 * 0 + 1) ⊕ V₂ :=
      { toFun := fun | .inl () => .inl 0 | .inr y => .inr y
        invFun := fun | .inl _ => .inl () | .inr y => .inr y
        left_inv := fun | .inl () => rfl | .inr _ => rfl
        right_inv := fun | .inl i => by fin_cases i; rfl | .inr _ => rfl }
    let iso : joinByEdge (⊥ : SimpleGraph Unit) H () v ≃g
        joinByEdge (pathGraph (2 * 0 + 1)) H (0 : Fin (2 * 0 + 1)) v :=
      { toEquiv := eqv
        map_rel_iff' := by
          rintro (⟨⟩ | a) (⟨⟩ | b)
          · simp [eqv]
          · simp [eqv]
          · simp [eqv]
          · simp [eqv] }
    have hpb : (joinByEdgeGain φ_P φ_H 0 v z).pullback iso.toHom =
        joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z := by
      refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
      have hab' := iso.map_rel_iff.mpr hab
      rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
      · exact absurd ((joinByEdge_adj_inl_inl _ _ _ _ _ _).mp hab) (by simp)
      · have hadj1 : (joinByEdge (pathGraph (2 * 0 + 1)) H 0 v).Adj (.inl 0) (.inr b) := hab'
        rw [UnitGain.pullback_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inl 0) (.inr b) hadj1 =
          (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
            (.inl ()) (.inr b) hab
        rw [joinByEdgeGain_apply_inl_inr, joinByEdgeGain_apply_inl_inr]
      · have hadj1 : (joinByEdge (pathGraph (2 * 0 + 1)) H 0 v).Adj (.inr a) (.inl 0) := hab'
        rw [UnitGain.pullback_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inl 0) hadj1 =
          (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
            (.inr a) (.inl ()) hab
        rw [joinByEdgeGain_apply_inr_inl, joinByEdgeGain_apply_inr_inl]
      · have hadj1 : (joinByEdge (pathGraph (2 * 0 + 1)) H 0 v).Adj (.inr a) (.inr b) := hab'
        rw [UnitGain.pullback_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inr b) hadj1 =
          (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
            (.inr a) (.inr b) hab
        rw [joinByEdgeGain_apply_inr_inr, joinByEdgeGain_apply_inr_inr]
    exact hpb ▸ (isPLowerOptimal_pullback_iso_iff iso _).mpr hopt
  | succ s ih =>
    intro V₂ _ _ H _ φ_P φ_H v z _ hopt
    classical
    let P := joinByEdge (pathGraph (2 * (s + 1) + 1)) H (0 : Fin (2 * (s + 1) + 1)) v
    let x₀ : Fin (2 * (s + 1) + 1) := ⟨2 * s + 2, by omega⟩
    let y₀ : Fin (2 * (s + 1) + 1) := ⟨2 * s + 1, by omega⟩
    let x : Fin (2 * (s + 1) + 1) ⊕ V₂ := Sum.inl x₀
    let y : Fin (2 * (s + 1) + 1) ⊕ V₂ := Sum.inl y₀
    have hxy : P.Adj x y := by
      simp [P, joinByEdge_adj_inl_inl, pathGraph_adj, x, y, x₀, y₀]
    have huniq : ∀ w : Fin (2 * (s + 1) + 1) ⊕ V₂, P.Adj x w → w = y := fun w hxw ↦ by
      rcases w with j | b
      · rw [joinByEdge_adj_inl_inl, pathGraph_adj] at hxw
        have hj := j.isLt
        dsimp [x₀] at hxw
        rcases hxw with h | h
        · omega
        · exact congrArg Sum.inl (Fin.ext (by dsimp [y₀]; omega))
      · obtain ⟨hx0, _⟩ := (joinByEdge_adj_inl_inr _ _ _ _ _ _).mp hxw
        exact absurd (congrArg Fin.val hx0) (by simp [x₀])
    have hx_pend : P.IsPendant x := by
      rw [isPendant_iff, ← P.card_neighborFinset_eq_degree]
      have hset : P.neighborFinset x = {y} := Finset.ext fun w ↦
        (P.mem_neighborFinset x w).trans ⟨fun h ↦ Finset.mem_singleton.mpr (huniq w h),
          fun h ↦ Finset.mem_singleton.mp h ▸ hxy⟩
      rw [hset, Finset.card_singleton]
    have _ : Fintype ({x, y}ᶜ : Set (Fin (2 * (s + 1) + 1) ⊕ V₂)) := Fintype.ofFinite _
    have hopt_del := (lemma_3_5 (joinByEdgeGain φ_P φ_H 0 v z) hx_pend hxy).1 hopt
    let embP : pathGraph (2 * s + 1) ↪g pathGraph (2 * (s + 1) + 1) :=
      ⟨⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, fun {a b} ↦ by
        simp only [pathGraph_adj]
        exact Iff.rfl⟩
    let eqv : Fin (2 * s + 1) ⊕ V₂ ≃ ({x, y}ᶜ : Set (Fin (2 * (s + 1) + 1) ⊕ V₂)) :=
      { toFun := fun
          | .inl i => ⟨.inl ⟨i.1, by omega⟩, fun hm ↦ by
              rcases hm with h | h <;> have hv := congrArg Fin.val (Sum.inl.inj h) <;>
                dsimp [x, y, x₀, y₀] at hv <;> omega⟩
          | .inr b => ⟨.inr b, fun hm ↦ by
              rcases hm with h | h
              · change Sum.inr b = Sum.inl x₀ at h; cases h
              · change Sum.inr b = Sum.inl y₀ at h; cases h⟩
        invFun := fun ⟨w, hw⟩ ↦ match w with
          | .inl j => .inl ⟨j.1, by
              have hxne : j ≠ x₀ := fun h ↦ hw (Or.inl (congrArg Sum.inl h))
              have hyne : j ≠ y₀ := fun h ↦ hw (Or.inr (congrArg Sum.inl h))
              have hx' : j.1 ≠ 2 * s + 2 := fun h ↦ hxne (Fin.ext h)
              have hy' : j.1 ≠ 2 * s + 1 := fun h ↦ hyne (Fin.ext h)
              omega⟩
          | .inr b => .inr b
        left_inv := fun
          | .inl i => rfl
          | .inr _ => rfl
        right_inv := fun ⟨w, _⟩ ↦ match w with
          | .inl _ => rfl
          | .inr _ => rfl }
    let iso : joinByEdge (pathGraph (2 * s + 1)) H (0 : Fin (2 * s + 1)) v ≃g
        P.induce ({x, y}ᶜ : Set (Fin (2 * (s + 1) + 1) ⊕ V₂)) :=
      { toEquiv := eqv
        map_rel_iff' := by
          rintro (a | a) (b | b)
          · simp [P, eqv, pathGraph_adj]
          · simp only [P, eqv, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inl_inr,
              Fin.ext_iff, Fin.val_zero]
          · simp only [P, eqv, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inr_inl,
              Fin.ext_iff, Fin.val_zero]
          · simp [P, eqv] }
    let φ_P' : (pathGraph (2 * s + 1)).UnitGain := φ_P.pullback embP.toHom
    have hpb :
        (unitGainInduce (joinByEdgeGain φ_P φ_H 0 v z)
            ({x, y}ᶜ : Set (Fin (2 * (s + 1) + 1) ⊕ V₂))).pullback iso.toHom =
          joinByEdgeGain φ_P' φ_H 0 v z := by
      refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
      have hab' := induce_adj.mp (iso.map_rel_iff.mpr hab)
      rcases a with a | a <;> rcases b with b | b
      · have hadj1 : P.Adj (.inl ⟨a.1, by omega⟩) (.inl ⟨b.1, by omega⟩) := hab'
        rw [UnitGain.pullback_apply, unitGainInduce_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun
            (.inl ⟨a.1, by omega⟩) (.inl ⟨b.1, by omega⟩) hadj1 =
          (joinByEdgeGain φ_P' φ_H 0 v z).toFun (.inl a) (.inl b) hab
        rw [joinByEdgeGain_apply_inl_inl, joinByEdgeGain_apply_inl_inl]
        rfl
      · have hadj1 : P.Adj (.inl ⟨a.1, by omega⟩) (.inr b) := hab'
        rw [UnitGain.pullback_apply, unitGainInduce_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inl ⟨a.1, by omega⟩) (.inr b) hadj1 =
          (joinByEdgeGain φ_P' φ_H 0 v z).toFun (.inl a) (.inr b) hab
        rw [joinByEdgeGain_apply_inl_inr, joinByEdgeGain_apply_inl_inr]
      · have hadj1 : P.Adj (.inr a) (.inl ⟨b.1, by omega⟩) := hab'
        rw [UnitGain.pullback_apply, unitGainInduce_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inl ⟨b.1, by omega⟩) hadj1 =
          (joinByEdgeGain φ_P' φ_H 0 v z).toFun (.inr a) (.inl b) hab
        rw [joinByEdgeGain_apply_inr_inl, joinByEdgeGain_apply_inr_inl]
      · have hadj1 : P.Adj (.inr a) (.inr b) := hab'
        rw [UnitGain.pullback_apply, unitGainInduce_apply]
        change (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inr b) hadj1 =
          (joinByEdgeGain φ_P' φ_H 0 v z).toFun (.inr a) (.inr b) hab
        rw [joinByEdgeGain_apply_inr_inr, joinByEdgeGain_apply_inr_inr]
    have hopt_next : IsPLowerOptimal (joinByEdgeGain φ_P' φ_H 0 v z) :=
      hpb ▸ (isPLowerOptimal_pullback_iso_iff iso _).mpr hopt_del
    exact ih φ_P' φ_H v z hopt_next

/-- **Lemma 3.7(f)**: the induced subgraph `K^φ` on `V(H) ∪ {u}` is `p`-lower
optimal. -/
theorem lemma_3_7_f {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂}
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z))
    [Fintype (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))]
    [DecidableRel ((joinByEdge C H u v).induce
      (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))).Adj] :
    IsPLowerOptimal (unitGainInduce (joinByEdgeGain φ_C φ_H u v z)
      (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))) := by
  classical
  have heven := even_of_lemma_3_7 hn eC φ_C φ_H u v z hopt
  obtain ⟨k, hk⟩ := heven
  have hk2 : 2 ≤ k := by omega
  let s : ℕ := k - 1
  have hns : n - 1 = 2 * s + 1 := by omega
  let _ : NeZero n := ⟨by omega⟩
  let i₀ := eC u
  let i₂ := i₀ - 1
  let u₂ := eC.symm i₂
  have hu₂_cyc : Sum.inl u₂ ∈ cycleVertSet (joinByEdge C H u v) :=
    mem_cycleVertSet_joinByEdge_inl hn eC u u₂ v
  have _ : Fintype ({Sum.inl u₂}ᶜ : Set (V₁ ⊕ V₂)) := Fintype.ofFinite _
  have hopt_del := (lemma_3_4_a (joinByEdgeGain φ_C φ_H u v z) hu₂_cyc hopt).2.1
  have hu_ne_u₂ : u ≠ u₂ := fun h ↦ by
    have heq : i₀ = i₂ := by simpa [i₀, u₂] using congrArg eC h
    have h1 : (1 : Fin n) = 0 := sub_eq_self.mp heq.symm
    have hval := congrArg Fin.val h1
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero] at hval
    omega
  let eCu₂ : C.induce ({u₂}ᶜ : Set V₁) ≃g (cycleGraph n).induce ({i₂}ᶜ : Set (Fin n)) :=
    ⟨⟨fun ⟨x, hx⟩ ↦ ⟨eC x, fun h ↦ hx (eC.symm_apply_apply x ▸ congrArg eC.symm h)⟩,
      fun ⟨y, hy⟩ ↦ ⟨eC.symm y, fun h ↦ hy (by simpa [u₂] using congrArg eC h)⟩,
      fun _ ↦ Subtype.ext (eC.symm_apply_apply _), fun _ ↦ Subtype.ext (eC.apply_symm_apply _)⟩,
      eC.map_rel_iff⟩
  let eP₀ := eCu₂.trans (cycleGraphComplIsoPath hn i₂)
  let eCast : pathGraph (n - 1) ≃g pathGraph (2 * s + 1) :=
    { toFun := fun i ↦ ⟨i.1, by omega⟩
      invFun := fun i ↦ ⟨i.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp [pathGraph_adj] }
  let eP : C.induce ({u₂}ᶜ : Set V₁) ≃g pathGraph (2 * s + 1) := eP₀.trans eCast
  have heP_u : eP ⟨u, hu_ne_u₂⟩ = 0 := by
    ext
    have hi₀_eq : i₀ = i₂ + 1 := (sub_add_cancel i₀ 1).symm
    have hi_mem : i₂ + 1 ∈ ({i₂}ᶜ : Set (Fin n)) := by
      rw [← hi₀_eq]; exact fun h ↦ hu_ne_u₂ (by simpa [i₀, u₂] using congrArg eC.symm h)
    have h1 := cycleGraphComplIsoPath_apply_add_one hn i₂ hi_mem
    have h2 : eCu₂ ⟨u, hu_ne_u₂⟩ = ⟨i₂ + 1, hi_mem⟩ := Subtype.ext hi₀_eq
    change (eCast ((cycleGraphComplIsoPath hn i₂) (eCu₂ ⟨u, hu_ne_u₂⟩))).val = 0
    rw [h2, h1]; rfl
  let eqvP : Fin (2 * s + 1) ⊕ V₂ ≃ ({Sum.inl u₂}ᶜ : Set (V₁ ⊕ V₂)) :=
    { toFun := fun
        | .inl i => ⟨.inl (eP.symm i).1, fun h ↦ (eP.symm i).2 (Sum.inl.inj h)⟩
        | .inr b => ⟨.inr b, by simp⟩
      invFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl x => .inl (eP ⟨x, fun h ↦ hw (congrArg Sum.inl h)⟩)
        | .inr b => .inr b
      left_inv := fun
        | .inl i => by simp
        | .inr _ => rfl
      right_inv := fun ⟨w, _⟩ ↦ match w with
        | .inl _ => by simp
        | .inr _ => rfl }
  let isoP : joinByEdge (pathGraph (2 * s + 1)) H (0 : Fin (2 * s + 1)) v ≃g
      (joinByEdge C H u v).induce ({Sum.inl u₂}ᶜ : Set (V₁ ⊕ V₂)) :=
    { toEquiv := eqvP
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · exact (joinByEdge_adj_inl_inl _ _ _ _ _ _).trans
            (eP.symm.map_rel_iff.trans (joinByEdge_adj_inl_inl _ _ _ _ _ _).symm)
        · simp only [eqvP, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inl_inr]
          refine ⟨fun ⟨ha, hb⟩ ↦ ⟨?_, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨?_, hb⟩⟩
          · have : eP.symm a = ⟨u, hu_ne_u₂⟩ := Subtype.ext ha
            simpa [heP_u] using congrArg eP this
          · subst ha; rw [← heP_u, eP.symm_apply_apply]
        · simp only [eqvP, Equiv.coe_fn_mk, induce_adj, joinByEdge_adj_inr_inl]
          refine ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, ?_⟩⟩
          · have : eP.symm b = ⟨u, hu_ne_u₂⟩ := Subtype.ext hb
            simpa [heP_u] using congrArg eP this
          · subst hb; rw [← heP_u, eP.symm_apply_apply]
        · simp [eqvP] }
  let φ_P : (pathGraph (2 * s + 1)).UnitGain :=
    (unitGainInduce φ_C ({u₂}ᶜ : Set V₁)).pullback eP.symm.toHom
  have hpb1 :
      (unitGainInduce (joinByEdgeGain φ_C φ_H u v z)
          ({Sum.inl u₂}ᶜ : Set (V₁ ⊕ V₂))).pullback isoP.toHom =
        joinByEdgeGain φ_P φ_H 0 v z := by
    refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
    have hab' := induce_adj.mp (isoP.map_rel_iff.mpr hab)
    rcases a with a | a <;> rcases b with b | b
    · have hadj1 : (joinByEdge C H u v).Adj (.inl (eP.symm a).1) (.inl (eP.symm b).1) := hab'
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      change (joinByEdgeGain φ_C φ_H u v z).toFun
          (.inl (eP.symm a).1) (.inl (eP.symm b).1) hadj1 =
        (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inl a) (.inl b) hab
      rw [joinByEdgeGain_apply_inl_inl, joinByEdgeGain_apply_inl_inl]
      dsimp only [φ_P]
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      rfl
    · have hadj1 : (joinByEdge C H u v).Adj (.inl (eP.symm a).1) (.inr b) := hab'
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      change (joinByEdgeGain φ_C φ_H u v z).toFun (.inl (eP.symm a).1) (.inr b) hadj1 =
        (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inl a) (.inr b) hab
      rw [joinByEdgeGain_apply_inl_inr, joinByEdgeGain_apply_inl_inr]
    · have hadj1 : (joinByEdge C H u v).Adj (.inr a) (.inl (eP.symm b).1) := hab'
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      change (joinByEdgeGain φ_C φ_H u v z).toFun (.inr a) (.inl (eP.symm b).1) hadj1 =
        (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inl b) hab
      rw [joinByEdgeGain_apply_inr_inl, joinByEdgeGain_apply_inr_inl]
    · have hadj1 : (joinByEdge C H u v).Adj (.inr a) (.inr b) := hab'
      rw [UnitGain.pullback_apply, unitGainInduce_apply]
      change (joinByEdgeGain φ_C φ_H u v z).toFun (.inr a) (.inr b) hadj1 =
        (joinByEdgeGain φ_P φ_H 0 v z).toFun (.inr a) (.inr b) hab
      rw [joinByEdgeGain_apply_inr_inr, joinByEdgeGain_apply_inr_inr]
  have hopt_P : IsPLowerOptimal (joinByEdgeGain φ_P φ_H 0 v z) :=
    hpb1 ▸ (isPLowerOptimal_pullback_iso_iff isoP _).mpr hopt_del
  have hopt_bot := isPLowerOptimal_joinByEdge_pathGraph_odd s φ_P φ_H v z hopt_P
  let S_K : Set (V₁ ⊕ V₂) := insert (Sum.inl u) (Set.range Sum.inr)
  let eqvK : S_K ≃ Unit ⊕ V₂ :=
    { toFun := fun ⟨x, _⟩ ↦ match x with
        | .inl _ => .inl ()
        | .inr y => .inr y
      invFun := fun
        | .inl () => ⟨.inl u, Or.inl rfl⟩
        | .inr y => ⟨.inr y, Or.inr ⟨y, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with w | y
        · rcases hx with hw | ⟨_, hc⟩
          · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj hw.symm))
          · cases hc
        · rfl
      right_inv := fun
        | .inl () => rfl
        | .inr _ => rfl }
  let isoK : (joinByEdge C H u v).induce S_K ≃g
      joinByEdge (⊥ : SimpleGraph Unit) H () v :=
    { toEquiv := eqvK
      map_rel_iff' := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        rcases x₁ with w₁ | y₁
        · rcases hx₁ with hw₁ | ⟨_, hc⟩
          · have hw1 : w₁ = u := Sum.inl.inj hw₁
            rcases x₂ with w₂ | y₂
            · rcases hx₂ with hw₂ | ⟨_, hc⟩
              · have hw2 : w₂ = u := Sum.inl.inj hw₂
                simp [eqvK, hw1, hw2]
              · cases hc
            · simp [eqvK, hw1]
          · cases hc
        · rcases x₂ with w₂ | y₂
          · rcases hx₂ with hw₂ | ⟨_, hc⟩
            · have hw2 : w₂ = u := Sum.inl.inj hw₂
              simp [eqvK, hw2]
            · cases hc
          · simp [eqvK] }
  have hpb2 : (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).pullback
        isoK.toHom =
      unitGainInduce (joinByEdgeGain φ_C φ_H u v z) S_K := by
    refine UnitGain.ext_apply_iff.mpr fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hab ↦ ?_
    have hab' := induce_adj.mp hab
    rcases x₁ with w₁ | y₁
    · rcases hx₁ with hw₁ | ⟨_, hc⟩
      · obtain rfl := (Sum.inl.inj hw₁).symm
        rcases x₂ with w₂ | y₂
        · rcases hx₂ with hw₂ | ⟨_, hc⟩
          · obtain rfl := (Sum.inl.inj hw₂).symm
            exact absurd (show C.Adj u u from (joinByEdge_adj_inl_inl C H u v u u).mp hab)
              (C.loopless.irrefl u)
          · cases hc
        · have hadj1 : (joinByEdge C H u v).Adj (.inl u) (.inr y₂) := hab'
          rw [UnitGain.pullback_apply, unitGainInduce_apply]
          change (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
              (.inl ()) (.inr y₂) _ =
            (joinByEdgeGain φ_C φ_H u v z).toFun (.inl u) (.inr y₂) hadj1
          rw [joinByEdgeGain_apply_inl_inr, joinByEdgeGain_apply_inl_inr]
      · cases hc
    · rcases x₂ with w₂ | y₂
      · rcases hx₂ with hw₂ | ⟨_, hc⟩
        · obtain rfl := (Sum.inl.inj hw₂).symm
          have hadj1 : (joinByEdge C H u v).Adj (.inr y₁) (.inl u) := hab'
          rw [UnitGain.pullback_apply, unitGainInduce_apply]
          change (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
              (.inr y₁) (.inl ()) _ =
            (joinByEdgeGain φ_C φ_H u v z).toFun (.inr y₁) (.inl u) hadj1
          rw [joinByEdgeGain_apply_inr_inl, joinByEdgeGain_apply_inr_inl]
        · cases hc
      · have hadj1 : (joinByEdge C H u v).Adj (.inr y₁) (.inr y₂) := hab'
        rw [UnitGain.pullback_apply, unitGainInduce_apply]
        change (joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z).toFun
            (.inr y₁) (.inr y₂) _ =
          (joinByEdgeGain φ_C φ_H u v z).toFun (.inr y₁) (.inr y₂) hadj1
        rw [joinByEdgeGain_apply_inr_inr, joinByEdgeGain_apply_inr_inr]
  exact hpb2 ▸ (isPLowerOptimal_pullback_iso_iff isoK _).mpr hopt_bot

/-- **Lemma 3.7**: combined pendant-cycle reduction statement (a)–(f) for a
`p`-lower optimal graph obtained by joining a cycle `C` of order `n ≥ 3` by an edge `uv` to `H`
(generalizing Lu–Wu by deriving `PairwiseDisjointCycles H` from optimality). -/
theorem lemma_3_7 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {C : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    [DecidableRel (joinByEdge C H u v).Adj]
    (hopt : IsPLowerOptimal (joinByEdgeGain φ_C φ_H u v z))
    [Fintype (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))]
    [DecidableRel ((joinByEdge C H u v).induce
      (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))).Adj] :
    (∀ γ : SimpleCycle (joinByEdge C H u v),
        cycleType (joinByEdgeGain φ_C φ_H u v z) γ = .typeA) ∧
      (∀ M : Finset (Sym2 (V₁ ⊕ V₂)),
        (joinByEdge C H u v).IsMatchingSet (M : Set (Sym2 (V₁ ⊕ V₂))) →
        M.card = (joinByEdge C H u v).maxMatchingSize → s(Sum.inl u, Sum.inr v) ∉ M) ∧
      (∀ M_H : Finset (Sym2 V₂), H.IsMatchingSet (M_H : Set (Sym2 V₂)) →
        M_H.card = H.maxMatchingSize → ∃ e ∈ M_H, v ∈ e) ∧
      ((joinByEdge C H u v).induce
        (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))).maxMatchingSize =
          H.maxMatchingSize ∧
      IsPLowerOptimal φ_H ∧
      IsPLowerOptimal (unitGainInduce (joinByEdgeGain φ_C φ_H u v z)
        (insert (Sum.inl u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)))) :=
  ⟨lemma_3_7_a φ_C φ_H u v z hopt,
   fun _ hM hcard ↦ lemma_3_7_b hn eC φ_C φ_H u v z hopt hM hcard,
   fun _ hM hcard ↦ lemma_3_7_c hn eC φ_C φ_H u v z hopt hM hcard,
   lemma_3_7_d hn eC φ_C φ_H u v z hopt,
   lemma_3_7_e hn eC φ_C φ_H u v z hopt,
   lemma_3_7_f hn eC φ_C φ_H u v z hopt⟩

end Lemma37

end Papers.arxiv_2108_01443
