module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.Rotation
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeEdgeSides
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Recursive Balanced-Cut 2-Approximation on Trees

This module formalizes Lemma `lemma:halfnless` (`main.tex:628-678`) and Theorem `thm:upperbound`
(`main.tex:682-690`) of `arXiv:2105.12093` under standard Lean axioms.

## Main results

* `dcValue_edgeSide_add_max_le_of_balanced`, `two_mul_dcValue_edgeSide_add_card_le_of_balanced`:
  Lemma (`lemma:halfnless`, `main.tex:628-678`), for any tree `G` and balanced edge `e = uv`,
  `DC-value(G_u) + DC-value(G_v) + max(|G_u|, |G_v|) ≤ DC-value(G)` and
  `2 * (DC-value(G_u) + DC-value(G_v)) + |V| ≤ 2 * DC-value(G)`.
* `isBalancedEdge_iso`: graph isomorphism preserves `IsBalancedEdge`.
* `dcCost_balanced_le_two_mul_dcValue`: Theorem (`thm:upperbound`, `main.tex:682-690`), for any
  tree `G` and balanced clustering tree `T̂`, `DC-cost(G, T̂) ≤ 2 * DC-value(G)`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

private lemma card_coe_finset {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  simp

/-! ### Lemma `lemma:halfnless` (`main.tex:628-678`) -/

/-- Strong-induction worker for Lemma `lemma:halfnless`. -/
private lemma dcValue_edgeSide_add_max_le_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} (_ : Fintype.card V = n)
      (_ : G.IsTree) {u v : V} (_ : G.Adj u v) (_ : IsBalancedEdge G s(u, v)),
      dcValue (G.induce (edgeSide G u v : Set V)) +
        dcValue (G.induce (edgeSide G v u : Set V)) +
        max (edgeSide G u v).card (edgeSide G v u).card ≤ dcValue G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hTree u v huv hbal
    classical
    have : Nonempty V := hTree.connected.nonempty
    obtain ⟨T, hopt⟩ := exists_isOptimalClusteringTree G
    cases T with
    | leaf w =>
      have hu := hopt.isClusteringTree.mem_leafList u
      have hv := hopt.isClusteringTree.mem_leafList v
      simp only [BinTree.leafList_leaf, List.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv.ne
    | node L R =>
      obtain ⟨x, y, hxy, _, _, hroot_eq⟩ := dcValue_eq_add_of_optimal_root hTree hopt
      by_cases hef : s(u, v) = s(x, y)
      · rw [Sym2.eq_iff] at hef
        have hc := card_edgeSide_add hTree huv
        rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · omega
        · rw [add_comm (dcValue (G.induce (edgeSide G u v : Set V)))]
          omega
      · have hsame : (u ∈ edgeSide G x y ∧ v ∈ edgeSide G x y) ∨
            (u ∈ edgeSide G y x ∧ v ∈ edgeSide G y x) := by
          have hdisj := edgeSide_disjoint hTree hxy
          have hcov := edgeSide_union_eq_univ (u := x) (v := y) hTree
          obtain ⟨p, _, huniq⟩ := existsUnique_cutEdge_of_isTree_connected_partition hTree
            (edgeSide_nonempty G x y) (edgeSide_nonempty G y x) hdisj hcov
            (edgeSide_connected x y) (edgeSide_connected y x)
          have hp_eq : p = (x, y) := (huniq (x, y)
            ⟨self_mem_edgeSide G x y, self_mem_edgeSide G y x, hxy⟩).symm
          rcases mem_edgeSide_or_mem_edgeSide hTree (u := x) (v := y) u with hu1 | hu2 <;>
            rcases mem_edgeSide_or_mem_edgeSide hTree (u := x) (v := y) v with hv1 | hv2
          · exact Or.inl ⟨hu1, hv1⟩
          · have := (huniq (u, v) ⟨hu1, hv2, huv⟩).trans hp_eq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact absurd rfl hef
          · have := (huniq (v, u) ⟨hv1, hu2, huv.symm⟩).trans hp_eq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; exact absurd Sym2.eq_swap hef
          · exact Or.inr ⟨hu2, hv2⟩
        have horiented : ∀ {a b p q : V}, G.Adj a b → G.Adj p q →
            IsBalancedEdge G s(a, b) → s(a, b) ≠ s(p, q) →
            dcValue G = dcValue (G.induce (edgeSide G p q : Set V)) +
              dcValue (G.induce (edgeSide G q p : Set V)) + Fintype.card V →
            a ∈ edgeSide G q p → b ∈ edgeSide G q p →
            edgeSide G p q ⊆ edgeSide G a b →
            dcValue (G.induce (edgeSide G a b : Set V)) +
              dcValue (G.induce (edgeSide G b a : Set V)) +
              max (edgeSide G a b).card (edgeSide G b a).card ≤ dcValue G := by
          intro a b p q hab hpq hbal_ab hne_ab hroot_pq haq hbq hpa
          set Gp := edgeSide G p q
          set Gq := edgeSide G q p
          set Ga := edgeSide G a b
          set Gb := edgeSide G b a
          set Saq := Ga ∩ Gq
          have hdisj_pq : Disjoint Gp Gq := edgeSide_disjoint hTree hpq
          have hdisj_ab : Disjoint Ga Gb := edgeSide_disjoint hTree hab
          have hcov_pq : Gp ∪ Gq = Finset.univ := edgeSide_union_eq_univ (u := p) (v := q) hTree
          have hcov_ab : Ga ∪ Gb = Finset.univ := edgeSide_union_eq_univ (u := a) (v := b) hTree
          have hGb_sub_Gq : Gb ⊆ Gq := by
            intro w hw
            rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with hwp | hwq
            · exact absurd hw (Finset.disjoint_left.mp hdisj_ab (hpa hwp))
            · exact hwq
          have hGa_eq : Ga = Gp ∪ Saq := by
            ext w
            simp only [Finset.mem_union, Finset.mem_inter, Saq]
            constructor
            · intro hwa
              rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with hwp | hwq
              · exact Or.inl hwp
              · exact Or.inr ⟨hwa, hwq⟩
            · rintro (hwp | ⟨hwa, _⟩)
              · exact hpa hwp
              · exact hwa
          have hGq_eq : Gq = Saq ∪ Gb := by
            ext w
            simp only [Finset.mem_union, Finset.mem_inter, Saq]
            constructor
            · intro hwq
              rcases Finset.mem_union.mp (hcov_ab ▸ Finset.mem_univ w) with hwa | hwb
              · exact Or.inl ⟨hwa, hwq⟩
              · exact Or.inr hwb
            · rintro (⟨_, hwq⟩ | hwb)
              · exact hwq
              · exact hGb_sub_Gq hwb
          have hdisj_p_aq : Disjoint Gp Saq := by
            rw [Finset.disjoint_left]
            intro w hwp hwaq
            exact Finset.disjoint_left.mp hdisj_pq hwp (Finset.mem_inter.mp hwaq).2
          have hdisj_aq_b : Disjoint Saq Gb := by
            rw [Finset.disjoint_left]
            intro w hwaq hwb
            exact Finset.disjoint_left.mp hdisj_ab (Finset.mem_inter.mp hwaq).1 hwb
          have hcard_Ga : Ga.card = Gp.card + Saq.card := by
            rw [hGa_eq, Finset.card_union_of_disjoint hdisj_p_aq]
          have hcard_Gq : Gq.card = Saq.card + Gb.card := by
            rw [hGq_eq, Finset.card_union_of_disjoint hdisj_aq_b]
          have hcard_tot : Gp.card + Saq.card + Gb.card = Fintype.card V := by
            have hadd : Ga.card + Gb.card = Fintype.card V := card_edgeSide_add hTree hab
            omega
          have hSaq_pos : 1 ≤ Saq.card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
            ⟨self_mem_edgeSide G a b, haq⟩⟩
          have hq_in_Ga : q ∈ Ga := by
            have hp_in_Ga : p ∈ Ga := hpa (self_mem_edgeSide G p q)
            have hne_sym : s(p, q) ≠ s(a, b) := Ne.symm hne_ab
            have hpq_del : (G.deleteEdges {s(a, b)}).Adj p q :=
              deleteEdges_adj.mpr ⟨hpq, by simpa [Set.mem_singleton_iff] using hne_sym⟩
            exact mem_edgeSide_iff.mpr ((mem_edgeSide_iff.mp hp_in_Ga).trans hpq_del.reachable)
          have hGa_conn := edgeSide_connected (G := G) a b
          have hGa_tree := edgeSide_isTree hTree a b
          have hGq_conn := edgeSide_connected (G := G) q p
          have hGq_tree := edgeSide_isTree hTree q p
          have hp_in_Ga : p ∈ Ga := hpa (self_mem_edgeSide G p q)
          have hGa_split : dcValue (G.induce (Ga : Set V)) ≤
              dcValue (G.induce (Gp : Set V)) + dcValue (G.induce (Saq : Set V)) + Ga.card := by
            have h1 := dcValue_le_add_edgeSide hGa_tree
              (u := ⟨p, hp_in_Ga⟩) (v := ⟨q, hq_in_Ga⟩) hpq
            have hGp_iso : (G.induce (Ga : Set V)).induce
                (edgeSide (G.induce (Ga : Set V)) ⟨p, hp_in_Ga⟩ ⟨q, hq_in_Ga⟩ : Set (Ga : Set V)) ≃g
                G.induce (Gp : Set V) :=
              (edgeSideInduceIso hTree hGa_conn hp_in_Ga hq_in_Ga hpq).trans
                (by
                  have heq : Gp ∩ Ga = Gp := Finset.inter_eq_left.mpr hpa
                  exact { toFun := fun z => ⟨z.1, heq ▸ z.2⟩
                          invFun := fun z => ⟨z.1, heq.symm ▸ z.2⟩
                          left_inv := fun _ => Subtype.ext rfl
                          right_inv := fun _ => Subtype.ext rfl
                          map_rel_iff' := Iff.rfl })
            have hSaq_iso : (G.induce (Ga : Set V)).induce
                (edgeSide (G.induce (Ga : Set V)) ⟨q, hq_in_Ga⟩ ⟨p, hp_in_Ga⟩ : Set (Ga : Set V)) ≃g
                G.induce (Saq : Set V) :=
              (edgeSideInduceIso hTree hGa_conn hq_in_Ga hp_in_Ga hpq.symm).trans
                (by
                  have heq : Gq ∩ Ga = Saq := Finset.inter_comm _ _
                  exact { toFun := fun z => ⟨z.1, heq ▸ z.2⟩
                          invFun := fun z => ⟨z.1, heq.symm ▸ z.2⟩
                          left_inv := fun _ => Subtype.ext rfl
                          right_inv := fun _ => Subtype.ext rfl
                          map_rel_iff' := Iff.rfl })
            rw [dcValue_iso hGp_iso, dcValue_iso hSaq_iso, card_coe_finset] at h1
            exact h1
          set H := G.induce (Gq : Set V)
          let aq : (Gq : Set V) := ⟨a, haq⟩
          let bq : (Gq : Set V) := ⟨b, hbq⟩
          have habH : H.Adj aq bq := hab
          have hSaq_iso' : H.induce (edgeSide H aq bq : Set (Gq : Set V)) ≃g
              G.induce (Saq : Set V) :=
            edgeSideInduceIso hTree hGq_conn haq hbq hab
          have hGb_iso' : H.induce (edgeSide H bq aq : Set (Gq : Set V)) ≃g
              G.induce (Gb : Set V) :=
            (edgeSideInduceIso hTree hGq_conn hbq haq hab.symm).trans
              (by
                have heq : Gb ∩ Gq = Gb := Finset.inter_eq_left.mpr hGb_sub_Gq
                exact { toFun := fun z => ⟨z.1, heq ▸ z.2⟩
                        invFun := fun z => ⟨z.1, heq.symm ▸ z.2⟩
                        left_inv := fun _ => Subtype.ext rfl
                        right_inv := fun _ => Subtype.ext rfl
                        map_rel_iff' := Iff.rfl })
          have hcard_aq : (edgeSide H aq bq).card = Saq.card := by
            have := Fintype.card_congr hSaq_iso'.toEquiv
            simpa only [card_coe_finset] using this
          have hcard_bq : (edgeSide H bq aq).card = Gb.card := by
            have := Fintype.card_congr hGb_iso'.toEquiv
            simpa only [card_coe_finset] using this
          have hGq_lt : Fintype.card (Gq : Set V) < n := by
            rw [card_coe_finset]
            have hGp_pos : 1 ≤ Gp.card := Finset.card_pos.mpr (edgeSide_nonempty G p q)
            omega
          let η : ℕ := if IsBalancedEdge H s(aq, bq) then max Saq.card Gb.card
            else min Saq.card Gb.card
          have hGq_bound : dcValue (G.induce (Saq : Set V)) + dcValue (G.induce (Gb : Set V)) + η ≤
              dcValue H := by
            dsimp only [η]
            split_ifs with hbalH
            · have hIH := ih (Fintype.card (Gq : Set V)) hGq_lt rfl hGq_tree habH hbalH
              rwa [dcValue_iso hSaq_iso', dcValue_iso hGb_iso', hcard_aq, hcard_bq] at hIH
            · have hmin := dcValue_edgeSide_add_min_le hGq_tree habH
              rwa [dcValue_iso hSaq_iso', dcValue_iso hGb_iso', hcard_aq, hcard_bq] at hmin
          have heta : max Ga.card Gb.card ≤ Gb.card + η := by
            by_cases hle : Ga.card ≤ Gb.card
            · rw [max_eq_right hle]; omega
            · push Not at hle
              rw [max_eq_left hle.le]
              have hcomp_pq := (isBalancedEdge_iff.mp hbal_ab).2 s(p, q) hpq
              rw [cutMaxCompSize_eq_max_edgeSide hTree a b,
                cutMaxCompSize_eq_max_edgeSide hTree p q] at hcomp_pq
              change max Ga.card Gb.card ≤ max Gp.card Gq.card at hcomp_pq
              have hGp_le_Gb : Gp.card ≤ Gb.card := by omega
              by_cases hSaq_le : Saq.card ≤ Gb.card
              · have hmin_le : min Saq.card Gb.card ≤ η := by
                  dsimp only [η]; split_ifs <;> omega
                omega
              · push Not at hSaq_le
                have hbalH : IsBalancedEdge H s(aq, bq) := by
                  rw [isBalancedEdge_iff]
                  refine ⟨habH, fun eH heH => ?_⟩
                  cases eH using Sym2.ind with
                  | _ c d =>
                    have hcdH : H.Adj c d := heH
                    have hcdG : G.Adj c.1 d.1 := hcdH
                    rw [cutMaxCompSize_eq_max_edgeSide hGq_tree aq bq, hcard_aq, hcard_bq,
                      cutMaxCompSize_eq_max_edgeSide hGq_tree c d]
                    have hc_not_Gp : c.1 ∉ Gp := Finset.disjoint_right.mp hdisj_pq c.2
                    have hcomp_cd := (isBalancedEdge_iff.mp hbal_ab).2 s(c.1, d.1) hcdG
                    rw [cutMaxCompSize_eq_max_edgeSide hTree a b,
                      cutMaxCompSize_eq_max_edgeSide hTree c.1 d.1] at hcomp_cd
                    change max Ga.card Gb.card ≤
                      max (edgeSide G c.1 d.1).card (edgeSide G d.1 c.1).card at hcomp_cd
                    have hcard_c : (edgeSide H c d).card = (edgeSide G c.1 d.1 ∩ Gq).card := by
                      have := Fintype.card_congr
                        (edgeSideInduceIso hTree hGq_conn c.2 d.2 hcdG).toEquiv
                      simpa only [card_coe_finset] using this
                    have hcard_d : (edgeSide H d c).card = (edgeSide G d.1 c.1 ∩ Gq).card := by
                      have := Fintype.card_congr
                        (edgeSideInduceIso hTree hGq_conn d.2 c.2 hcdG.symm).toEquiv
                      simpa only [card_coe_finset] using this
                    rw [hcard_c, hcard_d]
                    rcases connected_subset_edgeSide hTree (u := c.1) (v := d.1)
                        (edgeSide_connected p q) (Or.inl hc_not_Gp) with hGp_c | hGp_d
                    · have hsplit : (edgeSide G c.1 d.1).card =
                          Gp.card + (edgeSide G c.1 d.1 ∩ Gq).card := by
                        have hu : edgeSide G c.1 d.1 = Gp ∪ (edgeSide G c.1 d.1 ∩ Gq) := by
                          ext w; simp only [Finset.mem_union, Finset.mem_inter]
                          constructor
                          · intro hw
                            rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr ⟨hw, h2⟩
                          · rintro (h1 | ⟨h2, _⟩)
                            · exact hGp_c h1
                            · exact h2
                        have hd : Disjoint Gp (edgeSide G c.1 d.1 ∩ Gq) :=
                          hdisj_pq.mono_right Finset.inter_subset_right
                        have hc1 := congrArg Finset.card hu
                        rwa [Finset.card_union_of_disjoint hd] at hc1
                      have hd_sub : edgeSide G d.1 c.1 ⊆ Gq := by
                        intro w hw
                        rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with h1 | h2
                        · exact absurd hw (Finset.disjoint_left.mp (edgeSide_disjoint hTree hcdG)
                            (hGp_c h1))
                        · exact h2
                      have hd_eq : (edgeSide G d.1 c.1 ∩ Gq).card = (edgeSide G d.1 c.1).card := by
                        rw [Finset.inter_eq_left.mpr hd_sub]
                      omega
                    · have hsplit : (edgeSide G d.1 c.1).card =
                          Gp.card + (edgeSide G d.1 c.1 ∩ Gq).card := by
                        have hu : edgeSide G d.1 c.1 = Gp ∪ (edgeSide G d.1 c.1 ∩ Gq) := by
                          ext w; simp only [Finset.mem_union, Finset.mem_inter]
                          constructor
                          · intro hw
                            rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr ⟨hw, h2⟩
                          · rintro (h1 | ⟨h2, _⟩)
                            · exact hGp_d h1
                            · exact h2
                        have hd : Disjoint Gp (edgeSide G d.1 c.1 ∩ Gq) :=
                          hdisj_pq.mono_right Finset.inter_subset_right
                        have hc1 := congrArg Finset.card hu
                        rwa [Finset.card_union_of_disjoint hd] at hc1
                      have hc_sub : edgeSide G c.1 d.1 ⊆ Gq := by
                        intro w hw
                        rcases Finset.mem_union.mp (hcov_pq ▸ Finset.mem_univ w) with h1 | h2
                        · exact absurd (hGp_d h1) (Finset.disjoint_left.mp
                            (edgeSide_disjoint hTree hcdG) hw)
                        · exact h2
                      have hc_eq : (edgeSide G c.1 d.1 ∩ Gq).card = (edgeSide G c.1 d.1).card := by
                        rw [Finset.inter_eq_left.mpr hc_sub]
                      omega
                have heta_eq : η = max Saq.card Gb.card := by simp only [η, hbalH, ↓reduceIte]
                omega
          omega
        rcases hsame with ⟨hux, hvx⟩ | ⟨huy, hvy⟩
        · have hu_not_y : u ∉ edgeSide G y x :=
            Finset.disjoint_left.mp (edgeSide_disjoint hTree hxy) hux
          rcases connected_subset_edgeSide hTree (u := u) (v := v)
              (edgeSide_connected y x) (Or.inl hu_not_y) with hsub | hsub
          · exact horiented huv hxy.symm hbal (by rw [Sym2.eq_swap (a := y)]; exact hef)
              (by rw [hroot_eq]; omega) hux hvx hsub
          · have hres := horiented huv.symm hxy.symm (by rwa [Sym2.eq_swap])
              (by rw [Sym2.eq_swap (a := v), Sym2.eq_swap (a := y)]; exact hef)
              (by rw [hroot_eq]; omega) hvx hux hsub
            rw [add_comm (dcValue (G.induce (edgeSide G v u : Set V))), max_comm] at hres
            exact hres
        · have hu_not_x : u ∉ edgeSide G x y :=
            Finset.disjoint_right.mp (edgeSide_disjoint hTree hxy) huy
          rcases connected_subset_edgeSide hTree (u := u) (v := v)
              (edgeSide_connected x y) (Or.inl hu_not_x) with hsub | hsub
          · exact horiented huv hxy hbal hef hroot_eq huy hvy hsub
          · have hres := horiented huv.symm hxy (by rwa [Sym2.eq_swap])
              (by rw [Sym2.eq_swap (a := v)]; exact hef) hroot_eq hvy huy hsub
            rw [add_comm (dcValue (G.induce (edgeSide G v u : Set V))), max_comm] at hres
            exact hres

/-- **Lemma `lemma:halfnless` (part 1)** (`main.tex:628-631`): if `G` is a finite tree and
`e = uv ∈ E(G)` is a balanced edge, then
`DC-value(G_u) + DC-value(G_v) + max(|G_u|, |G_v|) ≤ DC-value(G)`. -/
theorem dcValue_edgeSide_add_max_le_of_balanced {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {u v : V} (huv : G.Adj u v) (hbal : IsBalancedEdge G s(u, v)) :
    dcValue (G.induce (edgeSide G u v : Set V)) +
      dcValue (G.induce (edgeSide G v u : Set V)) +
      max (edgeSide G u v).card (edgeSide G v u).card ≤ dcValue G :=
  dcValue_edgeSide_add_max_le_aux (Fintype.card V) rfl hTree huv hbal

/-- **Lemma `lemma:halfnless` (part 2)** (`main.tex:630`): if `G` is a finite tree and
`e = uv ∈ E(G)` is a balanced edge, then
`2 * (DC-value(G_u) + DC-value(G_v)) + |V| ≤ 2 * DC-value(G)`. -/
theorem two_mul_dcValue_edgeSide_add_card_le_of_balanced {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hTree : G.IsTree) {u v : V} (huv : G.Adj u v)
    (hbal : IsBalancedEdge G s(u, v)) :
    2 * (dcValue (G.induce (edgeSide G u v : Set V)) +
        dcValue (G.induce (edgeSide G v u : Set V))) + Fintype.card V ≤ 2 * dcValue G := by
  have h1 := dcValue_edgeSide_add_max_le_of_balanced hTree huv hbal
  have h2 := card_edgeSide_add hTree huv
  omega

/-! ### Theorem `thm:upperbound`: 2-Approximation Guarantee (`main.tex:682-690`) -/

/-- Graph isomorphism preserves `cutMaxCompSize`. -/
private lemma cutMaxCompSize_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (e : Sym2 V) :
    cutMaxCompSize H (e.map φ) = cutMaxCompSize G e := by
  classical
  let G' := G.deleteEdges {e}
  let H' := H.deleteEdges {e.map φ}
  have : Fintype G'.ConnectedComponent := by
    have : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk Quot.exists_rep
    exact Fintype.ofFinite _
  have : Fintype H'.ConnectedComponent := by
    have : Finite H'.ConnectedComponent :=
      Finite.of_surjective H'.connectedComponentMk Quot.exists_rep
    exact Fintype.ofFinite _
  let φ' : G' ≃g H' :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} => by
        simp only [H', G', deleteEdges_adj, Set.mem_singleton_iff]
        refine and_congr φ.map_rel_iff (not_congr ?_)
        have hmap : s(φ.toEquiv a, φ.toEquiv b) = (s(a, b) : Sym2 V).map φ := rfl
        rw [hmap]
        exact (Sym2.map.injective φ.injective).eq_iff }
  let compEq : G'.ConnectedComponent ≃ H'.ConnectedComponent :=
    { toFun := ConnectedComponent.map φ'.toHom
      invFun := ConnectedComponent.map φ'.symm.toHom
      left_inv := fun C => by
        obtain ⟨x, rfl⟩ := C.exists_rep
        change G'.connectedComponentMk (φ'.symm (φ' x)) = G'.connectedComponentMk x
        rw [φ'.symm_apply_apply]
      right_inv := fun C => by
        obtain ⟨x, rfl⟩ := C.exists_rep
        change H'.connectedComponentMk (φ' (φ'.symm x)) = H'.connectedComponentMk x
        rw [φ'.apply_symm_apply] }
  have hcard : ∀ C : G'.ConnectedComponent, Fintype.card (compEq C) = Fintype.card C := fun C => by
    refine Fintype.card_congr
      { toFun := fun y => ⟨φ'.symm y.1, by
          have hy : H'.connectedComponentMk y.1 = compEq C := y.2
          have h1 := congrArg (ConnectedComponent.map φ'.symm.toHom) hy
          change G'.connectedComponentMk (φ'.symm y.1) = C
          have h2 : compEq.symm (compEq C) = C := compEq.symm_apply_apply C
          exact h1.trans h2⟩
        invFun := fun x => ⟨φ' x.1, by
          have hx : G'.connectedComponentMk x.1 = C := x.2
          have h1 := congrArg (ConnectedComponent.map φ'.toHom) hx
          exact h1⟩
        left_inv := fun y => Subtype.ext (φ'.apply_symm_apply y.1)
        right_inv := fun x => Subtype.ext (φ'.symm_apply_apply x.1) }
  rw [cutMaxCompSize_eq_sup, cutMaxCompSize_eq_sup]
  apply le_antisymm
  · refine Finset.sup_le fun D _ => ?_
    have hD : D = compEq (compEq.symm D) := (compEq.apply_symm_apply D).symm
    rw [hD, hcard]
    exact Finset.le_sup (f := fun C : G'.ConnectedComponent => Fintype.card C) (Finset.mem_univ _)
  · refine Finset.sup_le fun C _ => ?_
    rw [← hcard C]
    exact Finset.le_sup (f := fun D : H'.ConnectedComponent => Fintype.card D) (Finset.mem_univ _)

/-- Graph isomorphism preserves `IsBalancedEdge`. -/
theorem isBalancedEdge_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {e : Sym2 V} :
    IsBalancedEdge H (e.map φ) ↔ IsBalancedEdge G e := by
  rw [isBalancedEdge_iff, isBalancedEdge_iff]
  constructor
  · intro ⟨he, hmin⟩
    refine ⟨?_, fun f hf => ?_⟩
    · cases e using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.mp he
    · have hf' : f.map φ ∈ H.edgeSet := by
        cases f using Sym2.ind with
        | _ a b => exact φ.map_rel_iff.mpr hf
      have h := hmin (f.map φ) hf'
      rwa [cutMaxCompSize_iso, cutMaxCompSize_iso] at h
  · intro ⟨he, hmin⟩
    refine ⟨?_, fun f hf => ?_⟩
    · cases e using Sym2.ind with
      | _ a b => exact φ.map_rel_iff.mpr he
    · have hf' : f.map φ.symm ∈ G.edgeSet := by
        cases f using Sym2.ind with
        | _ a b => exact φ.symm.map_rel_iff.mpr hf
      have h := hmin (f.map φ.symm) hf'
      have hfeq : (f.map φ.symm).map φ = f := by
        rw [Sym2.map_map]; simp
      rw [← cutMaxCompSize_iso φ, ← cutMaxCompSize_iso φ, hfeq] at h
      exact h

/-- Map a `BinTreeContext` along a function on leaf labels. -/
private def mapContext {V W : Type*} (f : V → W) : BinTreeContext V → BinTreeContext W
  | .hole => .hole
  | .left C r => .left (mapContext f C) (r.map f)
  | .right l C => .right (l.map f) (mapContext f C)

private lemma plug_mapContext {V W : Type*} (f : V → W) (C : BinTreeContext V) (t : BinTree V) :
    (mapContext f C).plug (t.map f) = (C.plug t).map f := by
  induction C with
  | hole => rfl
  | left C r ih => simp [mapContext, ih]
  | right l C ih => simp [mapContext, ih]

/-- Restricting a balanced clustering tree `T = .node L R` to its left child yields a balanced
clustering tree of `G.induce L.leafSet`. -/
private lemma isBalancedClusteringTree_left {V : Type u} [Fintype V] {G : SimpleGraph V}
    {L R : BinTree V} (hbal : IsBalancedClusteringTree G (.node L R)) :
    IsBalancedClusteringTree (G.induce (L.leafSet : Set V))
      (liftBinTree L fun _ hx => BinTree.mem_leafSet.mpr hx) := by
  classical
  obtain ⟨hct, hnodes⟩ := isBalancedClusteringTree_iff.mp hbal
  have hLnd : L.leafList.Nodup := (List.nodup_append.mp hct.nodup).1
  rw [isBalancedClusteringTree_iff]
  refine ⟨isClusteringTree_liftBinTree hLnd rfl, fun C' a' b' hplug' => ?_⟩
  let C : BinTreeContext V := .left (mapContext Subtype.val C') R
  let a : BinTree V := a'.map Subtype.val
  let b : BinTree V := b'.map Subtype.val
  have hplug : C.plug (.node a b) = .node L R := by
    simp only [C, a, b, BinTreeContext.plug_left]
    congr 1
    change (mapContext Subtype.val C').plug ((BinTree.node a' b').map Subtype.val) = L
    rw [plug_mapContext, hplug', map_liftBinTree]
  obtain ⟨eG, heG_bal, heG_cut⟩ := hnodes C a b hplug
  let S' : Set (L.leafSet : Set V) := (a'.leafSet : Set _) ∪ (b'.leafSet : Set _)
  let S : Set V := (a.leafSet : Set V) ∪ (b.leafSet : Set V)
  have hSa : ∀ x : (L.leafSet : Set V), x ∈ (a'.leafSet : Set _) ↔ x.1 ∈ (a.leafSet : Set V) :=
    fun x => by
      simp only [a, Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
  have hSb : ∀ x : (L.leafSet : Set V), x ∈ (b'.leafSet : Set _) ↔ x.1 ∈ (b.leafSet : Set V) :=
    fun x => by
      simp only [b, Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
  let φ : (G.induce (L.leafSet : Set V)).induce S' ≃g G.induce S :=
    { toFun := fun z => ⟨z.1.1, by
        rcases z.2 with hz | hz
        · exact Or.inl ((hSa z.1).mp hz)
        · exact Or.inr ((hSb z.1).mp hz)⟩
      invFun := fun w => by
        have hwL : w.1 ∈ L.leafSet := by
          have hwab : w.1 ∈ (BinTree.node a b).leafSet := by
            rcases w.2 with h | h
            · exact BinTree.mem_leafSet_node.mpr (Or.inl h)
            · exact BinTree.mem_leafSet_node.mpr (Or.inr h)
          have hmem : ∀ (ctx : BinTreeContext (L.leafSet : Set V))
              (t : BinTree (L.leafSet : Set V)) (y : (L.leafSet : Set V)),
              y ∈ t.leafSet → y ∈ (ctx.plug t).leafSet := by
            intro ctx
            induction ctx with
            | hole => intro _ _ hy'; exact hy'
            | left ctx' r' ih =>
              intro t y hy'; exact BinTree.mem_leafSet_node.mpr (Or.inl (ih t y hy'))
            | right l' ctx' ih =>
              intro t y hy'; exact BinTree.mem_leafSet_node.mpr (Or.inr (ih t y hy'))
          have heq : (C'.plug (.node a' b')).map Subtype.val = L := by
            rw [hplug', map_liftBinTree]
          rw [← heq, BinTree.leafSet_map, Finset.mem_image]
          rcases BinTree.mem_leafSet_node.mp hwab with h | h
          · rcases Finset.mem_image.mp (BinTree.leafSet_map Subtype.val a' ▸ h) with ⟨y, hy, hyw⟩
            exact ⟨y, hmem C' (.node a' b') y (BinTree.mem_leafSet_node.mpr (Or.inl hy)), hyw⟩
          · rcases Finset.mem_image.mp (BinTree.leafSet_map Subtype.val b' ▸ h) with ⟨y, hy, hyw⟩
            exact ⟨y, hmem C' (.node a' b') y (BinTree.mem_leafSet_node.mpr (Or.inr hy)), hyw⟩
        refine ⟨⟨w.1, hwL⟩, ?_⟩
        rcases w.2 with h | h
        · exact Or.inl ((hSa ⟨w.1, hwL⟩).mpr h)
        · exact Or.inr ((hSb ⟨w.1, hwL⟩).mpr h)
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨eG.map φ.symm, by convert (isBalancedEdge_iso φ.symm).mpr (by convert heG_bal), ?_⟩
  ext e'
  simp only [Set.mem_singleton_iff]
  have hiff : e' ∈ inducedCutEdgeSet (G.induce (L.leafSet : Set V)) (a'.leafSet : Set _)
      (b'.leafSet : Set _) ↔
      e'.map φ ∈ inducedCutEdgeSet G (a.leafSet : Set V) (b.leafSet : Set V) := by
    rw [mem_inducedCutEdgeSet_iff]
    have hmem2 : e'.map φ ∈ inducedCutEdgeSet G (a.leafSet : Set V) (b.leafSet : Set V) ↔
        e'.map φ ∈ (G.induce S).edgeSet ∧
          ∃ u v : (S : Set V), e'.map φ = s(u, v) ∧ u.1 ∈ (a.leafSet : Set V) ∧
            v.1 ∈ (b.leafSet : Set V) :=
      mem_inducedCutEdgeSet_iff
    rw [hmem2]
    constructor
    · rintro ⟨he, u', v', rfl, hu', hv'⟩
      refine ⟨φ.map_rel_iff.mpr he, φ u', φ v', rfl, (hSa u'.1).mp hu', (hSb v'.1).mp hv'⟩
    · rintro ⟨he, u, v, hmap, hu, hv⟩
      have he' : e' = s(φ.symm u, φ.symm v) := by
        apply Sym2.map.injective φ.injective
        rw [hmap]
        change s(u, v) = s(φ (φ.symm u), φ (φ.symm v))
        rw [φ.apply_symm_apply, φ.apply_symm_apply]
      refine ⟨?_, φ.symm u, φ.symm v, he', (hSa (φ.symm u).1).mpr hu,
        (hSb (φ.symm v).1).mpr hv⟩
      rw [he']
      have h1 : (G.induce S).Adj u v := by have := he; rwa [hmap] at this
      exact (φ.symm.map_rel_iff).mpr h1
  rw [hiff, heG_cut, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← h, Sym2.map_map]
    have hid : (⇑φ.symm ∘ ⇑φ) = id := funext φ.symm_apply_apply
    rw [hid, Sym2.map_id]; rfl
  · intro h
    rw [h, Sym2.map_map]
    have hid : (⇑φ ∘ ⇑φ.symm) = id := funext φ.apply_symm_apply
    rw [hid, Sym2.map_id]; rfl

/-- Inverting `Sym2.map` along a graph isomorphism. -/
private lemma sym2_map_symm_eq_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) (e : Sym2 W) (e' : Sym2 V) : e.map ψ.symm = e' ↔ e = e'.map ψ := by
  constructor
  · intro h
    rw [← h, Sym2.map_map]
    have hid : (⇑ψ ∘ ⇑ψ.symm) = id := funext ψ.apply_symm_apply
    rw [hid, Sym2.map_id]; rfl
  · intro h
    rw [h, Sym2.map_map]
    have hid : (⇑ψ.symm ∘ ⇑ψ) = id := funext ψ.symm_apply_apply
    rw [hid, Sym2.map_id]; rfl

/-- Mapping a binary tree by a composition of functions equals two consecutive maps. -/
private lemma binTree_map_comp {α β γ : Type*} (f : α → β) (g : β → γ) (t : BinTree α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [ihl, ihr]

/-- Mapping a binary tree by `id` is the identity. -/
private lemma binTree_map_id {α : Type*} (t : BinTree α) : t.map id = t := by
  induction t with
  | leaf a => rfl
  | node l r ihl ihr => simp [ihl, ihr]

/-- Lifting a context decomposition of a mapped binary tree back to the source tree. -/
private lemma exists_plug_lift {α β : Type*} {f : α → β} (C : BinTreeContext β)
    (l r : BinTree β) (T : BinTree α) (h : C.plug (.node l r) = T.map f) :
    ∃ (C' : BinTreeContext α) (l' r' : BinTree α),
      C'.plug (.node l' r') = T ∧ l = l'.map f ∧ r = r'.map f := by
  induction C generalizing T with
  | hole =>
    cases T with
    | leaf a => simp at h
    | node l' r' =>
      simp only [BinTreeContext.plug_hole, BinTree.map_node, BinTree.node.injEq] at h
      exact ⟨.hole, l', r', rfl, h.1, h.2⟩
  | left C₁ r₁ ih =>
    cases T with
    | leaf a => simp at h
    | node T₁ T₂ =>
      simp only [BinTreeContext.plug_left, BinTree.map_node, BinTree.node.injEq] at h
      obtain ⟨C', l', r', hplug, hl, hr⟩ := ih T₁ h.1
      exact ⟨.left C' T₂, l', r', by simp [hplug], hl, hr⟩
  | right l₁ C₁ ih =>
    cases T with
    | leaf a => simp at h
    | node T₁ T₂ =>
      simp only [BinTreeContext.plug_right, BinTree.map_node, BinTree.node.injEq] at h
      obtain ⟨C', l', r', hplug, hl, hr⟩ := ih T₂ h.2
      exact ⟨.right T₁ C', l', r', by simp [hplug], hl, hr⟩

/-- Transporting `IsBalancedClusteringTree` forward along a graph isomorphism. -/
private lemma isBalancedClusteringTree_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {T : BinTree V}
    (hbal : IsBalancedClusteringTree G T) : IsBalancedClusteringTree H (T.map φ) := by
  classical
  obtain ⟨hct, hnodes⟩ := isBalancedClusteringTree_iff.mp hbal
  rw [isBalancedClusteringTree_iff, BinTree.isClusteringTree_iff]
  refine ⟨⟨?_, fun w => ?_⟩, fun C l r hplug => ?_⟩
  · rw [BinTree.leafList_map]
    exact hct.nodup.map φ.injective
  · rw [BinTree.leafList_map, List.mem_map]
    exact ⟨φ.symm w, hct.mem_leafList (φ.symm w), φ.apply_symm_apply w⟩
  · obtain ⟨C', l', r', hplug', rfl, rfl⟩ := exists_plug_lift C l r T hplug
    obtain ⟨e', he'_bal, he'_cut⟩ := hnodes C' l' r' hplug'
    let S' : Set V := (l'.leafSet : Set V) ∪ (r'.leafSet : Set V)
    let S : Set W := ((l'.map φ).leafSet : Set W) ∪ ((r'.map φ).leafSet : Set W)
    have hSl : ∀ x : V, x ∈ (l'.leafSet : Set V) ↔ φ x ∈ ((l'.map φ).leafSet : Set W) := by
      intro x
      simp only [Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => φ.injective hyx ▸ hy⟩
    have hSr : ∀ x : V, x ∈ (r'.leafSet : Set V) ↔ φ x ∈ ((r'.map φ).leafSet : Set W) := by
      intro x
      simp only [Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => φ.injective hyx ▸ hy⟩
    let ψ : G.induce S' ≃g H.induce S :=
      { toFun := fun z => ⟨φ z.1, by
          rcases z.2 with h | h
          · exact Or.inl ((hSl z.1).mp h)
          · exact Or.inr ((hSr z.1).mp h)⟩
        invFun := fun w => ⟨φ.symm w.1, by
          have hw : φ (φ.symm w.1) ∈ S := by rw [φ.apply_symm_apply]; exact w.2
          rcases hw with h | h
          · exact Or.inl ((hSl (φ.symm w.1)).mpr h)
          · exact Or.inr ((hSr (φ.symm w.1)).mpr h)⟩
        left_inv := fun z => Subtype.ext (φ.symm_apply_apply z.1)
        right_inv := fun w => Subtype.ext (φ.apply_symm_apply w.1)
        map_rel_iff' := by intro a b; exact φ.map_rel_iff }
    refine ⟨e'.map ψ, by convert (isBalancedEdge_iso ψ).mpr (by convert he'_bal), ?_⟩
    ext e
    simp only [Set.mem_singleton_iff]
    have hiff : e ∈ inducedCutEdgeSet H ((l'.map φ).leafSet : Set W) ((r'.map φ).leafSet : Set W) ↔
        e.map ψ.symm ∈ inducedCutEdgeSet G (l'.leafSet : Set V) (r'.leafSet : Set V) := by
      rw [mem_inducedCutEdgeSet_iff]
      have hmem2 : e.map ψ.symm ∈ inducedCutEdgeSet G (l'.leafSet : Set V) (r'.leafSet : Set V) ↔
          e.map ψ.symm ∈ (G.induce S').edgeSet ∧
            ∃ x y : (S' : Set V), e.map ψ.symm = s(x, y) ∧ x.1 ∈ (l'.leafSet : Set V) ∧
              y.1 ∈ (r'.leafSet : Set V) := mem_inducedCutEdgeSet_iff
      rw [hmem2]
      constructor
      · rintro ⟨he, u, v, rfl, hu, hv⟩
        refine ⟨ψ.symm.map_rel_iff.mpr he, ψ.symm u, ψ.symm v, rfl, ?_, ?_⟩
        · exact (hSl (φ.symm u.1)).mpr (by rw [φ.apply_symm_apply]; exact hu)
        · exact (hSr (φ.symm v.1)).mpr (by rw [φ.apply_symm_apply]; exact hv)
      · rintro ⟨he, x, y, hmap, hx, hy⟩
        have heq : e = s(ψ x, ψ y) := by
          apply Sym2.map.injective ψ.symm.injective
          rw [hmap]
          change s(x, y) = s(ψ.symm (ψ x), ψ.symm (ψ y))
          rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
        refine ⟨?_, ψ x, ψ y, heq, (hSl x.1).mp hx, (hSr y.1).mp hy⟩
        rw [heq]
        have h1 : (G.induce S').Adj x y := by have := he; rwa [hmap] at this
        exact ψ.map_rel_iff.mpr h1
    rw [hiff, he'_cut, Set.mem_singleton_iff]
    exact sym2_map_symm_eq_iff ψ e e'

/-- Graph isomorphism preserves `IsBalancedClusteringTree`. -/
theorem isBalancedClusteringTree_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {T : BinTree V} :
    IsBalancedClusteringTree H (T.map φ) ↔ IsBalancedClusteringTree G T := by
  constructor
  · intro h
    have h1 := isBalancedClusteringTree_map φ.symm h
    rw [binTree_map_comp] at h1
    have hid : (⇑φ.symm ∘ ⇑φ) = id := funext φ.symm_apply_apply
    rwa [hid, binTree_map_id] at h1
  · exact isBalancedClusteringTree_map φ

/-- Decomposing a balanced clustering tree of a finite tree at its root: the root cuts a
unique balanced edge `s(u, v)`, splits into `edgeSide G u v` and `edgeSide G v u`, induces
balanced clustering trees on both sides, and satisfies `dcCost = |V| + dcCost L + dcCost R`. -/
theorem balanced_root_decomp {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {L R : BinTree V} (hbal : IsBalancedClusteringTree G (.node L R)) :
    ∃ u v : V, G.Adj u v ∧ IsBalancedEdge G s(u, v) ∧
      L.leafSet = edgeSide G u v ∧ R.leafSet = edgeSide G v u ∧
      ∃ (TL : BinTree (edgeSide G u v : Set V)) (TR : BinTree (edgeSide G v u : Set V)),
        IsBalancedClusteringTree (G.induce (edgeSide G u v : Set V)) TL ∧
        IsBalancedClusteringTree (G.induce (edgeSide G v u : Set V)) TR ∧
        dcCost G (.node L R) = Fintype.card V +
          dcCost (G.induce (edgeSide G u v : Set V)) TL +
          dcCost (G.induce (edgeSide G v u : Set V)) TR := by
  classical
  obtain ⟨hct, hnodes⟩ := isBalancedClusteringTree_iff.mp hbal
  have hdisj : Disjoint L.leafSet R.leafSet := BinTree.disjoint_leafSet_of_nodup hct.nodup
  have hcov : L.leafSet ∪ R.leafSet = Finset.univ := by
    have := hct.leafSet_eq_univ; simpa [BinTree.leafSet_node] using this
  obtain ⟨eS, heS_bal, heS_cut⟩ := hnodes .hole L R rfl
  let S : Set V := (L.leafSet : Set V) ∪ (R.leafSet : Set V)
  let φ : G.induce S ≃g G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have heS_mem : eS ∈ inducedCutEdgeSet G (L.leafSet : Set V) (R.leafSet : Set V) := by
    rw [heS_cut]; exact Set.mem_singleton _
  obtain ⟨heS_edge, uS, vS, heS_eq, huL, hvR⟩ := mem_inducedCutEdgeSet_iff.mp heS_mem
  have huv : G.Adj uS.1 vS.1 := by have := heS_edge; rwa [heS_eq] at this
  have hbal_uv : IsBalancedEdge G s(uS.1, vS.1) := by
    have h : IsBalancedEdge G (eS.map φ) := by
      rw [isBalancedEdge_iso φ]
      convert heS_bal
    rwa [heS_eq] at h
  have hno_other : ∀ a ∈ L.leafSet, ∀ b ∈ R.leafSet, G.Adj a b → a = uS.1 ∧ b = vS.1 := by
    intro a ha b hb hab
    let aS : (S : Set V) := ⟨a, Or.inl ha⟩
    let bS : (S : Set V) := ⟨b, Or.inr hb⟩
    have hmem : s(aS, bS) ∈ inducedCutEdgeSet G (L.leafSet : Set V) (R.leafSet : Set V) :=
      mem_inducedCutEdgeSet_iff.mpr ⟨hab, aS, bS, rfl, ha, hb⟩
    rw [heS_cut, Set.mem_singleton_iff, heS_eq, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · have : a = vS.1 := congrArg Subtype.val h1
      exact absurd (this ▸ hvR) (Finset.disjoint_left.mp hdisj ha)
  have hcut_one : cutEdgeCount G L.leafSet R.leafSet = 1 := by
    rw [cutEdgeCount_eq_card]
    have hfilt : ((L.leafSet ×ˢ R.leafSet).filter fun p => G.Adj p.1 p.2) = {(uS.1, vS.1)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨⟨ha, hb⟩, hab⟩ => hno_other a ha b hb hab,
        fun ⟨ha, hb⟩ => ⟨⟨ha ▸ huL, hb ▸ hvR⟩, ha ▸ hb ▸ huv⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hstay : ∀ {w : V}, (G.deleteEdges {s(uS.1, vS.1)}).Walk uS.1 w → w ∈ L.leafSet := by
    intro w p
    suffices ∀ {x y : V}, (G.deleteEdges {s(uS.1, vS.1)}).Walk x y →
        x ∈ L.leafSet → y ∈ L.leafSet from this p huL
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro ha
      apply ih
      have hab' := deleteEdges_adj.mp hab
      rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ b) with hbL | hbR
      · exact hbL
      · obtain ⟨rfl, rfl⟩ := hno_other a ha b hbR hab'.1
        exact absurd (Set.mem_singleton _) hab'.2
  have hstayR : ∀ {w : V}, (G.deleteEdges {s(uS.1, vS.1)}).Walk vS.1 w → w ∈ R.leafSet := by
    intro w p
    suffices ∀ {x y : V}, (G.deleteEdges {s(uS.1, vS.1)}).Walk x y →
        x ∈ R.leafSet → y ∈ R.leafSet from this p hvR
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      intro ha
      apply ih
      have hab' := deleteEdges_adj.mp hab
      rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ b) with hbL | hbR
      · obtain ⟨rfl, rfl⟩ := hno_other b hbL a ha hab'.1.symm
        exact absurd (Sym2.eq_swap ▸ Set.mem_singleton _) hab'.2
      · exact hbR
  have hLu : L.leafSet = edgeSide G uS.1 vS.1 := by
    apply Finset.Subset.antisymm
    · intro w hw
      rcases mem_edgeSide_or_mem_edgeSide hTree (u := uS.1) (v := vS.1) w with h | h
      · exact h
      · have hr : (G.deleteEdges {s(uS.1, vS.1)}).Reachable vS.1 w := by
          have := mem_edgeSide_iff.mp h; rwa [Sym2.eq_swap] at this
        obtain ⟨p⟩ := hr
        exact absurd (hstayR p) (Finset.disjoint_left.mp hdisj hw)
    · intro w hw
      obtain ⟨p⟩ := mem_edgeSide_iff.mp hw
      exact hstay p
  have hRv : R.leafSet = edgeSide G vS.1 uS.1 := by
    apply Finset.Subset.antisymm
    · intro w hw
      rcases mem_edgeSide_or_mem_edgeSide hTree (u := uS.1) (v := vS.1) w with h | h
      · obtain ⟨p⟩ := mem_edgeSide_iff.mp h
        exact absurd hw (Finset.disjoint_left.mp hdisj (hstay p))
      · exact h
    · intro w hw
      have hr : (G.deleteEdges {s(uS.1, vS.1)}).Reachable vS.1 w := by
        have := mem_edgeSide_iff.mp hw; rwa [Sym2.eq_swap] at this
      obtain ⟨p⟩ := hr
      exact hstayR p
  have hbalL := isBalancedClusteringTree_left hbal
  have hbalSwap : IsBalancedClusteringTree G (.node R L) := by
    rw [isBalancedClusteringTree_iff, BinTree.isClusteringTree_iff]
    refine ⟨⟨nodup_swap hct.nodup, fun w => ?_⟩, fun C a b hplug => ?_⟩
    · have hw := hct.mem_leafList w
      simp only [BinTree.leafList_node, List.mem_append] at hw ⊢
      exact hw.symm
    · cases C with
      | hole =>
        simp only [BinTreeContext.plug_hole, BinTree.node.injEq] at hplug
        rcases hplug with ⟨h1, h2⟩
        rw [h1, h2]
        obtain ⟨e0, he0_bal, he0_cut⟩ := hnodes .hole L R rfl
        let S1 : Set V := (L.leafSet : Set V) ∪ (R.leafSet : Set V)
        let S2 : Set V := (R.leafSet : Set V) ∪ (L.leafSet : Set V)
        let ψ : G.induce S1 ≃g G.induce S2 :=
          { toFun := fun z => ⟨z.1, Or.symm z.2⟩
            invFun := fun z => ⟨z.1, Or.symm z.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨e0.map ψ, by convert (isBalancedEdge_iso ψ).mpr (by convert he0_bal), ?_⟩
        ext e'
        simp only [Set.mem_singleton_iff]
        have hiff : e' ∈ inducedCutEdgeSet G (R.leafSet : Set V) (L.leafSet : Set V) ↔
            e'.map ψ.symm ∈ inducedCutEdgeSet G (L.leafSet : Set V) (R.leafSet : Set V) := by
          rw [mem_inducedCutEdgeSet_iff]
          have hmem2 : e'.map ψ.symm ∈
                inducedCutEdgeSet G (L.leafSet : Set V) (R.leafSet : Set V) ↔
              e'.map ψ.symm ∈ (G.induce S1).edgeSet ∧
                ∃ x y : (S1 : Set V), e'.map ψ.symm = s(x, y) ∧ x.1 ∈ (L.leafSet : Set V) ∧
                  y.1 ∈ (R.leafSet : Set V) :=
            mem_inducedCutEdgeSet_iff
          rw [hmem2]
          constructor
          · rintro ⟨he, x, y, rfl, hx, hy⟩
            refine ⟨ψ.symm.map_rel_iff.mpr he, ψ.symm y, ψ.symm x, ?_, hy, hx⟩
            exact Sym2.eq_swap
          · rintro ⟨he, x, y, hmap, hx, hy⟩
            have he' : e' = s(ψ y, ψ x) := by
              apply Sym2.map.injective ψ.symm.injective
              rw [hmap]
              change s(x, y) = s(ψ.symm (ψ y), ψ.symm (ψ x))
              simp [Sym2.eq_swap]
            refine ⟨?_, ψ y, ψ x, he', hy, hx⟩
            rw [he']
            have h1 : (G.induce S1).Adj x y := by have := he; rwa [hmap] at this
            exact (ψ.map_rel_iff.mpr h1).symm
        rw [hiff, he0_cut, Set.mem_singleton_iff]
        exact sym2_map_symm_eq_iff ψ e' e0
      | left C' r' =>
        simp only [BinTreeContext.plug_left, BinTree.node.injEq] at hplug
        exact hnodes (.right L C') a b (by simp [hplug.1])
      | right l' C' =>
        simp only [BinTreeContext.plug_right, BinTree.node.injEq] at hplug
        exact hnodes (.left C' R) a b (by simp [hplug.2])
  have hbalR := isBalancedClusteringTree_left hbalSwap
  have hL_iso : G.induce (L.leafSet : Set V) ≃g G.induce (edgeSide G uS.1 vS.1 : Set V) :=
    { toFun := fun z => ⟨z.1, by
        let x : V := z.1; have hx : x ∈ L.leafSet := z.2; rw [hLu] at hx; exact hx⟩
      invFun := fun z => ⟨z.1, by
        let x : V := z.1; have hx : x ∈ edgeSide G uS.1 vS.1 := z.2
        rw [← hLu] at hx; exact hx⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  have hR_iso : G.induce (R.leafSet : Set V) ≃g G.induce (edgeSide G vS.1 uS.1 : Set V) :=
    { toFun := fun z => ⟨z.1, by
        let x : V := z.1; have hx : x ∈ R.leafSet := z.2; rw [hRv] at hx; exact hx⟩
      invFun := fun z => ⟨z.1, by
        let x : V := z.1; have hx : x ∈ edgeSide G vS.1 uS.1 := z.2
        rw [← hRv] at hx; exact hx⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  let TL := (liftBinTree L fun _ h => BinTree.mem_leafSet.mpr h).map hL_iso
  let TR := (liftBinTree R fun _ h => BinTree.mem_leafSet.mpr h).map hR_iso
  refine ⟨uS.1, vS.1, huv, hbal_uv, hLu, hRv, TL, TR,
    (isBalancedClusteringTree_iso hL_iso).mpr hbalL,
    (isBalancedClusteringTree_iso hR_iso).mpr hbalR, ?_⟩
  have hcostL : dcCost (G.induce (edgeSide G uS.1 vS.1 : Set V)) TL = dcCost G L := by
    rw [dcCost_map_iso hL_iso, ← dcCost_map_induce, map_liftBinTree]
  have hcostR : dcCost (G.induce (edgeSide G vS.1 uS.1 : Set V)) TR = dcCost G R := by
    rw [dcCost_map_iso hR_iso, ← dcCost_map_induce, map_liftBinTree]
  rw [hcostL, hcostR, dcCost_node, hcut_one, hcov, Finset.card_univ, one_mul]

/-- Strong-induction worker for Theorem `thm:upperbound`. -/
private lemma dcCost_balanced_le_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} (_ : Fintype.card V = n)
      (_ : G.IsTree) {T : BinTree V} (_ : IsBalancedClusteringTree G T),
      dcCost G T ≤ 2 * dcValue G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hTree T hbal
    classical
    cases T with
    | leaf v => simp
    | node L R =>
      obtain ⟨u, v, huv, hbal_uv, _, _, TL, TR, hbalL, hbalR, hcost⟩ :=
        balanced_root_decomp hTree hbal
      have htot := card_edgeSide_add hTree huv
      have hu_lt : Fintype.card (edgeSide G u v : Set V) < n := by
        rw [card_coe_finset]
        have hv_pos := Finset.card_pos.mpr (edgeSide_nonempty G v u)
        omega
      have hv_lt : Fintype.card (edgeSide G v u : Set V) < n := by
        rw [card_coe_finset]
        have hu_pos := Finset.card_pos.mpr (edgeSide_nonempty G u v)
        omega
      have hIHL := ih _ hu_lt rfl (edgeSide_isTree hTree u v) hbalL
      have hIHR := ih _ hv_lt rfl (edgeSide_isTree hTree v u) hbalR
      have hhalf := two_mul_dcValue_edgeSide_add_card_le_of_balanced hTree huv hbal_uv
      omega

/-- **Theorem `thm:upperbound`** (`main.tex:682-690`): for every finite tree `G` and every
balanced clustering tree `T` of `G`, `DC-cost(G, T) ≤ 2 * DC-value(G)`. -/
theorem dcCost_balanced_le_two_mul_dcValue {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) {T : BinTree V} (hbal : IsBalancedClusteringTree G T) :
    dcCost G T ≤ 2 * dcValue G :=
  dcCost_balanced_le_aux (Fintype.card V) rfl hTree hbal

/-- Helper: transporting a balanced-edge cut inside a mapped subtree `T0.map Subtype.val` to `G`. -/
private lemma balanced_node_of_plug_map {V : Type u} [Finite V] {G : SimpleGraph V}
    {S0 : Set V} [Fintype S0] {T0 : BinTree S0} (hT0 : IsBalancedClusteringTree (G.induce S0) T0)
    {C : BinTreeContext V} {l r : BinTree V} (hplug : C.plug (.node l r) = T0.map Subtype.val) :
    let S : Set V := (l.leafSet : Set V) ∪ (r.leafSet : Set V)
    have : Fintype {v : V // v ∈ S} := by classical exact Fintype.ofFinite _
    ∃ e : Sym2 {v : V // v ∈ S}, IsBalancedEdge (G.induce S) e ∧
      inducedCutEdgeSet G (l.leafSet : Set V) (r.leafSet : Set V) = {e} := by
  classical
  obtain ⟨_, hnodes0⟩ := isBalancedClusteringTree_iff.mp hT0
  obtain ⟨C', l', r', hplug', rfl, rfl⟩ := exists_plug_lift C l r T0 hplug
  obtain ⟨e', he'_bal, he'_cut⟩ := hnodes0 C' l' r' hplug'
  let S' : Set S0 := (l'.leafSet : Set S0) ∪ (r'.leafSet : Set S0)
  let S : Set V := ((l'.map Subtype.val).leafSet : Set V) ∪ ((r'.map Subtype.val).leafSet : Set V)
  have hSl : ∀ x : S0, x ∈ (l'.leafSet : Set S0) ↔
      x.1 ∈ ((l'.map Subtype.val).leafSet : Set V) := by
    intro x
    simp only [Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
  have hSr : ∀ x : S0, x ∈ (r'.leafSet : Set S0) ↔
      x.1 ∈ ((r'.map Subtype.val).leafSet : Set V) := by
    intro x
    simp only [Finset.mem_coe, BinTree.leafSet_map, Finset.mem_image]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
  let ψ : (G.induce S0).induce S' ≃g G.induce S :=
    { toFun := fun z => ⟨z.1.1, by
        rcases z.2 with h | h
        · exact Or.inl ((hSl z.1).mp h)
        · exact Or.inr ((hSr z.1).mp h)⟩
      invFun := fun w =>
        have hw0 : w.1 ∈ S0 := by
          rcases w.2 with h | h
          · rcases Finset.mem_image.mp (BinTree.leafSet_map Subtype.val l' ▸ h) with ⟨y, _, hyw⟩
            exact hyw ▸ y.2
          · rcases Finset.mem_image.mp (BinTree.leafSet_map Subtype.val r' ▸ h) with ⟨y, _, hyw⟩
            exact hyw ▸ y.2
        ⟨⟨w.1, hw0⟩, by
          rcases w.2 with h | h
          · exact Or.inl ((hSl ⟨w.1, hw0⟩).mpr h)
          · exact Or.inr ((hSr ⟨w.1, hw0⟩).mpr h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨e'.map ψ, by convert (isBalancedEdge_iso ψ).mpr (by convert he'_bal), ?_⟩
  ext e
  simp only [Set.mem_singleton_iff]
  have hiff : e ∈ inducedCutEdgeSet G ((l'.map Subtype.val).leafSet : Set V)
        ((r'.map Subtype.val).leafSet : Set V) ↔
      e.map ψ.symm ∈
        inducedCutEdgeSet (G.induce S0) (l'.leafSet : Set S0) (r'.leafSet : Set S0) := by
    rw [mem_inducedCutEdgeSet_iff]
    have hmem2 : e.map ψ.symm ∈
          inducedCutEdgeSet (G.induce S0) (l'.leafSet : Set S0) (r'.leafSet : Set S0) ↔
        e.map ψ.symm ∈ ((G.induce S0).induce S').edgeSet ∧
          ∃ x y : (S' : Set S0), e.map ψ.symm = s(x, y) ∧ x.1 ∈ (l'.leafSet : Set S0) ∧
            y.1 ∈ (r'.leafSet : Set S0) := mem_inducedCutEdgeSet_iff
    rw [hmem2]
    constructor
    · rintro ⟨he, u, v, rfl, hu, hv⟩
      exact ⟨ψ.symm.map_rel_iff.mpr he, ψ.symm u, ψ.symm v, rfl,
        (hSl (ψ.symm u).1).mpr hu, (hSr (ψ.symm v).1).mpr hv⟩
    · rintro ⟨he, x, y, hmap, hx, hy⟩
      have heq : e = s(ψ x, ψ y) := by
        apply Sym2.map.injective ψ.symm.injective
        rw [hmap]
        change s(x, y) = s(ψ.symm (ψ x), ψ.symm (ψ y))
        rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
      refine ⟨?_, ψ x, ψ y, heq, (hSl x.1).mp hx, (hSr y.1).mp hy⟩
      rw [heq]
      have h1 : ((G.induce S0).induce S').Adj x y := by have := he; rwa [hmap] at this
      exact ψ.map_rel_iff.mpr h1
  rw [hiff, he'_cut, Set.mem_singleton_iff]
  exact sym2_map_symm_eq_iff ψ e e'

/-- Strong-induction worker proving every finite tree admits a balanced clustering tree. -/
private lemma exists_isBalancedClusteringTree_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} (_ : Fintype.card V = n) (_ : G.IsTree),
      ∃ T : BinTree V, IsBalancedClusteringTree G T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hTree
    classical
    obtain ⟨v0⟩ := hTree.connected.nonempty
    by_cases h1 : Fintype.card V ≤ 1
    · refine ⟨.leaf v0, ?_⟩
      rw [isBalancedClusteringTree_iff, BinTree.isClusteringTree_iff]
      refine ⟨⟨by simp, fun v => ?_⟩, fun C l r hplug => ?_⟩
      · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
        simp [Subsingleton.elim v v0]
      · cases C <;> simp at hplug
    · push Not at h1
      have hedge_nonempty : G.edgeFinset.Nonempty := by
        obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v0 := by
          by_contra hall
          push Not at hall
          have : Fintype.card V ≤ 1 :=
            Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hall a).trans (hall b).symm⟩
          omega
        obtain ⟨p⟩ := hTree.connected v0 w
        cases p with
        | nil => exact absurd rfl hw
        | @cons _ b _ hab _ => exact ⟨s(v0, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
      obtain ⟨e, he_mem, he_min⟩ :=
        Finset.exists_min_image G.edgeFinset (cutMaxCompSize G) hedge_nonempty
      have hbal_e : IsBalancedEdge G e := by
        rw [isBalancedEdge_iff]
        exact ⟨SimpleGraph.mem_edgeFinset.mp he_mem,
          fun f hf => he_min f (SimpleGraph.mem_edgeFinset.mpr hf)⟩
      cases e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he_mem
        have htot := card_edgeSide_add hTree huv
        have hu_lt : Fintype.card (edgeSide G u v : Set V) < n := by
          rw [card_coe_finset]
          have hv_pos := Finset.card_pos.mpr (edgeSide_nonempty G v u)
          omega
        have hv_lt : Fintype.card (edgeSide G v u : Set V) < n := by
          rw [card_coe_finset]
          have hu_pos := Finset.card_pos.mpr (edgeSide_nonempty G u v)
          omega
        obtain ⟨TL, hTL⟩ := ih _ hu_lt rfl (edgeSide_isTree hTree u v)
        obtain ⟨TR, hTR⟩ := ih _ hv_lt rfl (edgeSide_isTree hTree v u)
        let L := TL.map Subtype.val
        let R := TR.map Subtype.val
        have hTL_ct := (isBalancedClusteringTree_iff.mp hTL).1
        have hTR_ct := (isBalancedClusteringTree_iff.mp hTR).1
        have hLu : L.leafSet = edgeSide G u v := by
          ext x
          simp only [L, BinTree.leafSet_map, Finset.mem_image]
          constructor
          · rintro ⟨y, _, rfl⟩; exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, by rw [hTL_ct.leafSet_eq_univ]; exact Finset.mem_univ _, rfl⟩
        have hRv : R.leafSet = edgeSide G v u := by
          ext x
          simp only [R, BinTree.leafSet_map, Finset.mem_image]
          constructor
          · rintro ⟨y, _, rfl⟩; exact y.2
          · intro hx
            exact ⟨⟨x, hx⟩, by rw [hTR_ct.leafSet_eq_univ]; exact Finset.mem_univ _, rfl⟩
        refine ⟨.node L R, ?_⟩
        rw [isBalancedClusteringTree_iff, BinTree.isClusteringTree_iff]
        refine ⟨⟨?_, fun x => ?_⟩, fun C l r hplug => ?_⟩
        · rw [BinTree.leafList_node, List.nodup_append]
          refine ⟨?_, ?_, fun x hxL y hyR hxy => ?_⟩
          · rw [BinTree.leafList_map]; exact hTL_ct.nodup.map Subtype.val_injective
          · rw [BinTree.leafList_map]; exact hTR_ct.nodup.map Subtype.val_injective
          · subst hxy
            have h1 : x ∈ edgeSide G u v := hLu ▸ (BinTree.mem_leafSet.mpr hxL)
            have h2 : x ∈ edgeSide G v u := hRv ▸ (BinTree.mem_leafSet.mpr hyR)
            exact Finset.disjoint_left.mp (edgeSide_disjoint hTree huv) h1 h2
        · rw [BinTree.leafList_node, List.mem_append]
          rcases mem_edgeSide_or_mem_edgeSide hTree (u := u) (v := v) x with hx | hx
          · exact Or.inl (BinTree.mem_leafSet.mp (hLu.symm ▸ hx))
          · exact Or.inr (BinTree.mem_leafSet.mp (hRv.symm ▸ hx))
        · cases C with
          | hole =>
            simp only [BinTreeContext.plug_hole, BinTree.node.injEq] at hplug
            rcases hplug with ⟨rfl, rfl⟩
            let S : Set V := (L.leafSet : Set V) ∪ (R.leafSet : Set V)
            have hcov : L.leafSet ∪ R.leafSet = Finset.univ := by
              rw [hLu, hRv]; exact edgeSide_union_eq_univ hTree
            let φ : G ≃g G.induce S :=
              { toFun := fun x => ⟨x, Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)⟩
                invFun := Subtype.val
                left_inv := fun _ => rfl
                right_inv := fun _ => Subtype.ext rfl
                map_rel_iff' := Iff.rfl }
            refine ⟨(s(u, v) : Sym2 V).map φ,
              by convert (isBalancedEdge_iso φ).mpr hbal_e, ?_⟩
            ext e'
            simp only [Set.mem_singleton_iff, mem_inducedCutEdgeSet_iff]
            constructor
            · rintro ⟨he', a, b, rfl, ha, hb⟩
              have ha' : a.1 ∈ edgeSide G u v := hLu ▸ ha
              have hb' : b.1 ∈ edgeSide G v u := hRv ▸ hb
              have hab : G.Adj a.1 b.1 := he'
              have hs_eq : s(a.1, b.1) = s(u, v) := by
                by_contra hne
                have hadj_del : (G.deleteEdges {s(u, v)}).Adj a.1 b.1 :=
                  deleteEdges_adj.mpr ⟨hab, hne⟩
                have hr_ub : (G.deleteEdges {s(u, v)}).Reachable u b.1 :=
                  (mem_edgeSide_iff.mp ha').trans hadj_del.reachable
                exact Finset.disjoint_left.mp (edgeSide_disjoint hTree huv)
                  (mem_edgeSide_iff.mpr hr_ub) hb'
              apply Sym2.map.injective (f := Subtype.val) Subtype.val_injective
              change s(a.1, b.1) = s(u, v)
              exact hs_eq
            · intro heq
              rw [heq]
              refine ⟨huv, φ u, φ v, rfl, ?_, ?_⟩
              · change u ∈ L.leafSet; rw [hLu]; exact self_mem_edgeSide G u v
              · change v ∈ R.leafSet; rw [hRv]; exact self_mem_edgeSide G v u
          | left C' r' =>
            simp only [BinTreeContext.plug_left, BinTree.node.injEq] at hplug
            exact balanced_node_of_plug_map hTL hplug.1
          | right l' C' =>
            simp only [BinTreeContext.plug_right, BinTree.node.injEq] at hplug
            exact balanced_node_of_plug_map hTR hplug.2

/-- Every finite tree admits at least one balanced clustering tree. -/
theorem exists_isBalancedClusteringTree_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) : ∃ T : BinTree V, IsBalancedClusteringTree G T :=
  exists_isBalancedClusteringTree_aux (Fintype.card V) rfl hTree

end Papers.arxiv_2105_12093
