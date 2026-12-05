module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2106_04348.Defs
public import Papers.arxiv_2106_04348.TreeDefs
public import Papers.arxiv_2106_04348.TreeEdit
public import Papers.arxiv_2106_04348.TreePsiStep

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Rotate

/-!
# The Yan-Zhu Tree Bijections $\psi_j$ and $\Psi$ (Theorems 2.3 and 2.4)

This module proves under standard Lean axioms that the elementary Yan-Zhu tree transformation
`psiStep` (defined in `TreePsiStep.lean`) preserves the triple of tree statistics
$(\mathrm{cdes}, \mathrm{casc}, \mathrm{eleaf})$, packages the resulting bijection $\psi_j$
(Theorem 2.3, ``), and iterates $\psi_j$ on the largest index $j \ge 2$ with
$k_j \ge 2$ to construct the reduction bijection $\Psi$ (Theorem 2.4, ``) from
`YanZhuTree (multisetOfCounts n k)` to `YanZhuTree (lowerMultiset n ((∑ i, k i) - n + 1))`.

## Main declarations

* `Papers.arxiv_2106_04348.cdes_psiStep`, `Papers.arxiv_2106_04348.casc_psiStep`,
  `Papers.arxiv_2106_04348.eleaf_psiStep`, `Papers.arxiv_2106_04348.psiStep_stats`:
  preservation of $(\mathrm{cdes}, \mathrm{casc}, \mathrm{eleaf})$ under `psiStep (b + 1) b`.
* `Papers.arxiv_2106_04348.psiStepEquiv`, `Papers.arxiv_2106_04348.psiStepEquiv_stats`,
  `Papers.arxiv_2106_04348.shiftCountDown`, `Papers.arxiv_2106_04348.psiStepCountsEquiv`,
  `Papers.arxiv_2106_04348.psiStepCountsEquiv_stats`: Theorem 2.3 ($\psi_j$) on general positive
  multisets and on `multisetOfCounts n k`.
* `Papers.arxiv_2106_04348.psiPotential`, `Papers.arxiv_2106_04348.psiFullEquiv`,
  `Papers.arxiv_2106_04348.psiFullEquiv_stats`: Theorem 2.4 ($\Psi$) reducing
  `multisetOfCounts n k` to `lowerMultiset n ((∑ i, k i) - n + 1)`.
* `Papers.arxiv_2106_04348.exampleSubcase11_spec`,
  `Papers.arxiv_2106_04348.exampleSubcase12_spec`,
  `Papers.arxiv_2106_04348.exampleCase2_spec`: verified concrete examples exercising Subcase 1.1,
  Subcase 1.2, and Case 2.
* `Papers.arxiv_2106_04348.fig2Tree`, `Papers.arxiv_2106_04348.fig2Image`,
  `Papers.arxiv_2106_04348.fig2Subcase11_benchmark`,
  `Papers.arxiv_2106_04348.fig3Tree`, `Papers.arxiv_2106_04348.fig3Image`,
  `Papers.arxiv_2106_04348.fig3Subcase12_benchmark`,
  `Papers.arxiv_2106_04348.fig4Tree`, `Papers.arxiv_2106_04348.fig4Image`,
  `Papers.arxiv_2106_04348.fig4Case2_benchmark`: exact verified benchmarks for Figures 2, 3,
  and 4 of `arXiv:2106.04348`.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`), Section 2,
  lines 349–400: Theorem 2.3 (``), Theorem 2.4 (``), and Figures 2–4
  (``, ``, ``). In line 399, the proof prose of Theorem 2.4
  prints `$k_j > 2$` where the base condition is `$k_i = 1$` for all `$2 \le i \le n$` and
  Theorem 2.3 applies whenever `$k_j > 1$`; `psiFullEquiv` iterates on the largest index with
  `2 ≤ k j` by induction on the potential `∑ i : Fin n, i.val * (k i - 1)`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2106_04348/README.md`.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Preservation of `cdes`, `casc`, and `eleaf` under `psiStep (b + 1) b` -/

/-- Shared relabeling lemma at an even-level parent `par = u.dropLast` when replacing its odd-level
child `u` (labeled `x`) with a tree `S` (rooted at `y`) whose root label `y` does not occur in
`par` or any child of `par`. -/
private theorem even_parent_replace_child_map {M : Multiset ℕ} {T S : OrderedTree ℕ}
    {u : List ℕ} {x y : ℕ} (hT : IsYanZhuTree M T) (hM : ∀ z ∈ M, 0 < z)
    (hu_m : u ∈ T.positions) (hu_o : Odd u.length) (hu_ne : u ≠ [])
    (hu_l : T.labelAtPos u = x) (hS : S.label = y)
    (hpar_y : T.labelAtPos u.dropLast ≠ y)
    (hch_y : ∀ k (hk : k < (T.subtreeAtPos u.dropLast).children.length),
      (T.subtreeAtPos u.dropLast).children[k].label ≠ y) :
    let par := u.dropLast
    let idx := u.getLast hu_ne
    y ∉ T.labelAtPos par :: (T.subtreeAtPos par).children.map OrderedTree.label ∧
      (T.labelAtPos par :: ((T.subtreeAtPos par).children.set idx S).map OrderedTree.label) =
        (T.labelAtPos par :: (T.subtreeAtPos par).children.map OrderedTree.label).map
          (fun z ↦ if z = x then y else z) := by
  set par := u.dropLast; set idx := u.getLast hu_ne
  have hpar_m : par ∈ T.positions := OrderedTree.dropLast_mem_positions hu_m
  have hpar_cat : par ++ [idx] = u := List.dropLast_append_getLast hu_ne
  have hidx_lt : idx < (T.subtreeAtPos par).children.length := by
    have hm := (OrderedTree.mem_positions_append_iff hpar_m [idx]).mp (hpar_cat.symm ▸ hu_m)
    exact ((OrderedTree.cons_mem_positions_iff _ idx []).mp hm).1
  have hpar_even : Even par.length := by
    have hlen : par.length + 1 = u.length := by rw [← hpar_cat]; simp
    rcases hu_o with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hchild_odd : ∀ k, Odd (par ++ [k]).length := fun k ↦ by
    rcases hpar_even with ⟨t, ht⟩; exact ⟨t, by simp; omega⟩
  have hx_pos : 0 < x := hu_l ▸ hT.labelAt_pos_of_ne_nil hM hu_m hu_ne
  have hpar_ne_x : T.labelAtPos par ≠ x := fun hl ↦ by
    have hpar_ne : par ≠ [] := by
      rintro hnil; rw [hnil, OrderedTree.labelAtPos_nil, hT.rootLabel_eq] at hl; omega
    rcases hT.dropLast_odd_of_even_of_ne_nil hpar_m hpar_even hpar_ne with ⟨hm', ho', heq'⟩
    have hup := hT.odd_position_unique hM hm' ho' hu_m hu_o
      ((heq'.symm.trans hl).trans hu_l.symm)
    have hlen := congrArg List.length hup
    have hlp : par.dropLast.length < par.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hpar_ne; omega
    have hlu : par.length + 1 = u.length := by rw [← hpar_cat]; simp
    omega
  have hchild_x_iff : ∀ k (hk : k < (T.subtreeAtPos par).children.length),
      (T.subtreeAtPos par).children[k].label = x ↔ k = idx := fun k hk ↦ by
    constructor
    · intro hl
      have hm : par ++ [k] ∈ T.positions :=
        (OrderedTree.mem_positions_append_iff hpar_m _).mpr
          ((OrderedTree.cons_mem_positions_iff _ k []).mpr ⟨hk, OrderedTree.nil_mem_positions _⟩)
      have hlbl : T.labelAtPos (par ++ [k]) = x := by
        rw [OrderedTree.labelAtPos_append hpar_m, OrderedTree.labelAtPos_cons_of_lt _ hk,
          OrderedTree.labelAtPos_nil]; exact hl
      have hup := hT.odd_position_unique hM hm (hchild_odd k) hu_m hu_o (hlbl.trans hu_l.symm)
      rw [← hpar_cat] at hup
      exact (List.cons.inj (List.append_cancel_left hup)).1
    · rintro rfl
      have : T.labelAtPos (par ++ [idx]) = x := by rw [hpar_cat]; exact hu_l
      simpa [OrderedTree.labelAtPos_append hpar_m,
        OrderedTree.labelAtPos_cons_of_lt _ hidx_lt] using this
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
    refine ⟨hpar_y.symm, fun c hc hcy ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
    exact hch_y k hk hcy
  · simp only [List.map_cons, hpar_ne_x, ↓reduceIte, List.cons.injEq]; refine ⟨trivial, ?_⟩
    apply List.ext_getElem (by simp); intro k hk₁ _
    simp only [List.length_map, List.length_set] at hk₁; simp only [List.getElem_map]
    by_cases hki : k = idx
    · subst hki
      simp only [List.getElem_set_self, hS, (hchild_x_iff idx hidx_lt).mpr rfl, ↓reduceIte]
    · simp only [List.getElem_set_ne (Ne.symm hki), mt (hchild_x_iff k hk₁).mp hki, ↓reduceIte]

private theorem treeStat_psiStep (seqF : List ℕ → ℕ) (treeF : OrderedTree ℕ → ℕ)
    (htree : ∀ lbl cs, treeF (.node lbl cs) =
      seqF (lbl :: cs.map OrderedTree.label) + (cs.map treeF).sum)
    (hrep : ∀ m x, seqF (List.replicate m x) = 0)
    (hrot : ∀ s k, seqF (s.rotate k) = seqF s)
    (hpred : ∀ {s : List ℕ} {x : ℕ}, x ∉ s →
      seqF (s.map fun y ↦ if y = x + 1 then x else y) = seqF s)
    (hsucc : ∀ {s : List ℕ} {x : ℕ}, x + 1 ∉ s →
      seqF (s.map fun y ↦ if y = x then x + 1 else y) = seqF s)
    {M : Multiset ℕ} {T : OrderedTree ℕ} {b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x)
    (ha : 2 ≤ M.count (b + 1)) (hb : 1 ≤ M.count b) :
    treeF (psiStep (b + 1) b T) = treeF T := by
  set a := b + 1; have hab : a ≠ b := by omega
  have hb_pos : 0 < b := hM b (Multiset.count_pos.mp (by omega))
  rcases rightmost_even_props (a := a) hT hM ha with
    ⟨hcs, hua_m, hua_o, hua_l, _, hcs_eq, hsub_ua, hA_lbl, hR_lbl, hea_m, hsub_ea⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, hub_o, hub_l⟩
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set e_a := u_a ++ [A.length]; set B := (T.subtreeAtPos u_b).children
  have hua_ne : u_a ≠ [] := List.ne_nil_of_length_pos (by rcases hua_o with ⟨k, hk⟩; omega)
  have hub_ne : u_b ≠ [] := List.ne_nil_of_length_pos (by rcases hub_o with ⟨k, hk⟩; omega)
  have hB_lbl : ∀ c ∈ B, c.label = b := fun c hc ↦
    (hT.odd_child_rootLabel hub_m hub_o hc).trans hub_l
  have htree_all : ∀ {r : ℕ} (L : List (OrderedTree ℕ)), (∀ c ∈ L, c.label = r) →
      treeF (.node r L) = (L.map treeF).sum := fun L hL ↦ by
    rw [htree, map_rootLabel_eq_replicate_of_all hL, hrep, Nat.zero_add]
  have hR_relabel_seq : (b ∉ R.children.map OrderedTree.label) →
      seqF (b :: R.children.map OrderedTree.label) =
        seqF (a :: R.children.map OrderedTree.label) := fun hb_R ↦ by
    have ha_R : a ∉ R.children.map OrderedTree.label := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨c, hc, hca⟩
      rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
      have hm' : e_a ++ [k] ∈ T.positions :=
        (OrderedTree.mem_positions_append_iff hea_m _).mpr
          ((OrderedTree.cons_mem_positions_iff _ k []).mpr
            ⟨by rwa [hsub_ea], OrderedTree.nil_mem_positions _⟩)
      have ho' : Odd (e_a ++ [k]).length := by
        rcases hua_o with ⟨x, hx⟩; exact ⟨x + 1, by simp [e_a]; omega⟩
      have hl' : T.labelAtPos (e_a ++ [k]) = a := by
        rw [OrderedTree.labelAtPos_append hea_m, hsub_ea, OrderedTree.labelAtPos_cons_of_lt R hk,
          OrderedTree.labelAtPos_nil]; exact hca
      have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm' ho' hl')
      change u_a.length = (e_a ++ [k]).length at hlen
      simp [e_a] at hlen
    have hmap : b :: R.children.map OrderedTree.label =
        (a :: R.children.map OrderedTree.label).map (fun y ↦ if y = b + 1 then b else y) := by
      simp only [List.map_cons, a, ↓reduceIte]; congr 1
      symm; refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
      have hne : y ≠ b + 1 := fun h ↦ ha_R (by rwa [show a = b + 1 from rfl, ← h])
      simp [hne]
    rw [hmap]; exact hpred (by simp [hab.symm, hb_R])
  have hpar_ua_seq : ∀ (hd : IsTreeDescendant e_a u_b) (S : OrderedTree ℕ), S.label = b →
      seqF (T.labelAtPos u_a.dropLast ::
          ((T.subtreeAtPos u_a.dropLast).children.set (u_a.getLast hua_ne) S).map
            OrderedTree.label) =
        seqF (T.labelAtPos u_a.dropLast ::
          (T.subtreeAtPos u_a.dropLast).children.map OrderedTree.label) := fun hd S hS ↦ by
    have hpar_m : u_a.dropLast ∈ T.positions := OrderedTree.dropLast_mem_positions hua_m
    have hpar_len : u_a.dropLast.length + 1 = u_a.length := by
      rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hua_ne; omega
    have hpar_even : Even u_a.dropLast.length := by
      rcases hua_o with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have hlen_ub : u_a.length + 1 ≤ u_b.length := by
      have := ((isTreeDescendant_iff_prefix _ _).mp hd).length_le
      simp [e_a] at this; omega
    rcases even_parent_replace_child_map hT hM hua_m hua_o hua_ne hua_l hS
      (fun hl ↦ by
        have hne : u_a.dropLast ≠ [] := by
          rintro hnil; rw [hnil, OrderedTree.labelAtPos_nil, hT.rootLabel_eq] at hl; omega
        rcases hT.dropLast_odd_of_even_of_ne_nil hpar_m hpar_even hne with ⟨hm', ho', heq'⟩
        have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm' ho' (heq'.symm.trans hl))
        change u_b.length = u_a.dropLast.dropLast.length at hlen
        simp [List.length_dropLast] at hlen; omega)
      (fun k hk hl ↦ by
        have hm : u_a.dropLast ++ [k] ∈ T.positions :=
          (OrderedTree.mem_positions_append_iff hpar_m _).mpr
            ((OrderedTree.cons_mem_positions_iff _ k []).mpr ⟨hk, OrderedTree.nil_mem_positions _⟩)
        have ho : Odd (u_a.dropLast ++ [k]).length := by
          rcases hpar_even with ⟨t, ht⟩
          exact ⟨t, by rw [List.length_append, List.length_singleton, ht]; omega⟩
        have hlbl : T.labelAtPos (u_a.dropLast ++ [k]) = b := by
          rw [OrderedTree.labelAtPos_append hpar_m, OrderedTree.labelAtPos_cons_of_lt _ hk,
            OrderedTree.labelAtPos_nil]; exact hl
        have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm ho hlbl)
        change u_b.length = (u_a.dropLast ++ [k]).length at hlen
        rw [List.length_append, List.length_singleton] at hlen; omega) with ⟨hnot, hmap⟩
    rw [hmap]; exact hpred hnot
  by_cases hd : IsTreeDescendant e_a u_b
  · set q := u_b.drop e_a.length
    have hdesc : u_b = e_a ++ q :=
      (prefix_eq_append_drop ((isTreeDescendant_iff_prefix _ _).mp hd)).symm
    have hq_o : Odd q.length :=
      odd_of_odd_add_succ hua_o (by
        have : u_b.length = u_a.length + (q.length + 1) := by rw [hdesc]; simp [e_a]
        rwa [← this])
    have hAB_sum : ∀ (R' : OrderedTree ℕ), R'.label = b →
        (B.map treeF).sum + treeF R' = (A.map treeF).sum + treeF R →
        treeF (replaceAt u_a (.node b (B ++ [R'])) T) = treeF T := fun R' hR' hsum ↦ by
      have hmod := treeStat_modifyAt_of_ne_nil seqF treeF htree
        (fun _ ↦ OrderedTree.node b (B ++ [R'])) hua_m hua_ne
      dsimp only at hmod
      rw [hpar_ua_seq hd (.node b (B ++ [R'])) (OrderedTree.label_node _ _)] at hmod
      have hsub_eq : treeF (.node b (B ++ [R'])) = treeF (T.subtreeAtPos u_a) := by
        rw [hsub_ua, htree_all (B ++ [R']) (fun c hc ↦ by
          rcases List.mem_append.mp hc with hcB | hcR
          · exact hB_lbl c hcB
          · rw [List.mem_singleton.mp hcR]; exact hR')]
        rw [htree_all (A ++ [R]) (fun c hc ↦ by
          rcases List.mem_append.mp hc with hcA | hcR
          · exact hA_lbl c hcA
          · rw [List.mem_singleton.mp hcR]; exact hR_lbl)]
        simpa using hsum
      rw [replaceAt_def]; omega
    rcases q with _ | ⟨l, _ | ⟨m, q'⟩⟩
    · simp at hq_o
    · rw [psiStep_eq_case11 hcs hdesc]
      set left := R.children.take l; set right := R.children.drop (l + 1)
      refine hAB_sum (.node b (right ++ [.node a A] ++ left)) (OrderedTree.label_node _ _) ?_
      rcases case11_child_props hT hM ha hb hcs hdesc with ⟨_, _, _, hR_node⟩
      have hR_eq : R = .node a (left ++ [.node b B] ++ right) := hR_node
      conv_rhs => rw [hR_eq]
      rw [htree, htree]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, OrderedTree.label_node,
        htree_all A hA_lbl, htree_all B hB_lbl]
      have hseq_rot : seqF (b :: (right.map OrderedTree.label ++ [a] ++
          left.map OrderedTree.label)) =
          seqF (a :: (left.map OrderedTree.label ++ [b] ++
            right.map OrderedTree.label)) := by
        rw [← list_rotate_split a b (left.map OrderedTree.label)
          (right.map OrderedTree.label)]
        exact hrot _ _
      rw [hseq_rot]; omega
    · set q := l :: m :: q'
      have hqlen : 2 ≤ q.length := by simp [q]
      have hq_ne : q ≠ [] := by simp [q]
      rw [psiStep_eq_case12 hcs hqlen hdesc]
      set R₁ := replaceAt q (.node a A) R; set R' := R₁.relabelRoot b
      refine hAB_sum R' (by simp [R']) ?_
      have hq_m : q ∈ R.positions := by
        have := (OrderedTree.mem_positions_append_iff hea_m q).mp (hdesc ▸ hub_m)
        rwa [hsub_ea] at this
      have hsub_q : R.subtreeAtPos q = .node b B := by
        have h1 : T.subtreeAtPos u_b = R.subtreeAtPos q := by
          rw [hdesc, OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
        rw [← h1, ← hub_l, OrderedTree.labelAtPos_def, OrderedTree.node_label_children]
      have hR₁_children_map : R₁.children.map OrderedTree.label =
          R.children.map OrderedTree.label := by
        rcases (OrderedTree.cons_mem_positions_iff R l (m :: q')).mp hq_m with ⟨hl, _⟩
        rw [show R₁ = modifyAt (fun _ ↦ OrderedTree.node a A) (l :: m :: q') R from
          replaceAt_def q (.node a A) R, modifyAt_cons_of_lt _ hl]
        simp only [OrderedTree.children_node, List.map_set,
          rootLabel_modifyAt_of_ne_nil _ (List.cons_ne_nil m q')]
        have hrl : R.children[l].label =
            (R.children.map OrderedTree.label)[l]'(by simpa using hl) := by simp
        rw [hrl, List.set_getElem_self]
      have hb_not_R : b ∉ R.children.map OrderedTree.label := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨c, hc, hcb⟩
        rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
        have hm' : e_a ++ [k] ∈ T.positions :=
          (OrderedTree.mem_positions_append_iff hea_m _).mpr
            ((OrderedTree.cons_mem_positions_iff _ k []).mpr
              ⟨by rwa [hsub_ea], OrderedTree.nil_mem_positions _⟩)
        have ho' : Odd (e_a ++ [k]).length := by
          rcases hua_o with ⟨x, hx⟩; exact ⟨x + 1, by simp [e_a]; omega⟩
        have hl' : T.labelAtPos (e_a ++ [k]) = b := by
          rw [OrderedTree.labelAtPos_append hea_m, hsub_ea, OrderedTree.labelAtPos_cons_of_lt R hk,
            OrderedTree.labelAtPos_nil]; exact hcb
        have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm' ho' hl')
        change u_b.length = (e_a ++ [k]).length at hlen
        rw [hdesc] at hlen; simp [q] at hlen
      have hR₁_lbl : R₁.label = a := by
        dsimp only [R₁]; rw [replaceAt_def, rootLabel_modifyAt_of_ne_nil _ hq_ne, hR_lbl]
      have htree_R'_R₁ : treeF R' = treeF R₁ := by
        have hR₁_eq : R₁ = .node a R₁.children := by
          rw [← hR₁_lbl, OrderedTree.node_label_children]
        conv_lhs => rw [show R' = R₁.relabelRoot b from rfl, hR₁_eq]
        conv_rhs => rw [hR₁_eq]
        simp only [OrderedTree.relabelRoot_node, htree, hR₁_children_map, hR_relabel_seq hb_not_R]
      have hmod_R := treeStat_modifyAt_of_ne_nil seqF treeF htree
        (fun _ ↦ OrderedTree.node a A) hq_m hq_ne
      dsimp only at hmod_R
      have hpar_eq : u_b.dropLast = e_a ++ q.dropLast := by
        rw [hdesc, List.dropLast_append_of_ne_nil hq_ne]
      have hidx_eq : u_b.getLast hub_ne = q.getLast hq_ne := by
        have haux : ∀ (L : List ℕ) (hL : L ≠ []), L = e_a ++ q →
            L.getLast hL = q.getLast hq_ne := by
          rintro _ _ rfl; simp [hq_ne]
        exact haux u_b hub_ne hdesc
      have hsub_pb : T.subtreeAtPos u_b.dropLast = R.subtreeAtPos q.dropLast := by
        rw [hpar_eq, OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
      have hlbl_pb : T.labelAtPos u_b.dropLast = R.labelAtPos q.dropLast := by
        rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def]
        exact congrArg OrderedTree.label hsub_pb
      have hpar_q_seq :
          seqF (R.labelAtPos q.dropLast ::
            ((R.subtreeAtPos q.dropLast).children.set (q.getLast hq_ne) (.node a A)).map
              OrderedTree.label) =
          seqF (R.labelAtPos q.dropLast ::
            (R.subtreeAtPos q.dropLast).children.map OrderedTree.label) := by
        rw [← hlbl_pb, ← hsub_pb, ← hidx_eq]
        have hpb_m : u_b.dropLast ∈ T.positions := OrderedTree.dropLast_mem_positions hub_m
        have hpb_even : Even u_b.dropLast.length := by
          have : u_b.dropLast.length + 1 = u_b.length := by
            rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hub_ne; omega
          rcases hub_o with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hpb_len : u_a.length + 2 ≤ u_b.dropLast.length := by
          rw [hpar_eq]; simp [e_a, q]
        rcases even_parent_replace_child_map hT hM hub_m hub_o hub_ne hub_l
          (S := .node a A) (OrderedTree.label_node _ _)
          (fun hl ↦ by
            have hne : u_b.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
            rcases hT.dropLast_odd_of_even_of_ne_nil hpb_m hpb_even hne with ⟨hm', ho', heq'⟩
            have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm' ho' (heq'.symm.trans hl))
            change u_a.length = u_b.dropLast.dropLast.length at hlen
            rw [List.length_dropLast] at hlen; omega)
          (fun k hk hl ↦ by
            have hm : u_b.dropLast ++ [k] ∈ T.positions :=
              (OrderedTree.mem_positions_append_iff hpb_m _).mpr
                ((OrderedTree.cons_mem_positions_iff _ k []).mpr
                  ⟨hk, OrderedTree.nil_mem_positions _⟩)
            have ho : Odd (u_b.dropLast ++ [k]).length := by
              rcases hpb_even with ⟨t, ht⟩
              exact ⟨t, by rw [List.length_append, List.length_singleton, ht]; omega⟩
            have hlbl : T.labelAtPos (u_b.dropLast ++ [k]) = a := by
              rw [OrderedTree.labelAtPos_append hpb_m, OrderedTree.labelAtPos_cons_of_lt _ hk,
                OrderedTree.labelAtPos_nil]; exact hl
            have hlen := congrArg List.length (oddPosOf_eq_of hT hM hm ho hlbl)
            change u_a.length = (u_b.dropLast ++ [k]).length at hlen
            rw [List.length_append, List.length_singleton] at hlen; omega) with ⟨hnot, hmap⟩
        rw [hmap]; exact hsucc hnot
      rw [hpar_q_seq, hsub_q, htree_all B hB_lbl, htree_all A hA_lbl] at hmod_R
      rw [htree_R'_R₁]; dsimp only [R₁]; rw [replaceAt_def]; omega
  · rw [psiStep_eq_case2 hcs hd]
    set T₁ := dropLastChildAt u_a T
    have hu_ne : u_a ≠ u_b := fun heq ↦ by
      have h1 : T.labelAtPos u_a = T.labelAtPos u_b := congrArg T.labelAtPos heq
      rw [hua_l, hub_l] at h1; exact hab h1
    have hea_eq : e_a = u_a ++ [(T.subtreeAtPos u_a).children.length - 1] := by simp [e_a, A, cs_a]
    have hub_m₁ : u_b ∈ T₁.positions :=
      (mem_positions_dropLastChildAt_iff hua_m hcs u_b).mpr ⟨hub_m, hea_eq ▸ hd⟩
    have hpres_ub := dropLastChildAt_pres_of_ne hua_m hcs hub_m₁ hu_ne.symm
    have hB₁_lbl : ∀ c ∈ (T₁.subtreeAtPos u_b).children, c.label = b := fun c hc ↦ by
      rcases List.mem_map.mp (hpres_ub.2 ▸ List.mem_map_of_mem hc) with ⟨c₀, hc₀, hce⟩
      exact hce.symm.trans ((hT.odd_child_rootLabel hub_m hub_o hc₀).trans hub_l)
    have hmod₁ := treeStat_modifyAt_of_pres seqF treeF htree (fun _ ↦ by simp) hua_m
      (f := fun t ↦ OrderedTree.node t.label t.children.dropLast)
    have hmod₂ := treeStat_modifyAt_of_pres seqF treeF htree (fun _ ↦ by simp) hub_m₁
      (f := fun t ↦ OrderedTree.node t.label (t.children ++ [R.relabelRoot b]))
    have hdrop_diff : treeF T = treeF T₁ + treeF R := by
      have h1 : treeF (T.subtreeAtPos u_a) = (A.map treeF).sum + treeF R := by
        rw [hsub_ua, htree_all (A ++ [R]) (fun c hc ↦ by
          rcases List.mem_append.mp hc with hcA | hcR
          · exact hA_lbl c hcA
          · rw [List.mem_singleton.mp hcR]; exact hR_lbl)]; simp
      have h2 : treeF (.node (T.subtreeAtPos u_a).label (T.subtreeAtPos u_a).children.dropLast) =
          (A.map treeF).sum := by
        rw [show (T.subtreeAtPos u_a).label = a by rwa [← OrderedTree.labelAtPos_def],
          htree_all A hA_lbl]
      dsimp only [T₁]; rw [dropLastChildAt_def]; omega
    have happ_diff : treeF (appendChildAt u_b (R.relabelRoot b) T₁) =
        treeF T₁ + treeF (R.relabelRoot b) := by
      have hub₁_lbl : (T₁.subtreeAtPos u_b).label = b := by
        rw [← OrderedTree.labelAtPos_def]; exact hpres_ub.1.trans hub_l
      have h1 : treeF (T₁.subtreeAtPos u_b) = ((T₁.subtreeAtPos u_b).children.map treeF).sum := by
        conv_lhs => rw [← (T₁.subtreeAtPos u_b).node_label_children, hub₁_lbl]
        exact htree_all _ hB₁_lbl
      have h2 : treeF (.node (T₁.subtreeAtPos u_b).label
          ((T₁.subtreeAtPos u_b).children ++ [R.relabelRoot b])) =
          ((T₁.subtreeAtPos u_b).children.map treeF).sum + treeF (R.relabelRoot b) := by
        rw [hub₁_lbl, htree_all _ (fun c hc ↦ by
          rcases List.mem_append.mp hc with hcB | hcR
          · exact hB₁_lbl c hcB
          · rw [List.mem_singleton.mp hcR]; simp)]; simp
      rw [appendChildAt_def]; omega
    have hb_not_R : b ∉ R.children.map OrderedTree.label := fun hm ↦ by
      rcases List.mem_map.mp hm with ⟨c, hc, hcb⟩
      rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
      have hm' : e_a ++ [k] ∈ T.positions :=
        (OrderedTree.mem_positions_append_iff hea_m _).mpr
          ((OrderedTree.cons_mem_positions_iff _ k []).mpr
            ⟨by rwa [hsub_ea], OrderedTree.nil_mem_positions _⟩)
      have ho' : Odd (e_a ++ [k]).length := by
        rcases hua_o with ⟨x, hx⟩; exact ⟨x + 1, by simp [e_a]; omega⟩
      have hl' : T.labelAtPos (e_a ++ [k]) = b := by
        rw [OrderedTree.labelAtPos_append hea_m, hsub_ea, OrderedTree.labelAtPos_cons_of_lt R hk,
          OrderedTree.labelAtPos_nil]; exact hcb
      exact hd ((isTreeDescendant_iff_prefix _ _).mpr
        ⟨[k], (oddPosOf_eq_of hT hM hm' ho' hl').symm⟩)
    have htree_Rrel : treeF (R.relabelRoot b) = treeF R := by
      have hR_eq : R = .node a R.children := by
        rw [← hR_lbl, OrderedTree.node_label_children]
      conv_lhs => rw [hR_eq]
      conv_rhs => rw [hR_eq]
      simp only [OrderedTree.relabelRoot_node, htree, hR_relabel_seq hb_not_R]
    change treeF (appendChildAt u_b (R.relabelRoot b) T₁) = treeF T
    omega

/-- `psiStep (b + 1) b` preserves cyclic descents `cdes`. -/
theorem cdes_psiStep {M : Multiset ℕ} {T : OrderedTree ℕ} {b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x)
    (ha : 2 ≤ M.count (b + 1)) (hb : 1 ≤ M.count b) :
    cdes (psiStep (b + 1) b T) = cdes T :=
  treeStat_psiStep seqCdes cdes (fun lbl cs ↦ by rw [cdes_node, vertexCdes_def])
    seqCdes_replicate seqCdes_rotate seqCdes_map_pred_of_not_mem seqCdes_map_succ_of_not_mem
    hT hM ha hb

/-- `psiStep (b + 1) b` preserves cyclic ascents `casc`. -/
theorem casc_psiStep {M : Multiset ℕ} {T : OrderedTree ℕ} {b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x)
    (ha : 2 ≤ M.count (b + 1)) (hb : 1 ≤ M.count b) :
    casc (psiStep (b + 1) b T) = casc T :=
  treeStat_psiStep seqCasc casc (fun lbl cs ↦ by rw [casc_node, vertexCasc_def])
    seqCasc_replicate seqCasc_rotate seqCasc_map_pred_of_not_mem seqCasc_map_succ_of_not_mem
    hT hM ha hb

/-- `psiStep a b` preserves even-level leaves `eleaf` whenever `2 ≤ M.count a` and
`1 ≤ M.count b`. -/
theorem eleaf_psiStep {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b) :
    eleaf (psiStep a b T) = eleaf T := by
  rcases rightmost_even_props (a := a) hT hM ha with
    ⟨hcs, hua_m, hua_o, _, _, hcs_eq, _, _, _, hea_m, hsub_ea⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, hub_o, hub_l⟩
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set e_a := u_a ++ [A.length]; set B := (T.subtreeAtPos u_b).children
  have hcs_el : ((T.subtreeAtPos u_a).children.map eleaf).sum = (A.map eleaf).sum + eleaf R := by
    rw [show (T.subtreeAtPos u_a).children = A ++ [R] from hcs_eq.symm]; simp
  by_cases hd : IsTreeDescendant e_a u_b
  · set q := u_b.drop e_a.length
    have hdesc : u_b = e_a ++ q :=
      (prefix_eq_append_drop ((isTreeDescendant_iff_prefix _ _).mp hd)).symm
    have hq_o : Odd q.length :=
      odd_of_odd_add_succ hua_o (by
        have : u_b.length = u_a.length + (q.length + 1) := by rw [hdesc]; simp [e_a]
        rwa [← this])
    rcases q with _ | ⟨l, _ | ⟨m, q'⟩⟩
    · simp at hq_o
    · rw [psiStep_eq_case11 hcs hdesc]
      set left := R.children.take l; set right := R.children.drop (l + 1)
      set R' := OrderedTree.node b (right ++ [.node a A] ++ left)
      rcases case11_child_props hT hM ha hb hcs hdesc with ⟨_, _, _, hR_node⟩
      have hR_eq : R = .node a (left ++ [.node b B] ++ right) := hR_node
      have hmod := eleaf_modifyAt_odd (fun _ ↦ OrderedTree.node b (B ++ [R'])) hua_m hua_o
      have hR_el : eleaf R + (A.map eleaf).sum = eleaf R' + (B.map eleaf).sum := by
        conv_lhs => rw [hR_eq]
        rw [eleaf_node_of_ne_nil _ (by simp), eleaf_node_of_ne_nil _ (by simp)]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, OrderedTree.children_node]; omega
      simp only [OrderedTree.children_node, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmod
      change eleaf (replaceAt u_a (.node b (B ++ [R'])) T) = eleaf T
      rw [replaceAt_def]; omega
    · set q := l :: m :: q'
      rw [psiStep_eq_case12 hcs (by simp [q]) hdesc]
      set R' := (replaceAt q (.node a A) R).relabelRoot b
      have hq_m : q ∈ R.positions := by
        have := (OrderedTree.mem_positions_append_iff hea_m q).mp (hdesc ▸ hub_m)
        rwa [hsub_ea] at this
      have hsub_q : R.subtreeAtPos q = .node b B := by
        have h1 : T.subtreeAtPos u_b = R.subtreeAtPos q := by
          rw [hdesc, OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
        rw [← h1, ← hub_l, OrderedTree.labelAtPos_def, OrderedTree.node_label_children]
      have hmod := eleaf_modifyAt_odd (fun _ ↦ OrderedTree.node b (B ++ [R'])) hua_m hua_o
      have hmod_R := eleaf_modifyAt_odd (fun _ ↦ OrderedTree.node a A) hq_m hq_o
      rw [hsub_q] at hmod_R
      have hR'_el : eleaf R' = eleaf (replaceAt q (.node a A) R) := eleaf_relabelRoot b _
      simp only [OrderedTree.children_node, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmod hmod_R
      change eleaf (replaceAt u_a (.node b (B ++ [R'])) T) = eleaf T
      rw [replaceAt_def] at hR'_el ⊢; omega
  · rw [psiStep_eq_case2 hcs hd]
    set T₁ := dropLastChildAt u_a T
    have hea_eq : e_a = u_a ++ [(T.subtreeAtPos u_a).children.length - 1] := by simp [e_a, A, cs_a]
    have hub_m₁ : u_b ∈ T₁.positions :=
      (mem_positions_dropLastChildAt_iff hua_m hcs u_b).mpr ⟨hub_m, hea_eq ▸ hd⟩
    have hmod₁ := eleaf_modifyAt_odd
      (fun t ↦ OrderedTree.node t.label t.children.dropLast) hua_m hua_o
    have hmod₂ := eleaf_modifyAt_odd
      (fun t ↦ OrderedTree.node t.label (t.children ++ [R.relabelRoot b])) hub_m₁ hub_o
    simp only [OrderedTree.children_node, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, eleaf_relabelRoot] at hmod₁ hmod₂
    dsimp only [A, cs_a] at hcs_el
    change eleaf (appendChildAt u_b (R.relabelRoot b) T₁) = eleaf T
    dsimp only [T₁] at hmod₂ ⊢
    rw [dropLastChildAt_def] at hmod₂ ⊢
    rw [appendChildAt_def]; omega

/-- Joint preservation of `(cdes, casc, eleaf)` under `psiStep (b + 1) b`. -/
theorem psiStep_stats {M : Multiset ℕ} {T : OrderedTree ℕ} {b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x)
    (ha : 2 ≤ M.count (b + 1)) (hb : 1 ≤ M.count b) :
    (cdes T, casc T, eleaf T) =
      (cdes (psiStep (b + 1) b T), casc (psiStep (b + 1) b T), eleaf (psiStep (b + 1) b T)) := by
  rw [cdes_psiStep hT hM ha hb, casc_psiStep hT hM ha hb, eleaf_psiStep hT hM ha hb]

/-! ### Theorem 2.3 (``): The Bijection $\psi_j$ -/

/-- Transport of `YanZhuTree` along an equality of multisets (fixing the underlying tree). -/
def yanZhuTreeEquivOfEq {M₁ M₂ : Multiset ℕ} (h : M₁ = M₂) : YanZhuTree M₁ ≃ YanZhuTree M₂ where
  toFun T := ⟨T.1, h ▸ T.2⟩
  invFun T := ⟨T.1, h.symm ▸ T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem yanZhuTreeEquivOfEq_val {M₁ M₂ : Multiset ℕ} (h : M₁ = M₂) (T : YanZhuTree M₁) :
    (yanZhuTreeEquivOfEq h T).1 = T.1 := by rfl

/-- Elementary multiset-shifting tree bijection $\psi_j$: for any positive multiset `M` and `j ≥ 2`
with `1 ≤ M.count (j - 1)` and `2 ≤ M.count j`, `psiStep j (j - 1)` gives a bijection between
`YanZhuTree M` and `YanZhuTree ((j - 1) ::ₘ M.erase j)`. -/
def psiStepEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) :
    YanZhuTree M ≃ YanZhuTree ((j - 1) ::ₘ M.erase j) where
  toFun T := ⟨psiStep j (j - 1) T.1, isYanZhuTree_psiStep T.2 hpos (by omega) hkj hjm⟩
  invFun T :=
    ⟨psiStep (j - 1) j T.1, by
      rcases multiset_shift_counts (M := M) (a := j) (b := j - 1) (by omega) hkj with
        ⟨hca, hcb, _, hback⟩
      have hpos' := multiset_pos_shift (a := j) hpos hjm
      have hmem := isYanZhuTree_psiStep (a := j - 1) (b := j) T.2 hpos' (by omega)
        (by rw [hcb]; omega) (by rw [hca]; omega)
      rwa [hback] at hmem⟩
  left_inv T := Subtype.ext (psiStep_invol T.2 hpos (by omega) hkj hjm)
  right_inv T := Subtype.ext <| by
    rcases multiset_shift_counts (M := M) (a := j) (b := j - 1) (by omega) hkj with
      ⟨hca, hcb, _, _⟩
    have hpos' := multiset_pos_shift (a := j) hpos hjm
    exact psiStep_invol T.2 hpos' (by omega) (by rw [hcb]; omega) (by rw [hca]; omega)

@[simp] theorem psiStepEquiv_val {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) (T : YanZhuTree M) :
    (psiStepEquiv hpos hj hjm hkj T).1 = psiStep j (j - 1) T.1 := by rfl

/-- `psiStepEquiv` preserves `cdes`. -/
theorem cdes_psiStepEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) (T : YanZhuTree M) :
    cdes (psiStepEquiv hpos hj hjm hkj T).1 = cdes T.1 := by
  have hj_eq : j = (j - 1) + 1 := by omega
  rw [psiStepEquiv_val, hj_eq]; exact cdes_psiStep T.2 hpos (hj_eq ▸ hkj) hjm

/-- `psiStepEquiv` preserves `casc`. -/
theorem casc_psiStepEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) (T : YanZhuTree M) :
    casc (psiStepEquiv hpos hj hjm hkj T).1 = casc T.1 := by
  have hj_eq : j = (j - 1) + 1 := by omega
  rw [psiStepEquiv_val, hj_eq]; exact casc_psiStep T.2 hpos (hj_eq ▸ hkj) hjm

/-- `psiStepEquiv` preserves `eleaf`. -/
theorem eleaf_psiStepEquiv {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) (T : YanZhuTree M) :
    eleaf (psiStepEquiv hpos hj hjm hkj T).1 = eleaf T.1 :=
  eleaf_psiStep T.2 hpos hkj hjm

/-- Joint statistic preservation `(cdes, casc, eleaf) T = (cdes, casc, eleaf) (ψ_j T)` under
`psiStepEquiv`. -/
theorem psiStepEquiv_stats {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) {j : ℕ} (hj : 2 ≤ j)
    (hjm : 1 ≤ M.count (j - 1)) (hkj : 2 ≤ M.count j) (T : YanZhuTree M) :
    (cdes T.1, casc T.1, eleaf T.1) =
      (cdes (psiStepEquiv hpos hj hjm hkj T).1,
       casc (psiStepEquiv hpos hj hjm hkj T).1,
       eleaf (psiStepEquiv hpos hj hjm hkj T).1) := by
  rw [cdes_psiStepEquiv, casc_psiStepEquiv, eleaf_psiStepEquiv]

/-- Decrements multiplicity at index `j` by 1 and increments multiplicity at index `j - 1` by 1. -/
def shiftCountDown {n : ℕ} (k : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  fun i ↦ if i = j then k i - 1 else if i.val + 1 = j.val then k i + 1 else k i

/-- Definitional unfolding of `shiftCountDown`. -/
theorem shiftCountDown_def {n : ℕ} (k : Fin n → ℕ) (j : Fin n) (i : Fin n) :
    shiftCountDown k j i =
      if i = j then k i - 1 else if i.val + 1 = j.val then k i + 1 else k i := by rfl

/-- Shifting multiplicity down at `j` (`1 ≤ j.val`) replaces one copy of `j.val + 1` with `j.val`
in `multisetOfCounts n k`. -/
theorem multisetOfCounts_shiftCountDown {n : ℕ} {k : Fin n → ℕ} {j : Fin n} (hj : 1 ≤ j.val) :
    multisetOfCounts n (shiftCountDown k j) =
      j.val ::ₘ (multisetOfCounts n k).erase (j.val + 1) := by
  ext x
  rw [count_multisetOfCounts]
  by_cases hxj : x = j.val
  · subst hxj
    have h1 : 1 ≤ j.val ∧ j.val ≤ n := ⟨hj, by omega⟩
    simp only [h1, shiftCountDown_def, Multiset.count_cons_self,
      Multiset.count_erase_of_ne (by omega : j.val ≠ j.val + 1), count_multisetOfCounts]
    have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := by rw [ne_eq, Fin.ext_iff]; dsimp; omega
    have hpr : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 = j.val := by dsimp; omega
    simp [hne, hpr]
  · rw [Multiset.count_cons_of_ne hxj]
    by_cases hxj1 : x = j.val + 1
    · subst hxj1
      have h1 : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n := ⟨by omega, by omega⟩
      simp only [h1, shiftCountDown_def, Multiset.count_erase_self, count_multisetOfCounts]
      simp
    · rw [Multiset.count_erase_of_ne hxj1, count_multisetOfCounts]
      by_cases h1 : 1 ≤ x ∧ x ≤ n
      · simp only [h1, shiftCountDown_def]
        have hne : (⟨x - 1, by omega⟩ : Fin n) ≠ j := by rw [ne_eq, Fin.ext_iff]; dsimp; omega
        have hpr : (⟨x - 1, by omega⟩ : Fin n).val + 1 ≠ j.val := by dsimp; omega
        simp [hne, hpr]
      · simp only [h1, ↓reduceDIte]

/-- Elementary tree bijection $\psi_j$ on `multisetOfCounts n k`: replacing one copy of `j.val + 1`
(for `1 ≤ j.val` and `2 ≤ k j`) with `j.val` gives a bijection of Yan-Zhu trees. -/
def psiStepCountsEquiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) :
    YanZhuTree (multisetOfCounts n k) ≃ YanZhuTree (multisetOfCounts n (shiftCountDown k j)) :=
  (psiStepEquiv (fun _ ↦ pos_of_mem_multisetOfCounts) (j := j.val + 1) (by omega)
    (by
      have hjm : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 = j.val := by dsimp; omega
      have hcnt := count_multisetOfCounts_val_add_one n k ⟨j.val - 1, by omega⟩
      rw [hjm] at hcnt
      simpa [Nat.add_sub_cancel, hcnt] using hk ⟨j.val - 1, by omega⟩)
    (by simpa using hkj)).trans
    (yanZhuTreeEquivOfEq (by
      simpa [Nat.add_sub_cancel] using (multisetOfCounts_shiftCountDown (k := k) hj).symm))

/-- `psiStepCountsEquiv` preserves `cdes`. -/
theorem cdes_psiStepCountsEquiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) (T : YanZhuTree (multisetOfCounts n k)) :
    cdes (psiStepCountsEquiv hk hj hkj T).1 = cdes T.1 := by
  unfold psiStepCountsEquiv; simp only [Equiv.trans_apply, yanZhuTreeEquivOfEq_val]
  exact cdes_psiStepEquiv _ _ _ _ T

/-- `psiStepCountsEquiv` preserves `casc`. -/
theorem casc_psiStepCountsEquiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) (T : YanZhuTree (multisetOfCounts n k)) :
    casc (psiStepCountsEquiv hk hj hkj T).1 = casc T.1 := by
  unfold psiStepCountsEquiv; simp only [Equiv.trans_apply, yanZhuTreeEquivOfEq_val]
  exact casc_psiStepEquiv _ _ _ _ T

/-- `psiStepCountsEquiv` preserves `eleaf`. -/
theorem eleaf_psiStepCountsEquiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) (T : YanZhuTree (multisetOfCounts n k)) :
    eleaf (psiStepCountsEquiv hk hj hkj T).1 = eleaf T.1 := by
  unfold psiStepCountsEquiv; simp only [Equiv.trans_apply, yanZhuTreeEquivOfEq_val]
  exact eleaf_psiStepEquiv _ _ _ _ T

/-- Joint preservation of `(cdes, casc, eleaf)` under `psiStepCountsEquiv`. -/
theorem psiStepCountsEquiv_stats {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) (T : YanZhuTree (multisetOfCounts n k)) :
    (cdes T.1, casc T.1, eleaf T.1) =
      (cdes (psiStepCountsEquiv hk hj hkj T).1,
       casc (psiStepCountsEquiv hk hj hkj T).1,
       eleaf (psiStepCountsEquiv hk hj hkj T).1) := by
  rw [cdes_psiStepCountsEquiv, casc_psiStepCountsEquiv, eleaf_psiStepCountsEquiv]

/-! ### Theorem 2.4 (``): The Iterated Bijection $\Psi$ -/

/-- Exact descent potential $\sum_{i=1}^n (i - 1)(k_i - 1)$ for iterating $\psi_j$; each step
decreases it by exactly $1$. -/
def psiPotential {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, i.val * (k i - 1)

private theorem one_le_shiftCountDown {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hkj : 2 ≤ k j) (i : Fin n) : 1 ≤ shiftCountDown k j i := by
  rw [shiftCountDown_def]; split_ifs with h1 h2
  · subst h1; omega
  · have := hk i; omega
  · exact hk i

private theorem sum_shiftCountDown {n : ℕ} {k : Fin n → ℕ} {j : Fin n}
    (hj : 1 ≤ j.val) (hkj : 1 ≤ k j) :
    ∑ i : Fin n, shiftCountDown k j i = ∑ i : Fin n, k i := by
  let jm : Fin n := ⟨j.val - 1, by omega⟩
  have hjm_ne : jm ≠ j := by rw [ne_eq, Fin.ext_iff]; dsimp [jm]; omega
  have hjm_val : jm.val + 1 = j.val := by dsimp [jm]; omega
  have hsplit : ∀ f : Fin n → ℕ,
      ∑ i : Fin n, f i = f j + f jm + ∑ i ∈ (Finset.univ.erase j).erase jm, f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ j),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hjm_ne, Finset.mem_univ jm⟩), add_assoc]
  rw [hsplit (shiftCountDown k j), hsplit k]
  have hrest : ∑ i ∈ (Finset.univ.erase j).erase jm, shiftCountDown k j i =
      ∑ i ∈ (Finset.univ.erase j).erase jm, k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_jm : i ≠ jm := (Finset.mem_erase.mp hi).1
    have hi_j : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi_pred : i.val + 1 ≠ j.val := fun heq ↦ hi_jm (Fin.ext (by dsimp [jm]; omega))
    simp [shiftCountDown_def, hi_j, hi_pred]
  rw [hrest]
  simp only [shiftCountDown_def, ↓reduceIte, hjm_ne, hjm_val]; omega

private theorem psiPotential_shiftCountDown {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    {j : Fin n} (hj : 1 ≤ j.val) (hkj : 2 ≤ k j) :
    psiPotential (shiftCountDown k j) + 1 = psiPotential k := by
  let jm : Fin n := ⟨j.val - 1, by omega⟩
  have hjm_ne : jm ≠ j := by rw [ne_eq, Fin.ext_iff]; dsimp [jm]; omega
  have hjm_val : jm.val + 1 = j.val := by dsimp [jm]; omega
  have hsplit : ∀ f : Fin n → ℕ,
      ∑ i : Fin n, f i = f j + f jm + ∑ i ∈ (Finset.univ.erase j).erase jm, f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ j),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hjm_ne, Finset.mem_univ jm⟩), add_assoc]
  unfold psiPotential
  rw [hsplit (fun i ↦ i.val * (shiftCountDown k j i - 1)), hsplit (fun i ↦ i.val * (k i - 1))]
  have hrest : ∑ i ∈ (Finset.univ.erase j).erase jm, i.val * (shiftCountDown k j i - 1) =
      ∑ i ∈ (Finset.univ.erase j).erase jm, i.val * (k i - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_jm : i ≠ jm := (Finset.mem_erase.mp hi).1
    have hi_j : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi_pred : i.val + 1 ≠ j.val := fun heq ↦ hi_jm (Fin.ext (by dsimp [jm]; omega))
    simp [shiftCountDown_def, hi_j, hi_pred]
  rw [hrest]
  simp only [shiftCountDown_def, ↓reduceIte, hjm_ne, hjm_val]
  have hkj1 : k j - 1 = (k j - 1 - 1) + 1 := by omega
  have hkjm : k jm + 1 - 1 = (k jm - 1) + 1 := by have := hk jm; omega
  have h1 : j.val * (k j - 1) = j.val * (k j - 1 - 1) + j.val := by
    conv_lhs => rw [hkj1]
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : jm.val * (k jm + 1 - 1) = jm.val * (k jm - 1) + jm.val := by
    conv_lhs => rw [hkjm]
    rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem multisetOfCounts_eq_lowerMultiset_of_potential_zero {n : ℕ} (hn : 1 ≤ n)
    {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) (hpot : psiPotential k = 0) :
    multisetOfCounts n k = lowerMultiset n ((∑ i, k i) - n + 1) := by
  have hall : ∀ i : Fin n, i.val ≠ 0 → k i = 1 := fun i hi ↦ by
    have h0 : i.val * (k i - 1) = 0 :=
      (Finset.sum_eq_zero_iff.mp hpot) i (Finset.mem_univ i)
    have hki : k i - 1 = 0 := (Nat.mul_eq_zero.mp h0).resolve_left hi
    have := hk i; omega
  let z : Fin n := ⟨0, hn⟩
  have hkz : 1 ≤ k z := hk z
  have hsum : ∑ i : Fin n, k i = k z + (n - 1) := by
    rw [← Finset.add_sum_erase _ k (Finset.mem_univ z)]
    congr 1
    calc ∑ i ∈ Finset.univ.erase z, k i
        = ∑ _i ∈ Finset.univ.erase z, 1 := Finset.sum_congr rfl fun i hi ↦
            hall i (fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))
      _ = (Finset.univ.erase z).card := by simp
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hk_eq : k = fun i : Fin n ↦ if (i : ℕ) = 0 then (∑ j, k j) - n + 1 else 1 := by
    funext i; split_ifs with hi
    · have hiz : i = z := Fin.ext hi; subst hiz; omega
    · exact hall i hi
  conv_lhs => rw [hk_eq]
  exact multisetOfCounts_eq_lowerMultiset hn _

private theorem maxStepSet_nonempty {n m : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (hpot : psiPotential k = m + 1) :
    (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ 2 ≤ k i).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hz : psiPotential k = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_cases hi : 1 ≤ i.val
    · have hnot : ¬ (1 ≤ i.val ∧ 2 ≤ k i) := fun h ↦ by
        have : i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ 2 ≤ k i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      have := hk i
      have hki : k i = 1 := by omega
      simp [hki]
    · have hi0 : i.val = 0 := by omega
      simp [hi0]
  omega

private def psiFullAux {n : ℕ} : (m : ℕ) → (hn : 1 ≤ n) → (k : Fin n → ℕ) →
    (hk : ∀ i, 1 ≤ k i) → psiPotential k = m →
    YanZhuTree (multisetOfCounts n k) ≃ YanZhuTree (lowerMultiset n ((∑ i, k i) - n + 1))
  | 0, hn, _, hk, hpot =>
    yanZhuTreeEquivOfEq (multisetOfCounts_eq_lowerMultiset_of_potential_zero hn hk hpot)
  | m + 1, hn, k, hk, hpot =>
    let S := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ 2 ≤ k i)
    have hS : S.Nonempty := maxStepSet_nonempty hk hpot
    let j := S.max' hS
    have hj_mem : 1 ≤ j.val ∧ 2 ≤ k j := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hpot' : psiPotential (shiftCountDown k j) = m := by
      have := psiPotential_shiftCountDown hk hj_mem.1 hj_mem.2; omega
    have hsum : lowerMultiset n ((∑ i, shiftCountDown k j i) - n + 1) =
        lowerMultiset n ((∑ i, k i) - n + 1) := by
      rw [sum_shiftCountDown hj_mem.1 (by omega)]
    (psiStepCountsEquiv hk hj_mem.1 hj_mem.2).trans
      ((psiFullAux m hn (shiftCountDown k j) (one_le_shiftCountDown hk hj_mem.2) hpot').trans
        (yanZhuTreeEquivOfEq hsum))

private theorem psiFullAux_stats {n : ℕ} : ∀ (m : ℕ) (hn : 1 ≤ n) (k : Fin n → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hpot : psiPotential k = m) (T : YanZhuTree (multisetOfCounts n k)),
    (cdes T.1, casc T.1, eleaf T.1) =
      (cdes (psiFullAux m hn k hk hpot T).1,
       casc (psiFullAux m hn k hk hpot T).1,
       eleaf (psiFullAux m hn k hk hpot T).1)
  | 0, _, _, _, _, _ => rfl
  | m + 1, hn, k, hk, hpot, T => by
    let S := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ 2 ≤ k i)
    have hS : S.Nonempty := maxStepSet_nonempty hk hpot
    let j := S.max' hS
    have hj_mem : 1 ≤ j.val ∧ 2 ≤ k j := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hpot' : psiPotential (shiftCountDown k j) = m := by
      have := psiPotential_shiftCountDown hk hj_mem.1 hj_mem.2; omega
    dsimp only [psiFullAux, Equiv.trans_apply, yanZhuTreeEquivOfEq_val]
    exact (psiStepCountsEquiv_stats hk hj_mem.1 hj_mem.2 T).trans
      (psiFullAux_stats m hn (shiftCountDown k j) (one_le_shiftCountDown hk hj_mem.2) hpot'
        (psiStepCountsEquiv hk hj_mem.1 hj_mem.2 T))

/-- Iterating $\psi_j$ on the largest $j \ge 2$ with $k_j \ge 2$ produces a bijection
$\Psi : \mathcal{T}_{\mathcal{M}} \simeq \mathcal{T}_{\mathcal{M}'}$ where
$\mathcal{M} = \{1^{k_1}, \dots, n^{k_n}\}$ and $\mathcal{M}' = \{1^{K - n + 1}, 2, \dots, n\}$. -/
def psiFullEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    YanZhuTree (multisetOfCounts n k) ≃ YanZhuTree (lowerMultiset n ((∑ i, k i) - n + 1)) :=
  psiFullAux (psiPotential k) hn k hk rfl

/-- Joint preservation of `(cdes, casc, eleaf)` under `psiFullEquiv`. -/
theorem psiFullEquiv_stats {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (T : YanZhuTree (multisetOfCounts n k)) :
    (cdes T.1, casc T.1, eleaf T.1) =
      (cdes (psiFullEquiv hn hk T).1,
       casc (psiFullEquiv hn hk T).1,
       eleaf (psiFullEquiv hn hk T).1) :=
  psiFullAux_stats (psiPotential k) hn k hk rfl T

/-- `psiFullEquiv` preserves `cdes`. -/
theorem cdes_psiFullEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (T : YanZhuTree (multisetOfCounts n k)) :
    cdes (psiFullEquiv hn hk T).1 = cdes T.1 :=
  (Prod.mk.inj (psiFullEquiv_stats hn hk T)).1.symm

/-- `psiFullEquiv` preserves `casc`. -/
theorem casc_psiFullEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (T : YanZhuTree (multisetOfCounts n k)) :
    casc (psiFullEquiv hn hk T).1 = casc T.1 :=
  (Prod.mk.inj (Prod.mk.inj (psiFullEquiv_stats hn hk T)).2).1.symm

/-- `psiFullEquiv` preserves `eleaf`. -/
theorem eleaf_psiFullEquiv {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (T : YanZhuTree (multisetOfCounts n k)) :
    eleaf (psiFullEquiv hn hk T).1 = eleaf T.1 :=
  (Prod.mk.inj (Prod.mk.inj (psiFullEquiv_stats hn hk T)).2).2.symm

/-! ### Verified Concrete Examples and Figure Benchmarks -/

private theorem isYanZhuTree_of_list {L : List ℕ} {T : OrderedTree ℕ}
    (hlbl : T.labels = Multiset.ofList (0 :: L)) (hroot : T.label = 0)
    (hodd : ∀ p ∈ T.positions, Odd p.length →
      (T.subtreeAtPos p).children.length = L.count (T.labelAtPos p) - 1 ∧
      ∀ c ∈ (T.subtreeAtPos p).children, c.label = T.labelAtPos p) :
    IsYanZhuTree (Multiset.ofList L) T := by
  rw [isYanZhuTree_def]
  exact ⟨hlbl, hroot, fun p hp ho ↦ by simpa [Multiset.coe_count] using hodd p hp ho⟩

private def preorderLabels : OrderedTree ℕ → List ℕ
  | .node lbl cs => lbl :: go cs
where
  go : List (OrderedTree ℕ) → List ℕ
    | [] => []
    | c :: cs => preorderLabels c ++ go cs

private theorem labels_eq_ofList_preorderLabels (T : OrderedTree ℕ) :
    T.labels = Multiset.ofList (preorderLabels T) := by
  induction T with
  | node lbl cs ih =>
    rw [OrderedTree.labels_node_listSum, preorderLabels]
    change lbl ::ₘ (cs.map OrderedTree.labels).sum = lbl ::ₘ Multiset.ofList (preorderLabels.go cs)
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs' ihcs =>
      simp only [List.map_cons, List.sum_cons, preorderLabels.go]
      rw [ih c (List.mem_cons_self ..), ihcs (fun t ht ↦ ih t (List.mem_cons_of_mem c ht)),
        ← Multiset.coe_add]

private def checkYanZhuOdd (L : List ℕ) : Bool → OrderedTree ℕ → Bool
  | false, .node _ cs => go true cs
  | true, .node lbl cs =>
    decide (cs.length = L.count lbl - 1) &&
      cs.all (fun c ↦ match c with | .node cl _ => decide (cl = lbl)) && go false cs
where
  go (b : Bool) : List (OrderedTree ℕ) → Bool
    | [] => true
    | c :: cs => checkYanZhuOdd L b c && go b cs

private theorem checkYanZhuOdd_go_forall {L : List ℕ} {b : Bool} {cs : List (OrderedTree ℕ)}
    (h : checkYanZhuOdd.go L b cs = true) : ∀ c ∈ cs, checkYanZhuOdd L b c = true := by
  induction cs with
  | nil => intro _ hc; nomatch hc
  | cons c cs' ih =>
    simp only [checkYanZhuOdd.go, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

private theorem checkYanZhuOdd_sound {L : List ℕ} :
    ∀ (p : List ℕ) (T : OrderedTree ℕ) (b : Bool), checkYanZhuOdd L b T = true →
      p ∈ T.positions → (p.length % 2 == (if b then 0 else 1)) = true →
        (T.subtreeAtPos p).children.length = L.count (T.labelAtPos p) - 1 ∧
        ∀ c ∈ (T.subtreeAtPos p).children, c.label = T.labelAtPos p
  | [], .node lbl cs, b, hchk, _, hpar => by
    cases b
    · simp at hpar
    · simp only [checkYanZhuOdd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      rw [OrderedTree.subtreeAtPos_nil, OrderedTree.labelAtPos_nil,
        OrderedTree.children_node, OrderedTree.label_node]
      refine ⟨hchk.1.1, fun c hc ↦ ?_⟩
      have h := hchk.1.2 c hc
      cases c; simpa [OrderedTree.label_node] using h
  | i :: p', .node lbl cs, b, hchk, hp, hpar => by
    rcases (OrderedTree.cons_mem_positions_iff (.node lbl cs) i p').mp hp with ⟨hi, hp'⟩
    simp only [OrderedTree.children_node] at hi hp'
    have hgo : checkYanZhuOdd.go L (!b) cs = true := by
      cases b
      · exact hchk
      · simp only [checkYanZhuOdd, Bool.and_eq_true] at hchk; exact hchk.2
    have hci : checkYanZhuOdd L (!b) cs[i] = true :=
      checkYanZhuOdd_go_forall hgo cs[i] (List.getElem_mem hi)
    have hpar' : (p'.length % 2 == (if !b then 0 else 1)) = true := by
      cases b <;> simp only [List.length_cons, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpar ⊢ <;> omega
    have hih := checkYanZhuOdd_sound p' cs[i] (!b) hci hp' hpar'
    rw [OrderedTree.subtreeAtPos_cons_of_lt (.node lbl cs) (by simpa using hi),
      OrderedTree.labelAtPos_cons_of_lt (.node lbl cs) (by simpa using hi)]
    simpa [OrderedTree.children_node] using hih

private theorem isYanZhuTree_of_checker {L : List ℕ} {T : OrderedTree ℕ} {N : ℕ}
    (hroot : T.label = 0)
    (h1 : ∀ x ∈ preorderLabels T, x < N) (h2 : ∀ x ∈ 0 :: L, x < N)
    (hc : ∀ x : Fin N, (preorderLabels T).count x.1 = (0 :: L).count x.1)
    (hodd : checkYanZhuOdd L false T = true) :
    IsYanZhuTree (Multiset.ofList L) T := by
  refine isYanZhuTree_of_list ?_ hroot (fun p hp ho ↦ ?_)
  · rw [labels_eq_ofList_preorderLabels]
    ext x; simp only [Multiset.coe_count]
    by_cases hx : x < N
    · exact hc ⟨x, hx⟩
    · rw [List.count_eq_zero.mpr (fun hm ↦ hx (h1 x hm)),
        List.count_eq_zero.mpr (fun hm ↦ hx (h2 x hm))]
  · exact checkYanZhuOdd_sound p T false hodd hp (by rcases ho with ⟨k, hk⟩; simp [hk])

/-- Subcase 1.1 example on $\{1^2, 2^3, 3, 4\}$ (`u_1 = e_2 ++ [1]` with nonempty `A`, `B`, `left`,
`right`): direct child cyclic rotation and `eleaf = 2`. -/
def exampleSubcase11Tree : OrderedTree ℕ :=
  .node 0 [.node 2 [.node 2 [], .node 2 [.node 3 [], .node 1 [.node 1 []], .node 4 []]]]

/-- Expected image of `exampleSubcase11Tree` under `psiStep 2 1`. -/
def exampleSubcase11Image : OrderedTree ℕ :=
  .node 0 [.node 1 [.node 1 [], .node 1 [.node 4 [], .node 2 [.node 2 []], .node 3 []]]]

/-- Verification of Subcase 1.1: validity, explicit image, exact involution, and statistics
`(cdes, casc, eleaf) = (3, 3, 2)`. -/
theorem exampleSubcase11_spec :
    IsYanZhuTree (Multiset.ofList [1, 1, 2, 2, 2, 3, 4]) exampleSubcase11Tree ∧
      psiStep 2 1 exampleSubcase11Tree = exampleSubcase11Image ∧
      psiStep 1 2 exampleSubcase11Image = exampleSubcase11Tree ∧
      (cdes exampleSubcase11Tree, casc exampleSubcase11Tree, eleaf exampleSubcase11Tree) =
        (3, 3, 2) ∧
      (cdes exampleSubcase11Image, casc exampleSubcase11Image, eleaf exampleSubcase11Image) =
        (3, 3, 2) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 1, 2, 2, 2, 3, 4]) exampleSubcase11Tree :=
    isYanZhuTree_of_checker (N := 5) (by simp [exampleSubcase11Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 1, 2, 2, 2, 3, 4]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 1, 2, 2, 2, 3, 4]).count 2 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 1, 2, 2, 2, 3, 4]).count 1 := by decide
  have hu2 : oddPosOf 2 exampleSubcase11Tree = [0] :=
    oddPosOf_eq_of hT hM (by simp [exampleSubcase11Tree]) (by decide)
      (by simp [exampleSubcase11Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hu1 : oddPosOf 1 exampleSubcase11Tree = [0, 1, 1] :=
    oddPosOf_eq_of hT hM (by simp [exampleSubcase11Tree]) (by decide)
      (by simp [exampleSubcase11Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs :
      (exampleSubcase11Tree.subtreeAtPos (oddPosOf 2 exampleSubcase11Tree)).children ≠ [] := by
    rw [hu2]; simp [exampleSubcase11Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hdesc : oddPosOf 1 exampleSubcase11Tree =
      oddPosOf 2 exampleSubcase11Tree ++
        [(exampleSubcase11Tree.subtreeAtPos
            (oddPosOf 2 exampleSubcase11Tree)).children.dropLast.length] ++ [1] := by
    rw [hu1, hu2]; simp [exampleSubcase11Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstep : psiStep 2 1 exampleSubcase11Tree = exampleSubcase11Image := by
    rw [psiStep_eq_case11 hcs hdesc]
    simp only [hu2, hu1]
    simp [exampleSubcase11Tree, exampleSubcase11Image, replaceAt_def,
      modifyAt_cons_of_lt, modifyAt_nil, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstatT : (cdes exampleSubcase11Tree, casc exampleSubcase11Tree,
      eleaf exampleSubcase11Tree) = (3, 3, 2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [exampleSubcase11Tree, cdes_node, vertexCdes_def, seqCdes_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp only [exampleSubcase11Tree, casc_node, vertexCasc_def, seqCasc_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp [exampleSubcase11Tree]
  refine ⟨hT, hstep, ?_, hstatT, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep, ← psiStep_stats hT hM ha hb]; exact hstatT

/-- Subcase 1.2 example on $\{1, 2^2, 3^2, 4\}$ (`u_1 = e_2 ++ [0, 0, 0]`, non-direct descendant
of `e_2`). -/
def exampleSubcase12Tree : OrderedTree ℕ :=
  .node 0 [.node 2 [.node 2 [.node 3 [.node 3 [.node 1 [], .node 4 []]]]]]

/-- Expected image of `exampleSubcase12Tree` under `psiStep 2 1`. -/
def exampleSubcase12Image : OrderedTree ℕ :=
  .node 0 [.node 1 [.node 1 [.node 3 [.node 3 [.node 2 [], .node 4 []]]]]]

/-- Verification of Subcase 1.2: validity, explicit image, exact involution, and statistics
`(cdes, casc, eleaf) = (4, 3, 0)`. -/
theorem exampleSubcase12_spec :
    IsYanZhuTree (Multiset.ofList [1, 2, 2, 3, 3, 4]) exampleSubcase12Tree ∧
      psiStep 2 1 exampleSubcase12Tree = exampleSubcase12Image ∧
      psiStep 1 2 exampleSubcase12Image = exampleSubcase12Tree ∧
      (cdes exampleSubcase12Tree, casc exampleSubcase12Tree, eleaf exampleSubcase12Tree) =
        (4, 3, 0) ∧
      (cdes exampleSubcase12Image, casc exampleSubcase12Image, eleaf exampleSubcase12Image) =
        (4, 3, 0) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 2, 2, 3, 3, 4]) exampleSubcase12Tree :=
    isYanZhuTree_of_checker (N := 5) (by simp [exampleSubcase12Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 2, 2, 3, 3, 4]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 2, 2, 3, 3, 4]).count 2 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 2, 2, 3, 3, 4]).count 1 := by decide
  have hu2 : oddPosOf 2 exampleSubcase12Tree = [0] :=
    oddPosOf_eq_of hT hM (by simp [exampleSubcase12Tree]) (by decide)
      (by simp [exampleSubcase12Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hu1 : oddPosOf 1 exampleSubcase12Tree = [0, 0, 0, 0, 0] :=
    oddPosOf_eq_of hT hM (by simp [exampleSubcase12Tree]) (by decide)
      (by simp [exampleSubcase12Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs :
      (exampleSubcase12Tree.subtreeAtPos (oddPosOf 2 exampleSubcase12Tree)).children ≠ [] := by
    rw [hu2]; simp [exampleSubcase12Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hdesc : oddPosOf 1 exampleSubcase12Tree =
      oddPosOf 2 exampleSubcase12Tree ++
        [(exampleSubcase12Tree.subtreeAtPos
            (oddPosOf 2 exampleSubcase12Tree)).children.dropLast.length] ++ [0, 0, 0] := by
    rw [hu1, hu2]; simp [exampleSubcase12Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstep : psiStep 2 1 exampleSubcase12Tree = exampleSubcase12Image := by
    rw [psiStep_eq_case12 hcs (by decide) hdesc]
    simp only [hu2, hu1]
    simp [exampleSubcase12Tree, exampleSubcase12Image, replaceAt_def,
      modifyAt_cons_of_lt, modifyAt_nil, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstatT : (cdes exampleSubcase12Tree, casc exampleSubcase12Tree,
      eleaf exampleSubcase12Tree) = (4, 3, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [exampleSubcase12Tree, cdes_node, vertexCdes_def, seqCdes_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp only [exampleSubcase12Tree, casc_node, vertexCasc_def, seqCasc_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp [exampleSubcase12Tree]
  refine ⟨hT, hstep, ?_, hstatT, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep, ← psiStep_stats hT hM ha hb]; exact hstatT

/-- Case 2 example on $\{1^2, 2^2, 3\}$ (`u_1 = [0]` is an ancestor of `u_2 = [0, 0, 0]`, so
`¬ IsTreeDescendant e_2 u_1`). -/
def exampleCase2Tree : OrderedTree ℕ :=
  .node 0 [.node 1 [.node 1 [.node 2 [.node 2 [.node 3 []]]]]]

/-- Expected image of `exampleCase2Tree` under `psiStep 2 1`. -/
def exampleCase2Image : OrderedTree ℕ :=
  .node 0 [.node 1 [.node 1 [.node 2 []], .node 1 [.node 3 []]]]

/-- Verification of Case 2: validity, explicit image, exact involution, and statistics
`(cdes, casc, eleaf) = (3, 3, 0)`. -/
theorem exampleCase2_spec :
    IsYanZhuTree (Multiset.ofList [1, 1, 2, 2, 3]) exampleCase2Tree ∧
      psiStep 2 1 exampleCase2Tree = exampleCase2Image ∧
      psiStep 1 2 exampleCase2Image = exampleCase2Tree ∧
      (cdes exampleCase2Tree, casc exampleCase2Tree, eleaf exampleCase2Tree) = (3, 3, 0) ∧
      (cdes exampleCase2Image, casc exampleCase2Image, eleaf exampleCase2Image) = (3, 3, 0) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 1, 2, 2, 3]) exampleCase2Tree :=
    isYanZhuTree_of_checker (N := 4) (by simp [exampleCase2Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 1, 2, 2, 3]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 1, 2, 2, 3]).count 2 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 1, 2, 2, 3]).count 1 := by decide
  have hu2 : oddPosOf 2 exampleCase2Tree = [0, 0, 0] :=
    oddPosOf_eq_of hT hM (by simp [exampleCase2Tree]) (by decide)
      (by simp [exampleCase2Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hu1 : oddPosOf 1 exampleCase2Tree = [0] :=
    oddPosOf_eq_of hT hM (by simp [exampleCase2Tree]) (by decide)
      (by simp [exampleCase2Tree, OrderedTree.labelAtPos_def,
        OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs : (exampleCase2Tree.subtreeAtPos (oddPosOf 2 exampleCase2Tree)).children ≠ [] := by
    rw [hu2]; simp [exampleCase2Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hndesc : ¬ IsTreeDescendant
      (oddPosOf 2 exampleCase2Tree ++
        [(exampleCase2Tree.subtreeAtPos (oddPosOf 2 exampleCase2Tree)).children.dropLast.length])
      (oddPosOf 1 exampleCase2Tree) := by
    rw [hu1, hu2]
    simp [exampleCase2Tree, OrderedTree.subtreeAtPos_cons_of_lt, isTreeDescendant_iff_prefix]
  have hstep : psiStep 2 1 exampleCase2Tree = exampleCase2Image := by
    rw [psiStep_eq_case2 hcs hndesc]
    simp only [hu2, hu1]
    simp [exampleCase2Tree, exampleCase2Image, appendChildAt_def, dropLastChildAt_def,
      modifyAt_cons_of_lt, modifyAt_nil, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstatT : (cdes exampleCase2Tree, casc exampleCase2Tree,
      eleaf exampleCase2Tree) = (3, 3, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [exampleCase2Tree, cdes_node, vertexCdes_def, seqCdes_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp only [exampleCase2Tree, casc_node, vertexCasc_def, seqCasc_def,
        OrderedTree.label_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      decide
    · simp [exampleCase2Tree]
  refine ⟨hT, hstep, ?_, hstatT, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep, ← psiStep_stats hT hM ha hb]; exact hstatT

/-- Input Yan-Zhu tree for the Subcase 1.1 benchmark on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2, 8\}$. -/
def fig2Tree : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 []],
    .node 5 [
      .node 5 [],
      .node 5 [
        .node 8 [],
        .node 6 [],
        .node 4 [.node 4 [.node 1 []]],
        .node 3 [.node 3 []]]]]

/-- Output Yan-Zhu tree under $\psi_5$ for the Subcase 1.1 benchmark. -/
def fig2Image : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 []],
    .node 4 [
      .node 4 [.node 1 []],
      .node 4 [
        .node 3 [.node 3 []],
        .node 5 [.node 5 []],
        .node 8 [],
        .node 6 []]]]

/-- Exact verified Subcase 1.1 benchmark for $\psi_5$ on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2, 8\}$:
tree membership, forward image, exact involution, and preservation of `(cdes, casc, eleaf)`. -/
theorem fig2Subcase11_benchmark :
    IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8]) fig2Tree ∧
      psiStep 5 4 fig2Tree = fig2Image ∧
      psiStep 4 5 fig2Image = fig2Tree ∧
      (cdes fig2Tree, casc fig2Tree, eleaf fig2Tree) =
        (cdes fig2Image, casc fig2Image, eleaf fig2Image) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8]) fig2Tree :=
    isYanZhuTree_of_checker (N := 9) (by simp [fig2Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8]).count 5 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7, 8]).count 4 := by decide
  have hu5 : oddPosOf 5 fig2Tree = [2] :=
    oddPosOf_eq_of hT hM (by simp [fig2Tree]) (by decide)
      (by simp [fig2Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hu4 : oddPosOf 4 fig2Tree = [2, 1, 2] :=
    oddPosOf_eq_of hT hM (by simp [fig2Tree]) (by decide)
      (by simp [fig2Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs : (fig2Tree.subtreeAtPos (oddPosOf 5 fig2Tree)).children ≠ [] := by
    rw [hu5]; simp [fig2Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hdesc : oddPosOf 4 fig2Tree =
      oddPosOf 5 fig2Tree ++
        [(fig2Tree.subtreeAtPos (oddPosOf 5 fig2Tree)).children.dropLast.length] ++ [2] := by
    rw [hu4, hu5]; simp [fig2Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstep : psiStep 5 4 fig2Tree = fig2Image := by
    rw [psiStep_eq_case11 hcs hdesc]
    simp only [hu5, hu4]
    simp [fig2Tree, fig2Image, replaceAt_def, modifyAt_cons_of_lt, modifyAt_nil,
      OrderedTree.subtreeAtPos_cons_of_lt]
  refine ⟨hT, hstep, ?_, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep]; exact psiStep_stats (b := 4) hT hM ha hb

/-- Input Yan-Zhu tree for the Subcase 1.2 benchmark on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2\}$. -/
def fig3Tree : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 []],
    .node 5 [
      .node 5 [],
      .node 5 [
        .node 6 [],
        .node 3 [.node 3 [.node 4 [.node 4 [.node 1 []]]]]]]]

/-- Output Yan-Zhu tree under $\psi_5$ for the Subcase 1.2 benchmark. -/
def fig3Image : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 []],
    .node 4 [
      .node 4 [.node 1 []],
      .node 4 [
        .node 6 [],
        .node 3 [.node 3 [.node 5 [.node 5 []]]]]]]

/-- Exact verified Subcase 1.2 benchmark for $\psi_5$ on $\{1, 2, 3^2, 4^2, 5^3, 6, 7^2\}$:
tree membership, forward image, exact involution, and preservation of `(cdes, casc, eleaf)`. -/
theorem fig3Subcase12_benchmark :
    IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7]) fig3Tree ∧
      psiStep 5 4 fig3Tree = fig3Image ∧
      psiStep 4 5 fig3Image = fig3Tree ∧
      (cdes fig3Tree, casc fig3Tree, eleaf fig3Tree) =
        (cdes fig3Image, casc fig3Image, eleaf fig3Image) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7]) fig3Tree :=
    isYanZhuTree_of_checker (N := 8) (by simp [fig3Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7]).count 5 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 7, 7]).count 4 := by decide
  have hu5 : oddPosOf 5 fig3Tree = [2] :=
    oddPosOf_eq_of hT hM (by simp [fig3Tree]) (by decide)
      (by simp [fig3Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hu4 : oddPosOf 4 fig3Tree = [2, 1, 1, 0, 0] :=
    oddPosOf_eq_of hT hM (by simp [fig3Tree]) (by decide)
      (by simp [fig3Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs : (fig3Tree.subtreeAtPos (oddPosOf 5 fig3Tree)).children ≠ [] := by
    rw [hu5]; simp [fig3Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hdesc : oddPosOf 4 fig3Tree =
      oddPosOf 5 fig3Tree ++
        [(fig3Tree.subtreeAtPos (oddPosOf 5 fig3Tree)).children.dropLast.length] ++ [1, 0, 0] := by
    rw [hu4, hu5]; simp [fig3Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hstep : psiStep 5 4 fig3Tree = fig3Image := by
    rw [psiStep_eq_case12 hcs (by decide) hdesc]
    simp only [hu5, hu4]
    simp [fig3Tree, fig3Image, replaceAt_def, modifyAt_cons_of_lt, modifyAt_nil,
      OrderedTree.subtreeAtPos_cons_of_lt]
  refine ⟨hT, hstep, ?_, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep]; exact psiStep_stats (b := 4) hT hM ha hb

/-- Input Yan-Zhu tree for the Case 2 benchmark on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$. -/
def fig4Tree : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 [.node 4 []]],
    .node 5 [
      .node 5 [.node 6 [], .node 3 [.node 3 []]],
      .node 5 [.node 1 []]]]

/-- Output Yan-Zhu tree under $\psi_5$ for the Case 2 benchmark. -/
def fig4Image : OrderedTree ℕ :=
  .node 0 [
    .node 2 [],
    .node 7 [.node 7 [.node 4 [.node 4 [.node 1 []]]]],
    .node 5 [.node 5 [.node 6 [], .node 3 [.node 3 []]]]]

/-- Exact verified Case 2 benchmark for $\psi_5$ on $\{1, 2, 3^2, 4, 5^3, 6, 7^2\}$:
tree membership, forward image, exact involution, and preservation of `(cdes, casc, eleaf)`. -/
theorem fig4Case2_benchmark :
    IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7]) fig4Tree ∧
      psiStep 5 4 fig4Tree = fig4Image ∧
      psiStep 4 5 fig4Image = fig4Tree ∧
      (cdes fig4Tree, casc fig4Tree, eleaf fig4Tree) =
        (cdes fig4Image, casc fig4Image, eleaf fig4Image) := by
  have hT : IsYanZhuTree (Multiset.ofList [1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7]) fig4Tree :=
    isYanZhuTree_of_checker (N := 8) (by simp [fig4Tree])
      (by decide) (by decide) (by decide) (by decide)
  have hM : ∀ x ∈ (Multiset.ofList [1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7]), 0 < x := by decide
  have ha : 2 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7]).count 5 := by decide
  have hb : 1 ≤ (Multiset.ofList [1, 2, 3, 3, 4, 5, 5, 5, 6, 7, 7]).count 4 := by decide
  have hu5 : oddPosOf 5 fig4Tree = [2] :=
    oddPosOf_eq_of hT hM (by simp [fig4Tree]) (by decide)
      (by simp [fig4Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hu4 : oddPosOf 4 fig4Tree = [1, 0, 0] :=
    oddPosOf_eq_of hT hM (by simp [fig4Tree]) (by decide)
      (by simp [fig4Tree, OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt])
  have hcs : (fig4Tree.subtreeAtPos (oddPosOf 5 fig4Tree)).children ≠ [] := by
    rw [hu5]; simp [fig4Tree, OrderedTree.subtreeAtPos_cons_of_lt]
  have hndesc : ¬ IsTreeDescendant
      (oddPosOf 5 fig4Tree ++
        [(fig4Tree.subtreeAtPos (oddPosOf 5 fig4Tree)).children.dropLast.length])
      (oddPosOf 4 fig4Tree) := by
    rw [hu4, hu5]
    simp [fig4Tree, OrderedTree.subtreeAtPos_cons_of_lt, isTreeDescendant_iff_prefix]
  have hstep : psiStep 5 4 fig4Tree = fig4Image := by
    rw [psiStep_eq_case2 hcs hndesc]
    simp only [hu5, hu4]
    simp [fig4Tree, fig4Image, appendChildAt_def, dropLastChildAt_def,
      modifyAt_cons_of_lt, modifyAt_nil, OrderedTree.subtreeAtPos_cons_of_lt]
  refine ⟨hT, hstep, ?_, ?_⟩
  · rw [← hstep]; exact psiStep_invol hT hM (by decide) ha hb
  · rw [← hstep]; exact psiStep_stats (b := 4) hT hM ha hb

end Papers.arxiv_2106_04348
