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

public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2106_04348.TreeDefs
public import Papers.arxiv_2106_04348.TreeEdit

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# The Elementary Yan-Zhu Tree Transformation $\psi_j$: Closure and Involution

This module defines under standard Lean axioms the unique odd-vertex lookup `oddPosOf` and the
symmetric elementary multiset-shifting tree transformation `psiStep a b`, establishes its three
branch equations (Subcase 1.1, Subcase 1.2, Case 2), and proves Yan-Zhu closure and exact
involution `psiStep b a (psiStep a b T) = T`.

## Main declarations

* `Papers.arxiv_2106_04348.oddPosOf`, `Papers.arxiv_2106_04348.oddPosOf_def`,
  `Papers.arxiv_2106_04348.oddPosOf_spec`, `Papers.arxiv_2106_04348.oddPosOf_eq_of`:
  computable lookup and uniqueness of the odd-level Dewey position carrying a given positive label.
* `Papers.arxiv_2106_04348.psiStep`, `Papers.arxiv_2106_04348.psiStep_def`: symmetric
  elementary tree transformation moving one copy of label `a` to label `b`.
* `Papers.arxiv_2106_04348.psiStep_eq_case11`, `Papers.arxiv_2106_04348.psiStep_eq_case12`,
  `Papers.arxiv_2106_04348.psiStep_eq_case2`, `Papers.arxiv_2106_04348.rightmost_even_props`,
  `Papers.arxiv_2106_04348.case11_child_props`: branch equations and structural decomposition
  lemmas for `psiStep`.
* `Papers.arxiv_2106_04348.isYanZhuTree_psiStep`, `Papers.arxiv_2106_04348.psiStep_invol`:
  closure of `IsYanZhuTree` and exact mutual inverse property of `psiStep`.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`), Section 2,
  lines 349–393: construction and bijectivity (Subcase 1.1, Subcase 1.2, Case 2) of $\psi_j$
  (``).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Unique Odd-Vertex Lookup `oddPosOf` and Elementary Map `psiStep` -/

/-- Computable lookup of the unique odd-level Dewey position labeled `x` in `T`
(defaulting to `[]` if no such vertex exists). -/
def oddPosOf (x : ℕ) (T : OrderedTree ℕ) : List ℕ :=
  (T.positions.find? fun p ↦ decide (Odd p.length ∧ T.labelAtPos p = x)).getD []

/-- Definitional unfolding of `oddPosOf`. -/
theorem oddPosOf_def (x : ℕ) (T : OrderedTree ℕ) :
    oddPosOf x T =
      (T.positions.find? fun p ↦ decide (Odd p.length ∧ T.labelAtPos p = x)).getD [] := by rfl

/-- Specification of `oddPosOf`: for `x ∈ M` in a positive Yan-Zhu tree `T`, `oddPosOf x T` is the
unique odd-level position with label `x`. -/
theorem oddPosOf_spec {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {x : ℕ} (hx : x ∈ M) :
    oddPosOf x T ∈ T.positions ∧ Odd (oddPosOf x T).length ∧ T.labelAtPos (oddPosOf x T) = x := by
  rcases hT.existsUnique_odd_position hM hx with ⟨u, ⟨hum, huo, hul⟩, _⟩
  let P : List ℕ → Bool := fun p ↦ decide (Odd p.length ∧ T.labelAtPos p = x)
  rcases list_find?_exists T.positions P ⟨u, hum, by simp [P, huo, hul]⟩ with ⟨p, hfp, hpm, hpp⟩
  have hsat : Odd p.length ∧ T.labelAtPos p = x := by simpa [P] using hpp
  rw [oddPosOf_def]; change (T.positions.find? P).getD [] ∈ _ ∧ _ ∧ _
  rw [hfp]; exact ⟨hpm, hsat.1, hsat.2⟩

/-- Uniqueness characterization of `oddPosOf` in a positive Yan-Zhu tree. -/
theorem oddPosOf_eq_of {M : Multiset ℕ} {T : OrderedTree ℕ} (hT : IsYanZhuTree M T)
    (hM : ∀ y ∈ M, 0 < y) {x : ℕ} {p : List ℕ} (hp : p ∈ T.positions) (hodd : Odd p.length)
    (hlbl : T.labelAtPos p = x) : oddPosOf x T = p := by
  have hp_ne : p ≠ [] := by rintro rfl; simp at hodd
  have hx : x ∈ M := hlbl ▸ hT.labelAt_mem_of_ne_nil hp hp_ne
  rcases oddPosOf_spec hT hM hx with ⟨hm, ho, hl⟩
  exact hT.odd_position_unique hM hm ho hp hodd (hl.trans hlbl.symm)

/-- Symmetric elementary tree transformation moving one copy of label `a` to label `b` in a
Yan-Zhu tree (with `a = j, b = j - 1` giving $\psi_j$ and `a = j - 1, b = j` giving
$\psi_j^{-1}$). -/
def psiStep (a b : ℕ) (T : OrderedTree ℕ) : OrderedTree ℕ :=
  let u_a := oddPosOf a T
  let u_b := oddPosOf b T
  let cs_a := (T.subtreeAtPos u_a).children
  match hcs : cs_a with
  | [] => T
  | _ :: _ =>
    let A := cs_a.dropLast
    let R := cs_a.getLast (by simp [hcs])
    let e_a := u_a ++ [A.length]
    if IsTreeDescendant e_a u_b then
      let q := u_b.drop e_a.length
      let B := (T.subtreeAtPos u_b).children
      let R' :=
        match q with
        | [l] =>
          let left := R.children.take l
          let right := R.children.drop (l + 1)
          .node b (right ++ [.node a A] ++ left)
        | _ =>
          (replaceAt q (.node a A) R).relabelRoot b
      replaceAt u_a (.node b (B ++ [R'])) T
    else
      appendChildAt u_b (R.relabelRoot b) (dropLastChildAt u_a T)

/-- Definitional unfolding of `psiStep`. -/
theorem psiStep_def (a b : ℕ) (T : OrderedTree ℕ) :
    psiStep a b T =
      let u_a := oddPosOf a T
      let u_b := oddPosOf b T
      let cs_a := (T.subtreeAtPos u_a).children
      match hcs : cs_a with
      | [] => T
      | _ :: _ =>
        let A := cs_a.dropLast
        let R := cs_a.getLast (by simp [hcs])
        let e_a := u_a ++ [A.length]
        if IsTreeDescendant e_a u_b then
          let q := u_b.drop e_a.length
          let B := (T.subtreeAtPos u_b).children
          let R' :=
            match q with
            | [l] =>
              let left := R.children.take l
              let right := R.children.drop (l + 1)
              .node b (right ++ [.node a A] ++ left)
            | _ =>
              (replaceAt q (.node a A) R).relabelRoot b
          replaceAt u_a (.node b (B ++ [R'])) T
        else
          appendChildAt u_b (R.relabelRoot b) (dropLastChildAt u_a T) := by rfl

/-! ### Branch Equations and Shared Structural Setup -/

/-- Multiplicity and round-trip shift identities for replacing one copy of `a` with `b`. -/
theorem multiset_shift_counts {M : Multiset ℕ} {a b : ℕ} (hab : a ≠ b)
    (ha : 2 ≤ M.count a) :
    let M' := b ::ₘ M.erase a
    M'.count a = M.count a - 1 ∧ M'.count b = M.count b + 1 ∧
      (∀ x, x ≠ a → x ≠ b → M'.count x = M.count x) ∧
      a ::ₘ M'.erase b = M := by
  intro M'
  have ha_mem : a ∈ M := Multiset.count_pos.mp (by omega)
  refine ⟨?_, ?_, fun x hxa hxb ↦ ?_, ?_⟩
  · rw [Multiset.count_cons_of_ne hab, Multiset.count_erase_self]
  · rw [Multiset.count_cons_self, Multiset.count_erase_of_ne hab.symm]
  · rw [Multiset.count_cons_of_ne hxb, Multiset.count_erase_of_ne hxa]
  · rw [Multiset.erase_cons_head, Multiset.cons_erase ha_mem]

/-- Positivity preservation when replacing one copy of `a` with `b` in a positive multiset. -/
theorem multiset_pos_shift {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) (a : ℕ) {b : ℕ}
    (hb : 1 ≤ M.count b) : ∀ x ∈ b ::ₘ M.erase a, 0 < x := fun x hx ↦ by
  rcases Multiset.mem_cons.mp hx with hxb | hx'
  · rw [hxb]; exact hM b (Multiset.count_pos.mp (by omega))
  · exact hM x (Multiset.mem_of_mem_erase hx')

/-- Branch equation for `psiStep` in Subcase 1.1 (direct child `u_b = e_a ++ [l]`). -/
theorem psiStep_eq_case11 {a b : ℕ} {T : OrderedTree ℕ}
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    {l : ℕ} (hdesc : oddPosOf b T =
      oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length] ++ [l]) :
    let u_a := oddPosOf a T
    let cs_a := (T.subtreeAtPos u_a).children
    let A := cs_a.dropLast
    let R := cs_a.getLast hcs
    let B := (T.subtreeAtPos (oddPosOf b T)).children
    psiStep a b T = replaceAt u_a
      (.node b (B ++ [.node b (R.children.drop (l + 1) ++ [.node a A] ++ R.children.take l)]))
      T := by
  dsimp only [psiStep]; split
  · rename_i heq; exact absurd heq hcs
  · rename_i c cs' heq
    have hd : IsTreeDescendant
        (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length])
        (oddPosOf b T) := (isTreeDescendant_iff_prefix _ _).mpr ⟨[l], hdesc.symm⟩
    have hdrop : (oddPosOf b T).drop ((oddPosOf a T).length + 1) = [l] := by
      rw [hdesc]; simp
    simp only [hd, ↓reduceIte, List.length_append, List.length_singleton, hdrop]

/-- Branch equation for `psiStep` in Subcase 1.2 (proper deeper descendant `u_b = e_a ++ q`,
`2 ≤ q.length`). -/
theorem psiStep_eq_case12 {a b : ℕ} {T : OrderedTree ℕ}
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    {q : List ℕ} (hqlen : 2 ≤ q.length)
    (hdesc : oddPosOf b T =
      oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length] ++ q) :
    let u_a := oddPosOf a T
    let cs_a := (T.subtreeAtPos u_a).children
    let A := cs_a.dropLast
    let R := cs_a.getLast hcs
    let B := (T.subtreeAtPos (oddPosOf b T)).children
    psiStep a b T =
      replaceAt u_a (.node b (B ++ [(replaceAt q (.node a A) R).relabelRoot b])) T := by
  dsimp only [psiStep]; split
  · rename_i heq; exact absurd heq hcs
  · rename_i c cs' heq
    have hd : IsTreeDescendant
        (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length])
        (oddPosOf b T) := (isTreeDescendant_iff_prefix _ _).mpr ⟨q, hdesc.symm⟩
    have hdrop : (oddPosOf b T).drop ((oddPosOf a T).length + 1) = q := by
      rw [hdesc]; simp
    rcases q with _ | ⟨l, _ | ⟨m, q'⟩⟩
    · simp at hqlen
    · simp at hqlen
    · simp only [hd, ↓reduceIte, List.length_append, List.length_singleton, hdrop]

/-- Branch equation for `psiStep` in Case 2 (`¬ IsTreeDescendant e_a u_b`). -/
theorem psiStep_eq_case2 {a b : ℕ} {T : OrderedTree ℕ}
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    (hndesc : ¬ IsTreeDescendant
      (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length]) (oddPosOf b T)) :
    let u_a := oddPosOf a T
    let R := (T.subtreeAtPos u_a).children.getLast hcs
    psiStep a b T = appendChildAt (oddPosOf b T) (R.relabelRoot b) (dropLastChildAt u_a T) := by
  dsimp only [psiStep]; split
  · rename_i heq; exact absurd heq hcs
  · rename_i c cs' heq; simp only [hndesc, ↓reduceIte]

/-- Common properties of the unique odd-level vertex `u_a` and its rightmost even child `e_a`. -/
theorem rightmost_even_props {M : Multiset ℕ} {T : OrderedTree ℕ} {a : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (ha : 2 ≤ M.count a) :
    let u_a := oddPosOf a T
    let cs_a := (T.subtreeAtPos u_a).children
    ∃ hcs : cs_a ≠ [],
      let A := cs_a.dropLast
      let R := cs_a.getLast hcs
      let e_a := u_a ++ [A.length]
      u_a ∈ T.positions ∧ Odd u_a.length ∧ T.labelAtPos u_a = a ∧
      A.length = M.count a - 2 ∧ A ++ [R] = cs_a ∧ T.subtreeAtPos u_a = .node a (A ++ [R]) ∧
      (∀ c ∈ A, c.label = a) ∧ R.label = a ∧
      e_a ∈ T.positions ∧ T.subtreeAtPos e_a = R := by
  set u_a := oddPosOf a T
  set cs_a := (T.subtreeAtPos u_a).children
  rcases oddPosOf_spec (x := a) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hua_m, hua_o, hua_l⟩
  have hcs_len : cs_a.length = M.count a - 1 := by
    simpa [cs_a, hua_l] using hT.odd_children_length hua_m hua_o
  have hcs : cs_a ≠ [] := List.ne_nil_of_length_pos (by omega)
  set A := cs_a.dropLast; set R := cs_a.getLast hcs; set e_a := u_a ++ [A.length]
  have hA_len : A.length = M.count a - 2 := by simp [A, hcs_len]; omega
  have hcs_eq : A ++ [R] = cs_a := List.dropLast_append_getLast hcs
  have hea_lt : A.length < cs_a.length := by omega
  have hidx : cs_a[A.length]'hea_lt = R := by
    have h1 := congrArg (fun L : List (OrderedTree ℕ) ↦ L[A.length]?) hcs_eq
    rw [List.getElem?_append_right (le_refl _), List.getElem?_eq_getElem hea_lt] at h1
    simp at h1; exact h1.symm
  refine ⟨hcs, hua_m, hua_o, hua_l, hA_len, hcs_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcs_eq, ← hua_l, OrderedTree.labelAtPos_def, OrderedTree.node_label_children]
  · intro c hc
    have hc_cs : c ∈ (T.subtreeAtPos u_a).children := by
      change c ∈ cs_a; rw [← hcs_eq]; exact List.mem_append_left [R] hc
    exact (hT.odd_child_rootLabel hua_m hua_o hc_cs).trans hua_l
  · exact (hT.odd_child_rootLabel hua_m hua_o (List.getLast_mem hcs)).trans hua_l
  · exact (OrderedTree.mem_positions_append_iff hua_m _).mpr
      ((OrderedTree.cons_mem_positions_iff _ _ []).mpr ⟨hea_lt, OrderedTree.nil_mem_positions _⟩)
  · rw [OrderedTree.subtreeAtPos_append hua_m, OrderedTree.subtreeAtPos_cons_of_lt _ hea_lt,
      OrderedTree.subtreeAtPos_nil]; exact hidx

/-- Structural decomposition of the rightmost even subtree `R` in Subcase 1.1 when
`oddPosOf b T = e_a ++ [l]`. -/
theorem case11_child_props {M : Multiset ℕ} {T : OrderedTree ℕ} {a b l : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b)
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    (hdesc : oddPosOf b T =
      oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length] ++ [l]) :
    let R := (T.subtreeAtPos (oddPosOf a T)).children.getLast hcs
    let B := (T.subtreeAtPos (oddPosOf b T)).children
    ∃ hl_lt : l < R.children.length,
      R.children[l]'hl_lt = .node b B ∧
      R.children.take l ++ [.node b B] ++ R.children.drop (l + 1) = R.children ∧
      R = .node a (R.children.take l ++ [.node b B] ++ R.children.drop (l + 1)) := by
  rcases rightmost_even_props hT hM ha with
    ⟨_, _, _, _, _, _, _, _, hR_lbl, hea_m, hsub_ea⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, _, hub_l⟩
  set R := (T.subtreeAtPos (oddPosOf a T)).children.getLast hcs
  set B := (T.subtreeAtPos (oddPosOf b T)).children
  have hl_lt : l < R.children.length := by
    have hm := (OrderedTree.mem_positions_append_iff hea_m [l]).mp (hdesc ▸ hub_m)
    rw [hsub_ea, OrderedTree.cons_mem_positions_iff] at hm; exact hm.1
  have hRl : R.children[l]'hl_lt = .node b B := by
    have h1 : T.subtreeAtPos (oddPosOf b T) = R.children[l]'hl_lt := by
      rw [hdesc, OrderedTree.subtreeAtPos_append hea_m, hsub_ea,
        OrderedTree.subtreeAtPos_cons_of_lt R hl_lt, OrderedTree.subtreeAtPos_nil]
    have hb_root : (T.subtreeAtPos (oddPosOf b T)).label = b := by
      rwa [← OrderedTree.labelAtPos_def]
    rw [← h1]
    conv_rhs => rw [← hb_root]
    exact (T.subtreeAtPos (oddPosOf b T)).node_label_children.symm
  have hR_split : R.children.take l ++ [.node b B] ++ R.children.drop (l + 1) = R.children := by
    simpa [hRl] using list_split_at R.children hl_lt
  have hR_node : R = .node a (R.children.take l ++ [.node b B] ++ R.children.drop (l + 1)) := by
    rw [hR_split, ← hR_lbl, OrderedTree.node_label_children]
  exact ⟨hl_lt, hRl, hR_split, hR_node⟩

/-! ### Yan-Zhu Closure and Exact Involution Proofs -/

private theorem odd_cond_of_same_label_children {M : Multiset ℕ} {T T' : OrderedTree ℕ}
    {a b : ℕ} (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) {p p₀ : List ℕ} (hp₀ : p₀ ∈ T.positions) (ho₀ : Odd p₀.length)
    (hne_a : p₀ ≠ oddPosOf a T) (hne_b : p₀ ≠ oddPosOf b T)
    (hlbl : T'.labelAtPos p = T.labelAtPos p₀)
    (hmap : (T'.subtreeAtPos p).children.map OrderedTree.label =
      (T.subtreeAtPos p₀).children.map OrderedTree.label) :
    (T'.subtreeAtPos p).children.length = (b ::ₘ M.erase a).count (T'.labelAtPos p) - 1 ∧
      ∀ c ∈ (T'.subtreeAtPos p).children, c.label = T'.labelAtPos p := by
  have hla : T.labelAtPos p₀ ≠ a := fun h ↦ hne_a (oddPosOf_eq_of hT hM hp₀ ho₀ h).symm
  have hlb : T.labelAtPos p₀ ≠ b := fun h ↦ hne_b (oddPosOf_eq_of hT hM hp₀ ho₀ h).symm
  have hcnt := (multiset_shift_counts hab ha).2.2.1 (T.labelAtPos p₀) hla hlb
  rw [hlbl, hcnt]
  refine ⟨by
    have hlen := congrArg List.length hmap; simp only [List.length_map] at hlen
    rw [hlen]; exact hT.odd_children_length hp₀ ho₀, fun c hc ↦ ?_⟩
  have hcm : c.label ∈ (T.subtreeAtPos p₀).children.map OrderedTree.label :=
    hmap ▸ List.mem_map_of_mem hc
  rcases List.mem_map.mp hcm with ⟨c₀, hc₀, hce⟩
  exact hce.symm.trans (hT.odd_child_rootLabel hp₀ ho₀ hc₀)

private theorem odd_cond_of_same_subtree {M : Multiset ℕ} {T T' : OrderedTree ℕ}
    {a b : ℕ} (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) {p p₀ : List ℕ} (hp₀ : p₀ ∈ T.positions) (ho₀ : Odd p₀.length)
    (hne_a : p₀ ≠ oddPosOf a T) (hne_b : p₀ ≠ oddPosOf b T)
    (hsub : T'.subtreeAtPos p = T.subtreeAtPos p₀) :
    (T'.subtreeAtPos p).children.length = (b ::ₘ M.erase a).count (T'.labelAtPos p) - 1 ∧
      ∀ c ∈ (T'.subtreeAtPos p).children, c.label = T'.labelAtPos p :=
  odd_cond_of_same_label_children hT hM hab ha hp₀ ho₀ hne_a hne_b
    (by rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub]) (by rw [hsub])

private theorem multiset_cons_erase_add_eq {α : Type*} [DecidableEq α] {M : Multiset α} {a b : α}
    (ha : a ∈ M) : (b ::ₘ M.erase a) + {a} = M + {b} := by
  rw [Multiset.cons_add, add_comm (M.erase a) {a}, Multiset.singleton_add, Multiset.cons_erase ha,
    add_comm M {b}, Multiset.singleton_add]

/-- Unified Case 1 Yan-Zhu closure lemma shared by Subcase 1.1 and Subcase 1.2. -/
private theorem isYanZhuTree_case1_replaceAt {M : Multiset ℕ} {T R' : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b)
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    (hdesc : IsTreeDescendant
      (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length]) (oddPosOf b T))
    (hR'_root : R'.label = b)
    (hR'_lbl : R'.labels + (OrderedTree.node b (T.subtreeAtPos (oddPosOf b T)).children).labels +
        {a} =
      ((T.subtreeAtPos (oddPosOf a T)).children.getLast hcs).labels +
        (OrderedTree.node a (T.subtreeAtPos (oddPosOf a T)).children.dropLast).labels + {b})
    (hR'_odd : ∀ w ∈ R'.positions, Odd w.length →
      (R'.subtreeAtPos w).children.length = (b ::ₘ M.erase a).count (R'.labelAtPos w) - 1 ∧
      ∀ c ∈ (R'.subtreeAtPos w).children, c.label = R'.labelAtPos w) :
    IsYanZhuTree (b ::ₘ M.erase a)
      (replaceAt (oddPosOf a T) (.node b ((T.subtreeAtPos (oddPosOf b T)).children ++ [R'])) T)
        := by
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set B := (T.subtreeAtPos u_b).children; set T' := replaceAt u_a (.node b (B ++ [R'])) T
  rcases rightmost_even_props hT hM ha with
    ⟨_, hua_m, hua_o, hua_l, _, _, hsub_ua, _, _, _, _⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, hub_o, hub_l⟩
  have hB_len : B.length = M.count b - 1 := by
    simpa [B, hub_l] using hT.odd_children_length hub_m hub_o
  have hB_lbl : ∀ c ∈ B, c.label = b := fun c hc ↦
    (hT.odd_child_rootLabel hub_m hub_o hc).trans hub_l
  have hM'_cnt := multiset_shift_counts hab ha
  have hlabels : T'.labels = 0 ::ₘ (b ::ₘ M.erase a) := by
    have hmod : T'.labels + (T.subtreeAtPos u_a).labels =
        T.labels + (OrderedTree.node b (B ++ [R'])).labels := by
      dsimp only [T']; rw [replaceAt_def]
      exact labels_modifyAt (fun _ ↦ OrderedTree.node b (B ++ [R'])) hua_m
    have hsub_lbl : (OrderedTree.node b (B ++ [R'])).labels + {a} =
        (T.subtreeAtPos u_a).labels + {b} := by
      rw [hsub_ua]
      simp only [OrderedTree.labels_node_listSum, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hBn : (OrderedTree.node b B).labels = b ::ₘ (B.map OrderedTree.labels).sum :=
        OrderedTree.labels_node_listSum b B
      have hAn : (OrderedTree.node a A).labels = a ::ₘ (A.map OrderedTree.labels).sum :=
        OrderedTree.labels_node_listSum a A
      calc (b ::ₘ ((B.map OrderedTree.labels).sum + R'.labels)) + {a}
          = R'.labels + (OrderedTree.node b B).labels + {a} := by
              rw [hBn, ← Multiset.singleton_add, ← Multiset.singleton_add]; ac_rfl
        _ = R.labels + (OrderedTree.node a A).labels + {b} := hR'_lbl
        _ = (a ::ₘ ((A.map OrderedTree.labels).sum + R.labels)) + {b} := by
              rw [hAn, ← Multiset.singleton_add, ← Multiset.singleton_add]; ac_rfl
    have ha_mem : a ∈ M := Multiset.count_pos.mp (by omega)
    have hMa : (b ::ₘ M.erase a) + {a} = M + {b} := multiset_cons_erase_add_eq ha_mem
    exact add_right_cancel (add_right_cancel (by
      calc T'.labels + (T.subtreeAtPos u_a).labels + {a}
          = T.labels + ((OrderedTree.node b (B ++ [R'])).labels + {a}) := by rw [hmod, add_assoc]
        _ = T.labels + ((T.subtreeAtPos u_a).labels + {b}) := by rw [hsub_lbl]
        _ = (T.labels + {b}) + (T.subtreeAtPos u_a).labels := by ac_rfl
        _ = (0 ::ₘ (M + {b})) + (T.subtreeAtPos u_a).labels := by
              rw [hT.labels_eq, Multiset.cons_add]
        _ = (0 ::ₘ ((b ::ₘ M.erase a) + {a})) + (T.subtreeAtPos u_a).labels := by rw [← hMa]
        _ = (0 ::ₘ (b ::ₘ M.erase a)) + (T.subtreeAtPos u_a).labels + {a} := by
              simp only [Multiset.cons_add]; ac_rfl))
  have hroot : T'.label = 0 := by
    have hua_ne : u_a ≠ [] := fun h ↦ by
      have h' : oddPosOf a T = [] := h
      rw [h'] at hua_o; simp at hua_o
    dsimp only [T']; rw [replaceAt_def, rootLabel_modifyAt_of_ne_nil _ hua_ne, hT.rootLabel_eq]
  rw [isYanZhuTree_def]
  refine ⟨hlabels, hroot, fun p hp hp_odd ↦ ?_⟩
  by_cases hup : u_a <+: p
  · rcases hup with ⟨w, rfl⟩
    have hw_m : w ∈ (OrderedTree.node b (B ++ [R'])).positions := by
      dsimp only [T'] at hp; rw [replaceAt_def] at hp
      exact (mem_positions_modifyAt_append_iff _ hua_m w).mp hp
    have hsub_w : T'.subtreeAtPos (u_a ++ w) = (OrderedTree.node b (B ++ [R'])).subtreeAtPos w := by
      dsimp only [T']; rw [replaceAt_def]; exact subtreeAt_modifyAt_append _ hua_m w
    rcases w with _ | ⟨i, w'⟩
    · rw [OrderedTree.labelAtPos_def, hsub_w, OrderedTree.subtreeAtPos_nil,
        OrderedTree.label_node, OrderedTree.children_node]
      refine ⟨by simp [hB_len, hM'_cnt.2.1]; omega, fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hcB | hcR
      · exact hB_lbl c hcB
      · rw [List.mem_singleton.mp hcR]; exact hR'_root
    · rcases (OrderedTree.cons_mem_positions_iff _ i w').mp hw_m with ⟨hi, hw'⟩
      simp only [OrderedTree.children_node, List.length_append, List.length_singleton] at hi
      have hw'_odd : Odd w'.length :=
        odd_of_odd_add_succ hua_o (by simpa [List.length_append, List.length_cons] using hp_odd)
      by_cases hiB : i < B.length
      · have hp₀_m : u_b ++ (i :: w') ∈ T.positions :=
          (OrderedTree.mem_positions_append_iff hub_m _).mpr
            ((OrderedTree.cons_mem_positions_iff _ i w').mpr
              ⟨hiB, by simpa [List.getElem_append_left hiB] using hw'⟩)
        have hp₀_o : Odd (u_b ++ (i :: w')).length := by
          simpa [List.length_append, List.length_cons] using odd_add_succ_of_odd hub_o hw'_odd
        have hsub_eq : T'.subtreeAtPos (u_a ++ (i :: w')) = T.subtreeAtPos (u_b ++ (i :: w')) := by
          rw [hsub_w, OrderedTree.subtreeAtPos_cons_of_lt _ (by simp; omega),
            OrderedTree.subtreeAtPos_append hub_m, OrderedTree.subtreeAtPos_cons_of_lt _ hiB]
          simp only [OrderedTree.children_node, List.getElem_append_left hiB]; rfl
        have hne_a : u_b ++ (i :: w') ≠ u_a := fun heq ↦ by
          have h1 := congrArg List.length heq
          have h2 := ((isTreeDescendant_iff_prefix _ _).mp hdesc).length_le
          simp at h1 h2; omega
        have hne_b : u_b ++ (i :: w') ≠ u_b := fun heq ↦ by
          have := congrArg List.length heq; simp at this
        exact odd_cond_of_same_subtree hT hM hab ha hp₀_m hp₀_o hne_a hne_b hsub_eq
      · have hi_eq : i = B.length := by omega
        subst hi_eq
        have hw'_R : w' ∈ R'.positions := by simpa using hw'
        have hsub_R' : T'.subtreeAtPos (u_a ++ (B.length :: w')) = R'.subtreeAtPos w' := by
          rw [hsub_w, OrderedTree.subtreeAtPos_cons_of_lt _ (by simp)]; simp
        rw [OrderedTree.labelAtPos_def, hsub_R', ← OrderedTree.labelAtPos_def]
        exact hR'_odd w' hw'_R hw'_odd
  · have hpT : p ∈ T.positions := by
      dsimp only [T'] at hp; rw [replaceAt_def] at hp
      exact (mem_positions_modifyAt_of_not_prefix _ hua_m hup).mp hp
    have hne_a : p ≠ u_a := fun heq ↦ hup (heq ▸ List.prefix_refl p)
    have hne_b : p ≠ u_b := fun heq ↦
      hup ((List.prefix_append u_a _).trans (heq ▸ (isTreeDescendant_iff_prefix _ _).mp hdesc))
    by_cases hpu : p <+: u_a
    · rcases replaceAt_pres_of_odd_ancestor hua_m hpT hua_o hp_odd hpu hne_a with ⟨hpl, hpm⟩
      exact odd_cond_of_same_label_children hT hM hab ha hpT hp_odd hne_a hne_b hpl hpm
    · exact odd_cond_of_same_subtree hT hM hab ha hpT hp_odd hne_a hne_b
        (by
          dsimp only [T']; rw [replaceAt_def]
          exact subtreeAt_modifyAt_of_incomp _ hua_m hpT hup hpu)

private theorem psiStep_case11_main {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b)
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    {l : ℕ} (hdesc : oddPosOf b T =
      oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length] ++ [l]) :
    IsYanZhuTree (b ::ₘ M.erase a) (psiStep a b T) ∧ psiStep b a (psiStep a b T) = T := by
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set e_a := u_a ++ [A.length]; set B := (T.subtreeAtPos u_b).children
  set left := R.children.take l; set right := R.children.drop (l + 1)
  set R' := OrderedTree.node b (right ++ [.node a A] ++ left)
  set T' := replaceAt u_a (.node b (B ++ [R'])) T
  rw [psiStep_eq_case11 hcs hdesc]
  rcases rightmost_even_props hT hM ha with
    ⟨_, hua_m, hua_o, hua_l, hA_len, hcs_eq, hsub_ua, hA_lbl, hR_lbl, hea_m, hsub_ea⟩
  rcases case11_child_props hT hM ha hb hcs hdesc with ⟨hl_lt, _, _, hR_node⟩
  have hM'_cnt := multiset_shift_counts hab ha
  have hM'_pos := multiset_pos_shift hM a hb
  have hT' : IsYanZhuTree (b ::ₘ M.erase a) T' := by
    refine isYanZhuTree_case1_replaceAt hT hM hab ha hb hcs
      ((isTreeDescendant_iff_prefix _ _).mpr ⟨[l], hdesc.symm⟩)
      (OrderedTree.label_node _ _) ?_ ?_
    · conv_rhs => rw [hR_node]
      simp only [R', OrderedTree.labels_node_listSum, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← Multiset.singleton_add]
      dsimp only [A, left, right, R, cs_a, u_a, u_b]; ac_rfl
    · intro w hw hw_odd
      rcases w with _ | ⟨j, w'⟩
      · simp at hw_odd
      · rcases (OrderedTree.cons_mem_positions_iff R' j w').mp hw with ⟨hj_R', hw'⟩
        have hj : j < right.length + 1 + left.length := by
          have hj0 := hj_R'
          simp only [R', OrderedTree.children_node, List.length_append,
            List.length_singleton] at hj0
          omega
        have hchild_odd : ∀ idx : ℕ, Odd (e_a ++ (idx :: w')).length := fun idx ↦ by
          have he_len : e_a.length = u_a.length + 1 := by simp [e_a]
          rcases hua_o with ⟨x, hx⟩; rcases hw_odd with ⟨y, hy⟩
          simp only [List.length_cons] at hy
          exact ⟨x + y + 1, by simp [List.length_append, he_len, u_a, hx, hy]; omega⟩
        by_cases hjr : j < right.length
        · have hlj : l + 1 + j < R.children.length := by
            simp only [right, List.length_drop] at hjr; omega
          have hidx_eq : R'.children[j]'hj_R' = R.children[l + 1 + j]'hlj := by
            have hj1 : j < (right ++ [OrderedTree.node a A] ++ left).length := by simp; omega
            have h1 : (right ++ [OrderedTree.node a A] ++ left)[j]'hj1 = right[j] := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hjr]
            simpa [R', right, List.getElem_drop] using h1
          have hp₀_m : e_a ++ ((l + 1 + j) :: w') ∈ T.positions := by
            rw [OrderedTree.mem_positions_append_iff hea_m, hsub_ea]
            exact (OrderedTree.cons_mem_positions_iff R _ _).mpr ⟨hlj, by rwa [← hidx_eq]⟩
          have hsub_eq : R'.subtreeAtPos (j :: w') =
            T.subtreeAtPos (e_a ++ ((l + 1 + j) :: w')) := by
            rw [OrderedTree.subtreeAtPos_cons_of_lt R' hj_R',
              OrderedTree.subtreeAtPos_append hea_m, hsub_ea,
              OrderedTree.subtreeAtPos_cons_of_lt R hlj, ← hidx_eq]
          have hne_a : e_a ++ ((l + 1 + j) :: w') ≠ u_a := fun heq ↦ by
            have := congrArg List.length heq; simp [e_a] at this
          have hne_b : e_a ++ ((l + 1 + j) :: w') ≠ u_b := fun heq ↦ by
            rw [hdesc] at heq; injection List.append_cancel_left heq with h _; omega
          exact odd_cond_of_same_subtree hT hM hab ha hp₀_m (hchild_odd _) hne_a hne_b hsub_eq
        · by_cases hjeq : j = right.length
          · subst hjeq
            have hRj : R'.children[right.length]'hj_R' = .node a A := by
              simp [R', List.getElem_append_right]
            rcases w' with _ | ⟨k, w''⟩
            · rw [OrderedTree.labelAtPos_def, OrderedTree.subtreeAtPos_cons_of_lt R' hj_R', hRj,
                OrderedTree.subtreeAtPos_nil]
              simp only [OrderedTree.children_node, OrderedTree.label_node]
              exact ⟨by rw [hA_len, hM'_cnt.1]; omega, hA_lbl⟩
            · rw [hRj, OrderedTree.cons_mem_positions_iff] at hw'
              rcases hw' with ⟨hk, hw''⟩; simp only [OrderedTree.children_node] at hk hw''
              have hk_cs : k < (T.subtreeAtPos u_a).children.length := by
                have hk0 := hk; simp only [A, cs_a, List.length_dropLast] at hk0; omega
              have hcs_k : (T.subtreeAtPos u_a).children[k]'hk_cs = A[k]'hk :=
                (List.getElem_dropLast hk).symm
              have hp₀_m : u_a ++ (k :: w'') ∈ T.positions :=
                (OrderedTree.mem_positions_append_iff hua_m _).mpr
                  ((OrderedTree.cons_mem_positions_iff _ k w'').mpr ⟨hk_cs, by rwa [hcs_k]⟩)
              have hp₀_o : Odd (u_a ++ (k :: w'')).length := by
                rcases hua_o with ⟨x, hx⟩; rcases hw_odd with ⟨y, hy⟩
                simp only [List.length_cons] at hy
                exact ⟨x + y, by simp [List.length_append, u_a, hx]; omega⟩
              have hsub_eq : R'.subtreeAtPos (right.length :: k :: w'') =
                  T.subtreeAtPos (u_a ++ (k :: w'')) := by
                rw [OrderedTree.subtreeAtPos_cons_of_lt R' hj_R', hRj,
                  OrderedTree.subtreeAtPos_cons_of_lt _ (by simpa using hk),
                  OrderedTree.subtreeAtPos_append hua_m,
                  OrderedTree.subtreeAtPos_cons_of_lt _ hk_cs]
                simp only [OrderedTree.children_node, hcs_k]
              have hne_a : u_a ++ (k :: w'') ≠ u_a := fun heq ↦ by
                have := congrArg List.length heq; simp at this
              have hne_b : u_a ++ (k :: w'') ≠ u_b := fun heq ↦ by
                rw [hdesc, List.append_assoc] at heq
                injection List.append_cancel_left heq with h _; omega
              exact odd_cond_of_same_subtree hT hM hab ha hp₀_m hp₀_o hne_a hne_b hsub_eq
          · set t := j - (right.length + 1)
            have ht_lt : t < left.length := by omega
            have hl_lt' : l < R.children.length := hl_lt
            have hleft_len : left.length = l := List.length_take_of_le (Nat.le_of_lt hl_lt')
            have ht_R : t < R.children.length := by omega
            have hidx_eq : R'.children[j]'hj_R' = R.children[t]'ht_R := by
              have hj1 : j < (right ++ [OrderedTree.node a A] ++ left).length := by simp; omega
              have h1 : (right ++ [OrderedTree.node a A] ++ left)[j]'hj1 = left[t] := by
                rw [List.getElem_append_right (by simp; omega)]; simp [t]
              simpa [R', left, List.getElem_take] using h1
            have hp₀_m : e_a ++ (t :: w') ∈ T.positions := by
              rw [OrderedTree.mem_positions_append_iff hea_m, hsub_ea]
              exact (OrderedTree.cons_mem_positions_iff R _ _).mpr ⟨ht_R, by rwa [← hidx_eq]⟩
            have hsub_eq : R'.subtreeAtPos (j :: w') = T.subtreeAtPos (e_a ++ (t :: w')) := by
              rw [OrderedTree.subtreeAtPos_cons_of_lt R' hj_R',
                OrderedTree.subtreeAtPos_append hea_m, hsub_ea,
                OrderedTree.subtreeAtPos_cons_of_lt R ht_R, ← hidx_eq]
            have hne_a : e_a ++ (t :: w') ≠ u_a := fun heq ↦ by
              have := congrArg List.length heq; simp [e_a] at this
            have hne_b : e_a ++ (t :: w') ≠ u_b := fun heq ↦ by
              rw [hdesc] at heq; injection List.append_cancel_left heq with h _; omega
            exact odd_cond_of_same_subtree hT hM hab ha hp₀_m (hchild_odd _) hne_a hne_b hsub_eq
  refine ⟨hT', ?_⟩
  have hua_m' : u_a ∈ T'.positions := by
    dsimp only [T']; rw [replaceAt_def]; exact mem_positions_modifyAt_self _ hua_m
  have hsub_ua' : T'.subtreeAtPos u_a = .node b (B ++ [R']) := by
    dsimp only [T']; rw [replaceAt_def]; exact subtreeAt_modifyAt_self _ hua_m
  have hub'_eq : oddPosOf b T' = u_a :=
    oddPosOf_eq_of hT' hM'_pos hua_m' hua_o (by simp [OrderedTree.labelAtPos_def, hsub_ua'])
  have hcs'_ne : (T'.subtreeAtPos (oddPosOf b T')).children ≠ [] := by rw [hub'_eq, hsub_ua']; simp
  have hdrop' : (T'.subtreeAtPos (oddPosOf b T')).children.dropLast = B := by
    rw [hub'_eq, hsub_ua']; simp
  have hlast' : (T'.subtreeAtPos (oddPosOf b T')).children.getLast hcs'_ne = R' := by
    simp [hub'_eq, hsub_ua']
  set e'_b := u_a ++ [B.length]
  have he'_b_m : e'_b ∈ T'.positions := by
    dsimp only [T']; rw [replaceAt_def]
    exact (mem_positions_modifyAt_append_iff _ hua_m _).mpr
      ((OrderedTree.cons_mem_positions_iff _ _ []).mpr ⟨by simp, OrderedTree.nil_mem_positions _⟩)
  have hsub_eb' : T'.subtreeAtPos e'_b = R' := by
    dsimp only [T']; rw [replaceAt_def, subtreeAt_modifyAt_append _ hua_m,
      OrderedTree.subtreeAtPos_cons_of_lt _ (by simp), OrderedTree.subtreeAtPos_nil]; simp
  have hr_lt : right.length < R'.children.length := by simp [R']
  have hR'_r : R'.children[right.length]'hr_lt = .node a A := by
    simp [R', List.getElem_append_right]
  have hua'_m : e'_b ++ [right.length] ∈ T'.positions :=
    (OrderedTree.mem_positions_append_iff he'_b_m _).mpr
      ((OrderedTree.cons_mem_positions_iff _ _ []).mpr
        ⟨by rwa [hsub_eb'], OrderedTree.nil_mem_positions _⟩)
  have hua'_o : Odd (e'_b ++ [right.length]).length := by
    rcases hua_o with ⟨k, hk⟩; exact ⟨k + 1, by simp [e'_b, u_a, hk]; omega⟩
  have hsub_ua'' : T'.subtreeAtPos (e'_b ++ [right.length]) = .node a A := by
    rw [OrderedTree.subtreeAtPos_append he'_b_m, hsub_eb',
      OrderedTree.subtreeAtPos_cons_of_lt R' hr_lt, hR'_r, OrderedTree.subtreeAtPos_nil]
  have hua'_eq : oddPosOf a T' = e'_b ++ [right.length] :=
    oddPosOf_eq_of hT' hM'_pos hua'_m hua'_o (by simp [OrderedTree.labelAtPos_def, hsub_ua''])
  have hdesc' : oddPosOf a T' =
      oddPosOf b T' ++ [(T'.subtreeAtPos (oddPosOf b T')).children.dropLast.length] ++
        [right.length] := by rw [hdrop', hua'_eq, hub'_eq]
  rw [psiStep_eq_case11 hcs'_ne hdesc']
  rw [hlast', hdrop', hub'_eq, hua'_eq, hsub_ua'']
  simp only [OrderedTree.children_node]
  have htake' : R'.children.take right.length = right := by
    simp only [R', OrderedTree.children_node, List.append_assoc, List.singleton_append,
      List.take_left]
  have hdrop'' : R'.children.drop (right.length + 1) = left := by
    simp only [R', OrderedTree.children_node]
    have hlen : (right ++ [OrderedTree.node a A]).length = right.length + 1 := by simp
    rw [← hlen, List.drop_left]
  rw [htake', hdrop'', ← hR_node, ← hsub_ua]
  dsimp only [T']; rw [replaceAt_def, replaceAt_def, modifyAt_modifyAt _ _ hua_m]
  exact (modifyAt_congr_at (f :=
    (fun _ ↦ T.subtreeAtPos u_a) ∘ fun _ ↦ OrderedTree.node b (B ++ [R']))
    (g := id) hua_m rfl).trans (modifyAt_id u_a T)

private theorem psiStep_case12_main {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b)
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    {q : List ℕ} (hqlen : 2 ≤ q.length)
    (hdesc : oddPosOf b T =
      oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length] ++ q) :
    IsYanZhuTree (b ::ₘ M.erase a) (psiStep a b T) ∧ psiStep b a (psiStep a b T) = T := by
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set e_a := u_a ++ [A.length]; set B := (T.subtreeAtPos u_b).children
  set R₁ := replaceAt q (.node a A) R; set R' := R₁.relabelRoot b
  set T' := replaceAt u_a (.node b (B ++ [R'])) T
  rw [psiStep_eq_case12 hcs hqlen hdesc]
  rcases rightmost_even_props hT hM ha with
    ⟨_, hua_m, hua_o, hua_l, hA_len, hcs_eq, hsub_ua, hA_lbl, hR_lbl, hea_m, hsub_ea⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, hub_o, hub_l⟩
  have hq_m : q ∈ R.positions := by
    have := (OrderedTree.mem_positions_append_iff hea_m q).mp (hdesc ▸ hub_m); rwa [hsub_ea] at this
  have hq_o : Odd q.length :=
    odd_of_odd_add_succ hua_o (by
      have hlen : u_b.length = u_a.length + (q.length + 1) := by rw [hdesc]; simp [e_a]
      rwa [← hlen])
  have hq_ne : q ≠ [] := by rintro rfl; simp at hqlen
  have hsub_q : R.subtreeAtPos q = .node b B := by
    have h1 : T.subtreeAtPos u_b = R.subtreeAtPos q := by
      rw [hdesc, OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
    rw [← h1, ← hub_l, OrderedTree.labelAtPos_def, OrderedTree.node_label_children]
  have hM'_cnt := multiset_shift_counts hab ha
  have hM'_pos := multiset_pos_shift hM a hb
  have hR₁_lbl : R₁.label = a := by
    dsimp only [R₁]; rw [replaceAt_def, rootLabel_modifyAt_of_ne_nil _ hq_ne, hR_lbl]
  have hT' : IsYanZhuTree (b ::ₘ M.erase a) T' := by
    refine isYanZhuTree_case1_replaceAt hT hM hab ha hb hcs
      ((isTreeDescendant_iff_prefix _ _).mpr ⟨q, hdesc.symm⟩) (by simp [R']) ?_ ?_
    · have hmod_R : R₁.labels + (OrderedTree.node b B).labels =
          R.labels + (OrderedTree.node a A).labels := by
        dsimp only [R₁]; rw [replaceAt_def]
        simpa [hsub_q] using labels_modifyAt (fun _ ↦ OrderedTree.node a A) hq_m
      have hR'_lbl : R'.labels + {a} = R₁.labels + {b} := by
        rw [OrderedTree.labels_relabelRoot, hR₁_lbl]
        exact multiset_cons_erase_add_eq (hR₁_lbl ▸ R₁.label_mem_labels)
      calc R'.labels + (OrderedTree.node b B).labels + {a}
          = (R'.labels + {a}) + (OrderedTree.node b B).labels := by ac_rfl
        _ = (R₁.labels + (OrderedTree.node b B).labels) + {b} := by rw [hR'_lbl]; ac_rfl
        _ = R.labels + (OrderedTree.node a A).labels + {b} := by rw [hmod_R]
    · intro w hw hw_odd
      have hw_R₁ : w ∈ R₁.positions := by simpa [R'] using hw
      have hw_ne : w ≠ [] := by rintro rfl; simp at hw_odd
      have hsub_R' : R'.subtreeAtPos w = R₁.subtreeAtPos w :=
        OrderedTree.subtreeAtPos_relabelRoot_of_mem_of_ne_nil b hw_R₁ hw_ne
      rw [OrderedTree.labelAtPos_def, hsub_R', ← OrderedTree.labelAtPos_def]
      by_cases hqw : q <+: w
      · rcases hqw with ⟨z, rfl⟩
        have hz_m : z ∈ (OrderedTree.node a A).positions := by
          dsimp only [R₁] at hw_R₁; rw [replaceAt_def] at hw_R₁
          exact (mem_positions_modifyAt_append_iff _ hq_m z).mp hw_R₁
        have hsub_z : R₁.subtreeAtPos (q ++ z) = (OrderedTree.node a A).subtreeAtPos z := by
          dsimp only [R₁]; rw [replaceAt_def]; exact subtreeAt_modifyAt_append _ hq_m z
        rcases z with _ | ⟨k, z'⟩
        · rw [OrderedTree.labelAtPos_def, hsub_z, OrderedTree.subtreeAtPos_nil]
          simp only [OrderedTree.children_node, OrderedTree.label_node]
          exact ⟨by rw [hA_len, hM'_cnt.1]; omega, hA_lbl⟩
        · rcases (OrderedTree.cons_mem_positions_iff _ k z').mp hz_m with ⟨hk, hz'⟩
          simp only [OrderedTree.children_node] at hk hz'
          have hk_cs : k < (T.subtreeAtPos u_a).children.length := by
            have hk0 := hk; simp only [A, cs_a, List.length_dropLast] at hk0; omega
          have hcs_k : (T.subtreeAtPos u_a).children[k]'hk_cs = A[k]'hk :=
            (List.getElem_dropLast hk).symm
          have hp₀_m : u_a ++ (k :: z') ∈ T.positions :=
            (OrderedTree.mem_positions_append_iff hua_m _).mpr
              ((OrderedTree.cons_mem_positions_iff _ k z').mpr ⟨hk_cs, by rwa [hcs_k]⟩)
          have hp₀_o : Odd (u_a ++ (k :: z')).length := by
            have hz'_odd : Odd z'.length :=
              odd_of_odd_add_succ hq_o
                (by simpa [List.length_append, List.length_cons] using hw_odd)
            simpa [List.length_append, List.length_cons] using odd_add_succ_of_odd hua_o hz'_odd
          have hsub_eq : R₁.subtreeAtPos (q ++ (k :: z')) = T.subtreeAtPos (u_a ++ (k :: z')) := by
            rw [hsub_z, OrderedTree.subtreeAtPos_cons_of_lt _ (by simpa using hk),
              OrderedTree.subtreeAtPos_append hua_m, OrderedTree.subtreeAtPos_cons_of_lt _ hk_cs]
            simp only [OrderedTree.children_node, hcs_k]
          have hne_a : u_a ++ (k :: z') ≠ u_a := fun heq ↦ by
            have := congrArg List.length heq; simp at this
          have hne_b : u_a ++ (k :: z') ≠ u_b := fun heq ↦ by
            rw [hdesc, List.append_assoc] at heq
            injection List.append_cancel_left heq with h _; omega
          exact odd_cond_of_same_subtree hT hM hab ha hp₀_m hp₀_o hne_a hne_b hsub_eq
      · have hw_R : w ∈ R.positions := by
          dsimp only [R₁] at hw_R₁; rw [replaceAt_def] at hw_R₁
          exact (mem_positions_modifyAt_of_not_prefix _ hq_m hqw).mp hw_R₁
        have hp₀_m : e_a ++ w ∈ T.positions :=
          (OrderedTree.mem_positions_append_iff hea_m _).mpr (by rwa [hsub_ea])
        have hp₀_o : Odd (e_a ++ w).length := by
          have : e_a.length = u_a.length + 1 := by simp [e_a]
          have h1 := odd_add_succ_of_odd hua_o hw_odd
          simpa [List.length_append, this, Nat.add_assoc, Nat.add_comm] using h1
        have hne_a : e_a ++ w ≠ u_a := fun heq ↦ by
          have := congrArg List.length heq; simp [e_a] at this
        have hne_b : e_a ++ w ≠ u_b := fun heq ↦
          hqw (by rw [hdesc] at heq; rw [List.append_cancel_left heq])
        have hsub_p₀ : T.subtreeAtPos (e_a ++ w) = R.subtreeAtPos w := by
          rw [OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
        by_cases hwq : w <+: q
        · have hne_q : w ≠ q := fun heq ↦ hqw (heq ▸ List.prefix_refl w)
          rcases replaceAt_pres_of_odd_ancestor hq_m hw_R hq_o hw_odd hwq hne_q with ⟨hpl, hpm⟩
          exact odd_cond_of_same_label_children hT hM hab ha hp₀_m hp₀_o hne_a hne_b
            (by rw [OrderedTree.labelAtPos_def, OrderedTree.labelAtPos_def, hsub_p₀,
                  ← OrderedTree.labelAtPos_def, ← OrderedTree.labelAtPos_def]; exact hpl)
            (by rw [hpm, hsub_p₀])
        · exact odd_cond_of_same_subtree hT hM hab ha hp₀_m hp₀_o hne_a hne_b
            (by dsimp only [R₁]; rw [replaceAt_def]
                exact (subtreeAt_modifyAt_of_incomp _ hq_m hw_R hqw hwq).trans hsub_p₀.symm)
  refine ⟨hT', ?_⟩
  have hua_m' : u_a ∈ T'.positions := by
    dsimp only [T']; rw [replaceAt_def]; exact mem_positions_modifyAt_self _ hua_m
  have hsub_ua' : T'.subtreeAtPos u_a = .node b (B ++ [R']) := by
    dsimp only [T']; rw [replaceAt_def]; exact subtreeAt_modifyAt_self _ hua_m
  have hub'_eq : oddPosOf b T' = u_a :=
    oddPosOf_eq_of hT' hM'_pos hua_m' hua_o (by simp [OrderedTree.labelAtPos_def, hsub_ua'])
  have hcs'_ne : (T'.subtreeAtPos (oddPosOf b T')).children ≠ [] := by rw [hub'_eq, hsub_ua']; simp
  have hdrop' : (T'.subtreeAtPos (oddPosOf b T')).children.dropLast = B := by
    rw [hub'_eq, hsub_ua']; simp
  have hlast' : (T'.subtreeAtPos (oddPosOf b T')).children.getLast hcs'_ne = R' := by
    simp [hub'_eq, hsub_ua']
  set e'_b := u_a ++ [B.length]
  have he'_b_m : e'_b ∈ T'.positions := by
    dsimp only [T']; rw [replaceAt_def]
    exact (mem_positions_modifyAt_append_iff _ hua_m _).mpr
      ((OrderedTree.cons_mem_positions_iff _ _ []).mpr ⟨by simp, OrderedTree.nil_mem_positions _⟩)
  have hsub_eb' : T'.subtreeAtPos e'_b = R' := by
    dsimp only [T']; rw [replaceAt_def, subtreeAt_modifyAt_append _ hua_m,
      OrderedTree.subtreeAtPos_cons_of_lt _ (by simp), OrderedTree.subtreeAtPos_nil]; simp
  have hq_R₁ : q ∈ R₁.positions := by
    dsimp only [R₁]; rw [replaceAt_def]; exact mem_positions_modifyAt_self _ hq_m
  have hua'_m : e'_b ++ q ∈ T'.positions :=
    (OrderedTree.mem_positions_append_iff he'_b_m _).mpr (by simpa [hsub_eb', R'] using hq_R₁)
  have hua'_o : Odd (e'_b ++ q).length := by
    have : e'_b.length = u_a.length + 1 := by simp [e'_b]
    simpa [List.length_append, this, Nat.add_assoc, Nat.add_comm] using
      odd_add_succ_of_odd hua_o hq_o
  have hsub_ua'' : T'.subtreeAtPos (e'_b ++ q) = .node a A := by
    rw [OrderedTree.subtreeAtPos_append he'_b_m, hsub_eb',
      OrderedTree.subtreeAtPos_relabelRoot_of_mem_of_ne_nil b hq_R₁ hq_ne]
    dsimp only [R₁]; rw [replaceAt_def]; exact subtreeAt_modifyAt_self _ hq_m
  have hua'_eq : oddPosOf a T' = e'_b ++ q :=
    oddPosOf_eq_of hT' hM'_pos hua'_m hua'_o (by simp [OrderedTree.labelAtPos_def, hsub_ua''])
  have hdesc' : oddPosOf a T' =
      oddPosOf b T' ++ [(T'.subtreeAtPos (oddPosOf b T')).children.dropLast.length] ++ q := by
    rw [hdrop', hua'_eq, hub'_eq]
  rw [psiStep_eq_case12 hcs'_ne hqlen hdesc']
  rw [hlast', hdrop', hub'_eq, hua'_eq, hsub_ua'']
  simp only [OrderedTree.children_node]
  have hR_back : (replaceAt q (.node b B) R').relabelRoot a = R := by
    rw [show R' = R₁.relabelRoot b from rfl, replaceAt_relabelRoot_of_ne_nil hq_ne,
      OrderedTree.relabelRoot_relabelRoot]
    dsimp only [R₁]; rw [replaceAt_def, replaceAt_def, modifyAt_modifyAt _ _ hq_m]
    have hback : modifyAt ((fun _ ↦ OrderedTree.node b B) ∘ fun _ ↦ OrderedTree.node a A) q R =
        R := (modifyAt_congr_at (g := id) hq_m (by simp [hsub_q])).trans (modifyAt_id q R)
    rw [hback, ← hR_lbl, OrderedTree.relabelRoot_label]
  rw [hR_back, ← hsub_ua]
  dsimp only [T']; rw [replaceAt_def, replaceAt_def, modifyAt_modifyAt _ _ hua_m]
  exact (modifyAt_congr_at (f :=
    (fun _ ↦ T.subtreeAtPos u_a) ∘ fun _ ↦ OrderedTree.node b (B ++ [R']))
    (g := id) hua_m rfl).trans (modifyAt_id u_a T)

private theorem psiStep_case2_main {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b)
    (hcs : (T.subtreeAtPos (oddPosOf a T)).children ≠ [])
    (hndesc : ¬ IsTreeDescendant
      (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length]) (oddPosOf b T)) :
    IsYanZhuTree (b ::ₘ M.erase a) (psiStep a b T) ∧ psiStep b a (psiStep a b T) = T := by
  set u_a := oddPosOf a T; set u_b := oddPosOf b T
  set cs_a := (T.subtreeAtPos u_a).children; set A := cs_a.dropLast; set R := cs_a.getLast hcs
  set e_a := u_a ++ [A.length]; set T₁ := dropLastChildAt u_a T
  set T₂ := appendChildAt u_b (R.relabelRoot b) T₁
  rw [psiStep_eq_case2 hcs hndesc]
  rcases rightmost_even_props hT hM ha with
    ⟨_, hua_m, hua_o, hua_l, hA_len, hcs_eq, _, hA_lbl, hR_lbl, hea_m, hsub_ea⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨hub_m, hub_o, hub_l⟩
  have hu_ne : u_a ≠ u_b := fun heq ↦ by
    have h1 : T.labelAtPos u_a = T.labelAtPos u_b := congrArg T.labelAtPos heq
    rw [hua_l, hub_l] at h1; exact hab h1
  have hea_eq : e_a = u_a ++ [(T.subtreeAtPos u_a).children.length - 1] := by simp [e_a, A, cs_a]
  have hua_m₁ : u_a ∈ T₁.positions := by
    dsimp only [T₁]; rw [dropLastChildAt_def]; exact mem_positions_modifyAt_self _ hua_m
  have hub_m₁ : u_b ∈ T₁.positions :=
    (mem_positions_dropLastChildAt_iff hua_m hcs u_b).mpr ⟨hub_m, hea_eq ▸ hndesc⟩
  have hpres_ub := dropLastChildAt_pres_of_ne hua_m hcs hub_m₁ hu_ne.symm
  have hB₁_len : (T₁.subtreeAtPos u_b).children.length = M.count b - 1 := by
    have := congrArg List.length hpres_ub.2; simp only [List.length_map] at this
    rw [this]; simpa [hub_l] using hT.odd_children_length hub_m hub_o
  have hB₁_lbl : ∀ c ∈ (T₁.subtreeAtPos u_b).children, c.label = b := fun c hc ↦ by
    rcases List.mem_map.mp (hpres_ub.2 ▸ List.mem_map_of_mem hc) with ⟨c₀, hc₀, hce⟩
    exact hce.symm.trans ((hT.odd_child_rootLabel hub_m hub_o hc₀).trans hub_l)
  have hM'_cnt := multiset_shift_counts hab ha
  have hM'_pos := multiset_pos_shift hM a hb
  have hlabels : T₂.labels = 0 ::ₘ (b ::ₘ M.erase a) := by
    have hmod₁ : T₁.labels + (T.subtreeAtPos u_a).labels =
        T.labels + (OrderedTree.node (T.subtreeAtPos u_a).label A).labels := by
      dsimp only [T₁, A, cs_a]; rw [dropLastChildAt_def]
      exact labels_modifyAt (fun t ↦ OrderedTree.node t.label t.children.dropLast) hua_m
    have hmod₂ : T₂.labels + (T₁.subtreeAtPos u_b).labels =
        T₁.labels + (OrderedTree.node (T₁.subtreeAtPos u_b).label
          ((T₁.subtreeAtPos u_b).children ++ [R.relabelRoot b])).labels := by
      dsimp only [T₂]; rw [appendChildAt_def]
      exact labels_modifyAt
        (fun t ↦ OrderedTree.node t.label (t.children ++ [R.relabelRoot b])) hub_m₁
    have hlbl₁ : T₁.labels + R.labels = T.labels := by
      have hsub_lbl : (T.subtreeAtPos u_a).labels =
          (OrderedTree.node (T.subtreeAtPos u_a).label A).labels + R.labels := by
        conv_lhs => rw [← (T.subtreeAtPos u_a).node_label_children]
        rw [← hcs_eq]
        dsimp only [A, R, cs_a]
        simp only [OrderedTree.labels_node_listSum, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Multiset.cons_add]
        rfl
      rw [hsub_lbl, ← add_assoc] at hmod₁
      exact add_right_cancel (by
        rw [add_right_comm] at hmod₁; simpa [add_right_comm] using hmod₁)
    have hlbl₂ : T₂.labels = T₁.labels + (R.relabelRoot b).labels := by
      have hsub_lbl : (OrderedTree.node (T₁.subtreeAtPos u_b).label
          ((T₁.subtreeAtPos u_b).children ++ [R.relabelRoot b])).labels =
          (T₁.subtreeAtPos u_b).labels + (R.relabelRoot b).labels := by
        conv_rhs => rw [← (T₁.subtreeAtPos u_b).node_label_children]
        simp only [OrderedTree.labels_node_listSum, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Multiset.cons_add]
      rw [hsub_lbl, ← add_assoc, add_right_comm] at hmod₂; exact add_right_cancel hmod₂
    have hRrel : (R.relabelRoot b).labels + {a} = R.labels + {b} := by
      rw [OrderedTree.labels_relabelRoot, hR_lbl]
      exact multiset_cons_erase_add_eq (hR_lbl ▸ R.label_mem_labels)
    have ha_mem : a ∈ M := Multiset.count_pos.mp (by omega)
    exact add_right_cancel (by
      calc T₂.labels + {a}
          = T₁.labels + ((R.relabelRoot b).labels + {a}) := by rw [hlbl₂, add_assoc]
        _ = (T₁.labels + R.labels) + {b} := by rw [hRrel, add_assoc]
        _ = (0 ::ₘ M) + {b} := by rw [hlbl₁, hT.labels_eq]
        _ = 0 ::ₘ (M + {b}) := by rw [Multiset.cons_add]
        _ = (0 ::ₘ (b ::ₘ M.erase a)) + {a} := by
              rw [← multiset_cons_erase_add_eq ha_mem]; simp only [Multiset.cons_add])
  have hroot : T₂.label = 0 := by
    dsimp only [T₂, T₁]
    rw [appendChildAt_def, rootLabel_modifyAt_of_pres (fun _ ↦ by simp),
      dropLastChildAt_def, rootLabel_modifyAt_of_pres (fun _ ↦ by simp), hT.rootLabel_eq]
  have hT₂ : IsYanZhuTree (b ::ₘ M.erase a) T₂ := by
    rw [isYanZhuTree_def]
    refine ⟨hlabels, hroot, fun p hp hp_odd ↦ ?_⟩
    rcases (mem_positions_appendChildAt_iff hub_m₁ (R.relabelRoot b) p).mp hp with
      hp₁ | ⟨w, hw, rfl⟩
    · by_cases hpb : p = u_b
      · subst hpb
        have hsub_b : T₂.subtreeAtPos u_b =
            .node (T₁.subtreeAtPos u_b).label
              ((T₁.subtreeAtPos u_b).children ++ [R.relabelRoot b]) := by
          dsimp only [T₂]; rw [appendChildAt_def]; exact subtreeAt_modifyAt_self _ hub_m₁
        have hlbl_b : T₂.labelAtPos u_b = b := by
          rw [OrderedTree.labelAtPos_def, hsub_b, OrderedTree.label_node,
            ← OrderedTree.labelAtPos_def]
          exact hpres_ub.1.trans hub_l
        rw [hlbl_b, hsub_b]
        simp only [OrderedTree.children_node]
        refine ⟨by simp only [List.length_append, List.length_singleton, hB₁_len, hM'_cnt.2.1]
                   omega, fun c hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hcB | hcR
        · exact hB₁_lbl c hcB
        · rw [List.mem_singleton.mp hcR]; simp
      · have hpres₂ := appendChildAt_pres_of_ne hub_m₁ (R.relabelRoot b) hp₁ hpb
        by_cases hpa : p = u_a
        · subst hpa
          have hsub_a₁ : T₁.subtreeAtPos u_a = .node a A := by
            dsimp only [T₁]; rw [dropLastChildAt_def, subtreeAt_modifyAt_self _ hua_m]
            rw [OrderedTree.labelAtPos_def] at hua_l; rw [hua_l]
          have hlbl_a : T₂.labelAtPos u_a = a := by
            rw [hpres₂.1, OrderedTree.labelAtPos_def, hsub_a₁, OrderedTree.label_node]
          have hmap_a : (T₂.subtreeAtPos u_a).children.map OrderedTree.label =
              A.map OrderedTree.label := by
            rw [hpres₂.2, hsub_a₁, OrderedTree.children_node]
          rw [hlbl_a]
          refine ⟨by
            have hlen := congrArg List.length hmap_a; simp only [List.length_map] at hlen
            rw [hlen, hA_len, hM'_cnt.1]; omega, fun c hc ↦ ?_⟩
          rcases List.mem_map.mp (hmap_a ▸ List.mem_map_of_mem hc) with ⟨c₀, hc₀, hce⟩
          exact hce.symm.trans (hA_lbl c₀ hc₀)
        · have hpres₁ := dropLastChildAt_pres_of_ne hua_m hcs hp₁ hpa
          have hpT : p ∈ T.positions :=
            ((mem_positions_dropLastChildAt_iff hua_m hcs p).mp hp₁).1
          exact odd_cond_of_same_label_children hT hM hab ha hpT hp_odd hpa hpb
            (hpres₂.1.trans hpres₁.1) (hpres₂.2.trans hpres₁.2)
    · have hw_R : w ∈ R.positions := by simpa using hw
      have hw_odd : Odd w.length :=
        odd_of_odd_add_succ hub_o (by
          have : (u_b ++ [(T₁.subtreeAtPos u_b).children.length] ++ w).length =
              u_b.length + (w.length + 1) := by simp
          rwa [← this])
      have hw_ne : w ≠ [] := by rintro rfl; simp at hw_odd
      have hp₀_m : e_a ++ w ∈ T.positions :=
        (OrderedTree.mem_positions_append_iff hea_m _).mpr (by rwa [hsub_ea])
      have hp₀_o : Odd (e_a ++ w).length := by
        have : e_a.length = u_a.length + 1 := by simp [e_a]
        simpa [List.length_append, this, Nat.add_assoc, Nat.add_comm] using
          odd_add_succ_of_odd hua_o hw_odd
      have hsub_eq : T₂.subtreeAtPos (u_b ++ [(T₁.subtreeAtPos u_b).children.length] ++ w) =
          T.subtreeAtPos (e_a ++ w) := by
        dsimp only [T₂]
        rw [List.append_assoc, List.singleton_append, appendChildAt_def,
          subtreeAt_modifyAt_append _ hub_m₁, OrderedTree.subtreeAtPos_cons_of_lt _ (by simp),
          OrderedTree.subtreeAtPos_append hea_m, hsub_ea]
        simpa using OrderedTree.subtreeAtPos_relabelRoot_of_mem_of_ne_nil b hw_R hw_ne
      have hne_a : e_a ++ w ≠ u_a := fun heq ↦ by
        have := congrArg List.length heq; simp [e_a] at this
      have hne_b : e_a ++ w ≠ u_b := fun heq ↦
        hndesc ((isTreeDescendant_iff_prefix _ _).mpr ⟨w, heq⟩)
      exact odd_cond_of_same_subtree hT hM hab ha hp₀_m hp₀_o hne_a hne_b hsub_eq
  refine ⟨hT₂, ?_⟩
  have hub_m₂ : u_b ∈ T₂.positions := by
    dsimp only [T₂]; rw [appendChildAt_def]; exact mem_positions_modifyAt_self _ hub_m₁
  have hua_m₂ : u_a ∈ T₂.positions :=
    (mem_positions_appendChildAt_iff hub_m₁ (R.relabelRoot b) u_a).mpr (Or.inl hua_m₁)
  have hsub_b₂ : T₂.subtreeAtPos u_b =
      .node (T₁.subtreeAtPos u_b).label ((T₁.subtreeAtPos u_b).children ++ [R.relabelRoot b]) := by
    dsimp only [T₂]; rw [appendChildAt_def]; exact subtreeAt_modifyAt_self _ hub_m₁
  have hub'_eq : oddPosOf b T₂ = u_b :=
    oddPosOf_eq_of hT₂ hM'_pos hub_m₂ hub_o (by
      rw [OrderedTree.labelAtPos_def, hsub_b₂, OrderedTree.label_node,
        ← OrderedTree.labelAtPos_def]
      exact hpres_ub.1.trans hub_l)
  have hua'_eq : oddPosOf a T₂ = u_a :=
    oddPosOf_eq_of hT₂ hM'_pos hua_m₂ hua_o (by
      rw [(appendChildAt_pres_of_ne hub_m₁ (R.relabelRoot b) hua_m₁ hu_ne).1,
        OrderedTree.labelAtPos_def]
      dsimp only [T₁]; rw [dropLastChildAt_def, subtreeAt_modifyAt_self _ hua_m,
        OrderedTree.label_node, ← OrderedTree.labelAtPos_def]
      exact hua_l)
  have hcs'_ne : (T₂.subtreeAtPos (oddPosOf b T₂)).children ≠ [] := by rw [hub'_eq, hsub_b₂]; simp
  have hdrop' : (T₂.subtreeAtPos (oddPosOf b T₂)).children.dropLast =
    (T₁.subtreeAtPos u_b).children := by
    rw [hub'_eq, hsub_b₂]; simp
  have hlast' : (T₂.subtreeAtPos (oddPosOf b T₂)).children.getLast hcs'_ne = R.relabelRoot b := by
    simp [hub'_eq, hsub_b₂]
  have hndesc' : ¬ IsTreeDescendant
      (oddPosOf b T₂ ++ [(T₂.subtreeAtPos (oddPosOf b T₂)).children.dropLast.length])
      (oddPosOf a T₂) := by
    rw [hdrop', hub'_eq, hua'_eq]; intro hpre
    have hm := (OrderedTree.mem_positions_append_iff hub_m₁ _).mp
      (mem_positions_prefix ((isTreeDescendant_iff_prefix _ _).mp hpre) hua_m₁)
    rcases (OrderedTree.cons_mem_positions_iff _ _ []).mp hm with ⟨hlt, _⟩; omega
  rw [psiStep_eq_case2 hcs'_ne hndesc']
  rw [hlast', hub'_eq, hua'_eq, OrderedTree.relabelRoot_relabelRoot]
  have hR_back : R.relabelRoot a = R := by rw [← hR_lbl, OrderedTree.relabelRoot_label]
  rw [hR_back, show T₂ = appendChildAt u_b (R.relabelRoot b) T₁ from rfl,
    dropLastChildAt_appendChildAt hub_m₁, show T₁ = dropLastChildAt u_a T from rfl]
  exact appendChildAt_dropLastChildAt hua_m hcs

private theorem psiStep_closure_and_invol {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b) :
    IsYanZhuTree (b ::ₘ M.erase a) (psiStep a b T) ∧ psiStep b a (psiStep a b T) = T := by
  rcases rightmost_even_props hT hM ha with ⟨hcs, _, hua_o, _, _, _, _, _, _, _, _⟩
  rcases oddPosOf_spec (x := b) hT hM (Multiset.count_pos.mp (by omega)) with ⟨_, hub_o, _⟩
  by_cases hd : IsTreeDescendant
      (oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length]) (oddPosOf b T)
  · set e_a := oddPosOf a T ++ [(T.subtreeAtPos (oddPosOf a T)).children.dropLast.length]
    set q := (oddPosOf b T).drop e_a.length
    have hdesc : oddPosOf b T = e_a ++ q :=
      (prefix_eq_append_drop ((isTreeDescendant_iff_prefix _ _).mp hd)).symm
    have hq_o : Odd q.length :=
      odd_of_odd_add_succ hua_o (by
        have : (oddPosOf b T).length = (oddPosOf a T).length + (q.length + 1) := by
          rw [hdesc]; simp [e_a]
        rwa [← this])
    rcases q with _ | ⟨l, _ | ⟨m, q'⟩⟩
    · simp at hq_o
    · exact psiStep_case11_main hT hM hab ha hb hcs hdesc
    · exact psiStep_case12_main hT hM hab ha hb hcs (by simp) hdesc
  · exact psiStep_case2_main hT hM hab ha hb hcs hd

/-- Closure of `IsYanZhuTree` under `psiStep a b`. -/
theorem isYanZhuTree_psiStep {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b) :
    IsYanZhuTree (b ::ₘ M.erase a) (psiStep a b T) :=
  (psiStep_closure_and_invol hT hM hab ha hb).1

/-- Exact involution property of the symmetric tree transformation `psiStep`. -/
theorem psiStep_invol {M : Multiset ℕ} {T : OrderedTree ℕ} {a b : ℕ}
    (hT : IsYanZhuTree M T) (hM : ∀ x ∈ M, 0 < x) (hab : a ≠ b)
    (ha : 2 ≤ M.count a) (hb : 1 ≤ M.count b) :
    psiStep b a (psiStep a b T) = T :=
  (psiStep_closure_and_invol hT hM hab ha hb).2

end Papers.arxiv_2106_04348
