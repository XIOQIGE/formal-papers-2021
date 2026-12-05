module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.Filters
public import Papers.arxiv_2105_05685.LabelFilter
public import Papers.arxiv_2105_05685.SplitChildren
import Mathlib.Tactic

/-!
# Appendix B Execution Trace and Formalization Note (`annex:example`)

Formalizes Appendix B (`annex:example`, Figures 9–10, Table 1, `article.tex:911–1095`) and
trace formalization note (`article.tex:994`) of Ingels–Azaïs (`arXiv:2105.05685v1`), under standard
Lean axioms:

1. **8-Node Trees, Labels, and Isomorphisms (`article.tex:911–964`, Figure 9)**: `annexParent1`,
   `annexParent2`, `annexTree1`, `annexTree2`, `annexLabel1`, `annexLabel2`, `annexLabeledTree1`,
   `annexLabeledTree2`, `annexTree1ToFig4Isom`, `annexIsom1`, `annexIsom2`, `annexCipher`,
   `nbIsom_annexTree1 = 8`, `nbIsom_annexTree2 = 8`.
2. **Table 1 Rows 1–5 (`article.tex:960–1029`, Figure 10)**:
   - Row 1 (Init): `annexInitBag`, `annexInitBags`, `searchSpaceCard_annexInitBags` (`40320`).
   - Row 2 (Depth): `annex_depthSlice_eq`, `annexDepthBag1`, `annexDepthBag2`, `annexDepthBags`,
     `searchSpaceCard_annexDepthBags` (`144`), `annexInit_to_depth_reduction` (`280`),
     `annex_splitChildren_root`.
   - Row 3 (Parents/ChildrenSig): `annex_ahuClass_values`, `annex_parent_childrenSig_eq`,
     `annex_parentChildrenSigSlice_bag2_eq`.
   - Row 4 (Equiv): `annex_ahuClassSlice_eq`, `annexEquivBagRed`, `annexEquivBags`,
     `searchSpaceCard_annexEquivBags` (`48`), `annexDepth_to_equiv_reduction` (`3`),
     `annex_splitChildren_leaf13`.
   - Row 5 (Labels & Figure 10): `annex_labelSlice_eq`, `annexFinalBag`, `annexFinalBags`,
     `searchSpaceCard_annexFinalBags` (`2`), `annexEquiv_to_final_reduction` (`24`, `20160`),
     `annexFinalNodePartialBij`, `annexFinalLabelPartialBij`, `annexFinalState_consistent`.
3. **Appendix B Trace Note (`article.tex:994`)**: `annexReducedRedBag` (`({2}, {2})`),
   `annex_mapNodes_parent_bag_reduction`, `erratum_L994_trace_contradiction`.

## Formalization notes

- Appendix B (`article.tex:994`, `arXiv:2105.05685v1`): During `\textsc{MapNodes}(u_8, v_6)`
  (`(7, 5)`), `\textsc{MapNodes}(u_4, v_2)` (`(3, 1)`) deletes `(3, 1)` from
  $B_C = (\{u_3, u_4\}, \{v_2, v_3\}) = (\{2, 3\}, \{1, 2\})$, shrinking $B_C$ to
  $(\{u_3\}, \{v_3\}) = (\{2\}, \{2\})$ (`annexReducedRedBag`), NOT `(u_3, v_2)` as stated at
  `article.tex:994`. Deduction Rule 1 maps `u_3 ↦ v_3` (`2 ↦ 2`, matching Table 1 and Figure 10);
  mapping `u_3 ↦ v_2` as well would violate injectivity of `φ`.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Private Evaluation Helpers -/

private lemma bag_searchCard_eq {V₁ V₂ : Type*} (B : Bag V₁ V₂) {n : ℕ}
    (h : B.left.card = n) : B.searchCard = n.factorial := by
  rw [Bag.searchCard_def, Bag.size_def, h]

private lemma splitChildrenBag_eq_self_of_subset {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Cu : Finset V₁) (Cv : Finset V₂) (B : Bag V₁ V₂)
    (hL : B.left ⊆ Cu) (hR : B.right ⊆ Cv) : splitChildrenBag Cu Cv B = some [B] := by
  have hiL : B.splitBagInterLeft Cu = B.left := by
    rw [Bag.splitBagInterLeft_def, Finset.inter_eq_left.mpr hL]
  have hiR : B.splitBagInterRight Cv = B.right := by
    rw [Bag.splitBagInterRight_def, Finset.inter_eq_left.mpr hR]
  have hdL : B.splitBagDiffLeft Cu = ∅ := by
    rw [Bag.splitBagDiffLeft_def, Finset.inter_eq_left.mpr hL, Finset.sdiff_self]
  have hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card := by
    rw [hiL, hiR, B.card_eq]
  have hne1 : (B.splitBagInterLeft Cu).Nonempty := hiL ▸ B.nonempty_left
  have hne2 : ¬(B.splitBagDiffLeft Cu).Nonempty := by rw [hdL]; simp
  rw [splitChildrenBag_def]
  simp only [dite_eq_left hcard, dite_eq_left hne1, dite_eq_right hne2, List.append_nil]
  exact congrArg (fun X ↦ some [X])
    (Bag.ext (by rw [Bag.splitBagInter_left, hiL]) (by rw [Bag.splitBagInter_right, hiR]))

private lemma splitChildrenBag_eq_self_of_disjoint {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] (Cu : Finset V₁) (Cv : Finset V₂) (B : Bag V₁ V₂)
    (hL : Disjoint B.left Cu) (hR : Disjoint B.right Cv) : splitChildrenBag Cu Cv B = some [B] := by
  have hiL : B.splitBagInterLeft Cu = ∅ := by
    rw [Bag.splitBagInterLeft_def, Finset.disjoint_iff_inter_eq_empty.mp hL]
  have hiR : B.splitBagInterRight Cv = ∅ := by
    rw [Bag.splitBagInterRight_def, Finset.disjoint_iff_inter_eq_empty.mp hR]
  have hdL : B.splitBagDiffLeft Cu = B.left := by
    rw [Bag.splitBagDiffLeft_def, Finset.disjoint_iff_inter_eq_empty.mp hL, Finset.sdiff_empty]
  have hdR : B.splitBagDiffRight Cv = B.right := by
    rw [Bag.splitBagDiffRight_def, Finset.disjoint_iff_inter_eq_empty.mp hR, Finset.sdiff_empty]
  have hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card := by
    rw [hiL, hiR]; rfl
  have hne1 : ¬(B.splitBagInterLeft Cu).Nonempty := by rw [hiL]; simp
  have hne2 : (B.splitBagDiffLeft Cu).Nonempty := hdL ▸ B.nonempty_left
  rw [splitChildrenBag_def]
  simp only [dite_eq_left hcard, dite_eq_right hne1, dite_eq_left hne2, List.nil_append]
  exact congrArg (fun X ↦ some [X])
    (Bag.ext (by rw [Bag.splitBagDiff_left, hdL]) (by rw [Bag.splitBagDiff_right, hdR]))

/-! ### 1. 8-Node Benchmark Trees, Labels, and Isomorphisms (`article.tex:911–964`, Figure 9) -/

/-- Parent map for $T_1$ in breadth-first order ($u_1, \dots, u_8$ indexed by `0..7` in `Fin 8`). -/
def annexParent1 : Fin 8 → Fin 8
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3

@[simp] theorem annexParent1_apply (v : Fin 8) : annexParent1 v =
    match v with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 := by
  fin_cases v <;> rfl

theorem annexParent1_def : annexParent1 =
    fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 2 | 6 => 3 | 7 => 3 :=
  funext annexParent1_apply

/-- Parent map for $T_2$ in breadth-first order ($v_1, \dots, v_8$ indexed by `0..7` in `Fin 8`). -/
def annexParent2 : Fin 8 → Fin 8
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2

@[simp] theorem annexParent2_apply (v : Fin 8) : annexParent2 v =
    match v with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 := by
  fin_cases v <;> rfl

theorem annexParent2_def : annexParent2 =
    fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 :=
  funext annexParent2_apply

/-- First 8-node unordered rooted tree $T_1$ of Appendix B, rooted at `0` ($u_1$). -/
def annexTree1 : RootedTree (Fin 8) :=
  RootedTree.ofParentMap 0 annexParent1 (by simp) fun v ↦ by
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem annexTree1_def :
    annexTree1 = RootedTree.ofParentMap 0 annexParent1 (by simp) fun v ↦ by
      fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ := by
  rw [annexTree1]

/-- Second 8-node unordered rooted tree $T_2$ of Appendix B, rooted at `0` ($v_1$). -/
def annexTree2 : RootedTree (Fin 8) :=
  RootedTree.ofParentMap 0 annexParent2 (by simp) fun v ↦ by
    fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

theorem annexTree2_def :
    annexTree2 = RootedTree.ofParentMap 0 annexParent2 (by simp) fun v ↦ by
      fin_cases v <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ := by
  rw [annexTree2]

@[simp] theorem annexTree1_root : annexTree1.root = 0 := by
  rw [annexTree1_def, RootedTree.ofParentMap_root]

@[simp] theorem annexTree2_root : annexTree2.root = 0 := by
  rw [annexTree2_def, RootedTree.ofParentMap_root]

@[simp] theorem annexTree1_parent (v : Fin 8) : annexTree1.parent v = annexParent1 v := by
  rw [annexTree1_def, RootedTree.ofParentMap_parent]

@[simp] theorem annexTree2_parent (v : Fin 8) : annexTree2.parent v = annexParent2 v := by
  rw [annexTree2_def, RootedTree.ofParentMap_parent]

theorem annexTree1_children (u : Fin 8) :
    annexTree1.children u = Finset.univ.filter fun v : Fin 8 ↦ v ≠ 0 ∧ annexParent1 v = u := by
  rw [annexTree1_def, RootedTree.ofParentMap_children]

theorem annexTree2_children (u : Fin 8) :
    annexTree2.children u = Finset.univ.filter fun v : Fin 8 ↦ v ≠ 0 ∧ annexParent2 v = u := by
  rw [annexTree2_def, RootedTree.ofParentMap_children]

/-- Node labeling `annexLabel1 : Fin 8 → Latin3` of $T_1$ in breadth-first order. -/
def annexLabel1 : Fin 8 → Latin3
  | 0 => .B | 1 => .C | 2 => .A | 3 => .A | 4 => .C | 5 => .C | 6 => .A | 7 => .B

@[simp] theorem annexLabel1_apply (v : Fin 8) :
    annexLabel1 v =
      match v with
      | 0 => .B | 1 => .C | 2 => .A | 3 => .A | 4 => .C | 5 => .C | 6 => .A | 7 => .B := by
  fin_cases v <;> rfl

theorem annexLabel1_def : annexLabel1 =
    fun | 0 => .B | 1 => .C | 2 => .A | 3 => .A | 4 => .C | 5 => .C | 6 => .A | 7 => .B :=
  funext annexLabel1_apply

/-- Node labeling `annexLabel2 : Fin 8 → Greek3` of $T_2$ in breadth-first order. -/
def annexLabel2 : Fin 8 → Greek3
  | 0 => .β | 1 => .α | 2 => .α | 3 => .γ | 4 => .α | 5 => .β | 6 => .γ | 7 => .γ

@[simp] theorem annexLabel2_apply (v : Fin 8) :
    annexLabel2 v =
      match v with
      | 0 => .β | 1 => .α | 2 => .α | 3 => .γ | 4 => .α | 5 => .β | 6 => .γ | 7 => .γ := by
  fin_cases v <;> rfl

theorem annexLabel2_def : annexLabel2 =
    fun | 0 => .β | 1 => .α | 2 => .α | 3 => .γ | 4 => .α | 5 => .β | 6 => .γ | 7 => .γ :=
  funext annexLabel2_apply

/-- First 8-node labeled tree $T_1$ of Appendix B. -/
abbrev annexLabeledTree1 : LabeledTree (Fin 8) Latin3 := ⟨annexTree1, annexLabel1⟩

@[simp] theorem annexLabeledTree1_toRootedTree :
    annexLabeledTree1.toRootedTree = annexTree1 := rfl

@[simp] theorem annexLabeledTree1_label :
    annexLabeledTree1.label = annexLabel1 := rfl

/-- Second 8-node labeled tree $T_2$ of Appendix B. -/
abbrev annexLabeledTree2 : LabeledTree (Fin 8) Greek3 := ⟨annexTree2, annexLabel2⟩

@[simp] theorem annexLabeledTree2_toRootedTree :
    annexLabeledTree2.toRootedTree = annexTree2 := rfl

@[simp] theorem annexLabeledTree2_label :
    annexLabeledTree2.label = annexLabel2 := rfl

/-- Permutation re-indexing `annexTree1` onto `fig4Tree`. -/
def annexTree1ToFig4Equiv : Fin 8 ≃ Fin 8 where
  toFun | 0 => 0 | 1 => 7 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6
  invFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 1
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

@[simp] theorem annexTree1ToFig4Equiv_apply (v : Fin 8) : annexTree1ToFig4Equiv v =
    match v with | 0 => 0 | 1 => 7 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 := by
  fin_cases v <;> rfl

theorem annexTree1ToFig4Equiv_def : annexTree1ToFig4Equiv =
    ⟨fun | 0 => 0 | 1 => 7 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6,
     fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 1,
     fun x ↦ by revert x; decide, fun x ↦ by revert x; decide⟩ :=
  Equiv.ext annexTree1ToFig4Equiv_apply

/-- Tree isomorphism between `annexTree1` and `fig4Tree`. -/
def annexTree1ToFig4Isom : TreeIsom annexTree1 fig4Tree where
  toEquiv := annexTree1ToFig4Equiv
  map_child' {u v} h := by
    rw [annexTree1_children] at h; rw [fig4Tree_children]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, annexParent1_apply,
      fig4Parent_apply, annexTree1ToFig4Equiv_apply] at h ⊢
    revert u v h; decide
  map_root' := by rw [annexTree1_root, fig4Tree_root]; rfl

@[simp] theorem annexTree1ToFig4Isom_apply (v : Fin 8) :
    annexTree1ToFig4Isom v = annexTree1ToFig4Equiv v := by
  rw [← TreeIsom.toEquiv_apply, annexTree1ToFig4Isom]

theorem annexTree1ToFig4Isom_def : annexTree1ToFig4Isom = ⟨annexTree1ToFig4Equiv,
    fun {u v} h ↦ by simpa [annexTree1ToFig4Isom_apply] using annexTree1ToFig4Isom.map_child' h,
    by rw [annexTree1_root, fig4Tree_root]; simp⟩ :=
  TreeIsom.ext annexTree1ToFig4Isom_apply

/-- First valid label-preserving permutation $\varphi_1 : T_1 \simeq T_2$. -/
def annexEquiv1 : Fin 8 ≃ Fin 8 where
  toFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5
  invFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

@[simp] theorem annexEquiv1_apply (v : Fin 8) : annexEquiv1 v =
    match v with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5 := by
  fin_cases v <;> rfl

theorem annexEquiv1_def : annexEquiv1 =
    ⟨fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5,
     fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5,
     fun x ↦ by revert x; decide, fun x ↦ by revert x; decide⟩ :=
  Equiv.ext annexEquiv1_apply

/-- Second valid label-preserving permutation $\varphi_2 : T_1 \simeq T_2$ (swapping
$u_5, u_6 \mapsto v_8, v_7$ in $B_\gamma$). -/
def annexEquiv2 : Fin 8 ≃ Fin 8 where
  toFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 7 | 5 => 6 | 6 => 4 | 7 => 5
  invFun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 5 | 7 => 4
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

@[simp] theorem annexEquiv2_apply (v : Fin 8) : annexEquiv2 v =
    match v with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 7 | 5 => 6 | 6 => 4 | 7 => 5 := by
  fin_cases v <;> rfl

theorem annexEquiv2_def : annexEquiv2 =
    ⟨fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 7 | 5 => 6 | 6 => 4 | 7 => 5,
     fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 6 | 5 => 7 | 6 => 5 | 7 => 4,
     fun x ↦ by revert x; decide, fun x ↦ by revert x; decide⟩ :=
  Equiv.ext annexEquiv2_apply

/-- First label-preserving tree isomorphism `annexIsom1 : TreeIsom annexTree1 annexTree2`. -/
def annexIsom1 : TreeIsom annexTree1 annexTree2 where
  toEquiv := annexEquiv1
  map_child' {u v} h := by
    rw [annexTree1_children] at h; rw [annexTree2_children]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, annexParent1_apply,
      annexParent2_apply, annexEquiv1_apply] at h ⊢
    revert u v h; decide
  map_root' := by rw [annexTree1_root, annexTree2_root]; rfl

@[simp] theorem annexIsom1_apply (v : Fin 8) : annexIsom1 v = annexEquiv1 v := by
  rw [← TreeIsom.toEquiv_apply, annexIsom1]

theorem annexIsom1_def : annexIsom1 = ⟨annexEquiv1,
    fun {u v} h ↦ by simpa [annexIsom1_apply] using annexIsom1.map_child' h,
    by rw [annexTree1_root, annexTree2_root]; simp⟩ :=
  TreeIsom.ext annexIsom1_apply

/-- Second label-preserving tree isomorphism `annexIsom2 : TreeIsom annexTree1 annexTree2`. -/
def annexIsom2 : TreeIsom annexTree1 annexTree2 where
  toEquiv := annexEquiv2
  map_child' {u v} h := by
    rw [annexTree1_children] at h; rw [annexTree2_children]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, annexParent1_apply,
      annexParent2_apply, annexEquiv2_apply] at h ⊢
    revert u v h; decide
  map_root' := by rw [annexTree1_root, annexTree2_root]; rfl

@[simp] theorem annexIsom2_apply (v : Fin 8) : annexIsom2 v = annexEquiv2 v := by
  rw [← TreeIsom.toEquiv_apply, annexIsom2]

theorem annexIsom2_def : annexIsom2 = ⟨annexEquiv2,
    fun {u v} h ↦ by simpa [annexIsom2_apply] using annexIsom2.map_child' h,
    by rw [annexTree1_root, annexTree2_root]; simp⟩ :=
  TreeIsom.ext annexIsom2_apply

/-- Substitution cipher bijection $f : \{A, B, C\} \simeq \{\alpha, \beta, \gamma\}$. -/
def annexCipher : Latin3 ≃ Greek3 where
  toFun | .A => .α | .B => .β | .C => .γ
  invFun | .α => .A | .β => .B | .γ => .C
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem annexCipher_apply (a : Latin3) :
    annexCipher a = match a with | .A => .α | .B => .β | .C => .γ := by
  rw [annexCipher]; cases a <;> rfl

@[simp] theorem annexCipher_symm_apply (b : Greek3) :
    annexCipher.symm b = match b with | .α => .A | .β => .B | .γ => .C := by
  rw [annexCipher]; cases b <;> rfl

theorem annexCipher_def : annexCipher =
    ⟨fun a ↦ match a with | .A => .α | .B => .β | .C => .γ,
     fun b ↦ match b with | .α => .A | .β => .B | .γ => .C,
     fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩ :=
  Equiv.ext annexCipher_apply

/-- Both `annexIsom1` and `annexIsom2` intertwine `annexLabel1` and `annexLabel2` via
`annexCipher`. -/
theorem annexCipher_label_eq (u : Fin 8) :
    annexCipher (annexLabel1 u) = annexLabel2 (annexIsom1 u) ∧
      annexCipher (annexLabel1 u) = annexLabel2 (annexIsom2 u) := by
  simp only [annexLabel1_apply, annexLabel2_apply, annexIsom1_apply, annexIsom2_apply,
    annexEquiv1_apply, annexEquiv2_apply, annexCipher_apply]
  fin_cases u <;> decide

/-- `annexIsom1` is a valid tree ciphering between `annexLabeledTree1` and `annexLabeledTree2`. -/
theorem isTreeCiphering_annexIsom1 :
    IsTreeCiphering annexLabeledTree1 annexLabeledTree2 annexIsom1 := by
  rw [isTreeCiphering_iff_label_eq_iff]; intro u v
  have hu := (annexCipher_label_eq u).1; have hv := (annexCipher_label_eq v).1
  exact ⟨fun h ↦ hu.symm.trans ((congrArg annexCipher h).trans hv),
    fun h ↦ annexCipher.injective (hu.trans (h.trans hv.symm))⟩

/-- `annexIsom2` is a valid tree ciphering between `annexLabeledTree1` and `annexLabeledTree2`. -/
theorem isTreeCiphering_annexIsom2 :
    IsTreeCiphering annexLabeledTree1 annexLabeledTree2 annexIsom2 := by
  rw [isTreeCiphering_iff_label_eq_iff]; intro u v
  have hu := (annexCipher_label_eq u).2; have hv := (annexCipher_label_eq v).2
  exact ⟨fun h ↦ hu.symm.trans ((congrArg annexCipher h).trans hv),
    fun h ↦ annexCipher.injective (hu.trans (h.trans hv.symm))⟩

/-- First bundled tree ciphering between `annexLabeledTree1` and `annexLabeledTree2`. -/
def annexCiphering1 : TreeCiphering annexLabeledTree1 annexLabeledTree2 :=
  ⟨annexIsom1, isTreeCiphering_annexIsom1⟩

@[simp] theorem annexCiphering1_apply (u : Fin 8) : annexCiphering1 u = annexIsom1 u := by
  rw [← TreeCiphering.toTreeIsom_apply, annexCiphering1]

theorem annexCiphering1_def : annexCiphering1 = ⟨annexIsom1, isTreeCiphering_annexIsom1⟩ :=
  TreeCiphering.ext annexCiphering1_apply

/-- Second bundled tree ciphering between `annexLabeledTree1` and `annexLabeledTree2`. -/
def annexCiphering2 : TreeCiphering annexLabeledTree1 annexLabeledTree2 :=
  ⟨annexIsom2, isTreeCiphering_annexIsom2⟩

@[simp] theorem annexCiphering2_apply (u : Fin 8) : annexCiphering2 u = annexIsom2 u := by
  rw [← TreeCiphering.toTreeIsom_apply, annexCiphering2]

theorem annexCiphering2_def : annexCiphering2 = ⟨annexIsom2, isTreeCiphering_annexIsom2⟩ :=
  TreeCiphering.ext annexCiphering2_apply

/-- The two 8-node labeled trees of Appendix B satisfy $T_1 \sim T_2$. -/
theorem cipherIso_annexLabeledTree : CipherIso annexLabeledTree1 annexLabeledTree2 :=
  (cipherIso_def _ _).mpr ⟨annexCiphering1⟩

/-- The trees `annexTree1` and `annexTree2` are topologically isomorphic ($T_1 \equiv T_2$). -/
theorem topoIso_annexTree1_annexTree2 : TopoIso annexTree1 annexTree2 :=
  (topoIso_def _ _).mpr ⟨annexIsom1⟩

/-- The tree `annexTree1` has $N_\equiv(T_1) = 8$ topological tree automorphisms. -/
theorem nbIsom_annexTree1 : annexTree1.nbIsom = 8 := by
  rw [nbIsom_eq_of_topoIso ((topoIso_def _ _).mpr ⟨annexTree1ToFig4Isom⟩), nbIsom_fig4Tree]

/-- The tree `annexTree2` has $N_\equiv(T_2) = 8$ topological tree automorphisms. -/
theorem nbIsom_annexTree2 : annexTree2.nbIsom = 8 := by
  rw [← nbIsom_eq_of_topoIso topoIso_annexTree1_annexTree2, nbIsom_annexTree1]

/-! ### 2. All Five Rows of Table 1 (`article.tex:960–1029`, Table 1 & Figure 10) -/

/-! #### Row 1 of Table 1: Initialisation ($N(\mathbb{B}, \mathbb{C}) = 8! = 40320$) -/

/-- Initial bag $B = (\{u_1, \dots, u_8\}, \{v_1, \dots, v_8\})$ of size `8`. -/
def annexInitBag : Bag (Fin 8) (Fin 8) :=
  ⟨Finset.univ, Finset.univ, Finset.univ_nonempty, rfl⟩

theorem annexInitBag_def : annexInitBag =
    ⟨Finset.univ, Finset.univ, Finset.univ_nonempty, rfl⟩ := by rw [annexInitBag]

@[simp] theorem annexInitBag_left : annexInitBag.left = Finset.univ := by rw [annexInitBag_def]
@[simp] theorem annexInitBag_right : annexInitBag.right = Finset.univ := by rw [annexInitBag_def]

/-- Initial bag list `[annexInitBag]` at the start of the execution trace. -/
def annexInitBags : List (Bag (Fin 8) (Fin 8)) := [annexInitBag]

theorem annexInitBags_def : annexInitBags = [annexInitBag] := by rw [annexInitBags]

/-- The initial bag `annexInitBag` has size `8`. -/
theorem annexInitBag_size : annexInitBag.size = 8 := by
  rw [Bag.size_def, annexInitBag_left]; decide

/-- Initial search-space cardinality: $N(\mathbb{B}, \mathbb{C}) = 8! = 40320$. -/
theorem searchSpaceCard_annexInitBags : searchSpaceCard annexInitBags [] = 40320 := by
  rw [searchSpaceCard_def, annexInitBags_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bag_searchCard_eq annexInitBag (by rw [annexInitBag_left])]
  decide

/-! #### Row 2 of Table 1: Depth Filter ($N(\mathbb{B}, \mathbb{C}) = 3! \times 4! = 144$) -/

private lemma annexTree1_nodeDepth_eq (u : Fin 8) :
    annexTree1.nodeDepth u = if u = 0 then 0 else if u.val ≤ 3 then 1 else 2 := by
  have h0 : annexTree1.nodeDepth 0 = 0 := by rw [← annexTree1_root, annexTree1.nodeDepth_root]
  have hch0 : annexTree1.children 0 = {1, 2, 3} := by
    rw [annexTree1_children]; simp only [annexParent1_apply]; decide
  have hch2 : annexTree1.children 2 = {4, 5} := by
    rw [annexTree1_children]; simp only [annexParent1_apply]; decide
  have hch3 : annexTree1.children 3 = {6, 7} := by
    rw [annexTree1_children]; simp only [annexParent1_apply]; decide
  have h123 : ∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), annexTree1.nodeDepth x = 1 := fun x hx ↦ by
    rw [annexTree1.nodeDepth_of_mem_children (u := 0) (hch0 ▸ hx), h0]
  have h245 : ∀ x ∈ ({4, 5} : Finset (Fin 8)), annexTree1.nodeDepth x = 2 := fun x hx ↦ by
    rw [annexTree1.nodeDepth_of_mem_children (u := 2) (hch2 ▸ hx), h123 2 (by decide)]
  have h367 : ∀ x ∈ ({6, 7} : Finset (Fin 8)), annexTree1.nodeDepth x = 2 := fun x hx ↦ by
    rw [annexTree1.nodeDepth_of_mem_children (u := 3) (hch3 ▸ hx), h123 3 (by decide)]
  fin_cases u <;> simp [h0, h123, h245, h367]

private lemma annexTree2_nodeDepth_eq (v : Fin 8) :
    annexTree2.nodeDepth v = if v = 0 then 0 else if v.val ≤ 3 then 1 else 2 := by
  have h0 : annexTree2.nodeDepth 0 = 0 := by rw [← annexTree2_root, annexTree2.nodeDepth_root]
  have hch0 : annexTree2.children 0 = {1, 2, 3} := by
    rw [annexTree2_children]; simp only [annexParent2_apply]; decide
  have hch1 : annexTree2.children 1 = {4, 5} := by
    rw [annexTree2_children]; simp only [annexParent2_apply]; decide
  have hch2 : annexTree2.children 2 = {6, 7} := by
    rw [annexTree2_children]; simp only [annexParent2_apply]; decide
  have h123 : ∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), annexTree2.nodeDepth x = 1 := fun x hx ↦ by
    rw [annexTree2.nodeDepth_of_mem_children (u := 0) (hch0 ▸ hx), h0]
  have h145 : ∀ x ∈ ({4, 5} : Finset (Fin 8)), annexTree2.nodeDepth x = 2 := fun x hx ↦ by
    rw [annexTree2.nodeDepth_of_mem_children (u := 1) (hch1 ▸ hx), h123 1 (by decide)]
  have h267 : ∀ x ∈ ({6, 7} : Finset (Fin 8)), annexTree2.nodeDepth x = 2 := fun x hx ↦ by
    rw [annexTree2.nodeDepth_of_mem_children (u := 2) (hch2 ▸ hx), h123 2 (by decide)]
  fin_cases v <;> simp [h0, h123, h145, h267]

/-- Explicit depth slices of `annexTree1` and `annexTree2` at depths `0`, `1`, and `2`. -/
theorem annex_depthSlice_eq :
    annexTree1.depthSlice 0 = {0} ∧ annexTree2.depthSlice 0 = {0} ∧
      annexTree1.depthSlice 1 = {1, 2, 3} ∧ annexTree2.depthSlice 1 = {1, 2, 3} ∧
      annexTree1.depthSlice 2 = {4, 5, 6, 7} ∧ annexTree2.depthSlice 2 = {4, 5, 6, 7} := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · ext u; rw [RootedTree.mem_depthSlice_iff, annexTree1_nodeDepth_eq]; fin_cases u <;> decide
  · ext u; rw [RootedTree.mem_depthSlice_iff, annexTree2_nodeDepth_eq]; fin_cases u <;> decide
  · ext u; rw [RootedTree.mem_depthSlice_iff, annexTree1_nodeDepth_eq]; fin_cases u <;> decide
  · ext u; rw [RootedTree.mem_depthSlice_iff, annexTree2_nodeDepth_eq]; fin_cases u <;> decide

/-- Depth-1 bag $B_1 = (\{u_2, u_3, u_4\}, \{v_2, v_3, v_4\}) = (\{1, 2, 3\}, \{1, 2, 3\})$. -/
def annexDepthBag1 : Bag (Fin 8) (Fin 8) := ⟨{1, 2, 3}, {1, 2, 3}, by decide, rfl⟩

theorem annexDepthBag1_def : annexDepthBag1 = ⟨{1, 2, 3}, {1, 2, 3}, by decide, rfl⟩ := by
  rw [annexDepthBag1]

@[simp] theorem annexDepthBag1_left : annexDepthBag1.left = {1, 2, 3} := by rw [annexDepthBag1_def]
@[simp] theorem annexDepthBag1_right : annexDepthBag1.right = {1, 2, 3} := by
  rw [annexDepthBag1_def]

/-- Depth-2 bag $B_2 = (\{u_5, u_6, u_7, u_8\}, \{v_5, v_6, v_7, v_8\}) =
(\{4, 5, 6, 7\}, \{4, 5, 6, 7\})$. -/
def annexDepthBag2 : Bag (Fin 8) (Fin 8) := ⟨{4, 5, 6, 7}, {4, 5, 6, 7}, by decide, rfl⟩

theorem annexDepthBag2_def : annexDepthBag2 = ⟨{4, 5, 6, 7}, {4, 5, 6, 7}, by decide, rfl⟩ := by
  rw [annexDepthBag2]

@[simp] theorem annexDepthBag2_left : annexDepthBag2.left = {4, 5, 6, 7} := by
  rw [annexDepthBag2_def]

@[simp] theorem annexDepthBag2_right : annexDepthBag2.right = {4, 5, 6, 7} := by
  rw [annexDepthBag2_def]

/-- Bag list `[annexDepthBag1, annexDepthBag2]` after the Depth filter and $u_1 \mapsto v_1$. -/
def annexDepthBags : List (Bag (Fin 8) (Fin 8)) := [annexDepthBag1, annexDepthBag2]

theorem annexDepthBags_def : annexDepthBags = [annexDepthBag1, annexDepthBag2] := by
  rw [annexDepthBags]

/-- The depth-1 bag `annexDepthBag1` has size `3`. -/
theorem annexDepthBag1_size : annexDepthBag1.size = 3 := by
  rw [Bag.size_def, annexDepthBag1_left]; decide

/-- The depth-2 bag `annexDepthBag2` has size `4`. -/
theorem annexDepthBag2_size : annexDepthBag2.size = 4 := by
  rw [Bag.size_def, annexDepthBag2_left]; decide

/-- Search-space cardinality after the Depth filter: $3! \times 4! = 144$. -/
theorem searchSpaceCard_annexDepthBags : searchSpaceCard annexDepthBags [] = 144 := by
  rw [searchSpaceCard_def, annexDepthBags_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bag_searchCard_eq annexDepthBag1 (by rw [annexDepthBag1_left]),
    bag_searchCard_eq annexDepthBag2 (by rw [annexDepthBag2_left])]
  decide

/-- The Depth filter reduces the search space by a factor of $40320 / 144 = 280$. -/
theorem annexInit_to_depth_reduction :
    searchSpaceCard annexInitBags [] / searchSpaceCard annexDepthBags [] = 280 ∧
      searchSpaceCard annexDepthBags [] * 280 = searchSpaceCard annexInitBags [] := by
  rw [searchSpaceCard_annexInitBags, searchSpaceCard_annexDepthBags]; decide

/-- `\textsc{SplitChildren}` check (`article.tex:967`) when mapping `(u_1, v_1)` (`(0, 0)`). -/
theorem annex_splitChildren_root :
    splitChildrenBags (annexTree1.children 0) (annexTree2.children 0) annexDepthBags =
      some annexDepthBags := by
  have h1 : annexTree1.children 0 = {1, 2, 3} := by
    rw [annexTree1_children]; simp only [annexParent1_apply]; decide
  have h2 : annexTree2.children 0 = {1, 2, 3} := by
    rw [annexTree2_children]; simp only [annexParent2_apply]; decide
  rw [h1, h2, annexDepthBags_def, splitChildrenBags_cons, splitChildrenBags_cons,
    splitChildrenBags_nil,
      splitChildrenBag_eq_self_of_subset _ _ annexDepthBag1 (by simp) (by simp),
    splitChildrenBag_eq_self_of_disjoint _ _ annexDepthBag2 (by decide) (by decide)]
  rfl

/-! #### Row 3 of Table 1: Parents and Children Signature Filter ($N = 144$, No Changes) -/

/-- Exact AHU canonical classes of all non-root nodes in `annexTree1` and `annexTree2`. -/
theorem annex_ahuClass_values :
    annexTree1.ahuClass 1 = .node [] ∧
      annexTree1.ahuClass 4 = .node [] ∧ annexTree1.ahuClass 5 = .node [] ∧
      annexTree1.ahuClass 6 = .node [] ∧ annexTree1.ahuClass 7 = .node [] ∧
      annexTree1.ahuClass 2 = .node [.node [], .node []] ∧
      annexTree1.ahuClass 3 = .node [.node [], .node []] ∧
      annexTree2.ahuClass 3 = .node [] ∧
      annexTree2.ahuClass 4 = .node [] ∧ annexTree2.ahuClass 5 = .node [] ∧
      annexTree2.ahuClass 6 = .node [] ∧ annexTree2.ahuClass 7 = .node [] ∧
      annexTree2.ahuClass 1 = .node [.node [], .node []] ∧
      annexTree2.ahuClass 2 = .node [.node [], .node []] := by
  have h1L : ∀ u ∈ ({1, 4, 5, 6, 7} : Finset (Fin 8)), annexTree1.ahuClass u = .node [] := by
    intro u hu; apply annexTree1.ahuClass_eq_node_nil_of_children_eq_empty
    rw [annexTree1_children]; simp only [annexParent1_apply]; fin_cases hu <;> decide
  have h2L : ∀ u ∈ ({3, 4, 5, 6, 7} : Finset (Fin 8)), annexTree2.ahuClass u = .node [] := by
    intro u hu; apply annexTree2.ahuClass_eq_node_nil_of_children_eq_empty
    rw [annexTree2_children]; simp only [annexParent2_apply]; fin_cases hu <;> decide
  exact ⟨h1L 1 (by decide), h1L 4 (by decide), h1L 5 (by decide), h1L 6 (by decide),
    h1L 7 (by decide),
    annexTree1.ahuClass_eq_node_two_leaves (by decide)
      (by rw [annexTree1_children]; simp only [annexParent1_apply]; decide)
      (h1L 4 (by decide)) (h1L 5 (by decide)),
    annexTree1.ahuClass_eq_node_two_leaves (by decide)
      (by rw [annexTree1_children]; simp only [annexParent1_apply]; decide)
      (h1L 6 (by decide)) (h1L 7 (by decide)),
    h2L 3 (by decide), h2L 4 (by decide), h2L 5 (by decide), h2L 6 (by decide), h2L 7 (by decide),
    annexTree2.ahuClass_eq_node_two_leaves (by decide)
      (by rw [annexTree2_children]; simp only [annexParent2_apply]; decide)
      (h2L 4 (by decide)) (h2L 5 (by decide)),
    annexTree2.ahuClass_eq_node_two_leaves (by decide)
      (by rw [annexTree2_children]; simp only [annexParent2_apply]; decide)
      (h2L 6 (by decide)) (h2L 7 (by decide))⟩

/-- All parents of depth-2 nodes share children signature `{.node [], .node []}`. -/
theorem annex_parent_childrenSig_eq :
    annexTree1.childrenSig 2 = {.node [], .node []} ∧
      annexTree1.childrenSig 3 = {.node [], .node []} ∧
      annexTree2.childrenSig 1 = {.node [], .node []} ∧
      annexTree2.childrenSig 2 = {.node [], .node []} := by
  obtain ⟨_, h14, h15, h16, h17, _, _, _, h24, h25, h26, h27, _, _⟩ := annex_ahuClass_values
  exact ⟨annexTree1.childrenSig_pair_of_ahuClass (by decide)
      (by rw [annexTree1_children]; simp only [annexParent1_apply]; decide) h14 h15,
    annexTree1.childrenSig_pair_of_ahuClass (by decide)
      (by rw [annexTree1_children]; simp only [annexParent1_apply]; decide) h16 h17,
    annexTree2.childrenSig_pair_of_ahuClass (by decide)
      (by rw [annexTree2_children]; simp only [annexParent2_apply]; decide) h24 h25,
    annexTree2.childrenSig_pair_of_ahuClass (by decide)
      (by rw [annexTree2_children]; simp only [annexParent2_apply]; decide) h26 h27⟩

/-- The parent-children signature slice of $B_2$ rebuilds $B_2$ identically on both trees. -/
theorem annex_parentChildrenSigSlice_bag2_eq :
    parentChildrenSigSlice annexTree1 annexDepthBag2.left {.node [], .node []} =
        annexDepthBag2.left ∧
      parentChildrenSigSlice annexTree2 annexDepthBag2.right {.node [], .node []} =
        annexDepthBag2.right := by
  obtain ⟨hs12, hs13, hs21, hs22⟩ := annex_parent_childrenSig_eq
  constructor
  · ext u; rw [mem_parentChildrenSigSlice_iff, and_iff_left_iff_imp]; intro hu
    fin_cases u <;> simp_all [annexDepthBag2, annexParent1]
  · ext v; rw [mem_parentChildrenSigSlice_iff, and_iff_left_iff_imp]; intro hv
    fin_cases v <;> simp_all [annexDepthBag2, annexParent2]

/-! #### Row 4 of Table 1: Equivalence Class Filter ($N(\mathbb{B}, \mathbb{C}) = 48$) -/

/-- Exact AHU equivalence-class slices of $B_1$ and $B_2$. -/
theorem annex_ahuClassSlice_eq :
    ahuClassSlice annexTree1 annexDepthBag2.left (.node []) = {4, 5, 6, 7} ∧
      ahuClassSlice annexTree2 annexDepthBag2.right (.node []) = {4, 5, 6, 7} ∧
      ahuClassSlice annexTree1 annexDepthBag1.left (.node []) = {1} ∧
      ahuClassSlice annexTree2 annexDepthBag1.right (.node []) = {3} ∧
      ahuClassSlice annexTree1 annexDepthBag1.left (.node [.node [], .node []]) = {2, 3} ∧
      ahuClassSlice annexTree2 annexDepthBag1.right (.node [.node [], .node []]) = {1, 2} := by
  obtain ⟨h11, h14, h15, h16, h17, h12, h13, h23, h24, h25, h26, h27, h21, h22⟩ :=
    annex_ahuClass_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext u; rw [mem_ahuClassSlice_iff]
    fin_cases u <;> simp [annexDepthBag1, annexDepthBag2,
      h11, h14, h15, h16, h17, h12, h13, h23, h24, h25, h26, h27, h21, h22]

/-- Depth-1 internal AHU equivalence-class bag
$B_{\mathrm{red}} = (\{u_3, u_4\}, \{v_2, v_3\}) = (\{2, 3\}, \{1, 2\})$. -/
def annexEquivBagRed : Bag (Fin 8) (Fin 8) := ⟨{2, 3}, {1, 2}, by decide, rfl⟩

theorem annexEquivBagRed_def : annexEquivBagRed = ⟨{2, 3}, {1, 2}, by decide, rfl⟩ := by
  rw [annexEquivBagRed]

@[simp] theorem annexEquivBagRed_left : annexEquivBagRed.left = {2, 3} := by
  rw [annexEquivBagRed_def]

@[simp] theorem annexEquivBagRed_right : annexEquivBagRed.right = {1, 2} := by
  rw [annexEquivBagRed_def]

/-- Bag list `[annexEquivBagRed, annexDepthBag2]` after Equivalence-Class filter and
$u_2 \mapsto v_4$. -/
def annexEquivBags : List (Bag (Fin 8) (Fin 8)) := [annexEquivBagRed, annexDepthBag2]

theorem annexEquivBags_def : annexEquivBags = [annexEquivBagRed, annexDepthBag2] := by
  rw [annexEquivBags]

/-- The internal equivalence-class bag `annexEquivBagRed` has size `2`. -/
theorem annexEquivBagRed_size : annexEquivBagRed.size = 2 := by
  rw [Bag.size_def, annexEquivBagRed_left]; decide

/-- Search-space cardinality after the Equivalence-Class filter: $2! \times 4! = 48$. -/
theorem searchSpaceCard_annexEquivBags : searchSpaceCard annexEquivBags [] = 48 := by
  rw [searchSpaceCard_def, annexEquivBags_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bag_searchCard_eq annexEquivBagRed (by rw [annexEquivBagRed_left]),
    bag_searchCard_eq annexDepthBag2 (by rw [annexDepthBag2_left])]
  decide

/-- The Equivalence-Class filter reduces the search space by a factor of $144 / 48 = 3$. -/
theorem annexDepth_to_equiv_reduction :
    searchSpaceCard annexDepthBags [] / searchSpaceCard annexEquivBags [] = 3 ∧
      searchSpaceCard annexEquivBags [] * 3 = searchSpaceCard annexDepthBags [] := by
  rw [searchSpaceCard_annexDepthBags, searchSpaceCard_annexEquivBags]; decide

/-- `\textsc{SplitChildren}` check (`article.tex:977`) when mapping leaf pair `(u_2, v_4)`
(`(1, 3)`). -/
theorem annex_splitChildren_leaf13 :
    splitChildrenBags (annexTree1.children 1) (annexTree2.children 3) annexEquivBags =
      some annexEquivBags := by
  have h1 : annexTree1.children 1 = ∅ := by
    rw [annexTree1_children]; simp only [annexParent1_apply]; decide
  have h2 : annexTree2.children 3 = ∅ := by
    rw [annexTree2_children]; simp only [annexParent2_apply]; decide
  rw [h1, h2, annexEquivBags_def, splitChildrenBags_cons, splitChildrenBags_cons,
    splitChildrenBags_nil, splitChildrenBag_eq_self_of_disjoint _ _ annexEquivBagRed (by simp)
      (by simp), splitChildrenBag_eq_self_of_disjoint _ _ annexDepthBag2 (by simp) (by simp)]
  rfl

/-! #### Row 5 of Table 1 & Figure 10: Labels Filter ($N(\mathbb{B}, \mathbb{C}) = 2! = 2$) -/

/-- Exact label slices of $B_{\mathrm{red}}$ and $B_2$ in the Labels filter. -/
theorem annex_labelSlice_eq :
    labelSlice annexLabel1 annexEquivBagRed.left .A = {2, 3} ∧
      labelSlice annexLabel2 annexEquivBagRed.right .α = {1, 2} ∧
      labelSlice annexLabel1 annexDepthBag2.left .A = {6} ∧
      labelSlice annexLabel1 annexDepthBag2.left .B = {7} ∧
      labelSlice annexLabel1 annexDepthBag2.left .C = {4, 5} ∧
      labelSlice annexLabel2 annexDepthBag2.right .α = {4} ∧
      labelSlice annexLabel2 annexDepthBag2.right .β = {5} ∧
      labelSlice annexLabel2 annexDepthBag2.right .γ = {6, 7} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext u; rw [mem_labelSlice_iff]
    simp only [annexEquivBagRed_left, annexEquivBagRed_right, annexDepthBag2_left,
      annexDepthBag2_right, annexLabel1_apply, annexLabel2_apply]
    fin_cases u <;> decide

/-- Final bag $B_\gamma = (\{u_5, u_6\}, \{v_7, v_8\}) = (\{4, 5\}, \{6, 7\})$ of size `2`. -/
def annexFinalBag : Bag (Fin 8) (Fin 8) := ⟨{4, 5}, {6, 7}, by decide, rfl⟩

theorem annexFinalBag_def : annexFinalBag = ⟨{4, 5}, {6, 7}, by decide, rfl⟩ := by
  rw [annexFinalBag]

@[simp] theorem annexFinalBag_left : annexFinalBag.left = {4, 5} := by rw [annexFinalBag_def]
@[simp] theorem annexFinalBag_right : annexFinalBag.right = {6, 7} := by rw [annexFinalBag_def]

/-- Final bag list `[annexFinalBag]` at the end of the execution trace. -/
def annexFinalBags : List (Bag (Fin 8) (Fin 8)) := [annexFinalBag]

theorem annexFinalBags_def : annexFinalBags = [annexFinalBag] := by rw [annexFinalBags]

/-- The final remaining bag `annexFinalBag` has size `2`. -/
theorem annexFinalBag_size : annexFinalBag.size = 2 := by
  rw [Bag.size_def, annexFinalBag_left]; decide

/-- Final search-space cardinality: $N(\mathbb{B}, \mathbb{C}) = 2! = 2$. -/
theorem searchSpaceCard_annexFinalBags : searchSpaceCard annexFinalBags [] = 2 := by
  rw [searchSpaceCard_def, annexFinalBags_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    bag_searchCard_eq annexFinalBag (by rw [annexFinalBag_left])]
  decide

/-- The Labels filter reduces the search space by $48 / 2 = 24$, and overall from $40320$ to $2$
(a factor of $20160$). -/
theorem annexEquiv_to_final_reduction :
    searchSpaceCard annexEquivBags [] / searchSpaceCard annexFinalBags [] = 24 ∧
      searchSpaceCard annexFinalBags [] * 24 = searchSpaceCard annexEquivBags [] ∧
      searchSpaceCard annexInitBags [] / searchSpaceCard annexFinalBags [] = 20160 := by
  rw [searchSpaceCard_annexEquivBags, searchSpaceCard_annexFinalBags, searchSpaceCard_annexInitBags]
  decide

/-- Rational search-space ratio $N(\mathbb{B}, \mathbb{C}) / N_\equiv(T_1) = 2 / 8 < 1$. -/
theorem searchSpaceRatio_annexFinalBags_lt_one :
    (searchSpaceCard annexFinalBags ([] : List (Collection (Fin 8) (Fin 8))) : ℚ) /
      (annexTree1.nbIsom : ℚ) < 1 := by
  rw [searchSpaceRatio_lt_one_iff _ _ annexTree1.nbIsom_pos, nbIsom_annexTree1,
    searchSpaceCard_annexFinalBags]
  decide

/-- Final partial node bijection $\varphi$ on `{0, 1, 2, 3, 6, 7}`
(`0↦0, 1↦3, 2↦2, 3↦1, 6↦4, 7↦5`). -/
def annexFinalNodePartialBij : PartialBij (Fin 8) (Fin 8) :=
  PartialBij.ofEquiv {0, 1, 2, 3, 6, 7} annexEquiv1

theorem annexFinalNodePartialBij_def :
    annexFinalNodePartialBij = PartialBij.ofEquiv {0, 1, 2, 3, 6, 7} annexEquiv1 := by
  rw [annexFinalNodePartialBij]

@[simp] theorem annexFinalNodePartialBij_dom :
    annexFinalNodePartialBij.dom = {0, 1, 2, 3, 6, 7} := by
  rw [annexFinalNodePartialBij_def, PartialBij.ofEquiv_dom]

@[simp] theorem annexFinalNodePartialBij_apply (u : Fin 8)
    (hu : u ∈ annexFinalNodePartialBij.dom) :
    annexFinalNodePartialBij.apply u hu = annexEquiv1 u := by
  have h : ∀ (ψ : PartialBij (Fin 8) (Fin 8))
      (hψ : ψ = PartialBij.ofEquiv {0, 1, 2, 3, 6, 7} annexEquiv1) (hmem : u ∈ ψ.dom),
      ψ.apply u hmem = annexEquiv1 u := by
    rintro _ rfl hmem; exact PartialBij.ofEquiv_apply {0, 1, 2, 3, 6, 7} annexEquiv1 hmem
  exact h annexFinalNodePartialBij annexFinalNodePartialBij_def hu

/-- Final partial label bijection $f$ on `{A, B, C}` ($A \mapsto \alpha, B \mapsto \beta,
C \mapsto \gamma$). -/
def annexFinalLabelPartialBij : PartialBij Latin3 Greek3 :=
  PartialBij.ofEquiv {.A, .B, .C} annexCipher

theorem annexFinalLabelPartialBij_def :
    annexFinalLabelPartialBij = PartialBij.ofEquiv {.A, .B, .C} annexCipher := by
  rw [annexFinalLabelPartialBij]

@[simp] theorem annexFinalLabelPartialBij_dom :
    annexFinalLabelPartialBij.dom = {.A, .B, .C} := by
  rw [annexFinalLabelPartialBij_def, PartialBij.ofEquiv_dom]

@[simp] theorem annexFinalLabelPartialBij_apply (a : Latin3)
    (ha : a ∈ annexFinalLabelPartialBij.dom) :
    annexFinalLabelPartialBij.apply a ha = annexCipher a := by
  have h : ∀ (ψ : PartialBij Latin3 Greek3)
      (hψ : ψ = PartialBij.ofEquiv {.A, .B, .C} annexCipher) (hmem : a ∈ ψ.dom),
      ψ.apply a hmem = annexCipher a := by
    rintro _ rfl hmem; exact PartialBij.ofEquiv_apply {.A, .B, .C} annexCipher hmem
  exact h annexFinalLabelPartialBij annexFinalLabelPartialBij_def ha

/-- Consistency of `annexFinalNodePartialBij`, `annexFinalLabelPartialBij`, and `annexFinalBag`
with both `annexIsom1` and `annexIsom2`, with `2` unmapped nodes remaining. -/
theorem annexFinalState_consistent :
    annexFinalNodePartialBij.ExtendsBy annexIsom1 ∧
      annexFinalNodePartialBij.ExtendsBy annexIsom2 ∧
      annexFinalLabelPartialBij.ExtendsBy annexCipher ∧
      annexFinalBag.ConsistentWith annexIsom1 ∧
      annexFinalBag.ConsistentWith annexIsom2 ∧
      unmappedNodes annexFinalNodePartialBij = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PartialBij.extendsBy_def]; intro u hu
    rw [annexFinalNodePartialBij_apply u hu, annexIsom1_apply]
  · rw [PartialBij.extendsBy_def]; intro u hu
    rw [annexFinalNodePartialBij_apply u hu, annexFinalNodePartialBij_dom] at *
    fin_cases hu <;> decide
  · rw [PartialBij.extendsBy_def]; intro a ha; exact annexFinalLabelPartialBij_apply a ha
  · rw [Bag.consistentWith_def]; intro u hu
    rw [annexFinalBag_left] at hu; rw [annexFinalBag_right]; fin_cases hu <;> decide
  · rw [Bag.consistentWith_def]; intro u hu
    rw [annexFinalBag_left] at hu; rw [annexFinalBag_right]; fin_cases hu <;> decide
  · rw [unmappedNodes_def, annexFinalNodePartialBij_dom]; decide

/-! ### 3. Appendix B Trace Note (`article.tex:994`, `arXiv:2105.05685v1`) -/

/-- Reduced bag $(\{u_3\}, \{v_3\}) = (\{2\}, \{2\})$ obtained after deleting $(u_4, v_2) = (3, 1)$
from $B_C = (\{u_3, u_4\}, \{v_2, v_3\}) = (\{2, 3\}, \{1, 2\})$ during
`\textsc{MapNodes}(u_8, v_6)` (`article.tex:994`). -/
def annexReducedRedBag : Bag (Fin 8) (Fin 8) := ⟨{2}, {2}, Finset.singleton_nonempty 2, rfl⟩

theorem annexReducedRedBag_def :
    annexReducedRedBag = ⟨{2}, {2}, Finset.singleton_nonempty 2, rfl⟩ := by rw [annexReducedRedBag]

@[simp] theorem annexReducedRedBag_left : annexReducedRedBag.left = {2} := by
  rw [annexReducedRedBag_def]

@[simp] theorem annexReducedRedBag_right : annexReducedRedBag.right = {2} := by
  rw [annexReducedRedBag_def]

private lemma deletePairInBags_annexEquivBagRed_eq :
    ∀ {bs' : List (Bag (Fin 8) (Fin 8))},
      deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] = some (true, bs') →
      bs' = [annexReducedRedBag] := by
  intro bs' hres
  obtain ⟨_, hpwL, _, _, hunL, hunR⟩ :=
    deletePairInBags_inv hres (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
  have hunL' : (bs'.map Bag.left).toFinset.biUnion id = ({2} : Finset (Fin 8)) := by
    rw [hunL]; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, annexEquivBagRed_left]; decide
  have hunR' : (bs'.map Bag.right).toFinset.biUnion id = ({2} : Finset (Fin 8)) := by
    rw [hunR]; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, annexEquivBagRed_right]; decide
  have hBleft : ∀ B' ∈ bs', B'.left = ({2} : Finset (Fin 8)) := fun B' hB' ↦ by
    have hsub : B'.left ⊆ ({2} : Finset (Fin 8)) := fun x hx ↦ by
      rw [← hunL', Finset.mem_biUnion]
      exact ⟨B'.left, List.mem_toFinset.mpr (List.mem_map.mpr ⟨B', hB', rfl⟩), hx⟩
    obtain ⟨x, hx⟩ := B'.nonempty_left
    exact Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hx) ▸ hx))
  rcases bs' with _ | ⟨B₁, rest⟩
  · simp at hunL'
  · rcases rest with _ | ⟨B₂, tail⟩
    · have h1L : B₁.left = ({2} : Finset (Fin 8)) := hBleft B₁ List.mem_cons_self
      have h1R : B₁.right = ({2} : Finset (Fin 8)) := by
        simpa [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.biUnion_singleton, id_eq] using hunR'
      exact congrArg (· :: []) (Bag.ext h1L h1R)
    · have hdisj : Disjoint B₁.left B₂.left :=
        (List.pairwise_cons.mp hpwL).1 B₂ List.mem_cons_self
      rw [hBleft B₁ List.mem_cons_self,
        hBleft B₂ (List.mem_cons_of_mem B₁ List.mem_cons_self)] at hdisj
      exact False.elim (Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 2)
        (Finset.mem_singleton_self 2))

/-- Exact reduction of $B_C = (\{2, 3\}, \{1, 2\})$ under `deletePairInBags` (`DeletePair.lean`)
when deleting $(u_4, v_2) = (3, 1)$: $B_C$ shrinks to `annexReducedRedBag = ({2}, {2})`. -/
theorem annex_mapNodes_parent_bag_reduction :
    deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] =
      some (true, [annexReducedRedBag]) := by
  have hcons : ∀ B ∈ ([annexEquivBagRed] : List (Bag (Fin 8) (Fin 8))),
      B.ConsistentWith annexIsom1 := by
    intro B hB; rw [List.mem_singleton.mp hB, Bag.consistentWith_def]; intro u hu
    rw [annexEquivBagRed_left] at hu; rw [annexEquivBagRed_right, annexIsom1_apply]
    fin_cases hu <;> decide
  have hne : deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] ≠ none :=
    deletePairInBags_ne_none_of_consistent hcons (by simp)
  cases hres : deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] with
  | none => exact absurd hres hne
  | some p =>
    rcases p with ⟨found, bs'⟩
    cases found with
    | false =>
      have hnot := ((deletePairInBags_eq_some_false_iff (3 : Fin 8) (1 : Fin 8)).mp hres).2
        annexEquivBagRed List.mem_cons_self
      rw [annexEquivBagRed_left] at hnot
      exact absurd (by decide : (3 : Fin 8) ∈ ({2, 3} : Finset (Fin 8))) hnot
    | true => rw [deletePairInBags_annexEquivBagRed_eq hres]

/-- **Appendix B Trace Note (`article.tex:994`, `arXiv:2105.05685v1`)**:
Deleting `(3, 1)` from $B_C = (\{2, 3\}, \{1, 2\})$ during `\textsc{MapNodes}(7, 5)` shrinks $B_C$
to `annexReducedRedBag = ({2}, {2})` (`u_3 ↦ v_3`), NOT `(u_3, v_2)` as claimed at
`article.tex:994`; mapping `u_3 ↦ v_2` as well as `u_4 ↦ v_2` would violate injectivity. -/
theorem erratum_L994_trace_contradiction :
    (deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] =
        some (true, [annexReducedRedBag])) ∧
      annexReducedRedBag.left = {2} ∧
      annexReducedRedBag.right = {2} ∧
      (∀ bs', deletePairInBags (3 : Fin 8) (1 : Fin 8) [annexEquivBagRed] =
          some (true, bs') →
        bs' = [annexReducedRedBag] ∧
          ∀ B' ∈ bs', B'.left = {2} ∧ B'.right = {2} ∧ (1 : Fin 8) ∉ B'.right) ∧
      (∀ φ : TreeIsom annexTree1 annexTree2, φ 3 = 1 → φ 2 ≠ 1) ∧
      annexIsom1 2 = 2 ∧
      annexIsom2 2 = 2 := by
  refine ⟨annex_mapNodes_parent_bag_reduction, annexReducedRedBag_left, annexReducedRedBag_right,
    fun bs' hbs' ↦ ?_, fun φ h31 h21 ↦ ?_, by simp, by simp⟩
  · obtain rfl := deletePairInBags_annexEquivBagRed_eq hbs'
    refine ⟨rfl, fun B' hB' ↦ ?_⟩
    rw [List.mem_singleton.mp hB', annexReducedRedBag_left, annexReducedRedBag_right]
    exact ⟨rfl, rfl, by decide⟩
  · exact absurd (φ.toEquiv.injective (h21.trans h31.symm)) (by decide)

end Papers.arxiv_2105_05685
