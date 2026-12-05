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

public import Papers.arxiv_2105_05685.Algorithm
public import Papers.arxiv_2105_05685.AppendixB
import Mathlib.Tactic

/-!
# Appendix B Intermediate States and Step Helpers

Defines the canonical intermediate and final operational algorithm states, remainder collections,
base-10 log-ratio bounds, and reusable operational step lemmas (`deletePairInBags`, `mapNodes`,
`applyRule1Loop`) for the Appendix B 8-node benchmark trees of Ingels–Azaïs (`arXiv:2105.05685v1`),
under standard Lean axioms.

## Main declarations

- Base-10 log-ratio bounds: `logRatio_annexInitBags_pos`, `logRatio_annexFinalBags_lt_zero`
- Canonical intermediate and final objects: `annexInitState`, `annexAfterDepthNodePartialBij`,
  `annexAfterDepthLabelPartialBij`, `annexEquivLeafBag`, `annexAfterEquivNodePartialBij`,
  `annexAfterEquivLabelPartialBij`, `annexLabelLeafBag64`, `annexLabelLeafBag75`,
  `annexRedCollection`, `annexLeafCollection`, `annexFinalState`
- Characterization and evaluation helpers: `annexInitBag_eq`, `annexLabel1_vals`,
  `annexLabel2_vals`, `annex_ciphering_char`, `annexNodeBij_eq_of_dom`,
  `annexLabelBij_eq_of_dom`, `annexNodeDepth_values`, `annexNodeDepth_filter1`,
  `annexNodeDepth_filter2`, `annexTree1_children_val`, `annexTree2_children_val`,
  `annexChildrenSig_root_eq`, `ahuClass_root_eq`
- Operational bag-deletion and `mapNodes` / Rule-1 step lemmas: `perm_two_cases`,
  `deletePairInBags_singleton_perm`, `deletePairInBags_shrink_perm`,
  `mapExtend_split_nil_step`, `mapNodes_singleton_step`, `mapNodes_31_step`,
  `mapNodes_rec31_step`, `applyRule1Loop_one_singleton_step`

## Source correspondence

- Appendix B (`annex:example`, Figures 9–10, Table 1, `article.tex:899–1129`) of Ingels–Azaïs
  (`arXiv:2105.05685v1`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2105_05685

public section

/-! ### 1. Base-10 Log-Ratio Bounds on Appendix B Initial and Final States -/

/-- Initial base-10 log-ratio on `annexTree1`: $\log_{10}(40320 / 8) > 0$. -/
theorem logRatio_annexInitBags_pos : 0 < logRatio annexTree1 annexInitBags [] := by
  rw [logRatio_pos_iff, nbIsom_annexTree1, searchSpaceCard_annexInitBags]; decide

/-- Final base-10 log-ratio on `annexTree1`: $\log_{10}(2 / 8) < 0$. -/
theorem logRatio_annexFinalBags_lt_zero : logRatio annexTree1 annexFinalBags [] < 0 := by
  rw [logRatio_lt_zero_iff, nbIsom_annexTree1, searchSpaceCard_annexFinalBags]; decide

/-! ### 2. Canonical Appendix B Intermediate and Final State Components -/

private lemma partialBij_ofEquiv_apply_of_eq {E F : Type*} [DecidableEq E]
    {S : Finset E} {e : E ≃ F} {ψ : PartialBij E F} (hψ : ψ = PartialBij.ofEquiv S e)
    {x : E} (hx : x ∈ ψ.dom) : ψ.apply x hx = e x := by
  subst hψ; exact PartialBij.ofEquiv_apply S e hx

/-- Initial algorithm state for the Appendix B 8-node benchmark trees. -/
abbrev annexInitState : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
  initAlgoState (α₁ := Latin3) (α₂ := Greek3) (V₁ := Fin 8) (V₂ := Fin 8) rfl

/-- Partial node bijection after the Depth filter and Deduction Rule 1 (`{0 ↦ 0}`). -/
def annexAfterDepthNodePartialBij : PartialBij (Fin 8) (Fin 8) :=
  PartialBij.ofEquiv {0} annexEquiv1

theorem annexAfterDepthNodePartialBij_def :
    annexAfterDepthNodePartialBij = PartialBij.ofEquiv {0} annexEquiv1 := by
  rw [annexAfterDepthNodePartialBij]
@[simp] theorem annexAfterDepthNodePartialBij_dom : annexAfterDepthNodePartialBij.dom = {0} := by
  rw [annexAfterDepthNodePartialBij_def, PartialBij.ofEquiv_dom]
@[simp] theorem annexAfterDepthNodePartialBij_apply (u : Fin 8)
    (hu : u ∈ annexAfterDepthNodePartialBij.dom) :
    annexAfterDepthNodePartialBij.apply u hu = annexEquiv1 u :=
  partialBij_ofEquiv_apply_of_eq annexAfterDepthNodePartialBij_def hu

/-- Partial label bijection after the Depth filter and Deduction Rule 1 (`{.B ↦ .β}`). -/
def annexAfterDepthLabelPartialBij : PartialBij Latin3 Greek3 :=
  PartialBij.ofEquiv {.B} annexCipher

theorem annexAfterDepthLabelPartialBij_def :
    annexAfterDepthLabelPartialBij = PartialBij.ofEquiv {.B} annexCipher := by
  rw [annexAfterDepthLabelPartialBij]
@[simp] theorem annexAfterDepthLabelPartialBij_dom :
    annexAfterDepthLabelPartialBij.dom = {.B} := by
  rw [annexAfterDepthLabelPartialBij_def, PartialBij.ofEquiv_dom]
@[simp] theorem annexAfterDepthLabelPartialBij_apply (a : Latin3)
    (ha : a ∈ annexAfterDepthLabelPartialBij.dom) :
    annexAfterDepthLabelPartialBij.apply a ha = annexCipher a :=
  partialBij_ofEquiv_apply_of_eq annexAfterDepthLabelPartialBij_def ha

/-- Leaf singleton bag $B_{\mathrm{green}} = (\{u_2\}, \{v_4\}) = (\{1\}, \{3\})$ created by the
AHU equivalence-class filter. -/
def annexEquivLeafBag : Bag (Fin 8) (Fin 8) := ⟨{1}, {3}, Finset.singleton_nonempty 1, rfl⟩

theorem annexEquivLeafBag_def :
    annexEquivLeafBag = ⟨{1}, {3}, Finset.singleton_nonempty 1, rfl⟩ := by rw [annexEquivLeafBag]
@[simp] theorem annexEquivLeafBag_left : annexEquivLeafBag.left = {1} := by
  rw [annexEquivLeafBag_def]
@[simp] theorem annexEquivLeafBag_right : annexEquivLeafBag.right = {3} := by
  rw [annexEquivLeafBag_def]

/-- Partial node bijection after the AHU filter and Deduction Rule 1 (`{0 ↦ 0, 1 ↦ 3}`). -/
def annexAfterEquivNodePartialBij : PartialBij (Fin 8) (Fin 8) :=
  PartialBij.ofEquiv {0, 1} annexEquiv1

theorem annexAfterEquivNodePartialBij_def :
    annexAfterEquivNodePartialBij = PartialBij.ofEquiv {0, 1} annexEquiv1 := by
  rw [annexAfterEquivNodePartialBij]
@[simp] theorem annexAfterEquivNodePartialBij_dom :
    annexAfterEquivNodePartialBij.dom = {0, 1} := by
  rw [annexAfterEquivNodePartialBij_def, PartialBij.ofEquiv_dom]
@[simp] theorem annexAfterEquivNodePartialBij_apply (u : Fin 8)
    (hu : u ∈ annexAfterEquivNodePartialBij.dom) :
    annexAfterEquivNodePartialBij.apply u hu = annexEquiv1 u :=
  partialBij_ofEquiv_apply_of_eq annexAfterEquivNodePartialBij_def hu

/-- Partial label bijection after the AHU filter and Deduction Rule 1 (`{.B ↦ .β, .C ↦ .γ}`). -/
def annexAfterEquivLabelPartialBij : PartialBij Latin3 Greek3 :=
  PartialBij.ofEquiv {.B, .C} annexCipher

theorem annexAfterEquivLabelPartialBij_def :
    annexAfterEquivLabelPartialBij = PartialBij.ofEquiv {.B, .C} annexCipher := by
  rw [annexAfterEquivLabelPartialBij]
@[simp] theorem annexAfterEquivLabelPartialBij_dom :
    annexAfterEquivLabelPartialBij.dom = {.B, .C} := by
  rw [annexAfterEquivLabelPartialBij_def, PartialBij.ofEquiv_dom]
@[simp] theorem annexAfterEquivLabelPartialBij_apply (a : Latin3)
    (ha : a ∈ annexAfterEquivLabelPartialBij.dom) :
    annexAfterEquivLabelPartialBij.apply a ha = annexCipher a :=
  partialBij_ofEquiv_apply_of_eq annexAfterEquivLabelPartialBij_def ha

/-- Singleton bag $B_{C'} = (\{u_7\}, \{v_5\}) = (\{6\}, \{4\})$. -/
def annexLabelLeafBag64 : Bag (Fin 8) (Fin 8) := ⟨{6}, {4}, Finset.singleton_nonempty 6, rfl⟩

theorem annexLabelLeafBag64_def :
    annexLabelLeafBag64 = ⟨{6}, {4}, Finset.singleton_nonempty 6, rfl⟩ := by
  rw [annexLabelLeafBag64]
@[simp] theorem annexLabelLeafBag64_left : annexLabelLeafBag64.left = {6} := by
  rw [annexLabelLeafBag64_def]
@[simp] theorem annexLabelLeafBag64_right : annexLabelLeafBag64.right = {4} := by
  rw [annexLabelLeafBag64_def]

/-- Singleton bag $B_\beta = (\{u_8\}, \{v_6\}) = (\{7\}, \{5\})$. -/
def annexLabelLeafBag75 : Bag (Fin 8) (Fin 8) := ⟨{7}, {5}, Finset.singleton_nonempty 7, rfl⟩

theorem annexLabelLeafBag75_def :
    annexLabelLeafBag75 = ⟨{7}, {5}, Finset.singleton_nonempty 7, rfl⟩ := by
  rw [annexLabelLeafBag75]
@[simp] theorem annexLabelLeafBag75_left : annexLabelLeafBag75.left = {7} := by
  rw [annexLabelLeafBag75_def]
@[simp] theorem annexLabelLeafBag75_right : annexLabelLeafBag75.right = {5} := by
  rw [annexLabelLeafBag75_def]

/-- Remainder collection $C$ (`support = {2}`, `2 ↦ ({2, 3}, {1, 2})`) emitted by the Labels
filter on $B_{\mathrm{red}}$. -/
def annexRedCollection : Collection (Fin 8) (Fin 8) where
  support := {2}
  level k :=
    if hk : k = 2 then
      hk ▸ { left := {{2, 3}}, right := {{1, 2}}, card_eq := by simp
             card_left_mem := fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; decide
             card_right_mem := fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; decide }
    else CollectionLevel.empty k
  count_eq_zero_of_notMem k hk := by simp [show k ≠ 2 by simpa using hk]

@[simp] theorem annexRedCollection_support : annexRedCollection.support = {2} := by
  rw [annexRedCollection]
@[simp] theorem annexRedCollection_level_two_left : (annexRedCollection.level 2).left =
  {{2, 3}} := by
  rw [annexRedCollection]; simp
@[simp] theorem annexRedCollection_level_two_right :
    (annexRedCollection.level 2).right = {{1, 2}} := by rw [annexRedCollection]; simp
@[simp] theorem annexRedCollection_level_of_ne {n : ℕ} (hn : n ≠ 2) :
    annexRedCollection.level n = CollectionLevel.empty n := by
  rw [annexRedCollection]; simp [hn]
@[simp] theorem annexRedCollection_count_two : annexRedCollection.count 2 = 1 := by
  rw [Collection.count_def, CollectionLevel.count_def, annexRedCollection_level_two_left]; simp
@[simp] theorem annexRedCollection_searchCard : annexRedCollection.searchCard = 2 := by
  rw [Collection.searchCard_def, annexRedCollection_support, Finset.prod_singleton,
    annexRedCollection_count_two]; decide

/-- Remainder collection $C'$ (`support = {1}`, `1 ↦ ({6}, {4})`) emitted by the Labels filter
on $B_2$. -/
def annexLeafCollection : Collection (Fin 8) (Fin 8) where
  support := {1}
  level k :=
    if hk : k = 1 then
      hk ▸ { left := {{6}}, right := {{4}}, card_eq := by simp
             card_left_mem := fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; decide
             card_right_mem := fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; decide }
    else CollectionLevel.empty k
  count_eq_zero_of_notMem k hk := by simp [show k ≠ 1 by simpa using hk]

@[simp] theorem annexLeafCollection_support : annexLeafCollection.support = {1} := by
  rw [annexLeafCollection]
@[simp] theorem annexLeafCollection_level_one_left : (annexLeafCollection.level 1).left =
  {{6}} := by
  rw [annexLeafCollection]; simp
@[simp] theorem annexLeafCollection_level_one_right :
    (annexLeafCollection.level 1).right = {{4}} := by rw [annexLeafCollection]; simp
@[simp] theorem annexLeafCollection_level_of_ne {n : ℕ} (hn : n ≠ 1) :
    annexLeafCollection.level n = CollectionLevel.empty n := by
  rw [annexLeafCollection]; simp [hn]
@[simp] theorem annexLeafCollection_count_one : annexLeafCollection.count 1 = 1 := by
  rw [Collection.count_def, CollectionLevel.count_def, annexLeafCollection_level_one_left]; simp
@[simp] theorem annexLeafCollection_searchCard : annexLeafCollection.searchCard = 1 := by
  rw [Collection.searchCard_def, annexLeafCollection_support, Finset.prod_singleton,
    annexLeafCollection_count_one]; decide

/-- Canonical final `AlgoState` at the end of `runPreprocessing` on Appendix B. -/
def annexFinalState : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
  ⟨annexFinalNodePartialBij, annexFinalLabelPartialBij, annexFinalBags, []⟩

theorem annexFinalState_def :
    annexFinalState =
      ⟨annexFinalNodePartialBij, annexFinalLabelPartialBij, annexFinalBags, []⟩ := by
  rw [annexFinalState]
@[simp] theorem annexFinalState_nodeBij :
    annexFinalState.nodeBij = annexFinalNodePartialBij := by rw [annexFinalState_def]
@[simp] theorem annexFinalState_labelBij :
    annexFinalState.labelBij = annexFinalLabelPartialBij := by rw [annexFinalState_def]
@[simp] theorem annexFinalState_bags : annexFinalState.bags = annexFinalBags := by
  rw [annexFinalState_def]
@[simp] theorem annexFinalState_collections : annexFinalState.collections = [] := by
  rw [annexFinalState_def]

/-! ### 3. Evaluation and Step Helpers -/

theorem annexInitBag_eq : initAlgoBag (V₁ := Fin 8) (V₂ := Fin 8) rfl = annexInitBag :=
  Bag.ext (by rw [initAlgoBag_left, annexInitBag_left]) (by rw [initAlgoBag_right,
    annexInitBag_right])

theorem bag_ne_of_left_ne {V₁ V₂ : Type*} {B₁ B₂ : Bag V₁ V₂}
    (h : B₁.left ≠ B₂.left) : B₁ ≠ B₂ := fun heq ↦ h (congrArg Bag.left heq)

theorem choose_singleton_left {V₁ V₂ : Type*} {B : Bag V₁ V₂} {u : V₁}
    (hL : B.left = {u}) : Classical.choose B.nonempty_left = u :=
  Finset.mem_singleton.mp (hL ▸ Classical.choose_spec B.nonempty_left)

theorem choose_singleton_right {V₁ V₂ : Type*} {B : Bag V₁ V₂} {v : V₂}
    (hR : B.right = {v}) : Classical.choose B.nonempty_right = v :=
  Finset.mem_singleton.mp (hR ▸ Classical.choose_spec B.nonempty_right)

theorem annexLabel1_vals :
    annexLabel1 0 = .B ∧ annexLabel1 1 = .C ∧ annexLabel1 2 = .A ∧ annexLabel1 3 = .A ∧
    annexLabel1 4 = .C ∧ annexLabel1 5 = .C ∧ annexLabel1 6 = .A ∧ annexLabel1 7 = .B := by
  simp [annexLabel1_apply]

theorem annexLabel2_vals :
    annexLabel2 0 = .β ∧ annexLabel2 1 = .α ∧ annexLabel2 2 = .α ∧ annexLabel2 3 = .γ ∧
    annexLabel2 4 = .α ∧ annexLabel2 5 = .β ∧ annexLabel2 6 = .γ ∧ annexLabel2 7 = .γ := by
  simp [annexLabel2_apply]

private lemma annexCiphering1_labelMap_eq (a : Latin3) :
    annexCiphering1.labelMap a = annexCipher a := by
  have h2 := annexCiphering1.labelMap_label 2; have h0 := annexCiphering1.labelMap_label 0
  have h1 := annexCiphering1.labelMap_label 1
  cases a <;> first
    | simpa [annexLabel1_apply, annexLabel2_apply, annexCiphering1_apply, annexIsom1_apply,
        annexEquiv1_apply, annexCipher_apply] using h2
    | simpa [annexLabel1_apply, annexLabel2_apply, annexCiphering1_apply, annexIsom1_apply,
        annexEquiv1_apply, annexCipher_apply] using h0
    | simpa [annexLabel1_apply, annexLabel2_apply, annexCiphering1_apply, annexIsom1_apply,
        annexEquiv1_apply, annexCipher_apply] using h1

theorem annex_ciphering_char (φ : TreeCiphering annexLabeledTree1 annexLabeledTree2) :
    (∀ u ∈ ({0, 1, 2, 3, 6, 7} : Finset (Fin 8)), φ u = annexEquiv1 u) ∧
    (∀ u ∈ ({4, 5} : Finset (Fin 8)), φ u ∈ ({6, 7} : Finset (Fin 8))) ∧
    (∀ a : Latin3, φ.labelMap a = annexCipher a) := by
  have hfin8 : ∀ x : Fin 8,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
    intro x; fin_cases x <;> simp
  have hinj := EquivLike.injective φ
  have h0 : φ 0 = 0 := by simpa [annexTree1_root, annexTree2_root] using φ.map_root
  have h1 : φ 1 = 3 := by
    have hahu := ahuClass_map_treeIsom φ.toTreeIsom 1
    change annexTree2.ahuClass (φ 1) = annexTree1.ahuClass 1 at hahu
    rw [annex_ahuClass_values.1] at hahu
    have hp := φ.map_parent 1
    rw [annexTree1_parent, annexParent1_apply, h0, annexTree2_parent, annexParent2_apply] at hp
    have hne : φ 1 ≠ 0 := h0 ▸ fun h ↦ absurd (hinj h) (by decide)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h21, h22⟩ := annex_ahuClass_values
    rcases hfin8 (φ 1) with h | h | h | h | h | h | h | h
    · exact absurd h hne
    · rw [h, h21] at hahu; cases hahu
    · rw [h, h22] at hahu; cases hahu
    · exact h
    all_goals (rw [h] at hp; cases hp)
  have h7 : φ 7 = 5 := by
    have hl : annexLabel2 (φ 7) = .β := by
      have hiff := (isTreeCiphering_iff_label_eq_iff.mp φ.isTreeCiphering 7 0).mp (by simp)
      change annexLabel2 (φ 7) = annexLabel2 (φ 0) at hiff
      rwa [h0, annexLabel2_vals.1] at hiff
    have hne : φ 7 ≠ 0 := h0 ▸ fun h ↦ absurd (hinj h) (by decide)
    rcases hfin8 (φ 7) with h | h | h | h | h | h | h | h
    · exact absurd h hne
    · rw [h, annexLabel2_vals.2.1] at hl; cases hl
    · rw [h, annexLabel2_vals.2.2.1] at hl; cases hl
    · rw [h, annexLabel2_vals.2.2.2.1] at hl; cases hl
    · rw [h, annexLabel2_vals.2.2.2.2.1] at hl; cases hl
    · exact h
    · rw [h, annexLabel2_vals.2.2.2.2.2.2.1] at hl; cases hl
    · rw [h, annexLabel2_vals.2.2.2.2.2.2.2] at hl; cases hl
  have h3 : φ 3 = 1 := by
    have hp := φ.map_parent 7
    rwa [annexTree1_parent, annexParent1_apply, h7, annexTree2_parent, annexParent2_apply] at hp
  have h2 : φ 2 = 2 := by
    have hp := φ.map_parent 2
    rw [annexTree1_parent, annexParent1_apply, h0, annexTree2_parent, annexParent2_apply] at hp
    have hne0 : φ 2 ≠ 0 := h0 ▸ fun h ↦ absurd (hinj h) (by decide)
    have hne3 : φ 2 ≠ 3 := h1 ▸ fun h ↦ absurd (hinj h) (by decide)
    have hne1 : φ 2 ≠ 1 := h3 ▸ fun h ↦ absurd (hinj h) (by decide)
    rcases hfin8 (φ 2) with h | h | h | h | h | h | h | h
    · exact absurd h hne0
    · exact absurd h hne1
    · exact h
    · exact absurd h hne3
    all_goals (rw [h] at hp; cases hp)
  have h6 : φ 6 = 4 := by
    have hp := φ.map_parent 6
    rw [annexTree1_parent, annexParent1_apply, h3, annexTree2_parent, annexParent2_apply] at hp
    have hne5 : φ 6 ≠ 5 := h7 ▸ fun h ↦ absurd (hinj h) (by decide)
    rcases hfin8 (φ 6) with h | h | h | h | h | h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · exact h
    · exact absurd h hne5
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun a ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3, h6, h7, annexEquiv1_apply]
  · have hp2 : annexParent2 (φ u) = 2 := by
      have hp := φ.map_parent u
      have hp1 : annexTree1.parent u = 2 := by
        rcases Finset.mem_insert.mp hu with rfl | h5
        · simp [annexParent1_apply]
        · rw [Finset.mem_singleton.mp h5]; simp [annexParent1_apply]
      rw [hp1, h2] at hp; simpa [annexTree2_parent] using hp.symm
    rcases hfin8 (φ u) with h | h | h | h | h | h | h | h
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h, annexParent2_apply] at hp2; cases hp2
    · rw [h]; decide
    · rw [h]; decide
  · cases a
    · have hl := φ.labelMap_label 2
      change φ.labelMap (annexLabel1 2) = annexLabel2 (φ 2) at hl
      rw [h2, annexLabel1_vals.2.2.1, annexLabel2_vals.2.2.1] at hl
      simpa [annexCipher_apply] using hl
    · have hl := φ.labelMap_label 0
      change φ.labelMap (annexLabel1 0) = annexLabel2 (φ 0) at hl
      rw [h0, annexLabel1_vals.1, annexLabel2_vals.1] at hl
      simpa [annexCipher_apply] using hl
    · have hl := φ.labelMap_label 1
      change φ.labelMap (annexLabel1 1) = annexLabel2 (φ 1) at hl
      rw [h1, annexLabel1_vals.2.1, annexLabel2_vals.2.2.2.1] at hl
      simpa [annexCipher_apply] using hl

theorem partialBij_eq_ofEquiv_of_extendsBy {E F : Type*} [DecidableEq E]
    {ψ : PartialBij E F} {S : Finset E} {e : E ≃ F}
    (hdom : ψ.dom = S) (hext : ψ.ExtendsBy e) : ψ = PartialBij.ofEquiv S e :=
  PartialBij.ext_apply (by rw [hdom, PartialBij.ofEquiv_dom]) fun a ha₁ ha₂ ↦ by
    rw [hext.apply_eq ha₁, PartialBij.ofEquiv_apply S e ha₂]

theorem annexNodeBij_eq_of_dom {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    {S : Finset (Fin 8)} (hdom : st.nodeBij.dom = S) :
    st.nodeBij = PartialBij.ofEquiv S annexEquiv1 :=
  partialBij_eq_ofEquiv_of_extendsBy hdom (by
    rw [PartialBij.extendsBy_def]; intro u hu
    simpa [annexCiphering1_apply, annexIsom1_apply] using
      (hU.consistent annexCiphering1).nodeBij_extendsBy.apply_eq hu)

theorem annexLabelBij_eq_of_dom {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    {S : Finset Latin3} (hdom : st.labelBij.dom = S) :
    st.labelBij = PartialBij.ofEquiv S annexCipher :=
  partialBij_eq_ofEquiv_of_extendsBy hdom (by
    have hext := (labelExtendsBy_iff_extendsBy_labelMap hU.structInv.labelBij_dom_subset).mp
      (hU.consistent annexCiphering1).labelExtendsBy
    rw [PartialBij.extendsBy_def]; intro a ha; rw [hext.apply_eq ha, annexCiphering1_labelMap_eq])

private lemma annexExtBijPred_node {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    {u v : Fin 8} (huv : annexEquiv1 u = v) : extBijPred u v st.nodeBij :=
  extBijPred_of_extendsBy (EquivLike.injective annexCiphering1)
    (hU.consistent annexCiphering1).nodeBij_extendsBy
    (by simpa [annexCiphering1_apply, annexIsom1_apply] using huv)

private lemma annexExtBijPred_label {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    {u v : Fin 8} (huv : annexEquiv1 u = v) :
    extBijPred (annexLabeledTree1.label u) (annexLabeledTree2.label v) st.labelBij :=
  (hU.consistent annexCiphering1).labelExtendsBy.extBijPred_of_eq
    hU.structInv.labelBij_dom_subset (annexLabeledTree1.labelMemAlphabet u)
    (by rw [TreeCiphering.labelMap_label, annexCiphering1_apply, annexIsom1_apply, huv])

theorem annexNodeDepth_values (u : Fin 8) :
    annexTree1.nodeDepth u = (if u = 0 then 0 else if u.val ≤ 3 then 1 else 2) ∧
    annexTree2.nodeDepth u = (if u = 0 then 0 else if u.val ≤ 3 then 1 else 2) := by
  have h := annex_depthSlice_eq
  constructor <;> · fin_cases u <;> simp only [Fin.isValue]
                    · first | simpa [annexTree1_root] using annexTree1.nodeDepth_root
                            | simpa [annexTree2_root] using annexTree2.nodeDepth_root
                    all_goals first
                      | exact (RootedTree.mem_depthSlice_iff _).mp (h.2.2.1 ▸ by decide)
                      | exact (RootedTree.mem_depthSlice_iff _).mp (h.2.2.2.1 ▸ by decide)
                      | exact (RootedTree.mem_depthSlice_iff _).mp (h.2.2.2.2.1 ▸ by decide)
                      | exact (RootedTree.mem_depthSlice_iff _).mp (h.2.2.2.2.2 ▸ by decide)

theorem annexNodeDepth_filter1 (k : ℕ) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    (Finset.univ.filter fun u : Fin 8 ↦ annexTree1.nodeDepth u = k) =
      if k = 0 then {0} else if k = 1 then {1, 2, 3} else {4, 5, 6, 7} := by
  rcases hk with rfl | rfl | rfl <;>
  · ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (annexNodeDepth_values u).1]
    fin_cases u <;> decide

theorem annexNodeDepth_filter2 (k : ℕ) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    (Finset.univ.filter fun v : Fin 8 ↦ annexTree2.nodeDepth v = k) =
      if k = 0 then {0} else if k = 1 then {1, 2, 3} else {4, 5, 6, 7} := by
  rcases hk with rfl | rfl | rfl <;>
  · ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (annexNodeDepth_values v).2]
    fin_cases v <;> decide

theorem annexTree1_children_val (u : Fin 8) :
    annexTree1.children u =
      match u with | 0 => {1, 2, 3} | 2 => {4, 5} | 3 => {6, 7} | _ => ∅ := by
  rw [annexTree1_children]; simp only [annexParent1_apply]; fin_cases u <;> decide

theorem annexTree2_children_val (v : Fin 8) :
    annexTree2.children v =
      match v with | 0 => {1, 2, 3} | 1 => {4, 5} | 2 => {6, 7} | _ => ∅ := by
  rw [annexTree2_children]; simp only [annexParent2_apply]; fin_cases v <;> decide

theorem annexChildrenSig_root_eq : annexTree1.childrenSig 0 = annexTree2.childrenSig 0 := by
  have h := childrenSig_map_treeIsom annexIsom1 0
  rw [annexIsom1_apply, annexEquiv1_apply] at h; exact h.symm

theorem ahuClass_root_eq : annexTree1.ahuClass 0 = annexTree2.ahuClass 0 := by
  have h := ahuClass_map_treeIsom annexIsom1 0
  rw [annexIsom1_apply, annexEquiv1_apply] at h; exact h.symm

theorem perm_two_cases {α : Type*} {a b : α} {l : List α} (h : l.Perm [a, b]) :
    l = [a, b] ∨ l = [b, a] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at h
  · have := h.length_eq; simp at this
  · have hx : x = a ∨ x = b := by simpa using h.mem_iff.mp List.mem_cons_self
    rcases hx with rfl | rfl
    · exact Or.inl (congrArg (x :: ·) (List.perm_singleton.mp ((List.perm_cons x).mp h)))
    · exact Or.inr (congrArg (x :: ·)
        (List.perm_singleton.mp ((List.perm_cons x).mp (h.trans (List.Perm.swap x a [])))))
  · have := h.length_eq; simp at this

theorem deletePairInBags_singleton_perm {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (u : V₁) (v : V₂) (B₀ : Bag V₁ V₂) (hL : B₀.left = {u}) (hR : B₀.right = {v}) :
    ∀ {bs : List (Bag V₁ V₂)}, bs.Nodup → B₀ ∈ bs → (∀ B ∈ bs, B ≠ B₀ → u ∉ B.left) →
      ∃ bs', deletePairInBags u v bs = some (true, bs') ∧ (B₀ :: bs').Perm bs
  | [], _, hmem, _ => by cases hmem
  | B :: rest, hnd, hmem, huniq => by
    by_cases hBB₀ : B = B₀
    · subst hBB₀
      exact ⟨rest, by rw [deletePairInBags_cons, dite_eq_left (hL ▸ Finset.mem_singleton_self u),
        dite_eq_left (hR ▸ Finset.mem_singleton_self v),
        dite_eq_right (by rw [hL]; simp)], List.Perm.refl _⟩
    · obtain ⟨rs', hrs', hperm⟩ := deletePairInBags_singleton_perm u v B₀ hL hR
        (List.nodup_cons.mp hnd).2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hBB₀))
        fun B' hB' hne' ↦ huniq B' (List.mem_cons_of_mem B hB') hne'
      exact ⟨B :: rs', by rw [deletePairInBags_cons,
        dite_eq_right (huniq B List.mem_cons_self hBB₀),
        hrs'], (List.Perm.swap B B₀ rs').trans (List.Perm.cons B hperm)⟩

theorem deletePairInBags_shrink_perm {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (u : V₁) (v : V₂) (B₀ B₀' : Bag V₁ V₂) (hu₀ : u ∈ B₀.left) (hv₀ : v ∈ B₀.right)
    (hL' : B₀'.left = B₀.left.erase u) (hR' : B₀'.right = B₀.right.erase v) :
    ∀ {bs : List (Bag V₁ V₂)}, bs.Nodup → B₀ ∈ bs → (∀ B ∈ bs, B ≠ B₀ → u ∉ B.left) →
      ∃ bs', deletePairInBags u v bs = some (true, bs') ∧ (B₀ :: bs').Perm (B₀' :: bs)
  | [], _, hmem, _ => by cases hmem
  | B :: rest, hnd, hmem, huniq => by
    by_cases hBB₀ : B = B₀
    · subst hBB₀; have hne : (B.left.erase u).Nonempty := hL' ▸ B₀'.nonempty_left
      refine ⟨⟨B.left.erase u, B.right.erase v, hne, by
          rw [Finset.card_erase_of_mem hu₀, Finset.card_erase_of_mem hv₀, B.card_eq]⟩ :: rest,
        by rw [deletePairInBags_cons, dite_eq_left hu₀, dite_eq_left hv₀, dite_eq_left hne], ?_⟩
      have hBeq : (⟨B.left.erase u, B.right.erase v, hne, by
          rw [Finset.card_erase_of_mem hu₀, Finset.card_erase_of_mem hv₀, B.card_eq]⟩ :
          Bag V₁ V₂) = B₀' := Bag.ext hL'.symm hR'.symm
      rw [hBeq]; exact List.Perm.swap B₀' B rest
    · obtain ⟨rs', hrs', hperm⟩ := deletePairInBags_shrink_perm u v B₀ B₀' hu₀ hv₀ hL' hR'
        (List.nodup_cons.mp hnd).2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hBB₀))
        fun B' hB' hne' ↦ huniq B' (List.mem_cons_of_mem B hB') hne'
      exact ⟨B :: rs', by rw [deletePairInBags_cons,
        dite_eq_right (huniq B List.mem_cons_self hBB₀),
        hrs'], (List.Perm.swap B B₀ rs').trans
        ((List.Perm.cons B hperm).trans (List.Perm.swap B₀' B rest))⟩

private lemma splitChildrenBags_eq_self_of_forall {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Cu : Finset V₁) (Cv : Finset V₂) :
    ∀ (bs : List (Bag V₁ V₂)),
      (∀ B ∈ bs, (B.left ⊆ Cu ∧ B.right ⊆ Cv) ∨ (Disjoint B.left Cu ∧ Disjoint B.right Cv)) →
      splitChildrenBags Cu Cv bs = some bs
  | [], _ => splitChildrenBags_nil Cu Cv
  | B :: bs, h => by
    have hB : splitChildrenBag Cu Cv B = some [B] := by
      rcases h B List.mem_cons_self with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hiL : B.splitBagInterLeft Cu = B.left := by
          rw [Bag.splitBagInterLeft_def, Finset.inter_eq_left.mpr hL]
        have hiR : B.splitBagInterRight Cv = B.right := by
          rw [Bag.splitBagInterRight_def, Finset.inter_eq_left.mpr hR]
        have hdL : B.splitBagDiffLeft Cu = ∅ := by
          rw [Bag.splitBagDiffLeft_def, Finset.inter_eq_left.mpr hL, Finset.sdiff_self]
        rw [splitChildrenBag_def]
        simp only [dite_eq_left (show (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card
            by rw [hiL, hiR, B.card_eq]), dite_eq_left (hiL ▸ B.nonempty_left),
          dite_eq_right (show ¬(B.splitBagDiffLeft Cu).Nonempty by rw [hdL]; simp), List.append_nil]
        exact congrArg (fun X ↦ some [X])
          (Bag.ext (by rw [Bag.splitBagInter_left, hiL]) (by rw [Bag.splitBagInter_right, hiR]))
      · have hiL : B.splitBagInterLeft Cu = ∅ := by
          rw [Bag.splitBagInterLeft_def, Finset.disjoint_iff_inter_eq_empty.mp hL]
        have hiR : B.splitBagInterRight Cv = ∅ := by
          rw [Bag.splitBagInterRight_def, Finset.disjoint_iff_inter_eq_empty.mp hR]
        have hdL : B.splitBagDiffLeft Cu = B.left := by
          rw [Bag.splitBagDiffLeft_def, Finset.disjoint_iff_inter_eq_empty.mp hL,
            Finset.sdiff_empty]
        have hdR : B.splitBagDiffRight Cv = B.right := by
          rw [Bag.splitBagDiffRight_def, Finset.disjoint_iff_inter_eq_empty.mp hR,
            Finset.sdiff_empty]
        rw [splitChildrenBag_def]
        have hcardEq : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card := by
          rw [hiL, hiR]; simp
        have hneI : ¬(B.splitBagInterLeft Cu).Nonempty := by rw [hiL]; simp
        have hneD : (B.splitBagDiffLeft Cu).Nonempty := hdL ▸ B.nonempty_left
        simp only [dite_eq_left hcardEq, dite_eq_right hneI, dite_eq_left hneD, List.nil_append]
        exact congrArg (fun X ↦ some [X])
          (Bag.ext (by simp [Bag.splitBagDiff_left, hL]) (by simp [Bag.splitBagDiff_right, hR]))
    rw [splitChildrenBags_cons, hB,
      splitChildrenBags_eq_self_of_forall Cu Cv bs fun B' hB' ↦ h B' (List.mem_cons_of_mem B hB')]
    rfl

theorem mapExtend_split_nil_step {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hcol : st.collections = []) {u v : Fin 8} (huv : annexEquiv1 u = v)
    (huNot : u ∉ st.nodeBij.dom) {bs' : List (Bag (Fin 8) (Fin 8))}
    (hbs' : deletePairInBags u v st.bags = some (true, bs'))
    (hch : ∀ B ∈ bs',
      (B.left ⊆ annexTree1.children u ∧ B.right ⊆ annexTree2.children v) ∨
      (Disjoint B.left (annexTree1.children u) ∧ Disjoint B.right (annexTree2.children v))) :
    ∃ (hNode : extBijPred u v st.nodeBij)
      (hLab : extBijPred (annexLabeledTree1.label u) (annexLabeledTree2.label v) st.labelBij)
      (st₁ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3),
      st₁ = ⟨extBijExtend u v st.nodeBij hNode,
        extBijExtend (annexLabeledTree1.label u) (annexLabeledTree2.label v) st.labelBij hLab,
        bs', []⟩ ∧
      mapExtendAndDeletePair annexLabeledTree1 annexLabeledTree2 u v st hNode hLab = some st₁ ∧
      splitChildrenState annexLabeledTree1 annexLabeledTree2 u v st₁ = some st₁ ∧
      (annexTree1.parent u ∈ st₁.nodeBij.dom →
        annexEquiv1 (annexTree1.parent u) = annexTree2.parent v →
        mapNodes annexLabeledTree1 annexLabeledTree2 u v st = some st₁) := by
  have hLab := annexExtBijPred_label hU huv; have hNode := annexExtBijPred_node hU huv
  let st₁ : AlgoState (Fin 8) (Fin 8) Latin3 Greek3 :=
    ⟨extBijExtend u v st.nodeBij hNode,
     extBijExtend (annexLabeledTree1.label u) (annexLabeledTree2.label v) st.labelBij hLab, bs', []⟩
  have hmap1 : mapExtendAndDeletePair annexLabeledTree1 annexLabeledTree2 u v st hNode hLab =
      some st₁ := by
    rw [mapExtendAndDeletePair_def, deleteNodePairFromState_def, hcol]
    dsimp only
    rw [hbs']
  have hsplit : splitChildrenState annexLabeledTree1 annexLabeledTree2 u v st₁ = some st₁ := by
    rw [splitChildrenState_def]; dsimp only [st₁]
    rw [splitChildrenBags_eq_self_of_forall _ _ bs' hch, splitChildrenCollections_nil]
  refine ⟨hNode, hLab, st₁, rfl, hmap1, hsplit, fun hpar_dom hparEq ↦ ?_⟩
  have hext : st₁.nodeBij.ExtendsBy annexEquiv1 := by
    dsimp only [st₁]; refine extBijExtend_extendsBy ?_ huv hNode
    rw [PartialBij.extendsBy_def]; intro x hx
    simpa [annexCiphering1_apply, annexIsom1_apply] using
      (hU.consistent annexCiphering1).nodeBij_extendsBy.apply_eq hx
  rw [mapNodes_def, dite_eq_left hLab, dite_eq_left hNode, dite_eq_right huNot, hmap1]
  dsimp only; rw [hsplit]; dsimp only
  rw [dite_eq_left hpar_dom]
  simp only [(hext.apply_eq hpar_dom).trans hparEq, ↓reduceIte]

theorem mapNodes_singleton_step {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hcol : st.collections = []) {u v : Fin 8} (huv : annexEquiv1 u =
      v) (huNot : u ∉ st.nodeBij.dom)
    (B₀ : Bag (Fin 8) (Fin 8)) (hB₀ : B₀ ∈ st.bags) (hL : B₀.left = {u}) (hR : B₀.right = {v})
    (huniq : ∀ B ∈ st.bags, B ≠ B₀ → u ∉ B.left)
    (hpar : annexTree1.parent u = u ∨ annexTree1.parent u ∈ st.nodeBij.dom)
    (hparEq : annexEquiv1 (annexTree1.parent u) = annexTree2.parent v)
    (hch : ∀ B ∈ st.bags, B ≠ B₀ →
      (B.left ⊆ annexTree1.children u ∧ B.right ⊆ annexTree2.children v) ∨
      (Disjoint B.left (annexTree1.children u) ∧ Disjoint B.right (annexTree2.children v))) :
    ∃ st', mapNodes annexLabeledTree1 annexLabeledTree2 u v st = some st' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st' ∧
      st'.nodeBij.dom = insert u st.nodeBij.dom ∧
      st'.labelBij.dom = insert (annexLabel1 u) st.labelBij.dom ∧
      (B₀ :: st'.bags).Perm st.bags ∧ st'.collections = [] := by
  obtain ⟨bs', hbs', hperm⟩ := deletePairInBags_singleton_perm u v B₀ hL hR hU.structInv.bags_nodup
    hB₀ huniq
  obtain ⟨_, _, st₁, hst₁, _, _, hmap_fn⟩ := mapExtend_split_nil_step hU hcol huv huNot hbs'
    fun B hB ↦ hch B (hperm.mem_iff.mp (List.mem_cons_of_mem B₀ hB)) fun heq ↦
      (List.nodup_cons.mp ((List.Perm.nodup_iff hperm).mpr hU.structInv.bags_nodup)).1 (heq ▸ hB)
  have hpar_dom : annexTree1.parent u ∈ st₁.nodeBij.dom := by
    rw [hst₁]; dsimp only; rw [extBijExtend_dom]
    rcases hpar with hself | hp
    · rw [hself]; exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem hp
  have hmap := hmap_fn hpar_dom hparEq
  exact ⟨st₁, hmap, mapNodes_universalConsistent hU
    (fun φ ↦ Bag.apply_eq_of_singleton_consistent hL hR ((hU.consistent φ).bags_consistentWith hB₀))
    hmap, by rw [hst₁]; simp, by rw [hst₁]; simp, by rw [hst₁]; exact hperm, by rw [hst₁]⟩

theorem mapNodes_31_step {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hcol : st.collections = []) (h3Not : (3 : Fin 8) ∉ st.nodeBij.dom)
    (h0Mem : (0 : Fin 8) ∈ st.nodeBij.dom) {bs' : List (Bag (Fin 8) (Fin 8))}
    (hbs' : deletePairInBags 3 1 st.bags = some (true, bs'))
    (hch : ∀ B ∈ bs',
      (B.left ⊆ {6, 7} ∧ B.right ⊆ {4, 5}) ∨ (Disjoint B.left {6, 7} ∧ Disjoint B.right {4, 5})) :
    ∃ st', mapNodes annexLabeledTree1 annexLabeledTree2 3 1 st = some st' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st' ∧
      st'.nodeBij.dom = insert 3 st.nodeBij.dom ∧ st'.labelBij.dom = insert .A st.labelBij.dom ∧
      st'.bags = bs' ∧ st'.collections = [] := by
  have huv : annexEquiv1 3 = 1 := by simp [annexEquiv1_apply]
  obtain ⟨_, _, st₁, hst₁, _, _, hmap_fn⟩ := mapExtend_split_nil_step hU hcol huv h3Not hbs'
    (by rw [annexTree1_children_val 3, annexTree2_children_val 1]; exact hch)
  have hmap := hmap_fn (by
      rw [hst₁]; dsimp only; rw [annexTree1_parent, annexParent1_apply, extBijExtend_dom]
      exact Finset.mem_insert_of_mem h0Mem)
    (by simp [annexParent1_apply, annexParent2_apply, annexEquiv1_apply])
  exact ⟨st₁, hmap, mapNodes_universalConsistent hU
    (fun φ ↦ by rw [(annex_ciphering_char φ).1 3 (by decide)]; exact huv) hmap,
    by rw [hst₁]; simp, by rw [hst₁]; simp, by rw [hst₁], by rw [hst₁]⟩

theorem mapNodes_rec31_step {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hcol : st.collections = []) {u v : Fin 8} (huv : annexEquiv1 u =
      v) (huNot : u ∉ st.nodeBij.dom)
    (hpar3 : annexTree1.parent u = 3) (hpar1 : annexTree2.parent v = 1)
    (h3Not : (3 : Fin 8) ∉ insert u st.nodeBij.dom) (h0Mem : (0 : Fin 8) ∈ st.nodeBij.dom)
    (B₀ : Bag (Fin 8) (Fin 8)) (hB₀ : B₀ ∈ st.bags) (hL : B₀.left = {u}) (hR : B₀.right = {v})
    {bs₁ bs₂ : List (Bag (Fin 8) (Fin 8))}
    (hbs₁ : deletePairInBags u v st.bags = some (true, bs₁))
    (hbs₂ : deletePairInBags 3 1 bs₁ = some (true, bs₂))
    (hch_u : ∀ B ∈ bs₁,
      (B.left ⊆ annexTree1.children u ∧ B.right ⊆ annexTree2.children v) ∨
      (Disjoint B.left (annexTree1.children u) ∧ Disjoint B.right (annexTree2.children v)))
    (hch_3 : ∀ B ∈ bs₂,
      (B.left ⊆ {6, 7} ∧ B.right ⊆ {4, 5}) ∨ (Disjoint B.left {6, 7} ∧ Disjoint B.right {4, 5})) :
    ∃ st', mapNodes annexLabeledTree1 annexLabeledTree2 u v st = some st' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st' ∧
      st'.nodeBij.dom = insert 3 (insert u st.nodeBij.dom) ∧
      st'.labelBij.dom = insert .A (insert (annexLabel1 u) st.labelBij.dom) ∧
      st'.bags = bs₂ ∧ st'.collections = [] := by
  obtain ⟨hNode, hLab, st₁, hst₁, hmap1, hsplit, _⟩ :=
    mapExtend_split_nil_step hU hcol huv huNot hbs₁ hch_u
  have huv_all : ∀ φ : TreeCiphering annexLabeledTree1 annexLabeledTree2, φ u = v := fun φ ↦
    Bag.apply_eq_of_singleton_consistent hL hR ((hU.consistent φ).bags_consistentWith hB₀)
  have hU₁ := splitChildrenState_universalConsistent hsplit
    (mapExtendAndDeletePair_universalConsistent hmap1 hU huv_all) huv_all
  have h3Not' : (3 : Fin 8) ∉ st₁.nodeBij.dom := by rw [hst₁]; simpa using h3Not
  obtain ⟨st₂, hmap₂, hU₂, hdom₂, hldom₂, hbags₂, hcol₂⟩ := mapNodes_31_step hU₁ (by rw [hst₁])
    h3Not' (by rw [hst₁]; dsimp only; rw [extBijExtend_dom]; exact Finset.mem_insert_of_mem h0Mem)
    (by rw [hst₁]; exact hbs₂) hch_3
  have hmap : mapNodes annexLabeledTree1 annexLabeledTree2 u v st = some st₂ := by
    rw [mapNodes_def, dite_eq_left hLab, dite_eq_left hNode, dite_eq_right huNot, hmap1]
    dsimp only; rw [hsplit]; dsimp only
    rw [dite_eq_right (by rw [hpar3]; exact h3Not'), hpar3, hpar1, hmap₂]
  exact ⟨st₂, hmap, hU₂, by rw [hdom₂, hst₁]; simp, by rw [hldom₂, hst₁]; simp, hbags₂, hcol₂⟩

theorem applyRule1Loop_one_singleton_step {st : AlgoState (Fin 8) (Fin 8) Latin3 Greek3}
    (hU : AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st)
    (hcol : st.collections = []) {u v : Fin 8} (huv : annexEquiv1 u =
      v) (huNot : u ∉ st.nodeBij.dom)
    (B₀ : Bag (Fin 8) (Fin 8)) (rest : List (Bag (Fin 8) (Fin 8)))
    (hperm : st.bags.Perm (B₀ :: rest)) (hL : B₀.left = {u}) (hR : B₀.right = {v})
    (hno_sing : ∀ B ∈ rest, B.left.card ≠ 1) (huniq : ∀ B ∈ rest, u ∉ B.left)
    (hpar : annexTree1.parent u = u ∨ annexTree1.parent u ∈ st.nodeBij.dom)
    (hparEq : annexEquiv1 (annexTree1.parent u) = annexTree2.parent v)
    (hch : ∀ B ∈ rest,
      (B.left ⊆ annexTree1.children u ∧ B.right ⊆ annexTree2.children v) ∨
      (Disjoint B.left (annexTree1.children u) ∧ Disjoint B.right (annexTree2.children v))) :
    ∃ st', applyRule1Loop annexLabeledTree1 annexLabeledTree2 st = some st' ∧
      AlgoUniversalConsistent annexLabeledTree1 annexLabeledTree2 st' ∧
      st'.nodeBij.dom = insert u st.nodeBij.dom ∧
      st'.labelBij.dom = insert (annexLabel1 u) st.labelBij.dom ∧
      st'.bags.Perm rest ∧ st'.collections = [] := by
  have hB₀mem : B₀ ∈ st.bags := hperm.mem_iff.mpr List.mem_cons_self
  have hfind_ne : findSingletonBag st.bags ≠ none := by
    rw [ne_eq, findSingletonBag_eq_none_iff]
    push Not
    exact ⟨B₀, hB₀mem, by rw [hL, Finset.card_singleton]⟩
  obtain ⟨B, hfind⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  obtain ⟨hBmem, hB1⟩ := findSingletonBag_eq_some hfind
  obtain rfl : B = B₀ :=
    (List.mem_cons.mp (hperm.mem_iff.mp hBmem)).resolve_right fun hr ↦ hno_sing B hr hB1
  obtain ⟨st', hmap, hU', hdom', hldom', hperm', hcol'⟩ := mapNodes_singleton_step hU hcol
    huv huNot B hB₀mem hL hR
    (fun B' hB' hne' ↦ huniq B' ((List.mem_cons.mp (hperm.mem_iff.mp hB')).resolve_left hne'))
    hpar hparEq
    (fun B' hB' hne' ↦ hch B' ((List.mem_cons.mp (hperm.mem_iff.mp hB')).resolve_left hne'))
  have hperm_rest : st'.bags.Perm rest := (List.perm_cons B).mp (hperm'.trans hperm)
  have hfind' : findSingletonBag st'.bags = none :=
    findSingletonBag_eq_none_iff.mpr fun B' hB' ↦ hno_sing B' (hperm_rest.mem_iff.mp hB')
  have hlt : unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij := by
    rw [unmappedNodes_def, unmappedNodes_def, hdom']
    have hc : st.nodeBij.dom.card < Fintype.card (Fin 8) :=
      Finset.card_lt_univ_of_notMem huNot |>.trans_le (Finset.card_le_univ _)
    exact Nat.sub_lt_sub_left hc (by rw [Finset.card_insert_of_notMem huNot]; omega)
  have hloop : applyRule1Loop annexLabeledTree1 annexLabeledTree2 st = some st' := by
    rw [applyRule1Loop_def, hfind]; dsimp only
    rw [choose_singleton_left hL, choose_singleton_right hR, hmap]; dsimp only
    rw [dite_eq_left hlt, applyRule1Loop_def, hfind']
  exact ⟨st', hloop, hU', hdom', hldom', hperm_rest, hcol'⟩

end

end Papers.arxiv_2105_05685
