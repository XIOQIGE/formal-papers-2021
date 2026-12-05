module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07667.PetersenPoleColoring
public import Papers.arxiv_2102_07667.TreelikeSnark

/-!
# Local Monochromatic Criterion and the $34$-Vertex Windmill Base Case

This module provides:
1. A local vertex-and-pole characterization `isVertexColorMonoBounded_two_treelikeSnark_iff` of
   monochromatically $2$-bounded `VertexColor` colourings on any `H.treelikeSnark`, together with
   exact colour-class counting decomposition `card_filter_treelikeVert`.
2. The base case of Theorem 1 (`Manuscript.tex`, line 124 and Figure 5 `windmill.pdf`): every
   treelike snark whose defining cubic Halin graph `H` has a single internal vertex (`34` vertices)
   admits a $2$-bisection (`hasKBisection_two_treelikeSnark_of_card_internalVert_eq_one`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

section LocalCriterion

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (p ∘ Sum.inl)).card + (Finset.univ.filter (p ∘ Sum.inr)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨s, hs⟩ ↦ match s with
        | Sum.inl a => Sum.inl ⟨a, hs⟩
        | Sum.inr b => Sum.inr ⟨b, hs⟩
      invFun := fun
        | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩
        | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
      left_inv := fun ⟨s, _⟩ ↦ by cases s <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ p (a, b)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) (by simp)
    (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
    (fun s hs ↦ ⟨(s.1, s.2), by simpa using hs, rfl⟩)

/-- Exact colour-class cardinality decomposition on `TreelikeVert H` into tree vertices, leaf
splits, and Petersen $4$-poles. -/
theorem card_filter_treelikeVert (H : CubicHalinGraph V D) (c : TreelikeVert H → VertexColor)
    (col : VertexColor) :
    (Finset.univ.filter fun w : TreelikeVert H ↦ c w = col).card =
      (Finset.univ.filter fun v : V ↦ c (.treeVert v) = col).card +
      (∑ x : H.Leaf, ((if c (.leafSplit x false) = col then 1 else 0) +
        (if c (.leafSplit x true) = col then 1 else 0))) +
      (∑ x : H.Leaf,
        (Finset.univ.filter fun p : PetersenPoleVert ↦ c (.poleVert x p) = col).card) := by
  let e := treelikeVertEquiv H
  have h1 : (Finset.univ.filter fun w : TreelikeVert H ↦ c w = col).card =
      (Finset.univ.filter fun s : V ⊕ (H.Leaf × Bool) ⊕ (H.Leaf × PetersenPoleVert) ↦
        c (e.symm s) = col).card := by
    refine Finset.card_bij (fun w _ ↦ e w) (by simp) (fun _ _ _ _ h ↦ e.injective h) ?_
    intro s hs; exact ⟨e.symm s, by simpa using hs, e.apply_symm_apply s⟩
  rw [h1]
  calc (Finset.univ.filter fun s ↦ c (e.symm s) = col).card
      = (Finset.univ.filter fun v ↦ c (e.symm (Sum.inl v)) = col).card +
          (Finset.univ.filter fun s ↦ c (e.symm (Sum.inr s)) = col).card :=
        card_filter_sum _
    _ = (Finset.univ.filter fun v ↦ c (e.symm (Sum.inl v)) = col).card +
          ((Finset.univ.filter fun p ↦ c (e.symm (Sum.inr (Sum.inl p))) = col).card +
            (Finset.univ.filter fun p ↦ c (e.symm (Sum.inr (Sum.inr p))) = col).card) := by
        rw [card_filter_sum (fun s ↦ c (e.symm (Sum.inr s)) = col)]; rfl
    _ = (Finset.univ.filter fun v : V ↦ c (.treeVert v) = col).card +
          ((∑ x : H.Leaf, (Finset.univ.filter fun b : Bool ↦ c (.leafSplit x b) = col).card) +
            ∑ x : H.Leaf,
              (Finset.univ.filter fun p : PetersenPoleVert ↦ c (.poleVert x p) = col).card) := by
        rw [card_filter_prod (fun p ↦ c (e.symm (Sum.inr (Sum.inl p))) = col),
          card_filter_prod (fun p ↦ c (e.symm (Sum.inr (Sum.inr p))) = col)]
        rfl
    _ = _ := by
        have hbool : ∀ x : H.Leaf,
            (Finset.univ.filter fun b : Bool ↦ c (.leafSplit x b) = col).card =
              (if c (.leafSplit x false) = col then 1 else 0) +
                (if c (.leafSplit x true) = col then 1 else 0) := fun x ↦ by
          have : (Finset.univ : Finset Bool) = {false, true} := by decide
          rw [this, Finset.filter_insert, Finset.filter_singleton]
          split_ifs <;> simp
        simp_rw [hbool]; omega

/-- Local characterization of `IsVertexColorMonoBounded H.treelikeSnark 2 c`: every `treeVert` and
every `leafSplit` has at most one same-colour neighbour, every Petersen $4$-pole satisfies
`HasPoleMonochromaticProp`, and whenever a pole boundary vertex shares its colour with its attached
`leafSplit`, it has no internal same-colour neighbour inside that pole. -/
theorem isVertexColorMonoBounded_two_treelikeSnark_iff (H : CubicHalinGraph V D)
    (c : TreelikeVert H → VertexColor) :
    IsVertexColorMonoBounded H.treelikeSnark 2 c ↔
      (∀ (v : V) (w₁ w₂ : TreelikeVert H),
        c (.treeVert v) = c w₁ → c (.treeVert v) = c w₂ →
        H.treelikeSnark.Adj (.treeVert v) w₁ → H.treelikeSnark.Adj (.treeVert v) w₂ → w₁ = w₂) ∧
      (∀ (x : H.Leaf) (b : Bool) (w₁ w₂ : TreelikeVert H),
        c (.leafSplit x b) = c w₁ → c (.leafSplit x b) = c w₂ →
        H.treelikeSnark.Adj (.leafSplit x b) w₁ →
        H.treelikeSnark.Adj (.leafSplit x b) w₂ → w₁ = w₂) ∧
      (∀ x : H.Leaf, HasPoleMonochromaticProp (fun p ↦ c (.poleVert x p))) ∧
      (∀ x : H.Leaf,
        (c (.poleVert x .l₁) = c (.leafSplit x false) →
          ¬ HasInternalSameNeighbor (fun p ↦ c (.poleVert x p)) .l₁) ∧
        (c (.poleVert x .l₂) = c (.leafSplit x true) →
          ¬ HasInternalSameNeighbor (fun p ↦ c (.poleVert x p)) .l₂) ∧
        (c (.poleVert x .r₁) = c (.leafSplit (H.succLeaf x) false) →
          ¬ HasInternalSameNeighbor (fun p ↦ c (.poleVert x p)) .r₁) ∧
        (c (.poleVert x .r₂) = c (.leafSplit (H.succLeaf x) true) →
          ¬ HasInternalSameNeighbor (fun p ↦ c (.poleVert x p)) .r₂)) := by
  rw [isVertexColorMonoBounded_two_iff]
  constructor
  · intro h
    refine ⟨fun v w₁ w₂ ↦ h (.treeVert v) w₁ w₂, fun x b w₁ w₂ ↦ h (.leafSplit x b) w₁ w₂,
      fun x ↦ ?_, fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hasPoleMonochromaticProp_iff_local, hasPoleLocalMonoBound_iff]
      intro p q r hpq hpr hadjq hadjr
      have := h (.poleVert x p) (.poleVert x q) (.poleVert x r) hpq hpr
        ((treelikeSnark_adj_poleVert_poleVert H x x p q).mpr ⟨rfl, hadjq⟩)
        ((treelikeSnark_adj_poleVert_poleVert H x x p r).mpr ⟨rfl, hadjr⟩)
      cases this; rfl
    · intro hcol hnb; rw [hasInternalSameNeighbor_iff] at hnb; obtain ⟨q, hq, hcq⟩ := hnb
      have := h (.poleVert x .l₁) (.leafSplit x false) (.poleVert x q) hcol hcq.symm
        (by simp) ((treelikeSnark_adj_poleVert_poleVert H x x .l₁ q).mpr ⟨rfl, hq⟩)
      cases this
    · intro hcol hnb; rw [hasInternalSameNeighbor_iff] at hnb; obtain ⟨q, hq, hcq⟩ := hnb
      have := h (.poleVert x .l₂) (.leafSplit x true) (.poleVert x q) hcol hcq.symm
        (by simp) ((treelikeSnark_adj_poleVert_poleVert H x x .l₂ q).mpr ⟨rfl, hq⟩)
      cases this
    · intro hcol hnb; rw [hasInternalSameNeighbor_iff] at hnb; obtain ⟨q, hq, hcq⟩ := hnb
      have := h (.poleVert x .r₁) (.leafSplit (H.succLeaf x) false) (.poleVert x q) hcol hcq.symm
        (by simp) ((treelikeSnark_adj_poleVert_poleVert H x x .r₁ q).mpr ⟨rfl, hq⟩)
      cases this
    · intro hcol hnb; rw [hasInternalSameNeighbor_iff] at hnb; obtain ⟨q, hq, hcq⟩ := hnb
      have := h (.poleVert x .r₂) (.leafSplit (H.succLeaf x) true) (.poleVert x q) hcol hcq.symm
        (by simp) ((treelikeSnark_adj_poleVert_poleVert H x x .r₂ q).mpr ⟨rfl, hq⟩)
      cases this
  · rintro ⟨htree, hsplit, hpole, hbdry⟩ u w₁ w₂ h1 h2 ha1 ha2
    cases u with
    | treeVert v => exact htree v w₁ w₂ h1 h2 ha1 ha2
    | leafSplit x b => exact hsplit x b w₁ w₂ h1 h2 ha1 ha2
    | poleVert x p =>
      have hp_ext : ∀ (y : H.Leaf) (b : Bool),
          H.treelikeSnark.Adj (.poleVert x p) (.leafSplit y b) →
          (p = .l₁ ∧ y = x ∧ b = false) ∨ (p = .l₂ ∧ y = x ∧ b = true) ∨
          (p = .r₁ ∧ y = H.succLeaf x ∧ b = false) ∨ (p = .r₂ ∧ y = H.succLeaf x ∧ b = true) := by
        intro y b ha
        cases b
        · simp only [treelikeSnark_adj_poleVert_leafSplit_false] at ha
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · simp only [treelikeSnark_adj_poleVert_leafSplit_true] at ha
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      have no_mix : ∀ (y : H.Leaf) (b : Bool) (z : H.Leaf) (q : PetersenPoleVert),
          c (.poleVert x p) = c (.leafSplit y b) → c (.poleVert x p) = c (.poleVert z q) →
          H.treelikeSnark.Adj (.poleVert x p) (.leafSplit y b) →
          H.treelikeSnark.Adj (.poleVert x p) (.poleVert z q) → False := by
        intro y b z q hcy hcz hay haz
        simp only [treelikeSnark_adj_poleVert_poleVert] at haz
        rcases haz with ⟨rfl, hpq⟩
        obtain ⟨hl1, hl2, hr1, hr2⟩ := hbdry x
        rcases hp_ext y b hay with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hl1 hcy (hasInternalSameNeighbor_iff.mpr ⟨q, hpq, hcz.symm⟩)
        · exact hl2 hcy (hasInternalSameNeighbor_iff.mpr ⟨q, hpq, hcz.symm⟩)
        · exact hr1 hcy (hasInternalSameNeighbor_iff.mpr ⟨q, hpq, hcz.symm⟩)
        · exact hr2 hcy (hasInternalSameNeighbor_iff.mpr ⟨q, hpq, hcz.symm⟩)
      cases w₁ with
      | treeVert v => exact ((treelikeSnark_adj_poleVert_treeVert H x p v).mp ha1).elim
      | leafSplit y₁ b₁ =>
        cases w₂ with
        | treeVert v => exact ((treelikeSnark_adj_poleVert_treeVert H x p v).mp ha2).elim
        | leafSplit y₂ b₂ =>
          rcases hp_ext y₁ b₁ ha1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            rcases hp_ext y₂ b₂ ha2 with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ |
              ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> first | rfl | cases h
        | poleVert z₂ q₂ => exact (no_mix y₁ b₁ z₂ q₂ h1 h2 ha1 ha2).elim
      | poleVert z₁ q₁ =>
        cases w₂ with
        | treeVert v => exact ((treelikeSnark_adj_poleVert_treeVert H x p v).mp ha2).elim
        | leafSplit y₂ b₂ => exact (no_mix y₂ b₂ z₁ q₁ h2 h1 ha2 ha1).elim
        | poleVert z₂ q₂ =>
          simp only [treelikeSnark_adj_poleVert_poleVert] at ha1 ha2
          rcases ha1 with ⟨rfl, hq1⟩; rcases ha2 with ⟨rfl, hq2⟩
          have hloc := ((hasPoleLocalMonoBound_iff _).mp
            (hasPoleMonochromaticProp_iff_local.mp (hpole x))) p q₁ q₂ h1 h2 hq1 hq2
          rw [hloc]

end LocalCriterion

/-! ### 2. The $34$-Vertex Windmill Base Case (`#InternalVert = 1`) -/

section WindmillBase

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Explicit $2$-bisection of any $34$-vertex treelike snark (`Fintype.card H.InternalVert = 1`),
realizing Figure 5 (`windmill.pdf`) of `Manuscript.tex` (line 124):
- unique internal vertex `u ↦ 1`;
- three clockwise leaves `(x₀, x₁, x₂) ↦ (2, 1, 2)` with splits `(1, 1)`, `(2, 2)`, `(1, 1)`;
- three Petersen $4$-poles: `x₀ ↦ allOneBalanced`, `x₁ ↦ unbalancedPoleColoring .l₂ .two`,
  `x₂ ↦ allTwoBalanced`. -/
theorem hasKBisection_two_treelikeSnark_of_card_internalVert_eq_one (H : CubicHalinGraph V D)
    (h1 : Fintype.card H.InternalVert = 1) : H.treelikeSnark.HasKBisection 2 := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp
    (by have := H.three_le_card_leaf; omega : 0 < Fintype.card H.Leaf)
  let x₁ : H.Leaf := H.succLeaf x₀
  let x₂ : H.Leaf := H.succLeaf x₁
  obtain ⟨u, ⟨hu3, hux₀, hux₁, hux₂, hx₂_succ⟩, hu_uniq⟩ :=
    H.existsUnique_internal_of_card_eq_one h1 x₀
  have hx₀₁ : x₀ ≠ x₁ := (H.succLeaf_ne_self x₀).symm
  have hx₁₂ : x₁ ≠ x₂ := (H.succLeaf_ne_self x₁).symm
  have hx₀₂ : x₀ ≠ x₂ := fun h ↦ by
    have : x₁ = H.succLeaf.symm x₀ := by
      have := congrArg H.succLeaf.symm h; simpa [x₁, x₂] using this.symm
    exact H.succLeaf_ne_succLeaf_symm x₀ this
  have hsym₀ : H.succLeaf.symm x₀ = x₂ := by
    apply H.succLeaf.injective; rw [Equiv.apply_symm_apply]; exact hx₂_succ.symm
  have hsym₁ : H.succLeaf.symm x₁ = x₀ := Equiv.symm_apply_apply H.succLeaf x₀
  have hsym₂ : H.succLeaf.symm x₂ = x₁ := Equiv.symm_apply_apply H.succLeaf x₁
  have hleaves_univ : ({x₀, x₁, x₂} : Finset H.Leaf) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Finset.card_insert_of_notMem, Finset.card_pair hx₁₂]
    · have := H.card_leaf_eq_card_internalVert_add_two; omega
    · simp [hx₀₁, hx₀₂]
  have hleaf_cases : ∀ x : H.Leaf, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
    have hx : x ∈ ({x₀, x₁, x₂} : Finset H.Leaf) := hleaves_univ ▸ Finset.mem_univ x
    simpa using hx
  have huv_ne : ∀ x : H.Leaf, u ≠ x.1 := fun x h ↦ by have := x.2; rw [← h] at this; omega
  have hverts_univ : ({u, x₀.1, x₁.1, x₂.1} : Finset V) = Finset.univ := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    rcases H.degree_tree_eq_one_or_three v with hv1 | hv3
    · rcases hleaf_cases ⟨v, hv1⟩ with h | h | h
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
    · left
      have : (⟨v, hv3⟩ : H.InternalVert) = ⟨u, hu3⟩ :=
        (Fintype.card_eq_one_iff.mp h1).choose_spec ⟨v, hv3⟩ |>.trans
          ((Fintype.card_eq_one_iff.mp h1).choose_spec ⟨u, hu3⟩).symm
      exact congrArg Subtype.val this
  let c : TreelikeVert H → VertexColor
    | .treeVert v => if v = u ∨ v = x₁.1 then .one else .two
    | .leafSplit x _ => if x = x₁ then .two else .one
    | .poleVert x p =>
      if x = x₀ then allOneBalanced p
      else if x = x₁ then unbalancedPoleColoring .l₂ .two p
      else allTwoBalanced p
  rw [hasKBisection_iff_exists_vertexColor]
  refine ⟨c, hasVertexColorBisection_iff.mpr ⟨?_, ?_⟩⟩
  · -- Balance: 17 vertices of colour `one` and 17 of colour `two`.
    rw [isBalancedVertexColoring_iff]
    have hcount : ∀ col : VertexColor,
        (Finset.univ.filter fun w : TreelikeVert H ↦ c w = col).card = 17 := fun col ↦ by
      rw [card_filter_treelikeVert]
      have htree_c : (Finset.univ.filter fun v : V ↦ c (.treeVert v) = col).card = 2 := by
        rw [← hverts_univ]
        have hu0 : u ≠ x₀.1 := huv_ne x₀
        have hu1 : u ≠ x₁.1 := huv_ne x₁
        have hu2 : u ≠ x₂.1 := huv_ne x₂
        have h01 : x₀.1 ≠ x₁.1 := fun h ↦ hx₀₁ (Subtype.ext h)
        have h02 : x₀.1 ≠ x₂.1 := fun h ↦ hx₀₂ (Subtype.ext h)
        have h12 : x₁.1 ≠ x₂.1 := fun h ↦ hx₁₂ (Subtype.ext h)
        cases col <;>
          simp [c, Finset.filter_insert, Finset.filter_singleton,
            hu1, hu0.symm, hu1.symm, hu2.symm, h01, h02, h12.symm]
      have hsplit_c : (∑ x : H.Leaf, ((if c (.leafSplit x false) = col then 1 else 0) +
          (if c (.leafSplit x true) = col then 1 else 0))) =
          if col = .one then 4 else 2 := by
        rw [← hleaves_univ, Finset.sum_insert (by simp [hx₀₁, hx₀₂]),
          Finset.sum_insert (by simp [hx₁₂]), Finset.sum_singleton]
        cases col <;> simp [c, hx₀₁, hx₁₂.symm]
      have hpole_c : (∑ x : H.Leaf,
          (Finset.univ.filter fun p : PetersenPoleVert ↦ c (.poleVert x p) = col).card) =
          if col = .one then 11 else 13 := by
        rw [← hleaves_univ, Finset.sum_insert (by simp [hx₀₁, hx₀₂]),
          Finset.sum_insert (by simp [hx₁₂]), Finset.sum_singleton]
        cases col <;>
          simp [c, hx₀₁.symm, hx₀₂.symm, hx₁₂.symm, allOneBalanced_def, allTwoBalanced_def]
      rw [htree_c, hsplit_c, hpole_c]; cases col <;> decide
    rw [hcount .one, hcount .two]
  · -- Monochromatic property: verify all four clauses of the local criterion.
    rw [isVertexColorMonoBounded_two_treelikeSnark_iff]
    have htree_adj_u : ∀ w : V, H.tree.Adj u w → w = x₀.1 ∨ w = x₁.1 ∨ w = x₂.1 := fun w hw ↦ by
      have hw1 : H.tree.degree w = 1 := by
        refine (H.degree_tree_eq_one_or_three w).resolve_right fun hw3 ↦ ?_
        have hwu : w = u := by
          have : (⟨w, hw3⟩ : H.InternalVert) = ⟨u, hu3⟩ :=
            (Fintype.card_eq_one_iff.mp h1).choose_spec _ |>.trans
              ((Fintype.card_eq_one_iff.mp h1).choose_spec ⟨u, hu3⟩).symm
          exact congrArg Subtype.val this
        exact hw.ne hwu.symm
      rcases hleaf_cases ⟨w, hw1⟩ with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    have hleaf_nb : ∀ (x : H.Leaf) (w : V), H.tree.Adj x.1 w → w = u := fun x w hw ↦ by
      have hx_adj_u : H.tree.Adj x.1 u := by
        rcases hleaf_cases x with rfl | rfl | rfl
        exacts [hux₀.symm, hux₁.symm, hux₂.symm]
      exact ((H.tree_adj_leaf_iff x w).mp hw).trans ((H.tree_adj_leaf_iff x u).mp hx_adj_u).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Clause 1: tree vertices
      intro v w₁ w₂ h1c h2c ha1 ha2
      have hv_mem : v ∈ ({u, x₀.1, x₁.1, x₂.1} : Finset V) := hverts_univ ▸ Finset.mem_univ v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      have hu0 : u ≠ x₀.1 := huv_ne x₀
      have hu2 : u ≠ x₂.1 := huv_ne x₂
      have h01 : x₀.1 ≠ x₁.1 := fun h ↦ hx₀₁ (Subtype.ext h)
      have h12 : x₁.1 ≠ x₂.1 := fun h ↦ hx₁₂ (Subtype.ext h)
      rcases hv_mem with hv | hv | hv | hv
      · -- v = u (colour one): only same-colour neighbour is treeVert x₁.1
        subst v
        have honly : ∀ w : TreelikeVert H, H.treelikeSnark.Adj (.treeVert u) w →
            c (.treeVert u) = c w → w = .treeVert x₁.1 := fun w haw hcw ↦ by
          cases w with
          | treeVert z =>
            simp only [treelikeSnark_adj_treeVert_treeVert] at haw
            rcases htree_adj_u z haw with rfl | rfl | rfl
            · exfalso; simp [c, hu0.symm, h01] at hcw
            · rfl
            · exfalso; simp [c, hu2.symm, h12.symm] at hcw
          | leafSplit y b =>
            simp only [treelikeSnark_adj_treeVert_leafSplit] at haw
            exact (huv_ne y haw).elim
          | poleVert y p =>
            simp only [treelikeSnark_adj_treeVert_poleVert] at haw
        exact (honly w₁ ha1 h1c).trans (honly w₂ ha2 h2c).symm
      · -- v = x₀.1 (colour two): all 3 neighbours have colour one
        subst v
        exfalso; cases w₁ with
        | treeVert z =>
          simp only [treelikeSnark_adj_treeVert_treeVert] at ha1
          obtain rfl := hleaf_nb x₀ z ha1
          simp [c, hu0.symm, h01] at h1c
        | leafSplit y b =>
          simp only [treelikeSnark_adj_treeVert_leafSplit] at ha1
          have hy : y = x₀ := Subtype.ext ha1.symm
          subst hy; simp [c, hu0.symm, h01, hx₀₁] at h1c
        | poleVert y p =>
          simp only [treelikeSnark_adj_treeVert_poleVert] at ha1
      · -- v = x₁.1 (colour one): only same-colour neighbour is treeVert u
        subst v
        have honly : ∀ w : TreelikeVert H, H.treelikeSnark.Adj (.treeVert x₁.1) w →
            c (.treeVert x₁.1) = c w → w = .treeVert u := fun w haw hcw ↦ by
          cases w with
          | treeVert z =>
            simp only [treelikeSnark_adj_treeVert_treeVert] at haw
            rw [hleaf_nb x₁ z haw]
          | leafSplit y b =>
            simp only [treelikeSnark_adj_treeVert_leafSplit] at haw
            have hy : y = x₁ := Subtype.ext haw.symm
            subst hy; simp [c] at hcw
          | poleVert y p =>
            simp only [treelikeSnark_adj_treeVert_poleVert] at haw
        exact (honly w₁ ha1 h1c).trans (honly w₂ ha2 h2c).symm
      · -- v = x₂.1 (colour two): all 3 neighbours have colour one
        subst v
        exfalso; cases w₁ with
        | treeVert z =>
          simp only [treelikeSnark_adj_treeVert_treeVert] at ha1
          obtain rfl := hleaf_nb x₂ z ha1
          simp [c, hu2.symm, h12.symm] at h1c
        | leafSplit y b =>
          simp only [treelikeSnark_adj_treeVert_leafSplit] at ha1
          have hy : y = x₂ := Subtype.ext ha1.symm
          subst hy; simp [c, hu2.symm, h12.symm, hx₁₂.symm] at h1c
        | poleVert y p =>
          simp only [treelikeSnark_adj_treeVert_poleVert] at ha1
    · -- Clause 2: leafSplit vertices
      intro x b w₁ w₂ h1c h2c ha1 ha2
      have hu0 : u ≠ x₀.1 := huv_ne x₀
      have hu2 : u ≠ x₂.1 := huv_ne x₂
      have h01 : x₀.1 ≠ x₁.1 := fun h ↦ hx₀₁ (Subtype.ext h)
      have h12 : x₁.1 ≠ x₂.1 := fun h ↦ hx₁₂ (Subtype.ext h)
      rcases hleaf_cases x with hx | hx | hx
      · -- x = x₀ (colour one): only same-colour neighbour is poleVert x₀ (.l₁/.l₂)
        subst x
        have honly : ∀ w : TreelikeVert H, H.treelikeSnark.Adj (.leafSplit x₀ b) w →
            c (.leafSplit x₀ b) = c w → w = .poleVert x₀ (if b then .l₂ else .l₁) :=
          fun w haw hcw ↦ by
            cases w with
            | treeVert z =>
              simp only [treelikeSnark_adj_leafSplit_treeVert] at haw; subst haw
              simp [c, hx₀₁, hu0.symm, h01] at hcw
            | leafSplit y b' =>
              exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp haw).elim
            | poleVert y p =>
              cases b
              · simp only [treelikeSnark_adj_leafSplit_false_poleVert] at haw
                rcases haw with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
                · rfl
                · have hy2 : y = x₂ := by rw [← hsym₀, ← hy, Equiv.symm_apply_apply]
                  subst hy2; simp [c, hx₀₁, hx₀₂.symm, hx₁₂.symm] at hcw
              · simp only [treelikeSnark_adj_leafSplit_true_poleVert] at haw
                rcases haw with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
                · rfl
                · have hy2 : y = x₂ := by rw [← hsym₀, ← hy, Equiv.symm_apply_apply]
                  subst hy2; simp [c, hx₀₁, hx₀₂.symm, hx₁₂.symm] at hcw
        exact (honly w₁ ha1 h1c).trans (honly w₂ ha2 h2c).symm
      · -- x = x₁ (colour two): only same-colour neighbour for b=false is poleVert x₁ .l₁
        subst x
        cases b
        · have honly : ∀ w : TreelikeVert H, H.treelikeSnark.Adj (.leafSplit x₁ false) w →
              c (.leafSplit x₁ false) = c w → w = .poleVert x₁ .l₁ := fun w haw hcw ↦ by
            cases w with
            | treeVert z =>
              simp only [treelikeSnark_adj_leafSplit_treeVert] at haw; subst haw
              simp [c] at hcw
            | leafSplit y b' =>
              exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp haw).elim
            | poleVert y p =>
              simp only [treelikeSnark_adj_leafSplit_false_poleVert] at haw
              rcases haw with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
              · rfl
              · have hy0 : y = x₀ := by rw [← hsym₁, ← hy, Equiv.symm_apply_apply]
                subst hy0; simp [c] at hcw
          exact (honly w₁ ha1 h1c).trans (honly w₂ ha2 h2c).symm
        · exfalso; cases w₁ with
          | treeVert z =>
            simp only [treelikeSnark_adj_leafSplit_treeVert] at ha1; subst ha1
            simp [c] at h1c
          | leafSplit y b' =>
            exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp ha1).elim
          | poleVert y p =>
            simp only [treelikeSnark_adj_leafSplit_true_poleVert] at ha1
            rcases ha1 with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
            · simp [c, hx₀₁.symm] at h1c
            · have hy0 : y = x₀ := by rw [← hsym₁, ← hy, Equiv.symm_apply_apply]
              subst hy0; simp [c] at h1c
      · -- x = x₂ (colour one): all 3 neighbours have colour two
        subst x
        exfalso; cases w₁ with
        | treeVert z =>
          simp only [treelikeSnark_adj_leafSplit_treeVert] at ha1; subst ha1
          simp [c, hx₁₂.symm, hu2.symm, h12.symm] at h1c
        | leafSplit y b' =>
          exact ((treelikeSnark_adj_leafSplit_leafSplit H _ _ _ _).mp ha1).elim
        | poleVert y p =>
          cases b
          · simp only [treelikeSnark_adj_leafSplit_false_poleVert] at ha1
            rcases ha1 with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
            · simp [c, hx₀₂.symm, hx₁₂.symm] at h1c
            · have hy1 : y = x₁ := by rw [← hsym₂, ← hy, Equiv.symm_apply_apply]
              subst hy1; simp [c, hx₀₁.symm, hx₁₂.symm] at h1c
          · simp only [treelikeSnark_adj_leafSplit_true_poleVert] at ha1
            rcases ha1 with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩
            · simp [c, hx₀₂.symm, hx₁₂.symm] at h1c
            · have hy1 : y = x₁ := by rw [← hsym₂, ← hy, Equiv.symm_apply_apply]
              subst hy1; simp [c, hx₀₁.symm, hx₁₂.symm] at h1c
    · -- Clause 3: every Petersen 4-pole has HasPoleMonochromaticProp
      intro x; rcases hleaf_cases x with hx | hx | hx
      · subst x
        have hfun : (fun p ↦ c (.poleVert x₀ p)) = allOneBalanced :=
          funext fun _ ↦ by simp only [c, ↓reduceIte]
        rw [hfun]; exact hasPoleMonochromaticProp_allOneBalanced
      · subst x
        have hfun : (fun p ↦ c (.poleVert x₁ p)) = unbalancedPoleColoring .l₂ .two :=
          funext fun _ ↦ by simp [c, hx₀₁.symm]
        rw [hfun]; exact hasPoleMonochromaticProp_unbalancedPoleColoring .l₂ .two
      · subst x
        have hfun : (fun p ↦ c (.poleVert x₂ p)) = allTwoBalanced :=
          funext fun _ ↦ by simp only [c, hx₀₂.symm, hx₁₂.symm, ↓reduceIte]
        rw [hfun]; exact hasPoleMonochromaticProp_allTwoBalanced
    · -- Clause 4: boundary vertices sharing colour with attached leafSplit
      intro x; rcases hleaf_cases x with hx | hx | hx
      · subst x
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
          simp [c, allOneBalanced_def]
      · subst x
        refine ⟨fun _ ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · simp [c, hx₀₁.symm]
        · exfalso; simp [c, hx₀₁.symm] at h
        · exfalso; simp [c, hx₀₁.symm, show H.succLeaf x₁ = x₂ from rfl, hx₁₂.symm] at h
        · exfalso; simp [c, hx₀₁.symm, show H.succLeaf x₁ = x₂ from rfl, hx₁₂.symm] at h
      · subst x
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
          simp [c, hx₀₂.symm, hx₁₂.symm, allTwoBalanced_def]

end WindmillBase

end Papers.arxiv_2102_07667
