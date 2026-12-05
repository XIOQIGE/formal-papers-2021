module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04701.AlishahiHajiabolhassan

/-!
# Alternation-Number Lower Bounds for Matching Chromatic Numbers

This module formalizes Section 2 (``, Remark, and nonempty-edge refinement) of
Shaebani and Alishahi, *Frequency-Constrained Edge Coloring of Hypergraphs*
(`arXiv:2101.04701v2`):

- **Hatch-hypergraph augmentation** (`hatchHypergraph`): augments `H` on
  `V ⊕ (Σ a : A, Fin (r - 1 - τ a))` with disjoint singleton hyperedges `{Sum.inr x}`, preserving
  finiteness, nonempty edges, and `alt_r(H^)` while extending any `(A, τ)`-matching coloring of `H`
  to a proper `|A|`-coloring of `KG^r(H^)` (`chromaticNum_kneser_hatchHypergraph_le`).
- **Theorem 2 (``)**: `matchingChromaticNum_ge` and
  `matchingChromaticNum_ge_of_isTauAdmissible`, proving for every `r ≥ 2`, arbitrary color type `C`,
  `r`-color-frequency mapping `τ : C → ℕ`, and finite hypergraph `H` with nonempty hyperedges
  (`V(H).Finite`, `H.HasNonemptyEdges`) that `τ`-admissibility implies existence of a finite
  `B : Finset C` with `H.order - altNum r H ≤ ∑ b ∈ B, τ b` and
  `min {|A| : A finite, H.order - alt_r(H) ≤ ∑ a ∈ A, τ a} ≤ χ_M(τ, H)`.
- **Section 2 Remark** (`Frequency.tex`, lines 177–185): `remark_kneser_special_case` and
  `chromaticNum_kneserHypergraph_ge_of_matching`, recovering Theorem 1 (``) from
  Theorem 2 at `C := ℕ` and constant frequency `τ _ := r - 1`.
- **Nonempty-edge refinement** (`Frequency.tex`, lines 231–236): `matchingChromaticNum_ge_nonempty`,
  restricting the lower bound to nonempty finite palettes `A.Nonempty` when `E(H).Nonempty`.

## Main declarations

- `hatchHypergraph`, `hatchHypergraph_vertexSet`, `mem_hatchHypergraph_edgeSet_iff`,
  `finite_hatchHypergraph_vertexSet`, `hatchHypergraph_hasNonemptyEdges`, `hatchHypergraph_order`,
  `chromaticNum_kneser_hatchHypergraph_le`: augmented hypergraph `H^` and its structural properties.
- `matchingChromaticNum_ge`, `matchingChromaticNum_ge_of_isTauAdmissible`: **Theorem 2
  (``)**.
- `remark_kneser_special_case`, `chromaticNum_kneserHypergraph_ge_of_matching`: **Section 2 Remark**
  deriving Theorem 1 from Theorem 2.
- `matchingChromaticNum_ge_nonempty`: nonempty-palette form (`Frequency.tex`, lines 231–236).

## Source correspondence

- Section 2 (`Frequency.tex`, lines 167–236):
  - Theorem 2 (``, lines 167–175): `matchingChromaticNum_ge`,
    `matchingChromaticNum_ge_of_isTauAdmissible`.
  - Section 2 Remark (lines 177–185): `remark_kneser_special_case`,
    `chromaticNum_kneserHypergraph_ge_of_matching`.
  - Proof of Theorem 2 (`hatchHypergraph`, lines 193–227): `hatchHypergraph`,
    `chromaticNum_kneser_hatchHypergraph_le`, `hatchHypergraph_order`.
  - Nonempty-edge display (lines 231–236): `matchingChromaticNum_ge_nonempty`.

## Formalization notes

- Theorem 2 (``, `Frequency.tex`, lines 105, 114, 167–175) follows the paper's
  standing finite-hypergraph conventions `V(H).Finite` and `H.HasNonemptyEdges`.
- `matchingChromaticNum_ge` holds unconditionally without requiring `IsTauAdmissible τ H` (when
  `H` is not `τ`-admissible, `matchingChromaticNum τ H = ⊤`), while
  `matchingChromaticNum_ge_of_isTauAdmissible` packages both assertions of Theorem 2 under
  `IsTauAdmissible τ H`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section HatchHypergraphConstruction

/-- The augmented hypergraph `H^` on `V ⊕ (Σ a : A, Fin (r - 1 - τ a))` obtained from `H` by
retaining all lifted hyperedges `Sum.inl '' e` (`e ∈ E(H)`) and adding the singleton hyperedge
`{Sum.inr x}` for each added vertex `x`. -/
@[expose]
def hatchHypergraph {V C : Type*} (H : Hypergraph V) (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    Hypergraph (V ⊕ (Σ a : A, Fin (r - 1 - τ a))) where
  vertexSet := (Sum.inl '' V(H)) ∪ (Sum.inr '' Set.univ)
  edgeSet := (fun e ↦ Sum.inl '' e) '' E(H) ∪ (fun x ↦ ({Sum.inr x} : Set _)) '' Set.univ
  subset_vertexSet_of_mem_edgeSet' := by
    rintro S (⟨e, he, rfl⟩ | ⟨x, -, rfl⟩)
    · rintro _ ⟨v, hv, rfl⟩
      exact Or.inl ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩
    · rintro _ rfl
      exact Or.inr ⟨x, Set.mem_univ x, rfl⟩

/-- The vertex set of `hatchHypergraph H r A τ` is the disjoint union of `V(H)` and all added
hatch vertices. -/
lemma hatchHypergraph_vertexSet {V C : Type*} (H : Hypergraph V) (r : ℕ) (A : Finset C)
    (τ : C → ℕ) :
    V(hatchHypergraph H r A τ) = (Sum.inl '' V(H)) ∪ (Sum.inr '' Set.univ) := rfl

/-- Characterization of hyperedges of `hatchHypergraph H r A τ` as lifted hyperedges of `H`
together with added singleton hyperedges `{Sum.inr x}`. -/
@[simp]
lemma mem_hatchHypergraph_edgeSet_iff {V C : Type*} {H : Hypergraph V} {r : ℕ} {A : Finset C}
    {τ : C → ℕ} {S : Set (V ⊕ (Σ a : A, Fin (r - 1 - τ a)))} :
    S ∈ E(hatchHypergraph H r A τ) ↔
      (∃ e ∈ E(H), Sum.inl '' e = S) ∨ ∃ x : Σ a : A, Fin (r - 1 - τ a), {Sum.inr x} = S := by
  simp [hatchHypergraph]

/-- If `V(H)` is finite, then `hatchHypergraph H r A τ` also has a finite vertex set. -/
lemma finite_hatchHypergraph_vertexSet {V C : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    V(hatchHypergraph H r A τ).Finite :=
  (hV.image Sum.inl).union ((Set.finite_univ).image Sum.inr)

/-- If every hyperedge of `H` is nonempty, then every hyperedge of `hatchHypergraph H r A τ` is
nonempty. -/
lemma hatchHypergraph_hasNonemptyEdges {V C : Type*} {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    (hatchHypergraph H r A τ).HasNonemptyEdges := by
  intro S hS
  rcases mem_hatchHypergraph_edgeSet_iff.mp hS with ⟨e, he, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨v, hv⟩ := (hasNonemptyEdges_def H).mp hne e he
    exact ⟨Sum.inl v, ⟨v, hv, rfl⟩⟩
  · exact ⟨Sum.inr x, Set.mem_singleton _⟩

/-- The vertex-set order of `hatchHypergraph H r A τ` equals `H.order + ∑ a ∈ A, (r - 1 - τ a)`
whenever `V(H)` is finite. -/
lemma hatchHypergraph_order {V C : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    (hatchHypergraph H r A τ).order = H.order + ∑ a ∈ A, (r - 1 - τ a) := by
  let S₀ := (Σ a : A, Fin (r - 1 - τ a))
  have hdisj : Disjoint ((Sum.inl : V → V ⊕ S₀) '' V(H))
      ((Sum.inr : S₀ → V ⊕ S₀) '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨x, -, h⟩
    exact Sum.inl_ne_inr h.symm
  have h1 : ((Sum.inl : V → V ⊕ S₀) '' V(H)).ncard = H.order := by
    rw [Set.ncard_image_of_injective _ Sum.inl_injective, order_def]
  have h2 : ((Sum.inr : S₀ → V ⊕ S₀) '' Set.univ).ncard =
      ∑ a ∈ A, (r - 1 - τ a) := by
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card]
    change Fintype.card (Σ a : A, Fin (r - 1 - τ a)) = ∑ a ∈ A, (r - 1 - τ a)
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort A fun a ↦ r - 1 - τ a
  rw [order_def, hatchHypergraph_vertexSet]
  change (((Sum.inl : V → V ⊕ S₀) '' V(H)) ∪ ((Sum.inr : S₀ → V ⊕ S₀) '' Set.univ)).ncard = _
  rw [Set.ncard_union_eq hdisj (hV.image Sum.inl) ((Set.finite_univ).image Sum.inr), h1, h2]

private lemma altNum_hatchHypergraph_le {V C : Type*} {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (r : ℕ) (A : Finset C) (τ : C → ℕ) :
    altNum r (hatchHypergraph H r A τ) ≤ altNum r H := by
  obtain ⟨σ, hσ⟩ := exists_bijection_altNumAt_eq_altNum r hV
  let extra := Fintype.card (Σ a : A, Fin (r - 1 - τ a))
  have hord : (hatchHypergraph H r A τ).order = H.order + extra := by
    rw [hatchHypergraph_order hV]
    dsimp only [extra]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    congr 1
    exact (Finset.sum_coe_sort A fun a ↦ r - 1 - τ a).symm
  let eExt : Fin extra ≃ (Σ a : A, Fin (r - 1 - τ a)) := (Fintype.equivFin _).symm
  let τMap : Fin (hatchHypergraph H r A τ).order → V ⊕ (Σ a : A, Fin (r - 1 - τ a)) :=
    fun i ↦
      if hi : i.1 < extra then Sum.inr (eExt ⟨i.1, hi⟩)
      else Sum.inl (σ ⟨i.1 - extra, by omega⟩).1
  have hτ_inj : Function.Injective τMap := by
    intro i₁ i₂ heq
    dsimp only [τMap] at heq
    by_cases h₁ : i₁.1 < extra <;> by_cases h₂ : i₂.1 < extra
    · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)] at heq
      have hval : (⟨i₁.1, h₁⟩ : Fin extra) = ⟨i₂.1, h₂⟩ := eExt.injective (Sum.inr.inj heq)
      have hv := congrArg Fin.val hval
      dsimp only at hv
      exact Fin.ext hv
    · rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_right_of_eq_false (eq_false h₂)] at heq
      exact (Sum.inr_ne_inl heq).elim
    · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)] at heq
      exact (Sum.inl_ne_inr heq).elim
    · rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂)] at heq
      have hσ_eq : (⟨i₁.1 - extra, by omega⟩ : Fin H.order) = ⟨i₂.1 - extra, by omega⟩ :=
        σ.injective (Subtype.ext (Sum.inl.inj heq))
      have hsub := congrArg Fin.val hσ_eq
      dsimp only at hsub
      exact Fin.ext (by omega)
  have hτ_range : Set.range τMap ⊆ V(hatchHypergraph H r A τ) := by
    rintro _ ⟨i, rfl⟩
    dsimp only [τMap]
    split_ifs with hi
    · exact Or.inr ⟨eExt ⟨i.1, hi⟩, Set.mem_univ _, rfl⟩
    · exact Or.inl ⟨(σ ⟨i.1 - extra, by omega⟩).1, (σ ⟨i.1 - extra, by omega⟩).2, rfl⟩
  have halt_le_at : altNum r (hatchHypergraph H r A τ) ≤
      altNumAt r (hatchHypergraph H r A τ) τMap :=
    altNum_le_altNumAt r hτ_inj hτ_range
  refine halt_le_at.trans ?_
  rw [altNumAt_def]
  have h0_mem : (0 : ZpVec r (hatchHypergraph H r A τ).order) ∈
      {X : ZpVec r (hatchHypergraph H r A τ).order |
        ∀ ε : Multiplicative (ZMod r),
          E((hatchHypergraph H r A τ).induce (τMap '' ZpVec.levelSet X ε)) = ∅} := by
    intro ε
    rw [ZpVec.levelSet_zero, Set.image_empty, Set.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_induce_edgeSet_iff] at hS
    rcases mem_hatchHypergraph_edgeSet_iff.mp hS.1 with ⟨e, he, rfl⟩ | ⟨x, rfl⟩
    · have hS0 : Sum.inl '' e = ∅ := Set.subset_empty_iff.mp hS.2
      rw [Set.image_eq_empty] at hS0
      exact (hasNonemptyEdges_iff_empty_notMem.mp hne) (hS0 ▸ he)
    · exact Set.singleton_ne_empty (Sum.inr x) (Set.subset_empty_iff.mp hS.2)
  refine csSup_le ⟨0, 0, h0_mem, ZpVec.alt_zero⟩ ?_
  rintro _ ⟨X, hX, rfl⟩
  have hX_ext : ∀ i : Fin (hatchHypergraph H r A τ).order, i.1 < extra → X i = 0 := by
    intro i hi
    by_contra hnz
    let ε := WithZero.unzero hnz
    have hi_mem : i ∈ ZpVec.levelSet X ε := (WithZero.coe_unzero hnz).symm
    have hτi : τMap i = Sum.inr (eExt ⟨i.1, hi⟩) := by
      dsimp only [τMap]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hsing : ({Sum.inr (eExt ⟨i.1, hi⟩)} : Set _) ∈
        E((hatchHypergraph H r A τ).induce (τMap '' ZpVec.levelSet X ε)) := by
      refine mem_induce_edgeSet_iff.mpr ⟨?_, ?_⟩
      · exact mem_hatchHypergraph_edgeSet_iff.mpr (Or.inr ⟨eExt ⟨i.1, hi⟩, rfl⟩)
      · rintro _ rfl
        exact ⟨i, hi_mem, hτi⟩
    rw [hX ε] at hsing
    exact hsing
  let X₀ : ZpVec r H.order := fun j ↦ X ⟨extra + j.1, by omega⟩
  have hX₀_empty : ∀ ε : Multiplicative (ZMod r),
      E(H.induce ((Subtype.val ∘ σ) '' ZpVec.levelSet X₀ ε)) = ∅ := by
    intro ε
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_induce_edgeSet_iff] at he
    have hsub : Sum.inl '' e ⊆ τMap '' ZpVec.levelSet X ε := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, hj, hσj⟩ := he.2 hv
      have hj' : ⟨extra + j.1, by omega⟩ ∈ ZpVec.levelSet X ε := hj
      have hτj : τMap ⟨extra + j.1, by omega⟩ = Sum.inl v := by
        dsimp only [τMap]
        have hnot : ¬ extra + j.1 < extra := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have hidx : (⟨(extra + j.1) - extra, by omega⟩ : Fin H.order) = j := by
          ext; dsimp; omega
        rw [hidx]
        exact congrArg Sum.inl hσj
      exact ⟨⟨extra + j.1, by omega⟩, hj', hτj⟩
    have hmem_ind : Sum.inl '' e ∈
        E((hatchHypergraph H r A τ).induce (τMap '' ZpVec.levelSet X ε)) :=
      mem_induce_edgeSet_iff.mpr
        ⟨mem_hatchHypergraph_edgeSet_iff.mpr (Or.inl ⟨e, he.1, rfl⟩), hsub⟩
    rw [hX ε] at hmem_ind
    exact hmem_ind
  have halt_le_X₀ : ZpVec.alt X ≤ ZpVec.alt X₀ := by
    obtain ⟨idx, hidx⟩ := ZpVec.exists_isAlternatingSubseq_alt X
    have hge_extra : ∀ k : Fin (ZpVec.alt X), extra ≤ (idx k).1 := by
      intro k
      by_contra hlt
      exact (hidx.2.1 k) (hX_ext (idx k) (by omega))
    let idx₀ : Fin (ZpVec.alt X) → Fin H.order := fun k ↦
      ⟨(idx k).1 - extra, by
        have hge := hge_extra k
        have hidx_lt : (idx k).1 < H.order + extra := hord ▸ (idx k).2
        omega⟩
    refine ZpVec.le_alt_of_isAlternatingSubseq (idx := idx₀) ⟨?_, ?_, ?_⟩
    · intro a b hab
      have hlt : (idx a).1 < (idx b).1 := hidx.1 hab
      have ha := hge_extra a
      exact Fin.lt_def.mpr (by dsimp [idx₀]; omega)
    · intro k
      have hk := hge_extra k
      have hfin : (⟨extra + (idx₀ k).1, by omega⟩ :
          Fin (hatchHypergraph H r A τ).order) = idx k := by
        ext; dsimp [idx₀]; omega
      dsimp only [X₀]
      rw [hfin]
      exact hidx.2.1 k
    · intro k hk
      have hk1 := hge_extra k
      have hk2 := hge_extra ⟨k.1 + 1, hk⟩
      have hfin1 : (⟨extra + (idx₀ k).1, by omega⟩ :
          Fin (hatchHypergraph H r A τ).order) = idx k := by
        ext; dsimp [idx₀]; omega
      have hfin2 : (⟨extra + (idx₀ ⟨k.1 + 1, hk⟩).1, by omega⟩ :
          Fin (hatchHypergraph H r A τ).order) = idx ⟨k.1 + 1, hk⟩ := by
        ext; dsimp [idx₀]; omega
      dsimp only [X₀]
      rw [hfin1, hfin2]
      exact hidx.2.2 k hk
  exact halt_le_X₀.trans ((alt_le_altNumAt_of_induce_empty hX₀_empty).trans_eq hσ)

/-- Any `(A, τ)`-matching coloring of `H` extends to a proper `|A|`-coloring of the `r`-uniform
Kneser hypergraph `KG^r(hatchHypergraph H r A τ)`. -/
lemma chromaticNum_kneser_hatchHypergraph_le {V C : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) {A : Finset C} {τ : C → ℕ} (hτ : IsColorFreq r τ)
    {c : E(H) → C} (hc : IsMatchingColoring H (A : Set C) τ c) :
    ((hatchHypergraph H r A τ).kneserHypergraph r).chromaticNumber ≤ (A.card : ℕ∞) := by
  classical
  have hc' : ∀ S : E(hatchHypergraph H r A τ), ∃ a ∈ A,
      (∀ e (he : e ∈ E(H)), Sum.inl '' e = S.1 → c ⟨e, he⟩ = a) ∧
      (∀ x : Σ a : A, Fin (r - 1 - τ a), ({Sum.inr x} : Set _) = S.1 → x.1.1 = a) := by
    intro S
    rcases mem_hatchHypergraph_edgeSet_iff.mp S.2 with ⟨e, he, heq⟩ | ⟨x, heq⟩
    · refine ⟨c ⟨e, he⟩, (isMatchingColoring_iff.mp hc).1 ⟨e, he⟩, ?_, ?_⟩
      · intro e' he' heq'
        have hinj : e' = e := Set.image_injective.mpr Sum.inl_injective (heq'.trans heq.symm)
        subst hinj
        rfl
      · intro x hx
        exfalso
        have hmem : Sum.inr x ∈ Sum.inl '' e := by
          rw [heq, ← hx]
          exact Set.mem_singleton _
        obtain ⟨v, -, hv⟩ := hmem
        exact Sum.inl_ne_inr hv
    · refine ⟨x.1.1, x.1.2, ?_, ?_⟩
      · intro e _ he'
        exfalso
        have hmem : Sum.inr x ∈ Sum.inl '' e := by
          rw [he', ← heq]
          exact Set.mem_singleton _
        obtain ⟨v, -, hv⟩ := hmem
        exact Sum.inl_ne_inr hv
      · intro x' hx'
        have hsing : ({Sum.inr x'} : Set _) = {Sum.inr x} := hx'.trans heq.symm
        have hxr : Sum.inr x' = (Sum.inr x : V ⊕ (Σ a : A, Fin (r - 1 - τ a))) :=
          Set.singleton_eq_singleton_iff.mp hsing
        have hx_eq : x' = x := Sum.inr.inj hxr
        rw [hx_eq]
  let cHat : V((hatchHypergraph H r A τ).kneserHypergraph r) → C := fun S ↦ (hc' S).choose
  have hcHat_mem : ∀ S, cHat S ∈ A := fun S ↦ (hc' S).choose_spec.1
  have hcHat_inl : ∀ {S : E(hatchHypergraph H r A τ)} {e : Set V} (he : e ∈ E(H)),
      Sum.inl '' e = S.1 → cHat S = c ⟨e, he⟩ := fun {S e} he heq ↦
    ((hc' S).choose_spec.2.1 e he heq).symm
  have hcHat_inr : ∀ {S : E(hatchHypergraph H r A τ)} {x : Σ a : A, Fin (r - 1 - τ a)},
      ({Sum.inr x} : Set _) = S.1 → cHat S = x.1.1 := fun {S x} heq ↦
    ((hc' S).choose_spec.2.2 x heq).symm
  let k := A.card
  let eA : A ≃ Fin k := Fintype.equivFinOfCardEq (by simp [k])
  let cFin : V((hatchHypergraph H r A τ).kneserHypergraph r) → Fin k := fun S ↦
    eA ⟨cHat S, hcHat_mem S⟩
  have hcFin : ((hatchHypergraph H r A τ).kneserHypergraph r).Colorable k := by
    refine Hypergraph.colorable_iff.mpr ⟨cFin, fun M hM ↦ ?_⟩
    rw [Hypergraph.mem_kneserHypergraph_edgeSet_iff] at hM
    obtain ⟨hM_sub, hM_fin, hM_card, hM_disj⟩ := hM
    obtain ⟨S₀, hS₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.ncard ≠ 0)
    let a₀ : C := cHat ⟨S₀, hM_sub hS₀⟩
    have ha₀ : a₀ ∈ A := hcHat_mem ⟨S₀, hM_sub hS₀⟩
    by_contra hno
    push Not at hno
    have hmono : ∀ S ∈ M, ∀ hS : S ∈ E(hatchHypergraph H r A τ), cHat ⟨S, hS⟩ = a₀ := by
      intro S hSM hS
      have heq := hno ⟨S, hS⟩ hSM ⟨S₀, hM_sub hS₀⟩ hS₀
      exact congrArg Subtype.val (eA.injective heq)
    let M₁ : Set (Set V) := {e ∈ E(H) | Sum.inl '' e ∈ M}
    let M₂ : Set (Σ a : A, Fin (r - 1 - τ a)) := {x | ({Sum.inr x} : Set _) ∈ M}
    have hM₁_match : H.IsMatching M₁ := by
      rw [isMatching_iff]
      refine ⟨fun e he ↦ he.1, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      have hinl_inj : Function.Injective
          (Sum.inl : V → V ⊕ (Σ a : A, Fin (r - 1 - τ a))) := Sum.inl_injective
      have hne_img : Sum.inl '' e₁ ≠ Sum.inl '' e₂ := fun heq ↦
        hne ((Set.image_injective.mpr hinl_inj) heq)
      have hdisj := hM_disj he₁.2 he₂.2 hne_img
      rw [Set.disjoint_left] at hdisj ⊢
      intro v hv₁ hv₂
      exact hdisj ⟨v, hv₁, rfl⟩ ⟨v, hv₂, rfl⟩
    have hM₁_inj : Set.InjOn (fun e : Set V ↦ Sum.inl '' e) M₁ := fun e₁ _ e₂ _ heq ↦
      (Set.image_injective.mpr (Sum.inl_injective :
        Function.Injective (Sum.inl : V → V ⊕ (Σ a : A, Fin (r - 1 - τ a))))) heq
    have hM₂_inj : Set.InjOn
        (fun x : Σ a : A, Fin (r - 1 - τ a) ↦ ({Sum.inr x} : Set (V ⊕ _))) M₂ :=
      fun x₁ _ x₂ _ heq ↦
        (Sum.inr.inj (Set.singleton_eq_singleton_iff.mp heq) : x₁ = x₂)
    let img₁ : Set (Set (V ⊕ (Σ a : A, Fin (r - 1 - τ a)))) :=
      (fun e : Set V ↦ Sum.inl '' e) '' M₁
    let img₂ : Set (Set (V ⊕ (Σ a : A, Fin (r - 1 - τ a)))) :=
      (fun x : Σ a : A, Fin (r - 1 - τ a) ↦ ({Sum.inr x} : Set _)) '' M₂
    have himg_disj : Disjoint img₁ img₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨e, -, rfl⟩ ⟨x, -, hx⟩
      dsimp only at hx
      have hmem : Sum.inr x ∈ Sum.inl '' e := by
        rw [← hx]
        exact Set.mem_singleton (Sum.inr x)
      obtain ⟨v, -, hv⟩ := hmem
      exact Sum.inl_ne_inr hv
    have himg_union : img₁ ∪ img₂ = M := by
      ext S
      constructor
      · rintro (⟨e, heM₁, rfl⟩ | ⟨x, hxM₂, rfl⟩)
        · exact heM₁.2
        · exact hxM₂
      · intro hSM
        rcases mem_hatchHypergraph_edgeSet_iff.mp (hM_sub hSM) with ⟨e, he, rfl⟩ | ⟨x, rfl⟩
        · exact Or.inl ⟨e, ⟨he, hSM⟩, rfl⟩
        · exact Or.inr ⟨x, hSM, rfl⟩
    have himg₁_fin : img₁.Finite := hM_fin.subset (himg_union ▸ Set.subset_union_left)
    have himg₂_fin : img₂.Finite := hM_fin.subset (himg_union ▸ Set.subset_union_right)
    have hM₁_fin : M₁.Finite := himg₁_fin.of_finite_image hM₁_inj
    have hM₂_fin : M₂.Finite := himg₂_fin.of_finite_image hM₂_inj
    have hM₁_card_le : M₁.ncard ≤ τ a₀ := by
      by_contra hgt
      have hle : τ a₀ + 1 ≤ M₁.ncard := by omega
      obtain ⟨N, hN_sub, hN_card⟩ := Set.exists_subset_card_eq hle
      have hN_match : IsSizeMatching H (τ a₀ + 1) N :=
        ⟨hM₁_match.subset hN_sub, hM₁_fin.subset hN_sub, hN_card⟩
      refine (isMatchingColoring_iff.mp hc).2 a₀ ha₀ ⟨N, hN_match, ?_⟩
      intro e he heN
      have heM₁ := hN_sub heN
      have hS := hmono (Sum.inl '' e) heM₁.2 (hM_sub heM₁.2)
      exact (hcHat_inl he rfl).symm.trans hS
    have hM₂_sub : M₂ ⊆ {x : Σ a : A, Fin (r - 1 - τ a) | x.1.1 = a₀} := by
      intro x hxM₂
      have hS := hmono {Sum.inr x} hxM₂ (hM_sub hxM₂)
      exact (hcHat_inr rfl).symm.trans hS
    have hM₂_card_le : M₂.ncard ≤ r - 1 - τ a₀ := by
      let fib : Fin (r - 1 - τ a₀) → (Σ a : A, Fin (r - 1 - τ a)) := fun k ↦ ⟨⟨a₀, ha₀⟩, k⟩
      have hsub_fib : M₂ ⊆ Set.range fib := by
        intro x hx
        obtain ⟨⟨a, ha⟩, idx⟩ := x
        have hxa : a = a₀ := hM₂_sub hx
        subst hxa
        exact ⟨idx, rfl⟩
      have hfib_inj : Function.Injective fib := fun k₁ k₂ heq ↦ by
        exact eq_of_heq (Sigma.ext_iff.mp heq).2
      calc
        M₂.ncard ≤ (Set.range fib).ncard := Set.ncard_le_ncard hsub_fib (Set.toFinite _)
        _ = r - 1 - τ a₀ := by
          rw [Set.ncard_range_of_injective hfib_inj, Nat.card_fin]
    have hsum_card : M₁.ncard + M₂.ncard = M.ncard := by
      rw [← hM₁_inj.ncard_image, ← hM₂_inj.ncard_image]
      change img₁.ncard + img₂.ncard = M.ncard
      rw [← Set.ncard_union_eq himg_disj himg₁_fin himg₂_fin, himg_union]
    have hτa₀_lt : τ a₀ < r := isColorFreq_iff.mp hτ a₀
    omega
  exact hcFin.chromaticNumber_le

end HatchHypergraphConstruction

section MatchingChromaticMainTheorems

private lemma sum_ge_order_sub_altNum_of_isMatchingColoring {V C : Type*} {r : ℕ} (hr : 2 ≤ r)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {A : Finset C} {c : E(H) → C}
    (hc : IsMatchingColoring H (A : Set C) τ c) :
    H.order - altNum r H ≤ ∑ a ∈ A, τ a := by
  have hchr_le :
      ((hatchHypergraph H r A τ).kneserHypergraph r).chromaticNumber ≤ (A.card : ℕ∞) :=
    chromaticNum_kneser_hatchHypergraph_le hr hτ hc
  have hchr_ge := chromaticNum_kneserHypergraph_ge r hr (hatchHypergraph H r A τ)
    (finite_hatchHypergraph_vertexSet hV r A τ) (hatchHypergraph_hasNonemptyEdges hne r A τ)
  have hdiv_le : (((hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ)) +
      (r - 1) - 1) / (r - 1) ≤ A.card := by
    exact_mod_cast hchr_ge.trans hchr_le
  have hr1 : 1 ≤ r - 1 := by omega
  have hlt : (hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ) +
      (r - 1) - 1 < (r - 1) * (A.card + 1) := by
    have hdiv_lt : ((hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ) +
        (r - 1) - 1) / (r - 1) < A.card + 1 := by omega
    calc
      (hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ) + (r - 1) - 1 <
          (r - 1) * (((hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ) +
            (r - 1) - 1) / (r - 1) + 1) := Nat.lt_mul_div_succ _ hr1
      _ ≤ (r - 1) * (A.card + 1) := Nat.mul_le_mul_left (r - 1) hdiv_lt
  rw [Nat.mul_succ] at hlt
  have hdiff_le : (hatchHypergraph H r A τ).order - altNum r (hatchHypergraph H r A τ) ≤
      (r - 1) * A.card := by omega
  have hord := hatchHypergraph_order hV r A τ
  have halt := altNum_hatchHypergraph_le hV hne r A τ
  have hsum_id : (∑ a ∈ A, τ a) + (∑ a ∈ A, (r - 1 - τ a)) = (r - 1) * A.card := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ a ∈ A, τ a + (r - 1 - τ a) = r - 1 := fun a _ ↦ by
      have := isColorFreq_iff.mp hτ a
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Alternation-number lower bound for matching chromatic number.**
For every integer `r ≥ 2`, color type `C`, `r`-color-frequency mapping `τ : C → ℕ`, and hypergraph
`H` with `V(H).Finite` and `H.HasNonemptyEdges`, `matchingChromaticNum τ H` is at least the minimum
cardinality of a finite subset `A : Finset C` with `H.order - altNum r H ≤ ∑ a ∈ A, τ a` (`⊤` if
no such `A` exists). -/
theorem matchingChromaticNum_ge {V C : Type*} {r : ℕ} (hr : 2 ≤ r) {τ : C → ℕ}
    (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C | H.order - altNum r H ≤ ∑ a ∈ A, τ a}) ≤ matchingChromaticNum τ H := by
  refine le_sInf ?_
  rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
  exact sInf_le ⟨A, sum_ge_order_sub_altNum_of_isMatchingColoring hr hτ hV hne hc, rfl⟩

/-- **Alternation-number lower bound for τ-admissible hypergraphs.**
When `H` is `τ`-admissible (`V(H).Finite`, `H.HasNonemptyEdges`, `hr : 2 ≤ r`), there exists a
finite subset `B : Finset C` satisfying `H.order - altNum r H ≤ ∑ b ∈ B, τ b`, and
`matchingChromaticNum τ H` is at least the minimum cardinality of such a finite subset `A`. -/
theorem matchingChromaticNum_ge_of_isTauAdmissible {V C : Type*} {r : ℕ} (hr : 2 ≤ r)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hadm : IsTauAdmissible τ H) :
    (∃ B : Finset C, H.order - altNum r H ≤ ∑ b ∈ B, τ b) ∧
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | H.order - altNum r H ≤ ∑ a ∈ A, τ a}) ≤ matchingChromaticNum τ H := by
  refine ⟨?_, matchingChromaticNum_ge hr hτ hV hne⟩
  obtain ⟨B, _, -, hc, -⟩ := exists_min_isMatchingColoring_of_isTauAdmissible hadm
  exact ⟨B, sum_ge_order_sub_altNum_of_isMatchingColoring hr hτ hV hne hc⟩

/-- **Constant-frequency Kneser specialization.**
For `C := ℕ` and the constant `r`-color-frequency mapping `τ _ := r - 1` (`2 ≤ r`),
`matchingChromaticNum τ H = (H.kneserHypergraph r).chromaticNumber` and the minimum cardinality of
a finite `A ⊆ ℕ` with `H.order - altNum r H ≤ ∑ a ∈ A, τ a` equals
`⌈(H.order - altNum r H) / (r - 1)⌉`. -/
theorem remark_kneser_special_case {V : Type*} {r : ℕ} (hr : 2 ≤ r) (H : Hypergraph V) :
    matchingChromaticNum (fun _ : ℕ ↦ r - 1) H = (H.kneserHypergraph r).chromaticNumber ∧
      sInf ((fun A : Finset ℕ ↦ (A.card : ℕ∞)) ''
        {A : Finset ℕ | H.order - altNum r H ≤ ∑ _ ∈ A, (r - 1)}) =
        (((H.order - altNum r H) + (r - 1) - 1) / (r - 1) : ℕ∞) :=
  ⟨matchingChromaticNum_const_nat_eq_chromaticNum_kneser hr H,
    (nat_ceil_div_eq_sInf_finset_card (by omega : 1 ≤ r - 1)).symm⟩

/-- **Alishahi–Hajiabolhassan lower bound via matching chromaticity.**
Derives the alternation-number lower bound on `(H.kneserHypergraph r).chromaticNumber` from
`matchingChromaticNum_ge` by taking `C := ℕ` and the constant color-frequency mapping
`τ _ := r - 1`. -/
theorem chromaticNum_kneserHypergraph_ge_of_matching {V : Type*} {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    (((H.order - altNum r H) + (r - 1) - 1) / (r - 1) : ℕ∞) ≤
      (H.kneserHypergraph r).chromaticNumber := by
  have hτ : IsColorFreq r (fun _ : ℕ ↦ r - 1) := fun _ ↦ Nat.sub_lt (by omega) zero_lt_one
  have hge := matchingChromaticNum_ge hr hτ hV hne
  obtain ⟨hchi, hmin⟩ := remark_kneser_special_case hr H
  rwa [hchi, hmin] at hge

/-- **Nonempty-palette alternation-number lower bound.**
When `E(H).Nonempty`, `V(H).Finite`, and `H.HasNonemptyEdges`, `matchingChromaticNum τ H` is at
least the minimum cardinality over *nonempty* finite subsets `A : Finset C` satisfying
`H.order - altNum r H ≤ ∑ a ∈ A, τ a`. -/
theorem matchingChromaticNum_ge_nonempty {V C : Type*} {r : ℕ} (hr : 2 ≤ r) {τ : C → ℕ}
    (hτ : IsColorFreq r τ) {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (hE : E(H).Nonempty) :
    sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
      {A : Finset C | A.Nonempty ∧ H.order - altNum r H ≤ ∑ a ∈ A, τ a}) ≤
        matchingChromaticNum τ H := by
  refine le_sInf ?_
  rintro _ ⟨A, ⟨c, hc⟩, rfl⟩
  obtain ⟨e₀, he₀⟩ := hE
  have hA_ne : A.Nonempty := ⟨c ⟨e₀, he₀⟩, (isMatchingColoring_iff.mp hc).1 ⟨e₀, he₀⟩⟩
  exact sInf_le
    ⟨A, ⟨hA_ne, sum_ge_order_sub_altNum_of_isMatchingColoring hr hτ hV hne hc⟩, rfl⟩

end MatchingChromaticMainTheorems

end Papers.arxiv_2101_04701

end
