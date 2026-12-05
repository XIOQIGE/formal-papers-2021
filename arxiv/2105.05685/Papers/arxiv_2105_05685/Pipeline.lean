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

public import Papers.arxiv_2105_05685.MapNodes
public import Papers.arxiv_2105_05685.Rule2Loop
import Mathlib.Tactic

/-!
# Operational Deduction Rule 1, Coupled Closure, and Full Preprocessing Pipeline

Formalizes vertex-cardinality equality for topologically isomorphic trees (`TopoIso.card_eq`),
Operational Deduction Rule 1 (`findSingletonBag`, `applyRule1Loop`), coupled deduction closure
(`applyDeductionClosure`), the full 4-filter preprocessing pipeline (`runPreprocessing`), and
Proposition 1 cumulative `\textsc{MapNodes}` call counters (`applyRule1LoopCallCount`,
`applyDeductionClosureCallCount`, `runPreprocessingCallCount`), together with invariant
preservation, refutation soundness, saturation, end-to-end completion soundness, and the
linear call-count bound for Sections 2.1, 3.2, 3.4, 4.1, and 4.2 of Florian Ingels and Romain
Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"* (`arXiv:2105.05685v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.TopoIso.card_eq`
- `Papers.arxiv_2105_05685.findSingletonBag`,
  `Papers.arxiv_2105_05685.findSingletonBag_nil`,
  `Papers.arxiv_2105_05685.findSingletonBag_cons`,
  `Papers.arxiv_2105_05685.findSingletonBag_def`,
  `Papers.arxiv_2105_05685.findSingletonBag_eq_some`,
  `Papers.arxiv_2105_05685.findSingletonBag_eq_none_iff`
- `Papers.arxiv_2105_05685.applyRule1Loop`,
  `Papers.arxiv_2105_05685.applyRule1Loop_def`,
  `Papers.arxiv_2105_05685.applyRule1Loop_structInv`,
  `Papers.arxiv_2105_05685.applyRule1Loop_universalConsistent`,
  `Papers.arxiv_2105_05685.applyRule1Loop_execInv`,
  `Papers.arxiv_2105_05685.not_cipherIso_of_applyRule1Loop_eq_none`,
  `Papers.arxiv_2105_05685.applyRule1Loop_nodeBij_extends`,
  `Papers.arxiv_2105_05685.applyRule1Loop_collections_nil`,
  `Papers.arxiv_2105_05685.applyRule1Loop_no_singleton`,
  `Papers.arxiv_2105_05685.applyRule1LoopCallCount`,
  `Papers.arxiv_2105_05685.applyRule1LoopCallCount_def`,
  `Papers.arxiv_2105_05685.applyRule1LoopCallCount_eq_sub_of_some`,
  `Papers.arxiv_2105_05685.applyRule1LoopCallCount_le_unmappedNodes`
- `Papers.arxiv_2105_05685.applyDeductionClosure`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_def`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_structInv`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_universalConsistent`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_execInv`,
  `Papers.arxiv_2105_05685.not_cipherIso_of_applyDeductionClosure_eq_none`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_nodeBij_extends`,
  `Papers.arxiv_2105_05685.applyDeductionClosure_saturated`,
  `Papers.arxiv_2105_05685.applyDeductionClosureCallCount`,
  `Papers.arxiv_2105_05685.applyDeductionClosureCallCount_def`,
  `Papers.arxiv_2105_05685.applyDeductionClosureCallCount_eq_sub_of_some`,
  `Papers.arxiv_2105_05685.applyDeductionClosureCallCount_le_unmappedNodes`
- `Papers.arxiv_2105_05685.runPreprocessing`,
  `Papers.arxiv_2105_05685.runPreprocessing_def`,
  `Papers.arxiv_2105_05685.runPreprocessing_structInv`,
  `Papers.arxiv_2105_05685.runPreprocessing_universalConsistent`,
  `Papers.arxiv_2105_05685.runPreprocessing_execInv`,
  `Papers.arxiv_2105_05685.not_cipherIso_of_runPreprocessing_eq_none`,
  `Papers.arxiv_2105_05685.cipherIso_of_runPreprocessing_eq_some_complete`,
  `Papers.arxiv_2105_05685.runPreprocessingCallCount`,
  `Papers.arxiv_2105_05685.runPreprocessingCallCount_def`,
  `Papers.arxiv_2105_05685.runPreprocessingCallCount_eq_card_dom_of_some`,
  `Papers.arxiv_2105_05685.runPreprocessingCallCount_le_card`

## Source correspondence

Corresponds to `article.tex`:
- Section 2.1 (`def:isomtree`, lines 385–461): `TopoIso.card_eq`.
- Section 3.2 (`ss:bags`, `rule:mapping`, lines 682–684): `findSingletonBag` and `applyRule1Loop`.
- Section 3.4 (`ss:preprocessing`, lines 735–769): `applyDeductionClosure` (including
  `applyDeductionClosure_saturated`) and `runPreprocessing`.
- Section 4.1 (Proposition 1, lines 773–781): `applyRule1LoopCallCount`,
  `applyDeductionClosureCallCount`, and `runPreprocessingCallCount` (with
  `runPreprocessingCallCount_le_card`).
- Section 3.3 & Section 4.2 (lines 733, 824): `not_cipherIso_of_runPreprocessing_eq_none` and
  `cipherIso_of_runPreprocessing_eq_some_complete`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Topological Isomorphism Cardinality Equality (§2.1) -/

/-- Topologically isomorphic rooted trees have equal vertex cardinalities. -/
theorem TopoIso.card_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}
    (h : TopoIso T₁ T₂) : Fintype.card V₁ = Fintype.card V₂ := by
  obtain ⟨φ⟩ := (topoIso_def T₁ T₂).mp h
  exact Fintype.card_congr φ.toEquiv

/-! ### 2. Operational Deduction Rule 1 (`rule:mapping`, `article.tex:682–684`) -/

section OperationalRule1

variable {V₁ V₂ α₁ α₂ : Type*}

private theorem singletonBag_left_eq {B : Bag V₁ V₂} (h1 : B.left.card = 1) :
    B.left = {Classical.choose B.nonempty_left} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hu : Classical.choose B.nonempty_left ∈ ({a} : Finset V₁) :=
    ha ▸ Classical.choose_spec B.nonempty_left
  rw [Finset.mem_singleton] at hu; exact hu ▸ ha

private theorem singletonBag_right_eq {B : Bag V₁ V₂} (h1 : B.left.card = 1) :
    B.right = {Classical.choose B.nonempty_right} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (B.card_eq.symm.trans h1)
  have hv : Classical.choose B.nonempty_right ∈ ({b} : Finset V₂) :=
    hb ▸ Classical.choose_spec B.nonempty_right
  rw [Finset.mem_singleton] at hv; exact hv ▸ hb

private theorem singletonBag_consistent_apply {B : Bag V₁ V₂} {Φ : V₁ → V₂}
    (h1 : B.left.card = 1) (hB : B.ConsistentWith Φ) :
    Φ (Classical.choose B.nonempty_left) = Classical.choose B.nonempty_right :=
  Bag.apply_eq_of_singleton_consistent (singletonBag_left_eq h1) (singletonBag_right_eq h1) hB

/-- Find the first singleton bag `B` (`B.left.card = 1`) in a bag list (`rule:mapping`). -/
def findSingletonBag : List (Bag V₁ V₂) → Option (Bag V₁ V₂)
  | [] => none
  | B :: bs => if B.left.card = 1 then some B else findSingletonBag bs

@[simp]
theorem findSingletonBag_nil : findSingletonBag ([] : List (Bag V₁ V₂)) = none := by
  rw [findSingletonBag]

@[simp]
theorem findSingletonBag_cons (B : Bag V₁ V₂) (bs : List (Bag V₁ V₂)) :
    findSingletonBag (B :: bs) = if B.left.card = 1 then some B else findSingletonBag bs := by
  rw [findSingletonBag]

theorem findSingletonBag_def (bs : List (Bag V₁ V₂)) :
    findSingletonBag bs =
      match bs with
      | [] => none
      | B :: rest => if B.left.card = 1 then some B else findSingletonBag rest := by
  cases bs <;> simp

theorem findSingletonBag_eq_some :
    ∀ {bs : List (Bag V₁ V₂)} {B : Bag V₁ V₂},
      findSingletonBag bs = some B → B ∈ bs ∧ B.left.card = 1
  | [], _, h => by simp at h
  | B' :: bs, B, h => by
    rw [findSingletonBag_cons] at h
    split_ifs at h with h1
    · cases Option.some.inj h; exact ⟨List.mem_cons_self, h1⟩
    · obtain ⟨hmem, hB1⟩ := findSingletonBag_eq_some h
      exact ⟨List.mem_cons_of_mem B' hmem, hB1⟩

theorem findSingletonBag_eq_none_iff :
    ∀ {bs : List (Bag V₁ V₂)}, findSingletonBag bs = none ↔ ∀ B ∈ bs, B.left.card ≠ 1
  | [] => by simp
  | B :: bs => by
    rw [findSingletonBag_cons]; split_ifs with h1 <;> simp [findSingletonBag_eq_none_iff, h1]

private theorem mem_leftBlocks_biUnion_of_mem_bags [DecidableEq V₁] {st : AlgoState V₁ V₂ α₁ α₂}
    {B : Bag V₁ V₂} (hB : B ∈ st.bags) {u : V₁} (hu : u ∈ B.left) :
    u ∈ st.leftBlocks.biUnion id := by
  rw [st.leftBlocks_biUnion_eq, Finset.mem_union]
  exact Or.inl (Finset.mem_biUnion.mpr ⟨B.left, List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨B, hB, rfl⟩), hu⟩)

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

private theorem notMem_dom_of_mem_bags {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    {B : Bag V₁ V₂} (hB : B ∈ st.bags) {u : V₁} (hu : u ∈ B.left) :
    u ∉ st.nodeBij.dom := by
  have hu_in := mem_leftBlocks_biUnion_of_mem_bags hB hu
  rw [hS.leftBlocks_biUnion, Finset.mem_sdiff] at hu_in; exact hu_in.2

/-- Exhaustive operational loop for Deduction Rule 1 (`rule:mapping`, `article.tex:682–684`). -/
noncomputable def applyRule1Loop (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match findSingletonBag st.bags with
  | none => some st
  | some B =>
    match mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => none
    | some st' =>
      if _hlt : unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij then
        applyRule1Loop T₁ T₂ st'
      else some st'
termination_by unmappedNodes st.nodeBij

/-- Unfold lemma `applyRule1Loop_def` for `applyRule1Loop`. -/
theorem applyRule1Loop_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyRule1Loop T₁ T₂ st =
      match findSingletonBag st.bags with
      | none => some st
      | some B =>
        match mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
            (Classical.choose B.nonempty_right) st with
        | none => none
        | some st' =>
          if _hlt : unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij then
            applyRule1Loop T₁ T₂ st'
          else some st' := by
  conv_lhs => rw [applyRule1Loop]
  cases findSingletonBag st.bags with
  | none => rfl
  | some B =>
    cases mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
      (Classical.choose B.nonempty_right) st <;> rfl

private theorem applyRule1Loop_ind {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (P : AlgoState V₁ V₂ α₁ α₂ → AlgoState V₁ V₂ α₁ α₂ → Prop)
    (hrefl : ∀ st, P st st)
    (htrans : ∀ st₁ st₂ st₃, P st₁ st₂ → P st₂ st₃ → P st₁ st₃)
    (hstep : ∀ st B st₁, findSingletonBag st.bags = some B →
      mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st = some st₁ → P st st₁) :
    ∀ st st', applyRule1Loop T₁ T₂ st = some st' → P st st' := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      unmappedNodes st.nodeBij = n → applyRule1Loop T₁ T₂ st = some st' → P st st' from
    fun st st' h ↦ this (unmappedNodes st.nodeBij) st st' rfl h
  intro n
  refine Nat.strong_induction_on n fun n ih st st' hn hloop ↦ ?_
  rw [applyRule1Loop_def] at hloop
  cases hfind : findSingletonBag st.bags with
  | none => simp only [hfind] at hloop; cases hloop; exact hrefl st
  | some B =>
    simp only [hfind] at hloop
    cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => simp only [hmap] at hloop; cases hloop
    | some st₁ =>
      simp only [hmap] at hloop
      have hp1 := hstep st B st₁ hfind hmap
      split_ifs at hloop with hlt
      · exact htrans st st₁ st' hp1 (ih (unmappedNodes st₁.nodeBij) (hn ▸ hlt) st₁ st' rfl hloop)
      · cases Option.some.inj hloop; exact hp1

/-- `applyRule1Loop` preserves `AlgoStructInv`. -/
theorem applyRule1Loop_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule1Loop T₁ T₂ st = some st') :
    AlgoStructInv T₁ T₂ st' :=
  applyRule1Loop_ind (fun s₁ s₂ ↦ AlgoStructInv T₁ T₂ s₁ → AlgoStructInv T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ hs ↦ h₂ (h₁ hs))
    (fun _ _ _ _ hmap hs ↦ mapNodes_structInv hs hmap) st st' h hS

/-- `applyRule1Loop` preserves `AlgoUniversalConsistent`. -/
theorem applyRule1Loop_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyRule1Loop T₁ T₂ st = some st') :
    AlgoUniversalConsistent T₁ T₂ st' :=
  applyRule1Loop_ind
    (fun s₁ s₂ ↦ AlgoUniversalConsistent T₁ T₂ s₁ → AlgoUniversalConsistent T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ hu ↦ h₂ (h₁ hu))
    (fun _ _B _ hfind hmap hu ↦
      have hB := findSingletonBag_eq_some hfind
      mapNodes_universalConsistent hu
        (fun φ ↦ singletonBag_consistent_apply hB.2 ((hu.consistent φ).bags_consistentWith hB.1))
        hmap)
    st st' h hU

/-- `applyRule1Loop` preserves `AlgoExecInv`. -/
theorem applyRule1Loop_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hE : AlgoExecInv T₁ T₂ st) (h : applyRule1Loop T₁ T₂ st = some st') :
    AlgoExecInv T₁ T₂ st' :=
  applyRule1Loop_ind (fun s₁ s₂ ↦ AlgoExecInv T₁ T₂ s₁ → AlgoExecInv T₁ T₂ s₂)
    (fun _ h ↦ h) (fun _ _ _ h₁ h₂ he ↦ h₂ (h₁ he))
    (fun _ _ _ _ hmap he ↦ mapNodes_execInv he hmap) st st' h hE

/-- Refutation soundness for `applyRule1Loop`. -/
theorem not_cipherIso_of_applyRule1Loop_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyRule1Loop T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  suffices ∀ (n : ℕ) (st : AlgoState V₁ V₂ α₁ α₂),
      unmappedNodes st.nodeBij = n → AlgoUniversalConsistent T₁ T₂ st →
      applyRule1Loop T₁ T₂ st = none → ¬CipherIso T₁ T₂ from
    this (unmappedNodes st.nodeBij) st rfl hU hnone
  intro n
  refine Nat.strong_induction_on n fun n ih st hn hU hloop ↦ ?_
  rw [applyRule1Loop_def] at hloop
  cases hfind : findSingletonBag st.bags with
  | none => simp only [hfind] at hloop; cases hloop
  | some B =>
    simp only [hfind] at hloop
    obtain ⟨hBmem, hB1⟩ := findSingletonBag_eq_some hfind
    have huv : ∀ φ : TreeCiphering T₁ T₂,
        φ (Classical.choose B.nonempty_left) = Classical.choose B.nonempty_right := fun φ ↦
      singletonBag_consistent_apply hB1 ((hU.consistent φ).bags_consistentWith hBmem)
    cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => exact not_cipherIso_of_mapNodes_eq_none hU huv hmap
    | some st₁ =>
      simp only [hmap] at hloop
      split_ifs at hloop with hlt
      exact ih (unmappedNodes st₁.nodeBij) (hn ▸ hlt) st₁ rfl
        (mapNodes_universalConsistent hU huv hmap) hloop

private theorem applyRule1Loop_extends_aux {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule1Loop T₁ T₂ st = some st') :
    PartialBijExt st.nodeBij st'.nodeBij ∧ PartialBijExt st.labelBij st'.labelBij ∧
      (st.collections = [] → st'.collections = []) :=
  applyRule1Loop_ind
    (fun s₁ s₂ ↦ PartialBijExt s₁.nodeBij s₂.nodeBij ∧ PartialBijExt s₁.labelBij s₂.labelBij ∧
      (s₁.collections = [] → s₂.collections = []))
    (fun _ ↦ ⟨PartialBijExt.refl _, PartialBijExt.refl _, fun h ↦ h⟩)
    (fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun hc ↦ h₂.2.2 (h₁.2.2 hc)⟩)
    (fun _ _ _ _ hmap ↦ have hm := mapNodes_extends hmap; ⟨hm.1, hm.2.1, hm.2.2.2.2⟩)
    st st' h

/-- Monotonicity of `nodeBij` across `applyRule1Loop`: `st'.nodeBij` extends `st.nodeBij`. -/
theorem applyRule1Loop_nodeBij_extends {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule1Loop T₁ T₂ st = some st') :
    st.nodeBij.dom ⊆ st'.nodeBij.dom ∧
      ∀ (x : V₁) (hx : x ∈ st.nodeBij.dom) (hx' : x ∈ st'.nodeBij.dom),
        st'.nodeBij.apply x hx' = st.nodeBij.apply x hx :=
  ⟨(applyRule1Loop_extends_aux h).1.dom_subset,
    fun _ hx hx' ↦ (applyRule1Loop_extends_aux h).1.apply_eq hx hx'⟩

/-- `applyRule1Loop` preserves emptiness of `collections`. -/
theorem applyRule1Loop_collections_nil {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyRule1Loop T₁ T₂ st = some st')
    (hcol : st.collections = []) : st'.collections = [] :=
  (applyRule1Loop_extends_aux h).2.2 hcol

/-- Saturation of Deduction Rule 1: no singleton bag remains in `st'.bags`. -/
theorem applyRule1Loop_no_singleton {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule1Loop T₁ T₂ st = some st') :
    findSingletonBag st'.bags = none := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      unmappedNodes st.nodeBij = n → AlgoStructInv T₁ T₂ st →
      applyRule1Loop T₁ T₂ st = some st' → findSingletonBag st'.bags = none from
    this (unmappedNodes st.nodeBij) st st' rfl hS h
  intro n
  refine Nat.strong_induction_on n fun n ih st st' hn hS hloop ↦ ?_
  rw [applyRule1Loop_def] at hloop
  cases hfind : findSingletonBag st.bags with
  | none => simp only [hfind] at hloop; cases hloop; exact hfind
  | some B =>
    simp only [hfind] at hloop
    obtain ⟨hBmem, _⟩ := findSingletonBag_eq_some hfind
    have hu : Classical.choose B.nonempty_left ∉ st.nodeBij.dom :=
      notMem_dom_of_mem_bags hS hBmem (Classical.choose_spec B.nonempty_left)
    cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => simp only [hmap] at hloop; cases hloop
    | some st₁ =>
      simp only [hmap] at hloop
      have hlt := (mapNodes_extends hmap).2.2.2.1 hu
      simp only [hlt, ↓reduceDIte] at hloop
      exact ih (unmappedNodes st₁.nodeBij) (hn ▸ hlt) st₁ st' rfl
        (mapNodes_structInv hS hmap) hloop

private theorem notMem_dom_of_findSingletonBag {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) {B : Bag V₁ V₂} (hfind : findSingletonBag st.bags = some B) :
    Classical.choose B.nonempty_left ∉ st.nodeBij.dom :=
  notMem_dom_of_mem_bags hS (findSingletonBag_eq_some hfind).1
    (Classical.choose_spec B.nonempty_left)

/-- Cumulative `\textsc{MapNodes}` call counter across `applyRule1Loop`
(Proposition 1, `article.tex:773–781`). -/
noncomputable def applyRule1LoopCallCount (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : ℕ :=
  match findSingletonBag st.bags with
  | none => 0
  | some B =>
    let c := mapNodesCallCount T₁ T₂ (Classical.choose B.nonempty_left)
      (Classical.choose B.nonempty_right) st
    match mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => c
    | some st' =>
      if _hlt : unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij then
        c + applyRule1LoopCallCount T₁ T₂ st'
      else c
termination_by unmappedNodes st.nodeBij

/-- Unfold lemma `applyRule1LoopCallCount_def` for `applyRule1LoopCallCount`. -/
theorem applyRule1LoopCallCount_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyRule1LoopCallCount T₁ T₂ st =
      match findSingletonBag st.bags with
      | none => 0
      | some B =>
        let c := mapNodesCallCount T₁ T₂ (Classical.choose B.nonempty_left)
          (Classical.choose B.nonempty_right) st
        match mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
            (Classical.choose B.nonempty_right) st with
        | none => c
        | some st' =>
          if _hlt : unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij then
            c + applyRule1LoopCallCount T₁ T₂ st'
          else c := by
  conv_lhs => rw [applyRule1LoopCallCount]
  cases findSingletonBag st.bags with
  | none => rfl
  | some B =>
    cases mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
      (Classical.choose B.nonempty_right) st <;> rfl

/-- Exact cumulative `\textsc{MapNodes}` call count for a successful `applyRule1Loop`. -/
theorem applyRule1LoopCallCount_eq_sub_of_some {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyRule1Loop T₁ T₂ st = some st') :
    applyRule1LoopCallCount T₁ T₂ st =
      unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      unmappedNodes st.nodeBij = n → AlgoStructInv T₁ T₂ st →
      applyRule1Loop T₁ T₂ st = some st' →
      applyRule1LoopCallCount T₁ T₂ st =
        unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij from
    this (unmappedNodes st.nodeBij) st st' rfl hS h
  intro n
  refine Nat.strong_induction_on n fun n ih st st' hn hS hloop ↦ ?_
  rw [applyRule1Loop_def] at hloop
  rw [applyRule1LoopCallCount_def]
  cases hfind : findSingletonBag st.bags with
  | none =>
    simp only [hfind] at hloop ⊢
    cases Option.some.inj hloop
    exact (Nat.sub_self _).symm
  | some B =>
    simp only [hfind] at hloop ⊢
    have hu := notMem_dom_of_findSingletonBag hS hfind
    cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => simp only [hmap] at hloop; cases hloop
    | some st₁ =>
      simp only [hmap] at hloop ⊢
      have hlt : unmappedNodes st₁.nodeBij < unmappedNodes st.nodeBij :=
        (mapNodes_extends hmap).2.2.2.1 hu
      simp only [hlt, ↓reduceDIte] at hloop ⊢
      have hc := mapNodesCallCount_eq_sub_of_some hu hmap
      have hrec := ih (unmappedNodes st₁.nodeBij) (hn ▸ hlt) st₁ st' rfl
        (mapNodes_structInv hS hmap) hloop
      have hle' : unmappedNodes st'.nodeBij ≤ unmappedNodes st₁.nodeBij := by
        rw [unmappedNodes_def, unmappedNodes_def]
        exact Nat.sub_le_sub_left
          (Finset.card_le_card (applyRule1Loop_nodeBij_extends hloop).1) _
      omega

/-- **Proposition 1** (`article.tex:773–781`, unmapped-nodes bound across `applyRule1Loop`). -/
theorem applyRule1LoopCallCount_le_unmappedNodes {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st) :
    applyRule1LoopCallCount T₁ T₂ st ≤ unmappedNodes st.nodeBij := by
  suffices ∀ (n : ℕ) (st : AlgoState V₁ V₂ α₁ α₂),
      unmappedNodes st.nodeBij = n → AlgoStructInv T₁ T₂ st →
      applyRule1LoopCallCount T₁ T₂ st ≤ unmappedNodes st.nodeBij from
    this (unmappedNodes st.nodeBij) st rfl hS
  intro n
  refine Nat.strong_induction_on n fun n ih st hn hS ↦ ?_
  rw [applyRule1LoopCallCount_def]
  cases hfind : findSingletonBag st.bags with
  | none => dsimp only; exact Nat.zero_le _
  | some B =>
    dsimp only
    have hu := notMem_dom_of_findSingletonBag hS hfind
    cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
        (Classical.choose B.nonempty_right) st with
    | none => dsimp only; exact mapNodesCallCount_le_unmappedNodes T₁ T₂ _ _ st hu
    | some st₁ =>
      dsimp only
      have hlt : unmappedNodes st₁.nodeBij < unmappedNodes st.nodeBij :=
        (mapNodes_extends hmap).2.2.2.1 hu
      simp only [hlt, ↓reduceDIte]
      have hc := mapNodesCallCount_eq_sub_of_some hu hmap
      have hrec := ih (unmappedNodes st₁.nodeBij) (hn ▸ hlt) st₁ rfl
        (mapNodes_structInv hS hmap)
      omega

end OperationalRule1

/-! ### 3. Coupled Closure (`applyDeductionClosure`) & Full Pipeline (`runPreprocessing`) -/

section Pipeline

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]

omit [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂] in
private theorem deductionClosure_lex_lt {st st₂ : AlgoState V₁ V₂ α₁ α₂}
    (hext : PartialBijExt st.nodeBij st₂.nodeBij)
    (hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
      st₂.totalCollectionBlocks < st.totalCollectionBlocks) :
    Prod.Lex (· < ·) (· < ·)
      (unmappedNodes st₂.nodeBij, st₂.totalCollectionBlocks)
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) := by
  have hle : unmappedNodes st₂.nodeBij ≤ unmappedNodes st.nodeBij := hext.unmappedNodes_le
  rcases hlt with hlt1 | hlt2
  · exact Prod.Lex.left _ _ hlt1
  · by_cases hlt1 : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij
    · exact Prod.Lex.left _ _ hlt1
    · rw [le_antisymm hle (Nat.not_lt.mp hlt1)]; exact Prod.Lex.right _ hlt2

/-- Coupled closure of Deduction Rules 3, 2, and 1 (`article.tex:768`). -/
noncomputable def applyDeductionClosure (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  match _h3 : applyRule3Filter T₁ T₂ st with
  | none => none
  | some st₀ =>
    match _h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => none
    | some st₁ =>
      match _h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => none
      | some st₂ =>
        if _hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
            st₂.totalCollectionBlocks < st.totalCollectionBlocks then
          applyDeductionClosure T₁ T₂ st₂
        else some st₂
termination_by (unmappedNodes st.nodeBij, st.totalCollectionBlocks)
decreasing_by
  exact deductionClosure_lex_lt
    ((applyRule3Filter_nodeBij ‹_›) ▸ (applyRule2Loop_nodeBij ‹_›) ▸
      (applyRule1Loop_extends_aux ‹_›).1) ‹_›

/-- Unfold lemma `applyDeductionClosure_def` for `applyDeductionClosure`. -/
theorem applyDeductionClosure_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyDeductionClosure T₁ T₂ st =
      match applyRule3Filter T₁ T₂ st with
      | none => none
      | some st₀ =>
        match applyRule2Loop T₁ T₂ st₀ with
        | none => none
        | some st₁ =>
          match applyRule1Loop T₁ T₂ st₁ with
          | none => none
          | some st₂ =>
            if _hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
                st₂.totalCollectionBlocks < st.totalCollectionBlocks then
              applyDeductionClosure T₁ T₂ st₂
            else some st₂ := by
  conv_lhs => rw [applyDeductionClosure]
  split <;> rename_i h3 <;> simp only [h3]
  split <;> rename_i h2 <;> simp only [h2]
  split <;> rename_i h1 <;> simp only [h1]

private theorem applyDeductionClosure_ind {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (P : AlgoState V₁ V₂ α₁ α₂ → AlgoState V₁ V₂ α₁ α₂ → Prop)
    (htrans : ∀ st₁ st₂ st₃, P st₁ st₂ → P st₂ st₃ → P st₁ st₃)
    (hstep : ∀ st st₀ st₁ st₂, applyRule3Filter T₁ T₂ st = some st₀ →
      applyRule2Loop T₁ T₂ st₀ = some st₁ → applyRule1Loop T₁ T₂ st₁ = some st₂ → P st st₂) :
    ∀ st st', applyDeductionClosure T₁ T₂ st = some st' → P st st' := by
  suffices ∀ (m : ℕ × ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      applyDeductionClosure T₁ T₂ st = some st' → P st st' from
    fun st st' h ↦ this (unmappedNodes st.nodeBij, st.totalCollectionBlocks) st st' rfl h
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      applyDeductionClosure T₁ T₂ st = some st' → P st st') m fun m ih st st' hm hclos ↦ ?_
  rw [applyDeductionClosure_def] at hclos
  cases h3 : applyRule3Filter T₁ T₂ st with
  | none => simp only [h3] at hclos; cases hclos
  | some st₀ =>
    simp only [h3] at hclos
    cases h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => simp only [h2] at hclos; cases hclos
    | some st₁ =>
      simp only [h2] at hclos
      cases h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => simp only [h1] at hclos; cases hclos
      | some st₂ =>
        simp only [h1] at hclos
        have hp1 := hstep st st₀ st₁ st₂ h3 h2 h1
        split_ifs at hclos with hlt
        · have hext : PartialBijExt st.nodeBij st₂.nodeBij :=
            (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
              (applyRule1Loop_extends_aux h1).1
          exact htrans st st₂ st' hp1
            (ih _ (hm ▸ deductionClosure_lex_lt hext hlt) st₂ st' rfl hclos)
        · cases Option.some.inj hclos; exact hp1

/-- `applyDeductionClosure` preserves `AlgoStructInv`. -/
theorem applyDeductionClosure_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyDeductionClosure T₁ T₂ st = some st') :
    AlgoStructInv T₁ T₂ st' :=
  applyDeductionClosure_ind (fun s₁ s₂ ↦ AlgoStructInv T₁ T₂ s₁ → AlgoStructInv T₁ T₂ s₂)
    (fun _ _ _ h₁ h₂ hs ↦ h₂ (h₁ hs))
    (fun _ _ _ _ h3 h2 h1 hs ↦
      applyRule1Loop_structInv (applyRule2Loop_structInv (applyRule3Filter_structInv hs h3) h2) h1)
    st st' h hS

/-- `applyDeductionClosure` preserves `AlgoUniversalConsistent`. -/
theorem applyDeductionClosure_universalConsistent {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyDeductionClosure T₁ T₂ st = some st') :
    AlgoUniversalConsistent T₁ T₂ st' :=
  applyDeductionClosure_ind
    (fun s₁ s₂ ↦ AlgoUniversalConsistent T₁ T₂ s₁ → AlgoUniversalConsistent T₁ T₂ s₂)
    (fun _ _ _ h₁ h₂ hu ↦ h₂ (h₁ hu))
    (fun _ _ _ _ h3 h2 h1 hu ↦
      applyRule1Loop_universalConsistent
        (applyRule2Loop_universalConsistent (applyRule3Filter_universalConsistent hu h3) h2) h1)
    st st' h hU

/-- `applyDeductionClosure` preserves `AlgoExecInv`. -/
theorem applyDeductionClosure_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hE : AlgoExecInv T₁ T₂ st) (h : applyDeductionClosure T₁ T₂ st = some st') :
    AlgoExecInv T₁ T₂ st' :=
  applyDeductionClosure_ind (fun s₁ s₂ ↦ AlgoExecInv T₁ T₂ s₁ → AlgoExecInv T₁ T₂ s₂)
    (fun _ _ _ h₁ h₂ he ↦ h₂ (h₁ he))
    (fun _ _ _ _ h3 h2 h1 he ↦
      applyRule1Loop_execInv (applyRule2Loop_execInv (applyRule3Filter_execInv he h3) h2) h1)
    st st' h hE

/-- Refutation soundness for `applyDeductionClosure`. -/
theorem not_cipherIso_of_applyDeductionClosure_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hnone : applyDeductionClosure T₁ T₂ st = none) : ¬CipherIso T₁ T₂ := by
  suffices ∀ (m : ℕ × ℕ) (st : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoUniversalConsistent T₁ T₂ st →
      applyDeductionClosure T₁ T₂ st = none → ¬CipherIso T₁ T₂ from
    this (unmappedNodes st.nodeBij, st.totalCollectionBlocks) st rfl hU hnone
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoUniversalConsistent T₁ T₂ st →
      applyDeductionClosure T₁ T₂ st = none → ¬CipherIso T₁ T₂) m fun m ih st hm hU hclos ↦ ?_
  rw [applyDeductionClosure_def] at hclos
  cases h3 : applyRule3Filter T₁ T₂ st with
  | none => exact not_cipherIso_of_applyRule3Filter_eq_none hU h3
  | some st₀ =>
    simp only [h3] at hclos
    have hU₀ := applyRule3Filter_universalConsistent hU h3
    cases h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => exact not_cipherIso_of_applyRule2Loop_eq_none hU₀ h2
    | some st₁ =>
      simp only [h2] at hclos
      have hU₁ := applyRule2Loop_universalConsistent hU₀ h2
      cases h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => exact not_cipherIso_of_applyRule1Loop_eq_none hU₁ h1
      | some st₂ =>
        simp only [h1] at hclos
        split_ifs at hclos with hlt
        have hext : PartialBijExt st.nodeBij st₂.nodeBij :=
          (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
            (applyRule1Loop_extends_aux h1).1
        exact ih _ (hm ▸ deductionClosure_lex_lt hext hlt) st₂ rfl
          (applyRule1Loop_universalConsistent hU₁ h1) hclos

private theorem applyDeductionClosure_extends_aux {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyDeductionClosure T₁ T₂ st = some st') :
    PartialBijExt st.nodeBij st'.nodeBij :=
  applyDeductionClosure_ind (fun s₁ s₂ ↦ PartialBijExt s₁.nodeBij s₂.nodeBij)
    (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    (fun _ _ _ _ h3 h2 h1 ↦
      (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
        (applyRule1Loop_extends_aux h1).1)
    st st' h

/-- Monotonicity of `nodeBij` across `applyDeductionClosure`. -/
theorem applyDeductionClosure_nodeBij_extends {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyDeductionClosure T₁ T₂ st = some st') :
    st.nodeBij.dom ⊆ st'.nodeBij.dom ∧
      ∀ (x : V₁) (hx : x ∈ st.nodeBij.dom) (hx' : x ∈ st'.nodeBij.dom),
        st'.nodeBij.apply x hx' = st.nodeBij.apply x hx :=
  ⟨(applyDeductionClosure_extends_aux h).dom_subset,
    fun _ hx hx' ↦ (applyDeductionClosure_extends_aux h).apply_eq hx hx'⟩

/-- Saturation of `applyDeductionClosure`: on termination, none of Deduction Rules 1, 2, or 3
can modify the state. -/
theorem applyDeductionClosure_saturated {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyDeductionClosure T₁ T₂ st = some st') :
    findSingletonBag st'.bags = none ∧ splitSingletonCollection st'.collections = none ∧
      applyRule3Filter T₁ T₂ st' = some st' := by
  suffices ∀ (m : ℕ × ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st → applyDeductionClosure T₁ T₂ st = some st' →
      findSingletonBag st'.bags = none ∧ splitSingletonCollection st'.collections = none ∧
        applyRule3Filter T₁ T₂ st' = some st' from
    this (unmappedNodes st.nodeBij, st.totalCollectionBlocks) st st' rfl hS h
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st → applyDeductionClosure T₁ T₂ st = some st' →
      findSingletonBag st'.bags = none ∧ splitSingletonCollection st'.collections = none ∧
        applyRule3Filter T₁ T₂ st' = some st')
    m fun m ih st st' hm hS hclos ↦ ?_
  rw [applyDeductionClosure_def] at hclos
  cases h3 : applyRule3Filter T₁ T₂ st with
  | none => simp only [h3] at hclos; cases hclos
  | some st₀ =>
    simp only [h3] at hclos
    have hS₀ := applyRule3Filter_structInv hS h3
    cases h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => simp only [h2] at hclos; cases hclos
    | some st₁ =>
      simp only [h2] at hclos
      have hS₁ := applyRule2Loop_structInv hS₀ h2
      cases h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => simp only [h1] at hclos; cases hclos
      | some st₂ =>
        simp only [h1] at hclos
        split_ifs at hclos with hlt
        · have hext : PartialBijExt st.nodeBij st₂.nodeBij :=
            (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
              (applyRule1Loop_extends_aux h1).1
          exact ih _ (hm ▸ deductionClosure_lex_lt hext hlt) st₂ st' rfl
            (applyRule1Loop_structInv hS₁ h1) hclos
        · rcases Option.some.inj hclos with rfl
          have hfind : findSingletonBag st₁.bags = none := by
            cases hfb : findSingletonBag st₁.bags with
            | none => rfl
            | some B =>
              exfalso
              obtain ⟨hBmem, _⟩ := findSingletonBag_eq_some hfb
              have hu : Classical.choose B.nonempty_left ∉ st₁.nodeBij.dom :=
                notMem_dom_of_mem_bags hS₁ hBmem (Classical.choose_spec B.nonempty_left)
              rw [applyRule1Loop_def, hfb] at h1
              cases hmap : mapNodes T₁ T₂ (Classical.choose B.nonempty_left)
                  (Classical.choose B.nonempty_right) st₁ with
              | none => simp only [hmap] at h1; cases h1
              | some st₁' =>
                simp only [hmap] at h1
                have hlt1 := (mapNodes_extends hmap).2.2.2.1 hu
                simp only [hlt1, ↓reduceDIte] at h1
                have hle2 := (applyRule1Loop_extends_aux h1).1.unmappedNodes_le
                have hlt_unmap : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
                  rw [← applyRule3Filter_nodeBij h3, ← applyRule2Loop_nodeBij h2]
                  exact lt_of_le_of_lt hle2 hlt1
                exact hlt (Or.inl hlt_unmap)
          rw [applyRule1Loop_def, hfind] at h1
          rcases Option.some.inj h1 with rfl
          have hle2 := applyRule2Loop_totalCollectionBlocks_le h2
          have hle3 := applyRule3Filter_totalCollectionBlocks_le h3
          have hnot_blk : st.totalCollectionBlocks ≤ st₁.totalCollectionBlocks :=
            Nat.not_lt.mp fun hlt' ↦ hlt (Or.inr hlt')
          have heq0 : st₀ = st := by
            by_contra hne
            have hlt3 := applyRule3Filter_totalCollectionBlocks_lt hS h3 hne
            omega
          have heq1 : st₁ = st₀ :=
            applyRule2Loop_eq_self_of_totalCollectionBlocks_le h2 (le_trans hle3 hnot_blk)
          have hst : st₁ = st := heq1.trans heq0
          rw [hst] at hfind ⊢
          exact ⟨hfind, by rw [← hst]; exact applyRule2Loop_no_singleton hS₀ h2,
            h3.trans (congrArg some heq0)⟩

/-- Cumulative `\textsc{MapNodes}` call counter across `applyDeductionClosure`
(Proposition 1, `article.tex:773–781`). -/
noncomputable def applyDeductionClosureCallCount (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (st : AlgoState V₁ V₂ α₁ α₂) : ℕ :=
  match _h3 : applyRule3Filter T₁ T₂ st with
  | none => 0
  | some st₀ =>
    match _h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => 0
    | some st₁ =>
      let c := applyRule1LoopCallCount T₁ T₂ st₁
      match _h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => c
      | some st₂ =>
        if _hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
            st₂.totalCollectionBlocks < st.totalCollectionBlocks then
          c + applyDeductionClosureCallCount T₁ T₂ st₂
        else c
termination_by (unmappedNodes st.nodeBij, st.totalCollectionBlocks)
decreasing_by
  exact deductionClosure_lex_lt
    ((applyRule3Filter_nodeBij ‹_›) ▸ (applyRule2Loop_nodeBij ‹_›) ▸
      (applyRule1Loop_extends_aux ‹_›).1) ‹_›

/-- Unfold lemma `applyDeductionClosureCallCount_def` for `applyDeductionClosureCallCount`. -/
theorem applyDeductionClosureCallCount_def (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    applyDeductionClosureCallCount T₁ T₂ st =
      match applyRule3Filter T₁ T₂ st with
      | none => 0
      | some st₀ =>
        match applyRule2Loop T₁ T₂ st₀ with
        | none => 0
        | some st₁ =>
          let c := applyRule1LoopCallCount T₁ T₂ st₁
          match applyRule1Loop T₁ T₂ st₁ with
          | none => c
          | some st₂ =>
            if _hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
                st₂.totalCollectionBlocks < st.totalCollectionBlocks then
              c + applyDeductionClosureCallCount T₁ T₂ st₂
            else c := by
  conv_lhs => rw [applyDeductionClosureCallCount]
  split <;> rename_i h3 <;> simp only [h3]
  split <;> rename_i h2 <;> simp only [h2]
  split <;> rename_i h1 <;> simp only [h1]

/-- Exact cumulative `\textsc{MapNodes}` call count for a successful `applyDeductionClosure`. -/
theorem applyDeductionClosureCallCount_eq_sub_of_some {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : applyDeductionClosure T₁ T₂ st = some st') :
    applyDeductionClosureCallCount T₁ T₂ st =
      unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij := by
  suffices ∀ (m : ℕ × ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st → applyDeductionClosure T₁ T₂ st = some st' →
      applyDeductionClosureCallCount T₁ T₂ st =
        unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij from
    this (unmappedNodes st.nodeBij, st.totalCollectionBlocks) st st' rfl hS h
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st st' : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st → applyDeductionClosure T₁ T₂ st = some st' →
      applyDeductionClosureCallCount T₁ T₂ st =
        unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij)
    m fun m ih st st' hm hS hclos ↦ ?_
  rw [applyDeductionClosure_def] at hclos
  rw [applyDeductionClosureCallCount_def]
  cases h3 : applyRule3Filter T₁ T₂ st with
  | none => simp only [h3] at hclos; cases hclos
  | some st₀ =>
    simp only [h3] at hclos ⊢
    have hS₀ := applyRule3Filter_structInv hS h3
    cases h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => simp only [h2] at hclos; cases hclos
    | some st₁ =>
      simp only [h2] at hclos ⊢
      have hS₁ := applyRule2Loop_structInv hS₀ h2
      cases h1 : applyRule1Loop T₁ T₂ st₁ with
      | none => simp only [h1] at hclos; cases hclos
      | some st₂ =>
        simp only [h1] at hclos ⊢
        have hc := applyRule1LoopCallCount_eq_sub_of_some hS₁ h1
        have hnode1 : unmappedNodes st₁.nodeBij = unmappedNodes st.nodeBij := by
          rw [unmappedNodes_def, unmappedNodes_def, applyRule2Loop_nodeBij h2,
            applyRule3Filter_nodeBij h3]
        by_cases hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
            st₂.totalCollectionBlocks < st.totalCollectionBlocks
        · simp only [hlt, ↓reduceDIte] at hclos ⊢
          have hext : PartialBijExt st.nodeBij st₂.nodeBij :=
            (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
              (applyRule1Loop_extends_aux h1).1
          have hrec := ih _ (hm ▸ deductionClosure_lex_lt hext hlt) st₂ st' rfl
            (applyRule1Loop_structInv hS₁ h1) hclos
          have hle1 : unmappedNodes st₂.nodeBij ≤ unmappedNodes st₁.nodeBij := by
            rw [unmappedNodes_def, unmappedNodes_def]
            exact Nat.sub_le_sub_left
              (Finset.card_le_card (applyRule1Loop_nodeBij_extends h1).1) _
          have hle2 : unmappedNodes st'.nodeBij ≤ unmappedNodes st₂.nodeBij := by
            rw [unmappedNodes_def, unmappedNodes_def]
            exact Nat.sub_le_sub_left
              (Finset.card_le_card (applyDeductionClosure_nodeBij_extends hclos).1) _
          omega
        · simp only [hlt, ↓reduceDIte] at hclos ⊢
          rcases Option.some.inj hclos with rfl
          rw [hc, hnode1]

/-- **Proposition 1** (`article.tex:773–781`, unmapped-nodes bound across
`applyDeductionClosure`). -/
theorem applyDeductionClosureCallCount_le_unmappedNodes {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st) :
    applyDeductionClosureCallCount T₁ T₂ st ≤ unmappedNodes st.nodeBij := by
  suffices ∀ (m : ℕ × ℕ) (st : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st →
      applyDeductionClosureCallCount T₁ T₂ st ≤ unmappedNodes st.nodeBij from
    this (unmappedNodes st.nodeBij, st.totalCollectionBlocks) st rfl hS
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st : AlgoState V₁ V₂ α₁ α₂),
      (unmappedNodes st.nodeBij, st.totalCollectionBlocks) = m →
      AlgoStructInv T₁ T₂ st →
      applyDeductionClosureCallCount T₁ T₂ st ≤ unmappedNodes st.nodeBij)
    m fun m ih st hm hS ↦ ?_
  rw [applyDeductionClosureCallCount_def]
  cases h3 : applyRule3Filter T₁ T₂ st with
  | none => dsimp only; exact Nat.zero_le _
  | some st₀ =>
    dsimp only
    have hS₀ := applyRule3Filter_structInv hS h3
    cases h2 : applyRule2Loop T₁ T₂ st₀ with
    | none => dsimp only; exact Nat.zero_le _
    | some st₁ =>
      dsimp only
      have hS₁ := applyRule2Loop_structInv hS₀ h2
      have hnode1 : unmappedNodes st₁.nodeBij = unmappedNodes st.nodeBij := by
        rw [unmappedNodes_def, unmappedNodes_def, applyRule2Loop_nodeBij h2,
          applyRule3Filter_nodeBij h3]
      cases h1 : applyRule1Loop T₁ T₂ st₁ with
      | none =>
        dsimp only
        rw [← hnode1]
        exact applyRule1LoopCallCount_le_unmappedNodes hS₁
      | some st₂ =>
        dsimp only
        by_cases hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij ∨
            st₂.totalCollectionBlocks < st.totalCollectionBlocks
        · simp only [hlt, ↓reduceDIte]
          have hc := applyRule1LoopCallCount_eq_sub_of_some hS₁ h1
          have hext : PartialBijExt st.nodeBij st₂.nodeBij :=
            (applyRule3Filter_nodeBij h3) ▸ (applyRule2Loop_nodeBij h2) ▸
              (applyRule1Loop_extends_aux h1).1
          have hrec := ih _ (hm ▸ deductionClosure_lex_lt hext hlt) st₂ rfl
            (applyRule1Loop_structInv hS₁ h1)
          have hle1 : unmappedNodes st₂.nodeBij ≤ unmappedNodes st₁.nodeBij := by
            rw [unmappedNodes_def, unmappedNodes_def]
            exact Nat.sub_le_sub_left
              (Finset.card_le_card (applyRule1Loop_nodeBij_extends h1).1) _
          omega
        · simp only [hlt, ↓reduceDIte]
          rw [← hnode1]
          exact applyRule1LoopCallCount_le_unmappedNodes hS₁

/-- Full 4-filter preprocessing pipeline (`article.tex:735–769`). -/
noncomputable def runPreprocessing (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  applyDepthFilter T₁ T₂ (initAlgoState hcard) >>=
    applyRule1Loop T₁ T₂ >>= applyParentSigFilter T₁ T₂ >>= applyRule1Loop T₁ T₂ >>=
    applyAHUFilter T₁ T₂ >>= applyRule1Loop T₁ T₂ >>= applyLabelFilter T₁ T₂ >>=
    applyDeductionClosure T₁ T₂

/-- Unfold lemma `runPreprocessing_def` for `runPreprocessing`. -/
theorem runPreprocessing_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    runPreprocessing T₁ T₂ hcard =
      let _ : Nonempty V₁ := ⟨T₁.root⟩
      applyDepthFilter T₁ T₂ (initAlgoState hcard) >>=
        applyRule1Loop T₁ T₂ >>= applyParentSigFilter T₁ T₂ >>= applyRule1Loop T₁ T₂ >>=
        applyAHUFilter T₁ T₂ >>= applyRule1Loop T₁ T₂ >>= applyLabelFilter T₁ T₂ >>=
        applyDeductionClosure T₁ T₂ := by
  rw [runPreprocessing]

private theorem bind_preserves {α : Type*} (P : α → Prop) (x : Option α) (f : α → Option α)
    (hx : ∀ a, x = some a → P a) (hf : ∀ a b, P a → f a = some b → P b) :
    ∀ b, (x >>= f) = some b → P b := fun _ hb ↦
  let ⟨a, ha, hab⟩ := Option.bind_eq_some_iff.mp hb; hf a _ (hx a ha) hab

private theorem bind_refutes_and_preserves {α : Type*} {Q : Prop} (P : α → Prop)
    (x : Option α) (f : α → Option α)
    (hx_none : x = none → Q) (hx_some : ∀ a, x = some a → P a)
    (hf_none : ∀ a, P a → f a = none → Q) (hf_some : ∀ a b, P a → f a = some b → P b) :
    ((x >>= f) = none → Q) ∧ (∀ b, (x >>= f) = some b → P b) := by
  refine ⟨fun hnone ↦ ?_, bind_preserves P x f hx_some hf_some⟩
  cases hx : x with
  | none => exact hx_none hx
  | some a =>
    rw [hx, Option.bind_eq_bind, Option.bind_some] at hnone
    exact hf_none a (hx_some a hx) hnone

private theorem runPreprocessing_preserves (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (P : AlgoState V₁ V₂ α₁ α₂ → Prop)
    (hinit : ∀ [Nonempty V₁], P (initAlgoState hcard))
    (hdep : ∀ s s', P s → applyDepthFilter T₁ T₂ s = some s' → P s')
    (hr1 : ∀ s s', P s → applyRule1Loop T₁ T₂ s = some s' → P s')
    (hps : ∀ s s', P s → applyParentSigFilter T₁ T₂ s = some s' → P s')
    (hahu : ∀ s s', P s → applyAHUFilter T₁ T₂ s = some s' → P s')
    (hlab : ∀ s s', P s → applyLabelFilter T₁ T₂ s = some s' → P s')
    (hclos : ∀ s s', P s → applyDeductionClosure T₁ T₂ s = some s' → P s')
    {st : AlgoState V₁ V₂ α₁ α₂} (h : runPreprocessing T₁ T₂ hcard = some st) : P st := by
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  rw [runPreprocessing_def] at h
  have h0 : ∀ s, applyDepthFilter T₁ T₂ (initAlgoState hcard) = some s → P s :=
    fun _ hs ↦ hdep _ _ hinit hs
  exact bind_preserves _ _ _
    (bind_preserves _ _ _ (bind_preserves _ _ _ (bind_preserves _ _ _
      (bind_preserves _ _ _ (bind_preserves _ _ _ (bind_preserves _ _ _ h0 hr1) hps) hr1)
      hahu) hr1) hlab) hclos st h

/-- `runPreprocessing` preserves `AlgoStructInv`. -/
theorem runPreprocessing_structInv (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) {st : AlgoState V₁ V₂ α₁ α₂}
    (h : runPreprocessing T₁ T₂ hcard = some st) : AlgoStructInv T₁ T₂ st :=
  runPreprocessing_preserves T₁ T₂ hcard (AlgoStructInv T₁ T₂)
    (initAlgoState_structInv T₁ T₂ hcard)
    (fun _ _ ↦ applyDepthFilter_structInv) (fun _ _ ↦ applyRule1Loop_structInv)
    (fun _ _ ↦ applyParentSigFilter_structInv) (fun _ _ ↦ applyAHUFilter_structInv)
    (fun _ _ ↦ applyLabelFilter_structInv) (fun _ _ ↦ applyDeductionClosure_structInv) h

private theorem runPreprocessing_universalConsistent_and_refute
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    (runPreprocessing T₁ T₂ hcard = none → ¬CipherIso T₁ T₂) ∧
      (∀ st, runPreprocessing T₁ T₂ hcard = some st → AlgoUniversalConsistent T₁ T₂ st) := by
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  simp only [runPreprocessing_def]
  have h0 : (applyDepthFilter T₁ T₂ (initAlgoState hcard) = none → ¬CipherIso T₁ T₂) ∧
      (∀ s, applyDepthFilter T₁ T₂ (initAlgoState hcard) = some s →
        AlgoUniversalConsistent T₁ T₂ s) :=
    ⟨not_cipherIso_of_applyDepthFilter_eq_none (initAlgoState_universalConsistent T₁ T₂ hcard),
      fun _ hs ↦ applyDepthFilter_universalConsistent
        (initAlgoState_universalConsistent T₁ T₂ hcard) hs⟩
  have h1 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h0.1 h0.2
    (fun _ ↦ not_cipherIso_of_applyRule1Loop_eq_none)
    (fun _ _ ↦ applyRule1Loop_universalConsistent)
  have h2 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h1.1 h1.2
    (fun _ ↦ not_cipherIso_of_applyParentSigFilter_eq_none)
    (fun _ _ ↦ applyParentSigFilter_universalConsistent)
  have h3 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h2.1 h2.2
    (fun _ ↦ not_cipherIso_of_applyRule1Loop_eq_none)
    (fun _ _ ↦ applyRule1Loop_universalConsistent)
  have h4 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h3.1 h3.2
    (fun _ ↦ not_cipherIso_of_applyAHUFilter_eq_none)
    (fun _ _ ↦ applyAHUFilter_universalConsistent)
  have h5 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h4.1 h4.2
    (fun _ ↦ not_cipherIso_of_applyRule1Loop_eq_none)
    (fun _ _ ↦ applyRule1Loop_universalConsistent)
  have h6 := bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h5.1 h5.2
    (fun _ ↦ not_cipherIso_of_applyLabelFilter_eq_none)
    (fun _ _ ↦ applyLabelFilter_universalConsistent)
  exact bind_refutes_and_preserves (AlgoUniversalConsistent T₁ T₂) _ _ h6.1 h6.2
    (fun _ ↦ not_cipherIso_of_applyDeductionClosure_eq_none)
    (fun _ _ ↦ applyDeductionClosure_universalConsistent)

/-- `runPreprocessing` preserves `AlgoUniversalConsistent`. -/
theorem runPreprocessing_universalConsistent (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) {st : AlgoState V₁ V₂ α₁ α₂}
    (h : runPreprocessing T₁ T₂ hcard = some st) : AlgoUniversalConsistent T₁ T₂ st :=
  (runPreprocessing_universalConsistent_and_refute T₁ T₂ hcard).2 st h

/-- `runPreprocessing` preserves `AlgoExecInv`. -/
theorem runPreprocessing_execInv (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) {st : AlgoState V₁ V₂ α₁ α₂}
    (h : runPreprocessing T₁ T₂ hcard = some st) : AlgoExecInv T₁ T₂ st :=
  runPreprocessing_preserves T₁ T₂ hcard (AlgoExecInv T₁ T₂)
    (initAlgoState_execInv T₁ T₂ hcard)
    (fun _ _ ↦ applyDepthFilter_execInv) (fun _ _ ↦ applyRule1Loop_execInv)
    (fun _ _ ↦ applyParentSigFilter_execInv) (fun _ _ ↦ applyAHUFilter_execInv)
    (fun _ _ ↦ applyLabelFilter_execInv) (fun _ _ ↦ applyDeductionClosure_execInv) h

/-- End-to-end refutation soundness (`article.tex:733`). -/
theorem not_cipherIso_of_runPreprocessing_eq_none (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (hcard : Fintype.card V₁ = Fintype.card V₂)
    (h : runPreprocessing T₁ T₂ hcard = none) : ¬CipherIso T₁ T₂ :=
  (runPreprocessing_universalConsistent_and_refute T₁ T₂ hcard).1 h

/-- End-to-end completion soundness (`article.tex:733, 824`). -/
theorem cipherIso_of_runPreprocessing_eq_some_complete (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (hcard : Fintype.card V₁ = Fintype.card V₂)
    {st : AlgoState V₁ V₂ α₁ α₂} (h : runPreprocessing T₁ T₂ hcard = some st)
    (hdom : st.nodeBij.dom = Finset.univ) : CipherIso T₁ T₂ :=
  cipherIso_of_algoStructInv_of_execInv_of_dom_eq_univ
    (runPreprocessing_structInv T₁ T₂ hcard h)
    (runPreprocessing_execInv T₁ T₂ hcard h)
    hdom

/-- Cumulative `\textsc{MapNodes}` call counter across the full preprocessing pipeline
`runPreprocessing` (Proposition 1, `article.tex:773–781`). -/
noncomputable def runPreprocessingCallCount (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) : ℕ :=
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  match applyDepthFilter T₁ T₂ (initAlgoState hcard) with
  | none => 0
  | some st₀ =>
    let c₁ := applyRule1LoopCallCount T₁ T₂ st₀
    match applyRule1Loop T₁ T₂ st₀ with
    | none => c₁
    | some st₁ =>
      match applyParentSigFilter T₁ T₂ st₁ with
      | none => c₁
      | some st₂ =>
        let c₂ := applyRule1LoopCallCount T₁ T₂ st₂
        match applyRule1Loop T₁ T₂ st₂ with
        | none => c₁ + c₂
        | some st₃ =>
          match applyAHUFilter T₁ T₂ st₃ with
          | none => c₁ + c₂
          | some st₄ =>
            let c₃ := applyRule1LoopCallCount T₁ T₂ st₄
            match applyRule1Loop T₁ T₂ st₄ with
            | none => c₁ + c₂ + c₃
            | some st₅ =>
              match applyLabelFilter T₁ T₂ st₅ with
              | none => c₁ + c₂ + c₃
              | some st₆ => c₁ + c₂ + c₃ + applyDeductionClosureCallCount T₁ T₂ st₆

/-- Unfold lemma `runPreprocessingCallCount_def` for `runPreprocessingCallCount`. -/
theorem runPreprocessingCallCount_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    runPreprocessingCallCount T₁ T₂ hcard =
      let _ : Nonempty V₁ := ⟨T₁.root⟩
      match applyDepthFilter T₁ T₂ (initAlgoState hcard) with
      | none => 0
      | some st₀ =>
        let c₁ := applyRule1LoopCallCount T₁ T₂ st₀
        match applyRule1Loop T₁ T₂ st₀ with
        | none => c₁
        | some st₁ =>
          match applyParentSigFilter T₁ T₂ st₁ with
          | none => c₁
          | some st₂ =>
            let c₂ := applyRule1LoopCallCount T₁ T₂ st₂
            match applyRule1Loop T₁ T₂ st₂ with
            | none => c₁ + c₂
            | some st₃ =>
              match applyAHUFilter T₁ T₂ st₃ with
              | none => c₁ + c₂
              | some st₄ =>
                let c₃ := applyRule1LoopCallCount T₁ T₂ st₄
                match applyRule1Loop T₁ T₂ st₄ with
                | none => c₁ + c₂ + c₃
                | some st₅ =>
                  match applyLabelFilter T₁ T₂ st₅ with
                  | none => c₁ + c₂ + c₃
                  | some st₆ => c₁ + c₂ + c₃ + applyDeductionClosureCallCount T₁ T₂ st₆ := by
  conv_lhs => rw [runPreprocessingCallCount]
  dsimp only
  cases applyDepthFilter T₁ T₂ (@initAlgoState _ _ _ _ _ _ ⟨T₁.root⟩ hcard) with
  | none => rfl
  | some st₀ =>
    dsimp only
    cases applyRule1Loop T₁ T₂ st₀ with
    | none => rfl
    | some st₁ =>
      dsimp only
      cases applyParentSigFilter T₁ T₂ st₁ with
      | none => rfl
      | some st₂ =>
        dsimp only
        cases applyRule1Loop T₁ T₂ st₂ with
        | none => rfl
        | some st₃ =>
          dsimp only
          cases applyAHUFilter T₁ T₂ st₃ with
          | none => rfl
          | some st₄ =>
            dsimp only
            cases applyRule1Loop T₁ T₂ st₄ with
            | none => rfl
            | some st₅ =>
              dsimp only
              cases applyLabelFilter T₁ T₂ st₅ <;> rfl

/-- Exact cumulative `\textsc{MapNodes}` call count for a successful `runPreprocessing` run:
equals `st.nodeBij.dom.card`. -/
theorem runPreprocessingCallCount_eq_card_dom_of_some (T₁ : LabeledTree V₁ α₁)
    (T₂ : LabeledTree V₂ α₂) (hcard : Fintype.card V₁ = Fintype.card V₂)
    {st : AlgoState V₁ V₂ α₁ α₂} (h : runPreprocessing T₁ T₂ hcard = some st) :
    runPreprocessingCallCount T₁ T₂ hcard = st.nodeBij.dom.card := by
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  rw [runPreprocessing_def] at h
  rw [runPreprocessingCallCount_def]
  dsimp only at h ⊢
  cases h0 : applyDepthFilter T₁ T₂ (initAlgoState hcard) with
  | none => simp [h0] at h
  | some st₀ =>
    simp only [h0, Option.bind_eq_bind, Option.bind_some] at h ⊢
    have hS₀ := applyDepthFilter_structInv (initAlgoState_structInv T₁ T₂ hcard) h0
    have hu₀ : unmappedNodes st₀.nodeBij = Fintype.card V₁ := by
      rw [applyDepthFilter_nodeBij h0, initAlgoState_nodeBij hcard, unmappedNodes_empty]
    cases h1 : applyRule1Loop T₁ T₂ st₀ with
    | none => simp [h1] at h
    | some st₁ =>
      simp only [h1, Option.bind_some] at h ⊢
      have hS₁ := applyRule1Loop_structInv hS₀ h1
      have hc₁ := applyRule1LoopCallCount_eq_sub_of_some hS₀ h1
      have hle₁ := (applyRule1Loop_extends_aux h1).1.unmappedNodes_le
      cases h2 : applyParentSigFilter T₁ T₂ st₁ with
      | none => simp [h2] at h
      | some st₂ =>
        simp only [h2, Option.bind_some] at h ⊢
        have hS₂ := applyParentSigFilter_structInv hS₁ h2
        have hn₂ : unmappedNodes st₂.nodeBij = unmappedNodes st₁.nodeBij := by
          rw [unmappedNodes_def, unmappedNodes_def, applyParentSigFilter_nodeBij h2]
        cases h3 : applyRule1Loop T₁ T₂ st₂ with
        | none => simp [h3] at h
        | some st₃ =>
          simp only [h3, Option.bind_some] at h ⊢
          have hS₃ := applyRule1Loop_structInv hS₂ h3
          have hc₂ := applyRule1LoopCallCount_eq_sub_of_some hS₂ h3
          have hle₃ := (applyRule1Loop_extends_aux h3).1.unmappedNodes_le
          cases h4 : applyAHUFilter T₁ T₂ st₃ with
          | none => simp [h4] at h
          | some st₄ =>
            simp only [h4, Option.bind_some] at h ⊢
            have hS₄ := applyAHUFilter_structInv hS₃ h4
            have hn₄ : unmappedNodes st₄.nodeBij = unmappedNodes st₃.nodeBij := by
              rw [unmappedNodes_def, unmappedNodes_def, applyAHUFilter_nodeBij h4]
            cases h5 : applyRule1Loop T₁ T₂ st₄ with
            | none => simp [h5] at h
            | some st₅ =>
              simp only [h5, Option.bind_some] at h ⊢
              have hS₅ := applyRule1Loop_structInv hS₄ h5
              have hc₃ := applyRule1LoopCallCount_eq_sub_of_some hS₄ h5
              have hle₅ := (applyRule1Loop_extends_aux h5).1.unmappedNodes_le
              cases h6 : applyLabelFilter T₁ T₂ st₅ with
              | none => simp [h6] at h
              | some st₆ =>
                simp only [h6, Option.bind_some] at h ⊢
                have hS₆ := applyLabelFilter_structInv hS₅ h6
                have hn₆ : unmappedNodes st₆.nodeBij = unmappedNodes st₅.nodeBij := by
                  rw [unmappedNodes_def, unmappedNodes_def, applyLabelFilter_nodeBij h6]
                have hc₄ := applyDeductionClosureCallCount_eq_sub_of_some hS₆ h
                have hle₇ := (applyDeductionClosure_extends_aux h).unmappedNodes_le
                have hu_st := unmappedNodes_def st.nodeBij
                have hdom_le := card_dom_le_card st.nodeBij
                omega

/-- **Proposition 1** (`article.tex:773–781`): the cumulative number of `\textsc{MapNodes}`
calls across the entire preprocessing pipeline `runPreprocessing` is bounded by `Fintype.card V₁`,
whether `runPreprocessing` succeeds or returns `none`. -/
theorem runPreprocessingCallCount_le_card (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    runPreprocessingCallCount T₁ T₂ hcard ≤ Fintype.card V₁ := by
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  rw [runPreprocessingCallCount_def]
  dsimp only
  cases h0 : applyDepthFilter T₁ T₂ (initAlgoState hcard) with
  | none => simp only; exact Nat.zero_le _
  | some st₀ =>
    simp only
    have hS₀ := applyDepthFilter_structInv (initAlgoState_structInv T₁ T₂ hcard) h0
    have hu₀ : unmappedNodes st₀.nodeBij = Fintype.card V₁ := by
      rw [applyDepthFilter_nodeBij h0, initAlgoState_nodeBij hcard, unmappedNodes_empty]
    cases h1 : applyRule1Loop T₁ T₂ st₀ with
    | none =>
      simp only
      exact hu₀ ▸ applyRule1LoopCallCount_le_unmappedNodes hS₀
    | some st₁ =>
      simp only
      have hS₁ := applyRule1Loop_structInv hS₀ h1
      have hc₁ := applyRule1LoopCallCount_eq_sub_of_some hS₀ h1
      have hle₁ := (applyRule1Loop_extends_aux h1).1.unmappedNodes_le
      cases h2 : applyParentSigFilter T₁ T₂ st₁ with
      | none => simp only; omega
      | some st₂ =>
        simp only
        have hS₂ := applyParentSigFilter_structInv hS₁ h2
        have hn₂ : unmappedNodes st₂.nodeBij = unmappedNodes st₁.nodeBij := by
          rw [unmappedNodes_def, unmappedNodes_def, applyParentSigFilter_nodeBij h2]
        cases h3 : applyRule1Loop T₁ T₂ st₂ with
        | none =>
          simp only
          have hc₂ := applyRule1LoopCallCount_le_unmappedNodes hS₂
          omega
        | some st₃ =>
          simp only
          have hS₃ := applyRule1Loop_structInv hS₂ h3
          have hc₂ := applyRule1LoopCallCount_eq_sub_of_some hS₂ h3
          have hle₃ := (applyRule1Loop_extends_aux h3).1.unmappedNodes_le
          cases h4 : applyAHUFilter T₁ T₂ st₃ with
          | none => simp only; omega
          | some st₄ =>
            simp only
            have hS₄ := applyAHUFilter_structInv hS₃ h4
            have hn₄ : unmappedNodes st₄.nodeBij = unmappedNodes st₃.nodeBij := by
              rw [unmappedNodes_def, unmappedNodes_def, applyAHUFilter_nodeBij h4]
            cases h5 : applyRule1Loop T₁ T₂ st₄ with
            | none =>
              simp only
              have hc₃ := applyRule1LoopCallCount_le_unmappedNodes hS₄
              omega
            | some st₅ =>
              simp only
              have hS₅ := applyRule1Loop_structInv hS₄ h5
              have hc₃ := applyRule1LoopCallCount_eq_sub_of_some hS₄ h5
              have hle₅ := (applyRule1Loop_extends_aux h5).1.unmappedNodes_le
              cases h6 : applyLabelFilter T₁ T₂ st₅ with
              | none => simp only; omega
              | some st₆ =>
                simp only
                have hS₆ := applyLabelFilter_structInv hS₅ h6
                have hn₆ : unmappedNodes st₆.nodeBij = unmappedNodes st₅.nodeBij := by
                  rw [unmappedNodes_def, unmappedNodes_def, applyLabelFilter_nodeBij h6]
                have hc₄ := applyDeductionClosureCallCount_le_unmappedNodes hS₆
                omega

end Pipeline

end Papers.arxiv_2105_05685
