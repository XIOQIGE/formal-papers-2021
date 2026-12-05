module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Feng, Xuanlong Ma, Huiling Xu,
   "Completeness-resolvable graphs", arXiv:2101.02838, https://arxiv.org/abs/2101.02838, DOI:
   https://doi.org/10.1007/s00373-021-02447-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2101_02838.Constructions

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poset Structure and Minimal Graphs in $\mathcal{B}_k$

This module formalizes the general poset and minimality theory of Subsection 4.1 of Min Feng,
Xuanlong Ma, and Huiling Xu, *Completeness-resolvable graphs* (`arXiv:2101.02838`), developing the
spanning-subgraph poset structure on $\mathcal{B}_k$, $H_1$-minimality, edge-count bounds for
$H_1$-minimal graphs, and extremal characterizations (including the sharp repair and counterexample
for attaining the lower bound). Applications to $K_{[k]}$-minimal and $\overline{K}_{[k]}$-minimal
graphs are formalized in `PosetBExamples`.

## Main declarations

* **Poset and join-semilattice on `familyB k`**:
  `circGraph_mem_familyB_of_le`, `sup_mem_familyB`, `isGreatest_familyB`, `iSup_familyB_eq`,
  `instSemilatticeSupFamilyB`, `instOrderTopFamilyB`, `coe_top_familyB`, `coe_sup_familyB`,
  `instFiniteFamilyB`.
* **$H_1$-minimality and covering characterizations**:
  `IsBMinimalFor`, `isBMinimalFor_def`, `isBMinimalFor_iff`, `isBMinimalFor_iff_minimal`,
  `IsBMinimalFor.of_minimal_familyB`, `isBMinimalFor_iff_edgeCovering`, `sliceIdxSet`,
  `sliceIdxSet_def`, `mem_sliceIdxSet`, `coverIdxSet`, `coverIdxSet_def`, `mem_coverIdxSet`,
  `allCoverIdxSet`, `allCoverIdxSet_def`, `mem_allCoverIdxSet`, `uniqueCoverIdxSet`,
  `uniqueCoverIdxSet_def`, `mem_uniqueCoverIdxSet`, `isBMinimalFor_iff_allCoverIdxSet`.
* **Edge-count bounds and attainment**:
  `card_coordSlice_le_of_isEdgeCovering`, `card_edgeFinset_bounds_of_isBMinimalFor`,
  `card_edgeFinset_circGraph_bounds_of_minimal_familyB`,
  `isBMinimalFor_card_edgeFinset_eq_lower_iff`,
  `exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne`,
  `isBMinimalFor_card_edgeFinset_eq_upper_iff`.

## Source correspondence

Corresponds to `main.tex`, Subsection 4.1 (`lines 419–589`):
* `\label{b adding edges}` (`lines 437–444`): `circGraph_mem_familyB_of_le`.
* `\label{unionb}` (`lines 448–456`): `sup_mem_familyB`, `isGreatest_familyB`, `iSup_familyB_eq`.
* `lines 462–464`: `instSemilatticeSupFamilyB`, `instOrderTopFamilyB`, `instFiniteFamilyB`,
  `isGreatest_familyB`.
* `\label{remark1}` (`lines 466–470`): `IsBMinimalFor`, `IsBMinimalFor.of_minimal_familyB`.
* `\label{minimal bk}`, `\label{minimal bk2}` (`lines 474–512`):
  `isBMinimalFor_iff_edgeCovering`, `sliceIdxSet`, `coverIdxSet`, `allCoverIdxSet`,
  `uniqueCoverIdxSet`, `isBMinimalFor_iff_allCoverIdxSet`.
* `\label{enbounds12}` (`lines 520–533`): `card_edgeFinset_bounds_of_isBMinimalFor`.
* `lines 535–541`: `card_edgeFinset_circGraph_bounds_of_minimal_familyB`.
* `\label{tightcondition}` (`lines 545–589`):
  `isBMinimalFor_card_edgeFinset_eq_lower_iff` (sharp repair),
  `exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne` (counterexample),
  `isBMinimalFor_card_edgeFinset_eq_upper_iff`.

## Formalization notes

* `main.tex` (`arXiv:2101.02838`), `\label{tightcondition}`
  (item (i), `lines 548, 552`): the stated characterization of attaining the lower edge-count
  bound — asking only for a minimum-degree vertex `i` with `L_i(H₂) = E(H₂)` — is not sufficient,
  because edges in `L_i(H₂)` can be redundant for covering `[2]^k_{H₁(i)}(2)` while still being
  essential at other coordinates `j ≠ i`. A counterexample on `k = 3` with `H₁ = ⊤` and two
  edges is formalized in `exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne`. The sharp repaired
  characterization `isBMinimalFor_card_edgeFinset_eq_lower_iff` adds the condition that
  `L_i(H₂)` is a minimal `[2]^k_{H₁(i)}(2)`-covering (every edge of `H₂` is essential at `i`).
-/

public section

namespace Papers.arxiv_2101_02838

open Finset SimpleGraph

private lemma edgeSet_fromEdgeSet_of_disjoint {V : Type*} {E : Set (Sym2 V)}
    (h : Disjoint E Sym2.diagSet) : (fromEdgeSet E).edgeSet = E := by
  rw [edgeSet_fromEdgeSet, h.sdiff_eq_left]

/-! ### 1. Poset and Join-Semilattice Structure on $\mathcal{B}_k$ -/

section PosetB

/-- Adding edges to either factor `H₁` or `H₂` preserves membership of `circGraph H₁ H₂` in
`familyB k`. -/
theorem circGraph_mem_familyB_of_le {k : ℕ} {H₁ H₁' : SimpleGraph (Fin k)}
    {H₂ H₂' : SimpleGraph (Fin k → Fin 2)} (hmem : circGraph H₁ H₂ ∈ familyB k)
    (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') : circGraph H₁' H₂' ∈ familyB k := by
  rw [circGraph_mem_familyB_iff] at hmem ⊢
  intro i
  exact ((hmem i).mono_left (coordSlice_mono_left (closedNbr_mono h₁ i) {1})).mono_right
    (edgeSubsetL_mono h₂ i) (edgeSubsetL_subset_bipartiteB H₂' i)

/-- The family `familyB k` is closed under binary graph unions `⊔`. -/
theorem sup_mem_familyB {k : ℕ} {G₁ G₂ : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))}
    (h₁ : G₁ ∈ familyB k) (h₂ : G₂ ∈ familyB k) : G₁ ⊔ G₂ ∈ familyB k := by
  rw [mem_familyB_iff, inFamilyB_iff] at h₁ h₂
  rcases h₁ with ⟨H₁, E₁, hcov₁, rfl⟩
  rcases h₂ with ⟨H₁', E₂, _, rfl⟩
  rw [← circGraph_sup]
  refine circGraph_mem_familyB_of_le ?_ le_sup_left le_sup_left
  rw [mem_familyB_iff, inFamilyB_iff]
  exact ⟨H₁, E₁, hcov₁, rfl⟩

/-- Every graph in `familyB k` is a spanning subgraph of `circGraph ⊤ ⊤`, which itself lies in
`familyB k`. -/
theorem isGreatest_familyB (k : ℕ) :
    IsGreatest (familyB k)
      (circGraph (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k → Fin 2))) :=
  ⟨circGraph_top_top_mem_familyB k, fun _ hG ↦ by
    rw [mem_familyB_iff, inFamilyB_iff] at hG
    rcases hG with ⟨H₁, E, _, rfl⟩
    exact circGraph_mono le_top le_top⟩

/-- The join of all graphs in `familyB k` equals `circGraph ⊤ ⊤`. -/
theorem iSup_familyB_eq (k : ℕ) :
    ⨆ G : familyB k, G.1 = circGraph (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k → Fin 2)) :=
  le_antisymm (iSup_le fun G ↦ (isGreatest_familyB k).2 G.2)
    (le_iSup (fun G : familyB k ↦ G.1) ⟨circGraph ⊤ ⊤, (isGreatest_familyB k).1⟩)

/-- Join-semilattice structure on `↥(familyB k)` inherited from spanning-subgraph inclusion. -/
instance instSemilatticeSupFamilyB (k : ℕ) : SemilatticeSup (familyB k) :=
  Subtype.semilatticeSup fun _ _ h₁ h₂ ↦ sup_mem_familyB h₁ h₂

/-- Top element `circGraph ⊤ ⊤` on `↥(familyB k)`. -/
instance instOrderTopFamilyB (k : ℕ) : OrderTop (familyB k) where
  top := ⟨circGraph ⊤ ⊤, (isGreatest_familyB k).1⟩
  le_top G := (isGreatest_familyB k).2 G.2

@[simp, norm_cast]
theorem coe_top_familyB (k : ℕ) :
    ((⊤ : familyB k) : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) = circGraph ⊤ ⊤ := rfl

@[simp, norm_cast]
theorem coe_sup_familyB {k : ℕ} (G₁ G₂ : familyB k) :
    ((G₁ ⊔ G₂ : familyB k) : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))) = G₁.1 ⊔ G₂.1 := rfl

/-- Finiteness of `↥(familyB k)`. -/
instance instFiniteFamilyB (k : ℕ) : Finite (familyB k) :=
  Subtype.finite

end PosetB

/-! ### 2. $H_1$-Minimality and Covering Characterizations -/

section BMinimal

/-- A graph `H₂` on `Fin k → Fin 2` is *`H₁`-minimal* if `circGraph H₁ H₂ ∈ familyB k` and no
proper spanning subgraph `H₂' < H₂` satisfies `circGraph H₁ H₂' ∈ familyB k`. -/
def IsBMinimalFor {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2)) : Prop :=
  circGraph H₁ H₂ ∈ familyB k ∧ ∀ H₂' < H₂, circGraph H₁ H₂' ∉ familyB k

theorem isBMinimalFor_def {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2)) :
    IsBMinimalFor H₁ H₂ =
      (circGraph H₁ H₂ ∈ familyB k ∧ ∀ H₂' < H₂, circGraph H₁ H₂' ∉ familyB k) := by
  rw [IsBMinimalFor]

@[simp, grind =]
theorem isBMinimalFor_iff {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2)) :
    IsBMinimalFor H₁ H₂ ↔
      circGraph H₁ H₂ ∈ familyB k ∧ ∀ H₂' < H₂, circGraph H₁ H₂' ∉ familyB k := Iff.rfl

/-- `IsBMinimalFor H₁ H₂` asserts that `H₂` is minimal for `circGraph H₁ · ∈ familyB k`. -/
theorem isBMinimalFor_iff_minimal {k : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin 2)) :
    IsBMinimalFor H₁ H₂ ↔ Minimal (fun G ↦ circGraph H₁ G ∈ familyB k) H₂ := by
  rw [isBMinimalFor_iff, minimal_iff_forall_lt]

/-- If `circGraph H₁ H₂` is minimal in `familyB k`, then `H₂` is `H₁`-minimal. -/
theorem IsBMinimalFor.of_minimal_familyB {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} (h : Minimal (· ∈ familyB k) (circGraph H₁ H₂)) :
    IsBMinimalFor H₁ H₂ := by
  refine ⟨h.prop, fun H₂' hlt ↦ h.not_prop_of_lt ?_⟩
  rw [lt_iff_le_not_ge] at hlt ⊢
  exact ⟨circGraph_mono le_rfl hlt.1, fun hle ↦ hlt.2 (circGraph_le_iff.mp hle).2⟩

/-- Covering characterization of `H₁`-minimality: every `edgeSubsetL H₂ i` covers
`coordSlice (closedNbr H₁ i) {1}`, and removing any edge of `H₂` destroys covering for at least
one coordinate `i : Fin k`. -/
theorem isBMinimalFor_iff_edgeCovering {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} :
    IsBMinimalFor H₁ H₂ ↔
      (∀ i : Fin k,
        IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i)) ∧
      ∀ e ∈ H₂.edgeSet, ∃ i : Fin k,
        ¬ IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1})
          (edgeSubsetL H₂ i \ {e}) := by
  rw [isBMinimalFor_iff, circGraph_mem_familyB_iff]
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun e he ↦ ?_⟩
    have hlt : H₂.deleteEdges {e} < H₂ := by
      refine lt_of_le_of_ne (deleteEdges_le {e}) fun heq ↦ ?_
      have he' : e ∈ (H₂.deleteEdges {e}).edgeSet := heq.symm ▸ he
      rw [edgeSet_deleteEdges] at he'
      exact he'.2 rfl
    have hnot := hmin (H₂.deleteEdges {e}) hlt
    rw [circGraph_mem_familyB_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i, ?_⟩
    convert hi using 2
    ext f
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_edgeSubsetL, edgeSet_deleteEdges]
    tauto
  · rintro ⟨hcov, hess⟩
    refine ⟨hcov, fun H₂' hlt hmem' ↦ ?_⟩
    rw [circGraph_mem_familyB_iff] at hmem'
    obtain ⟨e, he, he'⟩ := Set.exists_of_ssubset (edgeSet_strict_mono hlt)
    obtain ⟨i, hi⟩ := hess e he
    refine hi ((hmem' i).mono_right (fun f hf ↦ ?_)
      (Set.sdiff_subset.trans (edgeSubsetL_subset_bipartiteB H₂ i)))
    rw [mem_edgeSubsetL] at hf
    exact ⟨⟨edgeSet_mono hlt.le hf.1, hf.2⟩, fun hfe ↦ he' (hfe ▸ hf.1)⟩

/-- The set `J_x` of coordinates `i : Fin k` for which
`x ∈ coordSlice (closedNbr H₁ i) {1}`. -/
def sliceIdxSet {k : ℕ} (H₁ : SimpleGraph (Fin k)) (x : Fin k → Fin 2) : Set (Fin k) :=
  {i | x ∈ coordSlice (closedNbr H₁ i) {1}}

theorem sliceIdxSet_def {k : ℕ} (H₁ : SimpleGraph (Fin k)) (x : Fin k → Fin 2) :
    sliceIdxSet H₁ x = {i | x ∈ coordSlice (closedNbr H₁ i) {1}} := by
  rw [sliceIdxSet]

@[simp, grind =]
theorem mem_sliceIdxSet {k : ℕ} {H₁ : SimpleGraph (Fin k)} {x : Fin k → Fin 2} {i : Fin k} :
    i ∈ sliceIdxSet H₁ x ↔ x ∈ coordSlice (closedNbr H₁ i) {1} := Iff.rfl

/-- The set `I_x(e)` of coordinates `i : Fin k` for which `x ∈ coordSlice (closedNbr H₁ i) {1}`,
`e ∈ edgeSubsetL H₂ i`, and `x ∈ e`. -/
def coverIdxSet {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) (e : Sym2 (Fin k → Fin 2)) : Set (Fin k) :=
  {i | x ∈ coordSlice (closedNbr H₁ i) {1} ∧ e ∈ edgeSubsetL H₂ i ∧ x ∈ e}

theorem coverIdxSet_def {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) (e : Sym2 (Fin k → Fin 2)) :
    coverIdxSet H₁ H₂ x e =
      {i | x ∈ coordSlice (closedNbr H₁ i) {1} ∧ e ∈ edgeSubsetL H₂ i ∧ x ∈ e} := by
  rw [coverIdxSet]

@[simp, grind =]
theorem mem_coverIdxSet {k : ℕ} {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    {x : Fin k → Fin 2} {e : Sym2 (Fin k → Fin 2)} {i : Fin k} :
    i ∈ coverIdxSet H₁ H₂ x e ↔
      x ∈ coordSlice (closedNbr H₁ i) {1} ∧ e ∈ edgeSubsetL H₂ i ∧ x ∈ e := Iff.rfl

/-- The set `I_x = ⋃ f ∈ H₂.edgeSet, coverIdxSet H₁ H₂ x f`. -/
def allCoverIdxSet {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) : Set (Fin k) :=
  ⋃ f ∈ H₂.edgeSet, coverIdxSet H₁ H₂ x f

theorem allCoverIdxSet_def {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) :
    allCoverIdxSet H₁ H₂ x = ⋃ f ∈ H₂.edgeSet, coverIdxSet H₁ H₂ x f := by
  rw [allCoverIdxSet]

@[simp, grind =]
theorem mem_allCoverIdxSet {k : ℕ} {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    {x : Fin k → Fin 2} {i : Fin k} :
    i ∈ allCoverIdxSet H₁ H₂ x ↔ ∃ f ∈ H₂.edgeSet, i ∈ coverIdxSet H₁ H₂ x f := by
  simp only [allCoverIdxSet_def, Set.mem_iUnion, exists_prop]

/-- The set `\tilde I_x(e)` of coordinates `i : Fin k` where `e` is the unique edge of `H₂`
covering `x` inside `edgeSubsetL H₂ i`. -/
def uniqueCoverIdxSet {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) (e : Sym2 (Fin k → Fin 2)) : Set (Fin k) :=
  allCoverIdxSet H₁ H₂ x \ ⋃ f ∈ H₂.edgeSet \ {e}, coverIdxSet H₁ H₂ x f

theorem uniqueCoverIdxSet_def {k : ℕ} (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2))
    (x : Fin k → Fin 2) (e : Sym2 (Fin k → Fin 2)) :
    uniqueCoverIdxSet H₁ H₂ x e =
      allCoverIdxSet H₁ H₂ x \ ⋃ f ∈ H₂.edgeSet \ {e}, coverIdxSet H₁ H₂ x f := by
  rw [uniqueCoverIdxSet]

@[simp, grind =]
theorem mem_uniqueCoverIdxSet {k : ℕ} {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    {x : Fin k → Fin 2} {e : Sym2 (Fin k → Fin 2)} {i : Fin k} :
    i ∈ uniqueCoverIdxSet H₁ H₂ x e ↔
      i ∈ coverIdxSet H₁ H₂ x e ∧ ∀ f ∈ H₂.edgeSet, f ≠ e → i ∉ coverIdxSet H₁ H₂ x f := by
  simp only [uniqueCoverIdxSet_def, Set.mem_sdiff, mem_allCoverIdxSet, Set.mem_iUnion,
    exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨⟨f, hf, hfi⟩, hnot⟩
    have hfe : f = e := by by_contra hne; exact hnot f ⟨hf, hne⟩ hfi
    rw [hfe] at hfi
    exact ⟨hfi, fun g hg hne ↦ hnot g ⟨hg, hne⟩⟩
  · rintro ⟨hei, hnot⟩
    exact ⟨⟨e, ((mem_edgeSubsetL _ _ _).mp (mem_coverIdxSet.mp hei).2.1).1, hei⟩,
      fun f ⟨hf, hne⟩ ↦ hnot f hf hne⟩

/-- Index-set characterization of `H₁`-minimality: `allCoverIdxSet H₁ H₂ x = sliceIdxSet H₁ x`
for every `x`, and `uniqueCoverIdxSet H₁ H₂ x e` is nonempty for every edge `e ∈ H₂.edgeSet`. -/
theorem isBMinimalFor_iff_allCoverIdxSet {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} :
    IsBMinimalFor H₁ H₂ ↔
      (∀ x, allCoverIdxSet H₁ H₂ x = sliceIdxSet H₁ x) ∧
      ∀ e ∈ H₂.edgeSet, ∃ x, (uniqueCoverIdxSet H₁ H₂ x e).Nonempty := by
  rw [isBMinimalFor_iff_edgeCovering]
  have hpart1 :
      (∀ i : Fin k,
        IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i)) ↔
      ∀ x, allCoverIdxSet H₁ H₂ x = sliceIdxSet H₁ x := by
    constructor
    · intro hcov x; ext i
      simp only [mem_allCoverIdxSet, mem_coverIdxSet, mem_sliceIdxSet]
      refine ⟨fun ⟨_, _, hxs, _⟩ ↦ hxs, fun hxs ↦ ?_⟩
      obtain ⟨e, heL, hxe⟩ := (hcov i).exists_mem hxs
      exact ⟨e, ((mem_edgeSubsetL _ _ _).mp heL).1, hxs, heL, hxe⟩
    · intro hall i
      refine ⟨edgeSubsetL_subset_bipartiteB H₂ i, fun x hxs ↦ ?_⟩
      have hi : i ∈ allCoverIdxSet H₁ H₂ x := by rw [hall x]; exact hxs
      obtain ⟨e, _, hfi⟩ := mem_allCoverIdxSet.mp hi
      exact ⟨e, (mem_coverIdxSet.mp hfi).2.1, (mem_coverIdxSet.mp hfi).2.2⟩
  constructor
  · rintro ⟨hcov, hess⟩
    refine ⟨hpart1.mp hcov, fun e he ↦ ?_⟩
    obtain ⟨i, hi⟩ := hess e he
    have hsub : edgeSubsetL H₂ i \ {e} ⊆ (bipartiteB k i).edgeSet :=
      Set.sdiff_subset.trans (edgeSubsetL_subset_bipartiteB H₂ i)
    rw [isEdgeCovering_iff, not_and_or] at hi
    rcases hi with hbad | hnot
    · exact absurd hsub hbad
    · push Not at hnot
      obtain ⟨x, hxS, hxnot⟩ := hnot
      obtain ⟨g, hgL, hxg⟩ := (hcov i).exists_mem hxS
      have hge : g = e := by by_contra hne; exact hxnot g ⟨hgL, hne⟩ hxg
      rw [hge] at hgL hxg
      refine ⟨x, i, mem_uniqueCoverIdxSet.mpr ⟨⟨hxS, hgL, hxg⟩, fun f _ hne hfi ↦ ?_⟩⟩
      exact hxnot f ⟨(mem_coverIdxSet.mp hfi).2.1, hne⟩ (mem_coverIdxSet.mp hfi).2.2
  · rintro ⟨hall, huniq⟩
    refine ⟨hpart1.mpr hall, fun e he ↦ ?_⟩
    obtain ⟨x, i, hi⟩ := huniq e he
    rw [mem_uniqueCoverIdxSet, mem_coverIdxSet] at hi
    refine ⟨i, fun hc ↦ ?_⟩
    obtain ⟨f, ⟨hfL, hne⟩, hxf⟩ := hc.exists_mem hi.1.1
    exact hi.2 f ((mem_edgeSubsetL _ _ _).mp hfL).1 hne ⟨hi.1.1, hfL, hxf⟩

end BMinimal

/-! ### 3. Edge-Count Bounds and Attainment Characterizations -/

section EdgeBounds

private lemma ncard_coordSlice_closedNbr {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    [DecidableRel H₁.Adj] (i : Fin k) :
    (coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))).ncard = 2 ^ (k - H₁.degree i - 1) := by
  rw [ncard_coordSlice, Set.ncard_singleton, one_pow, one_mul, ncard_closedNbr]
  congr 1

private lemma eq_of_mem_mem_bipartiteB {k : ℕ} {H₁ : SimpleGraph (Fin k)} {i : Fin k}
    {e : Sym2 (Fin k → Fin 2)} (he : e ∈ (bipartiteB k i).edgeSet)
    {x y : Fin k → Fin 2} (hxS : x ∈ coordSlice (closedNbr H₁ i) {1})
    (hyS : y ∈ coordSlice (closedNbr H₁ i) {1}) (hx : x ∈ e) (hy : y ∈ e) : x = y := by
  induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, bipartiteB_adj] at he
    have hxi : x i = 1 := by simpa using hxS i (self_mem_closedNbr H₁ i)
    have hyi : y i = 1 := by simpa using hyS i (self_mem_closedNbr H₁ i)
    rw [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd (hxi.trans hyi.symm) he
    · exact absurd (hyi.trans hxi.symm) he
    · rfl

/-- Any edge covering `E` of `coordSlice (closedNbr H₁ i) {1}` inside `bipartiteB k i` has at
least `2 ^ (k - H₁.degree i - 1)` edges. -/
theorem card_coordSlice_le_of_isEdgeCovering {k : ℕ}
    (H₁ : SimpleGraph (Fin k)) [DecidableRel H₁.Adj] (i : Fin k)
    (E : Finset (Sym2 (Fin k → Fin 2)))
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) E) :
    2 ^ (k - H₁.degree i - 1) ≤ E.card := by
  classical
  let S : Finset (Fin k → Fin 2) := (coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))).toFinset
  have hScard : S.card = 2 ^ (k - H₁.degree i - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact ncard_coordSlice_closedNbr i
  rw [← hScard]
  have hchoose : ∀ x ∈ S, ∃ e ∈ E, x ∈ e := fun x hx ↦ by
    simpa [S] using hcov.exists_mem (Set.mem_toFinset.mp hx)
  let φ : S → E := fun x ↦
    ⟨Classical.choose (hchoose x.1 x.2), (Classical.choose_spec (hchoose x.1 x.2)).1⟩
  have hinj : Function.Injective φ := fun x y heq ↦ by
    have h1 := (Classical.choose_spec (hchoose x.1 x.2)).2
    have h2 := (Classical.choose_spec (hchoose y.1 y.2)).2
    have heqv : Classical.choose (hchoose x.1 x.2) = Classical.choose (hchoose y.1 y.2) :=
      congrArg Subtype.val heq
    have heB : Classical.choose (hchoose x.1 x.2) ∈ (bipartiteB k i).edgeSet :=
      hcov.subset_edgeSet (Classical.choose_spec (hchoose x.1 x.2)).1
    exact Subtype.ext (eq_of_mem_mem_bipartiteB heB
      (Set.mem_toFinset.mp x.2) (Set.mem_toFinset.mp y.2) h1 (heqv ▸ h2))
  simpa using Fintype.card_le_of_injective φ hinj

private noncomputable def essEdgesL {k : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin 2)) [Fintype H₂.edgeSet] (i : Fin k) :
    Finset (Sym2 (Fin k → Fin 2)) := by
  classical
  exact (edgeFinsetL H₂ i).filter fun e ↦
    ¬ IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i \ {e})

private lemma mem_essEdgesL {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    {e : Sym2 (Fin k → Fin 2)} :
    e ∈ essEdgesL H₁ H₂ i ↔
      e ∈ edgeFinsetL H₂ i ∧
        ¬ IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1})
          (edgeSubsetL H₂ i \ {e}) := by
  classical
  simp [essEdgesL]

private lemma essEdgesL_subset_edgeFinsetL {k : ℕ} (H₁ : SimpleGraph (Fin k))
    (H₂ : SimpleGraph (Fin k → Fin 2)) [Fintype H₂.edgeSet] (i : Fin k) :
    essEdgesL H₁ H₂ i ⊆ edgeFinsetL H₂ i :=
  fun _ h ↦ (mem_essEdgesL.mp h).1

private lemma biUnion_essEdgesL_eq {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet]
    (hmin : IsBMinimalFor H₁ H₂) :
    Finset.univ.biUnion (essEdgesL H₁ H₂) = H₂.edgeFinset := by
  rw [isBMinimalFor_iff_edgeCovering] at hmin
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_essEdgesL, mem_edgeFinsetL,
    mem_edgeFinset]
  refine ⟨fun ⟨i, heL, _⟩ ↦ edgeSubsetL_subset_edgeSet H₂ i heL, fun he ↦ ?_⟩
  obtain ⟨i, hi⟩ := hmin.2 e he
  refine ⟨i, ?_, hi⟩
  by_contra heL
  apply hi
  rw [Set.sdiff_singleton_eq_self heL]
  exact hmin.1 i

private lemma exists_unique_cover_of_mem_essEdgesL {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i))
    {e : Sym2 (Fin k → Fin 2)} (he : e ∈ essEdgesL H₁ H₂ i) :
    ∃ x ∈ coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2)),
      x ∈ e ∧ ∀ f ∈ edgeSubsetL H₂ i \ {e}, x ∉ f := by
  obtain ⟨_, hnot⟩ := mem_essEdgesL.mp he
  have hsub : edgeSubsetL H₂ i \ {e} ⊆ (bipartiteB k i).edgeSet :=
    Set.sdiff_subset.trans (edgeSubsetL_subset_bipartiteB H₂ i)
  rw [isEdgeCovering_iff, not_and_or] at hnot
  rcases hnot with hbad | hnot
  · exact absurd hsub hbad
  · push Not at hnot
    obtain ⟨x, hxS, hxnot⟩ := hnot
    obtain ⟨g, hgL, hxg⟩ := hcov.exists_mem hxS
    have hge : g = e := by by_contra hne; exact hxnot g ⟨hgL, hne⟩ hxg
    exact ⟨x, hxS, hge ▸ hxg, hxnot⟩

private noncomputable def essWitness {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i))
    (e : essEdgesL H₁ H₂ i) :
    {x : Fin k → Fin 2 // x ∈ coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))} :=
  ⟨Classical.choose (exists_unique_cover_of_mem_essEdgesL hcov e.2),
    (Classical.choose_spec (exists_unique_cover_of_mem_essEdgesL hcov e.2)).1⟩

private lemma essWitness_inj {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i)) :
    Function.Injective (essWitness hcov) := by
  intro e₁ e₂ heq
  have hs₁ := Classical.choose_spec (exists_unique_cover_of_mem_essEdgesL hcov e₁.2)
  have hs₂ := Classical.choose_spec (exists_unique_cover_of_mem_essEdgesL hcov e₂.2)
  by_contra hne
  have hval : (e₂ : Sym2 (Fin k → Fin 2)) ≠ e₁ := fun h ↦ hne (Subtype.ext h.symm)
  have hval_eq : (essWitness hcov e₁).1 = (essWitness hcov e₂).1 := congrArg Subtype.val heq
  have he₂L : (e₂ : Sym2 (Fin k → Fin 2)) ∈ edgeSubsetL H₂ i :=
    mem_edgeFinsetL.mp (essEdgesL_subset_edgeFinsetL H₁ H₂ i e₂.2)
  have hmem : (essWitness hcov e₁).1 ∈ (e₂ : Sym2 (Fin k → Fin 2)) := by
    rw [hval_eq]; exact hs₂.2.1
  exact hs₁.2.2 e₂ ⟨he₂L, hval⟩ hmem

private lemma card_essEdgesL_le {k : ℕ} {H₁ : SimpleGraph (Fin k)} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i)) :
    (essEdgesL H₁ H₂ i).card ≤ 2 ^ (k - H₁.degree i - 1) := by
  classical
  let S : Finset (Fin k → Fin 2) := (coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))).toFinset
  have hScard : S.card = 2 ^ (k - H₁.degree i - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact ncard_coordSlice_closedNbr i
  rw [← hScard]
  let ψ : essEdgesL H₁ H₂ i → S := fun e ↦
    ⟨(essWitness hcov e).1, Set.mem_toFinset.mpr (essWitness hcov e).2⟩
  have hinj : Function.Injective ψ := fun e₁ e₂ h ↦
    essWitness_inj hcov (Subtype.ext (congrArg (Subtype.val : S → Fin k → Fin 2) h))
  simpa using Fintype.card_le_of_injective ψ hinj

/-- Lower and upper edge-count bounds for `H₁`-minimal graphs (`1 ≤ k`). -/
theorem card_edgeFinset_bounds_of_isBMinimalFor {k : ℕ} (hk : 1 ≤ k)
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    [DecidableRel H₁.Adj] [Fintype H₂.edgeSet] (hmin : IsBMinimalFor H₁ H₂) :
    2 ^ (k - H₁.minDegree - 1) ≤ #H₂.edgeFinset ∧
      #H₂.edgeFinset ≤ ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) := by
  have hcov := (isBMinimalFor_iff_edgeCovering.mp hmin).1
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, hi₀⟩ := H₁.exists_minimal_degree_vertex
  refine ⟨?_, ?_⟩
  · rw [hi₀]
    exact (card_coordSlice_le_of_isEdgeCovering H₁ i₀ (edgeFinsetL H₂ i₀)
      (by simpa using hcov i₀)).trans (Finset.card_le_card fun e he ↦
      mem_edgeFinset.mpr (edgeSubsetL_subset_edgeSet H₂ i₀ (mem_edgeFinsetL.mp he)))
  · rw [← biUnion_essEdgesL_eq hmin]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ card_essEdgesL_le (hcov i))

/-- Rational lower and upper bounds for `#(circGraph H₁ H₂).edgeFinset` when `circGraph H₁ H₂` is
minimal in `familyB k` (`1 ≤ k`). -/
theorem card_edgeFinset_circGraph_bounds_of_minimal_familyB {k : ℕ} (hk : 1 ≤ k)
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    [DecidableRel H₁.Adj] [Fintype (circGraph H₁ H₂).edgeSet]
    (hmin : Minimal (· ∈ familyB k) (circGraph H₁ H₂)) :
    (k : ℚ) * 2 ^ (k - 1) + (1 / 2 : ℚ) * ∑ i : Fin k, (H₁.degree i : ℚ) +
        (2 ^ (k - H₁.minDegree - 1) : ℚ) ≤ (#(circGraph H₁ H₂).edgeFinset : ℚ) ∧
      (#(circGraph H₁ H₂).edgeFinset : ℚ) ≤
        (k : ℚ) * 2 ^ (k - 1) + (1 / 2 : ℚ) * ∑ i : Fin k, ((2 ^ (k - H₁.degree i) : ℚ) +
          (H₁.degree i : ℚ)) := by
  have _instH₂ : Fintype H₂.edgeSet := Fintype.ofFinite _
  have hb := card_edgeFinset_bounds_of_isBMinimalFor hk (IsBMinimalFor.of_minimal_familyB hmin)
  have hcirc := card_edgeFinset_circGraph (by decide : 0 < 2) H₁ H₂
  have hlowQ : (2 ^ (k - H₁.minDegree - 1) : ℚ) ≤ (#H₂.edgeFinset : ℚ) := by exact_mod_cast hb.1
  have hupQ : (#H₂.edgeFinset : ℚ) ≤ ∑ i : Fin k, (2 ^ (k - H₁.degree i - 1) : ℚ) := by
    exact_mod_cast hb.2
  have hcircQ : (#(circGraph H₁ H₂).edgeFinset : ℚ) =
      (#H₁.edgeFinset : ℚ) + (#H₂.edgeFinset : ℚ) + (k : ℚ) * 2 ^ (k - 1) := by
    exact_mod_cast hcirc
  have hH₁Q : (#H₁.edgeFinset : ℚ) = (1 / 2 : ℚ) * ∑ i : Fin k, (H₁.degree i : ℚ) := by
    have hdegQ : ∑ i : Fin k, (H₁.degree i : ℚ) = 2 * (#H₁.edgeFinset : ℚ) := by
      exact_mod_cast H₁.sum_degrees_eq_twice_card_edges
    linarith
  have hpow : ∀ i : Fin k, (2 ^ (k - H₁.degree i - 1) : ℚ) =
      (1 / 2 : ℚ) * (2 ^ (k - H₁.degree i) : ℚ) := fun i ↦ by
    have hlt : H₁.degree i < k := by simpa using H₁.degree_lt_card_verts i
    have hsplit : k - H₁.degree i = (k - H₁.degree i - 1) + 1 := by omega
    conv_rhs => rw [hsplit, pow_succ]
    ring
  rw [hcircQ, hH₁Q]
  refine ⟨by linarith, ?_⟩
  have hsum : ∑ i : Fin k, ((2 ^ (k - H₁.degree i) : ℚ) + (H₁.degree i : ℚ)) =
      2 * ∑ i : Fin k, (2 ^ (k - H₁.degree i - 1) : ℚ) + ∑ i : Fin k, (H₁.degree i : ℚ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow i]; ring
  rw [hsum]
  linarith

/-- Sharp repaired characterization of attaining the lower bound for `H₁`-minimal graphs:
there exists a minimum-degree vertex `i : Fin k` such that `edgeSubsetL H₂ i = H₂.edgeSet` and
`edgeSubsetL H₂ i` is a minimal covering of `coordSlice (closedNbr H₁ i) {1}`. -/
theorem isBMinimalFor_card_edgeFinset_eq_lower_iff {k : ℕ} (hk : 1 ≤ k)
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    [DecidableRel H₁.Adj] [Fintype H₂.edgeSet] (hmin : IsBMinimalFor H₁ H₂) :
    #H₂.edgeFinset = 2 ^ (k - H₁.minDegree - 1) ↔
      ∃ i : Fin k, H₁.degree i = H₁.minDegree ∧ edgeSubsetL H₂ i = H₂.edgeSet ∧
        ∀ e ∈ H₂.edgeSet, ¬ IsEdgeCovering (bipartiteB k i)
          (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i \ {e}) := by
  have hcov := (isBMinimalFor_iff_edgeCovering.mp hmin).1
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · intro heq
    obtain ⟨i, hi⟩ := H₁.exists_minimal_degree_vertex
    have h1 : 2 ^ (k - H₁.degree i - 1) ≤ (edgeFinsetL H₂ i).card :=
      card_coordSlice_le_of_isEdgeCovering H₁ i (edgeFinsetL H₂ i) (by simpa using hcov i)
    have hLsub : edgeFinsetL H₂ i ⊆ H₂.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (edgeSubsetL_subset_edgeSet H₂ i (mem_edgeFinsetL.mp he))
    have h2 : (edgeFinsetL H₂ i).card ≤ #H₂.edgeFinset := Finset.card_le_card hLsub
    rw [heq, hi] at h2
    have hcardL : (edgeFinsetL H₂ i).card = 2 ^ (k - H₁.degree i - 1) := le_antisymm h2 h1
    have hLeqF : edgeFinsetL H₂ i = H₂.edgeFinset :=
      Finset.eq_of_subset_of_card_le hLsub (by rw [hcardL, heq, hi])
    have hLeq : edgeSubsetL H₂ i = H₂.edgeSet := by
      rw [← coe_edgeFinsetL H₂ i, hLeqF, coe_edgeFinset]
    refine ⟨i, hi.symm, hLeq, fun e he hc ↦ ?_⟩
    classical
    have heF : e ∈ edgeFinsetL H₂ i := mem_edgeFinsetL.mpr (hLeq.symm ▸ he)
    have hcard_erase : ((edgeFinsetL H₂ i).erase e).card = 2 ^ (k - H₁.degree i - 1) - 1 := by
      rw [Finset.card_erase_of_mem heF, hcardL]
    have hcov_erase : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1})
        (((edgeFinsetL H₂ i).erase e : Finset (Sym2 (Fin k → Fin 2))) :
          Set (Sym2 (Fin k → Fin 2))) := by
      simpa [Finset.coe_erase, coe_edgeFinsetL] using hc
    have hlb := card_coordSlice_le_of_isEdgeCovering H₁ i ((edgeFinsetL H₂ i).erase e) hcov_erase
    have hpos : 1 ≤ 2 ^ (k - H₁.degree i - 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨i, hdeg, hLeq, hess⟩
    have hsub : H₂.edgeFinset ⊆ essEdgesL H₁ H₂ i := fun e he ↦ by
      rw [mem_edgeFinset] at he
      exact mem_essEdgesL.mpr ⟨mem_edgeFinsetL.mpr (hLeq.symm ▸ he), hess e he⟩
    have hup : #H₂.edgeFinset ≤ 2 ^ (k - H₁.minDegree - 1) := by
      rw [← hdeg]; exact (Finset.card_le_card hsub).trans (card_essEdgesL_le (hcov i))
    have hlow := (card_edgeFinset_bounds_of_isBMinimalFor hk hmin).1
    omega

/-- Concrete counterexample showing that the unrepaired lower-bound condition
`∃ i, H₁.degree i = H₁.minDegree ∧ edgeSubsetL H₂ i = H₂.edgeSet` does not imply
`#H₂.edgeFinset = 2 ^ (k - H₁.minDegree - 1)`, even for `k = 3` and `H₁ = ⊤`. -/
theorem exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne :
    ∃ (H₁ : SimpleGraph (Fin 3)) (H₂ : SimpleGraph (Fin 3 → Fin 2)),
      IsBMinimalFor H₁ H₂ ∧
        ∀ [DecidableRel H₁.Adj] [Fintype H₂.edgeSet],
          (∃ i : Fin 3, H₁.degree i = H₁.minDegree ∧ edgeSubsetL H₂ i = H₂.edgeSet) ∧
          #H₂.edgeFinset ≠ 2 ^ (3 - H₁.minDegree - 1) := by
  let x₀ : Fin 3 → Fin 2 := fun _ ↦ 1
  let y₁ : Fin 3 → Fin 2 := ![0, 0, 1]
  let y₂ : Fin 3 → Fin 2 := ![0, 1, 0]
  let H₁ : SimpleGraph (Fin 3) := ⊤
  let H₂ : SimpleGraph (Fin 3 → Fin 2) := fromEdgeSet {s(x₀, y₁), s(x₀, y₂)}
  have hx₀y₁ : x₀ ≠ y₁ := fun h ↦ by have := congrFun h 0; simp [x₀, y₁] at this
  have hx₀y₂ : x₀ ≠ y₂ := fun h ↦ by have := congrFun h 0; simp [x₀, y₂] at this
  have hy₁y₂ : y₁ ≠ y₂ := fun h ↦ by have := congrFun h 1; simp [y₁, y₂] at this
  have he₁₂ : s(x₀, y₁) ≠ s(x₀, y₂) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hy₁y₂ h
    · exact hx₀y₂ h
  have hedge : H₂.edgeSet = {s(x₀, y₁), s(x₀, y₂)} := by
    refine edgeSet_fromEdgeSet_of_disjoint (Set.disjoint_iff.mpr fun e ⟨he, hdiag⟩ ↦ ?_)
    rw [Sym2.mem_diagSet] at hdiag
    rcases he with rfl | rfl
    · exact hx₀y₁ (Sym2.mk_isDiag_iff.mp hdiag)
    · exact hx₀y₂ (Sym2.mk_isDiag_iff.mp hdiag)
  have hcov : ∀ i : Fin 3,
      IsEdgeCovering (bipartiteB 3 i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i) := by
    intro i
    refine ⟨edgeSubsetL_subset_bipartiteB H₂ i, fun x hx ↦ ?_⟩
    have hxeq : x = x₀ := funext fun j ↦ by simpa [x₀, H₁] using hx j (by simp [H₁])
    rw [hxeq]
    fin_cases i
    · exact ⟨s(x₀, y₁), ⟨hedge ▸ Set.mem_insert _ _, by decide⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(x₀, y₁), ⟨hedge ▸ Set.mem_insert _ _, by decide⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(x₀, y₂), ⟨hedge ▸ Set.mem_insert_of_mem _ rfl, by decide⟩, Sym2.mem_mk_left _ _⟩
  have hmin : IsBMinimalFor H₁ H₂ := by
    rw [isBMinimalFor_iff_edgeCovering]
    refine ⟨hcov, fun e he ↦ ?_⟩
    rw [hedge] at he
    have hx₀S : ∀ i : Fin 3, x₀ ∈ coordSlice (closedNbr H₁ i) {1} := fun i j _ ↦ rfl
    rcases he with rfl | rfl
    · refine ⟨1, fun hc ↦ ?_⟩
      obtain ⟨f, ⟨hfL, hne⟩, _⟩ := hc.exists_mem (hx₀S 1)
      have hf := edgeSubsetL_subset_edgeSet H₂ 1 hfL
      rw [hedge] at hf
      rcases hf with rfl | rfl
      · exact hne rfl
      · have hB := edgeSubsetL_subset_bipartiteB H₂ 1 hfL
        rw [mem_edgeSet, bipartiteB_adj] at hB
        exact hB (by decide)
    · refine ⟨2, fun hc ↦ ?_⟩
      obtain ⟨f, ⟨hfL, hne⟩, _⟩ := hc.exists_mem (hx₀S 2)
      have hf := edgeSubsetL_subset_edgeSet H₂ 2 hfL
      rw [hedge] at hf
      rcases hf with rfl | rfl
      · have hB := edgeSubsetL_subset_bipartiteB H₂ 2 hfL
        rw [mem_edgeSet, bipartiteB_adj] at hB
        exact hB (by decide)
      · exact hne rfl
  refine ⟨H₁, H₂, hmin, fun {d₁} {f₂} ↦ ⟨⟨0, ?_, ?_⟩, ?_⟩⟩
  · have h1 : H₁.degree 0 = 2 := by
      convert complete_graph_degree (V := Fin 3) 0; simp
    have h2 : H₁.minDegree = 2 := by
      convert minDegree_top (V := Fin 3); simp
    exact h1.trans h2.symm
  · refine Set.Subset.antisymm (edgeSubsetL_subset_edgeSet H₂ 0) fun e he ↦ ?_
    rw [hedge] at he
    rcases he with rfl | rfl <;> exact ⟨hedge ▸ by simp, by decide⟩
  · have hfin : H₂.edgeFinset = {s(x₀, y₁), s(x₀, y₂)} := by
      apply Finset.coe_injective
      rw [coe_edgeFinset, hedge, Finset.coe_insert, Finset.coe_singleton]
    have hm : H₁.minDegree = 2 := by
      convert minDegree_top (V := Fin 3); simp
    rw [hfin, Finset.card_pair he₁₂, hm]
    decide

private lemma card_essEdgesL_eq_implies_unique {k : ℕ} {H₁ : SimpleGraph (Fin k)}
    [DecidableRel H₁.Adj] {H₂ : SimpleGraph (Fin k → Fin 2)} [Fintype H₂.edgeSet] {i : Fin k}
    (hcov : IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i))
    (hcard : (essEdgesL H₁ H₂ i).card = 2 ^ (k - H₁.degree i - 1)) :
    ∀ x ∈ coordSlice (closedNbr H₁ i) {1}, ∃ e ∈ essEdgesL H₁ H₂ i,
      x ∈ e ∧ ∀ f ∈ edgeSubsetL H₂ i \ {e}, x ∉ f := by
  classical
  let S : Finset (Fin k → Fin 2) := (coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))).toFinset
  let ψ : essEdgesL H₁ H₂ i → S := fun e ↦
    ⟨(essWitness hcov e).1, Set.mem_toFinset.mpr (essWitness hcov e).2⟩
  have hinj : Function.Injective ψ := fun e₁ e₂ h ↦
    essWitness_inj hcov (Subtype.ext (congrArg (Subtype.val : S → Fin k → Fin 2) h))
  have hScard : S.card = 2 ^ (k - H₁.degree i - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact ncard_coordSlice_closedNbr i
  have hsurj : Function.Surjective ψ :=
    Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by simp [hcard, hScard])) |>.mp hinj
  intro x hxS
  obtain ⟨e, he⟩ := hsurj ⟨x, Set.mem_toFinset.mpr hxS⟩
  have hx_eq : (essWitness hcov e).1 = x := congrArg Subtype.val he
  exact ⟨e.1, e.2, hx_eq ▸ (Classical.choose_spec
    (exists_unique_cover_of_mem_essEdgesL hcov e.2)).2⟩

private lemma disjoint_of_card_biUnion_eq_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (hcard : (s.biUnion t).card = ∑ i ∈ s, (t i).card) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j) := by
  classical
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro e hei hej
  have he_rest : e ∈ (s.erase j).biUnion t :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, hei⟩
  have hsplit : s.biUnion t = (s.erase j).biUnion t ∪ t j := by
    conv_lhs => rw [← Finset.insert_erase hj, Finset.biUnion_insert, Finset.union_comm]
  have hcup : (s.biUnion t).card < ((s.erase j).biUnion t).card + (t j).card := by
    have hinter : 0 < ((s.erase j).biUnion t ∩ t j).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he_rest, hej⟩⟩
    have hadd := Finset.card_union_add_card_inter ((s.erase j).biUnion t) (t j)
    rw [← hsplit] at hadd; omega
  have hle : ((s.erase j).biUnion t).card + (t j).card ≤ ∑ x ∈ s, (t x).card := by
    calc ((s.erase j).biUnion t).card + (t j).card
        ≤ (∑ x ∈ s.erase j, (t x).card) + (t j).card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
      _ = ∑ x ∈ s, (t x).card := by
        rw [add_comm, Finset.add_sum_erase s (fun x ↦ (t x).card) hj]
  omega

/-- Characterization of attaining the upper edge-count bound for `H₁`-minimal graphs. -/
theorem isBMinimalFor_card_edgeFinset_eq_upper_iff {k : ℕ}
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    [DecidableRel H₁.Adj] [Fintype H₂.edgeSet] (hmin : IsBMinimalFor H₁ H₂) :
    #H₂.edgeFinset = ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) ↔
      (∀ x : Fin k → Fin 2, ∀ e ∈ H₂.edgeSet, (coverIdxSet H₁ H₂ x e).ncard ≤ 1) ∧
      (∀ x y : Fin k → Fin 2, x ≠ y → ∀ e ∈ H₂.edgeSet,
        coverIdxSet H₁ H₂ x e = ∅ ∨ coverIdxSet H₁ H₂ y e = ∅) ∧
      (∀ x : Fin k → Fin 2, ∀ e ∈ H₂.edgeSet, ∀ f ∈ H₂.edgeSet,
        e ≠ f → Disjoint (coverIdxSet H₁ H₂ x e) (coverIdxSet H₁ H₂ x f)) := by
  have hcov := (isBMinimalFor_iff_edgeCovering.mp hmin).1
  have hall := (isBMinimalFor_iff_allCoverIdxSet.mp hmin).1
  have huniq := (isBMinimalFor_iff_allCoverIdxSet.mp hmin).2
  constructor
  · intro heq
    have hbiUnion : (Finset.univ.biUnion (essEdgesL H₁ H₂)).card =
        ∑ i : Fin k, (essEdgesL H₁ H₂ i).card := by
      have h1 : (Finset.univ.biUnion (essEdgesL H₁ H₂)).card =
          ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) := by rw [biUnion_essEdgesL_eq hmin, heq]
      have h2 : (Finset.univ.biUnion (essEdgesL H₁ H₂)).card ≤
          ∑ i : Fin k, (essEdgesL H₁ H₂ i).card := Finset.card_biUnion_le
      have h3 : ∑ i : Fin k, (essEdgesL H₁ H₂ i).card ≤ ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) :=
        Finset.sum_le_sum fun i _ ↦ card_essEdgesL_le (hcov i)
      omega
    have hc1 : ∀ i : Fin k, (essEdgesL H₁ H₂ i).card = 2 ^ (k - H₁.degree i - 1) := by
      have hle : ∀ i : Fin k, (essEdgesL H₁ H₂ i).card ≤ 2 ^ (k - H₁.degree i - 1) :=
        fun i ↦ card_essEdgesL_le (hcov i)
      have hsum_eq : ∑ i : Fin k, (essEdgesL H₁ H₂ i).card =
          ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) := by
        rw [← hbiUnion, biUnion_essEdgesL_eq hmin, heq]
      intro i; by_contra hne
      have hlt := Finset.sum_lt_sum (fun j _ ↦ hle j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
      omega
    have hc2 : ∀ i j : Fin k, i ≠ j → Disjoint (essEdgesL H₁ H₂ i) (essEdgesL H₁ H₂ j) :=
      fun i j hij ↦ disjoint_of_card_biUnion_eq_sum Finset.univ (essEdgesL H₁ H₂) hbiUnion
        i (Finset.mem_univ i) j (Finset.mem_univ j) hij
    have hmem_ess : ∀ {x : Fin k → Fin 2} {e : Sym2 (Fin k → Fin 2)} {i : Fin k},
        i ∈ coverIdxSet H₁ H₂ x e → e ∈ essEdgesL H₁ H₂ i := by
      intro x e i hi
      rw [mem_coverIdxSet] at hi
      obtain ⟨e₀, he₀, _, hnot⟩ := card_essEdgesL_eq_implies_unique (hcov i) (hc1 i) x hi.1
      by_contra hne_ess
      exact hnot e ⟨hi.2.1, fun h ↦ hne_ess (h ▸ he₀)⟩ hi.2.2
    refine ⟨fun x e _ ↦ ?_, fun x y hxy e _ ↦ ?_, fun x e _ f _ hef ↦ ?_⟩
    · rw [Set.ncard_le_one_iff_subsingleton]
      intro i hi j hj; by_contra hij
      exact Finset.disjoint_left.mp (hc2 i j hij) (hmem_ess hi) (hmem_ess hj)
    · by_contra hnot
      rw [not_or] at hnot
      obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hnot.1
      obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr hnot.2
      have hij : i ≠ j := by
        rintro rfl; rw [mem_coverIdxSet] at hi hj
        exact hxy (eq_of_mem_mem_bipartiteB (edgeSubsetL_subset_bipartiteB H₂ i hi.2.1)
          hi.1 hj.1 hi.2.2 hj.2.2)
      exact Finset.disjoint_left.mp (hc2 i j hij) (hmem_ess hi) (hmem_ess hj)
    · refine Set.disjoint_left.mpr fun i hie hif ↦ ?_
      rw [mem_coverIdxSet] at hie hif
      obtain ⟨e₀, _, _, hnot⟩ := card_essEdgesL_eq_implies_unique (hcov i) (hc1 i) x hie.1
      have h1 : e = e₀ := by by_contra hne; exact hnot e ⟨hie.2.1, hne⟩ hie.2.2
      have h2 : f = e₀ := by by_contra hne; exact hnot f ⟨hif.2.1, hne⟩ hif.2.2
      exact hef (h1.trans h2.symm)
  · rintro ⟨ha, hb, hc⟩
    classical
    let S : Fin k → Finset (Fin k → Fin 2) :=
      fun i ↦ (coordSlice (closedNbr H₁ i) ({1} : Set (Fin 2))).toFinset
    let P : Finset ((i : Fin k) × (Fin k → Fin 2)) := Finset.univ.sigma S
    have hPcard : P.card = ∑ i : Fin k, 2 ^ (k - H₁.degree i - 1) := by
      simp only [P, Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact ncard_coordSlice_closedNbr i
    rw [← hPcard]
    have hexists : ∀ p ∈ P, ∃ e ∈ H₂.edgeFinset, p.1 ∈ coverIdxSet H₁ H₂ p.2 e := by
      rintro ⟨i, x⟩ hp
      simp only [P, S, Finset.mem_sigma, Finset.mem_univ, true_and, Set.mem_toFinset] at hp
      have hi : i ∈ allCoverIdxSet H₁ H₂ x := by rw [hall x]; exact hp
      obtain ⟨e, he, hie⟩ := mem_allCoverIdxSet.mp hi
      exact ⟨e, mem_edgeFinset.mpr he, hie⟩
    symm
    refine Finset.card_bij (fun p hp ↦ Classical.choose (hexists p hp))
      (fun p hp ↦ (Classical.choose_spec (hexists p hp)).1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · set e₁ := Classical.choose (hexists p₁ hp₁)
      have h1 := Classical.choose_spec (hexists p₁ hp₁)
      have h2 := Classical.choose_spec (hexists p₂ hp₂)
      have he₁ : p₂.1 ∈ coverIdxSet H₁ H₂ p₂.2 e₁ := heq ▸ h2.2
      have hxy : p₁.2 = p₂.2 := by
        by_contra hne
        rcases hb p₁.2 p₂.2 hne _ (mem_edgeFinset.mp h1.1) with h0 | h0
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp h0 _ h1.2)
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp h0 _ he₁)
      have he₁' : p₂.1 ∈ coverIdxSet H₁ H₂ p₁.2 e₁ := by rw [hxy]; exact he₁
      have hij : p₁.1 = p₂.1 :=
        Set.ncard_le_one_iff_subsingleton.mp (ha p₁.2 _ (mem_edgeFinset.mp h1.1)) h1.2 he₁'
      rcases p₁ with ⟨i₁, x₁⟩; rcases p₂ with ⟨i₂, x₂⟩
      dsimp at hxy hij; subst hij; subst hxy; rfl
    · obtain ⟨x, i, hi⟩ := huniq e (mem_edgeFinset.mp he)
      rw [mem_uniqueCoverIdxSet] at hi
      have hp : (⟨i, x⟩ : (i : Fin k) × (Fin k → Fin 2)) ∈ P := by
        simp only [P, S, Finset.mem_sigma, Finset.mem_univ, true_and, Set.mem_toFinset]
        exact (mem_coverIdxSet.mp hi.1).1
      refine ⟨⟨i, x⟩, hp, ?_⟩
      have hs := Classical.choose_spec (hexists ⟨i, x⟩ hp)
      by_contra hne
      exact Set.disjoint_left.mp
        (hc x _ (mem_edgeFinset.mp hs.1) e (mem_edgeFinset.mp he) hne) hs.2 hi.1

end EdgeBounds

end Papers.arxiv_2101_02838
