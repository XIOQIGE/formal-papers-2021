module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Brown, "Counting Divisions of a
   $2\times n$ Rectangular Grid", arXiv:2106.14755, https://arxiv.org/abs/2106.14755. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2106_14755.Defs

/-!
# Graph-Theoretic Cut-Set Bijection for Divisions of a $2 \times n$ Grid

This module establishes the bijection between $k$-piece divisions of the $2 \times n$ rectangular
grid and valid edge-removal sets of `Combinatorics.Grid.rectGridGraph 2 n` whose deletion leaves
$k$ connected components and separates the endpoints of every removed edge.

## Main declarations
- `Papers.arxiv_2106_14755.IsValidCutSet`, `Papers.arxiv_2106_14755.validCutSets`: valid cut
  sets of `rectGridGraph 2 n` and the finite set of valid cut sets yielding $k$ connected
  components.
- `Papers.arxiv_2106_14755.divisionOfCutSet`: the partition of the $2 \times n$ board into the
  connected components of `(rectGridGraph 2 n).deleteEdges C`.
- `Papers.arxiv_2106_14755.isDivision_divisionOfCutSet`,
  `Papers.arxiv_2106_14755.parts_card_divisionOfCutSet`,
  `Papers.arxiv_2106_14755.divisionOfCutSet_cutSet`,
  `Papers.arxiv_2106_14755.cutSet_divisionOfCutSet`: mutual inverse properties of `cutSet` and
  `divisionOfCutSet`.
- `Papers.arxiv_2106_14755.divisionsEquivValidCutSets`,
  `Papers.arxiv_2106_14755.divisionCount_eq_card_validCutSets`: the explicit bijection between
  `divisions k n` and `validCutSets k n` and the resulting cardinality identity under standard
  Lean axioms.
- `Papers.arxiv_2106_14755.cutSet_exampleDivision_mem`: concrete check on `exampleDivision`.

## Source correspondence
- `main.tex` (`arXiv:2106.14755`): cut definition (line 51) and
  Section 4 graph-theoretic edge-removal equivalence (lines 270–272).
-/

public section

namespace Papers.arxiv_2106_14755

open Combinatorics.Grid

section ValidCutSets

/-- A set of pairs of squares is a valid cut set of the $2 \times n$ board if every element is an
edge of `rectGridGraph 2 n` and deleting those edges leaves the endpoints of every deleted edge
in different connected components. -/
def IsValidCutSet (n : ℕ) (C : Finset (Sym2 (Fin 2 × Fin n))) : Prop :=
  (C : Set (Sym2 (Fin 2 × Fin n))) ⊆ (rectGridGraph 2 n).edgeSet ∧
    ∀ u v : Fin 2 × Fin n, s(u, v) ∈ C →
      ¬ ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u v

/-- Definitional characterization of `IsValidCutSet`. -/
lemma isValidCutSet_iff {n : ℕ} {C : Finset (Sym2 (Fin 2 × Fin n))} :
    IsValidCutSet n C ↔
      (C : Set (Sym2 (Fin 2 × Fin n))) ⊆ (rectGridGraph 2 n).edgeSet ∧
        ∀ u v : Fin 2 × Fin n, s(u, v) ∈ C →
          ¬ ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u v :=
  Iff.rfl

/-- The finite set of all valid cut sets of the $2 \times n$ board whose removal decomposes
`rectGridGraph 2 n` into $k$ connected components. -/
noncomputable def validCutSets (k n : ℕ) : Finset (Finset (Sym2 (Fin 2 × Fin n))) := by
  classical
  exact Finset.univ.filter fun C ↦
    IsValidCutSet n C ∧
      Nat.card ((rectGridGraph 2 n).deleteEdges
        (C : Set (Sym2 (Fin 2 × Fin n)))).ConnectedComponent = k

/-- Membership characterization for `validCutSets`. -/
@[simp] lemma mem_validCutSets {k n : ℕ} {C : Finset (Sym2 (Fin 2 × Fin n))} :
    C ∈ validCutSets k n ↔
      IsValidCutSet n C ∧
        Nat.card ((rectGridGraph 2 n).deleteEdges
          (C : Set (Sym2 (Fin 2 × Fin n)))).ConnectedComponent = k := by
  classical
  simp [validCutSets]

/-- The partition of the $2 \times n$ board induced by the connected components of the grid graph
after deleting the edges in `C`. -/
noncomputable def divisionOfCutSet {n : ℕ} (C : Finset (Sym2 (Fin 2 × Fin n))) :
    Finpartition (Finset.univ : Finset (Fin 2 × Fin n)) := by
  classical
  exact Finpartition.ofSetoid
    ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).reachableSetoid

/-- Membership in a part of `divisionOfCutSet C` is reachability after deleting the edges in
`C`. -/
@[simp] lemma mem_part_divisionOfCutSet_iff {n : ℕ}
    {C : Finset (Sym2 (Fin 2 × Fin n))} {u v : Fin 2 × Fin n} :
    v ∈ (divisionOfCutSet C).part u ↔
      ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u v := by
  classical
  dsimp only [divisionOfCutSet]
  convert Finpartition.mem_part_ofSetoid_iff_rel
    (s := ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).reachableSetoid)
    (a := u) (b := v)

/-- Two squares share a part in `divisionOfCutSet C` if and only if they are reachable from each
other after deleting the edges in `C`. -/
lemma part_divisionOfCutSet_eq_iff {n : ℕ}
    {C : Finset (Sym2 (Fin 2 × Fin n))} {u v : Fin 2 × Fin n} :
    (divisionOfCutSet C).part u = (divisionOfCutSet C).part v ↔
      ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u v := by
  constructor
  · intro h
    have hv : v ∈ (divisionOfCutSet C).part u := by
      rw [h]
      exact (divisionOfCutSet C).mem_part_self.mpr (Finset.mem_univ v)
    exact mem_part_divisionOfCutSet_iff.mp hv
  · intro huv
    ext w
    simp only [mem_part_divisionOfCutSet_iff]
    exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

end ValidCutSets

section Bijection

private lemma induce_reachable_of_deleteEdges_walk {n : ℕ}
    {C : Finset (Sym2 (Fin 2 × Fin n))} {u₀ a b : Fin 2 × Fin n}
    (w : ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Walk a b)
    (ha : a ∈ (divisionOfCutSet C).part u₀)
    (hb : b ∈ (divisionOfCutSet C).part u₀) :
    ((rectGridGraph 2 n).induce (((divisionOfCutSet C).part u₀ : Finset _) :
      Set (Fin 2 × Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hadj w' ih =>
    have hy : y ∈ (divisionOfCutSet C).part u₀ :=
      mem_part_divisionOfCutSet_iff.mpr
        ((mem_part_divisionOfCutSet_iff.mp ha).trans hadj.reachable)
    have hxy : ((rectGridGraph 2 n).induce (((divisionOfCutSet C).part u₀ : Finset _) :
        Set (Fin 2 × Fin n))).Adj ⟨x, ha⟩ ⟨y, hy⟩ :=
      (SimpleGraph.deleteEdges_adj.mp hadj).1
    exact hxy.reachable.trans (ih hy hb)

/-- Every connected component of `(rectGridGraph 2 n).deleteEdges C` is connected in
`rectGridGraph 2 n`, so `divisionOfCutSet C` is always a valid division. -/
theorem isDivision_divisionOfCutSet {n : ℕ} (C : Finset (Sym2 (Fin 2 × Fin n))) :
    IsDivision n (divisionOfCutSet C) := by
  rw [isDivision_iff]
  intro P hP
  rcases (divisionOfCutSet C).nonempty_of_mem_parts hP with ⟨u₀, hu₀⟩
  have hPeq : P = (divisionOfCutSet C).part u₀ :=
    (divisionOfCutSet C).eq_of_mem_parts hP
      ((divisionOfCutSet C).part_mem.mpr (Finset.mem_univ u₀))
      hu₀ ((divisionOfCutSet C).mem_part_self.mpr (Finset.mem_univ u₀))
  subst hPeq
  rw [isPiece_iff]
  have : Nonempty (((divisionOfCutSet C).part u₀ : Finset _) : Set (Fin 2 × Fin n)) :=
    ⟨⟨u₀, (divisionOfCutSet C).mem_part_self.mpr (Finset.mem_univ u₀)⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hx : ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u₀ x.1 :=
    mem_part_divisionOfCutSet_iff.mp x.2
  have hy : ((rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))).Reachable u₀ y.1 :=
    mem_part_divisionOfCutSet_iff.mp y.2
  rcases hx.symm.trans hy with ⟨w⟩
  exact induce_reachable_of_deleteEdges_walk w x.2 y.2

/-- The number of parts of `divisionOfCutSet C` equals the number of connected components of
`(rectGridGraph 2 n).deleteEdges C`. -/
theorem parts_card_divisionOfCutSet {n : ℕ} (C : Finset (Sym2 (Fin 2 × Fin n))) :
    (divisionOfCutSet C).parts.card =
      Nat.card ((rectGridGraph 2 n).deleteEdges
        (C : Set (Sym2 (Fin 2 × Fin n)))).ConnectedComponent := by
  let H := (rectGridGraph 2 n).deleteEdges (C : Set (Sym2 (Fin 2 × Fin n)))
  let e : H.ConnectedComponent ≃ {P // P ∈ (divisionOfCutSet C).parts} :=
    { toFun := SimpleGraph.ConnectedComponent.lift
        (fun u ↦ ⟨(divisionOfCutSet C).part u,
          (divisionOfCutSet C).part_mem.mpr (Finset.mem_univ u)⟩)
        (fun _ _ p _ ↦ Subtype.ext (part_divisionOfCutSet_eq_iff.mpr p.reachable))
      invFun := fun P ↦
        H.connectedComponentMk ((divisionOfCutSet C).nonempty_of_mem_parts P.2).choose
      left_inv := fun c ↦ c.ind fun u ↦ by
        simp only [SimpleGraph.ConnectedComponent.lift_mk]
        have hmem :
            ((divisionOfCutSet C).nonempty_of_mem_parts
              ((divisionOfCutSet C).part_mem.mpr (Finset.mem_univ u))).choose ∈
              (divisionOfCutSet C).part u :=
          ((divisionOfCutSet C).nonempty_of_mem_parts
            ((divisionOfCutSet C).part_mem.mpr (Finset.mem_univ u))).choose_spec
        exact SimpleGraph.ConnectedComponent.sound
          (mem_part_divisionOfCutSet_iff.mp hmem).symm
      right_inv := fun P ↦ by
        simp only [SimpleGraph.ConnectedComponent.lift_mk]
        apply Subtype.ext
        have hmem :
            ((divisionOfCutSet C).nonempty_of_mem_parts P.2).choose ∈ P.1 :=
          ((divisionOfCutSet C).nonempty_of_mem_parts P.2).choose_spec
        exact (divisionOfCutSet C).eq_of_mem_parts
          ((divisionOfCutSet C).part_mem.mpr (Finset.mem_univ _)) P.2
          ((divisionOfCutSet C).mem_part_self.mpr (Finset.mem_univ _)) hmem }
  have hcard : Nat.card H.ConnectedComponent =
      Nat.card {P // P ∈ (divisionOfCutSet C).parts} :=
    Nat.card_congr e
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma part_eq_of_deleteEdges_cutSet_walk {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} {u v : Fin 2 × Fin n}
    (w : ((rectGridGraph 2 n).deleteEdges (cutSet D : Set (Sym2 (Fin 2 × Fin n)))).Walk u v) :
    D.part u = D.part v := by
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rcases SimpleGraph.deleteEdges_adj.mp hadj with ⟨hgrid, hnotcut⟩
    have hab : D.part a = D.part b := by
      by_contra hne
      apply hnotcut
      rw [Finset.mem_coe, mem_cutSet, isCut_mk_iff]
      exact ⟨hgrid, hne⟩
    exact hab.trans ih

private lemma deleteEdges_cutSet_reachable_of_induce_walk {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} {P : Finset (Fin 2 × Fin n)}
    (hP : P ∈ D.parts) {x y : (P : Set (Fin 2 × Fin n))}
    (w : ((rectGridGraph 2 n).induce (P : Set (Fin 2 × Fin n))).Walk x y) :
    ((rectGridGraph 2 n).deleteEdges
      (cutSet D : Set (Sym2 (Fin 2 × Fin n)))).Reachable x.1 y.1 := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    have haP : D.part a.1 = P :=
      D.eq_of_mem_parts (D.part_mem.mpr (Finset.mem_univ a.1)) hP
        (D.mem_part_self.mpr (Finset.mem_univ a.1)) a.2
    have hbP : D.part b.1 = P :=
      D.eq_of_mem_parts (D.part_mem.mpr (Finset.mem_univ b.1)) hP
        (D.mem_part_self.mpr (Finset.mem_univ b.1)) b.2
    have hnotcut : s(a.1, b.1) ∉ (cutSet D : Set (Sym2 (Fin 2 × Fin n))) := by
      rw [Finset.mem_coe, mem_cutSet, isCut_mk_iff]
      intro h
      exact h.2 (haP.trans hbP.symm)
    have hadj' :
        ((rectGridGraph 2 n).deleteEdges
          (cutSet D : Set (Sym2 (Fin 2 × Fin n)))).Adj a.1 b.1 :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotcut⟩
    exact hadj'.reachable.trans ih

private lemma deleteEdges_cutSet_reachable_iff {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} (hD : IsDivision n D)
    {u v : Fin 2 × Fin n} :
    ((rectGridGraph 2 n).deleteEdges (cutSet D : Set (Sym2 (Fin 2 × Fin n)))).Reachable u v ↔
      D.part u = D.part v := by
  constructor
  · rintro ⟨w⟩
    exact part_eq_of_deleteEdges_cutSet_walk w
  · intro huv
    have hP : D.part u ∈ D.parts := D.part_mem.mpr (Finset.mem_univ u)
    have hpiece : ((rectGridGraph 2 n).induce (D.part u : Set (Fin 2 × Fin n))).Connected :=
      isPiece_iff.mp (hD.isPiece_part u)
    have hu : u ∈ D.part u := D.mem_part_self.mpr (Finset.mem_univ u)
    have hv : v ∈ D.part u := by
      rw [huv]
      exact D.mem_part_self.mpr (Finset.mem_univ v)
    rcases hpiece.preconnected ⟨u, hu⟩ ⟨v, hv⟩ with ⟨w⟩
    exact deleteEdges_cutSet_reachable_of_induce_walk hP w

/-- Deleting the cut set of a division recovers the original division as its connected-component
partition. -/
theorem divisionOfCutSet_cutSet {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} (hD : IsDivision n D) :
    divisionOfCutSet (cutSet D) = D := by
  have hpart : ∀ u : Fin 2 × Fin n, (divisionOfCutSet (cutSet D)).part u = D.part u := by
    intro u
    ext v
    rw [mem_part_divisionOfCutSet_iff, deleteEdges_cutSet_reachable_iff hD]
    constructor
    · intro h
      rw [h]
      exact D.mem_part_self.mpr (Finset.mem_univ v)
    · intro hv
      exact D.eq_of_mem_parts (D.part_mem.mpr (Finset.mem_univ u))
        (D.part_mem.mpr (Finset.mem_univ v)) hv (D.mem_part_self.mpr (Finset.mem_univ v))
  ext P
  constructor
  · intro hP
    rcases (divisionOfCutSet (cutSet D)).nonempty_of_mem_parts hP with ⟨u, hu⟩
    have heq : P = (divisionOfCutSet (cutSet D)).part u :=
      (divisionOfCutSet (cutSet D)).eq_of_mem_parts hP
        ((divisionOfCutSet (cutSet D)).part_mem.mpr (Finset.mem_univ u)) hu
        ((divisionOfCutSet (cutSet D)).mem_part_self.mpr (Finset.mem_univ u))
    rw [heq, hpart u]
    exact D.part_mem.mpr (Finset.mem_univ u)
  · intro hP
    rcases D.nonempty_of_mem_parts hP with ⟨u, hu⟩
    have heq : P = D.part u :=
      D.eq_of_mem_parts hP (D.part_mem.mpr (Finset.mem_univ u)) hu
        (D.mem_part_self.mpr (Finset.mem_univ u))
    rw [heq, ← hpart u]
    exact (divisionOfCutSet (cutSet D)).part_mem.mpr (Finset.mem_univ u)

/-- Taking the cut set of the connected-component partition `divisionOfCutSet C` recovers `C`
whenever `C` is a valid cut set. -/
theorem cutSet_divisionOfCutSet {n : ℕ} {C : Finset (Sym2 (Fin 2 × Fin n))}
    (hC : IsValidCutSet n C) :
    cutSet (divisionOfCutSet C) = C := by
  rcases isValidCutSet_iff.mp hC with ⟨hsub, hsep⟩
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutSet, isCut_mk_iff, ne_eq, part_divisionOfCutSet_eq_iff]
    constructor
    · rintro ⟨hadj, hnreach⟩
      by_contra hnot
      exact hnreach (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot⟩).reachable
    · intro hmem
      exact ⟨hsub hmem, hsep u v hmem⟩

/-- The cut set of any $k$-piece division belongs to `validCutSets k n`. -/
theorem cutSet_mem_validCutSets {k n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))}
    (hD : D ∈ divisions k n) :
    cutSet D ∈ validCutSets k n := by
  rcases mem_divisions.mp hD with ⟨hdiv, hcard⟩
  rw [mem_validCutSets]
  refine ⟨?_, ?_⟩
  · rw [isValidCutSet_iff]
    refine ⟨?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        exact (isCut_mk_iff.mp (mem_cutSet.mp he)).1
    · intro u v huv hreach
      have hne : D.part u ≠ D.part v := (isCut_mk_iff.mp (mem_cutSet.mp huv)).2
      have heq : (divisionOfCutSet (cutSet D)).part u = (divisionOfCutSet (cutSet D)).part v :=
        part_divisionOfCutSet_eq_iff.mpr hreach
      rw [divisionOfCutSet_cutSet hdiv] at heq
      exact hne heq
  · rw [← parts_card_divisionOfCutSet (cutSet D), divisionOfCutSet_cutSet hdiv, hcard]

/-- The connected-component partition of any valid cut set in `validCutSets k n` belongs to
`divisions k n`. -/
theorem divisionOfCutSet_mem_divisions {k n : ℕ} {C : Finset (Sym2 (Fin 2 × Fin n))}
    (hC : C ∈ validCutSets k n) :
    divisionOfCutSet C ∈ divisions k n := by
  rw [mem_divisions]
  refine ⟨isDivision_divisionOfCutSet C, ?_⟩
  rw [parts_card_divisionOfCutSet C]
  exact (mem_validCutSets.mp hC).2

/-- Explicit bijection between $k$-piece divisions of the $2 \times n$ board and valid cut sets
whose removal decomposes `rectGridGraph 2 n` into $k$ connected components. -/
noncomputable def divisionsEquivValidCutSets (k n : ℕ) :
    {D // D ∈ divisions k n} ≃ {C // C ∈ validCutSets k n} where
  toFun D := ⟨cutSet D.1, cutSet_mem_validCutSets D.2⟩
  invFun C := ⟨divisionOfCutSet C.1, divisionOfCutSet_mem_divisions C.2⟩
  left_inv D := Subtype.ext (divisionOfCutSet_cutSet (mem_divisions.mp D.2).1)
  right_inv C := Subtype.ext (cutSet_divisionOfCutSet (mem_validCutSets.mp C.2).1)

/-- Forward map of `divisionsEquivValidCutSets`. -/
@[simp] lemma divisionsEquivValidCutSets_apply (k n : ℕ) (D : {D // D ∈ divisions k n}) :
    divisionsEquivValidCutSets k n D = ⟨cutSet D.1, cutSet_mem_validCutSets D.2⟩ := by rfl

/-- Inverse map of `divisionsEquivValidCutSets`. -/
@[simp] lemma divisionsEquivValidCutSets_symm_apply (k n : ℕ) (C : {C // C ∈ validCutSets k n}) :
    (divisionsEquivValidCutSets k n).symm C =
      ⟨divisionOfCutSet C.1, divisionOfCutSet_mem_divisions C.2⟩ := by rfl

/-- Counting $k$-piece divisions of the $2 \times n$ board is equivalent to counting valid cut
sets whose deletion leaves $k$ connected components. -/
theorem divisionCount_eq_card_validCutSets (k n : ℕ) :
    divisionCount k n = (validCutSets k n).card := by
  rw [divisionCount_def, ← Fintype.card_coe (divisions k n),
    ← Fintype.card_coe (validCutSets k n)]
  exact Fintype.card_congr (divisionsEquivValidCutSets k n)

/-- The cut set of the concrete $3$-piece division `exampleDivision` of the $2 \times 4$ board is
a valid cut set decomposing `rectGridGraph 2 4` into $3$ connected components. -/
theorem cutSet_exampleDivision_mem : cutSet exampleDivision ∈ validCutSets 3 4 :=
  cutSet_mem_validCutSets exampleDivision_mem_divisions

end Bijection

end Papers.arxiv_2106_14755
