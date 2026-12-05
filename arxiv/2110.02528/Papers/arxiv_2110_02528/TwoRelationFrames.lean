module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Paula
   Menchón, Ricardo O. Rodriguez, "Algebras and relational frames for G\"{o}del modal logic and
   some of its extensions", arXiv:2110.02528, https://arxiv.org/abs/2110.02528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02528.Defs

/-!
# Forest Frames with Two Relations, OR-Frames, and Palmigiano Frames (`arXiv:2110.02528`)

This module formalizes Section 4 (``) of Flaminio, Godo, Menchón, and
Rodriguez, *Algebras and relational frames for Gödel modal logic and some of its extensions*
(`arXiv:2110.02528`):
1. Relational-composition identities characterizing `(M)` and `(A)`.
2. The OR-closure `(RBox ∘r (· ≥ ·), RDiamond ∘r (· ≤ ·))` of a forest frame: preservation of
   forest frames, downward/upward-closure descriptions, idempotence under `(OR1)`/`(OR2)`
   composition, invariance of `lowerBoxOp`, `lowerDiamondOp`, and `complexHeytingModalAlgebra`, and
   embedding of forest frames into Orłowska–Rewitzky frames (`IsORFrame`).
3. A three-point forest frame (`OrExPoset`, `exOrRBox`, `exOrRDiamond`) separating forest frames
   from `IsORFrame`.
4. Inclusion of forest frames into Palmigiano frames (`IsPalmigianoFrame`), the P-closure
   `((· ≥ ·) ∘r RBox, (· ≤ ·) ∘r RDiamond)`, preservation of forest frames and complex modal
   algebras, and a four-point tree (`PTreePoset`, `exPRBox`, `exPRDiamond`) separating
   `IsPalmigianoFrame` from `IsForestFrame`.
5. Explicit first-order quantifier characterizations of `(OR1)`, `(OR2)`, `(P1)`, and `(P2)`.

## Main declarations

- `Papers.arxiv_2110_02528.hasMonoFirst_iff_geRel_comp_eq`,
  `Papers.arxiv_2110_02528.hasAntiFirst_iff_leRel_comp_eq`: relational-composition identities
  for `(M)` and `(A)`.
- `Papers.arxiv_2110_02528.isForestFrame_orClose`,
  `Papers.arxiv_2110_02528.orCloseBox_setOf_eq_lowerClosure`,
  `Papers.arxiv_2110_02528.orCloseDiamond_setOf_eq_upperClosure`,
  `Papers.arxiv_2110_02528.orCloseBox_idem`, `Papers.arxiv_2110_02528.orCloseDiamond_idem`,
  `Papers.arxiv_2110_02528.lowerDiamondOp_comp_leRel`,
  `Papers.arxiv_2110_02528.lowerBoxOp_comp_geRel`,
  `Papers.arxiv_2110_02528.complexHeytingModalAlgebra_orClose_eq`,
  `Papers.arxiv_2110_02528.IsORFrame.isForestFrame`,
  `Papers.arxiv_2110_02528.isORFrame_orClose`,
  `Papers.arxiv_2110_02528.IsForestFrame.isGodelAlgebra_lowerSet`: OR-closure and comparison
  between forest frames and Orłowska–Rewitzky frames.
- `Papers.arxiv_2110_02528.OrExPoset`, `Papers.arxiv_2110_02528.exOrRBox`,
  `Papers.arxiv_2110_02528.exOrRDiamond`, `Papers.arxiv_2110_02528.exOr_isForestFrame`,
  `Papers.arxiv_2110_02528.not_hasOR1_exOrRBox`,
  `Papers.arxiv_2110_02528.not_hasOR2_exOrRDiamond`,
  `Papers.arxiv_2110_02528.not_isORFrame_exOr`,
  `Papers.arxiv_2110_02528.exOrRBox_comp_geRel_iff`,
  `Papers.arxiv_2110_02528.exOrRDiamond_comp_leRel_iff`: three-point forest frame that is not
  an OR-frame.
- `Papers.arxiv_2110_02528.IsForestFrame.isPalmigianoFrame`,
  `Papers.arxiv_2110_02528.isForestFrame_pClose`,
  `Papers.arxiv_2110_02528.lowerDiamondOp_leRel_comp`,
  `Papers.arxiv_2110_02528.lowerBoxOp_geRel_comp`,
  `Papers.arxiv_2110_02528.complexHeytingModalAlgebra_pClose_eq`: inclusion of forest frames in
  Palmigiano frames and operator invariance of P-closure.
- `Papers.arxiv_2110_02528.PTreePoset`, `Papers.arxiv_2110_02528.exPRBox`,
  `Papers.arxiv_2110_02528.exPRDiamond`, `Papers.arxiv_2110_02528.exP_isPalmigianoFrame`,
  `Papers.arxiv_2110_02528.not_hasMonoFirst_exPRBox`,
  `Papers.arxiv_2110_02528.not_hasAntiFirst_exPRDiamond`,
  `Papers.arxiv_2110_02528.not_isForestFrame_exP`,
  `Papers.arxiv_2110_02528.geRel_comp_exPRBox_iff`,
  `Papers.arxiv_2110_02528.exPRBox_comp_geRel_iff`,
  `Papers.arxiv_2110_02528.leRel_comp_exPRDiamond_iff`,
  `Papers.arxiv_2110_02528.exPRDiamond_comp_leRel_iff`: four-point Palmigiano frame that is not
  a forest frame.
- `Papers.arxiv_2110_02528.hasOR1_iff_forall`, `Papers.arxiv_2110_02528.hasOR2_iff_forall`,
  `Papers.arxiv_2110_02528.hasP1_iff_forall`, `Papers.arxiv_2110_02528.hasP2_iff_forall`:
  first-order quantifier characterizations.

## Source correspondence

- `Capitulov2_6.tex` (lines 468–906, Section 4,
  ``, `arXiv:2110.02528`):
  - Remark `\ref{remMA}` (lines 484–496): `hasMonoFirst_iff_geRel_comp_eq`,
    `hasAntiFirst_iff_leRel_comp_eq`.
  - Equation `(\ref{eqRprime})` and Proposition `\ref{prop:Rprime}` (lines 498–522):
    `isForestFrame_orClose`, `orCloseBox_setOf_eq_lowerClosure`,
    `orCloseDiamond_setOf_eq_upperClosure`, `orCloseBox_idem`, `orCloseDiamond_idem`.
  - Lemma `\ref{diamond}` and surrounding algebra identity (lines 536–550):
    `lowerDiamondOp_comp_leRel`, `lowerBoxOp_comp_geRel`,
    `complexHeytingModalAlgebra_orClose_eq`.
  - Corollary `\ref{cor:HKframe}` and class inclusion (lines 553–574): `IsORFrame.isForestFrame`,
    `isORFrame_orClose`, `complexHeytingModalAlgebra_orClose_eq`.
  - Example `\ref{EXOrForest}` (lines 575–660, Figures `\ref{fig2}`, `\ref{fig1}`):
    `OrExPoset`, `exOrRBox`, `exOrRDiamond`, `exOr_isForestFrame`, `not_hasOR1_exOrRBox`,
    `not_hasOR2_exOrRDiamond`, `not_isORFrame_exOr`, `exOrRBox_comp_geRel_iff`,
    `exOrRDiamond_comp_leRel_iff`.
  - Proposition and P-closure results (lines 666–702, Equation `(\ref{eqRsecond})`):
    `IsForestFrame.isPalmigianoFrame`, `isForestFrame_pClose`, `lowerDiamondOp_leRel_comp`,
    `lowerBoxOp_geRel_comp`, `complexHeytingModalAlgebra_pClose_eq`.
  - Example `\ref{EXPForest}` (lines 704–761, Figure `\ref{FigTree}`): `PTreePoset`,
    `exPRBox`, `exPRDiamond`, `exP_isPalmigianoFrame`, `not_hasMonoFirst_exPRBox`,
    `not_hasAntiFirst_exPRDiamond`, `not_isForestFrame_exP`, `geRel_comp_exPRBox_iff`,
    `exPRBox_comp_geRel_iff`, `leRel_comp_exPRDiamond_iff`, `exPRDiamond_comp_leRel_iff`.
  - First-order remark (lines 763–906, Figures `\ref{Fig:RelationsBox}`,
    `\ref{Fig:RelationsDiamond}`): `hasOR1_iff_forall`, `hasOR2_iff_forall`,
    `hasP1_iff_forall`, `hasP2_iff_forall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

/-! ### Relational identities for `(M)` and `(A)` -/

section MonotonicityIdentities

variable {X : Type*} [Preorder X] {R : X → X → Prop}

/-- Condition `(M)` holds for `R` on a preorder if and only if `(· ≥ ·) ∘r R = R`. -/
theorem hasMonoFirst_iff_geRel_comp_eq :
    HasMonoFirst R ↔ (· ≥ ·) ∘r R = R :=
  hasMonoFirst_iff_geRel_comp_le.trans
    ⟨fun h ↦ le_antisymm h (le_geRel_relComp R), fun h ↦ h.le⟩

/-- Condition `(A)` holds for `R` on a preorder if and only if `(· ≤ ·) ∘r R = R`. -/
theorem hasAntiFirst_iff_leRel_comp_eq :
    HasAntiFirst R ↔ (· ≤ ·) ∘r R = R :=
  hasAntiFirst_iff_leRel_comp_le.trans
    ⟨fun h ↦ le_antisymm h (le_leRel_relComp R), fun h ↦ h.le⟩

end MonotonicityIdentities

/-! ### OR-closure, modal operator invariance, and OR-frames -/

section ORClosure

/-- If `RBox` satisfies `(P1)`, then `RBox ∘r (· ≥ ·)` also satisfies `(P1)`. -/
lemma HasP1.comp_geRel {X : Type*} [Preorder X] {RBox : X → X → Prop}
    (hP1 : HasP1 RBox) : HasP1 (RBox ∘r (· ≥ ·)) := by
  rw [hasP1_iff, ← Relation.comp_assoc]
  calc
    ((· ≥ ·) ∘r RBox) ∘r (· ≥ ·)
        ≤ (RBox ∘r (· ≥ ·)) ∘r (· ≥ ·) := relComp_mono hP1 le_rfl
    _ = RBox ∘r ((· ≥ ·) ∘r (· ≥ ·)) := Relation.comp_assoc
    _ = RBox ∘r (· ≥ ·) := by rw [geRel_comp_geRel]
    _ ≤ (RBox ∘r (· ≥ ·)) ∘r (· ≥ ·) := le_relComp_geRel _

/-- If `RDiamond` satisfies `(P2)`, then `RDiamond ∘r (· ≤ ·)` also satisfies `(P2)`. -/
lemma HasP2.comp_leRel {X : Type*} [Preorder X] {RDiamond : X → X → Prop}
    (hP2 : HasP2 RDiamond) : HasP2 (RDiamond ∘r (· ≤ ·)) := by
  rw [hasP2_iff, ← Relation.comp_assoc]
  calc
    ((· ≤ ·) ∘r RDiamond) ∘r (· ≤ ·)
        ≤ (RDiamond ∘r (· ≤ ·)) ∘r (· ≤ ·) := relComp_mono hP2 le_rfl
    _ = RDiamond ∘r ((· ≤ ·) ∘r (· ≤ ·)) := Relation.comp_assoc
    _ = RDiamond ∘r (· ≤ ·) := by rw [leRel_comp_leRel]
    _ ≤ (RDiamond ∘r (· ≤ ·)) ∘r (· ≤ ·) := le_relComp_leRel _

/-- The OR-closure `(RBox ∘r (· ≥ ·), RDiamond ∘r (· ≤ ·))` of a forest frame is again a
forest frame on the same forest poset. -/
theorem isForestFrame_orClose {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (h : IsForestFrame X RBox RDiamond) :
    IsForestFrame X (RBox ∘r (· ≥ ·)) (RDiamond ∘r (· ≤ ·)) :=
  ⟨h.1, h.2.1.comp_geRel, h.2.2.comp_leRel⟩

/-- The postset of `x` under `RBox ∘r (· ≥ ·)` is the downward closure of `{z | RBox x z}`. -/
theorem orCloseBox_setOf_eq_lowerClosure {X : Type*} [Preorder X] (RBox : X → X → Prop) (x : X) :
    {y : X | (RBox ∘r (· ≥ ·)) x y} = (lowerClosure {z : X | RBox x z} : Set X) := by
  ext y
  simp only [Set.mem_ofPred_eq, relComp_iff, SetLike.mem_coe, mem_lowerClosure]

/-- The postset of `x` under `RDiamond ∘r (· ≤ ·)` is the upward closure of
`{z | RDiamond x z}`. -/
theorem orCloseDiamond_setOf_eq_upperClosure {X : Type*} [Preorder X] (RDiamond : X → X → Prop)
    (x : X) :
    {y : X | (RDiamond ∘r (· ≤ ·)) x y} = (upperClosure {z : X | RDiamond x z} : Set X) := by
  ext y
  simp only [Set.mem_ofPred_eq, relComp_iff, SetLike.mem_coe, mem_upperClosure]

/-- When `RBox` satisfies `(M)`, its OR-closure `RBox ∘r (· ≥ ·)` is idempotent under
`(OR1)` composition. -/
theorem orCloseBox_idem {X : Type*} [Preorder X] {RBox : X → X → Prop}
    (hM : HasMonoFirst RBox) :
    (· ≥ ·) ∘r (RBox ∘r (· ≥ ·)) ∘r (· ≥ ·) = RBox ∘r (· ≥ ·) :=
  calc
    (· ≥ ·) ∘r (RBox ∘r (· ≥ ·)) ∘r (· ≥ ·)
        = (· ≥ ·) ∘r (RBox ∘r ((· ≥ ·) ∘r (· ≥ ·))) := by rw [Relation.comp_assoc]
    _ = (· ≥ ·) ∘r (RBox ∘r (· ≥ ·)) := by rw [geRel_comp_geRel]
    _ = ((· ≥ ·) ∘r RBox) ∘r (· ≥ ·) := Relation.comp_assoc.symm
    _ = RBox ∘r (· ≥ ·) := by rw [hasMonoFirst_iff_geRel_comp_eq.mp hM]

/-- When `RDiamond` satisfies `(A)`, its OR-closure `RDiamond ∘r (· ≤ ·)` is idempotent under
`(OR2)` composition. -/
theorem orCloseDiamond_idem {X : Type*} [Preorder X] {RDiamond : X → X → Prop}
    (hA : HasAntiFirst RDiamond) :
    (· ≤ ·) ∘r (RDiamond ∘r (· ≤ ·)) ∘r (· ≤ ·) = RDiamond ∘r (· ≤ ·) :=
  calc
    (· ≤ ·) ∘r (RDiamond ∘r (· ≤ ·)) ∘r (· ≤ ·)
        = (· ≤ ·) ∘r (RDiamond ∘r ((· ≤ ·) ∘r (· ≤ ·))) := by rw [Relation.comp_assoc]
    _ = (· ≤ ·) ∘r (RDiamond ∘r (· ≤ ·)) := by rw [leRel_comp_leRel]
    _ = ((· ≤ ·) ∘r RDiamond) ∘r (· ≤ ·) := Relation.comp_assoc.symm
    _ = RDiamond ∘r (· ≤ ·) := by rw [hasAntiFirst_iff_leRel_comp_eq.mp hA]

/-- Replacing `RDiamond` by `RDiamond ∘r (· ≤ ·)` leaves `lowerDiamondOp` unchanged on
`LowerSet X`. -/
lemma lowerDiamondOp_comp_leRel {X : Type*} [Preorder X] {RDiamond : X → X → Prop}
    (hP2 : HasP2 RDiamond) (hP2' : HasP2 (RDiamond ∘r (· ≤ ·))) (a : LowerSet X) :
    lowerDiamondOp (RDiamond ∘r (· ≤ ·)) hP2' a = lowerDiamondOp RDiamond hP2 a := by
  ext y
  simp only [SetLike.mem_coe, mem_lowerDiamondOp_iff, relComp_iff]
  exact ⟨fun ⟨z, hza, w, hyw, hwz⟩ ↦ ⟨w, a.lower hwz hza, hyw⟩,
    fun ⟨z, hza, hyz⟩ ↦ ⟨z, hza, z, hyz, le_rfl⟩⟩

/-- Replacing `RBox` by `RBox ∘r (· ≥ ·)` leaves `lowerBoxOp` unchanged on `LowerSet X`. -/
lemma lowerBoxOp_comp_geRel {X : Type*} [Preorder X] {RBox : X → X → Prop}
    (hP1 : HasP1 RBox) (hP1' : HasP1 (RBox ∘r (· ≥ ·))) (a : LowerSet X) :
    lowerBoxOp (RBox ∘r (· ≥ ·)) hP1' a = lowerBoxOp RBox hP1 a := by
  ext y
  simp only [SetLike.mem_coe, mem_lowerBoxOp_iff, relComp_iff]
  exact ⟨fun h z hyz ↦ h z ⟨z, hyz, le_rfl⟩,
    fun h z ⟨w, hyw, hwz⟩ ↦ a.lower hwz (h w hyw)⟩

/-- The complex `HeytingModalAlgebra` on `LowerSet X` induced by `(RBox, RDiamond)` coincides
with that induced by its OR-closure `(RBox ∘r (· ≥ ·), RDiamond ∘r (· ≤ ·))`. -/
theorem complexHeytingModalAlgebra_orClose_eq {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (hP1 : HasP1 RBox) (hP2 : HasP2 RDiamond)
    (hP1' : HasP1 (RBox ∘r (· ≥ ·))) (hP2' : HasP2 (RDiamond ∘r (· ≤ ·))) :
    complexHeytingModalAlgebra hP1' hP2' = complexHeytingModalAlgebra hP1 hP2 :=
  complexHeytingModalAlgebra_eq_of_eq hP1' hP2' hP1 hP2
    (funext (lowerBoxOp_comp_geRel hP1 hP1'))
    (funext (lowerDiamondOp_comp_leRel hP2 hP2'))

/-- Every Orłowska–Rewitzky frame is a forest frame. -/
theorem IsORFrame.isForestFrame {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (h : IsORFrame X RBox RDiamond) : IsForestFrame X RBox RDiamond :=
  ⟨h.1, h.2.1.hasMonoFirst, h.2.2.hasAntiFirst⟩

/-- The OR-closure `(RBox ∘r (· ≥ ·), RDiamond ∘r (· ≤ ·))` of any forest frame is an
Orłowska–Rewitzky frame. -/
theorem isORFrame_orClose {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (h : IsForestFrame X RBox RDiamond) :
    IsORFrame X (RBox ∘r (· ≥ ·)) (RDiamond ∘r (· ≤ ·)) :=
  ⟨h.1, (orCloseBox_idem h.2.1).le, (orCloseDiamond_idem h.2.2).le⟩

/-- The subforest lattice `LowerSet X` of any forest frame `(X, RBox, RDiamond)` is a Gödel
algebra. -/
theorem IsForestFrame.isGodelAlgebra_lowerSet {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (h : IsForestFrame X RBox RDiamond) :
    HeytingAlgebra.IsGodelAlgebra (LowerSet X) :=
  LowerSet.isGodelAlgebra_iff_isForestPoset.mpr h.1

end ORClosure

/-! ### Three-point forest frame separating `IsORFrame` from `IsForestFrame` -/

/-- Three-point forest poset `{f₁, f₂, f₃}` with `f₁ < f₃` and `f₂` isolated. -/
inductive OrExPoset : Type
  | f1
  | f2
  | f3
  deriving DecidableEq

namespace OrExPoset

instance instFintype : Fintype OrExPoset where
  elems := ⟨([.f1, .f2, .f3] : List OrExPoset), by decide⟩
  complete x := by cases x <;> decide

instance instPartialOrder : PartialOrder OrExPoset where
  le a b := a = b ∨ (a = .f1 ∧ b = .f3)
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hba with h | ⟨h, _⟩ <;> cases h

instance instDecidableLE : DecidableLE OrExPoset :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ (a = .f1 ∧ b = .f3)))

/-- Explicit characterization of the partial order on `OrExPoset`. -/
@[simp, grind =]
lemma le_iff {a b : OrExPoset} : a ≤ b ↔ a = b ∨ (a = .f1 ∧ b = .f3) := Iff.rfl

/-- `OrExPoset` is a forest poset. -/
theorem isForestPoset : Order.IsForestPoset OrExPoset := by
  rw [Order.isForestPoset_iff]
  intro a a' b hab ha'b
  cases a <;> cases a' <;> cases b <;> revert hab ha'b <;> decide

end OrExPoset

private lemma exists_orEx_iff {p : OrExPoset → Prop} :
    (∃ a : OrExPoset, p a) ↔ p .f1 ∨ p .f2 ∨ p .f3 :=
  ⟨fun ⟨a, ha⟩ ↦ by cases a <;> simp [ha],
    fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

/-- Box accessibility relation on `OrExPoset`:
`{(f₁, f₁), (f₂, f₃), (f₂, f₂), (f₃, f₁), (f₃, f₃)}`. -/
def exOrRBox (x y : OrExPoset) : Prop :=
  (x, y) ∈ [(.f1, .f1), (.f2, .f3), (.f2, .f2), (.f3, .f1), (.f3, .f3)]

/-- Membership characterization for `exOrRBox`. -/
@[simp, grind =]
lemma exOrRBox_iff {x y : OrExPoset} :
    exOrRBox x y ↔
      (x, y) ∈ [(.f1, .f1), (.f2, .f3), (.f2, .f2), (.f3, .f1), (.f3, .f3)] :=
  Iff.rfl

instance instDecidableRelExOrRBox : DecidableRel exOrRBox :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x, y) ∈ [(.f1, .f1), (.f2, .f3), (.f2, .f2), (.f3, .f1), (.f3, .f3)]))

/-- Diamond accessibility relation on `OrExPoset`:
`{(f₁, f₂), (f₁, f₃), (f₂, f₂), (f₂, f₁), (f₃, f₃)}`. -/
def exOrRDiamond (x y : OrExPoset) : Prop :=
  (x, y) ∈ [(.f1, .f2), (.f1, .f3), (.f2, .f2), (.f2, .f1), (.f3, .f3)]

/-- Membership characterization for `exOrRDiamond`. -/
@[simp, grind =]
lemma exOrRDiamond_iff {x y : OrExPoset} :
    exOrRDiamond x y ↔
      (x, y) ∈ [(.f1, .f2), (.f1, .f3), (.f2, .f2), (.f2, .f1), (.f3, .f3)] :=
  Iff.rfl

instance instDecidableRelExOrRDiamond : DecidableRel exOrRDiamond :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x, y) ∈ [(.f1, .f2), (.f1, .f3), (.f2, .f2), (.f2, .f1), (.f3, .f3)]))

/-- `(OrExPoset, exOrRBox, exOrRDiamond)` is a forest frame. -/
theorem exOr_isForestFrame : IsForestFrame OrExPoset exOrRBox exOrRDiamond := by
  refine ⟨OrExPoset.isForestPoset, hasMonoFirst_iff.mpr ?_, hasAntiFirst_iff.mpr ?_⟩
  · intro x y z hxy hxz
    cases x <;> cases y <;> cases z <;> revert hxy hxz <;> decide
  · intro x y z hyx hxz
    cases x <;> cases y <;> cases z <;> revert hyx hxz <;> decide

/-- `exOrRBox` fails `(OR1)`: `f₂ ≥ f₂`, `exOrRBox f₂ f₃`, `f₃ ≥ f₁`, yet `¬ exOrRBox f₂ f₁`. -/
theorem not_hasOR1_exOrRBox : ¬ HasOR1 exOrRBox := by
  intro h
  have hmem : exOrRBox .f2 .f1 :=
    h .f2 .f1 ⟨.f2, le_rfl, .f3, by decide, Or.inr ⟨rfl, rfl⟩⟩
  exact absurd hmem (by decide)

/-- `exOrRDiamond` fails `(OR2)`: `f₂ ≤ f₂`, `exOrRDiamond f₂ f₁`, `f₁ ≤ f₃`, yet
`¬ exOrRDiamond f₂ f₃`. -/
theorem not_hasOR2_exOrRDiamond : ¬ HasOR2 exOrRDiamond := by
  intro h
  have hmem : exOrRDiamond .f2 .f3 :=
    h .f2 .f3 ⟨.f2, le_rfl, .f1, by decide, Or.inr ⟨rfl, rfl⟩⟩
  exact absurd hmem (by decide)

/-- `(OrExPoset, exOrRBox, exOrRDiamond)` is not an Orłowska–Rewitzky frame. -/
theorem not_isORFrame_exOr : ¬ IsORFrame OrExPoset exOrRBox exOrRDiamond :=
  fun h ↦ not_hasOR1_exOrRBox h.2.1

/-- Explicit pair list for the OR-closure `exOrRBox ∘r (· ≥ ·)` on `OrExPoset`. -/
theorem exOrRBox_comp_geRel_iff (x y : OrExPoset) :
    (exOrRBox ∘r (· ≥ ·)) x y ↔
      (x, y) ∈ [(.f1, .f1), (.f2, .f3), (.f2, .f2), (.f2, .f1), (.f3, .f1), (.f3, .f3)] := by
  rw [relComp_iff, exists_orEx_iff]
  cases x <;> cases y <;> decide

/-- Explicit pair list for the OR-closure `exOrRDiamond ∘r (· ≤ ·)` on `OrExPoset`. -/
theorem exOrRDiamond_comp_leRel_iff (x y : OrExPoset) :
    (exOrRDiamond ∘r (· ≤ ·)) x y ↔
      (x, y) ∈ [(.f1, .f2), (.f1, .f3), (.f2, .f2), (.f2, .f1), (.f2, .f3), (.f3, .f3)] := by
  rw [relComp_iff, exists_orEx_iff]
  cases x <;> cases y <;> decide

/-! ### Palmigiano frames (`P`-frames) and P-closure -/

section PClosure

/-- Every forest frame is a Palmigiano frame (`P`-frame). -/
theorem IsForestFrame.isPalmigianoFrame {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (h : IsForestFrame X RBox RDiamond) :
    IsPalmigianoFrame X RBox RDiamond :=
  ⟨h.1, h.2.1.hasP1, h.2.2.hasP2⟩

/-- For every Palmigiano frame `(X, RBox, RDiamond)`, its P-closure
`(X, (· ≥ ·) ∘r RBox, (· ≤ ·) ∘r RDiamond)` is a forest frame. -/
theorem isForestFrame_pClose {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (h : IsPalmigianoFrame X RBox RDiamond) :
    IsForestFrame X ((· ≥ ·) ∘r RBox) ((· ≤ ·) ∘r RDiamond) :=
  ⟨h.1, hasMonoFirst_geRel_comp RBox, hasAntiFirst_leRel_comp RDiamond⟩

/-- Under `(P2)`, replacing `RDiamond` by `(· ≤ ·) ∘r RDiamond` leaves `lowerDiamondOp`
unchanged on `LowerSet X`. -/
lemma lowerDiamondOp_leRel_comp {X : Type*} [Preorder X] {RDiamond : X → X → Prop}
    (hP2 : HasP2 RDiamond) (hP2'' : HasP2 ((· ≤ ·) ∘r RDiamond)) (a : LowerSet X) :
    lowerDiamondOp ((· ≤ ·) ∘r RDiamond) hP2'' a = lowerDiamondOp RDiamond hP2 a := by
  ext x
  simp only [SetLike.mem_coe, mem_lowerDiamondOp_iff, relComp_iff]
  refine ⟨fun ⟨y, hya, hxy⟩ ↦ ?_, fun ⟨y, hya, hxy⟩ ↦ ⟨y, hya, x, le_rfl, hxy⟩⟩
  obtain ⟨z, hxz, hzy⟩ := hP2 x y hxy
  exact ⟨z, a.lower hzy hya, hxz⟩

/-- Under `(P1)`, replacing `RBox` by `(· ≥ ·) ∘r RBox` leaves `lowerBoxOp` unchanged on
`LowerSet X`. -/
lemma lowerBoxOp_geRel_comp {X : Type*} [Preorder X] {RBox : X → X → Prop}
    (hP1 : HasP1 RBox) (hP1'' : HasP1 ((· ≥ ·) ∘r RBox)) (a : LowerSet X) :
    lowerBoxOp ((· ≥ ·) ∘r RBox) hP1'' a = lowerBoxOp RBox hP1 a := by
  ext x
  simp only [SetLike.mem_coe, mem_lowerBoxOp_iff, relComp_iff]
  refine ⟨fun h y hxy ↦ h y ⟨x, le_rfl, hxy⟩, fun h y hxy ↦ ?_⟩
  obtain ⟨z, hxz, hzy⟩ := hP1 x y hxy
  exact a.lower hzy (h z hxz)

/-- The complex `HeytingModalAlgebra` on `LowerSet X` induced by a Palmigiano frame
`(RBox, RDiamond)` coincides with that induced by its P-closure
`((· ≥ ·) ∘r RBox, (· ≤ ·) ∘r RDiamond)`. -/
theorem complexHeytingModalAlgebra_pClose_eq {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (hP1 : HasP1 RBox) (hP2 : HasP2 RDiamond)
    (hP1'' : HasP1 ((· ≥ ·) ∘r RBox)) (hP2'' : HasP2 ((· ≤ ·) ∘r RDiamond)) :
    complexHeytingModalAlgebra hP1'' hP2'' = complexHeytingModalAlgebra hP1 hP2 :=
  complexHeytingModalAlgebra_eq_of_eq hP1'' hP2'' hP1 hP2
    (funext (lowerBoxOp_geRel_comp hP1 hP1''))
    (funext (lowerDiamondOp_leRel_comp hP2 hP2''))

end PClosure

/-! ### Four-point tree separating `IsForestFrame` from `IsPalmigianoFrame` -/

/-- Four-point tree poset `{x, y, z, k}` with `x < y < z`, `y < k`, and `z` incomparable to `k`. -/
inductive PTreePoset : Type
  | x
  | y
  | z
  | k
  deriving DecidableEq

namespace PTreePoset

instance instFintype : Fintype PTreePoset where
  elems := ⟨([.x, .y, .z, .k] : List PTreePoset), by decide⟩
  complete a := by cases a <;> decide

instance instPartialOrder : PartialOrder PTreePoset where
  le a b := a = b ∨ a = .x ∨ (a = .y ∧ (b = .z ∨ b = .k))
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl | ⟨rfl, hbz | hbk⟩
    · exact hbc
    · exact Or.inr (Or.inl rfl)
    · subst hbz
      rcases hbc with rfl | hbx | ⟨hby, _⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
      · cases hbx
      · cases hby
    · subst hbk
      rcases hbc with rfl | hbx | ⟨hby, _⟩
      · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
      · cases hbx
      · cases hby
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all

instance instDecidableLE : DecidableLE PTreePoset :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ a = .x ∨ (a = .y ∧ (b = .z ∨ b = .k))))

/-- Explicit characterization of the partial order on `PTreePoset`. -/
@[simp, grind =]
lemma le_iff {a b : PTreePoset} :
    a ≤ b ↔ a = b ∨ a = .x ∨ (a = .y ∧ (b = .z ∨ b = .k)) := Iff.rfl

/-- `PTreePoset` is a forest poset. -/
theorem isForestPoset : Order.IsForestPoset PTreePoset := by
  rw [Order.isForestPoset_iff]
  intro a a' b hab ha'b
  cases a <;> cases a' <;> cases b <;> revert hab ha'b <;> decide

end PTreePoset

private lemma exists_pTree_iff {p : PTreePoset → Prop} :
    (∃ a : PTreePoset, p a) ↔ p .x ∨ p .y ∨ p .z ∨ p .k :=
  ⟨fun ⟨a, ha⟩ ↦ by cases a <;> simp [ha],
    fun h ↦ by rcases h with h | h | h | h <;> exact ⟨_, h⟩⟩

/-- Box accessibility relation on `PTreePoset`: `{(x, y), (y, z), (z, z), (k, z)}`. -/
def exPRBox (a b : PTreePoset) : Prop :=
  (a, b) ∈ [(.x, .y), (.y, .z), (.z, .z), (.k, .z)]

/-- Membership characterization for `exPRBox`. -/
@[simp, grind =]
lemma exPRBox_iff {a b : PTreePoset} :
    exPRBox a b ↔ (a, b) ∈ [(.x, .y), (.y, .z), (.z, .z), (.k, .z)] :=
  Iff.rfl

instance instDecidableRelExPRBox : DecidableRel exPRBox :=
  fun a b ↦ inferInstanceAs (Decidable ((a, b) ∈ [(.x, .y), (.y, .z), (.z, .z), (.k, .z)]))

/-- Diamond accessibility relation on `PTreePoset`: `{(x, x), (y, y)}`. -/
def exPRDiamond (a b : PTreePoset) : Prop :=
  (a, b) ∈ [(.x, .x), (.y, .y)]

/-- Membership characterization for `exPRDiamond`. -/
@[simp, grind =]
lemma exPRDiamond_iff {a b : PTreePoset} :
    exPRDiamond a b ↔ (a, b) ∈ [(.x, .x), (.y, .y)] :=
  Iff.rfl

instance instDecidableRelExPRDiamond : DecidableRel exPRDiamond :=
  fun a b ↦ inferInstanceAs (Decidable ((a, b) ∈ [(.x, .x), (.y, .y)]))

/-- Explicit pair list for `(· ≥ ·) ∘r exPRBox` on `PTreePoset`. -/
theorem geRel_comp_exPRBox_iff (a b : PTreePoset) :
    ((· ≥ ·) ∘r exPRBox) a b ↔
      (a, b) ∈ [(.x, .y), (.y, .y), (.y, .z), (.z, .y), (.z, .z), (.k, .y), (.k, .z)] := by
  rw [relComp_iff, exists_pTree_iff]
  cases a <;> cases b <;> decide

/-- Explicit pair list for `exPRBox ∘r (· ≥ ·)` on `PTreePoset`. -/
theorem exPRBox_comp_geRel_iff (a b : PTreePoset) :
    (exPRBox ∘r (· ≥ ·)) a b ↔
      (a, b) ∈ [(.x, .x), (.x, .y), (.y, .x), (.y, .y), (.y, .z), (.z, .x), (.z, .y),
        (.z, .z), (.k, .x), (.k, .y), (.k, .z)] := by
  rw [relComp_iff, exists_pTree_iff]
  cases a <;> cases b <;> decide

/-- Explicit pair list for `(· ≤ ·) ∘r exPRDiamond` on `PTreePoset`. -/
theorem leRel_comp_exPRDiamond_iff (a b : PTreePoset) :
    ((· ≤ ·) ∘r exPRDiamond) a b ↔ (a, b) ∈ [(.x, .x), (.x, .y), (.y, .y)] := by
  rw [relComp_iff, exists_pTree_iff]
  cases a <;> cases b <;> decide

/-- Explicit pair list for `exPRDiamond ∘r (· ≤ ·)` on `PTreePoset`. -/
theorem exPRDiamond_comp_leRel_iff (a b : PTreePoset) :
    (exPRDiamond ∘r (· ≤ ·)) a b ↔
      (a, b) ∈ [(.x, .x), (.x, .y), (.x, .z), (.x, .k), (.y, .y), (.y, .z), (.y, .k)] := by
  rw [relComp_iff, exists_pTree_iff]
  cases a <;> cases b <;> decide

/-- `(PTreePoset, exPRBox, exPRDiamond)` is a Palmigiano frame (`P`-frame). -/
theorem exP_isPalmigianoFrame : IsPalmigianoFrame PTreePoset exPRBox exPRDiamond := by
  refine ⟨PTreePoset.isForestPoset, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [geRel_comp_exPRBox_iff] at hab
    rw [exPRBox_comp_geRel_iff]
    cases a <;> cases b <;> revert hab <;> decide
  · rw [leRel_comp_exPRDiamond_iff] at hab
    rw [exPRDiamond_comp_leRel_iff]
    cases a <;> cases b <;> revert hab <;> decide

/-- `exPRBox` fails `(M)`: `x ≤ y` and `exPRBox x y`, yet `¬ exPRBox y y`. -/
theorem not_hasMonoFirst_exPRBox : ¬ HasMonoFirst exPRBox := by
  intro h
  have hmem : exPRBox .y .y := h (Or.inr (Or.inl rfl)) (by decide)
  exact absurd hmem (by decide)

/-- `exPRDiamond` fails `(A)`: `x ≤ y` and `exPRDiamond y y`, yet `¬ exPRDiamond x y`. -/
theorem not_hasAntiFirst_exPRDiamond : ¬ HasAntiFirst exPRDiamond := by
  intro h
  have hyy : exPRDiamond .y .y := by decide
  have hmem : exPRDiamond .x .y := h (Or.inr (Or.inl rfl)) hyy
  exact absurd hmem (by decide)

/-- `(PTreePoset, exPRBox, exPRDiamond)` is not a forest frame. -/
theorem not_isForestFrame_exP : ¬ IsForestFrame PTreePoset exPRBox exPRDiamond :=
  fun h ↦ not_hasMonoFirst_exPRBox h.2.1

/-! ### Explicit first-order characterizations of `(OR1)`, `(OR2)`, `(P1)`, and `(P2)` -/

section FirstOrderCharacterizations

variable {X : Type*} [LE X]

/-- Explicit first-order quantifier characterization of `(OR1)`: for all `x, y : X`, if there
exist `z, w : X` with `x ≥ z`, `RBox z w`, and `w ≥ y`, then `RBox x y`. -/
theorem hasOR1_iff_forall {RBox : X → X → Prop} :
    HasOR1 RBox ↔ ∀ x y : X, (∃ z w : X, x ≥ z ∧ RBox z w ∧ w ≥ y) → RBox x y := by
  rw [hasOR1_iff]
  exact ⟨fun h x y ⟨z, w, hxz, hzw, hwy⟩ ↦ h x y ⟨z, hxz, w, hzw, hwy⟩,
    fun h x y ⟨z, hxz, w, hzw, hwy⟩ ↦ h x y ⟨z, w, hxz, hzw, hwy⟩⟩

/-- Explicit first-order quantifier characterization of `(OR2)`: for all `x, y : X`, if there
exist `z, w : X` with `x ≤ z`, `RDiamond z w`, and `w ≤ y`, then `RDiamond x y`. -/
theorem hasOR2_iff_forall {RDiamond : X → X → Prop} :
    HasOR2 RDiamond ↔
      ∀ x y : X, (∃ z w : X, x ≤ z ∧ RDiamond z w ∧ w ≤ y) → RDiamond x y := by
  rw [hasOR2_iff]
  exact ⟨fun h x y ⟨z, w, hxz, hzw, hwy⟩ ↦ h x y ⟨z, hxz, w, hzw, hwy⟩,
    fun h x y ⟨z, hxz, w, hzw, hwy⟩ ↦ h x y ⟨z, w, hxz, hzw, hwy⟩⟩

/-- Explicit first-order quantifier characterization of `(P1)`: for all `x, y : X`, if there
exists `z : X` with `x ≥ z` and `RBox z y`, then there exists `w : X` with `RBox x w` and
`w ≥ y`. -/
theorem hasP1_iff_forall {RBox : X → X → Prop} :
    HasP1 RBox ↔ ∀ x y : X, (∃ z : X, x ≥ z ∧ RBox z y) → ∃ w : X, RBox x w ∧ w ≥ y := by
  rw [hasP1_iff]
  exact ⟨fun h x y hxy ↦ h x y hxy, fun h x y hxy ↦ h x y hxy⟩

/-- Explicit first-order quantifier characterization of `(P2)`: for all `x, y : X`, if there
exists `z : X` with `x ≤ z` and `RDiamond z y`, then there exists `w : X` with `RDiamond x w`
and `w ≤ y`. -/
theorem hasP2_iff_forall {RDiamond : X → X → Prop} :
    HasP2 RDiamond ↔
      ∀ x y : X, (∃ z : X, x ≤ z ∧ RDiamond z y) → ∃ w : X, RDiamond x w ∧ w ≤ y := by
  rw [hasP2_iff]
  exact ⟨fun h x y hxy ↦ h x y hxy, fun h x y hxy ↦ h x y hxy⟩

end FirstOrderCharacterizations

end Papers.arxiv_2110_02528
