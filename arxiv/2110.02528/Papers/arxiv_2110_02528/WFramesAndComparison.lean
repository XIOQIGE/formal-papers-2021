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
public import Papers.arxiv_2110_02528.TwoRelationFrames
public import Papers.arxiv_2110_02528.DunnAndFischerServi
public import Papers.arxiv_2110_02528.SeparatingExamples
public import Papers.arxiv_2110_02528.SingleRelationFrames
public import Mathlib.Order.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# W-Forest Frames and Final Variety Comparison (`arXiv:2110.02528`)

Formalizes Subsections 6.4–6.5 of Section 6 of Flaminio, Godo, Menchón, and Rodriguez, *Algebras
and relational frames for Gödel modal logic and some of its extensions* (`arXiv:2110.02528`):
1. **W-forest frames and $\mathbb{WGAO}$ duality (Subsection 6.4)**: compound relational identity
   `(W)`, full relational composition chain, Remark `\ref{remCJW}` (`(i)–(iii)` separating W-frames
   from CJ- and FS-frames, FS-saturation `wClose R = R ∘r (· ≥ ·)`, and complex-algebra
   non-isomorphism), and Theorem at line 1938 characterizing `(BB)`/`(DB)` via `IsWForestFrame`.
2. **Final variety comparison (Subsection 6.5, Proposition `\ref{propFinal}`)**: strict inclusions
   and non-emptiness witnesses separating $\mathbb{BAO}$, $\mathbb{WGAO}$, $\mathbb{FSGAO}$,
   $\mathbb{DGAO}$, and $\mathbb{FSDGAO}$.

## Main declarations

- `Papers.arxiv_2110_02528.hasW1_and_hasW2_iff_comp_eq`,
  `Papers.arxiv_2110_02528.wForest_comp_identities`,
  `Papers.arxiv_2110_02528.IsWForestFrame.isCJForestFrame`,
  `Papers.arxiv_2110_02528.wClose`, `Papers.arxiv_2110_02528.isWForestFrame_wClose`,
  `Papers.arxiv_2110_02528.isFSForestFrame_wClose`,
  `Papers.arxiv_2110_02528.exists_isCJForestFrame_not_isWForestFrame`,
  `Papers.arxiv_2110_02528.exists_isWForestFrame_not_isFSForestFrame`,
  `Papers.arxiv_2110_02528.exists_wForestFrame_wClose_not_iso`,
  `Papers.arxiv_2110_02528.isWModal_complexAlgebra_of_isWForestFrame`,
  `Papers.arxiv_2110_02528.isWForestFrame_canonicalRel_of_isWModal`: Subsection 6.4 results.
- `Papers.arxiv_2110_02528.propFinal1Rel`,
  `Papers.arxiv_2110_02528.propFinal1_isCJForestFrame`,
  `Papers.arxiv_2110_02528.propFinal1_not_isWModal`,
  `Papers.arxiv_2110_02528.propFinal3Rel`,
  `Papers.arxiv_2110_02528.propFinal3_isFSDForestFrame`,
  `Papers.arxiv_2110_02528.propFinal3_not_isWModal`,
  `Papers.arxiv_2110_02528.propFinal5Algebra`,
  `Papers.arxiv_2110_02528.propFinal5_isWModal`,
  `Papers.arxiv_2110_02528.propFinal5_isFischerServi`,
  `Papers.arxiv_2110_02528.propFinal_i`, `Papers.arxiv_2110_02528.propFinal_ii`,
  `Papers.arxiv_2110_02528.propFinal_iii`, `Papers.arxiv_2110_02528.propFinal_iv`,
  `Papers.arxiv_2110_02528.propFinal_v`, `Papers.arxiv_2110_02528.propFinal`:
  Subsection 6.5 results.

## Source correspondence

- `Capitulov2_6.tex` (lines 1824–2002, Section 6.4–6.5,
  `arXiv:2110.02528`): Remark `\ref{remCJW}`, Definition `\ref{defWGAO}`, Theorem at line 1938,
  and Proposition `\ref{propFinal}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

/-! ### Subsection 6.4: W-forest frames and duality with `IsWModal` -/

section WForestFrames

/-- Compound characterization `(W)`: `HasW1 R ∧ HasW2 R` holds iff `(· ≤ ·) ∘r R = R` and
`(· ≥ ·) ∘r R = R`. -/
theorem hasW1_and_hasW2_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    (HasW1 R ∧ HasW2 R) ↔ ((· ≤ ·) ∘r R = R ∧ (· ≥ ·) ∘r R = R) := by
  rw [hasW1_iff_hasAntiFirst, hasW2_iff_hasMonoFirst,
    hasAntiFirst_iff_leRel_comp_eq, hasMonoFirst_iff_geRel_comp_eq]

/-- On any preorder, if `R` satisfies `(W1)` and `(W2)`, then `(· ≤ ·)` and `(· ≥ ·)` are absorbed
from the left by `R`, `R ∘r (· ≤ ·)`, and `R ∘r (· ≥ ·)`. -/
theorem wForest_comp_identities {X : Type*} [Preorder X] {R : X → X → Prop}
    (hW1 : HasW1 R) (hW2 : HasW2 R) :
    ((· ≤ ·) ∘r R = R ∧ (· ≥ ·) ∘r R = R) ∧
      (R ≤ R ∘r (· ≤ ·) ∧
        (· ≤ ·) ∘r (R ∘r (· ≤ ·)) = R ∘r (· ≤ ·) ∧
        (· ≥ ·) ∘r (R ∘r (· ≤ ·)) = R ∘r (· ≤ ·)) ∧
      (R ≤ R ∘r (· ≥ ·) ∧
        (· ≤ ·) ∘r (R ∘r (· ≥ ·)) = R ∘r (· ≥ ·) ∧
        (· ≥ ·) ∘r (R ∘r (· ≥ ·)) = R ∘r (· ≥ ·)) := by
  obtain ⟨hle, hge⟩ := hasW1_and_hasW2_iff_comp_eq.mp ⟨hW1, hW2⟩
  refine ⟨⟨hle, hge⟩, ⟨le_relComp_leRel R, ?_, ?_⟩, ⟨le_relComp_geRel R, ?_, ?_⟩⟩
  · rw [← Relation.comp_assoc, hle]
  · rw [← Relation.comp_assoc, hge]
  · rw [← Relation.comp_assoc, hle]
  · rw [← Relation.comp_assoc, hge]

/-- `(W1)` implies `(CJ1)`. -/
lemma HasW1.hasCJ1 {X : Type*} [Preorder X] {R : X → X → Prop} (h : HasW1 R) : HasCJ1 R :=
  (hasW1_iff_hasAntiFirst.mp h).hasP2

/-- `(W2)` implies `(CJ2)`. -/
lemma HasW2.hasCJ2 {X : Type*} [Preorder X] {R : X → X → Prop} (h : HasW2 R) : HasCJ2 R :=
  (hasW2_iff_hasMonoFirst.mp h).hasP1

/-- Every W-forest frame is a CJ-forest frame. -/
theorem IsWForestFrame.isCJForestFrame {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (h : IsWForestFrame X R) : IsCJForestFrame X R :=
  ⟨h.1, h.2.1.hasCJ1, h.2.2.hasCJ2⟩

/-- Right saturation `wClose R = R ∘r (· ≥ ·)` of a binary relation `R`. -/
def wClose {X : Type*} [LE X] (R : X → X → Prop) : X → X → Prop :=
  R ∘r (· ≥ ·)

/-- Membership characterization for `wClose`. -/
@[simp, grind =]
lemma wClose_iff {X : Type*} [LE X] {R : X → X → Prop} {x y : X} :
    wClose R x y ↔ (R ∘r (· ≥ ·)) x y := Iff.rfl

/-- On any preorder, `wClose R` satisfies `(W1)` whenever `R` satisfies `(W1)`. -/
theorem hasW1_wClose {X : Type*} [Preorder X] {R : X → X → Prop} (hW1 : HasW1 R) :
    HasW1 (wClose R) := fun x _ ⟨z, hxz, w, hzw, hwy⟩ ↦ ⟨w, hW1 x w ⟨z, hxz, hzw⟩, hwy⟩

/-- `wClose R` satisfies `(W2)` whenever `R` satisfies `(W2)`. -/
theorem hasW2_wClose {X : Type*} [Preorder X] {R : X → X → Prop} (hW2 : HasW2 R) :
    HasW2 (wClose R) := fun x _ ⟨z, hxz, w, hzw, hwy⟩ ↦ ⟨w, hW2 x w ⟨z, hxz, hzw⟩, hwy⟩

/-- `wClose R` satisfies `(FS2)` on any preorder. -/
theorem hasFS2_wClose {X : Type*} [Preorder X] (R : X → X → Prop) : HasFS2 (wClose R) := by
  intro x y ⟨z, ⟨w, hxw, hwz⟩, hzy⟩
  exact ⟨x, le_rfl, w, hxw, hzy.trans hwz⟩

/-- `wClose` preserves `IsWForestFrame`. -/
theorem isWForestFrame_wClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (h : IsWForestFrame X R) : IsWForestFrame X (wClose R) :=
  ⟨h.1, hasW1_wClose h.2.1, hasW2_wClose h.2.2⟩

/-- `wClose` produces an FS-forest frame from any W-forest frame. -/
theorem isFSForestFrame_wClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (h : IsWForestFrame X R) : IsFSForestFrame X (wClose R) :=
  ⟨h.1, (hasW1_wClose h.2.1).hasCJ1, hasFS2_wClose R⟩

/-- `wClose` produces an FSD-forest frame from any W-forest frame. -/
theorem isFSDForestFrame_wClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (h : IsWForestFrame X R) : IsFSDForestFrame X (wClose R) :=
  ⟨h.1, (hasW1_wClose h.2.1).hasCJ1, hasFS2_wClose R, (hasW2_wClose h.2.2).hasCJ2⟩

/-- For any W-forest frame `(X, R)`, the complex algebra of `(X, wClose R)` is a Gödel algebra
satisfying both Dunn's axioms and Fischer Servi's axioms. -/
theorem wCloseComplexAlgebra_props {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (h : IsWForestFrame X R) :
    let hW' := isWForestFrame_wClose h
    let _ := cjComplexAlgebra hW'.2.1.hasCJ1 hW'.2.2.hasCJ2
    HeytingAlgebra.IsGodelAlgebra (LowerSet X) ∧
      IsDunn (LowerSet X) ∧ IsFischerServi (LowerSet X) := by
  have hFSD := isFSDForestFrame_wClose h
  exact isDunn_isFischerServi_of_fsd hFSD

/-- On any preorder, if `R` satisfies `(W1)` and `(P1)`, then `lowerBoxOp R` sends every downset to
a subset that is also upward closed. -/
lemma isUpperSet_lowerBoxOp_of_hasW1 {X : Type*} [Preorder X] {R : X → X → Prop}
    (hW1 : HasW1 R) (hP1 : HasP1 R) (a : LowerSet X) :
    IsUpperSet ((lowerBoxOp R hP1 a : LowerSet X) : Set X) :=
  fun _ _ hxy hx z hyz ↦ hx z (hW1 _ _ ⟨_, hxy, hyz⟩)

/-- On any preorder, if `R` satisfies `(W2)` and `(P2)`, then `lowerDiamondOp R` sends every downset
to a subset that is also upward closed. -/
lemma isUpperSet_lowerDiamondOp_of_hasW2 {X : Type*} [Preorder X] {R : X → X → Prop}
    (hW2 : HasW2 R) (hP2 : HasP2 R) (a : LowerSet X) :
    IsUpperSet ((lowerDiamondOp R hP2 a : LowerSet X) : Set X) :=
  fun _ _ hxy ⟨z, hza, hxz⟩ ↦ ⟨z, hza, hW2 _ _ ⟨_, hxy, hxz⟩⟩

/-- The complex algebra of any W-forest frame `(X, R)` is a Gödel algebra satisfying `IsWModal`. -/
theorem isWModal_complexAlgebra_of_isWForestFrame {X : Type*} [PartialOrder X]
    {R : X → X → Prop} (h : IsWForestFrame X R) :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet X)
        (cjComplexAlgebra h.2.1.hasCJ1 h.2.2.hasCJ2).toHeytingAlgebra ∧
      @IsWModal (LowerSet X) (cjComplexAlgebra h.2.1.hasCJ1 h.2.2.hasCJ2) := by
  let _ := cjComplexAlgebra h.2.1.hasCJ1 h.2.2.hasCJ2
  have hD := isDunn_cjComplexAlgebra h.isCJForestFrame
  refine ⟨hD.1, { toIsDunn := hD.2, box_boolean := fun a ↦ ?_, diamond_boolean := fun a ↦ ?_ }⟩
  · exact (LowerSet.isCompl_iff_isUpperSet.mpr
      (isUpperSet_lowerBoxOp_of_hasW1 h.2.1 _ a)).codisjoint.eq_top
  · exact (LowerSet.isCompl_iff_isUpperSet.mpr
      (isUpperSet_lowerDiamondOp_of_hasW2 h.2.2 _ a)).codisjoint.eq_top

/-- Condition `(W1)` holds on the canonical frame of any `IsWModal` algebra. -/
theorem hasW1_canonicalRel_of_isWModal (A : Type*) [HeytingModalAlgebra A] [IsWModal A] :
    HasW1 (canonicalRel A) :=
  hasW1_iff_hasAntiFirst.mpr <| fun x y z hyx ⟨hbox, hdia⟩ ↦ by
    refine ⟨canonicalBoxRel_iff.mpr fun a ha ↦ ?_,
      hasAntiFirst_canonicalDiamondRel hyx hdia⟩
    have htop : box a ⊔ (box a)ᶜ ∈ OrderDual.ofDual x := by
      rw [IsWModal.box_boolean a]
      exact (OrderDual.ofDual x).top_mem
    rcases (OrderDual.ofDual x).sup_mem_iff.mp htop with hba | hbac
    · exact hbox a hba
    · exfalso
      have hbot : box a ⊓ (box a)ᶜ ∈ OrderDual.ofDual y :=
        (OrderDual.ofDual y).toPFilter.inf_mem ha (hyx hbac)
      rw [inf_compl_eq_bot] at hbot
      exact (OrderDual.ofDual y).bot_notMem hbot

/-- Condition `(W2)` holds on the canonical frame of any `IsWModal` algebra. -/
theorem hasW2_canonicalRel_of_isWModal (A : Type*) [HeytingModalAlgebra A] [IsWModal A] :
    HasW2 (canonicalRel A) :=
  hasW2_iff_hasMonoFirst.mpr <| fun x y z hxy ⟨hbox, hdia⟩ ↦ by
    refine ⟨hasMonoFirst_canonicalBoxRel hxy hbox,
      canonicalDiamondRel_iff.mpr fun a ha ↦ ?_⟩
    have hdx : diamond a ∈ OrderDual.ofDual x := hdia a ha
    have htop : diamond a ⊔ (diamond a)ᶜ ∈ OrderDual.ofDual y := by
      rw [IsWModal.diamond_boolean a]
      exact (OrderDual.ofDual y).top_mem
    rcases (OrderDual.ofDual y).sup_mem_iff.mp htop with hda | hdac
    · exact hda
    · exfalso
      have hbot : diamond a ⊓ (diamond a)ᶜ ∈ OrderDual.ofDual x :=
        (OrderDual.ofDual x).toPFilter.inf_mem hdx (hxy hdac)
      rw [inf_compl_eq_bot] at hbot
      exact (OrderDual.ofDual x).bot_notMem hbot

/-- The canonical frame `((HeytingSpectrum A)ᵒᵈ, canonicalRel A)` of any Gödel modal algebra `A`
satisfying `IsWModal` is a W-forest frame. -/
theorem isWForestFrame_canonicalRel_of_isWModal (A : Type*) [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] [IsWModal A] :
    IsWForestFrame (HeytingSpectrum A)ᵒᵈ (canonicalRel A) :=
  ⟨HeytingSpectrum.isForestPoset_orderDual A,
    hasW1_canonicalRel_of_isWModal A, hasW2_canonicalRel_of_isWModal A⟩

/-- There exists a finite CJ-forest frame that is not a W-forest frame (`Eq` on `Fin 2`). -/
theorem exists_isCJForestFrame_not_isWForestFrame :
    ∃ (X : Type) (_ : PartialOrder X) (_ : Finite X) (R : X → X → Prop),
      IsCJForestFrame X R ∧ ¬ IsWForestFrame X R := by
  refine ⟨Fin 2, inferInstance, inferInstance, (· = ·), ⟨Order.IsForestPoset.of_linearOrder _,
    fun x y ⟨z, hxz, hzy⟩ ↦ ⟨x, rfl, hzy ▸ hxz⟩,
    fun x y ⟨z, hxz, hzy⟩ ↦ ⟨x, rfl, hzy ▸ hxz⟩⟩, fun hW ↦ ?_⟩
  have h01 : (0 : Fin 2) = 1 := hW.2.1 0 1 ⟨1, Fin.zero_le 1, rfl⟩
  exact absurd h01 (by decide)

/-- There exists a finite W-forest frame that is not an FS-forest frame (`fun _ y ↦ y = 1` on
`Fin 2`). -/
theorem exists_isWForestFrame_not_isFSForestFrame :
    ∃ (X : Type) (_ : PartialOrder X) (_ : Finite X) (R : X → X → Prop),
      IsWForestFrame X R ∧ ¬ IsFSForestFrame X R := by
  let R : Fin 2 → Fin 2 → Prop := fun _ y ↦ y = 1
  refine ⟨Fin 2, inferInstance, inferInstance, R, ⟨Order.IsForestPoset.of_linearOrder _,
    fun _ _ ⟨_, _, hy⟩ ↦ hy, fun _ _ ⟨_, _, hy⟩ ↦ hy⟩, fun hFS ↦ ?_⟩
  obtain ⟨z, _, hzy⟩ := hFS.2.2 0 0 ⟨1, rfl, Fin.zero_le 1⟩
  exact absurd hzy (by decide)

/-- There exists a finite W-forest frame `(X, R)` whose complex algebra is not isomorphic to the
complex algebra of `(X, wClose R)`. -/
theorem exists_wForestFrame_wClose_not_iso :
    ∃ (X : Type) (_ : PartialOrder X) (_ : Finite X) (R : X → X → Prop)
      (hW : IsWForestFrame X R),
      IsEmpty (@HeytingModalEquiv (LowerSet X) (LowerSet X)
        (cjComplexAlgebra hW.2.1.hasCJ1 hW.2.2.hasCJ2)
        (cjComplexAlgebra (isWForestFrame_wClose hW).2.1.hasCJ1
          (isWForestFrame_wClose hW).2.2.hasCJ2)) := by
  let _ : HeytingModalAlgebra FreeGodel1 := figDnotFSAlgebra
  let _ : IsWModal FreeGodel1 := figDnotFS_isWModal
  have hW : IsWForestFrame (HeytingSpectrum FreeGodel1)ᵒᵈ (canonicalRel FreeGodel1) :=
    isWForestFrame_canonicalRel_of_isWModal FreeGodel1
  refine ⟨(HeytingSpectrum FreeGodel1)ᵒᵈ, inferInstance,
    Finite.of_equiv _ FreeGodel1.spectrumDualEquivFin3, canonicalRel FreeGodel1, hW, ⟨fun e ↦ ?_⟩⟩
  have hD : cjComplexAlgebra hW.2.1.hasCJ1 hW.2.2.hasCJ2 = dunnCanonicalAlgebra FreeGodel1 :=
    complexHeytingModalAlgebra_eq_of_eq _ _ _ _ rfl rfl
  let e' : @HeytingModalEquiv FreeGodel1 (LowerSet (HeytingSpectrum FreeGodel1)ᵒᵈ)
      figDnotFSAlgebra (dunnCanonicalAlgebra FreeGodel1) := dunnReprEquiv FreeGodel1
  have hFS₁ : @IsFischerServi _ (cjComplexAlgebra hW.2.1.hasCJ1 hW.2.2.hasCJ2) := by
    let _ := cjComplexAlgebra hW.2.1.hasCJ1 hW.2.2.hasCJ2
    let _ := cjComplexAlgebra (isWForestFrame_wClose hW).2.1.hasCJ1
      (isWForestFrame_wClose hW).2.2.hasCJ2
    exact (@HeytingModalEquiv.isFischerServi_iff _ _
      (cjComplexAlgebra hW.2.1.hasCJ1 hW.2.2.hasCJ2)
      (cjComplexAlgebra (isWForestFrame_wClose hW).2.1.hasCJ1
        (isWForestFrame_wClose hW).2.2.hasCJ2) e).mpr
      (wCloseComplexAlgebra_props hW).2.2
  rw [hD] at hFS₁
  exact figDnotFS_not_isFischerServi
    ((@HeytingModalEquiv.isFischerServi_iff FreeGodel1 _
      figDnotFSAlgebra (dunnCanonicalAlgebra FreeGodel1) e').mpr hFS₁)

end WForestFrames

/-! ### Subsection 6.5: Final comparison (`\ref{propFinal}`) -/

section FinalComparison

/-- Every classical normal `ModalAlgebra` satisfies `IsWModal` (both `(BB)` and `(DB)`). -/
theorem ModalAlgebra.isWModal_toHeytingModalAlgebra (B : Type*) [ModalAlgebra B] :
    @IsWModal B (ModalAlgebra.toHeytingModalAlgebra B) :=
  let _ := ModalAlgebra.toHeytingModalAlgebra B
  { toIsDunn := ModalAlgebra.isDunn_toHeytingModalAlgebra B
    box_boolean := fun _ ↦ sup_compl_eq_top
    diamond_boolean := fun _ ↦ sup_compl_eq_top }

/-- Any Boolean `HeytingModalAlgebra` (`∀ x, x ⊔ xᶜ = ⊤`) satisfying Dunn's axioms recovers
classical modal duality `diamond a = (box aᶜ)ᶜ`. -/
theorem boolean_isDunn_diamond_eq_compl_box_compl {B : Type*} [HeytingModalAlgebra B]
    [IsDunn B] (hbool : ∀ x : B, x ⊔ xᶜ = ⊤) (a : B) :
    diamond a = (box aᶜ)ᶜ := by
  have hdisj : Disjoint (box aᶜ) (diamond a) := by
    rw [disjoint_iff]
    exact le_bot_iff.mp ((IsDunn.dunn2 aᶜ a).trans (by rw [compl_inf_eq_bot, diamond_bot]))
  have hcodisj : Codisjoint (box aᶜ) (diamond a) := by
    rw [codisjoint_iff]
    exact eq_top_iff.mpr (box_top.symm.trans_le (((sup_comm aᶜ a).trans (hbool a)) ▸
      IsDunn.dunn1 aᶜ a))
  have hle : diamond a ≤ (box aᶜ)ᶜ := le_compl_iff_disjoint_left.mpr hdisj
  have hge : (box aᶜ)ᶜ ≤ diamond a := calc
    (box aᶜ)ᶜ = (box aᶜ)ᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = (box aᶜ)ᶜ ⊓ (box aᶜ ⊔ diamond a) := by rw [hcodisj.eq_top]
    _ = ((box aᶜ)ᶜ ⊓ box aᶜ) ⊔ ((box aᶜ)ᶜ ⊓ diamond a) := inf_sup_left _ _ _
    _ = ⊥ ⊔ ((box aᶜ)ᶜ ⊓ diamond a) := by rw [compl_inf_eq_bot]
    _ = (box aᶜ)ᶜ ⊓ diamond a := bot_sup_eq _
    _ ≤ diamond a := inf_le_right
  exact le_antisymm hle hge

/-- Accessibility relation `{(x, y), (y, y), (z, k), (k, z)}` on `PTreePoset` separating Dunn
Gödel modal algebras from `IsWModal` algebras. -/
def propFinal1Rel (a b : PTreePoset) : Prop :=
  (a = .x ∧ b = .y) ∨ (a = .y ∧ b = .y) ∨ (a = .z ∧ b = .k) ∨ (a = .k ∧ b = .z)

/-- Decidability of `propFinal1Rel`. -/
instance instDecidableRelPropFinal1Rel : DecidableRel propFinal1Rel := fun a b ↦
  inferInstanceAs (Decidable
    ((a = .x ∧ b = .y) ∨ (a = .y ∧ b = .y) ∨ (a = .z ∧ b = .k) ∨ (a = .k ∧ b = .z)))

private lemma exists_pTree_iff {p : PTreePoset → Prop} :
    (∃ a : PTreePoset, p a) ↔ p .x ∨ p .y ∨ p .z ∨ p .k :=
  ⟨fun ⟨a, ha⟩ ↦ by cases a <;> simp [ha],
    fun h ↦ by rcases h with h | h | h | h <;> exact ⟨_, h⟩⟩

/-- `propFinal1Rel` satisfies `(CJ1)` on `PTreePoset`. -/
theorem propFinal1Rel_hasCJ1 : HasCJ1 propFinal1Rel := by
  intro a b h
  rw [relComp_iff, exists_pTree_iff] at h ⊢
  revert a b h
  decide

/-- `propFinal1Rel` satisfies `(CJ2)` on `PTreePoset`. -/
theorem propFinal1Rel_hasCJ2 : HasCJ2 propFinal1Rel := by
  intro a b h
  rw [relComp_iff, exists_pTree_iff] at h ⊢
  simp only [ge_iff_le] at h ⊢
  revert a b h
  decide

/-- `(PTreePoset, propFinal1Rel)` is a CJ-forest frame. -/
theorem propFinal1_isCJForestFrame : IsCJForestFrame PTreePoset propFinal1Rel :=
  ⟨PTreePoset.isForestPoset, propFinal1Rel_hasCJ1, propFinal1Rel_hasCJ2⟩

/-- In the complex algebra of `(PTreePoset, propFinal1Rel)`, `box ({x, y}) = {x, y}` is not
Boolean, so the algebra fails `IsWModal`. -/
theorem propFinal1_not_isWModal :
    let inst := cjComplexAlgebra propFinal1Rel_hasCJ1 propFinal1Rel_hasCJ2
    @HeytingModalAlgebra.box _ inst (LowerSet.Iic .y) = LowerSet.Iic .y ∧
      ¬ @IsWModal (LowerSet PTreePoset) inst := by
  let inst := cjComplexAlgebra propFinal1Rel_hasCJ1 propFinal1Rel_hasCJ2
  have hbox : @HeytingModalAlgebra.box _ inst (LowerSet.Iic .y) = LowerSet.Iic .y := by
    ext a
    change a ∈ lowerBoxOp propFinal1Rel (hasCJ2_iff_hasP1.mp propFinal1Rel_hasCJ2)
        (LowerSet.Iic .y) ↔ a ∈ LowerSet.Iic PTreePoset.y
    simp only [mem_lowerBoxOp_iff, LowerSet.mem_Iic_iff]
    cases a <;> decide
  refine ⟨hbox, fun hW ↦ ?_⟩
  have hcomp : IsCompl (LowerSet.Iic (.y : PTreePoset)) (LowerSet.Iic (.y : PTreePoset))ᶜ :=
    ⟨disjoint_compl_right, codisjoint_iff.mpr (hbox ▸ hW.box_boolean (LowerSet.Iic .y))⟩
  have hup := LowerSet.isCompl_iff_isUpperSet.mp hcomp
  have hyz : (PTreePoset.y ≤ PTreePoset.z) := by decide
  have hz : PTreePoset.z ∈ LowerSet.Iic PTreePoset.y := hup hyz (LowerSet.mem_Iic_iff.mpr le_rfl)
  exact absurd (LowerSet.mem_Iic_iff.mp hz) (by decide)

/-- Accessibility relation `{(x, x), (x, y), (y, x), (y, y), (y, z), (k, x), (k, y), (k, z),
(z, x), (z, y), (z, z)}` on `PTreePoset` separating FSD Gödel modal algebras from `IsWModal`
algebras. -/
def propFinal3Rel (a b : PTreePoset) : Prop :=
  (a = .x ∧ (b = .x ∨ b = .y)) ∨ (a ≠ .x ∧ b ≠ .k)

/-- Decidability of `propFinal3Rel`. -/
instance instDecidableRelPropFinal3Rel : DecidableRel propFinal3Rel := fun a b ↦
  inferInstanceAs (Decidable ((a = .x ∧ (b = .x ∨ b = .y)) ∨ (a ≠ .x ∧ b ≠ .k)))

/-- `propFinal3Rel` satisfies `(FS1)` on `PTreePoset`. -/
theorem propFinal3Rel_hasFS1 : HasFS1 propFinal3Rel := by
  intro a b h
  rw [relComp_iff, exists_pTree_iff] at h ⊢
  revert a b h
  decide

/-- `propFinal3Rel` satisfies `(FS2)` on `PTreePoset`. -/
theorem propFinal3Rel_hasFS2 : HasFS2 propFinal3Rel := by
  intro a b h
  rw [relComp_iff, exists_pTree_iff] at h ⊢
  simp only [ge_iff_le] at h ⊢
  revert a b h
  decide

/-- `propFinal3Rel` satisfies `(CJ2)` on `PTreePoset`. -/
theorem propFinal3Rel_hasCJ2 : HasCJ2 propFinal3Rel := by
  intro a b h
  rw [relComp_iff, exists_pTree_iff] at h ⊢
  simp only [ge_iff_le] at h ⊢
  revert a b h
  decide

/-- `(PTreePoset, propFinal3Rel)` is an FSD-forest frame. -/
theorem propFinal3_isFSDForestFrame : IsFSDForestFrame PTreePoset propFinal3Rel :=
  ⟨PTreePoset.isForestPoset, propFinal3Rel_hasFS1, propFinal3Rel_hasFS2, propFinal3Rel_hasCJ2⟩

/-- In the complex algebra of `(PTreePoset, propFinal3Rel)`, `box ({x, y}) = {x}` is not Boolean,
so the algebra fails `IsWModal`. -/
theorem propFinal3_not_isWModal :
    let inst := cjComplexAlgebra propFinal3Rel_hasFS1 propFinal3Rel_hasCJ2
    @HeytingModalAlgebra.box _ inst (LowerSet.Iic .y) = LowerSet.Iic .x ∧
      ¬ @IsWModal (LowerSet PTreePoset) inst := by
  let inst := cjComplexAlgebra propFinal3Rel_hasFS1 propFinal3Rel_hasCJ2
  have hbox : @HeytingModalAlgebra.box _ inst (LowerSet.Iic .y) = LowerSet.Iic .x := by
    ext a
    change a ∈ lowerBoxOp propFinal3Rel (hasCJ2_iff_hasP1.mp propFinal3Rel_hasCJ2)
        (LowerSet.Iic .y) ↔ a ∈ LowerSet.Iic PTreePoset.x
    simp only [mem_lowerBoxOp_iff, LowerSet.mem_Iic_iff]
    cases a <;> decide
  refine ⟨hbox, fun hW ↦ ?_⟩
  have hcomp : IsCompl (LowerSet.Iic (.x : PTreePoset)) (LowerSet.Iic (.x : PTreePoset))ᶜ :=
    ⟨disjoint_compl_right, codisjoint_iff.mpr (hbox ▸ hW.box_boolean (LowerSet.Iic .y))⟩
  have hup := LowerSet.isCompl_iff_isUpperSet.mp hcomp
  have hxy : (PTreePoset.x ≤ PTreePoset.y) := by decide
  have hy : PTreePoset.y ∈ LowerSet.Iic PTreePoset.x := hup hxy (LowerSet.mem_Iic_iff.mpr le_rfl)
  exact absurd (LowerSet.mem_Iic_iff.mp hy) (by decide)

/-- Three-element Gödel chain `Fin 3` (`0 < 1 < 2`) with `box 2 = 2`, `box 0 = box 1 = 0`,
`diamond 0 = 0`, and `diamond 1 = diamond 2 = 2`. -/
@[instance_reducible]
def propFinal5Algebra : HeytingModalAlgebra (Fin 3) where
  toHeytingAlgebra := inferInstance
  box x := if x = 2 then 2 else 0
  diamond x := if x = 0 then 0 else 2
  box_top := rfl
  box_inf a b := by revert a b; decide
  diamond_bot := rfl
  diamond_sup a b := by revert a b; decide

/-- `propFinal5Algebra` satisfies `IsWModal`. -/
theorem propFinal5_isWModal : @IsWModal (Fin 3) propFinal5Algebra :=
  let _ := propFinal5Algebra
  { dunn1 := fun a b ↦ by revert a b; decide
    dunn2 := fun a b ↦ by revert a b; decide
    box_boolean := fun a ↦ by revert a; decide
    diamond_boolean := fun a ↦ by revert a; decide }

/-- `propFinal5Algebra` satisfies `IsFischerServi`. -/
theorem propFinal5_isFischerServi : @IsFischerServi (Fin 3) propFinal5Algebra :=
  let _ := propFinal5Algebra
  { fs1 := fun a b ↦ by revert a b; decide
    fs2 := fun a b ↦ by revert a b; decide }

private lemma propFinal5_not_boolean : (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ ≠ ⊤ := by decide

/-- Every `HeytingModalAlgebra` satisfying `IsWModal` satisfies `IsDunn`, and there exists a finite
Gödel modal algebra satisfying `IsDunn` that fails `IsWModal`. -/
theorem propFinal_i :
    (∀ (A : Type*) [HeytingModalAlgebra A] [IsWModal A], IsDunn A) ∧
      ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
        (_ : Finite A), IsDunn A ∧ ¬ IsWModal A := by
  refine ⟨fun _ _ h ↦ h.toIsDunn, LowerSet PTreePoset,
    cjComplexAlgebra propFinal1Rel_hasCJ1 propFinal1Rel_hasCJ2,
    (isDunn_cjComplexAlgebra propFinal1_isCJForestFrame).1, ?_,
    (isDunn_cjComplexAlgebra propFinal1_isCJForestFrame).2, propFinal1_not_isWModal.2⟩
  exact Finite.of_injective (fun s : LowerSet PTreePoset ↦ (s : Set PTreePoset))
    SetLike.coe_injective

/-- There exists a nontrivial Gödel modal algebra satisfying `IsWModal`, `IsDunn`, and
`IsFischerServi`. -/
theorem propFinal_ii :
    ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Nontrivial A), IsWModal A ∧ IsDunn A ∧ IsFischerServi A :=
  ⟨Fin 3, propFinal5Algebra, inferInstance, inferInstance,
    propFinal5_isWModal, propFinal5_isWModal.toIsDunn, propFinal5_isFischerServi⟩

/-- There exists a finite Gödel modal algebra satisfying both `IsDunn` and `IsFischerServi` that
fails `IsWModal`, witnessing strict inclusion `(WGAO ∩ FSDGAO) ⊊ FSDGAO`. -/
theorem propFinal_iii :
    ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Finite A), IsDunn A ∧ IsFischerServi A ∧ ¬ IsWModal A := by
  have hFSD := isDunn_isFischerServi_of_fsd propFinal3_isFSDForestFrame
  refine ⟨LowerSet PTreePoset, cjComplexAlgebra propFinal3Rel_hasFS1 propFinal3Rel_hasCJ2,
    hFSD.1, Finite.of_injective (fun s : LowerSet PTreePoset ↦ (s : Set PTreePoset))
      SetLike.coe_injective, hFSD.2.1, hFSD.2.2, propFinal3_not_isWModal.2⟩

/-- There exists a finite Gödel modal algebra satisfying `IsWModal` that fails `IsFischerServi`. -/
theorem propFinal_iv :
    ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Finite A), IsWModal A ∧ ¬ IsFischerServi A :=
  ⟨FreeGodel1, figDnotFSAlgebra, inferInstance, inferInstance,
    figDnotFS_isWModal, figDnotFS_not_isFischerServi⟩

/-- Every classical normal `ModalAlgebra` yields a Gödel modal algebra satisfying `IsWModal` and
`IsFischerServi`, and there exists a finite nontrivial Gödel modal algebra satisfying `IsWModal`
and `IsFischerServi` that is not Boolean. -/
theorem propFinal_v :
    (∀ (B : Type*) [ModalAlgebra B],
      let _ := ModalAlgebra.toHeytingModalAlgebra B
      HeytingAlgebra.IsGodelAlgebra B ∧ IsWModal B ∧ IsFischerServi B) ∧
      ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
        (_ : Finite A) (_ : Nontrivial A),
        IsWModal A ∧ IsFischerServi A ∧ ∃ a : A, a ⊔ aᶜ ≠ ⊤ :=
  ⟨fun B _ ↦ ⟨BooleanAlgebra.toIsGodelAlgebra B,
      ModalAlgebra.isWModal_toHeytingModalAlgebra B,
      ModalAlgebra.isFischerServi_toHeytingModalAlgebra B⟩,
    Fin 3, propFinal5Algebra, inferInstance, inferInstance, inferInstance,
      propFinal5_isWModal, propFinal5_isFischerServi, 1, propFinal5_not_boolean⟩

/-- Combined comparison of the subvarieties of Gödel modal algebras (`IsWModal`, `IsDunn`,
`IsFischerServi`, and Boolean `ModalAlgebra`). -/
theorem propFinal :
    ((∀ (A : Type*) [HeytingModalAlgebra A] [IsWModal A], IsDunn A) ∧
      ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
        (_ : Finite A), IsDunn A ∧ ¬ IsWModal A) ∧
    (∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Nontrivial A), IsWModal A ∧ IsDunn A ∧ IsFischerServi A) ∧
    (∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Finite A), IsDunn A ∧ IsFischerServi A ∧ ¬ IsWModal A) ∧
    (∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
      (_ : Finite A), IsWModal A ∧ ¬ IsFischerServi A) ∧
    ((∀ (B : Type*) [ModalAlgebra B],
      let _ := ModalAlgebra.toHeytingModalAlgebra B
      HeytingAlgebra.IsGodelAlgebra B ∧ IsWModal B ∧ IsFischerServi B) ∧
      ∃ (A : Type) (_ : HeytingModalAlgebra A) (_ : HeytingAlgebra.IsGodelAlgebra A)
        (_ : Finite A) (_ : Nontrivial A),
        IsWModal A ∧ IsFischerServi A ∧ ∃ a : A, a ⊔ aᶜ ≠ ⊤) :=
  ⟨propFinal_i, propFinal_ii, propFinal_iii, propFinal_iv, propFinal_v⟩

end FinalComparison

end Papers.arxiv_2110_02528
