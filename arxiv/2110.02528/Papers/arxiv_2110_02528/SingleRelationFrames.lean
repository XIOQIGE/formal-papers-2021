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

/-!
# Single-Relation Forest Frames: FS-, CJ-, and FSD-Frames (`arXiv:2110.02528`)

Formalizes Subsections 6.1–6.3 of Section 6 (``) of Flaminio, Godo, Menchón,
and Rodriguez, *Algebras and relational frames for Gödel modal logic and some of its extensions*
(`arXiv:2110.02528`):
1. **FS-forest frames (Subsection 6.1)**: composition equivalences `(FS1')`/`(FS2')` (`newxx`),
   canonical FS-frame and closure isomorphism (`FSP1` repaired via `fsClose`), properties of
   `fsClose` (`FSP2`), and algebra equivalence (`fsComplexAlgebra_fsClose_eq`).
2. **CJ-forest frames (Subsection 6.2)**: composition equivalences `(CJ1')`/`(CJ2')` (`CJcond`),
   complex Dunn–Gödel algebra `cjComplexAlgebra` with Boolean preservation, properties of `cjClose`
   (`CJP2` with repaired `(iii)`), algebra equivalence, and finite closure isomorphism (`CJP1`).
3. **FSD-forest frames (Subsection 6.3)**: intersection equivalence
   (`IsFSDForestFrame ↔ IsFSForestFrame ∧ IsCJForestFrame`), `(FS1')`/`(FSCJ2)` identities, Boolean
   preservation, canonical FSD-frame and closure isomorphism (repaired via `fsClose`),
   `fsClose = cjClose` properties, and complex algebra equivalence.

## Main declarations

- `Papers.arxiv_2110_02528.fsClose`, `Papers.arxiv_2110_02528.cjClose`: saturation closures.
- `Papers.arxiv_2110_02528.hasFS1_iff_comp_eq`, `Papers.arxiv_2110_02528.hasFS2_iff_comp_eq`,
  `Papers.arxiv_2110_02528.isFSForestFrame_canonicalRel_fsComplexAlgebra`,
  `Papers.arxiv_2110_02528.fsCloseIsoCanonical`,
  `Papers.arxiv_2110_02528.fs_iso_canonical_of_fsClose_eq`,
  `Papers.arxiv_2110_02528.hasFS1_fsClose`, `Papers.arxiv_2110_02528.hasFS2_fsClose`,
  `Papers.arxiv_2110_02528.isFSForestFrame_fsClose`,
  `Papers.arxiv_2110_02528.fsComplexAlgebra_fsClose_eq`: Subsection 6.1 results.
- `Papers.arxiv_2110_02528.hasCJ1_iff_comp_eq`, `Papers.arxiv_2110_02528.hasCJ2_iff_comp_eq`,
  `Papers.arxiv_2110_02528.cjComplexAlgebra`, `Papers.arxiv_2110_02528.isDunn_cjComplexAlgebra`,
  `Papers.arxiv_2110_02528.isCJForestFrame_cjClose`,
  `Papers.arxiv_2110_02528.isBasicFrame_cjClose`,
  `Papers.arxiv_2110_02528.hasFS2_cjClose_of_hasFS2`,
  `Papers.arxiv_2110_02528.cjComplexAlgebra_cjClose_eq`,
  `Papers.arxiv_2110_02528.isCJForestFrame_canonicalRel_cjComplexAlgebra`,
  `Papers.arxiv_2110_02528.cjCloseIsoCanonical`: Subsection 6.2 results.
- `Papers.arxiv_2110_02528.isFSDForestFrame_iff_fs_and_cj`,
  `Papers.arxiv_2110_02528.hasFSD_iff_comp_eq`,
  `Papers.arxiv_2110_02528.cjComplexAlgebra_eq_fsComplexAlgebra_of_fsd`,
  `Papers.arxiv_2110_02528.isFSDForestFrame_canonicalRel_fsd`,
  `Papers.arxiv_2110_02528.fsd_fsClose_iso_canonical`,
  `Papers.arxiv_2110_02528.fsd_iso_canonical_of_fsClose_eq`,
  `Papers.arxiv_2110_02528.fsClose_eq_cjClose_of_fsd`,
  `Papers.arxiv_2110_02528.isFSDForestFrame_fsClose`: Subsection 6.3 results.

## Source correspondence

- `Capitulov2_6.tex` (lines 1372–1775, Section 6.1–6.3,
  `arXiv:2110.02528`): Lemmas `\ref{newxx}`, `\ref{CJcond}`, Propositions `\ref{FSP1}`,
  `\ref{FSP2}`, `\ref{CJP2}`, `\ref{CJP1}`, Corollaries at lines 1508, 1659, 1773, and Section 6.3
  propositions at lines 1753 and 1759.

## Formalization Notes

See `Papers/arxiv_2110_02528/ErrataWitnesses.lean` and `README.md#formalization-notes` for
verified counterexamples to the unqualified frame-isomorphism claims in `\ref{FSP1}` (line 1472) and
Section 6.3 (line 1753), and to `\ref{CJP2}`(iii) (line 1628).
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

/-! ### Relational closures and shared complex algebra lemmas -/

section SharedClosures

/-- FS-saturation closure `((· ≥ ·) ∘r R) ⊓ (R ∘r (· ≤ ·))` of a single relation `R`. -/
def fsClose {X : Type*} [LE X] (R : X → X → Prop) : X → X → Prop :=
  ((· ≥ ·) ∘r R) ⊓ (R ∘r (· ≤ ·))

/-- Membership characterization for `fsClose`. -/
@[simp, grind =]
lemma fsClose_iff {X : Type*} [LE X] {R : X → X → Prop} {x y : X} :
    fsClose R x y ↔ ((· ≥ ·) ∘r R) x y ∧ (R ∘r (· ≤ ·)) x y := Iff.rfl

/-- Any relation on a preorder is contained in `fsClose R`. -/
lemma le_fsClose {X : Type*} [Preorder X] (R : X → X → Prop) : R ≤ fsClose R :=
  fun _ _ hxy ↦ ⟨le_geRel_relComp R _ _ hxy, le_relComp_leRel R _ _ hxy⟩

/-- CJ-saturation closure `(R ∘r (· ≥ ·)) ⊓ (R ∘r (· ≤ ·))` of a single relation `R`. -/
def cjClose {X : Type*} [LE X] (R : X → X → Prop) : X → X → Prop :=
  (R ∘r (· ≥ ·)) ⊓ (R ∘r (· ≤ ·))

/-- Membership characterization for `cjClose`. -/
@[simp, grind =]
lemma cjClose_iff {X : Type*} [LE X] {R : X → X → Prop} {x y : X} :
    cjClose R x y ↔ (R ∘r (· ≥ ·)) x y ∧ (R ∘r (· ≤ ·)) x y := Iff.rfl

/-- Any relation on a preorder is contained in `cjClose R`. -/
lemma le_cjClose {X : Type*} [Preorder X] (R : X → X → Prop) : R ≤ cjClose R :=
  fun _ _ hxy ↦ ⟨le_relComp_geRel R _ _ hxy, le_relComp_leRel R _ _ hxy⟩

/-- Every single-relation complex algebra `(LowerSet X, lowerBoxOp R, lowerDiamondOp R)` satisfies
Dunn's axioms `(D1)` and `(D2)`. -/
theorem isDunn_complexHeytingModalAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hP1 : HasP1 R) (hP2 : HasP2 R) :
    @IsDunn (LowerSet X) (complexHeytingModalAlgebra hP1 hP2) :=
  let _ := complexHeytingModalAlgebra hP1 hP2
  { dunn1 := fun a _ x hx ↦ by
      by_cases hax : x ∈ lowerBoxOp R hP1 a
      · exact Or.inl hax
      · rw [mem_lowerBoxOp_iff] at hax
        push Not at hax
        obtain ⟨y, hxy, hya⟩ := hax
        exact Or.inr ⟨y, (hx y hxy).resolve_left hya, hxy⟩
    dunn2 := fun _ _ _ ⟨ha, ⟨y, hyb, hxy⟩⟩ ↦ ⟨y, ⟨ha y hxy, hyb⟩, hxy⟩ }

/-- Under `(P1)`, `R ∘r (· ≥ ·)` satisfies monotonicity `(M)` in its first argument. -/
lemma hasMonoFirst_comp_geRel_of_hasP1 {X : Type*} [Preorder X] {R : X → X → Prop}
    (hP1 : HasP1 R) : HasMonoFirst (R ∘r (· ≥ ·)) :=
  hasMonoFirst_iff_geRel_comp_le.mpr <| by
    rw [← Relation.comp_assoc]
    calc
      ((· ≥ ·) ∘r R) ∘r (· ≥ ·) ≤ (R ∘r (· ≥ ·)) ∘r (· ≥ ·) := relComp_mono hP1 le_rfl
      _ = R ∘r ((· ≥ ·) ∘r (· ≥ ·)) := Relation.comp_assoc
      _ = R ∘r (· ≥ ·) := by rw [geRel_comp_geRel]

/-- Under `(P2)`, `R ∘r (· ≤ ·)` satisfies antimonotonicity `(A)` in its first argument. -/
lemma hasAntiFirst_comp_leRel_of_hasP2 {X : Type*} [Preorder X] {R : X → X → Prop}
    (hP2 : HasP2 R) : HasAntiFirst (R ∘r (· ≤ ·)) :=
  hasAntiFirst_iff_leRel_comp_le.mpr <| by
    rw [← Relation.comp_assoc]
    calc
      ((· ≤ ·) ∘r R) ∘r (· ≤ ·) ≤ (R ∘r (· ≤ ·)) ∘r (· ≤ ·) := relComp_mono hP2 le_rfl
      _ = R ∘r ((· ≤ ·) ∘r (· ≤ ·)) := Relation.comp_assoc
      _ = R ∘r (· ≤ ·) := by rw [leRel_comp_leRel]

private lemma canonicalRel_congr_ops {X : Type*} [PartialOrder X]
    {RB₁ RB₂ RD₁ RD₂ : X → X → Prop}
    (hP1₁ : HasP1 RB₁) (hP1₂ : HasP1 RB₂) (hP2₁ : HasP2 RD₁) (hP2₂ : HasP2 RD₂)
    (hb : ∀ a : LowerSet X, lowerBoxOp RB₁ hP1₁ a = lowerBoxOp RB₂ hP1₂ a)
    (hd : ∀ a : LowerSet X, lowerDiamondOp RD₁ hP2₁ a = lowerDiamondOp RD₂ hP2₂ a)
    (P Q : (HeytingSpectrum (LowerSet X))ᵒᵈ) :
    @canonicalRel (LowerSet X) (complexHeytingModalAlgebra hP1₁ hP2₁) P Q ↔
      @canonicalRel (LowerSet X) (complexHeytingModalAlgebra hP1₂ hP2₂) P Q := by
  simp only [canonicalRel_iff, canonicalBoxRel_iff, canonicalDiamondRel_iff]
  refine and_congr ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩ ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · change lowerBoxOp RB₂ hP1₂ a ∈ OrderDual.ofDual P at ha
    rw [← hb a] at ha
    exact h a ha
  · change lowerBoxOp RB₁ hP1₁ a ∈ OrderDual.ofDual P at ha
    rw [hb a] at ha
    exact h a ha
  · change lowerDiamondOp RD₂ hP2₂ a ∈ OrderDual.ofDual P
    rw [← hd a]
    exact h a ha
  · change lowerDiamondOp RD₁ hP2₁ a ∈ OrderDual.ofDual P
    rw [hd a]
    exact h a ha

end SharedClosures

/-! ### Subsection 6.1: FS-forest frames -/

section FSForestFrames

/-- On any preorder, `(FS1)` holds iff `(· ≤ ·) ∘r R ∘r (· ≤ ·) = R ∘r (· ≤ ·)`. -/
theorem hasFS1_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    HasFS1 R ↔ (· ≤ ·) ∘r R ∘r (· ≤ ·) = R ∘r (· ≤ ·) := by
  refine ⟨fun h ↦ le_antisymm ?_ (le_leRel_relComp (R ∘r (· ≤ ·))), fun h ↦ ?_⟩
  · rw [← Relation.comp_assoc]
    calc
      ((· ≤ ·) ∘r R) ∘r (· ≤ ·) ≤ (R ∘r (· ≤ ·)) ∘r (· ≤ ·) := relComp_mono h le_rfl
      _ = R ∘r ((· ≤ ·) ∘r (· ≤ ·)) := Relation.comp_assoc
      _ = R ∘r (· ≤ ·) := by rw [leRel_comp_leRel]
  · calc
      (· ≤ ·) ∘r R ≤ (· ≤ ·) ∘r (R ∘r (· ≤ ·)) := relComp_mono le_rfl (le_relComp_leRel R)
      _ = R ∘r (· ≤ ·) := h

/-- On any preorder, `(FS2)` holds iff `(· ≥ ·) ∘r R ∘r (· ≥ ·) = (· ≥ ·) ∘r R`. -/
theorem hasFS2_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    HasFS2 R ↔ (· ≥ ·) ∘r R ∘r (· ≥ ·) = (· ≥ ·) ∘r R := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ ?_⟩
  · calc
      (· ≥ ·) ∘r (R ∘r (· ≥ ·)) ≤ (· ≥ ·) ∘r ((· ≥ ·) ∘r R) := relComp_mono le_rfl h
      _ = ((· ≥ ·) ∘r (· ≥ ·)) ∘r R := Relation.comp_assoc.symm
      _ = (· ≥ ·) ∘r R := by rw [geRel_comp_geRel]
  · rw [← Relation.comp_assoc]
    exact le_relComp_geRel ((· ≥ ·) ∘r R)
  · calc
      R ∘r (· ≥ ·) ≤ (· ≥ ·) ∘r (R ∘r (· ≥ ·)) := le_geRel_relComp (R ∘r (· ≥ ·))
      _ = (· ≥ ·) ∘r R := h

/-- The complex algebra `fsComplexAlgebra hF.2.1` of any FS-forest frame `(X, R)` is a Gödel
algebra satisfying Fischer Servi's axioms. -/
theorem isGodelAlgebra_fsComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSForestFrame X R) :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet X) (fsComplexAlgebra hF.2.1).toHeytingAlgebra ∧
      @IsFischerServi (LowerSet X) (fsComplexAlgebra hF.2.1) :=
  ⟨LowerSet.isGodelAlgebra_iff_isForestPoset.mpr hF.1,
    isFischerServi_fsComplexAlgebra hF.2.1 hF.2.2⟩

/-- For every FS-forest frame `(X, R)`, the canonical frame of `fsComplexAlgebra hF.2.1` is an
FS-forest frame. -/
theorem isFSForestFrame_canonicalRel_fsComplexAlgebra {X : Type*} [PartialOrder X]
    {R : X → X → Prop} (hF : IsFSForestFrame X R) :
    let _ := fsComplexAlgebra hF.2.1
    IsFSForestFrame (HeytingSpectrum (LowerSet X))ᵒᵈ
      (@canonicalRel (LowerSet X) (fsComplexAlgebra hF.2.1)) := by
  let _ : HeytingModalAlgebra (LowerSet X) := fsComplexAlgebra hF.2.1
  let _ : HeytingAlgebra.IsGodelAlgebra (LowerSet X) :=
    LowerSet.isGodelAlgebra_iff_isForestPoset.mpr hF.1
  let _ : IsFischerServi (LowerSet X) := isFischerServi_fsComplexAlgebra hF.2.1 hF.2.2
  exact isFSForestFrame_canonicalRel_of_isFischerServi (LowerSet X)

/-- For every finite FS-forest frame `(X, R)`, `(X, fsClose R)` is isomorphic as a single-relation
ordered frame to the canonical frame of `fsComplexAlgebra hF.2.1`. -/
noncomputable def fsCloseIsoCanonical {X : Type*} [PartialOrder X] [Finite X]
    {R : X → X → Prop} (hF : IsFSForestFrame X R) :
    RelFrameIso (fsClose R) (@canonicalRel (LowerSet X) (fsComplexAlgebra hF.2.1)) where
  toRelIso := LowerSet.orderIsoSpectrumDual X
  map_acc_iff' x₁ x₂ := by
    have hF2 : IsForestFrame X ((· ≥ ·) ∘r R) (R ∘r (· ≤ ·)) :=
      ⟨hF.1, hasMonoFirst_geRel_comp R, hasAntiFirst_comp_leRel_of_hasP2 hF.2.1⟩
    have hbox : ((· ≥ ·) ∘r R) ∘r (· ≥ ·) = (· ≥ ·) ∘r R := by
      rw [Relation.comp_assoc]
      exact hasFS2_iff_comp_eq.mp hF.2.2
    have hdia : (R ∘r (· ≤ ·)) ∘r (· ≤ ·) = R ∘r (· ≤ ·) := by
      rw [Relation.comp_assoc, leRel_comp_leRel]
    let e := forestFrameIsoCanonical hF2 hbox hdia
    change (@canonicalRel (LowerSet X) (fsComplexAlgebra hF.2.1))
        (LowerSet.toSpectrumDual x₁) (LowerSet.toSpectrumDual x₂) ↔ fsClose R x₁ x₂
    have hcongr := canonicalRel_congr_ops (hasP1_geRel_comp R) hF2.2.1.hasP1
      hF.2.1 hF2.2.2.hasP2 (fun _ ↦ rfl)
      (fun a ↦ (lowerDiamondOp_comp_leRel hF.2.1 hF2.2.2.hasP2 a).symm)
      (LowerSet.toSpectrumDual x₁) (LowerSet.toSpectrumDual x₂)
    refine hcongr.trans ?_
    let _ := complexHeytingModalAlgebra hF2.2.1.hasP1 hF2.2.2.hasP2
    rw [canonicalRel_iff, fsClose_iff]
    exact and_congr (e.map_boxRel_iff (x₁ := x₁) (x₂ := x₂))
      (e.map_diamondRel_iff (x₁ := x₁) (x₂ := x₂))

/-- Evaluation of `fsCloseIsoCanonical` agrees with `LowerSet.toSpectrumDual`. -/
@[simp, grind =]
lemma fsCloseIsoCanonical_apply {X : Type*} [PartialOrder X] [Finite X] {R : X → X → Prop}
    (hF : IsFSForestFrame X R) (x : X) :
    fsCloseIsoCanonical hF x = LowerSet.toSpectrumDual x := rfl

/-- For every finite FS-forest frame `(X, R)` satisfying `R = fsClose R`, `(X, R)` itself is
isomorphic to the canonical frame of `fsComplexAlgebra hF.2.1`. -/
noncomputable def fs_iso_canonical_of_fsClose_eq {X : Type*} [PartialOrder X] [Finite X]
    {R : X → X → Prop} (hF : IsFSForestFrame X R) (heq : R = fsClose R) :
    RelFrameIso R (@canonicalRel (LowerSet X) (fsComplexAlgebra hF.2.1)) where
  toRelIso := (fsCloseIsoCanonical hF).toRelIso
  map_acc_iff' x₁ x₂ :=
    ((fsCloseIsoCanonical hF).map_acc_iff' x₁ x₂).trans (heq ▸ Iff.rfl)

/-- On any preorder, `fsClose R` satisfies `(FS1)` whenever `R` satisfies `(FS1)`. -/
theorem hasFS1_fsClose {X : Type*} [Preorder X] {R : X → X → Prop} (hFS1 : HasFS1 R) :
    HasFS1 (fsClose R) := fun x y ⟨z, hxz, hzc⟩ ↦ by
  obtain ⟨w, hzw, hwc⟩ := hzc.2
  obtain ⟨u, hxu, huw⟩ := hFS1 x w ⟨z, hxz, hzw⟩
  exact ⟨u, le_fsClose R x u hxu, huw.trans hwc⟩

/-- On any preorder, `fsClose R` satisfies `(FS2)` whenever `R` satisfies `(FS2)`. -/
theorem hasFS2_fsClose {X : Type*} [Preorder X] {R : X → X → Prop} (hFS2 : HasFS2 R) :
    HasFS2 (fsClose R) := fun x y ⟨z, hxz, hzy⟩ ↦ by
  have hcomp : ((· ≥ ·) ∘r (R ∘r (· ≥ ·))) x y :=
    ⟨hxz.1.choose, hxz.1.choose_spec.1, z, hxz.1.choose_spec.2, hzy⟩
  obtain ⟨w, hxw, hwc⟩ := (hasFS2_iff_comp_eq.mp hFS2) ▸ hcomp
  exact ⟨w, hxw, le_fsClose R w y hwc⟩

/-- `(X, fsClose R)` is an FS-forest frame whenever `(X, R)` is an FS-forest frame. -/
theorem isFSForestFrame_fsClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSForestFrame X R) : IsFSForestFrame X (fsClose R) :=
  ⟨hF.1, hasFS1_fsClose hF.2.1, hasFS2_fsClose hF.2.2⟩

/-- Left composition with `(· ≥ ·)` absorbs `fsClose`: `(· ≥ ·) ∘r fsClose R = (· ≥ ·) ∘r R`. -/
theorem geRel_comp_fsClose_eq {X : Type*} [Preorder X] (R : X → X → Prop) :
    (· ≥ ·) ∘r fsClose R = (· ≥ ·) ∘r R := by
  refine le_antisymm ?_ (relComp_mono le_rfl (le_fsClose R))
  calc
    (· ≥ ·) ∘r fsClose R ≤ (· ≥ ·) ∘r ((· ≥ ·) ∘r R) :=
      relComp_mono le_rfl (fun _ _ h ↦ h.1)
    _ = ((· ≥ ·) ∘r (· ≥ ·)) ∘r R := Relation.comp_assoc.symm
    _ = (· ≥ ·) ∘r R := by rw [geRel_comp_geRel]

/-- Right composition with `(· ≤ ·)` absorbs `fsClose`: `fsClose R ∘r (· ≤ ·) = R ∘r (· ≤ ·)`. -/
theorem fsClose_comp_leRel_eq {X : Type*} [Preorder X] (R : X → X → Prop) :
    fsClose R ∘r (· ≤ ·) = R ∘r (· ≤ ·) := by
  refine le_antisymm ?_ (relComp_mono (le_fsClose R) le_rfl)
  calc
    fsClose R ∘r (· ≤ ·) ≤ (R ∘r (· ≤ ·)) ∘r (· ≤ ·) :=
      relComp_mono (fun _ _ h ↦ h.2) le_rfl
    _ = R ∘r ((· ≤ ·) ∘r (· ≤ ·)) := Relation.comp_assoc
    _ = R ∘r (· ≤ ·) := by rw [leRel_comp_leRel]

/-- The saturation operator `fsClose` is idempotent on any preorder. -/
theorem fsClose_idem {X : Type*} [Preorder X] (R : X → X → Prop) :
    fsClose (fsClose R) = fsClose R := by
  rw [fsClose, geRel_comp_fsClose_eq R, fsClose_comp_leRel_eq R]; rfl

/-- On any preorder, `fsClose R` induces the same necessity operator (via `(· ≥ ·) ∘r ·`) and the
same possibility operator as `R` whenever `R` satisfies `(FS1)`. -/
theorem lowerOps_fsClose_eq {X : Type*} [Preorder X] {R : X → X → Prop}
    (hFS1 : HasFS1 R) :
    lowerBoxOp ((· ≥ ·) ∘r fsClose R) (hasP1_geRel_comp (fsClose R)) =
        lowerBoxOp ((· ≥ ·) ∘r R) (hasP1_geRel_comp R) ∧
      lowerDiamondOp (fsClose R) (hasFS1_fsClose hFS1) = lowerDiamondOp R hFS1 :=
  ⟨lowerBoxOp_eq_of_eq _ _ (geRel_comp_fsClose_eq R),
    funext fun a ↦ (lowerDiamondOp_comp_leRel (hasFS1_fsClose hFS1)
      (hasP2_iff.mpr (hasAntiFirst_comp_leRel_of_hasP2 (hasFS1_fsClose hFS1)).hasP2) a).symm.trans
      ((congrFun (lowerDiamondOp_eq_of_eq _ _ (fsClose_comp_leRel_eq R)) a).trans
        (lowerDiamondOp_comp_leRel hFS1
          (hasP2_iff.mpr (hasAntiFirst_comp_leRel_of_hasP2 hFS1).hasP2) a))⟩

/-- For any FS-forest frame `(X, R)`, `fsClose R` generates the exact same complex Fischer Servi
Gödel algebra as `R`. -/
theorem fsComplexAlgebra_fsClose_eq {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSForestFrame X R) :
    fsComplexAlgebra (hasFS1_fsClose hF.2.1) = fsComplexAlgebra hF.2.1 :=
  let h := lowerOps_fsClose_eq hF.2.1
  complexHeytingModalAlgebra_eq_of_eq _ _ _ _ h.1 h.2

end FSForestFrames

/-! ### Subsection 6.2: CJ-forest frames -/

section CJForestFrames

/-- On any preorder, `(CJ1)` holds iff `(· ≤ ·) ∘r R ∘r (· ≤ ·) = R ∘r (· ≤ ·)`. -/
theorem hasCJ1_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    HasCJ1 R ↔ (· ≤ ·) ∘r R ∘r (· ≤ ·) = R ∘r (· ≤ ·) := hasFS1_iff_comp_eq

/-- On any preorder, `(CJ2)` holds iff `(· ≥ ·) ∘r R ∘r (· ≥ ·) = R ∘r (· ≥ ·)`. -/
theorem hasCJ2_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    HasCJ2 R ↔ (· ≥ ·) ∘r R ∘r (· ≥ ·) = R ∘r (· ≥ ·) := by
  refine ⟨fun h ↦ le_antisymm ?_ (le_geRel_relComp (R ∘r (· ≥ ·))), fun h ↦ ?_⟩
  · rw [← Relation.comp_assoc]
    calc
      ((· ≥ ·) ∘r R) ∘r (· ≥ ·) ≤ (R ∘r (· ≥ ·)) ∘r (· ≥ ·) := relComp_mono h le_rfl
      _ = R ∘r ((· ≥ ·) ∘r (· ≥ ·)) := Relation.comp_assoc
      _ = R ∘r (· ≥ ·) := by rw [geRel_comp_geRel]
  · calc
      (· ≥ ·) ∘r R ≤ (· ≥ ·) ∘r (R ∘r (· ≥ ·)) := relComp_mono le_rfl (le_relComp_geRel R)
      _ = R ∘r (· ≥ ·) := h

/-- Complex `HeytingModalAlgebra` on `LowerSet X` induced by a single relation `R` satisfying
`(CJ1)` and `(CJ2)`, with `box := lowerBoxOp R` and `diamond := lowerDiamondOp R`. -/
@[instance_reducible]
def cjComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) : HeytingModalAlgebra (LowerSet X) :=
  complexHeytingModalAlgebra (hasCJ2_iff_hasP1.mp hCJ2) (hasCJ1_iff_hasP2.mp hCJ1)

/-- Necessity of `cjComplexAlgebra` acts as `lowerBoxOp R`. -/
lemma cjComplexAlgebra_box {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) (a : LowerSet X) :
    @HeytingModalAlgebra.box _ (cjComplexAlgebra hCJ1 hCJ2) a =
      lowerBoxOp R (hasCJ2_iff_hasP1.mp hCJ2) a := rfl

/-- Possibility of `cjComplexAlgebra` acts as `lowerDiamondOp R`. -/
lemma cjComplexAlgebra_diamond {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) (a : LowerSet X) :
    @HeytingModalAlgebra.diamond _ (cjComplexAlgebra hCJ1 hCJ2) a =
      lowerDiamondOp R (hasCJ1_iff_hasP2.mp hCJ1) a := rfl

/-- The complex algebra `cjComplexAlgebra hF.2.1 hF.2.2` of any CJ-forest frame `(X, R)` is a Gödel
algebra satisfying Dunn's axioms. -/
theorem isDunn_cjComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet X)
        (cjComplexAlgebra hF.2.1 hF.2.2).toHeytingAlgebra ∧
      @IsDunn (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2) :=
  ⟨LowerSet.isGodelAlgebra_iff_isForestPoset.mpr hF.1,
    isDunn_complexHeytingModalAlgebra (hasCJ2_iff_hasP1.mp hF.2.2) (hasCJ1_iff_hasP2.mp hF.2.1)⟩

/-- In the complex algebra of a CJ-forest frame, `box` and `diamond` preserve Boolean elements. -/
theorem mem_booleanElements_cjComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) {a : LowerSet X}
    (ha : a ∈ @booleanElements (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2).toHeytingAlgebra) :
    let _ := cjComplexAlgebra hF.2.1 hF.2.2
    box a ∈ booleanElements (LowerSet X) ∧ diamond a ∈ booleanElements (LowerSet X) := by
  let _ := cjComplexAlgebra hF.2.1 hF.2.2
  let _ : IsDunn (LowerSet X) := (isDunn_cjComplexAlgebra hF).2
  exact mem_booleanElements_box_and_diamond_of_isDunn ha

/-- Equivalence of `cjComplexAlgebra` with the two-relation complex algebra induced by
`R ∘r (· ≥ ·)` and `R ∘r (· ≤ ·)`. -/
theorem cjComplexAlgebra_eq_comp {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) :
    cjComplexAlgebra hCJ1 hCJ2 =
      complexHeytingModalAlgebra (hasMonoFirst_comp_geRel_of_hasP1 hCJ2).hasP1
        (hasAntiFirst_comp_leRel_of_hasP2 hCJ1).hasP2 :=
  (complexHeytingModalAlgebra_eq_of_eq _ _ _ _
    (funext (lowerBoxOp_comp_geRel (hasCJ2_iff_hasP1.mp hCJ2)
      (hasMonoFirst_comp_geRel_of_hasP1 hCJ2).hasP1))
    (funext (lowerDiamondOp_comp_leRel (hasCJ1_iff_hasP2.mp hCJ1)
      (hasAntiFirst_comp_leRel_of_hasP2 hCJ1).hasP2))).symm

/-- On any preorder, `cjClose R` satisfies `(CJ1)` whenever `R` satisfies `(CJ1)`. -/
theorem hasCJ1_cjClose {X : Type*} [Preorder X] {R : X → X → Prop} (hCJ1 : HasCJ1 R) :
    HasCJ1 (cjClose R) := fun x y ⟨z, hxz, hzc⟩ ↦ by
  obtain ⟨w, hzw, hwc⟩ := hzc.2
  obtain ⟨u, hxu, huw⟩ := hCJ1 x w ⟨z, hxz, hzw⟩
  exact ⟨u, le_cjClose R x u hxu, huw.trans hwc⟩

/-- On any preorder, `cjClose R` satisfies `(CJ2)` whenever `R` satisfies `(CJ2)`. -/
theorem hasCJ2_cjClose {X : Type*} [Preorder X] {R : X → X → Prop} (hCJ2 : HasCJ2 R) :
    HasCJ2 (cjClose R) := fun x y ⟨z, hxz, hzc⟩ ↦ by
  obtain ⟨w, hzw, hwc⟩ := hzc.1
  obtain ⟨u, hxu, huw⟩ := hCJ2 x w ⟨z, hxz, hzw⟩
  exact ⟨u, le_cjClose R x u hxu, hwc.trans huw⟩

/-- `(X, cjClose R)` is a CJ-forest frame whenever `(X, R)` is a CJ-forest frame. -/
theorem isCJForestFrame_cjClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) : IsCJForestFrame X (cjClose R) :=
  ⟨hF.1, hasCJ1_cjClose hF.2.1, hasCJ2_cjClose hF.2.2⟩

/-- Right composition with `(· ≥ ·)` absorbs `cjClose`: `cjClose R ∘r (· ≥ ·) = R ∘r (· ≥ ·)`. -/
theorem cjClose_comp_geRel_eq {X : Type*} [Preorder X] (R : X → X → Prop) :
    cjClose R ∘r (· ≥ ·) = R ∘r (· ≥ ·) := by
  refine le_antisymm ?_ (relComp_mono (le_cjClose R) le_rfl)
  calc
    cjClose R ∘r (· ≥ ·) ≤ (R ∘r (· ≥ ·)) ∘r (· ≥ ·) :=
      relComp_mono (fun _ _ h ↦ h.1) le_rfl
    _ = R ∘r ((· ≥ ·) ∘r (· ≥ ·)) := Relation.comp_assoc
    _ = R ∘r (· ≥ ·) := by rw [geRel_comp_geRel]

/-- Right composition with `(· ≤ ·)` absorbs `cjClose`: `cjClose R ∘r (· ≤ ·) = R ∘r (· ≤ ·)`. -/
theorem cjClose_comp_leRel_eq {X : Type*} [Preorder X] (R : X → X → Prop) :
    cjClose R ∘r (· ≤ ·) = R ∘r (· ≤ ·) := by
  refine le_antisymm ?_ (relComp_mono (le_cjClose R) le_rfl)
  calc
    cjClose R ∘r (· ≤ ·) ≤ (R ∘r (· ≤ ·)) ∘r (· ≤ ·) :=
      relComp_mono (fun _ _ h ↦ h.2) le_rfl
    _ = R ∘r ((· ≤ ·) ∘r (· ≤ ·)) := Relation.comp_assoc
    _ = R ∘r (· ≤ ·) := by rw [leRel_comp_leRel]

/-- On any preorder, `cjClose R` satisfies `(FS2)` whenever `R` itself satisfies `(FS2)`. -/
theorem hasFS2_cjClose_of_hasFS2 {X : Type*} [Preorder X] {R : X → X → Prop} (hFS2 : HasFS2 R) :
    HasFS2 (cjClose R) := fun x y hxy ↦ by
  obtain ⟨w, hxw, hwy⟩ := hFS2 x y ((cjClose_comp_geRel_eq R ▸ hxy) : (R ∘r (· ≥ ·)) x y)
  exact ⟨w, hxw, le_cjClose R w y hwy⟩

/-- For every CJ-forest frame `(X, R)`, `(X, cjClose R)` is a basic frame witnessed by
`R ∘r (· ≥ ·)` and `R ∘r (· ≤ ·)`. -/
theorem isBasicFrame_cjClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) : IsBasicFrame X (cjClose R) :=
  ⟨hF.1, R ∘r (· ≥ ·), R ∘r (· ≤ ·),
    hasMonoFirst_comp_geRel_of_hasP1 hF.2.2, hasAntiFirst_comp_leRel_of_hasP2 hF.2.1, rfl⟩

/-- On any preorder, if `R` satisfies `(CJ1)` and `(CJ2)` then
`(· ≥ ·) ∘r (R ∘r (· ≥ ·)) = R ∘r (· ≥ ·)` and `(· ≤ ·) ∘r (R ∘r (· ≤ ·)) = R ∘r (· ≤ ·)`. -/
theorem cjClose_aux_ids {X : Type*} [Preorder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) :
    (· ≥ ·) ∘r (R ∘r (· ≥ ·)) = R ∘r (· ≥ ·) ∧ (· ≤ ·) ∘r (R ∘r (· ≤ ·)) = R ∘r (· ≤ ·) :=
  ⟨by rw [← Relation.comp_assoc, Relation.comp_assoc]; exact hasCJ2_iff_comp_eq.mp hCJ2,
    by rw [← Relation.comp_assoc, Relation.comp_assoc]; exact hasCJ1_iff_comp_eq.mp hCJ1⟩

/-- The saturation operator `cjClose` is idempotent on any preorder. -/
theorem cjClose_idem {X : Type*} [Preorder X] (R : X → X → Prop) :
    cjClose (cjClose R) = cjClose R := by
  rw [cjClose, cjClose_comp_geRel_eq R, cjClose_comp_leRel_eq R]; rfl

/-- On any preorder, `cjClose R` induces the same necessity and possibility operators as `R`
whenever `R` satisfies `(CJ1)` and `(CJ2)`. -/
theorem lowerOps_cjClose_eq {X : Type*} [Preorder X] {R : X → X → Prop}
    (hCJ1 : HasCJ1 R) (hCJ2 : HasCJ2 R) :
    lowerBoxOp (cjClose R) (hasCJ2_iff_hasP1.mp (hasCJ2_cjClose hCJ2)) =
        lowerBoxOp R (hasCJ2_iff_hasP1.mp hCJ2) ∧
      lowerDiamondOp (cjClose R) (hasCJ1_iff_hasP2.mp (hasCJ1_cjClose hCJ1)) =
        lowerDiamondOp R (hasCJ1_iff_hasP2.mp hCJ1) :=
  ⟨funext fun a ↦ (lowerBoxOp_comp_geRel (hasCJ2_cjClose hCJ2)
      (hasMonoFirst_comp_geRel_of_hasP1 (hasCJ2_cjClose hCJ2)).hasP1 a).symm.trans
      ((congrFun (lowerBoxOp_eq_of_eq _ _ (cjClose_comp_geRel_eq R)) a).trans
        (lowerBoxOp_comp_geRel hCJ2 (hasMonoFirst_comp_geRel_of_hasP1 hCJ2).hasP1 a)),
    funext fun a ↦ (lowerDiamondOp_comp_leRel (hasCJ1_cjClose hCJ1)
      (hasAntiFirst_comp_leRel_of_hasP2 (hasCJ1_cjClose hCJ1)).hasP2 a).symm.trans
      ((congrFun (lowerDiamondOp_eq_of_eq _ _ (cjClose_comp_leRel_eq R)) a).trans
        (lowerDiamondOp_comp_leRel hCJ1 (hasAntiFirst_comp_leRel_of_hasP2 hCJ1).hasP2 a))⟩

/-- For any CJ-forest frame `(X, R)`, `cjClose R` generates the exact same complex Dunn–Gödel
algebra as `R`. -/
theorem cjComplexAlgebra_cjClose_eq {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) :
    cjComplexAlgebra (hasCJ1_cjClose hF.2.1) (hasCJ2_cjClose hF.2.2) =
      cjComplexAlgebra hF.2.1 hF.2.2 :=
  let h := lowerOps_cjClose_eq hF.2.1 hF.2.2
  complexHeytingModalAlgebra_eq_of_eq _ _ _ _ h.1 h.2

/-- For every CJ-forest frame `(X, R)`, the canonical frame of `cjComplexAlgebra hF.2.1 hF.2.2` is
a CJ-forest frame. -/
theorem isCJForestFrame_canonicalRel_cjComplexAlgebra {X : Type*} [PartialOrder X]
    {R : X → X → Prop} (hF : IsCJForestFrame X R) :
    IsCJForestFrame (HeytingSpectrum (LowerSet X))ᵒᵈ
      (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2)) := by
  let _ : HeytingModalAlgebra (LowerSet X) := cjComplexAlgebra hF.2.1 hF.2.2
  let _ : HeytingAlgebra.IsGodelAlgebra (LowerSet X) := (isDunn_cjComplexAlgebra hF).1
  let _ : IsDunn (LowerSet X) := (isDunn_cjComplexAlgebra hF).2
  exact isCJForestFrame_canonicalRel_of_isDunn (LowerSet X)

/-- For every finite CJ-forest frame `(X, R)`, `(X, cjClose R)` is isomorphic as a single-relation
ordered frame to the canonical frame of `cjComplexAlgebra hF.2.1 hF.2.2`. -/
noncomputable def cjCloseIsoCanonical {X : Type*} [PartialOrder X] [Finite X]
    {R : X → X → Prop} (hF : IsCJForestFrame X R) :
    RelFrameIso (cjClose R) (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2)) where
  toRelIso := LowerSet.orderIsoSpectrumDual X
  map_acc_iff' x₁ x₂ := by
    have hF2 : IsForestFrame X (R ∘r (· ≥ ·)) (R ∘r (· ≤ ·)) :=
      ⟨hF.1, hasMonoFirst_comp_geRel_of_hasP1 hF.2.2, hasAntiFirst_comp_leRel_of_hasP2 hF.2.1⟩
    have hbox : (R ∘r (· ≥ ·)) ∘r (· ≥ ·) = R ∘r (· ≥ ·) := by
      rw [Relation.comp_assoc, geRel_comp_geRel]
    have hdia : (R ∘r (· ≤ ·)) ∘r (· ≤ ·) = R ∘r (· ≤ ·) := by
      rw [Relation.comp_assoc, leRel_comp_leRel]
    let e := forestFrameIsoCanonical hF2 hbox hdia
    change (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2))
        (LowerSet.toSpectrumDual x₁) (LowerSet.toSpectrumDual x₂) ↔ cjClose R x₁ x₂
    have hcongr := canonicalRel_congr_ops (hasCJ2_iff_hasP1.mp hF.2.2) hF2.2.1.hasP1
      (hasCJ1_iff_hasP2.mp hF.2.1) hF2.2.2.hasP2
      (fun a ↦ (lowerBoxOp_comp_geRel (hasCJ2_iff_hasP1.mp hF.2.2) hF2.2.1.hasP1 a).symm)
      (fun a ↦ (lowerDiamondOp_comp_leRel (hasCJ1_iff_hasP2.mp hF.2.1) hF2.2.2.hasP2 a).symm)
      (LowerSet.toSpectrumDual x₁) (LowerSet.toSpectrumDual x₂)
    refine hcongr.trans ?_
    let _ := complexHeytingModalAlgebra hF2.2.1.hasP1 hF2.2.2.hasP2
    rw [canonicalRel_iff, cjClose_iff]
    exact and_congr (e.map_boxRel_iff (x₁ := x₁) (x₂ := x₂))
      (e.map_diamondRel_iff (x₁ := x₁) (x₂ := x₂))

/-- Evaluation of `cjCloseIsoCanonical` agrees with `LowerSet.toSpectrumDual`. -/
@[simp, grind =]
lemma cjCloseIsoCanonical_apply {X : Type*} [PartialOrder X] [Finite X] {R : X → X → Prop}
    (hF : IsCJForestFrame X R) (x : X) :
    cjCloseIsoCanonical hF x = LowerSet.toSpectrumDual x := rfl

end CJForestFrames

/-! ### Subsection 6.3: FSD-forest frames -/

section FSDForestFrames

/-- A single-relation frame `(X, R)` is an FSD-forest frame if and only if it is both an
FS-forest frame and a CJ-forest frame. -/
theorem isFSDForestFrame_iff_fs_and_cj {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsFSDForestFrame X R ↔ IsFSForestFrame X R ∧ IsCJForestFrame X R :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1, h.2.2.2⟩⟩,
    fun ⟨hfs, hcj⟩ ↦ ⟨hfs.1, hfs.2.1, hfs.2.2, hcj.2.2⟩⟩

/-- Equivalence of `HasFS1 R ∧ HasFS2 R ∧ HasCJ2 R` with `(FS1')` and `(FSCJ2)`:
`R ∘r (· ≤ ·) = (· ≤ ·) ∘r R ∘r (· ≤ ·)` and `R ∘r (· ≥ ·) = (· ≥ ·) ∘r R`. -/
theorem hasFSD_iff_comp_eq {X : Type*} [Preorder X] {R : X → X → Prop} :
    (HasFS1 R ∧ HasFS2 R ∧ HasCJ2 R) ↔
      ((· ≤ ·) ∘r R ∘r (· ≤ ·) = R ∘r (· ≤ ·) ∧ R ∘r (· ≥ ·) = (· ≥ ·) ∘r R) := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hasFS1_iff_comp_eq.mp h1, le_antisymm h2 h3⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hasFS1_iff_comp_eq.mpr h1, h2.le, h2.ge⟩⟩

/-- On any preorder, if `R` satisfies `(FS2)` and `(CJ2)` then `fsClose R = cjClose R`. -/
theorem fsClose_eq_cjClose_of_fsd {X : Type*} [Preorder X] {R : X → X → Prop}
    (hFS2 : HasFS2 R) (hCJ2 : HasCJ2 R) : fsClose R = cjClose R := by
  have h : R ∘r (· ≥ ·) = (· ≥ ·) ∘r R := le_antisymm hFS2 hCJ2
  rw [fsClose, cjClose, h]

/-- In any FSD-forest frame `(X, R)`, `cjComplexAlgebra` coincides with `fsComplexAlgebra`. -/
theorem cjComplexAlgebra_eq_fsComplexAlgebra_of_fsd {X : Type*} [PartialOrder X]
    {R : X → X → Prop} (hF : IsFSDForestFrame X R) :
    cjComplexAlgebra hF.2.1 hF.2.2.2 = fsComplexAlgebra hF.2.1 :=
  complexHeytingModalAlgebra_eq_of_eq _ _ _ _
    (funext (lowerBoxOp_geRel_comp hF.2.2.2 (hasP1_geRel_comp R))).symm rfl

/-- The complex algebra of any FSD-forest frame is a Gödel algebra satisfying both Dunn's and
Fischer Servi's axioms. -/
theorem isDunn_isFischerServi_of_fsd {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSDForestFrame X R) :
    @HeytingAlgebra.IsGodelAlgebra (LowerSet X)
        (cjComplexAlgebra hF.2.1 hF.2.2.2).toHeytingAlgebra ∧
      @IsDunn (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2.2) ∧
      @IsFischerServi (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2.2) := by
  have hfs : IsFSForestFrame X R := (isFSDForestFrame_iff_fs_and_cj.mp hF).1
  have hcj : IsCJForestFrame X R := (isFSDForestFrame_iff_fs_and_cj.mp hF).2
  have hD := isDunn_cjComplexAlgebra hcj
  have hFS := isFischerServi_fsComplexAlgebra hfs.2.1 hfs.2.2
  rw [← cjComplexAlgebra_eq_fsComplexAlgebra_of_fsd hF] at hFS
  exact ⟨hD.1, hD.2, hFS⟩

/-- The canonical frame of the complex algebra of any FSD-forest frame is an FSD-forest frame. -/
theorem isFSDForestFrame_canonicalRel_fsd {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSDForestFrame X R) :
    IsFSDForestFrame (HeytingSpectrum (LowerSet X))ᵒᵈ
      (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2.2)) := by
  obtain ⟨hG, hD, hFS⟩ := isDunn_isFischerServi_of_fsd hF
  let _ : HeytingModalAlgebra (LowerSet X) := cjComplexAlgebra hF.2.1 hF.2.2.2
  let _ : HeytingAlgebra.IsGodelAlgebra (LowerSet X) := hG
  let _ : IsDunn (LowerSet X) := hD
  let _ : IsFischerServi (LowerSet X) := hFS
  exact isFSDForestFrame_iff_fs_and_cj.mpr
    ⟨isFSForestFrame_canonicalRel_of_isFischerServi (LowerSet X),
      isCJForestFrame_canonicalRel_of_isDunn (LowerSet X)⟩

/-- For every finite FSD-forest frame `(X, R)`, `(X, fsClose R)` is isomorphic as a single-relation
ordered frame to the canonical frame of `cjComplexAlgebra hF.2.1 hF.2.2.2`. -/
noncomputable def fsd_fsClose_iso_canonical {X : Type*} [PartialOrder X] [Finite X]
    {R : X → X → Prop} (hF : IsFSDForestFrame X R) :
    RelFrameIso (fsClose R) (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2.2)) :=
  let hcj : IsCJForestFrame X R := (isFSDForestFrame_iff_fs_and_cj.mp hF).2
  { toRelIso := (cjCloseIsoCanonical hcj).toRelIso
    map_acc_iff' := fun x₁ x₂ ↦
      ((cjCloseIsoCanonical hcj).map_acc_iff' x₁ x₂).trans
        ((fsClose_eq_cjClose_of_fsd hF.2.2.1 hF.2.2.2) ▸ Iff.rfl) }

/-- For every finite FSD-forest frame `(X, R)` satisfying `R = fsClose R`, `(X, R)` itself is
isomorphic to the canonical frame of `cjComplexAlgebra hF.2.1 hF.2.2.2`. -/
noncomputable def fsd_iso_canonical_of_fsClose_eq {X : Type*} [PartialOrder X] [Finite X]
    {R : X → X → Prop} (hF : IsFSDForestFrame X R) (heq : R = fsClose R) :
    RelFrameIso R (@canonicalRel (LowerSet X) (cjComplexAlgebra hF.2.1 hF.2.2.2)) where
  toRelIso := (fsd_fsClose_iso_canonical hF).toRelIso
  map_acc_iff' x₁ x₂ :=
    ((fsd_fsClose_iso_canonical hF).map_acc_iff' x₁ x₂).trans (heq ▸ Iff.rfl)

/-- `(X, fsClose R)` is an FSD-forest frame whenever `(X, R)` is an FSD-forest frame. -/
theorem isFSDForestFrame_fsClose {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSDForestFrame X R) : IsFSDForestFrame X (fsClose R) := by
  rw [isFSDForestFrame_iff_fs_and_cj] at hF ⊢
  refine ⟨isFSForestFrame_fsClose hF.1, ?_⟩
  rw [fsClose_eq_cjClose_of_fsd hF.1.2.2 hF.2.2.2]
  exact isCJForestFrame_cjClose hF.2

/-- On any preorder, if `R` satisfies `(FS1)`, `(FS2)`, and `(CJ2)`, then `fsClose R` satisfies
absorption under `(· ≥ ·)` and `(· ≤ ·)`, idempotence under both `fsClose` and `cjClose`, and
invariance of necessity and possibility operators. -/
theorem fsd_fsClose_props {X : Type*} [Preorder X] {R : X → X → Prop}
    (hFS1 : HasFS1 R) (hFS2 : HasFS2 R) (hCJ2 : HasCJ2 R) :
    ((· ≥ ·) ∘r fsClose R = (· ≥ ·) ∘r R ∧ fsClose R ∘r (· ≤ ·) = R ∘r (· ≤ ·)) ∧
      (fsClose (fsClose R) = fsClose R ∧ cjClose (fsClose R) = fsClose R) ∧
      (lowerBoxOp ((· ≥ ·) ∘r fsClose R) (hasP1_geRel_comp (fsClose R)) =
          lowerBoxOp ((· ≥ ·) ∘r R) (hasP1_geRel_comp R) ∧
        lowerBoxOp ((· ≥ ·) ∘r R) (hasP1_geRel_comp R) =
          lowerBoxOp R (hasCJ2_iff_hasP1.mp hCJ2) ∧
        lowerDiamondOp (fsClose R) (hasFS1_fsClose hFS1) = lowerDiamondOp R hFS1) := by
  have heq : fsClose R = cjClose R := fsClose_eq_cjClose_of_fsd hFS2 hCJ2
  have h1 := lowerOps_fsClose_eq hFS1
  refine ⟨⟨geRel_comp_fsClose_eq R, fsClose_comp_leRel_eq R⟩,
    ⟨fsClose_idem R, heq ▸ cjClose_idem R⟩, h1.1,
    funext (lowerBoxOp_geRel_comp (hasCJ2_iff_hasP1.mp hCJ2) (hasP1_geRel_comp R)), h1.2⟩

/-- For any FSD-forest frame `(X, R)`, `fsClose R` generates the exact same complex FSD-algebra
as `R`. -/
theorem fsdComplexAlgebra_fsClose_eq {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hF : IsFSDForestFrame X R) :
    let hF' := isFSDForestFrame_fsClose hF
    cjComplexAlgebra hF'.2.1 hF'.2.2.2 = cjComplexAlgebra hF.2.1 hF.2.2.2 := by
  intro hF'
  rw [cjComplexAlgebra_eq_fsComplexAlgebra_of_fsd hF',
    cjComplexAlgebra_eq_fsComplexAlgebra_of_fsd hF]
  exact fsComplexAlgebra_fsClose_eq (isFSDForestFrame_iff_fs_and_cj.mp hF).1

end FSDForestFrames

end Papers.arxiv_2110_02528
