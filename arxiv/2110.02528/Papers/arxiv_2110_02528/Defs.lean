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

public import PaperLib.Logic.NonClassical.GodelAlgebra
public import PaperLib.Logic.NonClassical.HeytingModalAlgebra
public import Mathlib.Logic.Relation

/-!
# Shared Definitions for Gödel Modal Algebras and Forest Frames (`arXiv:2110.02528`)

This module introduces the shared algebraic and relational structures used across our formalization
of Flaminio, Godo, Menchón, and Rodriguez, *Algebras and relational frames for Gödel modal logic
and some of its extensions* (`arXiv:2110.02528`):
1. Relation composition helpers (`Relation.Comp`) and co-filter / preimage notions.
2. Canonical prime-filter relations `canonicalBoxRel` ($R_\Box$), `canonicalDiamondRel`
   ($R_\Diamond$), and `canonicalRel` ($R_{\bf A}$) on `(HeytingSpectrum A)ᵒᵈ`.
3. First-order relational frame conditions `(M)`, `(A)`, `(OR1)`, `(OR2)`, `(P1)`, `(P2)`,
   `(FS1)`, `(FS2)`, `(CJ1)`, `(CJ2)`, `(W1)`, and `(W2)`.
4. Subforest modal operators `lowerBoxOp` ($\beta$) and `lowerDiamondOp` ($\delta$) on
   `LowerSet X` and the induced `complexHeytingModalAlgebra` structure.
5. Frame predicates (`IsForestFrame`, `IsORFrame`, `IsPalmigianoFrame`, `IsBasicFrame`,
   `IsFSForestFrame`, `IsCJForestFrame`, `IsFSDForestFrame`, `IsWForestFrame`), bundled frame
   isomorphisms (`TwoRelFrameIso`, `RelFrameIso`), `booleanElements`, and `IsWModal`.

## Main declarations

- `Papers.arxiv_2110_02528.IsCoFilter`, `Papers.arxiv_2110_02528.IsCoFilterLaws`:
  co-filters and their non-empty-free upward/prime laws.
- `Papers.arxiv_2110_02528.boxPreimageFilter`, `Papers.arxiv_2110_02528.canonicalBoxRel`,
  `Papers.arxiv_2110_02528.canonicalDiamondRel`, `Papers.arxiv_2110_02528.canonicalRel`:
  canonical modal accessibility relations on `(HeytingSpectrum A)ᵒᵈ`.
- `Papers.arxiv_2110_02528.HasMonoFirst`, `Papers.arxiv_2110_02528.HasAntiFirst`,
  `Papers.arxiv_2110_02528.HasOR1`, `Papers.arxiv_2110_02528.HasOR2`,
  `Papers.arxiv_2110_02528.HasP1`, `Papers.arxiv_2110_02528.HasP2`,
  `Papers.arxiv_2110_02528.HasFS1`, `Papers.arxiv_2110_02528.HasFS2`,
  `Papers.arxiv_2110_02528.HasCJ1`, `Papers.arxiv_2110_02528.HasCJ2`,
  `Papers.arxiv_2110_02528.HasW1`, `Papers.arxiv_2110_02528.HasW2`:
  relational frame conditions.
- `Papers.arxiv_2110_02528.lowerBoxOp`, `Papers.arxiv_2110_02528.lowerDiamondOp`,
  `Papers.arxiv_2110_02528.complexHeytingModalAlgebra`: subforest complex algebra operators.
- `Papers.arxiv_2110_02528.IsForestFrame`, `Papers.arxiv_2110_02528.IsORFrame`,
  `Papers.arxiv_2110_02528.IsPalmigianoFrame`, `Papers.arxiv_2110_02528.IsBasicFrame`,
  `Papers.arxiv_2110_02528.IsFSForestFrame`, `Papers.arxiv_2110_02528.IsCJForestFrame`,
  `Papers.arxiv_2110_02528.IsFSDForestFrame`, `Papers.arxiv_2110_02528.IsWForestFrame`,
  `Papers.arxiv_2110_02528.TwoRelFrameIso`, `Papers.arxiv_2110_02528.RelFrameIso`:
  forest frame classes and isomorphisms.
- `Papers.arxiv_2110_02528.booleanElements`, `Papers.arxiv_2110_02528.IsWModal`:
  Boolean elements and the $\mathbb{WGAO}$ axiom class.

## Source correspondence

- `Capitulov2_6.tex` (lines 1–2158, `arXiv:2110.02528`):
  - Section 2 (``): `IsCoFilter`.
  - Section 3 (``): `boxPreimageFilter`, `canonicalBoxRel` (`\ref{eq:QBox}`),
    `canonicalDiamondRel` (`\ref{eq:Qdiamond}`), `lowerBoxOp` (`\ref{eqBetaR}`),
    `lowerDiamondOp` (`\ref{eqMQDiamond}`).
  - Section 4 (``): `IsForestFrame` (`\ref{def1}`), `IsORFrame`,
    `IsPalmigianoFrame`.
  - Section 5 (``): `IsBasicFrame` (`\ref{basic}`), `canonicalRel`,
    `booleanElements`, `TwoRelFrameIso`, `RelFrameIso`.
  - Section 6 (``): `IsFSForestFrame`, `IsCJForestFrame`,
    `IsFSDForestFrame`, `IsWForestFrame`, `IsWModal` (`\ref{defWGAO}`).

## Formalization Notes

See `README.md#formalization-notes` for all discrepancies documented in downstream modules.
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

/-! ### Relation composition helpers -/

/-- Scoped infix notation for relation composition `(r ∘r p) a c ↔ ∃ b, r a b ∧ p b c`. -/
scoped infixr:80 " ∘r " => Relation.Comp

/-- Membership characterization for relation composition `r ∘r s`. -/
@[scoped simp, scoped grind =]
lemma relComp_iff {α β γ : Type*} {r : α → β → Prop} {s : β → γ → Prop} {a : α} {c : γ} :
    (r ∘r s) a c ↔ ∃ b, r a b ∧ s b c := Iff.rfl

/-- Monotonicity of relation composition under pointwise inclusion. -/
lemma relComp_mono {α β γ : Type*} {r₁ r₂ : α → β → Prop} {s₁ s₂ : β → γ → Prop}
    (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) : r₁ ∘r s₁ ≤ r₂ ∘r s₂ :=
  fun _ _ ⟨b, hab, hbc⟩ ↦ ⟨b, hr _ _ hab, hs _ _ hbc⟩

/-- Any relation `R` is contained in `R ∘r (· ≥ ·)` on a preorder. -/
lemma le_relComp_geRel {X : Type*} [Preorder X] (R : X → X → Prop) :
    R ≤ R ∘r (· ≥ ·) :=
  fun _ y hxy ↦ ⟨y, hxy, le_rfl⟩

/-- Any relation `R` is contained in `(· ≥ ·) ∘r R` on a preorder. -/
lemma le_geRel_relComp {X : Type*} [Preorder X] (R : X → X → Prop) :
    R ≤ (· ≥ ·) ∘r R :=
  fun x _ hxy ↦ ⟨x, le_rfl, hxy⟩

/-- Any relation `R` is contained in `R ∘r (· ≤ ·)` on a preorder. -/
lemma le_relComp_leRel {X : Type*} [Preorder X] (R : X → X → Prop) :
    R ≤ R ∘r (· ≤ ·) :=
  fun _ y hxy ↦ ⟨y, hxy, le_rfl⟩

/-- Any relation `R` is contained in `(· ≤ ·) ∘r R` on a preorder. -/
lemma le_leRel_relComp {X : Type*} [Preorder X] (R : X → X → Prop) :
    R ≤ (· ≤ ·) ∘r R :=
  fun x _ hxy ↦ ⟨x, le_rfl, hxy⟩

/-- Transitivity idempotence `(· ≥ ·) ∘r (· ≥ ·) = (· ≥ ·)` on a preorder. -/
@[scoped simp, scoped grind =]
lemma geRel_comp_geRel {X : Type*} [Preorder X] :
    ((· ≥ ·) : X → X → Prop) ∘r (· ≥ ·) = (· ≥ ·) := by
  funext x z
  exact propext ⟨fun ⟨_, hxy, hyz⟩ ↦ hyz.trans hxy, fun hxz ↦ ⟨z, hxz, le_rfl⟩⟩

/-- Transitivity idempotence `(· ≤ ·) ∘r (· ≤ ·) = (· ≤ ·)` on a preorder. -/
@[scoped simp, scoped grind =]
lemma leRel_comp_leRel {X : Type*} [Preorder X] :
    ((· ≤ ·) : X → X → Prop) ∘r (· ≤ ·) = (· ≤ ·) := by
  funext x z
  exact propext ⟨fun ⟨_, hxy, hyz⟩ ↦ hxy.trans hyz, fun hxz ↦ ⟨x, le_rfl, hxz⟩⟩

/-! ### Co-filters, preimages, and canonical relations -/

/-- A subset `h` satisfies the co-filter closure laws (`IsCoFilterLaws`) if it is upward closed
and join-prime (`x ⊔ y ∈ h → x ∈ h ∨ y ∈ h`), without requiring nonemptiness. -/
def IsCoFilterLaws (A : Type*) [SemilatticeSup A] (h : Set A) : Prop :=
  IsUpperSet h ∧ ∀ ⦃x y : A⦄, x ⊔ y ∈ h → x ∈ h ∨ y ∈ h

/-- Characterization of `IsCoFilterLaws`. -/
@[simp, grind =]
lemma isCoFilterLaws_iff {A : Type*} [SemilatticeSup A] {h : Set A} :
    IsCoFilterLaws A h ↔ IsUpperSet h ∧ ∀ ⦃x y : A⦄, x ⊔ y ∈ h → x ∈ h ∨ y ∈ h := Iff.rfl

/-- A co-filter is a nonempty subset satisfying `IsCoFilterLaws`. -/
def IsCoFilter (A : Type*) [SemilatticeSup A] (h : Set A) : Prop :=
  h.Nonempty ∧ IsCoFilterLaws A h

/-- Characterization of `IsCoFilter`. -/
@[simp, grind =]
lemma isCoFilter_iff {A : Type*} [SemilatticeSup A] {h : Set A} :
    IsCoFilter A h ↔ h.Nonempty ∧ IsUpperSet h ∧ ∀ ⦃x y : A⦄, x ⊔ y ∈ h → x ∈ h ∨ y ∈ h :=
  Iff.rfl

/-- Preimage of a subset along `box`. -/
def boxPreimage (A : Type*) [HeytingModalAlgebra A] (f : Set A) : Set A :=
  HeytingModalAlgebra.box ⁻¹' f

/-- Membership characterization for `boxPreimage`. -/
@[simp, grind =]
lemma mem_boxPreimage_iff {A : Type*} [HeytingModalAlgebra A] {f : Set A} {a : A} :
    a ∈ boxPreimage A f ↔ box a ∈ f := Iff.rfl

/-- Preimage of a subset along `diamond`. -/
def diamondPreimage (A : Type*) [HeytingModalAlgebra A] (f : Set A) : Set A :=
  HeytingModalAlgebra.diamond ⁻¹' f

/-- Membership characterization for `diamondPreimage`. -/
@[simp, grind =]
lemma mem_diamondPreimage_iff {A : Type*} [HeytingModalAlgebra A] {f : Set A} {a : A} :
    a ∈ diamondPreimage A f ↔ diamond a ∈ f := Iff.rfl

/-- For any order filter `f` in a `HeytingModalAlgebra`, `box ⁻¹' f` is an order filter. -/
def boxPreimageFilter {A : Type*} [HeytingModalAlgebra A] (f : Order.PFilter A) :
    Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := boxPreimage A (f : Set A))
      ⟨⊤, by simp [f.top_mem]⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, by
        change box (a ⊓ b) ∈ f
        rw [box_inf]
        exact f.inf_mem ha hb, inf_le_left, inf_le_right⟩)
      (fun hab ha ↦ f.mem_of_le (box_mono hab) ha)

/-- Membership characterization for `boxPreimageFilter`. -/
@[simp, grind =]
lemma mem_boxPreimageFilter_iff {A : Type*} [HeytingModalAlgebra A] {f : Order.PFilter A}
    {a : A} : a ∈ boxPreimageFilter f ↔ box a ∈ f := Iff.rfl

/-- Canonical box accessibility relation $R_\Box$ on the prime spectrum `(HeytingSpectrum A)ᵒᵈ`:
`f₁ R_Box f₂ ↔ box ⁻¹' f₁ ⊆ f₂`. -/
def canonicalBoxRel (A : Type*) [HeytingModalAlgebra A]
    (f₁ f₂ : (HeytingSpectrum A)ᵒᵈ) : Prop :=
  ∀ a : A, box a ∈ OrderDual.ofDual f₁ → a ∈ OrderDual.ofDual f₂

/-- Characterization of `canonicalBoxRel`. -/
@[simp, grind =]
lemma canonicalBoxRel_iff {A : Type*} [HeytingModalAlgebra A]
    {f₁ f₂ : (HeytingSpectrum A)ᵒᵈ} :
    canonicalBoxRel A f₁ f₂ ↔
      ∀ a : A, box a ∈ OrderDual.ofDual f₁ → a ∈ OrderDual.ofDual f₂ := Iff.rfl

/-- Canonical box relation expressed via `boxPreimageFilter`. -/
lemma canonicalBoxRel_iff_boxPreimageFilter_le {A : Type*} [HeytingModalAlgebra A]
    {f₁ f₂ : (HeytingSpectrum A)ᵒᵈ} :
    canonicalBoxRel A f₁ f₂ ↔
      boxPreimageFilter (OrderDual.ofDual f₁).toPFilter ≤ (OrderDual.ofDual f₂).toPFilter :=
  Iff.rfl

/-- Canonical diamond accessibility relation $R_\Diamond$ on `(HeytingSpectrum A)ᵒᵈ`:
`f₁ R_Diamond f₂ ↔ diamond '' f₂ ⊆ f₁` (equivalently `f₂ ⊆ diamond ⁻¹' f₁`). -/
def canonicalDiamondRel (A : Type*) [HeytingModalAlgebra A]
    (f₁ f₂ : (HeytingSpectrum A)ᵒᵈ) : Prop :=
  ∀ a : A, a ∈ OrderDual.ofDual f₂ → diamond a ∈ OrderDual.ofDual f₁

/-- Characterization of `canonicalDiamondRel`. -/
@[simp, grind =]
lemma canonicalDiamondRel_iff {A : Type*} [HeytingModalAlgebra A]
    {f₁ f₂ : (HeytingSpectrum A)ᵒᵈ} :
    canonicalDiamondRel A f₁ f₂ ↔
      ∀ a : A, a ∈ OrderDual.ofDual f₂ → diamond a ∈ OrderDual.ofDual f₁ := Iff.rfl

/-- Equivalence `diamond '' f₂ ⊆ f₁ ↔ f₂ ⊆ diamond ⁻¹' f₁`. -/
lemma canonicalDiamondRel_iff_subset_preimage {A : Type*} [HeytingModalAlgebra A]
    {f₁ f₂ : (HeytingSpectrum A)ᵒᵈ} :
    canonicalDiamondRel A f₁ f₂ ↔
      ((OrderDual.ofDual f₂ : HeytingSpectrum A) : Set A) ⊆
        diamondPreimage A ((OrderDual.ofDual f₁ : HeytingSpectrum A) : Set A) :=
  Iff.rfl

/-- Canonical single accessibility relation $R_{\bf A} = R_\Box \cap R_\Diamond$ on
`(HeytingSpectrum A)ᵒᵈ`. -/
def canonicalRel (A : Type*) [HeytingModalAlgebra A] :
    (HeytingSpectrum A)ᵒᵈ → (HeytingSpectrum A)ᵒᵈ → Prop :=
  canonicalBoxRel A ⊓ canonicalDiamondRel A

/-- `canonicalRel A` equals `canonicalBoxRel A ⊓ canonicalDiamondRel A`. -/
lemma canonicalRel_eq_inf (A : Type*) [HeytingModalAlgebra A] :
    canonicalRel A = canonicalBoxRel A ⊓ canonicalDiamondRel A := rfl

/-- Characterization of `canonicalRel A`. -/
@[simp, grind =]
lemma canonicalRel_iff {A : Type*} [HeytingModalAlgebra A]
    {f₁ f₂ : (HeytingSpectrum A)ᵒᵈ} :
    canonicalRel A f₁ f₂ ↔
      canonicalBoxRel A f₁ f₂ ∧ canonicalDiamondRel A f₁ f₂ := Iff.rfl

/-- `canonicalRel A ≤ canonicalBoxRel A`. -/
lemma canonicalRel_le_canonicalBoxRel (A : Type*) [HeytingModalAlgebra A] :
    canonicalRel A ≤ canonicalBoxRel A := fun _ _ h ↦ h.1

/-- `canonicalRel A ≤ canonicalDiamondRel A`. -/
lemma canonicalRel_le_canonicalDiamondRel (A : Type*) [HeytingModalAlgebra A] :
    canonicalRel A ≤ canonicalDiamondRel A := fun _ _ h ↦ h.2

/-! ### Relational frame conditions -/

/-- Condition `(M)`: monotonicity of `R` in its first argument (`x ≤ y → R x z → R y z`). -/
def HasMonoFirst {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  ∀ ⦃x y z : X⦄, x ≤ y → R x z → R y z

/-- Characterization of `HasMonoFirst`. -/
@[simp, grind =]
lemma hasMonoFirst_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasMonoFirst R ↔ ∀ ⦃x y z : X⦄, x ≤ y → R x z → R y z := Iff.rfl

/-- Condition `(A)`: antimonotonicity of `R` in its first argument (`y ≤ x → R x z → R y z`). -/
def HasAntiFirst {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  ∀ ⦃x y z : X⦄, y ≤ x → R x z → R y z

/-- Characterization of `HasAntiFirst`. -/
@[simp, grind =]
lemma hasAntiFirst_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasAntiFirst R ↔ ∀ ⦃x y z : X⦄, y ≤ x → R x z → R y z := Iff.rfl

/-- Condition `(OR1)`: `(· ≥ ·) ∘r R ∘r (· ≥ ·) ≤ R`. -/
def HasOR1 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≥ ·) ∘r R ∘r (· ≥ ·) ≤ R

/-- Characterization of `HasOR1`. -/
@[simp, grind =]
lemma hasOR1_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasOR1 R ↔ (· ≥ ·) ∘r R ∘r (· ≥ ·) ≤ R := Iff.rfl

/-- Condition `(OR2)`: `(· ≤ ·) ∘r R ∘r (· ≤ ·) ≤ R`. -/
def HasOR2 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≤ ·) ∘r R ∘r (· ≤ ·) ≤ R

/-- Characterization of `HasOR2`. -/
@[simp, grind =]
lemma hasOR2_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasOR2 R ↔ (· ≤ ·) ∘r R ∘r (· ≤ ·) ≤ R := Iff.rfl

/-- Palmigiano condition `(P1)`: `(· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·)`. -/
def HasP1 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·)

/-- Characterization of `HasP1`. -/
@[simp, grind =]
lemma hasP1_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasP1 R ↔ (· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·) := Iff.rfl

/-- Palmigiano condition `(P2)`: `(· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)`. -/
def HasP2 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)

/-- Characterization of `HasP2`. -/
@[simp, grind =]
lemma hasP2_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasP2 R ↔ (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·) := Iff.rfl

/-- Condition `(FS1)`: `(· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)`. -/
def HasFS1 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)

/-- Characterization of `HasFS1`. -/
@[simp, grind =]
lemma hasFS1_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasFS1 R ↔ (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·) := Iff.rfl

/-- Condition `(FS2)`: `R ∘r (· ≥ ·) ≤ (· ≥ ·) ∘r R`. -/
def HasFS2 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  R ∘r (· ≥ ·) ≤ (· ≥ ·) ∘r R

/-- Characterization of `HasFS2`. -/
@[simp, grind =]
lemma hasFS2_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasFS2 R ↔ R ∘r (· ≥ ·) ≤ (· ≥ ·) ∘r R := Iff.rfl

/-- Condition `(CJ1)`: `(· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)`. -/
def HasCJ1 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·)

/-- Characterization of `HasCJ1`. -/
@[simp, grind =]
lemma hasCJ1_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasCJ1 R ↔ (· ≤ ·) ∘r R ≤ R ∘r (· ≤ ·) := Iff.rfl

/-- Condition `(CJ2)`: `(· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·)`. -/
def HasCJ2 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·)

/-- Characterization of `HasCJ2`. -/
@[simp, grind =]
lemma hasCJ2_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasCJ2 R ↔ (· ≥ ·) ∘r R ≤ R ∘r (· ≥ ·) := Iff.rfl

/-- Condition `(W1)`: `(· ≤ ·) ∘r R ≤ R`. -/
def HasW1 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≤ ·) ∘r R ≤ R

/-- Characterization of `HasW1`. -/
@[simp, grind =]
lemma hasW1_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasW1 R ↔ (· ≤ ·) ∘r R ≤ R := Iff.rfl

/-- Condition `(W2)`: `(· ≥ ·) ∘r R ≤ R`. -/
def HasW2 {X : Type*} [LE X] (R : X → X → Prop) : Prop :=
  (· ≥ ·) ∘r R ≤ R

/-- Characterization of `HasW2`. -/
@[simp, grind =]
lemma hasW2_iff {X : Type*} [LE X] {R : X → X → Prop} :
    HasW2 R ↔ (· ≥ ·) ∘r R ≤ R := Iff.rfl

section ConditionEquivs

variable {X : Type*} [Preorder X] {R : X → X → Prop}

/-- Equivalence between `HasMonoFirst R` and `(· ≥ ·) ∘r R ≤ R`. -/
lemma hasMonoFirst_iff_geRel_comp_le : HasMonoFirst R ↔ (· ≥ ·) ∘r R ≤ R :=
  ⟨fun h _ _ ⟨_, hyx, hxz⟩ ↦ h hyx hxz, fun h _ _ _ hxy hxz ↦ h _ _ ⟨_, hxy, hxz⟩⟩

/-- Equivalence between `HasAntiFirst R` and `(· ≤ ·) ∘r R ≤ R`. -/
lemma hasAntiFirst_iff_leRel_comp_le : HasAntiFirst R ↔ (· ≤ ·) ∘r R ≤ R :=
  ⟨fun h _ _ ⟨_, hyx, hxz⟩ ↦ h hyx hxz, fun h _ _ _ hyx hxz ↦ h _ _ ⟨_, hyx, hxz⟩⟩

/-- `HasW1 R` is equivalent to `HasAntiFirst R`. -/
lemma hasW1_iff_hasAntiFirst : HasW1 R ↔ HasAntiFirst R :=
  hasAntiFirst_iff_leRel_comp_le.symm

/-- `HasW2 R` is equivalent to `HasMonoFirst R`. -/
lemma hasW2_iff_hasMonoFirst : HasW2 R ↔ HasMonoFirst R :=
  hasMonoFirst_iff_geRel_comp_le.symm

/-- `HasFS1 R` coincides with `HasP2 R`. -/
lemma hasFS1_iff_hasP2 : HasFS1 R ↔ HasP2 R := Iff.rfl

/-- `HasCJ1 R` coincides with `HasP2 R`. -/
lemma hasCJ1_iff_hasP2 : HasCJ1 R ↔ HasP2 R := Iff.rfl

/-- `HasCJ2 R` coincides with `HasP1 R`. -/
lemma hasCJ2_iff_hasP1 : HasCJ2 R ↔ HasP1 R := Iff.rfl

/-- Every relation satisfying `(M)` satisfies `(P1)`. -/
lemma HasMonoFirst.hasP1 (hM : HasMonoFirst R) : HasP1 R :=
  (hasMonoFirst_iff_geRel_comp_le.mp hM).trans (le_relComp_geRel R)

/-- Every relation satisfying `(A)` satisfies `(P2)`. -/
lemma HasAntiFirst.hasP2 (hA : HasAntiFirst R) : HasP2 R :=
  (hasAntiFirst_iff_leRel_comp_le.mp hA).trans (le_relComp_leRel R)

/-- Every relation satisfying `(OR1)` satisfies `(M)`. -/
lemma HasOR1.hasMonoFirst (h : HasOR1 R) : HasMonoFirst R :=
  hasMonoFirst_iff_geRel_comp_le.mpr
    ((relComp_mono le_rfl (le_relComp_geRel R)).trans (by simpa [Relation.comp_assoc] using h))

/-- Every relation satisfying `(OR2)` satisfies `(A)`. -/
lemma HasOR2.hasAntiFirst (h : HasOR2 R) : HasAntiFirst R :=
  hasAntiFirst_iff_leRel_comp_le.mpr
    ((relComp_mono le_rfl (le_relComp_leRel R)).trans (by simpa [Relation.comp_assoc] using h))

/-- Composition `(· ≥ ·) ∘r R` always satisfies `(M)`. -/
lemma hasMonoFirst_geRel_comp (R : X → X → Prop) : HasMonoFirst ((· ≥ ·) ∘r R) :=
  hasMonoFirst_iff_geRel_comp_le.mpr <| by
    rw [← Relation.comp_assoc, geRel_comp_geRel]

/-- Composition `(· ≥ ·) ∘r R` always satisfies `(P1)`. -/
lemma hasP1_geRel_comp (R : X → X → Prop) : HasP1 ((· ≥ ·) ∘r R) :=
  (hasMonoFirst_geRel_comp R).hasP1

/-- Composition `(· ≤ ·) ∘r R` always satisfies `(A)`. -/
lemma hasAntiFirst_leRel_comp (R : X → X → Prop) : HasAntiFirst ((· ≤ ·) ∘r R) :=
  hasAntiFirst_iff_leRel_comp_le.mpr <| by
    rw [← Relation.comp_assoc, leRel_comp_leRel]

/-- Composition `(· ≤ ·) ∘r R` always satisfies `(P2)`. -/
lemma hasP2_leRel_comp (R : X → X → Prop) : HasP2 ((· ≤ ·) ∘r R) :=
  (hasAntiFirst_leRel_comp R).hasP2

/-- If `R` satisfies `(M)`, then `R ∘r (· ≥ ·)` satisfies `(M)` and hence `(P1)`. -/
lemma HasMonoFirst.comp_geRel (hM : HasMonoFirst R) : HasMonoFirst (R ∘r (· ≥ ·)) :=
  fun _ _ _ hxy ⟨w, hxw, hwz⟩ ↦ ⟨w, hM hxy hxw, hwz⟩

/-- If `R` satisfies `(A)`, then `R ∘r (· ≤ ·)` satisfies `(A)` and hence `(P2)`. -/
lemma HasAntiFirst.comp_leRel (hA : HasAntiFirst R) : HasAntiFirst (R ∘r (· ≤ ·)) :=
  fun _ _ _ hyx ⟨w, hxw, hwz⟩ ↦ ⟨w, hA hyx hxw, hwz⟩

end ConditionEquivs

/-! ### Subforest modal operators and complex algebras -/

section ComplexOperators

variable {X : Type*} [Preorder X]

/-- Relational necessity operator $\beta_R(a) = \{y \in X \mid \forall z, R\, y\, z \to z \in a\}$
on `LowerSet X`, closed under `LowerSet` whenever `R` satisfies `(P1)`. -/
def lowerBoxOp (RBox : X → X → Prop) (hP1 : HasP1 RBox) (a : LowerSet X) : LowerSet X where
  carrier := {y : X | ∀ z : X, RBox y z → z ∈ a}
  lower' := fun x y hyx hx z hyz ↦ by
    obtain ⟨w, hxw, hwz⟩ := hP1 x z ⟨y, hyx, hyz⟩
    exact a.lower hwz (hx w hxw)

/-- Definitional unfolding of `lowerBoxOp`. -/
lemma lowerBoxOp_def (RBox : X → X → Prop) (hP1 : HasP1 RBox) (a : LowerSet X) :
    lowerBoxOp RBox hP1 a =
      ⟨{y : X | ∀ z : X, RBox y z → z ∈ a}, fun x y hyx hx z hyz ↦ by
        obtain ⟨w, hxw, hwz⟩ := hP1 x z ⟨y, hyx, hyz⟩
        exact a.lower hwz (hx w hxw)⟩ := rfl

/-- Membership characterization for `lowerBoxOp`. -/
@[simp, grind =]
lemma mem_lowerBoxOp_iff {RBox : X → X → Prop} {hP1 : HasP1 RBox} {a : LowerSet X} {y : X} :
    y ∈ lowerBoxOp RBox hP1 a ↔ ∀ z : X, RBox y z → z ∈ a := Iff.rfl

/-- Relational possibility operator $\delta_R(a) = \{y \in X \mid \exists z \in a, R\, y\, z\}$
on `LowerSet X`, closed under `LowerSet` whenever `R` satisfies `(P2)`. -/
def lowerDiamondOp (RDiamond : X → X → Prop) (hP2 : HasP2 RDiamond) (a : LowerSet X) :
    LowerSet X where
  carrier := {y : X | ∃ z ∈ a, RDiamond y z}
  lower' := fun x y hyx ⟨z, hz, hxz⟩ ↦ by
    obtain ⟨w, hyw, hwz⟩ := hP2 y z ⟨x, hyx, hxz⟩
    exact ⟨w, a.lower hwz hz, hyw⟩

/-- Definitional unfolding of `lowerDiamondOp`. -/
lemma lowerDiamondOp_def (RDiamond : X → X → Prop) (hP2 : HasP2 RDiamond) (a : LowerSet X) :
    lowerDiamondOp RDiamond hP2 a =
      ⟨{y : X | ∃ z ∈ a, RDiamond y z}, fun x y hyx ⟨z, hz, hxz⟩ ↦ by
        obtain ⟨w, hyw, hwz⟩ := hP2 y z ⟨x, hyx, hxz⟩
        exact ⟨w, a.lower hwz hz, hyw⟩⟩ := rfl

/-- Membership characterization for `lowerDiamondOp`. -/
@[simp, grind =]
lemma mem_lowerDiamondOp_iff {RDiamond : X → X → Prop} {hP2 : HasP2 RDiamond} {a : LowerSet X}
    {y : X} : y ∈ lowerDiamondOp RDiamond hP2 a ↔ ∃ z ∈ a, RDiamond y z := Iff.rfl

/-- `lowerBoxOp` fixes `⊤`. -/
@[simp]
lemma lowerBoxOp_top (RBox : X → X → Prop) (hP1 : HasP1 RBox) :
    lowerBoxOp RBox hP1 ⊤ = ⊤ := by
  ext y
  exact ⟨fun _ ↦ LowerSet.mem_top, fun _ _ _ ↦ LowerSet.mem_top⟩

/-- `lowerBoxOp` distributes over meets. -/
@[simp]
lemma lowerBoxOp_inf (RBox : X → X → Prop) (hP1 : HasP1 RBox) (a b : LowerSet X) :
    lowerBoxOp RBox hP1 (a ⊓ b) = lowerBoxOp RBox hP1 a ⊓ lowerBoxOp RBox hP1 b := by
  ext y
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨h₁, h₂⟩ z hz ↦ ⟨h₁ z hz, h₂ z hz⟩⟩

/-- `lowerDiamondOp` fixes `⊥`. -/
@[simp]
lemma lowerDiamondOp_bot (RDiamond : X → X → Prop) (hP2 : HasP2 RDiamond) :
    lowerDiamondOp RDiamond hP2 ⊥ = ⊥ := by
  ext y
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, False.elim⟩

/-- `lowerDiamondOp` distributes over joins. -/
@[simp]
lemma lowerDiamondOp_sup (RDiamond : X → X → Prop) (hP2 : HasP2 RDiamond) (a b : LowerSet X) :
    lowerDiamondOp RDiamond hP2 (a ⊔ b) =
      lowerDiamondOp RDiamond hP2 a ⊔ lowerDiamondOp RDiamond hP2 b := by
  ext y
  exact ⟨fun ⟨z, hz, hyz⟩ ↦ hz.elim (fun hza ↦ Or.inl ⟨z, hza, hyz⟩)
      (fun hzb ↦ Or.inr ⟨z, hzb, hyz⟩),
    fun h ↦ h.elim (fun ⟨z, hza, hyz⟩ ↦ ⟨z, Or.inl hza, hyz⟩)
      (fun ⟨z, hzb, hyz⟩ ↦ ⟨z, Or.inr hzb, hyz⟩)⟩

/-- Equal relations induce identical `lowerBoxOp` maps. -/
lemma lowerBoxOp_eq_of_eq {R₁ R₂ : X → X → Prop} (h₁ : HasP1 R₁) (h₂ : HasP1 R₂) (heq : R₁ = R₂) :
    lowerBoxOp R₁ h₁ = lowerBoxOp R₂ h₂ := by
  subst heq; rfl

/-- Equal relations induce identical `lowerDiamondOp` maps. -/
lemma lowerDiamondOp_eq_of_eq {R₁ R₂ : X → X → Prop} (h₁ : HasP2 R₁) (h₂ : HasP2 R₂)
    (heq : R₁ = R₂) : lowerDiamondOp R₁ h₁ = lowerDiamondOp R₂ h₂ := by
  subst heq; rfl

end ComplexOperators

/-- Complex `HeytingModalAlgebra` structure on `LowerSet X` induced by two relations `RBox` and
`RDiamond` satisfying `(P1)` and `(P2)`. -/
@[instance_reducible]
def complexHeytingModalAlgebra {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (hP1 : HasP1 RBox) (hP2 : HasP2 RDiamond) :
    HeytingModalAlgebra (LowerSet X) where
  box := lowerBoxOp RBox hP1
  diamond := lowerDiamondOp RDiamond hP2
  box_top := lowerBoxOp_top RBox hP1
  box_inf := lowerBoxOp_inf RBox hP1
  diamond_bot := lowerDiamondOp_bot RDiamond hP2
  diamond_sup := lowerDiamondOp_sup RDiamond hP2

private lemma heytingModalAlgebra_mk_eq {A : Type*} (h : HeytingAlgebra A)
    {b₁ b₂ d₁ d₂ : A → A} (hb : b₁ = b₂) (hd : d₁ = d₂)
    (bt₁ bt₂ bi₁ bi₂ db₁ db₂ ds₁ ds₂) :
    HeytingModalAlgebra.mk (toHeytingAlgebra := h) b₁ d₁ bt₁ bi₁ db₁ ds₁ =
      HeytingModalAlgebra.mk (toHeytingAlgebra := h) b₂ d₂ bt₂ bi₂ db₂ ds₂ := by
  subst hb; subst hd; rfl

/-- Extensionality for `complexHeytingModalAlgebra` structures on the same `LowerSet X`. -/
lemma complexHeytingModalAlgebra_eq_of_eq {X : Type*} [PartialOrder X]
    {RBox₁ RBox₂ RDiamond₁ RDiamond₂ : X → X → Prop}
    (h11 : HasP1 RBox₁) (h12 : HasP2 RDiamond₁)
    (h21 : HasP1 RBox₂) (h22 : HasP2 RDiamond₂)
    (hbox : lowerBoxOp RBox₁ h11 = lowerBoxOp RBox₂ h21)
    (hdia : lowerDiamondOp RDiamond₁ h12 = lowerDiamondOp RDiamond₂ h22) :
    complexHeytingModalAlgebra h11 h12 = complexHeytingModalAlgebra h21 h22 :=
  heytingModalAlgebra_mk_eq inferInstance hbox hdia _ _ _ _ _ _ _ _

/-! ### Frame classes and isomorphisms -/

section FrameClasses

/-- A two-relation forest frame `(X, ≤, RBox, RDiamond)`: `X` is a forest poset, `RBox` satisfies
`(M)`, and `RDiamond` satisfies `(A)`. Finiteness is supplied via `[Finite X]` when needed. -/
def IsForestFrame (X : Type*) [PartialOrder X] (RBox RDiamond : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasMonoFirst RBox ∧ HasAntiFirst RDiamond

/-- Characterization of `IsForestFrame`. -/
@[simp, grind =]
lemma isForestFrame_iff {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop} :
    IsForestFrame X RBox RDiamond ↔
      Order.IsForestPoset X ∧ HasMonoFirst RBox ∧ HasAntiFirst RDiamond := Iff.rfl

/-- An Orłowska–Rewitzky frame on a forest poset (`OR1` and `OR2`). -/
def IsORFrame (X : Type*) [PartialOrder X] (RBox RDiamond : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasOR1 RBox ∧ HasOR2 RDiamond

/-- Characterization of `IsORFrame`. -/
@[simp, grind =]
lemma isORFrame_iff {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop} :
    IsORFrame X RBox RDiamond ↔ Order.IsForestPoset X ∧ HasOR1 RBox ∧ HasOR2 RDiamond :=
  Iff.rfl

/-- A Palmigiano frame (`P-frame`) on a forest poset (`P1` and `P2`). -/
def IsPalmigianoFrame (X : Type*) [PartialOrder X] (RBox RDiamond : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasP1 RBox ∧ HasP2 RDiamond

/-- Characterization of `IsPalmigianoFrame`. -/
@[simp, grind =]
lemma isPalmigianoFrame_iff {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop} :
    IsPalmigianoFrame X RBox RDiamond ↔ Order.IsForestPoset X ∧ HasP1 RBox ∧ HasP2 RDiamond :=
  Iff.rfl

/-- A single-relation basic frame `(X, ≤, R)`: `X` is a forest poset and `R = RBox ∩ RDiamond`
for some relations `RBox` satisfying `(M)` and `RDiamond` satisfying `(A)`. -/
def IsBasicFrame (X : Type*) [PartialOrder X] (R : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧
    ∃ RBox RDiamond : X → X → Prop,
      HasMonoFirst RBox ∧ HasAntiFirst RDiamond ∧ R = (RBox ⊓ RDiamond)

/-- Characterization of `IsBasicFrame`. -/
@[simp, grind =]
lemma isBasicFrame_iff {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsBasicFrame X R ↔
      Order.IsForestPoset X ∧
        ∃ RBox RDiamond : X → X → Prop,
          HasMonoFirst RBox ∧ HasAntiFirst RDiamond ∧ R = (RBox ⊓ RDiamond) := Iff.rfl

/-- An FS-forest frame `(X, ≤, R)` satisfying `(FS1)` and `(FS2)`. -/
def IsFSForestFrame (X : Type*) [PartialOrder X] (R : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasFS1 R ∧ HasFS2 R

/-- Characterization of `IsFSForestFrame`. -/
@[simp, grind =]
lemma isFSForestFrame_iff {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsFSForestFrame X R ↔ Order.IsForestPoset X ∧ HasFS1 R ∧ HasFS2 R := Iff.rfl

/-- A CJ-forest frame `(X, ≤, R)` satisfying `(CJ1)` and `(CJ2)`. -/
def IsCJForestFrame (X : Type*) [PartialOrder X] (R : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasCJ1 R ∧ HasCJ2 R

/-- Characterization of `IsCJForestFrame`. -/
@[simp, grind =]
lemma isCJForestFrame_iff {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsCJForestFrame X R ↔ Order.IsForestPoset X ∧ HasCJ1 R ∧ HasCJ2 R := Iff.rfl

/-- An FSD-forest frame `(X, ≤, R)` satisfying `(FS1)`, `(FS2)`, and `(CJ2)`. -/
def IsFSDForestFrame (X : Type*) [PartialOrder X] (R : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasFS1 R ∧ HasFS2 R ∧ HasCJ2 R

/-- Characterization of `IsFSDForestFrame`. -/
@[simp, grind =]
lemma isFSDForestFrame_iff {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsFSDForestFrame X R ↔ Order.IsForestPoset X ∧ HasFS1 R ∧ HasFS2 R ∧ HasCJ2 R :=
  Iff.rfl

/-- A W-forest frame `(X, ≤, R)` satisfying `(W1)` and `(W2)`. -/
def IsWForestFrame (X : Type*) [PartialOrder X] (R : X → X → Prop) : Prop :=
  Order.IsForestPoset X ∧ HasW1 R ∧ HasW2 R

/-- Characterization of `IsWForestFrame`. -/
@[simp, grind =]
lemma isWForestFrame_iff {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsWForestFrame X R ↔ Order.IsForestPoset X ∧ HasW1 R ∧ HasW2 R := Iff.rfl

end FrameClasses

/-- Isomorphism of two-relation ordered frames `(X, R₁Box, R₁Diamond) ≅ (Y, R₂Box, R₂Diamond)`. -/
structure TwoRelFrameIso {X Y : Type*} [Preorder X] [Preorder Y]
    (R₁Box R₁Diamond : X → X → Prop) (R₂Box R₂Diamond : Y → Y → Prop) extends X ≃o Y where
  /-- Preservation and reflection of the box relation. -/
  map_boxRel_iff' : ∀ x₁ x₂ : X, R₂Box (toFun x₁) (toFun x₂) ↔ R₁Box x₁ x₂
  /-- Preservation and reflection of the diamond relation. -/
  map_diamondRel_iff' : ∀ x₁ x₂ : X, R₂Diamond (toFun x₁) (toFun x₂) ↔ R₁Diamond x₁ x₂

namespace TwoRelFrameIso

variable {X Y : Type*} [Preorder X] [Preorder Y]
  {R₁Box R₁Diamond : X → X → Prop} {R₂Box R₂Diamond : Y → Y → Prop}

/-- `EquivLike` instance for `TwoRelFrameIso`. -/
instance instEquivLike :
    EquivLike (TwoRelFrameIso R₁Box R₁Diamond R₂Box R₂Diamond) X Y where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `TwoRelFrameIso`. -/
instance instOrderIsoClass :
    OrderIsoClass (TwoRelFrameIso R₁Box R₁Diamond R₂Box R₂Diamond) X Y where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Two `TwoRelFrameIso`s are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : TwoRelFrameIso R₁Box R₁Diamond R₂Box R₂Diamond} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Preservation and reflection of `RBox`. -/
lemma map_boxRel_iff (e : TwoRelFrameIso R₁Box R₁Diamond R₂Box R₂Diamond) {x₁ x₂ : X} :
    R₂Box (e x₁) (e x₂) ↔ R₁Box x₁ x₂ := e.map_boxRel_iff' x₁ x₂

/-- Preservation and reflection of `RDiamond`. -/
lemma map_diamondRel_iff (e : TwoRelFrameIso R₁Box R₁Diamond R₂Box R₂Diamond) {x₁ x₂ : X} :
    R₂Diamond (e x₁) (e x₂) ↔ R₁Diamond x₁ x₂ := e.map_diamondRel_iff' x₁ x₂

end TwoRelFrameIso

/-- Isomorphism of single-relation ordered frames `(X, R₁) ≅ (Y, R₂)`. -/
structure RelFrameIso {X Y : Type*} [Preorder X] [Preorder Y]
    (R₁ : X → X → Prop) (R₂ : Y → Y → Prop) extends X ≃o Y where
  /-- Preservation and reflection of the accessibility relation. -/
  map_acc_iff' : ∀ x₁ x₂ : X, R₂ (toFun x₁) (toFun x₂) ↔ R₁ x₁ x₂

namespace RelFrameIso

variable {X Y : Type*} [Preorder X] [Preorder Y] {R₁ : X → X → Prop} {R₂ : Y → Y → Prop}

/-- `EquivLike` instance for `RelFrameIso`. -/
instance instEquivLike : EquivLike (RelFrameIso R₁ R₂) X Y where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact RelIso.ext (congrFun h₁)

/-- `OrderIsoClass` instance for `RelFrameIso`. -/
instance instOrderIsoClass : OrderIsoClass (RelFrameIso R₁ R₂) X Y where
  map_le_map_iff e _ _ := e.map_rel_iff'

/-- Two `RelFrameIso`s are equal if they agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : RelFrameIso R₁ R₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Preservation and reflection of `R`. -/
lemma map_acc_iff (e : RelFrameIso R₁ R₂) {x₁ x₂ : X} :
    R₂ (e x₁) (e x₂) ↔ R₁ x₁ x₂ := e.map_acc_iff' x₁ x₂

end RelFrameIso

/-! ### Boolean elements and $\mathbb{WGAO}$ -/

/-- Set of Boolean elements $B({\bf A}) = \{x \in A \mid x \sqcup x^{\mathrm{c}} = \top\}$
of a Heyting algebra `A`. -/
def booleanElements (A : Type*) [HeytingAlgebra A] : Set A :=
  {x : A | x ⊔ xᶜ = ⊤}

/-- Membership characterization for `booleanElements`. -/
@[simp, grind =]
lemma mem_booleanElements_iff {A : Type*} [HeytingAlgebra A] {x : A} :
    x ∈ booleanElements A ↔ x ⊔ xᶜ = ⊤ := Iff.rfl

/-- An element `x` belongs to `booleanElements A` if and only if `IsCompl x xᶜ`. -/
lemma mem_booleanElements_iff_isCompl {A : Type*} [HeytingAlgebra A] {x : A} :
    x ∈ booleanElements A ↔ IsCompl x xᶜ :=
  ⟨fun h ↦ ⟨disjoint_compl_right, codisjoint_iff.mpr h⟩, fun h ↦ h.codisjoint.eq_top⟩

/-- A `HeytingModalAlgebra` belongs to the W-extension (`IsWModal`, defining $\mathbb{WGAO}$ on
Gödel algebras) if it satisfies Dunn's axioms and both modal operators land in Boolean elements:
`(BB) box a ⊔ (box a)ᶜ = ⊤` and `(DB) diamond a ⊔ (diamond a)ᶜ = ⊤`. -/
class IsWModal (A : Type*) [HeytingModalAlgebra A] : Prop extends IsDunn A where
  /-- Necessity always yields a Boolean element: `box a ⊔ (box a)ᶜ = ⊤`. -/
  box_boolean (a : A) : box a ⊔ (box a)ᶜ = ⊤
  /-- Possibility always yields a Boolean element: `diamond a ⊔ (diamond a)ᶜ = ⊤`. -/
  diamond_boolean (a : A) : diamond a ⊔ (diamond a)ᶜ = ⊤

/-- Equational characterization of `IsWModal`. -/
@[simp, grind =]
theorem isWModal_iff {A : Type*} [HeytingModalAlgebra A] :
    IsWModal A ↔ IsDunn A ∧ (∀ a : A, box a ⊔ (box a)ᶜ = ⊤) ∧
      (∀ a : A, diamond a ⊔ (diamond a)ᶜ = ⊤) :=
  ⟨fun h ↦ ⟨h.toIsDunn, h.box_boolean, h.diamond_boolean⟩,
    fun ⟨_, hb, hdb⟩ ↦ ⟨hb, hdb⟩⟩

end Papers.arxiv_2110_02528
