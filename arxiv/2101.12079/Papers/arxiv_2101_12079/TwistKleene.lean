module

/- Source paper attribution (adapted work):
Title: Sheffer operation in relational systems
Authors: Ivan Chajda, Helmut Länger
Source: arXiv:2101.12079 (v1), https://arxiv.org/abs/2101.12079
Copyright: Copyright (c) 2021 Ivan Chajda, Helmut Länger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Order.RelIso.Basic
public import Papers.arxiv_2101_12079.Properties

/-!
# Homomorphisms and Twist-Products of Relational Systems and Sheffer Groupoids

This module formalizes the first half of Section 5 (Homomorphisms and Twist-Products, lines
409–568) of Ivan Chajda and Helmut Länger, *Sheffer operation in relational systems*
(`arXiv:2101.12079v1`; Kleene relational systems and `P_a(A)` from lines 570–624 are formalized in
`Papers/arxiv_2101_12079/KleeneSystems.lean`):

1. **Homomorphisms and embeddings of relational systems and Sheffer groupoids**:
   - Canonical Mathlib relation homomorphisms (`RelHom`, `R →r S`) and embeddings
     (`RelEmbedding`, `R ↪r S`), together with `IsStrongRelHom`, `IsStrongRelHom.toRelHom`,
     `RelEmbedding.isStrongRelHom`, `IsRelInvHom`, and `IsRelInvHom.toRelHom`.
   - `IsShefferHom`, bridges `IsShefferHom.toLanguageHom` and `languageHom_isShefferHom` with
     `FirstOrder.Language.Hom` (`A →[shefferLanguage] B`), and `shefferHom_isRelInvHom` /
     `shefferHom_relHom` / `languageHom_isRelInvHom` (`Theorem \ref{th7}`).
   - `boundedCanonicalStroke`, `boundedCanonicalStroke_isAssigned`, and
     `strongRelInvHom_to_shefferHom_of_bounded` (Section 5 Lemma, lines 444–465).
   - `kerShefferCongruence` (`shefferLanguage.Congruence A`), `quotientStrokeOfKerCongr`,
     `exists_assigned_shefferHom_of_surjective_ker`, and
     `exists_assigned_shefferHom_of_kerCongruence` (Section 5 Theorem, lines 469–493), plus the
     joint non-vacuity witness `prodBoolPreorderRelSystem` on `Bool × Bool`.
2. **Twist-products of relational systems and induced Sheffer operations**:
   - `twistRel`, `twistInv`, `twistRel_upperCone`, `twistRel_lowerCone`, `twistProduct`
     (`Theorem \ref{th5}(i)`, adding the missing `∀ x : A, R x x` reflexivity hypothesis; partial
     results without reflexivity are in `Papers/arxiv_2101_12079/Errata.lean`), and `twistEmbedding`
     (`Theorem \ref{th5}(ii)`, `R ↪r twistRel R`).
   - `twistStroke` ($(x, y) \mid_B (z, v) := (y' \mid_A v', (x \mid_A z)')$),
     `twistStroke_isAssigned`, and `twistStroke_shefferGroupoid` (Section 5 Theorem, lines 541–568).

## Main declarations

- `IsStrongRelHom`, `IsStrongRelHom.toRelHom`, `RelEmbedding.isStrongRelHom`, `IsRelInvHom`,
  `IsRelInvHom.toRelHom`, `IsShefferHom`, `IsShefferHom.toLanguageHom`,
  `languageHom_isShefferHom`, `shefferHom_isRelInvHom`, `shefferHom_relHom`,
  `languageHom_isRelInvHom`: relational, first-order, and Sheffer homomorphisms (``).
- `boundedCanonicalStroke`, `boundedCanonicalStroke_isAssigned`,
  `strongRelInvHom_to_shefferHom_of_bounded`, `kerShefferCongruence`, `quotientStrokeOfKerCongr`,
  `exists_assigned_shefferHom_of_surjective_ker`, `exists_assigned_shefferHom_of_kerCongruence`,
  `prodBoolPreorderRelSystem`: partial converses and joint witness for bounded and
  kernel-congruent strong homomorphisms.
- `twistRel`, `twistInv`, `twistRel_upperCone`, `twistRel_lowerCone`, `twistProduct`,
  `twistEmbedding`, `twistStroke`, `twistStroke_isAssigned`, `twistStroke_shefferGroupoid`:
  twist-product directed relational systems with involution (``) and induced twist
  Sheffer operations.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 5, Relational homomorphism definitions (lines 413–424): `RelHom`, `IsStrongRelHom`,
  `IsRelInvHom`, `RelEmbedding`.
- Section 5, Theorem `` (lines 426–440): `IsShefferHom`, `IsShefferHom.toLanguageHom`,
  `shefferHom_isRelInvHom`, `shefferHom_relHom`, `languageHom_isRelInvHom`.
- Section 5, Lemma (lines 444–465): `boundedCanonicalStroke`, `boundedCanonicalStroke_isAssigned`,
  `strongRelInvHom_to_shefferHom_of_bounded`.
- Section 5, Theorem (lines 469–493): `kerShefferCongruence`, `quotientStrokeOfKerCongr`,
  `exists_assigned_shefferHom_of_surjective_ker`, `exists_assigned_shefferHom_of_kerCongruence`.
- Section 5, Twist-product & Theorem `` (lines 502–535): `twistRel`, `twistInv`,
  `twistRel_upperCone`, `twistRel_lowerCone`, `twistProduct`, `twistEmbedding`.
- Section 5, Theorem (lines 541–568): `twistStroke`, `twistStroke_isAssigned`,
  `twistStroke_shefferGroupoid`.

## Formalization Notes

- `Theorem \ref{th5}` (lines 513–519) omits `Reflexive R` (`∀ x : A, R x x`) in its hypotheses,
  although its proof uses `(a, a), (b, b) ∈ R` to conclude reflexivity of `S` and strong
  preservation of `x ↦ (x, a)`. Here `twistProduct` includes `∀ x : A, R x x` (while the
  reflexivity-free parts are recorded in `Papers/arxiv_2101_12079/Errata.lean` along with
  counterexamples on `(Fin 3, ≠)` and `(ℤ, <)`).
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

section RelationalHomomorphisms

open FirstOrder FirstOrder.Language

attribute [local instance] shefferGroupoid_instStructure

/-- A mapping `f : A → B` is a **strong homomorphism** from `(A, R)` to `(B, S)` if
$R\, x\, y \iff S\, (f\, x)\, (f\, y)$ for all $x, y \in A$. -/
def IsStrongRelHom {A B : Type*} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) : Prop :=
  ∀ x y : A, R x y ↔ S (f x) (f y)

/-- Definitional unfolding of `IsStrongRelHom`. -/
theorem isStrongRelHom_def {A B : Type*} (R : A → A → Prop) (S : B → B → Prop) (f : A → B) :
    IsStrongRelHom R S f = ∀ x y : A, R x y ↔ S (f x) (f y) := rfl

/-- Characterization of `IsStrongRelHom`. -/
@[simp, grind =]
lemma isStrongRelHom_iff {A B : Type*} {R : A → A → Prop} {S : B → B → Prop} {f : A → B} :
    IsStrongRelHom R S f ↔ ∀ x y : A, R x y ↔ S (f x) (f y) := Iff.rfl

/-- Every strong relational homomorphism induces a Mathlib `RelHom` (`R →r S`). -/
def IsStrongRelHom.toRelHom {A B : Type*} {R : A → A → Prop} {S : B → B → Prop} {f : A → B}
    (hf : IsStrongRelHom R S f) : R →r S where
  toFun := f
  map_rel' h := (hf _ _).mp h

/-- Evaluation of `IsStrongRelHom.toRelHom` on an element `x : A`. -/
@[simp]
lemma IsStrongRelHom.toRelHom_apply {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    {f : A → B} (hf : IsStrongRelHom R S f) (x : A) :
    hf.toRelHom x = f x := rfl

/-- Every Mathlib `RelEmbedding` (`R ↪r S`) is a strong relational homomorphism. -/
theorem RelEmbedding.isStrongRelHom {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (e : R ↪r S) : IsStrongRelHom R S e :=
  fun _ _ ↦ e.map_rel_iff'.symm

/-- A mapping `f : A → B` is a **homomorphism** from `(A, R, invA)` to `(B, S, invB)` if it is
a relational homomorphism preserving the unary operation. -/
def IsRelInvHom {A B : Type*} (R : A → A → Prop) (invA : A → A)
    (S : B → B → Prop) (invB : B → B) (f : A → B) : Prop :=
  (∀ ⦃x y : A⦄, R x y → S (f x) (f y)) ∧ ∀ x : A, f (invA x) = invB (f x)

/-- Definitional unfolding of `IsRelInvHom`. -/
theorem isRelInvHom_def {A B : Type*} (R : A → A → Prop) (invA : A → A)
    (S : B → B → Prop) (invB : B → B) (f : A → B) :
    IsRelInvHom R invA S invB f =
      ((∀ ⦃x y : A⦄, R x y → S (f x) (f y)) ∧ ∀ x : A, f (invA x) = invB (f x)) := rfl

/-- Characterization of `IsRelInvHom`. -/
@[simp, grind =]
lemma isRelInvHom_iff {A B : Type*} {R : A → A → Prop} {invA : A → A}
    {S : B → B → Prop} {invB : B → B} {f : A → B} :
    IsRelInvHom R invA S invB f ↔
      (∀ ⦃x y : A⦄, R x y → S (f x) (f y)) ∧ ∀ x : A, f (invA x) = invB (f x) := Iff.rfl

/-- Forgetful projection from a relational-involution homomorphism to a Mathlib `RelHom`
(`R →r S`). -/
def IsRelInvHom.toRelHom {A B : Type*} {R : A → A → Prop} {invA : A → A}
    {S : B → B → Prop} {invB : B → B} {f : A → B}
    (hf : IsRelInvHom R invA S invB f) : R →r S where
  toFun := f
  map_rel' h := hf.1 h

/-- Evaluation of `IsRelInvHom.toRelHom` on an element `x : A`. -/
@[simp]
lemma IsRelInvHom.toRelHom_apply {A B : Type*} {R : A → A → Prop} {invA : A → A}
    {S : B → B → Prop} {invB : B → B} {f : A → B}
    (hf : IsRelInvHom R invA S invB f) (x : A) :
    hf.toRelHom x = f x := rfl

/-- A mapping `f : A → B` is a **Sheffer homomorphism** between operations `opA` and `opB`
if `f (opA x y) = opB (f x) (f y)` for all `x, y : A`. -/
def IsShefferHom {A B : Type*} (opA : A → A → A) (opB : B → B → B) (f : A → B) : Prop :=
  ∀ x y : A, f (opA x y) = opB (f x) (f y)

/-- Definitional unfolding of `IsShefferHom`. -/
theorem isShefferHom_def {A B : Type*} (opA : A → A → A) (opB : B → B → B) (f : A → B) :
    IsShefferHom opA opB f = ∀ x y : A, f (opA x y) = opB (f x) (f y) := rfl

/-- Characterization of `IsShefferHom`. -/
@[simp, grind =]
lemma isShefferHom_iff {A B : Type*} {opA : A → A → A} {opB : B → B → B} {f : A → B} :
    IsShefferHom opA opB f ↔ ∀ x y : A, f (opA x y) = opB (f x) (f y) := Iff.rfl

/-- Every Sheffer homomorphism `f : A → B` between `ShefferGroupoid`s induces a first-order
language homomorphism `A →[shefferLanguage] B` with respect to `shefferGroupoid_instStructure`. -/
def IsShefferHom.toLanguageHom {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    {f : A → B} (hf : IsShefferHom ShefferGroupoid.stroke ShefferGroupoid.stroke f) :
    A →[shefferLanguage] B where
  toFun := f
  map_fun' {n} op x := match n, op with
    | _, .stroke => hf (x 0) (x 1)
  map_rel' r _ _ := Empty.elim r

/-- Evaluation of `IsShefferHom.toLanguageHom` on `x : A`. -/
@[simp]
lemma IsShefferHom.toLanguageHom_apply {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    {f : A → B} (hf : IsShefferHom ShefferGroupoid.stroke ShefferGroupoid.stroke f) (x : A) :
    hf.toLanguageHom x = f x := rfl

/-- Every `shefferLanguage`-homomorphism between `ShefferGroupoid`s is a Sheffer homomorphism. -/
theorem languageHom_isShefferHom {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    (φ : A →[shefferLanguage] B) :
    IsShefferHom ShefferGroupoid.stroke ShefferGroupoid.stroke φ := by
  intro x y
  have h := φ.map_fun shefferOp ![x, y]
  simpa only [funMap_shefferOp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply] using h

/-- Every homomorphism `f : A → B` of Sheffer groupoids is a homomorphism between their induced
directed relational systems with involution (`Theorem \ref{th7}`). -/
theorem shefferHom_isRelInvHom {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    (f : A → B) (hf : IsShefferHom ShefferGroupoid.stroke ShefferGroupoid.stroke f) :
    IsRelInvHom (inducedRelSystem A).rel (inducedRelSystem A).inv
      (inducedRelSystem B).rel (inducedRelSystem B).inv f := by
  have hinv : ∀ x : A, f (invOfSheffer x) = invOfSheffer (f x) := fun x ↦ hf x x
  refine ⟨fun x y hxy ↦ ?_, hinv⟩
  rw [inducedRelSystem_rel, relOfSheffer_iff] at hxy ⊢
  calc ShefferGroupoid.stroke (invOfSheffer (f x)) (invOfSheffer (f y))
      = ShefferGroupoid.stroke (f (invOfSheffer x)) (f (invOfSheffer y)) := by
        rw [hinv x, hinv y]
    _ = f (ShefferGroupoid.stroke (invOfSheffer x) (invOfSheffer y)) := (hf _ _).symm
    _ = f y := congrArg f hxy

/-- Every Sheffer homomorphism induces a Mathlib `RelHom` between the induced relational
systems. -/
def shefferHom_relHom {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    (f : A → B) (hf : IsShefferHom ShefferGroupoid.stroke ShefferGroupoid.stroke f) :
    (inducedRelSystem A).rel →r (inducedRelSystem B).rel :=
  (shefferHom_isRelInvHom f hf).toRelHom

/-- Every `shefferLanguage`-homomorphism between `ShefferGroupoid`s is a homomorphism between their
induced directed relational systems with involution. -/
theorem languageHom_isRelInvHom {A B : Type*} [ShefferGroupoid A] [ShefferGroupoid B]
    (φ : A →[shefferLanguage] B) :
    IsRelInvHom (inducedRelSystem A).rel (inducedRelSystem A).inv
      (inducedRelSystem B).rel (inducedRelSystem B).inv φ :=
  shefferHom_isRelInvHom φ (languageHom_isShefferHom φ)

/-- Canonical Sheffer operation assigned to a bounded relational system with involution `S`
with top element `top`: `x | y = y'` if `(x', y') ∈ R` and `x | y = top` otherwise. -/
noncomputable def boundedCanonicalStroke {A : Type*} (S : DirectedRelSystemWithInv A)
    (top : A) (x y : A) : A := by
  classical
  exact if S.rel (S.inv x) (S.inv y) then S.inv y else top

/-- Definitional unfolding of `boundedCanonicalStroke`. -/
theorem boundedCanonicalStroke_def {A : Type*} (S : DirectedRelSystemWithInv A)
    (top : A) (x y : A) :
    boundedCanonicalStroke S top x y =
      @ite A (S.rel (S.inv x) (S.inv y)) (Classical.propDecidable _) (S.inv y) top := rfl

/-- When `(S, bot, top)` is bounded, `boundedCanonicalStroke S top` is assigned to `S` (and
equips `A` with a `ShefferGroupoid` via `IsAssignedShefferOp.toShefferGroupoid`). -/
theorem boundedCanonicalStroke_isAssigned {A : Type*} (S : DirectedRelSystemWithInv A)
    {bot top : A} (hbnd : IsBoundedRelSystem S bot top) :
    IsAssignedShefferOp S (boundedCanonicalStroke S top) := by
  classical
  intro x y
  dsimp [boundedCanonicalStroke]
  split_ifs with h
  · exact ⟨fun _ ↦ rfl, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun h' ↦ (h h').elim, fun _ ↦ ⟨hbnd.2 (S.inv x), hbnd.2 (S.inv y)⟩⟩

/-- For bounded relational systems with involution `(A, R, ', 0_A, 1_A)` and
`(B, S, *, 0_B, 1_B)`, if `f` is a strong homomorphism satisfying `f (x') = (f x)*` and
`f 1_A = 1_B`, then the canonical bounded operations on `A` and `B` are assigned Sheffer
operations (yielding assigned `ShefferGroupoid`s via `IsAssignedShefferOp.toShefferGroupoid`) and
`f` is a Sheffer homomorphism between them. -/
theorem strongRelInvHom_to_shefferHom_of_bounded {A B : Type*}
    (SA : DirectedRelSystemWithInv A) {botA topA : A} (hA : IsBoundedRelSystem SA botA topA)
    (SB : DirectedRelSystemWithInv B) {botB topB : B} (hB : IsBoundedRelSystem SB botB topB)
    (f : A → B) (hstrong : IsStrongRelHom SA.rel SB.rel f)
    (hinv : ∀ x : A, f (SA.inv x) = SB.inv (f x)) (htop : f topA = topB) :
    IsAssignedShefferOp SA (boundedCanonicalStroke SA topA) ∧
    IsAssignedShefferOp SB (boundedCanonicalStroke SB topB) ∧
    IsShefferHom (boundedCanonicalStroke SA topA) (boundedCanonicalStroke SB topB) f := by
  classical
  refine ⟨boundedCanonicalStroke_isAssigned SA hA, boundedCanonicalStroke_isAssigned SB hB,
    fun x y ↦ ?_⟩
  dsimp [boundedCanonicalStroke]
  have hequiv : SA.rel (SA.inv x) (SA.inv y) ↔ SB.rel (SB.inv (f x)) (SB.inv (f y)) := by
    rw [hstrong (SA.inv x) (SA.inv y), hinv x, hinv y]
  split_ifs with h1 h2 h3
  · exact hinv y
  · exact (h2 (hequiv.mp h1)).elim
  · exact (h1 (hequiv.mpr h3)).elim
  · exact htop

/-- When the kernel of `f : A → B` is compatible with `ShefferGroupoid.stroke` on `A`, it
defines a first-order congruence in `shefferLanguage.Congruence A` with underlying equivalence
`Setoid.ker f`. -/
def kerShefferCongruence {A B : Type*} [ShefferGroupoid A] (f : A → B)
    (hcongr : ∀ x₁ x₂ y₁ y₂ : A, f x₁ = f x₂ → f y₁ = f y₂ →
      f (ShefferGroupoid.stroke x₁ y₁) = f (ShefferGroupoid.stroke x₂ y₂)) :
    shefferLanguage.Congruence A where
  toSetoid := Setoid.ker f
  fun_equiv' {n} op x y hxy := match n, op with
    | _, .stroke => hcongr (x 0) (y 0) (x 1) (y 1) (hxy 0) (hxy 1)

/-- Pointwise characterization of `kerShefferCongruence`. -/
@[simp]
lemma kerShefferCongruence_apply {A B : Type*} [ShefferGroupoid A] (f : A → B)
    (hcongr : ∀ x₁ x₂ y₁ y₂ : A, f x₁ = f x₂ → f y₁ = f y₂ →
      f (ShefferGroupoid.stroke x₁ y₁) = f (ShefferGroupoid.stroke x₂ y₂)) (x y : A) :
    kerShefferCongruence f hcongr x y ↔ f x = f y := Iff.rfl

/-- Quotient Sheffer operation induced along a surjective map `f : A → B` whose kernel
`Setoid.ker f` is a congruence on `(A, opA)`, constructed via `Quotient.lift₂` on `Setoid.ker f`
and a right inverse of `f`. -/
noncomputable def quotientStrokeOfKerCongr {A B : Type*} (opA : A → A → A) (f : A → B)
    (hsurj : Function.Surjective f)
    (hcongr : ∀ x₁ x₂ y₁ y₂ : A, f x₁ = f x₂ → f y₁ = f y₂ →
      f (opA x₁ y₁) = f (opA x₂ y₂)) (u v : B) : B :=
  let _ : Setoid A := Setoid.ker f
  Quotient.lift₂ (fun x y : A ↦ f (opA x y))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ hcongr x₁ x₂ y₁ y₂ hx hy)
    (Quotient.mk (Setoid.ker f) (Function.surjInv hsurj u))
    (Quotient.mk (Setoid.ker f) (Function.surjInv hsurj v))

/-- On images `(f x, f y)`, `quotientStrokeOfKerCongr` evaluates to `f (opA x y)`. -/
lemma quotientStrokeOfKerCongr_apply {A B : Type*} (opA : A → A → A) (f : A → B)
    (hsurj : Function.Surjective f)
    (hcongr : ∀ x₁ x₂ y₁ y₂ : A, f x₁ = f x₂ → f y₁ = f y₂ →
      f (opA x₁ y₁) = f (opA x₂ y₂)) (x y : A) :
    quotientStrokeOfKerCongr opA f hsurj hcongr (f x) (f y) = f (opA x y) := by
  dsimp only [quotientStrokeOfKerCongr]
  rw [Quotient.lift₂_mk]
  exact hcongr _ x _ y (Function.surjInv_eq hsurj (f x)) (Function.surjInv_eq hsurj (f y))

/-- If `f` is a strong surjective relational homomorphism preserving the involution from `SA` to
`SB`, `opA` is assigned to `SA`, and `ker f` is a congruence on `(A, opA)`, then there exists a
Sheffer operation `opB` assigned to `SB` making `f` a Sheffer homomorphism. -/
theorem exists_assigned_shefferHom_of_surjective_ker {A B : Type*}
    (SA : DirectedRelSystemWithInv A) (SB : DirectedRelSystemWithInv B)
    (opA : A → A → A) (hopA : IsAssignedShefferOp SA opA)
    (f : A → B) (hstrong : IsStrongRelHom SA.rel SB.rel f)
    (hinv : ∀ x : A, f (SA.inv x) = SB.inv (f x))
    (hsurj : Function.Surjective f)
    (hcongr : ∀ x₁ x₂ y₁ y₂ : A, f x₁ = f x₂ → f y₁ = f y₂ → f (opA x₁ y₁) = f (opA x₂ y₂)) :
    ∃ opB : B → B → B,
      IsAssignedShefferOp SB opB ∧ IsShefferHom opA opB f := by
  let opB : B → B → B := quotientStrokeOfKerCongr opA f hsurj hcongr
  have hfop : IsShefferHom opA opB f := fun x y ↦
    (quotientStrokeOfKerCongr_apply opA f hsurj hcongr x y).symm
  refine ⟨opB, fun u v ↦ ?_, hfop⟩
  obtain ⟨a, rfl⟩ := hsurj u
  obtain ⟨b, rfl⟩ := hsurj v
  rw [← hfop a b]
  have hequiv : SB.rel (SB.inv (f a)) (SB.inv (f b)) ↔ SA.rel (SA.inv a) (SA.inv b) := by
    rw [← hinv a, ← hinv b, ← hstrong (SA.inv a) (SA.inv b)]
  constructor
  · intro hSB
    have hSA := hequiv.mp hSB
    rw [(hopA a b).1 hSA, hinv b]
  · intro hnotSB
    have hnotSA : ¬ SA.rel (SA.inv a) (SA.inv b) := fun h ↦ hnotSB (hequiv.mpr h)
    have hmem := (hopA a b).2 hnotSA
    rw [mem_upperCone_iff] at hmem ⊢
    refine ⟨?_, ?_⟩
    · simpa only [hinv a] using (hstrong (SA.inv a) (opA a b)).mp hmem.1
    · simpa only [hinv b] using (hstrong (SA.inv b) (opA a b)).mp hmem.2

/-- Variant of `exists_assigned_shefferHom_of_surjective_ker` taking a first-order congruence
`c : shefferLanguage.Congruence A` representing `ker f` on the Sheffer groupoid `(A, opA)` induced
by `hopA`. -/
theorem exists_assigned_shefferHom_of_kerCongruence {A B : Type*}
    (SA : DirectedRelSystemWithInv A) (SB : DirectedRelSystemWithInv B)
    (opA : A → A → A) (hopA : IsAssignedShefferOp SA opA)
    (f : A → B) (hstrong : IsStrongRelHom SA.rel SB.rel f)
    (hinv : ∀ x : A, f (SA.inv x) = SB.inv (f x))
    (hsurj : Function.Surjective f)
    (c : @FirstOrder.Language.Congruence shefferLanguage A
      (@shefferGroupoid_instStructure A (hopA.toShefferGroupoid SA)))
    (hc : ∀ x y : A, c x y ↔ f x = f y) :
    ∃ opB : B → B → B,
      IsAssignedShefferOp SB opB ∧ IsShefferHom opA opB f := by
  let _ : ShefferGroupoid A := hopA.toShefferGroupoid SA
  refine exists_assigned_shefferHom_of_surjective_ker SA SB opA hopA f hstrong hinv hsurj
    fun x₁ x₂ y₁ y₂ hx hy ↦ ?_
  have h1 : c x₁ x₂ := (hc x₁ x₂).mpr hx
  have h2 : c y₁ y₂ := (hc y₁ y₂).mpr hy
  have hfun := c.fun_equiv shefferOp (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by
    fin_cases i <;> assumption
  exact (hc _ _).mp hfun

/-- Non-antisymmetric directed relational system with involution on `Bool × Bool` with preorder
`p.1 ≤ q.1` and coordinatewise negation `(!p.1, !p.2)`. -/
def prodBoolPreorderRelSystem : DirectedRelSystemWithInv (Bool × Bool) where
  nonempty := ⟨(false, false)⟩
  rel p q := p.1 ≤ q.1
  inv p := (!p.1, !p.2)
  rel_refl _ := le_rfl
  upper_nonempty p q := ⟨(true, false), Bool.le_true p.1, Bool.le_true q.1⟩
  lower_nonempty p q := ⟨(false, false), Bool.false_le p.1, Bool.false_le q.1⟩
  inv_antitone p q hpq := by
    cases h1 : p.1 <;> cases h2 : q.1 <;> simp_all
  inv_inv p := by
    cases p
    simp

/-- Joint non-vacuity witness for `strongRelInvHom_to_shefferHom_of_bounded`: the first projection
`Prod.fst : Bool × Bool → Bool` is a surjective, non-injective strong homomorphism preserving
involution and top elements from `prodBoolPreorderRelSystem` to `Bool`. -/
theorem prodBool_fst_strongRelInvHom_bounded :
    IsBoundedRelSystem prodBoolPreorderRelSystem (false, false) (true, true) ∧
    IsBoundedRelSystem (DirectedRelSystemWithInv.ofInvolutionLattice Bool) false true ∧
    IsStrongRelHom prodBoolPreorderRelSystem.rel
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).rel Prod.fst ∧
    (∀ p : Bool × Bool, Prod.fst (prodBoolPreorderRelSystem.inv p) =
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).inv (Prod.fst p)) ∧
    Prod.fst ((true, true) : Bool × Bool) = true ∧
    Function.Surjective (Prod.fst : Bool × Bool → Bool) ∧
    ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) := by
  refine ⟨⟨fun p ↦ Bool.false_le p.1, fun p ↦ Bool.le_true p.1⟩,
    ⟨fun x ↦ Bool.false_le x, fun x ↦ Bool.le_true x⟩,
    fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, rfl, fun b ↦ ⟨(b, false), rfl⟩, fun hinj ↦ ?_⟩
  have heq : ((false, false) : Bool × Bool) = (false, true) := hinj rfl
  cases heq

/-- Joint non-vacuity witness for `exists_assigned_shefferHom_of_surjective_ker`: the kernel of
`Prod.fst : Bool × Bool → Bool` is a congruence for `boundedCanonicalStroke
prodBoolPreorderRelSystem (true, true)`. -/
theorem prodBool_fst_kerCongr :
    ∀ p₁ p₂ q₁ q₂ : Bool × Bool, p₁.1 = p₂.1 → q₁.1 = q₂.1 →
      (boundedCanonicalStroke prodBoolPreorderRelSystem (true, true) p₁ q₁).1 =
        (boundedCanonicalStroke prodBoolPreorderRelSystem (true, true) p₂ q₂).1 := by
  intro p₁ p₂ q₁ q₂ hp hq
  simp only [boundedCanonicalStroke, prodBoolPreorderRelSystem, hp, hq]
  by_cases h : (!p₂.1) ≤ !q₂.1 <;> simp [h]

end RelationalHomomorphisms

section TwistProduct

/-- Twist-product relation $S((x, y), (z, v)) :\iff R\, x\, z \land R\, v\, y$ on $A \times A$. -/
def twistRel {A : Type*} (R : A → A → Prop) (p q : A × A) : Prop :=
  R p.1 q.1 ∧ R q.2 p.2

/-- Definitional unfolding of `twistRel`. -/
theorem twistRel_def {A : Type*} (R : A → A → Prop) (p q : A × A) :
    twistRel R p q = (R p.1 q.1 ∧ R q.2 p.2) := rfl

/-- Characterization of `twistRel`. -/
@[simp, grind =]
lemma twistRel_iff {A : Type*} {R : A → A → Prop} {p q : A × A} :
    twistRel R p q ↔ R p.1 q.1 ∧ R q.2 p.2 := Iff.rfl

/-- Twist-product involution $(x, y)^* := (y, x)$ on $A \times A$. -/
def twistInv {A : Type*} (p : A × A) : A × A :=
  (p.2, p.1)

/-- Definitional unfolding of `twistInv`. -/
theorem twistInv_def {A : Type*} (p : A × A) : twistInv p = (p.2, p.1) := rfl

/-- Applying `twistInv` twice is the identity. -/
@[simp, grind =]
lemma twistInv_twistInv {A : Type*} (p : A × A) : twistInv (twistInv p) = p := rfl

/-- Evaluation of `twistInv` on a pair `(x, y)`. -/
@[simp, grind =]
lemma twistInv_mk {A : Type*} (x y : A) : twistInv (x, y) = (y, x) := rfl

/-- Upper cone in the twist product equals the Cartesian product of the upper cone in the first
coordinate and the lower cone in the second coordinate:
$U_S((a, b), (c, d)) = U_R(a, c) \times L_R(b, d)$. -/
theorem twistRel_upperCone {A : Type*} (R : A → A → Prop) (p q : A × A) :
    upperCone (twistRel R) p q = upperCone R p.1 q.1 ×ˢ lowerCone R p.2 q.2 := by
  ext ⟨u, v⟩
  simp only [mem_upperCone_iff, twistRel_iff, Set.mem_prod, mem_lowerCone_iff]
  tauto

/-- Lower cone in the twist product equals the Cartesian product of the lower cone in the first
coordinate and the upper cone in the second coordinate:
$L_S((a, b), (c, d)) = L_R(a, c) \times U_R(b, d)$. -/
theorem twistRel_lowerCone {A : Type*} (R : A → A → Prop) (p q : A × A) :
    lowerCone (twistRel R) p q = lowerCone R p.1 q.1 ×ˢ upperCone R p.2 q.2 := by
  ext ⟨u, v⟩
  simp only [mem_lowerCone_iff, twistRel_iff, Set.mem_prod, mem_upperCone_iff]
  tauto

/-- If `(A, R)` is a nonempty reflexive directed relational system, then its twist-product
$(A^2, S, {}^*)$ is a directed relational system with involution (`Theorem \ref{th5}(i)`). -/
def twistProduct {A : Type*} (hA : Nonempty A) (R : A → A → Prop)
    (hrefl : ∀ x : A, R x x) (hdir : IsRelDirected R) :
    DirectedRelSystemWithInv (A × A) where
  nonempty := ⟨(hA.some, hA.some)⟩
  rel := twistRel R
  inv := twistInv
  rel_refl p := ⟨hrefl p.1, hrefl p.2⟩
  upper_nonempty p q := by
    rw [twistRel_upperCone]
    exact (hdir.1 p.1 q.1).prod (hdir.2 p.2 q.2)
  lower_nonempty p q := by
    rw [twistRel_lowerCone]
    exact (hdir.2 p.1 q.1).prod (hdir.1 p.2 q.2)
  inv_antitone p q hpq := ⟨hpq.2, hpq.1⟩
  inv_inv := twistInv_twistInv

/-- If `R a a` holds at the anchor element `a : A`, then $x \mapsto (x, a)$ is a relational
embedding `R ↪r twistRel R` (`Theorem \ref{th5}(ii)`). -/
def twistEmbedding {A : Type*} (R : A → A → Prop) {a : A} (haa : R a a) :
    R ↪r twistRel R where
  toFun x := (x, a)
  inj' x y hxy := (Prod.mk.inj hxy).1
  map_rel_iff' := by
    intro x y
    simp only [twistRel_iff]
    exact ⟨fun hxy ↦ hxy.1, fun hxy ↦ ⟨hxy, haa⟩⟩

/-- Evaluation of `twistEmbedding` on `x : A`. -/
@[simp]
lemma twistEmbedding_apply {A : Type*} (R : A → A → Prop) {a : A} (haa : R a a) (x : A) :
    twistEmbedding R haa x = (x, a) := rfl

/-- Twist-product Sheffer operation derived from an assigned Sheffer operation `opA` on `A`:
$(x, y) \mid_B (z, v) := (y' \mid_A v', (x \mid_A z)')$. -/
def twistStroke {A : Type*} (invA : A → A) (opA : A → A → A) (p q : A × A) : A × A :=
  (opA (invA p.2) (invA q.2), invA (opA p.1 q.1))

/-- Definitional unfolding of `twistStroke`. -/
theorem twistStroke_def {A : Type*} (invA : A → A) (opA : A → A → A) (p q : A × A) :
    twistStroke invA opA p q = (opA (invA p.2) (invA q.2), invA (opA p.1 q.1)) := rfl

/-- If `opA` is a Sheffer operation assigned to a directed relational system with involution `S`,
then `twistStroke S.inv opA` is a Sheffer operation assigned to the twist-product of `(A, S.rel)`.
-/
theorem twistStroke_isAssigned {A : Type*} (S : DirectedRelSystemWithInv A)
    {opA : A → A → A} (hop : IsAssignedShefferOp S opA) :
    IsAssignedShefferOp (twistProduct S.nonempty S.rel S.rel_refl S.isRelDirected)
      (twistStroke S.inv opA) := by
  rw [isAssignedShefferOp_iff]
  constructor
  · intro ⟨a, b⟩ ⟨c, d⟩
    change twistRel S.rel (a, b) (c, d) ↔
      (opA (S.inv (twistInv (a, b)).2) (S.inv (twistInv (c, d)).2),
       S.inv (opA (twistInv (a, b)).1 (twistInv (c, d)).1)) = (c, d)
    simp only [twistInv_mk, Prod.mk.injEq, twistRel_iff]
    have h1 : S.rel a c ↔ opA (S.inv a) (S.inv c) = c := hop.rel_iff
    have h2 : S.rel d b ↔ S.inv (opA b d) = d := by
      have heq : S.rel d b ↔ S.rel (S.inv b) (S.inv d) := S.rel_inv_inv_iff.symm
      rw [heq, hop.rel_iff, S.inv_inv b, S.inv_inv d]
      constructor
      · intro hbd
        simpa only [hbd] using S.inv_inv d
      · intro hbd
        simpa only [S.inv_inv (opA b d)] using congrArg S.inv hbd
    exact and_congr h1 h2
  · intro ⟨a, b⟩ ⟨c, d⟩
    change twistStroke S.inv opA (a, b) (c, d) ∈
      upperCone (twistRel S.rel) (twistInv (a, b)) (twistInv (c, d))
    rw [twistStroke_def, twistRel_upperCone, twistInv_mk, twistInv_mk, Set.mem_prod]
    refine ⟨?_, ?_⟩
    · simpa only [S.inv_inv b, S.inv_inv d] using hop.mem_upperCone (S.inv b) (S.inv d)
    · have hmem := hop.mem_upperCone a c
      rw [mem_upperCone_iff] at hmem
      rw [mem_lowerCone_iff]
      exact ⟨by simpa only [S.inv_inv a] using S.inv_antitone hmem.1,
        by simpa only [S.inv_inv c] using S.inv_antitone hmem.2⟩

/-- The twist-product Sheffer operation `twistStroke S.inv opA` equips `A × A` with a
`ShefferGroupoid` structure assigned to the twist-product of `(A, S.rel)`. -/
@[instance_reducible]
noncomputable def twistStroke_shefferGroupoid {A : Type*} (S : DirectedRelSystemWithInv A)
    {opA : A → A → A} (hop : IsAssignedShefferOp S opA) : ShefferGroupoid (A × A) :=
  (twistStroke_isAssigned S hop).toShefferGroupoid
    (twistProduct S.nonempty S.rel S.rel_refl S.isRelDirected)

end TwistProduct

end Papers.arxiv_2101_12079
