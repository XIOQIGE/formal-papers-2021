module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Foundations.Logic.Operators
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.Euclidean
public import Cslib.Foundations.Semantics.Frame.Basic
public import Cslib.Logics.Modal.Basic
public import Cslib.Logics.Modal.Semantics
public import Cslib.Logics.Modal.Unary.Basic
public import Cslib.Logics.Modal.Unimodal.Basic
public import Cslib.Logics.Modal.Unimodal.Cube
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Relational Translation Method for Propositional Modal Logics (Foundations)

This module formalizes Section 2.2 of Jian Zhang, "On the Relational Translation Method for
Propositional Modal Logics" (`arXiv:2112.14605`):

1. The first-order relational modal correspondence language `modalLanguage I Atom` (with binary
   accessibility relations `acc i` and unary propositional predicates `prop a`) and its canonical
   bijection with unary `Cslib.Logic.Modal.Model` Kripke models (`toFirstOrderStructure`,
   `toModalModel`).
2. The standard relational translation `relationalTranslation φ w` (`Tr(φ, w)`) from
   unary/multimodal propositions `Cslib.Logic.Modal.Proposition` into
   `FirstOrder.Language.BoundedFormula`, together with semantic correspondence
   (`realize_relationalTranslation`) and the Basis Theorem linking modal validity in any
   first-order frame-axiomatized system `S` to first-order validity of `Ax(S) → ∀ w, Tr(φ, w)`
   (`validInTheory_iff_models_relationalSentence` and finite-theory variants).
3. First-order accessibility axioms `axD`, `axT`, `axB`, `ax4`, `ax5` and instantiations to all 15
   normal modal systems of the modal cube, plus the paper's concrete examples (`Tr(◇□p, o)` and
   `□p → ◇p` in **KT**).
-/

public section

namespace Papers.arxiv_2112_14605

open FirstOrder Language Cslib Cslib.Logic Cslib.Logic.Modal
open scoped InferenceSystem Proposition FirstOrder

universe u u₁ u₂ v w

/-! ### Relational First-Order Correspondence Language -/

/-- Relation symbols of the first-order modal correspondence language over modality indices `I` and
propositional atoms `Atom`: binary accessibility relations `acc i` and unary predicates `prop a`. -/
inductive ModalRel (I : Type u) (Atom : Type v) : ℕ → Type (max u v) where
  /-- Binary accessibility relation symbol for modality `i : I`. -/
  | acc (i : I) : ModalRel I Atom 2
  /-- Unary predicate symbol for propositional atom `a : Atom`. -/
  | prop (a : Atom) : ModalRel I Atom 1

/-- The purely relational first-order language corresponding to modal frames indexed by `I` and
atoms in `Atom`. -/
@[expose]
def modalLanguage (I : Type u) (Atom : Type v) : Language.{0, max u v} where
  Functions _ := PEmpty
  Relations := ModalRel I Atom

/-- The unimodal first-order correspondence language matching `Cslib.Logic.Modal.τUnimodal Atom`.
-/
abbrev unimodalLanguage (Atom : Type v) : Language.{0, v} :=
  modalLanguage (τUnimodal Atom).A Atom

instance (I : Type u) (Atom : Type v) (n : ℕ) :
    IsEmpty ((modalLanguage I Atom).Functions n) :=
  inferInstanceAs (IsEmpty PEmpty)

theorem modalLanguage_isRelational (I : Type u) (Atom : Type v) :
    (modalLanguage I Atom).IsRelational :=
  fun _ => inferInstance

instance (I : Type u) (Atom : Type v) [DecidableEq I] [DecidableEq Atom] (n : ℕ) :
    DecidableEq ((modalLanguage I Atom).Relations n)
  | ModalRel.acc i, ModalRel.acc j =>
    decidable_of_iff (i = j) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩
  | ModalRel.prop a, ModalRel.prop b =>
    decidable_of_iff (a = b) ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩

instance (I : Type u) (Atom : Type v) [Finite I] [Finite Atom] :
    Finite (Σ n, (modalLanguage I Atom).Relations n) := by
  have : (Σ n, ModalRel I Atom n) ≃ I ⊕ Atom :=
    { toFun := fun
        | ⟨2, ModalRel.acc i⟩ => Sum.inl i
        | ⟨1, ModalRel.prop a⟩ => Sum.inr a
      invFun := fun
        | Sum.inl i => ⟨2, ModalRel.acc i⟩
        | Sum.inr a => ⟨1, ModalRel.prop a⟩
      left_inv := fun
        | ⟨2, ModalRel.acc _⟩ => rfl
        | ⟨1, ModalRel.prop _⟩ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl }
  exact Finite.of_equiv (I ⊕ Atom) this.symm

instance (I : Type u) (Atom : Type v) [Encodable I] [Encodable Atom] :
    Encodable (Σ n, (modalLanguage I Atom).Relations n) :=
  Encodable.ofEquiv (I ⊕ Atom)
    { toFun := fun
        | ⟨2, ModalRel.acc i⟩ => Sum.inl i
        | ⟨1, ModalRel.prop a⟩ => Sum.inr a
      invFun := fun
        | Sum.inl i => ⟨2, ModalRel.acc i⟩
        | Sum.inr a => ⟨1, ModalRel.prop a⟩
      left_inv := fun
        | ⟨2, ModalRel.acc _⟩ => rfl
        | ⟨1, ModalRel.prop _⟩ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl }

/-! ### Correspondence Between Kripke Models and First-Order Structures -/

/-- Turns a unary Kripke model `m : Modal.Model World τ Atom` into a first-order structure for
`modalLanguage τ.A Atom` on `World`. -/
@[expose, instance_reducible]
def toFirstOrderStructure {World : Type w} {τ : PFunctor.{u₁, u₂}} {Atom : Type v}
    (m : Modal.Model World τ Atom) : (modalLanguage τ.A Atom).Structure World where
  funMap f := PEmpty.elim f
  RelMap
    | ModalRel.acc op, xs => m.toFrame.diagonal op (xs 0) (xs 1)
    | ModalRel.prop a, xs => m.v (xs 0) a

/-- Turns a first-order `modalLanguage τ.A Atom` structure on `World` into a modal Kripke model
`Modal.Model World τ Atom` (assuming `[τ.Unary]`). -/
@[expose]
def toModalModel {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (S : (modalLanguage τ.A Atom).Structure World) : Modal.Model World τ Atom where
  r op w ws := S.RelMap (ModalRel.acc op) ![w, ws default]
  v w a := S.RelMap (ModalRel.prop a) ![w]

@[simp]
theorem toFirstOrderStructure_relMap_acc {World : Type w} {τ : PFunctor.{u₁, u₂}} {Atom : Type v}
    (m : Modal.Model World τ Atom) (op : τ.A) (xs : Fin 2 → World) :
    @(toFirstOrderStructure m).RelMap 2 (ModalRel.acc op) xs =
      m.toFrame.diagonal op (xs 0) (xs 1) :=
  rfl

@[simp]
theorem toFirstOrderStructure_relMap_prop {World : Type w} {τ : PFunctor.{u₁, u₂}} {Atom : Type v}
    (m : Modal.Model World τ Atom) (a : Atom) (xs : Fin 1 → World) :
    @(toFirstOrderStructure m).RelMap 1 (ModalRel.prop a) xs = m.v (xs 0) a :=
  rfl

@[simp]
theorem toModalModel_r {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (S : (modalLanguage τ.A Atom).Structure World) (op : τ.A) (w : World)
    (ws : τ.B op → World) :
    (toModalModel (τ := τ) S).r op w ws = S.RelMap (ModalRel.acc op) ![w, ws default] :=
  rfl

@[simp]
theorem toModalModel_diagonal {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (S : (modalLanguage τ.A Atom).Structure World) (op : τ.A) (w w' : World) :
    (toModalModel (τ := τ) S).toFrame.diagonal op w w' = S.RelMap (ModalRel.acc op) ![w, w'] :=
  rfl

@[simp]
theorem toModalModel_v {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (S : (modalLanguage τ.A Atom).Structure World) (w : World) (a : Atom) :
    (toModalModel (τ := τ) S).v w a = S.RelMap (ModalRel.prop a) ![w] :=
  rfl

theorem toModalModel_toFirstOrderStructure {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (m : Modal.Model World τ Atom) :
    toModalModel (τ := τ) (toFirstOrderStructure m) = m := by
  rcases m with ⟨⟨r⟩, v⟩
  simp only [toModalModel, Model.mk.injEq, Frame.mk.injEq]
  refine ⟨?_, rfl⟩
  funext op w ws
  change r op w (fun _ => ws default) = r op w ws
  rw [← PFunctor.Unary.fun_eq_const op ws]

theorem toFirstOrderStructure_toModalModel {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (S : (modalLanguage τ.A Atom).Structure World) :
    toFirstOrderStructure (toModalModel (τ := τ) S) = S := by
  rcases S with ⟨funMap, relMap⟩
  dsimp only [toFirstOrderStructure, toModalModel]
  congr 1
  · funext n f
    exact PEmpty.elim f
  · funext n R xs
    cases R with
    | acc op =>
      change relMap (ModalRel.acc op) ![xs 0, xs 1] = relMap (ModalRel.acc op) xs
      congr 1
      funext i
      fin_cases i <;> rfl
    | prop a =>
      change relMap (ModalRel.prop a) ![xs 0] = relMap (ModalRel.prop a) xs
      congr 1
      funext i
      fin_cases i
      rfl

/-- Canonical equivalence between unary modal Kripke models on `World` and first-order
`modalLanguage τ.A Atom` structures on `World`. -/
@[expose]
def modalModelStructureEquiv (World : Type w) (τ : PFunctor.{u₁, u₂}) [τ.Unary] (Atom : Type v) :
    Modal.Model World τ Atom ≃ (modalLanguage τ.A Atom).Structure World where
  toFun := toFirstOrderStructure
  invFun := toModalModel
  left_inv := toModalModel_toFirstOrderStructure
  right_inv := toFirstOrderStructure_toModalModel

@[simp]
theorem toModalModel_unimodal_rel_iff {World : Type w} {Atom : Type v}
    (S : (unimodalLanguage Atom).Structure World) (w w' : World) :
    (toModalModel (τ := τUnimodal Atom) S).rel w w' ↔
      S.RelMap (ModalRel.acc default) ![w, w'] :=
  Iff.rfl

/-! ### Standard Relational Translation `Tr(φ, w)` -/

/-- The standard relational translation `Tr(φ, w)` of a unary/multimodal proposition `φ` evaluated
at bound world variable `w : Fin n` in `modalLanguage τ.A Atom`. -/
@[expose]
def relationalTranslation {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v} :
    Modal.Proposition τ Atom → ∀ {n : ℕ}, Fin n → (modalLanguage τ.A Atom).BoundedFormula Empty n
  | Modal.Proposition.atom a, _, w =>
    Relations.boundedFormula₁ (L := modalLanguage τ.A Atom) (ModalRel.prop a) &w
  | Modal.Proposition.false, _, _ => ⊥
  | Modal.Proposition.not φ, _, w => ∼(relationalTranslation φ w)
  | Modal.Proposition.or φ₁ φ₂, _, w =>
    relationalTranslation φ₁ w ⊔ relationalTranslation φ₂ w
  | Modal.Proposition.triangle op φs, n, w =>
    BoundedFormula.ex
      ((Relations.boundedFormula₂ (L := modalLanguage τ.A Atom)
        (ModalRel.acc op) &(w.castSucc) &(Fin.last n)) ⊓
        relationalTranslation (φs default) (Fin.last n))

/-- The universally closed relational translation sentence `∀ w, Tr(φ, w)`. -/
@[expose]
def relationalSentence {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (φ : Modal.Proposition τ Atom) : (modalLanguage τ.A Atom).Sentence :=
  BoundedFormula.all (relationalTranslation φ 0)

@[simp]
theorem relationalTranslation_atom {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (a : Atom) {n : ℕ} (w : Fin n) :
    relationalTranslation (Modal.Proposition.atom a : Modal.Proposition τ Atom) w =
      Relations.boundedFormula₁ (L := modalLanguage τ.A Atom) (ModalRel.prop a) &w :=
  rfl

@[simp]
theorem relationalTranslation_bot {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    {n : ℕ} (w : Fin n) :
    relationalTranslation (⊥ : Modal.Proposition τ Atom) w = ⊥ :=
  rfl

@[simp]
theorem relationalTranslation_not {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (φ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) :
    relationalTranslation (¬φ) w = ∼(relationalTranslation φ w) :=
  rfl

@[simp]
theorem relationalTranslation_or {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (φ₁ φ₂ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) :
    relationalTranslation (φ₁ ∨ φ₂) w =
      relationalTranslation φ₁ w ⊔ relationalTranslation φ₂ w :=
  rfl

/-- Translation of the dynamic diamond modality `d⟨op⟩ φ`. -/
theorem relationalTranslation_dynDiamond {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (op : τ.A) (φ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) :
    relationalTranslation (d⟨op⟩φ) w =
      BoundedFormula.ex
        ((Relations.boundedFormula₂ (L := modalLanguage τ.A Atom)
          (ModalRel.acc op) &(w.castSucc) &(Fin.last n)) ⊓
          relationalTranslation φ (Fin.last n)) :=
  rfl

/-- Translation of the unimodal diamond modality `◇ φ`. -/
theorem relationalTranslation_diamond {τ : PFunctor.{u₁, u₂}} [τ.Unary] [Unique τ.A]
    {Atom : Type v} (φ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) :
    relationalTranslation (◇φ) w =
      BoundedFormula.ex
        ((Relations.boundedFormula₂ (L := modalLanguage τ.A Atom)
          (ModalRel.acc default) &(w.castSucc) &(Fin.last n)) ⊓
          relationalTranslation φ (Fin.last n)) :=
  rfl

/-! ### Semantic Correspondence for `relationalTranslation` -/

/-- Fundamental semantic correspondence: in the first-order structure induced by a unary Kripke
model `m`, `Tr(φ, w)` holds at world tuple `xs` if and only if `m` satisfies `φ` at world `xs w`.
-/
theorem realize_relationalTranslation {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (m : Modal.Model World τ Atom) :
    ∀ (φ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) (xs : Fin n → World),
      @BoundedFormula.Realize (modalLanguage τ.A Atom) World (toFirstOrderStructure m) Empty
        n (relationalTranslation φ w) Empty.elim xs ↔ Satisfies m (xs w) φ
  | Modal.Proposition.atom a, _, w, xs => Iff.rfl
  | Modal.Proposition.false, _, w, xs => Iff.rfl
  | Modal.Proposition.not φ, _, w, xs => by
    have ih := realize_relationalTranslation m φ w xs
    exact ih.not
  | Modal.Proposition.or φ₁ φ₂, _, w, xs => by
    have ih₁ := realize_relationalTranslation m φ₁ w xs
    have ih₂ := realize_relationalTranslation m φ₂ w xs
    let _ := toFirstOrderStructure m
    change (relationalTranslation φ₁ w ⊔ relationalTranslation φ₂ w).Realize Empty.elim xs ↔
      Satisfies m (xs w) (φ₁ ∨ φ₂)
    rw [BoundedFormula.realize_sup]
    have hor : Satisfies m (xs w) (φ₁ ∨ φ₂) ↔
        Satisfies m (xs w) φ₁ ∨ Satisfies m (xs w) φ₂ := by
      rw [derivation_def, Satisfies.or_iff_or, ← derivation_def, ← derivation_def]
    exact (or_congr ih₁ ih₂).trans hor.symm
  | Modal.Proposition.triangle op φs, n, w, xs => by
    let _ := toFirstOrderStructure m
    simp only [relationalTranslation, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    constructor
    · rintro ⟨w', hacc, hsat⟩
      have hacc' : m.toFrame.r op (xs w) (fun _ => w') := by
        change m.toFrame.diagonal op (Fin.snoc (α := fun _ => World) xs w' w.castSucc)
          (Fin.snoc (α := fun _ => World) xs w' (Fin.last n)) at hacc
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hacc
        exact hacc
      have ih := (realize_relationalTranslation m (φs default) (Fin.last n)
        (Fin.snoc xs w')).mp hsat
      rw [Fin.snoc_last] at ih
      refine ⟨fun _ => w', hacc', fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact ih
    · intro h
      obtain ⟨ws, hacc, hsat⟩ := h
      refine ⟨ws default, ?_, ?_⟩
      · change m.toFrame.diagonal op (Fin.snoc (α := fun _ => World) xs (ws default) w.castSucc)
          (Fin.snoc (α := fun _ => World) xs (ws default) (Fin.last n))
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        change m.toFrame.r op (xs w) (fun _ => ws default)
        rwa [← PFunctor.Unary.fun_eq_const op ws]
      · refine (realize_relationalTranslation m (φs default) (Fin.last n)
          (Fin.snoc xs (ws default))).mpr ?_
        rw [Fin.snoc_last]
        exact hsat default

/-- Realization of `Tr(¬φ, w)` is equivalent to `¬ Tr(φ, w)`. -/
theorem realize_relationalTranslation_not {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (m : Modal.Model World τ Atom) (φ : Modal.Proposition τ Atom)
    {n : ℕ} (w : Fin n) (xs : Fin n → World) :
    @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
      (relationalTranslation (¬φ) w) Empty.elim xs ↔
      ¬ @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
        (relationalTranslation φ w) Empty.elim xs :=
  Iff.rfl

/-- Realization of `Tr(φ₁ ∧ φ₂, w)` matches `Tr(φ₁, w) ∧ Tr(φ₂, w)`. -/
theorem realize_relationalTranslation_and {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (m : Modal.Model World τ Atom) (φ₁ φ₂ : Modal.Proposition τ Atom)
    {n : ℕ} (w : Fin n) (xs : Fin n → World) :
    @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
      (relationalTranslation (φ₁ ∧ φ₂) w) Empty.elim xs ↔
      (@BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
        (relationalTranslation φ₁ w) Empty.elim xs ∧
      @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
        (relationalTranslation φ₂ w) Empty.elim xs) := by
  simp only [realize_relationalTranslation, derivation_def, Satisfies.and_iff_and]

/-- Realization of `Tr(□φ, w)` matches `∀ v, R(xs w, v) → Tr(φ, v)` (Section 2.2). -/
theorem realize_relationalTranslation_box {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    [Unique τ.A] {Atom : Type v} (m : Modal.Model World τ Atom) (φ : Modal.Proposition τ Atom)
    {n : ℕ} (w : Fin n) (xs : Fin n → World) :
    @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty n
      (relationalTranslation (□φ) w) Empty.elim xs ↔
      ∀ v : World, m.rel (xs w) v →
        @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty (n + 1)
          (relationalTranslation φ (Fin.last n)) Empty.elim (Fin.snoc xs v) := by
  rw [realize_relationalTranslation, derivation_def, Satisfies.box_iff_forall]
  refine forall₂_congr fun v _ => ?_
  rw [realize_relationalTranslation, Fin.snoc_last, derivation_def]

/-- Syntactic equivalence in any `modalLanguage` structure between `Tr(d[op]φ, w)` and
`∀ v, R_op(w, v) → Tr(φ, v)`. -/
theorem realize_relationalTranslation_dynBox_structure {World : Type w} {τ : PFunctor.{u₁, u₂}}
    [τ.Unary] {Atom : Type v} (S : (modalLanguage τ.A Atom).Structure World)
    (op : τ.A) (φ : Modal.Proposition τ Atom) {n : ℕ} (w : Fin n) (xs : Fin n → World) :
    @BoundedFormula.Realize _ World S Empty n
      (relationalTranslation (d[op]φ) w) Empty.elim xs ↔
      ∀ v : World, S.RelMap (ModalRel.acc op) ![xs w, v] →
        @BoundedFormula.Realize _ World S Empty (n + 1)
          (relationalTranslation φ (Fin.last n)) Empty.elim (Fin.snoc xs v) := by
  have hm := realize_relationalTranslation (toModalModel (τ := τ) S) (d[op]φ) w xs
  rw [toFirstOrderStructure_toModalModel] at hm
  rw [hm, derivation_def, Satisfies.dynBox_iff_forall]
  refine forall₂_congr fun v _ => ?_
  have hm' := realize_relationalTranslation (toModalModel (τ := τ) S) φ
    (Fin.last n) (Fin.snoc xs v)
  rw [toFirstOrderStructure_toModalModel, Fin.snoc_last] at hm'
  exact hm'.symm

/-- Universal closure correspondence: `relationalSentence φ` holds in `toFirstOrderStructure m` iff
`φ` holds at every world of `m`. -/
theorem realize_relationalSentence_iff {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (m : Modal.Model World τ Atom) (φ : Modal.Proposition τ Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (relationalSentence φ) ↔
      ∀ w : World, Satisfies m w φ := by
  let _ := toFirstOrderStructure m
  simp only [relationalSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun w => ?_
  have h := realize_relationalTranslation m φ 0 (Fin.snoc (default : Fin 0 → World) w)
  have h0 : Fin.snoc (α := fun _ => World) (default : Fin 0 → World) w 0 = w :=
    @Fin.snoc_last 0 (fun _ => World) w default
  have he : (Empty.elim : Empty → World) = default := Subsingleton.elim _ _
  rw [h0, he] at h
  exact h

/-- Structure-first version of `realize_relationalSentence_iff`. -/
theorem structure_realize_relationalSentence_iff {World : Type w} {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (S : (modalLanguage τ.A Atom).Structure World)
    (φ : Modal.Proposition τ Atom) :
    @Sentence.Realize _ World S (relationalSentence φ) ↔
      ∀ w : World, Satisfies (toModalModel (τ := τ) S) w φ := by
  have h := realize_relationalSentence_iff (toModalModel (τ := τ) S) φ
  rwa [toFirstOrderStructure_toModalModel] at h

/-- Example from Section 2.2: `Tr(◇□p, o)` holds at world `o` iff
`∃ w, R(o, w) ∧ ∀ v, R(w, v) → p(v)`. -/
theorem example_diamond_box_translation {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (p : Atom) (o : World) :
    @BoundedFormula.Realize _ World (toFirstOrderStructure m) Empty 1
      (relationalTranslation (◇□(p : Unimodal.Proposition Atom)) 0) Empty.elim ![o] ↔
      ∃ w : World, m.rel o w ∧ ∀ v : World, m.rel w v → m.v v p := by
  rw [realize_relationalTranslation, derivation_def, Satisfies.diamond_iff_exists]
  simp only [Satisfies.box_iff_forall, Satisfies.atom_iff]
  rfl

/-! ### First-Order Frame Axioms for Normal Modal Logics -/

/-- The seriality axiom `Ax(D)`: `∀ x, ∃ y, R(x, y)`. -/
@[expose]
def axD (Atom : Type v) : (unimodalLanguage Atom).Sentence :=
  BoundedFormula.all <| BoundedFormula.ex <|
    Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &1

/-- The reflexivity axiom `Ax(T)`: `∀ x, R(x, x)`. -/
@[expose]
def axT (Atom : Type v) : (unimodalLanguage Atom).Sentence :=
  BoundedFormula.all <|
    Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &0

/-- The symmetry axiom `Ax(B)`: `∀ x y, R(x, y) → R(y, x)`. -/
@[expose]
def axB (Atom : Type v) : (unimodalLanguage Atom).Sentence :=
  BoundedFormula.all <| BoundedFormula.all <|
    (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &1).imp
      (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &1 &0)

/-- The transitivity axiom `Ax(4)`: `∀ x y z, R(x, y) → R(y, z) → R(x, z)`. -/
@[expose]
def ax4 (Atom : Type v) : (unimodalLanguage Atom).Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &1).imp
      ((Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &1 &2).imp
        (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &2))

/-- The right-Euclidean axiom `Ax(5)`: `∀ x y z, R(x, y) → R(x, z) → R(y, z)`. -/
@[expose]
def ax5 (Atom : Type v) : (unimodalLanguage Atom).Sentence :=
  BoundedFormula.all <| BoundedFormula.all <| BoundedFormula.all <|
    (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &1).imp
      ((Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &0 &2).imp
        (Relations.boundedFormula₂ (L := unimodalLanguage Atom) (ModalRel.acc default) &1 &2))

theorem realize_axD_iff {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (axD Atom) ↔ Relation.Serial m.rel := by
  let _ := toFirstOrderStructure m
  simp only [axD, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex]
  exact ⟨fun h => ⟨fun x => h x⟩, fun ⟨h⟩ x => h x⟩

theorem realize_axT_iff {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (axT Atom) ↔ Std.Refl m.rel := by
  let _ := toFirstOrderStructure m
  simp only [axT, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
  exact ⟨fun h => ⟨fun x => h x⟩, fun ⟨h⟩ x => h x⟩

theorem realize_axB_iff {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (axB Atom) ↔ Std.Symm m.rel := by
  let _ := toFirstOrderStructure m
  simp only [axB, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  exact ⟨fun h => ⟨fun x y hxy => h x y hxy⟩, fun ⟨h⟩ x y hxy => h x y hxy⟩

theorem realize_ax4_iff {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (ax4 Atom) ↔ IsTrans World m.rel := by
  let _ := toFirstOrderStructure m
  simp only [ax4, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  exact ⟨fun h => ⟨fun x y z hxy hyz => h x y z hxy hyz⟩,
    fun ⟨h⟩ x y z hxy hyz => h x y z hxy hyz⟩

theorem realize_ax5_iff {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    @Sentence.Realize _ World (toFirstOrderStructure m) (ax5 Atom) ↔
      Relation.RightEuclidean m.rel := by
  let _ := toFirstOrderStructure m
  simp only [ax5, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp]
  exact ⟨fun h => ⟨fun {x y z} hxy hxz => h x y z hxy hxz⟩,
    fun ⟨h⟩ x y z hxy hxz => h hxy hxz⟩

/-! ### Basis Theorem of the Relational Translation Method (Section 2.2) -/

/-- A modal proposition `φ` is valid over all models (across universe `Type u`) whose induced
first-order structure models theory `T`. -/
@[expose]
def ValidInTheory {τ : PFunctor.{u₁, u₂}} {Atom : Type v}
    (T : (modalLanguage τ.A Atom).Theory) (φ : Modal.Proposition τ Atom) : Prop :=
  ∀ (World : Type u) (m : Modal.Model World τ Atom),
    (@Theory.Model _ World (toFirstOrderStructure m) T) → ∀ w : World, Satisfies m w φ

/-- **Basis Theorem of Section 2.2**: A modal formula `φ` is valid in the modal system defined by
first-order frame theory `Ax(S)` (over `Type (max u₁ v)` worlds) if and only if
`Ax(S) ⊨ᵇ ∀ w, Tr(φ, w)` is valid in first-order predicate logic. -/
theorem validInTheory_iff_models_relationalSentence {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} (T : (modalLanguage τ.A Atom).Theory) (φ : Modal.Proposition τ Atom) :
    ValidInTheory.{max u₁ v} T φ ↔ T ⊨ᵇ relationalSentence φ := by
  rw [Theory.models_sentence_iff]
  constructor
  · intro hval M
    have hM := hval M.Carrier (toModalModel (τ := τ) M.struc)
    rw [toFirstOrderStructure_toModalModel] at hM
    exact (structure_realize_relationalSentence_iff (τ := τ) M.struc φ).mpr
      (hM M.is_model)
  · intro hfo World m hm w
    let M : Theory.ModelType.{0, max u₁ v, max u₁ v} T :=
      @Theory.ModelType.of _ T World (toFirstOrderStructure m) hm ⟨w⟩
    exact (realize_relationalSentence_iff m φ).mp (hfo M) w

/-- Forward direction of the Basis Theorem holds across **arbitrary** world universes `Type u`. -/
theorem validInTheory_of_models_relationalSentence {τ : PFunctor.{u₁, u₂}} [τ.Unary]
    {Atom : Type v} {T : (modalLanguage τ.A Atom).Theory} {φ : Modal.Proposition τ Atom}
    (h : T ⊨ᵇ relationalSentence φ) : ValidInTheory.{u} T φ := by
  intro World m hm w
  have : Nonempty World := ⟨w⟩
  exact (realize_relationalSentence_iff m φ).mp
    (@Theory.ModelsBoundedFormula.realize_sentence _ T (relationalSentence φ) h World
      (toFirstOrderStructure m) hm ⟨w⟩) w

/-- Conjunction of a finite list of first-order sentences. -/
@[expose]
def foldrInfSentence {L : Language} : List L.Sentence → L.Sentence
  | [] => ⊤
  | φ :: l => φ ⊓ foldrInfSentence l

@[simp]
theorem realize_foldrInfSentence {L : Language} {M : Type w} [L.Structure M]
    (l : List L.Sentence) :
    (M ⊨ foldrInfSentence l) ↔ ∀ φ ∈ l, M ⊨ φ := by
  induction l with
  | nil =>
    simp [foldrInfSentence]
  | cons φ l ih =>
    simp only [foldrInfSentence, Sentence.realize_inf, List.mem_cons, forall_eq_or_imp, ih]

/-- Semantic equivalence between modeling a finite list of sentences `ax` and pure FO validity of
`⋀ ax → ψ`. -/
theorem models_coe_list_iff_valid_imp {L : Language.{u, v}} (ax : List L.Sentence)
    (ψ : L.Sentence) :
    (({φ | φ ∈ ax} : L.Theory) ⊨ᵇ ψ) ↔
      ((∅ : L.Theory) ⊨ᵇ ((foldrInfSentence ax).imp ψ)) := by
  simp only [Theory.models_sentence_iff]
  constructor
  · intro h M
    simp only [Sentence.realize_imp, realize_foldrInfSentence]
    intro hax
    have hM : M.Carrier ⊨ ({φ | φ ∈ ax} : L.Theory) :=
      ⟨fun φ hφ => hax φ hφ⟩
    exact h (@Theory.ModelType.of L {φ | φ ∈ ax} M.Carrier inferInstance hM inferInstance)
  · intro h M
    let M0 : Theory.ModelType (∅ : L.Theory) :=
      { Carrier := M.Carrier
        struc := M.struc
        is_model := inferInstance
        nonempty' := M.nonempty' }
    have hM := h M0
    simp only [Sentence.realize_imp, realize_foldrInfSentence] at hM
    exact @hM fun φ hφ => M.is_model.realize_of_mem φ hφ

/-- **Finite-Axiom Basis Theorem (Section 2.2)**: For a modal logic characterized by a finite list
of first-order accessibility axioms `Ax(S)`, `φ` is valid in `S` if and only if the implication
`Ax(S) → ∀ w, Tr(φ, w)` is valid in first-order predicate logic (over empty theory `∅`). -/
theorem validInFiniteTheory_iff_fo_valid {τ : PFunctor.{u₁, u₂}} [τ.Unary] {Atom : Type v}
    (ax : List (modalLanguage τ.A Atom).Sentence) (φ : Modal.Proposition τ Atom) :
    ValidInTheory.{max u₁ v} {ψ | ψ ∈ ax} φ ↔
      ((∅ : (modalLanguage τ.A Atom).Theory) ⊨ᵇ
        ((foldrInfSentence ax).imp (relationalSentence φ))) := by
  rw [validInTheory_iff_models_relationalSentence, models_coe_list_iff_valid_imp]

/-! ### The 15 Modal Cube Logics as First-Order Frame Theories -/

/-- Enumeration of the 15 distinct normal modal systems of the modal cube. -/
inductive ModalSystem where
  | K | D | T | B | Four | Five | K45 | D4 | D5 | D45 | DB | TB | KB5 | S4 | S5
  deriving DecidableEq, Repr

/-- The finite list of first-order frame axioms `Ax(S)` for each of the 15 modal systems. -/
@[expose]
def ModalSystem.axioms (S : ModalSystem) (Atom : Type v) :
    List (unimodalLanguage Atom).Sentence :=
  match S with
  | .K => []
  | .D => [axD Atom]
  | .T => [axT Atom]
  | .B => [axB Atom]
  | .Four => [ax4 Atom]
  | .Five => [ax5 Atom]
  | .K45 => [ax4 Atom, ax5 Atom]
  | .D4 => [axD Atom, ax4 Atom]
  | .D5 => [axD Atom, ax5 Atom]
  | .D45 => [axD Atom, ax4 Atom, ax5 Atom]
  | .DB => [axD Atom, axB Atom]
  | .TB => [axT Atom, axB Atom]
  | .KB5 => [axB Atom, ax5 Atom]
  | .S4 => [axT Atom, ax4 Atom]
  | .S5 => [axT Atom, ax4 Atom, ax5 Atom]

/-- Semantic frame predicate on a unimodal model `m` corresponding to `ModalSystem S`. -/
@[expose]
def ModalSystem.ModelCond (S : ModalSystem) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) : Prop :=
  match S with
  | .K => True
  | .D => Relation.Serial m.rel
  | .T => Std.Refl m.rel
  | .B => Std.Symm m.rel
  | .Four => IsTrans World m.rel
  | .Five => Relation.RightEuclidean m.rel
  | .K45 => IsTrans World m.rel ∧ Relation.RightEuclidean m.rel
  | .D4 => Relation.Serial m.rel ∧ IsTrans World m.rel
  | .D5 => Relation.Serial m.rel ∧ Relation.RightEuclidean m.rel
  | .D45 => Relation.Serial m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel
  | .DB => Relation.Serial m.rel ∧ Std.Symm m.rel
  | .TB => Std.Refl m.rel ∧ Std.Symm m.rel
  | .KB5 => Std.Symm m.rel ∧ Relation.RightEuclidean m.rel
  | .S4 => Std.Refl m.rel ∧ IsTrans World m.rel
  | .S5 => Std.Refl m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel

/-- Characterization of `ModalSystem.ModelCond` for `K`. -/
theorem ModalSystem.modelCond_K {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.K.ModelCond m ↔ True := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `D`. -/
theorem ModalSystem.modelCond_D {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.D.ModelCond m ↔ Relation.Serial m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `T`. -/
theorem ModalSystem.modelCond_T {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.T.ModelCond m ↔ Std.Refl m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `B`. -/
theorem ModalSystem.modelCond_B {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.B.ModelCond m ↔ Std.Symm m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `Four`. -/
theorem ModalSystem.modelCond_Four {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) :
    ModalSystem.Four.ModelCond m ↔ IsTrans World m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `Five`. -/
theorem ModalSystem.modelCond_Five {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) :
    ModalSystem.Five.ModelCond m ↔ Relation.RightEuclidean m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `K45`. -/
theorem ModalSystem.modelCond_K45 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.K45.ModelCond m ↔ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `D4`. -/
theorem ModalSystem.modelCond_D4 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.D4.ModelCond m ↔ Relation.Serial m.rel ∧ IsTrans World m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `D5`. -/
theorem ModalSystem.modelCond_D5 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.D5.ModelCond m ↔ Relation.Serial m.rel ∧ Relation.RightEuclidean m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `D45`. -/
theorem ModalSystem.modelCond_D45 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.D45.ModelCond m ↔
      Relation.Serial m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `DB`. -/
theorem ModalSystem.modelCond_DB {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.DB.ModelCond m ↔ Relation.Serial m.rel ∧ Std.Symm m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `TB`. -/
theorem ModalSystem.modelCond_TB {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.TB.ModelCond m ↔ Std.Refl m.rel ∧ Std.Symm m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `KB5`. -/
theorem ModalSystem.modelCond_KB5 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.KB5.ModelCond m ↔ Std.Symm m.rel ∧ Relation.RightEuclidean m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `S4`. -/
theorem ModalSystem.modelCond_S4 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.S4.ModelCond m ↔ Std.Refl m.rel ∧ IsTrans World m.rel := Iff.rfl

/-- Characterization of `ModalSystem.ModelCond` for `S5`. -/
theorem ModalSystem.modelCond_S5 {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    ModalSystem.S5.ModelCond m ↔
      Std.Refl m.rel ∧ IsTrans World m.rel ∧ Relation.RightEuclidean m.rel := Iff.rfl

/-- Equivalence with the `Cslib.Logic.Modal.Unimodal` cube logics. -/
@[expose]
def ModalSystem.cslibLogic (S : ModalSystem) (World : Type w) (Atom : Type v) :
    Set (Unimodal.Proposition Atom) :=
  match S with
  | .K => Unimodal.K World Atom
  | .D => Unimodal.D World Atom
  | .T => Unimodal.T World Atom
  | .B => Unimodal.B World Atom
  | .Four => Unimodal.Four World Atom
  | .Five => Unimodal.Five World Atom
  | .K45 => Unimodal.K45 World Atom
  | .D4 => Unimodal.D4 World Atom
  | .D5 => Unimodal.D5 World Atom
  | .D45 => Unimodal.D45 World Atom
  | .DB => Unimodal.DB World Atom
  | .TB => Unimodal.TB World Atom
  | .KB5 => Unimodal.KB5 World Atom
  | .S4 => Unimodal.S4 World Atom
  | .S5 => Unimodal.S5 World Atom

theorem ModalSystem.mem_cslibLogic_iff (S : ModalSystem) {World : Type w} {Atom : Type v}
    (φ : Unimodal.Proposition Atom) :
    φ ∈ S.cslibLogic World Atom ↔
      ∀ m : Unimodal.Model World Atom, S.ModelCond m → ∀ w : World, Satisfies m w φ := by
  cases S with
  | K =>
    exact ⟨fun h m _ w => derivation_def.symm ▸ h m trivial w,
      fun h m _ w => derivation_def ▸ h m trivial w⟩
  | D | T | B | Four | Five | K45 | D4 | D5 | D45 | DB | TB | KB5 | S4 | S5 =>
    exact ⟨fun h m hm w => derivation_def.symm ▸ h m hm w,
      fun h m hm w => derivation_def ▸ h m hm w⟩

theorem ModalSystem.model_axioms_iff (S : ModalSystem) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) :
    (@Theory.Model _ World (toFirstOrderStructure m) {ψ | ψ ∈ S.axioms Atom}) ↔
      S.ModelCond m := by
  let _ := toFirstOrderStructure m
  rw [Theory.model_iff]
  cases S <;>
    simp [ModalSystem.axioms, ModalSystem.ModelCond,
      realize_axD_iff, realize_axT_iff, realize_axB_iff, realize_ax4_iff, realize_ax5_iff]

/-- **Basis Theorem for all 15 Modal Cube systems**: `φ` is valid in modal system `S` across all
`Type v` worlds iff `Ax(S) → ∀ w, Tr(φ, w)` is valid in first-order predicate logic. -/
theorem ModalSystem.valid_iff_fo_valid (S : ModalSystem) {Atom : Type v}
    (φ : Unimodal.Proposition Atom) :
    (∀ (World : Type v), φ ∈ S.cslibLogic World Atom) ↔
      ((∅ : (unimodalLanguage Atom).Theory) ⊨ᵇ
        ((foldrInfSentence (S.axioms Atom)).imp (relationalSentence φ))) := by
  rw [← validInFiniteTheory_iff_fo_valid]
  refine forall_congr' fun World => ?_
  rw [S.mem_cslibLogic_iff]
  refine forall_congr' fun m => ?_
  rw [S.model_axioms_iff m]

/-- Paper example (Section 2.2, lines 99–104): `(□p → ◇p)` is valid in **KT**, proved via its
first-order relational translation. -/
theorem example_box_imp_diamond_in_KT {Atom : Type v} (p : Atom) :
    (∅ : (unimodalLanguage Atom).Theory) ⊨ᵇ
      ((foldrInfSentence (ModalSystem.T.axioms Atom)).imp
        (relationalSentence
          (□(p : Unimodal.Proposition Atom) → ◇(p : Unimodal.Proposition Atom)))) := by
  rw [← ModalSystem.T.valid_iff_fo_valid]
  intro World
  rw [ModalSystem.T.mem_cslibLogic_iff]
  intro m hm w
  have : Std.Refl m.rel := hm
  exact Satisfies.der_of_axiom (Satisfies.d m.toFrame p)

/-- Joint non-vacuity witness for `Defs.lean`: a nontrivial two-world `S5` model satisfying all
five cube axioms and witnessing the relational translation correspondence on `◇□p`. -/
theorem defs_nonvacuity_witness :
    ∃ (m : Unimodal.Model Bool Bool),
      ModalSystem.S5.ModelCond m ∧
      @Sentence.Realize _ Bool (toFirstOrderStructure m) (axD Bool) ∧
      @Sentence.Realize _ Bool (toFirstOrderStructure m) (axT Bool) ∧
      @Sentence.Realize _ Bool (toFirstOrderStructure m) (axB Bool) ∧
      @Sentence.Realize _ Bool (toFirstOrderStructure m) (ax4 Bool) ∧
      @Sentence.Realize _ Bool (toFirstOrderStructure m) (ax5 Bool) ∧
      (∀ w, Satisfies m w (◇□(true : Unimodal.Proposition Bool))) := by
  refine ⟨⟨Frame.ofRelation (fun _ _ => True), fun _ b => b = true⟩, ?_⟩
  refine ⟨⟨⟨fun _ => trivial⟩, ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩⟩, ?_⟩
  refine ⟨(realize_axD_iff _).mpr ⟨fun _ => ⟨true, trivial⟩⟩, ?_⟩
  refine ⟨(realize_axT_iff _).mpr ⟨fun _ => trivial⟩, ?_⟩
  refine ⟨(realize_axB_iff _).mpr ⟨fun _ _ _ => trivial⟩, ?_⟩
  refine ⟨(realize_ax4_iff _).mpr ⟨fun _ _ _ _ _ => trivial⟩, ?_⟩
  refine ⟨(realize_ax5_iff _).mpr ⟨fun _ _ => trivial⟩, ?_⟩
  intro w
  rw [derivation_def, Satisfies.diamond_iff_exists]
  refine ⟨true, trivial, ?_⟩
  rw [Satisfies.box_iff_forall]
  intro v _
  exact Satisfies.atom_iff.mpr rfl

end Papers.arxiv_2112_14605
