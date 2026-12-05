/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

public import Papers.arxiv_2112_14605.Defs
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases

/-!
# The Modal Cube: 32-to-15 Collapse and Pairwise Distinctness

This module formalizes the Modal Cube structure in Section 2.1 of *On the Relational Translation
Method for Propositional Modal Logics* (arXiv:2112.14605):

1. Model pullbacks along surjections (`comapModel`, `uliftModel`) and upward-closed submodels
   (`restrictModel`).
2. Exact collapse of all $2^5 = 32$ subsets of `{D, T, B, 4, 5}` (`CubeSpec`) to the 15 distinct
   normal modal systems (`cubeSpec_logic_eq`, `range_cubeSpec_logic_eq`).
3. Pairwise distinctness of all 15 systems whenever `Nonempty Atom` and `3 ≤ #World`
   (`fifteen_systems_pairwise_distinct`, `fifteen_systems_pairwise_distinct_of_surjective`).
-/

public section

universe u v w w'

open Cslib.Logic Cslib.Logic.Modal
open scoped InferenceSystem Proposition

namespace Papers.arxiv_2112_14605

/-! ### Pullbacks Along Surjections and Generated Submodels -/

/-- Pullback of a unimodal Kripke model along a map `f : World' → World`. -/
@[expose]
def comapModel {World : Type w} {World' : Type w'} {Atom : Type v}
    (m : Unimodal.Model World Atom) (f : World' → World) : Unimodal.Model World' Atom where
  r _ u vs := m.rel (f u) (f (vs default))
  v u a := m.v (f u) a

@[simp]
theorem comapModel_rel {World : Type w} {World' : Type w'} {Atom : Type v}
    (m : Unimodal.Model World Atom) (f : World' → World) (u v : World') :
    (comapModel m f).rel u v ↔ m.rel (f u) (f v) :=
  Iff.rfl

@[simp]
theorem comapModel_v {World : Type w} {World' : Type w'} {Atom : Type v}
    (m : Unimodal.Model World Atom) (f : World' → World) (u : World') (a : Atom) :
    (comapModel m f).v u a = m.v (f u) a :=
  rfl

/-- Pulling back along a surjective map preserves satisfaction of every modal proposition. -/
theorem satisfies_comapModel {World : Type w} {World' : Type w'} {Atom : Type v}
    (m : Unimodal.Model World Atom) (f : World' → World) (hf : Function.Surjective f) :
    ∀ (φ : Unimodal.Proposition Atom) (u : World'),
      Satisfies (comapModel m f) u φ ↔ Satisfies m (f u) φ
  | Proposition.atom _, _ => Iff.rfl
  | Proposition.false, _ => Iff.rfl
  | Proposition.not φ, u => (satisfies_comapModel m f hf φ u).not
  | Proposition.or φ₁ φ₂, u => by
    change Satisfies (comapModel m f) u (φ₁ ∨ φ₂) ↔ Satisfies m (f u) (φ₁ ∨ φ₂)
    rw [derivation_def, Satisfies.or_iff_or, derivation_def, Satisfies.or_iff_or,
      ← derivation_def, ← derivation_def]
    exact or_congr (satisfies_comapModel m f hf φ₁ u) (satisfies_comapModel m f hf φ₂ u)
  | Proposition.triangle op φs, u => by
    change Satisfies (comapModel m f) u (HasTriangle.triangle op φs) ↔
      Satisfies m (f u) (HasTriangle.triangle op φs)
    rw [derivation_def, Satisfies.triangle_iff_exists, derivation_def,
      Satisfies.triangle_iff_exists]
    constructor
    · rintro ⟨ws, hacc, hsat⟩
      refine ⟨fun _ => f (ws default), hacc, fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (satisfies_comapModel m f hf (φs default) (ws default)).mp (hsat default)
    · rintro ⟨ws, hacc, hsat⟩
      obtain ⟨v, hv⟩ := hf (ws default)
      have hacc' : m.rel (f u) (f v) := by
        change m.toFrame.r op (f u) ws at hacc
        rw [PFunctor.Unary.fun_eq_const op ws] at hacc
        change m.rel (f u) (ws default) at hacc
        rwa [hv]
      refine ⟨fun _ => v, hacc', fun i => ?_⟩
      rw [Subsingleton.elim i default]
      refine (satisfies_comapModel m f hf (φs default) v).mpr ?_
      rw [hv]
      exact hsat default

theorem comapModel_modelCond {World : Type w} {World' : Type w'} {Atom : Type v}
    (S : ModalSystem) (m : Unimodal.Model World Atom) (f : World' → World)
    (hf : Function.Surjective f) (hm : S.ModelCond m) :
    S.ModelCond (comapModel m f) := by
  have hD : Relation.Serial m.rel → Relation.Serial (comapModel m f).rel := fun ⟨hd⟩ =>
    ⟨fun u =>
      let ⟨y, hy⟩ := hd (f u)
      let ⟨v, hv⟩ := hf y
      ⟨v, by change m.rel (f u) (f v); rwa [hv]⟩⟩
  have hT : Std.Refl m.rel → Std.Refl (comapModel m f).rel := fun ⟨ht⟩ =>
    ⟨fun u => ht (f u)⟩
  have hB : Std.Symm m.rel → Std.Symm (comapModel m f).rel := fun ⟨hb⟩ =>
    ⟨fun u v h => hb (f u) (f v) h⟩
  have h4 : IsTrans World m.rel → IsTrans World' (comapModel m f).rel := fun ⟨h4'⟩ =>
    ⟨fun a b c hab hbc => h4' (f a) (f b) (f c) hab hbc⟩
  have h5 : Relation.RightEuclidean m.rel → Relation.RightEuclidean (comapModel m f).rel :=
    fun ⟨h5'⟩ => ⟨fun h1 h2 => h5' h1 h2⟩
  cases S with
  | K => trivial
  | D => exact hD hm
  | T => exact hT hm
  | B => exact hB hm
  | Four => exact h4 hm
  | Five => exact h5 hm
  | K45 => exact ⟨h4 hm.1, h5 hm.2⟩
  | D4 => exact ⟨hD hm.1, h4 hm.2⟩
  | D5 => exact ⟨hD hm.1, h5 hm.2⟩
  | D45 => exact ⟨hD hm.1, h4 hm.2.1, h5 hm.2.2⟩
  | DB => exact ⟨hD hm.1, hB hm.2⟩
  | TB => exact ⟨hT hm.1, hB hm.2⟩
  | KB5 => exact ⟨hB hm.1, h5 hm.2⟩
  | S4 => exact ⟨hT hm.1, h4 hm.2⟩
  | S5 => exact ⟨hT hm.1, h4 hm.2.1, h5 hm.2.2⟩

/-- Lifting a modal model on `World` into `Type v` via `ULift.{v} World`. -/
@[expose]
def uliftModel {World : Type w} {Atom : Type v} (m : Unimodal.Model World Atom) :
    Unimodal.Model (ULift.{v} World) Atom :=
  comapModel m ULift.down

theorem uliftModel_modelCond (S : ModalSystem) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (hm : S.ModelCond m) :
    S.ModelCond (uliftModel m) :=
  comapModel_modelCond S m ULift.down ULift.down_surjective hm

theorem satisfies_uliftModel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (φ : Unimodal.Proposition Atom) (w : World) :
    Satisfies (uliftModel m) ⟨w⟩ φ ↔ Satisfies m w φ :=
  satisfies_comapModel m ULift.down ULift.down_surjective φ ⟨w⟩

/-- Induced submodel on a subtype `{w : World // P w}`. -/
@[expose]
def restrictModel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (P : World → Prop) :
    Unimodal.Model {w : World // P w} Atom :=
  comapModel m Subtype.val

@[simp]
theorem restrictModel_rel {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) (P : World → Prop) (u v : {w : World // P w}) :
    (restrictModel m P).rel u v ↔ m.rel u.1 v.1 :=
  Iff.rfl

/-- Upward-closed subsets (`P`-generated submodels) preserve satisfaction of all modal formulas. -/
theorem satisfies_restrictModel_of_closed {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) {P : World → Prop}
    (hclosed : ∀ u v, P u → m.rel u v → P v) :
    ∀ (φ : Unimodal.Proposition Atom) (u : {w : World // P w}),
      Satisfies (restrictModel m P) u φ ↔ Satisfies m u.1 φ
  | Proposition.atom _, _ => Iff.rfl
  | Proposition.false, _ => Iff.rfl
  | Proposition.not φ, u => (satisfies_restrictModel_of_closed m hclosed φ u).not
  | Proposition.or φ₁ φ₂, u => by
    change Satisfies (restrictModel m P) u (φ₁ ∨ φ₂) ↔ Satisfies m u.1 (φ₁ ∨ φ₂)
    rw [derivation_def, Satisfies.or_iff_or, derivation_def, Satisfies.or_iff_or,
      ← derivation_def, ← derivation_def]
    exact or_congr (satisfies_restrictModel_of_closed m hclosed φ₁ u)
      (satisfies_restrictModel_of_closed m hclosed φ₂ u)
  | Proposition.triangle op φs, u => by
    change Satisfies (restrictModel m P) u (HasTriangle.triangle op φs) ↔
      Satisfies m u.1 (HasTriangle.triangle op φs)
    rw [derivation_def, Satisfies.triangle_iff_exists, derivation_def,
      Satisfies.triangle_iff_exists]
    constructor
    · rintro ⟨ws, hacc, hsat⟩
      refine ⟨fun _ => (ws default).1, hacc, fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (satisfies_restrictModel_of_closed m hclosed (φs default) (ws default)).mp
        (hsat default)
    · rintro ⟨ws, hacc, hsat⟩
      have hacc' : m.rel u.1 (ws default) := by
        change m.toFrame.r op u.1 ws at hacc
        rwa [PFunctor.Unary.fun_eq_const op ws] at hacc
      have hv : P (ws default) := hclosed u.1 (ws default) u.2 hacc'
      refine ⟨fun _ => ⟨ws default, hv⟩, hacc', fun i => ?_⟩
      rw [Subsingleton.elim i default]
      exact (satisfies_restrictModel_of_closed m hclosed (φs default) ⟨ws default, hv⟩).mpr
        (hsat default)

/-! ### All 32 Modal Cube Combinations Collapse to the 15 Systems (Section 2.1) -/

/-- Boolean specification of an arbitrary subset of `{D, T, B, 4, 5}` (32 combinations total). -/
@[ext]
structure CubeSpec where
  /-- Include seriality axiom `D`. -/
  useD : Bool
  /-- Include reflexivity axiom `T`. -/
  useT : Bool
  /-- Include symmetry axiom `B`. -/
  useB : Bool
  /-- Include transitivity axiom `4`. -/
  use4 : Bool
  /-- Include Euclidean axiom `5`. -/
  use5 : Bool
  deriving DecidableEq, Repr

/-- Semantic frame predicate on a unimodal model `m` for any `CubeSpec`. -/
@[expose]
def CubeSpec.ModelCond (spec : CubeSpec) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) : Prop :=
  (spec.useD = true → Relation.Serial m.rel) ∧
  (spec.useT = true → Std.Refl m.rel) ∧
  (spec.useB = true → Std.Symm m.rel) ∧
  (spec.use4 = true → IsTrans World m.rel) ∧
  (spec.use5 = true → Relation.RightEuclidean m.rel)

/-- Set of modal formulas valid on all frames matching `spec`. -/
@[expose]
def CubeSpec.logic (spec : CubeSpec) (World : Type w) (Atom : Type v) :
    Set (Unimodal.Proposition Atom) :=
  Cslib.Logic.Modal.logic {m : Unimodal.Model World Atom | spec.ModelCond m}

/-- Canonical collapse map from the $2^5 = 32$ subsets of `{D, T, B, 4, 5}` to the 15 systems of
the Modal Cube. -/
@[expose]
def CubeSpec.toModalSystem (spec : CubeSpec) : ModalSystem :=
  match spec.useT, spec.useD, spec.useB, spec.use4, spec.use5 with
  | true, _, _, _, true => .S5
  | true, _, true, true, false => .S5
  | true, _, true, false, false => .TB
  | true, _, false, true, false => .S4
  | true, _, false, false, false => .T
  | false, true, true, true, _ => .S5
  | false, true, true, false, true => .S5
  | false, false, true, true, _ => .KB5
  | false, false, true, false, true => .KB5
  | false, true, true, false, false => .DB
  | false, false, true, false, false => .B
  | false, false, false, false, false => .K
  | false, true, false, false, false => .D
  | false, false, false, true, false => .Four
  | false, false, false, false, true => .Five
  | false, false, false, true, true => .K45
  | false, true, false, true, false => .D4
  | false, true, false, false, true => .D5
  | false, true, false, true, true => .D45

/-- Canonical `CubeSpec` representing each of the 15 `ModalSystem`s. -/
@[expose]
def ModalSystem.toCubeSpec (S : ModalSystem) : CubeSpec :=
  match S with
  | .K => ⟨false, false, false, false, false⟩
  | .D => ⟨true, false, false, false, false⟩
  | .T => ⟨false, true, false, false, false⟩
  | .B => ⟨false, false, true, false, false⟩
  | .Four => ⟨false, false, false, true, false⟩
  | .Five => ⟨false, false, false, false, true⟩
  | .K45 => ⟨false, false, false, true, true⟩
  | .D4 => ⟨true, false, false, true, false⟩
  | .D5 => ⟨true, false, false, false, true⟩
  | .D45 => ⟨true, false, false, true, true⟩
  | .DB => ⟨true, false, true, false, false⟩
  | .TB => ⟨false, true, true, false, false⟩
  | .KB5 => ⟨false, false, true, false, true⟩
  | .S4 => ⟨false, true, false, true, false⟩
  | .S5 => ⟨false, true, false, true, true⟩

theorem ModalSystem.toModalSystem_toCubeSpec (S : ModalSystem) :
    S.toCubeSpec.toModalSystem = S := by
  cases S <;> rfl

/-- Exact model-class equivalence between any `CubeSpec` and its collapsed `ModalSystem`. -/
theorem cubeSpec_modelCond_iff (spec : CubeSpec) {World : Type w} {Atom : Type v}
    (m : Unimodal.Model World Atom) :
    spec.ModelCond m ↔ spec.toModalSystem.ModelCond m := by
  have refl_serial : Std.Refl m.rel → Relation.Serial m.rel :=
    Relation.refl_serial m.rel
  have refl_eucl_symm : Std.Refl m.rel → Relation.RightEuclidean m.rel → Std.Symm m.rel :=
    fun hr he => ⟨fun a _ hab => he.rightEuclidean hab (hr.refl a)⟩
  have refl_eucl_trans : Std.Refl m.rel → Relation.RightEuclidean m.rel → IsTrans World m.rel :=
    fun hr he =>
      have hs := refl_eucl_symm hr he
      ⟨fun _ _ _ hab hbc => he.rightEuclidean (hs.symm _ _ hab) hbc⟩
  have symm_trans_eucl : Std.Symm m.rel → IsTrans World m.rel → Relation.RightEuclidean m.rel :=
    fun hs h4 => ⟨fun {a b c} hab hac => h4.trans b a c (hs.symm _ _ hab) hac⟩
  have symm_eucl_trans : Std.Symm m.rel → Relation.RightEuclidean m.rel → IsTrans World m.rel :=
    fun hs he => ⟨fun a b c hab hbc => he.rightEuclidean (hs.symm _ _ hab) hbc⟩
  have serial_symm_trans_refl :
      Relation.Serial m.rel → Std.Symm m.rel → IsTrans World m.rel → Std.Refl m.rel :=
    fun hd hs h4 => ⟨fun a => let ⟨b, hab⟩ := hd.serial a; h4.trans a b a hab (hs.symm _ _ hab)⟩
  constructor
  · intro h
    rcases spec with ⟨uD, uT, uB, u4, u5⟩
    rcases h with ⟨hD, hT, hB, h4, h5⟩
    match uT, uD, uB, u4, u5 with
    | false, false, false, false, false => exact True.intro
    | false, true, false, false, false => exact hD rfl
    | false, false, true, false, false => exact hB rfl
    | false, false, false, true, false => exact h4 rfl
    | false, false, false, false, true => exact h5 rfl
    | false, false, false, true, true => exact ⟨h4 rfl, h5 rfl⟩
    | false, true, false, true, false => exact ⟨hD rfl, h4 rfl⟩
    | false, true, false, false, true => exact ⟨hD rfl, h5 rfl⟩
    | false, true, false, true, true => exact ⟨hD rfl, h4 rfl, h5 rfl⟩
    | false, true, true, false, false => exact ⟨hD rfl, hB rfl⟩
    | false, false, true, true, false => exact ⟨hB rfl, symm_trans_eucl (hB rfl) (h4 rfl)⟩
    | false, false, true, false, true => exact ⟨hB rfl, h5 rfl⟩
    | false, false, true, true, true => exact ⟨hB rfl, h5 rfl⟩
    | false, true, true, true, false =>
      exact ⟨serial_symm_trans_refl (hD rfl) (hB rfl) (h4 rfl), h4 rfl,
        symm_trans_eucl (hB rfl) (h4 rfl)⟩
    | false, true, true, false, true =>
      exact ⟨serial_symm_trans_refl (hD rfl) (hB rfl) (symm_eucl_trans (hB rfl) (h5 rfl)),
        symm_eucl_trans (hB rfl) (h5 rfl), h5 rfl⟩
    | false, true, true, true, true =>
      exact ⟨serial_symm_trans_refl (hD rfl) (hB rfl) (h4 rfl), h4 rfl, h5 rfl⟩
    | true, _, false, false, false => exact hT rfl
    | true, _, true, false, false => exact ⟨hT rfl, hB rfl⟩
    | true, _, false, true, false => exact ⟨hT rfl, h4 rfl⟩
    | true, _, true, true, false => exact ⟨hT rfl, h4 rfl, symm_trans_eucl (hB rfl) (h4 rfl)⟩
    | true, _, _, false, true => exact ⟨hT rfl, refl_eucl_trans (hT rfl) (h5 rfl), h5 rfl⟩
    | true, _, _, true, true => exact ⟨hT rfl, h4 rfl, h5 rfl⟩
  · intro hm
    refine ⟨fun huD => ?_, fun huT => ?_, fun huB => ?_, fun hu4 => ?_, fun hu5 => ?_⟩
    · rcases spec with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
        first
        | exact absurd huD Bool.false_ne_true
        | (dsimp only [CubeSpec.toModalSystem] at hm
           simp only [ModalSystem.modelCond_D, ModalSystem.modelCond_T,
             ModalSystem.modelCond_D4, ModalSystem.modelCond_D5, ModalSystem.modelCond_D45,
             ModalSystem.modelCond_DB, ModalSystem.modelCond_TB, ModalSystem.modelCond_S4,
             ModalSystem.modelCond_S5] at hm
           first | exact hm | exact hm.1 | exact refl_serial hm | exact refl_serial hm.1)
    · rcases spec with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
        first
        | exact absurd huT Bool.false_ne_true
        | (dsimp only [CubeSpec.toModalSystem] at hm
           simp only [ModalSystem.modelCond_T, ModalSystem.modelCond_TB,
             ModalSystem.modelCond_S4, ModalSystem.modelCond_S5] at hm
           first | exact hm | exact hm.1)
    · rcases spec with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
        first
        | exact absurd huB Bool.false_ne_true
        | (dsimp only [CubeSpec.toModalSystem] at hm
           simp only [ModalSystem.modelCond_B, ModalSystem.modelCond_DB,
             ModalSystem.modelCond_TB, ModalSystem.modelCond_KB5,
             ModalSystem.modelCond_S5] at hm
           first | exact hm | exact hm.1 | exact hm.2 | exact refl_eucl_symm hm.1 hm.2.2)
    · rcases spec with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
        first
        | exact absurd hu4 Bool.false_ne_true
        | (dsimp only [CubeSpec.toModalSystem] at hm
           simp only [ModalSystem.modelCond_Four, ModalSystem.modelCond_K45,
             ModalSystem.modelCond_D4, ModalSystem.modelCond_D45,
             ModalSystem.modelCond_KB5, ModalSystem.modelCond_S4,
             ModalSystem.modelCond_S5] at hm
           first
           | exact hm | exact hm.1 | exact hm.2 | exact hm.2.1
           | exact symm_eucl_trans hm.1 hm.2)
    · rcases spec with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
        first
        | exact absurd hu5 Bool.false_ne_true
        | (dsimp only [CubeSpec.toModalSystem] at hm
           simp only [ModalSystem.modelCond_Five, ModalSystem.modelCond_K45,
             ModalSystem.modelCond_D5, ModalSystem.modelCond_D45,
             ModalSystem.modelCond_KB5, ModalSystem.modelCond_S5] at hm
           first | exact hm | exact hm.2 | exact hm.2.2)

/-- **Collapse Theorem (Section 2.1)**: Every modal logic defined by any subset of
`{D, T, B, 4, 5}` coincides with one of the 15 `ModalSystem` logics in the Modal Cube. -/
theorem cubeSpec_logic_eq (spec : CubeSpec) (World : Type w) (Atom : Type v) :
    spec.logic World Atom = spec.toModalSystem.cslibLogic World Atom := by
  ext φ
  rw [CubeSpec.logic, ModalSystem.mem_cslibLogic_iff]
  exact ⟨fun h m hm w => derivation_def.symm ▸ h m ((cubeSpec_modelCond_iff spec m).mpr hm) w,
    fun h m hm w => derivation_def ▸ h m ((cubeSpec_modelCond_iff spec m).mp hm) w⟩

/-- Every logic generated by `{D, T, B, 4, 5}` belongs to the 15-element Modal Cube. -/
theorem range_cubeSpec_logic_eq (World : Type w) (Atom : Type v) :
    Set.range (fun spec : CubeSpec => spec.logic World Atom) =
      Set.range (fun S : ModalSystem => S.cslibLogic World Atom) := by
  ext L
  constructor
  · rintro ⟨spec, rfl⟩
    exact ⟨spec.toModalSystem, (cubeSpec_logic_eq spec World Atom).symm⟩
  · rintro ⟨S, rfl⟩
    refine ⟨S.toCubeSpec, ?_⟩
    dsimp only
    rw [cubeSpec_logic_eq, S.toModalSystem_toCubeSpec]

/-! ### Pairwise Distinctness of All 15 Modal Cube Systems -/

private def cubeTestAxiom {Atom : Type v} (p : Atom) : Fin 5 → Unimodal.Proposition Atom
  | 0 => □(Proposition.atom p) → ◇(Proposition.atom p)
  | 1 => (Proposition.atom p) → ◇(Proposition.atom p)
  | 2 => (Proposition.atom p) → □◇(Proposition.atom p)
  | 3 => □(Proposition.atom p) → □□(Proposition.atom p)
  | 4 => ◇(Proposition.atom p) → □◇(Proposition.atom p)

private def systemProfile (S : ModalSystem) (i : Fin 5) : Bool :=
  match i.1 with
  | 0 => match S with
    | .D | .T | .D4 | .D5 | .D45 | .DB | .TB | .S4 | .S5 => true
    | _ => false
  | 1 => match S with
    | .T | .TB | .S4 | .S5 => true
    | _ => false
  | 2 => match S with
    | .B | .DB | .TB | .KB5 | .S5 => true
    | _ => false
  | 3 => match S with
    | .Four | .K45 | .D4 | .D45 | .KB5 | .S4 | .S5 => true
    | _ => false
  | _ => match S with
    | .Five | .K45 | .D5 | .D45 | .KB5 | .S5 => true
    | _ => false

private theorem systemProfile_injective : Function.Injective systemProfile := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> first | rfl | exact absurd h (by decide)

private theorem cubeTestAxiom_valid_of_profile {World : Type w} {Atom : Type v} (S : ModalSystem)
    (p : Atom) (i : Fin 5) (hprof : systemProfile S i = true) :
    cubeTestAxiom p i ∈ S.cslibLogic World Atom := by
  rw [ModalSystem.mem_cslibLogic_iff]
  intro m hm w
  have hitD : Relation.Serial m.rel → Satisfies m w (cubeTestAxiom p 0) := by
    intro hd
    rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall,
      Satisfies.diamond_iff_exists]
    intro hb
    obtain ⟨v, hv⟩ := hd.serial w
    exact ⟨v, hv, hb v hv⟩
  have hitT : Std.Refl m.rel → Satisfies m w (cubeTestAxiom p 1) := by
    intro ht
    rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists]
    intro hp
    exact ⟨w, ht.refl w, hp⟩
  have hitB : Std.Symm m.rel → Satisfies m w (cubeTestAxiom p 2) := by
    intro hb
    rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
    intro hp v hv
    rw [Satisfies.diamond_iff_exists]
    exact ⟨w, hb.symm w v hv, hp⟩
  have hit4 : IsTrans World m.rel → Satisfies m w (cubeTestAxiom p 3) := by
    intro h4
    rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
    intro hb
    rw [Satisfies.box_iff_forall]
    intro u hu
    rw [Satisfies.box_iff_forall]
    intro v hv
    exact hb v (h4.trans w u v hu hv)
  have hit5 : Relation.RightEuclidean m.rel → Satisfies m w (cubeTestAxiom p 4) := by
    intro h5
    rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists,
      Satisfies.box_iff_forall]
    rintro ⟨u, hu, hup⟩ v hv
    rw [Satisfies.diamond_iff_exists]
    exact ⟨u, h5.rightEuclidean hv hu, hup⟩
  rcases i with ⟨k, hk⟩
  match k with
  | 0 =>
    cases S <;> dsimp only [systemProfile] at hprof <;>
      first
      | exact absurd hprof Bool.false_ne_true
      | (simp only [ModalSystem.modelCond_D, ModalSystem.modelCond_T, ModalSystem.modelCond_D4,
           ModalSystem.modelCond_D5, ModalSystem.modelCond_D45, ModalSystem.modelCond_DB,
           ModalSystem.modelCond_TB, ModalSystem.modelCond_S4, ModalSystem.modelCond_S5] at hm
         first
         | exact hitD hm
         | exact hitD (Relation.refl_serial _ hm)
         | exact hitD hm.1
         | exact hitD (Relation.refl_serial _ hm.1))
  | 1 =>
    cases S <;> dsimp only [systemProfile] at hprof <;>
      first
      | exact absurd hprof Bool.false_ne_true
      | (simp only [ModalSystem.modelCond_T, ModalSystem.modelCond_TB,
           ModalSystem.modelCond_S4, ModalSystem.modelCond_S5] at hm
         first | exact hitT hm | exact hitT hm.1)
  | 2 =>
    cases S <;> dsimp only [systemProfile] at hprof <;>
      first
      | exact absurd hprof Bool.false_ne_true
      | (simp only [ModalSystem.modelCond_B, ModalSystem.modelCond_DB, ModalSystem.modelCond_TB,
           ModalSystem.modelCond_KB5, ModalSystem.modelCond_S5] at hm
         first
         | exact hitB hm
         | exact hitB hm.1
         | exact hitB hm.2
         | exact hitB ⟨fun a _ hab => hm.2.2.rightEuclidean hab (hm.1.refl a)⟩)
  | 3 =>
    cases S <;> dsimp only [systemProfile] at hprof <;>
      first
      | exact absurd hprof Bool.false_ne_true
      | (simp only [ModalSystem.modelCond_Four, ModalSystem.modelCond_K45, ModalSystem.modelCond_D4,
           ModalSystem.modelCond_D45, ModalSystem.modelCond_KB5, ModalSystem.modelCond_S4,
           ModalSystem.modelCond_S5] at hm
         first
         | exact hit4 hm
         | exact hit4 hm.1
         | exact hit4 hm.2
         | exact hit4 hm.2.1
         | exact hit4 ⟨fun a b c hab hbc => hm.2.rightEuclidean (hm.1.symm _ _ hab) hbc⟩)
  | 4 =>
    cases S <;> dsimp only [systemProfile] at hprof <;>
      first
      | exact absurd hprof Bool.false_ne_true
      | (simp only [ModalSystem.modelCond_Five, ModalSystem.modelCond_K45, ModalSystem.modelCond_D5,
           ModalSystem.modelCond_D45, ModalSystem.modelCond_KB5, ModalSystem.modelCond_S5] at hm
         first | exact hit5 hm | exact hit5 hm.2 | exact hit5 hm.2.2)
  | k + 5 => omega

private abbrev sepRel (r : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : Prop := r i j = true

private def sepModel {Atom : Type v} (r : Fin 3 → Fin 3 → Bool) (_p : Atom) (pv : Fin 3 → Bool) :
    Unimodal.Model (Fin 3) Atom where
  r _ i vs := sepRel r i (vs default)
  v i _ := pv i = true

private def relEmpty : Fin 3 → Fin 3 → Bool := fun _ _ => false
private def relD45 : Fin 3 → Fin 3 → Bool := fun _ j => decide (j = 1)
private def relDB : Fin 3 → Fin 3 → Bool := fun i j =>
  (decide (i = 0) && decide (j = 1)) || (decide (i = 1) && decide (j = 0)) ||
    (decide (i = 2) && decide (j = 2))
private def relS4 : Fin 3 → Fin 3 → Bool := fun i j => decide (i ≤ j)
private def relTB : Fin 3 → Fin 3 → Bool := fun i j =>
  decide (i = j) || (decide (i = 0) && decide (j = 1)) ||
    (decide (i = 1) && decide (j = 0)) || (decide (i = 1) && decide (j = 2)) ||
    (decide (i = 2) && decide (j = 1))
private def relD5 : Fin 3 → Fin 3 → Bool := fun i j =>
  (decide (i = 0) && decide (j = 1)) || (decide (i ≠ 0) && decide (j ≠ 0))

private theorem sep_cond_KB5 {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.KB5.ModelCond (sepModel relEmpty p pv) :=
  ⟨⟨by change ∀ a b : Fin 3, sepRel relEmpty a b → sepRel relEmpty b a; decide⟩,
   ⟨by change ∀ {a b c : Fin 3}, sepRel relEmpty a b → sepRel relEmpty a c → sepRel relEmpty b c
       decide⟩⟩

private theorem sep_cond_D45 {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.D45.ModelCond (sepModel relD45 p pv) :=
  ⟨⟨fun _ => ⟨1, rfl⟩⟩,
   ⟨by change ∀ a b c : Fin 3, sepRel relD45 a b → sepRel relD45 b c → sepRel relD45 a c; decide⟩,
   ⟨by change ∀ {a b c : Fin 3}, sepRel relD45 a b → sepRel relD45 a c → sepRel relD45 b c; decide⟩⟩

private theorem sep_cond_DB {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.DB.ModelCond (sepModel relDB p pv) :=
  ⟨⟨by change ∀ a : Fin 3, ∃ b, sepRel relDB a b; decide⟩,
   ⟨by change ∀ a b : Fin 3, sepRel relDB a b → sepRel relDB b a; decide⟩⟩

private theorem sep_cond_S4 {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.S4.ModelCond (sepModel relS4 p pv) :=
  ⟨⟨by change ∀ a : Fin 3, sepRel relS4 a a; decide⟩,
   ⟨by change ∀ a b c : Fin 3, sepRel relS4 a b → sepRel relS4 b c → sepRel relS4 a c; decide⟩⟩

private theorem sep_cond_TB {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.TB.ModelCond (sepModel relTB p pv) :=
  ⟨⟨by change ∀ a : Fin 3, sepRel relTB a a; decide⟩,
   ⟨by change ∀ a b : Fin 3, sepRel relTB a b → sepRel relTB b a; decide⟩⟩

private theorem sep_cond_D5 {Atom : Type v} (p : Atom) (pv : Fin 3 → Bool) :
    ModalSystem.D5.ModelCond (sepModel relD5 p pv) :=
  ⟨⟨by change ∀ a : Fin 3, ∃ b, sepRel relD5 a b; decide⟩,
   ⟨by change ∀ {a b c : Fin 3}, sepRel relD5 a b → sepRel relD5 a c → sepRel relD5 b c; decide⟩⟩

private theorem fin3_countermodel_refutes {World : Type w} {Atom : Type v}
    (f : World → Fin 3) (hf : Function.Surjective f)
    (S : ModalSystem) (r : Fin 3 → Fin 3 → Bool) (p : Atom) (pv : Fin 3 → Bool)
    (hm : S.ModelCond (sepModel r p pv)) (w₀ : Fin 3) (i : Fin 5)
    (hfail : ¬ Satisfies (sepModel r p pv) w₀ (cubeTestAxiom p i)) :
    cubeTestAxiom p i ∉ S.cslibLogic World Atom := by
  intro hval
  rw [ModalSystem.mem_cslibLogic_iff] at hval
  obtain ⟨u, rfl⟩ := hf w₀
  have hm' := comapModel_modelCond S (sepModel r p pv) f hf hm
  have hsat := hval (comapModel (sepModel r p pv) f) hm' u
  rw [satisfies_comapModel (sepModel r p pv) f hf] at hsat
  exact hfail hsat

private theorem fail_ax0_empty {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relEmpty p (fun _ => false)) 0 (cubeTestAxiom p 0) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall,
    Satisfies.diamond_iff_exists]
  intro h
  obtain ⟨v, hv, _⟩ := h fun v hv => absurd hv Bool.false_ne_true
  exact absurd hv Bool.false_ne_true

private theorem fail_ax1_empty {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relEmpty p (fun _ => true)) 0 (cubeTestAxiom p 1) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.atom_iff,
    Satisfies.diamond_iff_exists]
  intro h
  obtain ⟨v, hv, _⟩ := h rfl
  exact absurd hv Bool.false_ne_true

private theorem fail_ax1_D45 {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relD45 p (fun i => decide (i = 0))) 0 (cubeTestAxiom p 1) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.atom_iff,
    Satisfies.diamond_iff_exists]
  intro h
  obtain ⟨v, hv, hvp⟩ := h (by change decide ((0 : Fin 3) = 0) = true; decide)
  rw [Satisfies.atom_iff] at hvp
  change sepRel relD45 0 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relD45] at hv hvp

private theorem fail_ax1_DB {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relDB p (fun i => decide (i = 0))) 0 (cubeTestAxiom p 1) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.atom_iff,
    Satisfies.diamond_iff_exists]
  intro h
  obtain ⟨v, hv, hvp⟩ := h (by change decide ((0 : Fin 3) = 0) = true; decide)
  rw [Satisfies.atom_iff] at hvp
  change sepRel relDB 0 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relDB] at hv hvp

private theorem fail_ax2_D45 {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relD45 p (fun i => decide (i = 0))) 0 (cubeTestAxiom p 2) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.atom_iff,
    Satisfies.box_iff_forall]
  intro h
  have h1 := h (by change decide ((0 : Fin 3) = 0) = true; decide) 1
    (by change sepRel relD45 0 1; decide)
  rw [Satisfies.diamond_iff_exists] at h1
  obtain ⟨v, hv, hvp⟩ := h1
  rw [Satisfies.atom_iff] at hvp
  change sepRel relD45 1 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relD45] at hv hvp

private theorem fail_ax2_S4 {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relS4 p (fun i => decide (i = 0))) 0 (cubeTestAxiom p 2) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.atom_iff,
    Satisfies.box_iff_forall]
  intro h
  have h1 := h (by change decide ((0 : Fin 3) = 0) = true; decide) 1
    (by change sepRel relS4 0 1; decide)
  rw [Satisfies.diamond_iff_exists] at h1
  obtain ⟨v, hv, hvp⟩ := h1
  rw [Satisfies.atom_iff] at hvp
  change sepRel relS4 1 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relS4] at hv hvp

private theorem fail_ax3_TB {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relTB p (fun i => decide (i ≠ 2))) 0 (cubeTestAxiom p 3) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
  intro h
  have hbox : ∀ v, (sepModel relTB p (fun i => decide (i ≠ 2))).rel 0 v →
      Satisfies (sepModel relTB p (fun i => decide (i ≠ 2))) v (Proposition.atom p) := by
    intro v hv
    rw [derivation_def, Satisfies.atom_iff]
    change sepRel relTB 0 v at hv
    change decide (v ≠ 2) = true
    fin_cases v <;> simp [sepRel, relTB] at hv ⊢
  have h1 := h fun v hv => hbox v hv
  rw [Satisfies.box_iff_forall] at h1
  have h2 := h1 1 (by change sepRel relTB 0 1; decide)
  rw [Satisfies.box_iff_forall] at h2
  have h3 := h2 2 (by change sepRel relTB 1 2; decide)
  rw [Satisfies.atom_iff] at h3
  change decide ((2 : Fin 3) ≠ 2) = true at h3
  exact absurd h3 (by decide)

private theorem fail_ax3_D5 {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relD5 p (fun i => decide (i = 1))) 0 (cubeTestAxiom p 3) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
  intro h
  have hbox : ∀ v, (sepModel relD5 p (fun i => decide (i = 1))).rel 0 v →
      Satisfies (sepModel relD5 p (fun i => decide (i = 1))) v (Proposition.atom p) := by
    intro v hv
    rw [derivation_def, Satisfies.atom_iff]
    change sepRel relD5 0 v at hv
    change decide (v = 1) = true
    fin_cases v <;> simp [sepRel, relD5] at hv ⊢
  have h1 := h fun v hv => hbox v hv
  rw [Satisfies.box_iff_forall] at h1
  have h2 := h1 1 (by change sepRel relD5 0 1; decide)
  rw [Satisfies.box_iff_forall] at h2
  have h3 := h2 2 (by change sepRel relD5 1 2; decide)
  rw [Satisfies.atom_iff] at h3
  change decide ((2 : Fin 3) = 1) = true at h3
  exact absurd h3 (by decide)

private theorem fail_ax4_S4 {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relS4 p (fun i => decide (i = 0))) 0 (cubeTestAxiom p 4) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists,
    Satisfies.box_iff_forall]
  intro h
  have hdiam : ∃ v, (sepModel relS4 p (fun i => decide (i = 0))).rel 0 v ∧
      Satisfies (sepModel relS4 p (fun i => decide (i = 0))) v (Proposition.atom p) :=
    ⟨0, by change sepRel relS4 0 0; decide,
     by rw [derivation_def, Satisfies.atom_iff]; change decide ((0 : Fin 3) = 0) = true; decide⟩
  have h1 := h hdiam 1 (by change sepRel relS4 0 1; decide)
  rw [Satisfies.diamond_iff_exists] at h1
  obtain ⟨v, hv, hvp⟩ := h1
  rw [Satisfies.atom_iff] at hvp
  change sepRel relS4 1 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relS4] at hv hvp

private theorem fail_ax4_TB {Atom : Type v} (p : Atom) :
    ¬ Satisfies (sepModel relTB p (fun i => decide (i = 0))) 1 (cubeTestAxiom p 4) := by
  rw [cubeTestAxiom, derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists,
    Satisfies.box_iff_forall]
  intro h
  have hdiam : ∃ v, (sepModel relTB p (fun i => decide (i = 0))).rel 1 v ∧
      Satisfies (sepModel relTB p (fun i => decide (i = 0))) v (Proposition.atom p) :=
    ⟨0, by change sepRel relTB 1 0; decide,
     by rw [derivation_def, Satisfies.atom_iff]; change decide ((0 : Fin 3) = 0) = true; decide⟩
  have h2 := h hdiam 2 (by change sepRel relTB 1 2; decide)
  rw [Satisfies.diamond_iff_exists] at h2
  obtain ⟨v, hv, hvp⟩ := h2
  rw [Satisfies.atom_iff] at hvp
  change sepRel relTB 2 v at hv
  change decide (v = 0) = true at hvp
  fin_cases v <;> simp [sepRel, relTB] at hv hvp

private theorem cubeTestAxiom_not_valid_of_profile {World : Type w} {Atom : Type v}
    (f : World → Fin 3) (hf : Function.Surjective f)
    (S : ModalSystem) (p : Atom) (i : Fin 5) (hprof : systemProfile S i = false) :
    cubeTestAxiom p i ∉ S.cslibLogic World Atom := by
  have hKB5_K : ModalSystem.KB5.ModelCond (sepModel relEmpty p (fun _ => false)) :=
    sep_cond_KB5 p _
  have hKB5_K' : ModalSystem.KB5.ModelCond (sepModel relEmpty p (fun _ => true)) :=
    sep_cond_KB5 p _
  have weaken_empty_0 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .B ∨ sys = .Four ∨ sys = .Five ∨ sys = .K45 ∨ sys = .KB5 →
      sys.ModelCond (sepModel relEmpty p (fun _ => false)) := by
    intro sys hT
    rcases hKB5_K with ⟨hb, h5⟩
    have h4 : IsTrans (Fin 3) (sepModel relEmpty p (fun _ => false)).rel :=
      ⟨fun a b c hab hbc => h5.rightEuclidean (hb.symm _ _ hab) hbc⟩
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_B _).mpr hb
    · exact (ModalSystem.modelCond_Four _).mpr h4
    · exact (ModalSystem.modelCond_Five _).mpr h5
    · exact (ModalSystem.modelCond_K45 _).mpr ⟨h4, h5⟩
    · exact (ModalSystem.modelCond_KB5 _).mpr ⟨hb, h5⟩
  have weaken_empty_1 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .B ∨ sys = .Four ∨ sys = .Five ∨ sys = .K45 ∨ sys = .KB5 →
      sys.ModelCond (sepModel relEmpty p (fun _ => true)) := by
    intro sys hT
    rcases hKB5_K' with ⟨hb, h5⟩
    have h4 : IsTrans (Fin 3) (sepModel relEmpty p (fun _ => true)).rel :=
      ⟨fun a b c hab hbc => h5.rightEuclidean (hb.symm _ _ hab) hbc⟩
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_B _).mpr hb
    · exact (ModalSystem.modelCond_Four _).mpr h4
    · exact (ModalSystem.modelCond_Five _).mpr h5
    · exact (ModalSystem.modelCond_K45 _).mpr ⟨h4, h5⟩
    · exact (ModalSystem.modelCond_KB5 _).mpr ⟨hb, h5⟩
  have weaken_D45 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .D ∨ sys = .Four ∨ sys = .Five ∨ sys = .K45 ∨ sys = .D4 ∨ sys = .D5 ∨
        sys = .D45 →
      sys.ModelCond (sepModel relD45 p (fun j => decide (j = 0))) := by
    intro sys hT
    rcases sep_cond_D45 p (fun j => decide (j = 0)) with ⟨hd, h4, h5⟩
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_D _).mpr hd
    · exact (ModalSystem.modelCond_Four _).mpr h4
    · exact (ModalSystem.modelCond_Five _).mpr h5
    · exact (ModalSystem.modelCond_K45 _).mpr ⟨h4, h5⟩
    · exact (ModalSystem.modelCond_D4 _).mpr ⟨hd, h4⟩
    · exact (ModalSystem.modelCond_D5 _).mpr ⟨hd, h5⟩
    · exact (ModalSystem.modelCond_D45 _).mpr ⟨hd, h4, h5⟩
  have weaken_S4 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .D ∨ sys = .T ∨ sys = .Four ∨ sys = .D4 ∨ sys = .S4 →
      sys.ModelCond (sepModel relS4 p (fun j => decide (j = 0))) := by
    intro sys hT
    rcases sep_cond_S4 p (fun j => decide (j = 0)) with ⟨ht, h4⟩
    have hd := Relation.refl_serial _ ht
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_D _).mpr hd
    · exact (ModalSystem.modelCond_T _).mpr ht
    · exact (ModalSystem.modelCond_Four _).mpr h4
    · exact (ModalSystem.modelCond_D4 _).mpr ⟨hd, h4⟩
    · exact (ModalSystem.modelCond_S4 _).mpr ⟨ht, h4⟩
  have weaken_TB_02 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .D ∨ sys = .T ∨ sys = .B ∨ sys = .DB ∨ sys = .TB →
      sys.ModelCond (sepModel relTB p (fun j => decide (j ≠ 2))) := by
    intro sys hT
    rcases sep_cond_TB p (fun j => decide (j ≠ 2)) with ⟨ht, hb⟩
    have hd := Relation.refl_serial _ ht
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_D _).mpr hd
    · exact (ModalSystem.modelCond_T _).mpr ht
    · exact (ModalSystem.modelCond_B _).mpr hb
    · exact (ModalSystem.modelCond_DB _).mpr ⟨hd, hb⟩
    · exact (ModalSystem.modelCond_TB _).mpr ⟨ht, hb⟩
  have weaken_TB_0 : ∀ sys : ModalSystem,
      sys = .K ∨ sys = .D ∨ sys = .T ∨ sys = .B ∨ sys = .DB ∨ sys = .TB →
      sys.ModelCond (sepModel relTB p (fun j => decide (j = 0))) := by
    intro sys hT
    rcases sep_cond_TB p (fun j => decide (j = 0)) with ⟨ht, hb⟩
    have hd := Relation.refl_serial _ ht
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact (ModalSystem.modelCond_D _).mpr hd
    · exact (ModalSystem.modelCond_T _).mpr ht
    · exact (ModalSystem.modelCond_B _).mpr hb
    · exact (ModalSystem.modelCond_DB _).mpr ⟨hd, hb⟩
    · exact (ModalSystem.modelCond_TB _).mpr ⟨ht, hb⟩
  have weaken_D5 : ∀ sys : ModalSystem,
      sys = .Five ∨ sys = .D5 →
      sys.ModelCond (sepModel relD5 p (fun j => decide (j = 1))) := by
    intro sys hT
    rcases sep_cond_D5 p (fun j => decide (j = 1)) with ⟨hd, h5⟩
    rcases hT with rfl | rfl
    · exact (ModalSystem.modelCond_Five _).mpr h5
    · exact (ModalSystem.modelCond_D5 _).mpr ⟨hd, h5⟩
  rcases i with ⟨k, hk⟩
  match k with
  | 0 =>
    change systemProfile S 0 = false at hprof
    match S with
    | .K | .B | .Four | .Five | .K45 | .KB5 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_empty_0 _ (by decide))
        0 0 (fail_ax0_empty p)
    | .D | .T | .D4 | .D5 | .D45 | .DB | .TB | .S4 | .S5 =>
      exact absurd hprof (by decide)
  | 1 =>
    change systemProfile S 1 = false at hprof
    match S with
    | .K | .B | .Four | .Five | .K45 | .KB5 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_empty_1 _ (by decide))
        0 1 (fail_ax1_empty p)
    | .D | .D4 | .D5 | .D45 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_D45 _ (by decide))
        0 1 (fail_ax1_D45 p)
    | .DB =>
      exact fin3_countermodel_refutes f hf _ _ p _ (sep_cond_DB p _) 0 1 (fail_ax1_DB p)
    | .T | .TB | .S4 | .S5 =>
      exact absurd hprof (by decide)
  | 2 =>
    change systemProfile S 2 = false at hprof
    match S with
    | .K | .D | .Four | .Five | .K45 | .D4 | .D5 | .D45 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_D45 _ (by decide))
        0 2 (fail_ax2_D45 p)
    | .T | .S4 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_S4 _ (by decide))
        0 2 (fail_ax2_S4 p)
    | .B | .DB | .TB | .KB5 | .S5 =>
      exact absurd hprof (by decide)
  | 3 =>
    change systemProfile S 3 = false at hprof
    match S with
    | .K | .D | .T | .B | .DB | .TB =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_TB_02 _ (by decide))
        0 3 (fail_ax3_TB p)
    | .Five | .D5 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_D5 _ (by decide))
        0 3 (fail_ax3_D5 p)
    | .Four | .K45 | .D4 | .D45 | .KB5 | .S4 | .S5 =>
      exact absurd hprof (by decide)
  | 4 =>
    change systemProfile S 4 = false at hprof
    match S with
    | .K | .D | .T | .Four | .D4 | .S4 =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_S4 _ (by decide))
        0 4 (fail_ax4_S4 p)
    | .B | .DB | .TB =>
      exact fin3_countermodel_refutes f hf _ _ p _ (weaken_TB_0 _ (by decide))
        1 4 (fail_ax4_TB p)
    | .Five | .K45 | .D5 | .D45 | .KB5 | .S5 =>
      exact absurd hprof (by decide)
  | k + 5 => omega

/-- **Distinctness Theorem (Section 2.1)**: Whenever `Nonempty Atom` and `World` admits a
surjection onto `Fin 3`, all 15 systems of the Modal Cube are pairwise distinct. -/
theorem fifteen_systems_pairwise_distinct_of_surjective {World : Type w} {Atom : Type v}
    [Nonempty Atom] (f : World → Fin 3) (hf : Function.Surjective f)
    {S₁ S₂ : ModalSystem} (hne : S₁ ≠ S₂) :
    S₁.cslibLogic World Atom ≠ S₂.cslibLogic World Atom := by
  classical
  have hp : systemProfile S₁ ≠ systemProfile S₂ := fun h => hne (systemProfile_injective h)
  have hex : ∃ i : Fin 5, systemProfile S₁ i ≠ systemProfile S₂ i := by
    by_contra h
    push Not at h
    exact hp (funext h)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨p⟩ := ‹Nonempty Atom›
  intro heq
  cases h1 : systemProfile S₁ i with
  | true =>
    cases h2 : systemProfile S₂ i with
    | true => exact hi (h1.trans h2.symm)
    | false =>
      have hin := cubeTestAxiom_valid_of_profile (World := World) S₁ p i h1
      rw [heq] at hin
      exact cubeTestAxiom_not_valid_of_profile f hf S₂ p i h2 hin
  | false =>
    cases h2 : systemProfile S₂ i with
    | false => exact hi (h1.trans h2.symm)
    | true =>
      have hin := cubeTestAxiom_valid_of_profile (World := World) S₂ p i h2
      rw [← heq] at hin
      exact cubeTestAxiom_not_valid_of_profile f hf S₁ p i h1 hin

/-- Cardinal-based formulation of the Distinctness Theorem: whenever `Nonempty Atom` and
`3 ≤ #World`, all 15 systems of the Modal Cube are pairwise distinct. -/
theorem fifteen_systems_pairwise_distinct {World : Type w} {Atom : Type v}
    [Nonempty Atom] (hcard : (3 : Cardinal.{w}) ≤ Cardinal.mk World)
    {S₁ S₂ : ModalSystem} (hne : S₁ ≠ S₂) :
    S₁.cslibLogic World Atom ≠ S₂.cslibLogic World Atom := by
  classical
  have hle : Cardinal.lift.{w} (Cardinal.mk (Fin 3)) ≤ Cardinal.lift.{0} (Cardinal.mk World) := by
    simpa [Cardinal.lift_mk_fin, Cardinal.lift_uzero] using hcard
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
  let f : World → Fin 3 := Function.invFun e
  have hf : Function.Surjective f := fun i => ⟨e i, Function.leftInverse_invFun e.injective i⟩
  exact fifteen_systems_pairwise_distinct_of_surjective f hf hne

end Papers.arxiv_2112_14605
