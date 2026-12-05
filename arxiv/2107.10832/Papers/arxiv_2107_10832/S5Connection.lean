module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Singleton, "A Logic of Expertise",
   arXiv:2107.10832, https://arxiv.org/abs/2107.10832. Original paper copyright (c) 2021 Joseph
   Singleton, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2107_10832.Semantics

import Mathlib.Data.Quot
import Mathlib.Tactic.Tauto

/-!
# Connection with S5 Epistemic Logic

Formalizes Section 3 (`sec:s5_link`) of Joseph Singleton, *"A Logic of Expertise"*
(`arXiv:2107.10832`), including relational semantics for `ℒ_{KA}` (Definition 3,
`def:relational_semantics`), the bijection between expertise sets and equivalence relations
(Lemma 1, `lemma:expertise_set_equiv_reln`, and Equation (1), `eqn:p_unions_of_equiv_classes`),
the translation `t : ℒ → ℒ_{KA}` and semantic correspondence with S5 epistemic models (Theorem 1,
`thm:s5_link`), and the expressibility of `E` in terms of `A` and `S`.

## Main definitions

- `FormulaKA`: formulas of the epistemic-universal language `ℒ_{KA}`.
- `RelationalModel` and `RelationalModel.IsS5`: relational and S5 models `(X, R, v)`.
- `ExpertiseSet.minCell`, `ExpertiseSet.toSetoid`, and `expertiseSetOfSetoid`: the smallest
  expertise set `A_x` containing `x`, the induced equivalence relation `R_P`, and the inverse map.
- `expertiseSetEquivSetoid`: bijection `ExpertiseSet X ≃ Setoid X` (Lemma 1).
- `translateKA` and `ExpertiseModel.toS5Model`: translation `t : ℒ → ℒ_{KA}` and S5 model `M*`.

## Main results

- `ExpertiseSet.mem_iff_iUnion_classes` and `ExpertiseSet.mem_iff_sUnion_classes`: Equation (1)
  (`eqn:p_unions_of_equiv_classes`).
- `thm_s5_link` and `s5_link_converse`: Theorem 1 (`thm:s5_link`) and its converse for S5 models.
- `semEquiv_expert_univ_sound_imp`, `semEquiv_neg_expert_dualUniv_sound_and_neg`, and
  `semEquiv_neg_expert_dualUniv_and_sound_neg`: definability of `E` and `¬E` via `A` and `S`.
-/

public section

namespace Papers.arxiv_2107_10832

universe u v

/-! ### Definition 3 (`def:relational_semantics`): Relational Semantics for `ℒ_{KA}` -/

/-- Formulas of the epistemic-universal modal language `ℒ_{KA}` with knowledge operator `K` and
universal operator `A`. -/
inductive FormulaKA (Atom : Type u) : Type u
  /-- Propositional variable `p`. -/
  | atom (p : Atom)
  /-- Negation `¬φ`. -/
  | neg (φ : FormulaKA Atom)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FormulaKA Atom)
  /-- Epistemic knowledge modality `K φ`. -/
  | know (φ : FormulaKA Atom)
  /-- Universal modality `A φ`. -/
  | univ (φ : FormulaKA Atom)
  deriving DecidableEq

namespace FormulaKA

variable {Atom : Type u}

/-- Disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `ℒ_{KA}`. -/
@[expose] def or (φ ψ : FormulaKA Atom) : FormulaKA Atom :=
  neg (and (neg φ) (neg ψ))

/-- Material implication `φ → ψ := ¬(φ ∧ ¬ψ)` in `ℒ_{KA}`. -/
@[expose] def imp (φ ψ : FormulaKA Atom) : FormulaKA Atom :=
  neg (and φ (neg ψ))

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `ℒ_{KA}`. -/
@[expose] def iff (φ ψ : FormulaKA Atom) : FormulaKA Atom :=
  and (imp φ ψ) (imp ψ φ)

end FormulaKA

/-- A relational model `M' = (X, R, v)` (Definition 3, `def:relational_semantics`). -/
@[ext]
structure RelationalModel (X : Type u) (Atom : Type v) : Type (max u v) where
  /-- Binary accessibility relation `R ⊆ X × X`. -/
  rel : Set (X × X)
  /-- Propositional valuation `v : Atom → Set X`. -/
  val : Atom → Set X

namespace RelationalModel

variable {X : Type u} {Atom : Type v}

/-- Binary accessibility predicate `x R y` corresponding to `(x, y) ∈ M'.rel`. -/
@[expose] def Rel (M' : RelationalModel X Atom) (x y : X) : Prop :=
  (x, y) ∈ M'.rel

/-- Characterization of `RelationalModel.Rel`. -/
@[simp]
theorem rel_iff (M' : RelationalModel X Atom) (x y : X) :
    M'.Rel x y ↔ (x, y) ∈ M'.rel :=
  Iff.rfl

/-- A relational model `M' = (X, R, v)` is an *S5 model* iff `R` is an equivalence relation. -/
@[expose] def IsS5 (M' : RelationalModel X Atom) : Prop :=
  Equivalence M'.Rel

/-- Characterization of `RelationalModel.IsS5`. -/
theorem isS5_iff (M' : RelationalModel X Atom) :
    M'.IsS5 ↔ Equivalence M'.Rel :=
  Iff.rfl

/-- Satisfaction relation `M', x ⊨ φ` for `ℒ_{KA}` (Definition 3, `def:relational_semantics`). -/
def Satisfies (M' : RelationalModel X Atom) : X → FormulaKA Atom → Prop
  | x, .atom p => x ∈ M'.val p
  | x, .neg φ => ¬ M'.Satisfies x φ
  | x, .and φ ψ => M'.Satisfies x φ ∧ M'.Satisfies x ψ
  | x, .know φ => ∀ y : X, (x, y) ∈ M'.rel → M'.Satisfies y φ
  | _, .univ φ => ∀ y : X, M'.Satisfies y φ

/-- Truth set `‖φ‖_{M'}` in a relational model. -/
def truthSet (M' : RelationalModel X Atom) (φ : FormulaKA Atom) : Set X :=
  {x | M'.Satisfies x φ}

/-- Membership in `RelationalModel.truthSet`. -/
@[simp]
theorem mem_truthSet (M' : RelationalModel X Atom) (x : X) (φ : FormulaKA Atom) :
    x ∈ M'.truthSet φ ↔ M'.Satisfies x φ :=
  Iff.rfl

/-- Satisfaction of an atom in a relational model. -/
@[simp]
theorem satisfies_atom (M' : RelationalModel X Atom) (x : X) (p : Atom) :
    M'.Satisfies x (.atom p) ↔ x ∈ M'.val p :=
  Iff.rfl

/-- Satisfaction of negation in a relational model. -/
@[simp]
theorem satisfies_neg (M' : RelationalModel X Atom) (x : X) (φ : FormulaKA Atom) :
    M'.Satisfies x (.neg φ) ↔ ¬ M'.Satisfies x φ :=
  Iff.rfl

/-- Satisfaction of conjunction in a relational model. -/
@[simp]
theorem satisfies_and (M' : RelationalModel X Atom) (x : X) (φ ψ : FormulaKA Atom) :
    M'.Satisfies x (.and φ ψ) ↔ M'.Satisfies x φ ∧ M'.Satisfies x ψ :=
  Iff.rfl

/-- Satisfaction of the knowledge modality `K φ`. -/
@[simp]
theorem satisfies_know (M' : RelationalModel X Atom) (x : X) (φ : FormulaKA Atom) :
    M'.Satisfies x (.know φ) ↔ ∀ y : X, (x, y) ∈ M'.rel → M'.Satisfies y φ :=
  Iff.rfl

/-- Satisfaction of the universal modality `A φ`. -/
@[simp]
theorem satisfies_univ (M' : RelationalModel X Atom) (x : X) (φ : FormulaKA Atom) :
    M'.Satisfies x (.univ φ) ↔ ∀ y : X, M'.Satisfies y φ :=
  Iff.rfl

/-- Satisfaction of disjunction in a relational model. -/
@[simp]
theorem satisfies_or (M' : RelationalModel X Atom) (x : X) (φ ψ : FormulaKA Atom) :
    M'.Satisfies x (φ.or ψ) ↔ M'.Satisfies x φ ∨ M'.Satisfies x ψ := by
  change ¬ (¬ M'.Satisfies x φ ∧ ¬ M'.Satisfies x ψ) ↔ _
  tauto

/-- Satisfaction of implication in a relational model. -/
@[simp]
theorem satisfies_imp (M' : RelationalModel X Atom) (x : X) (φ ψ : FormulaKA Atom) :
    M'.Satisfies x (φ.imp ψ) ↔ (M'.Satisfies x φ → M'.Satisfies x ψ) := by
  change ¬ (M'.Satisfies x φ ∧ ¬ M'.Satisfies x ψ) ↔ _
  tauto

/-- Satisfaction of biconditional in a relational model. -/
@[simp]
theorem satisfies_iff (M' : RelationalModel X Atom) (x : X) (φ ψ : FormulaKA Atom) :
    M'.Satisfies x (φ.iff ψ) ↔ (M'.Satisfies x φ ↔ M'.Satisfies x ψ) := by
  simp only [FormulaKA.iff, satisfies_and, satisfies_imp]
  tauto

end RelationalModel

/-! ### Lemma 1 (`lemma:expertise_set_equiv_reln`): Bijection Between Expertise Sets and
Equivalence Relations -/

namespace ExpertiseSet

variable {X : Type u}

/-- The smallest set `A_x = ⋂ {A ∈ P | x ∈ A}` in an expertise set `P` containing `x`. -/
def minCell (P : ExpertiseSet X) (x : X) : Set X :=
  ⋂₀ {A : Set X | A ∈ P ∧ x ∈ A}

/-- Characterization of membership in `A_x`. -/
theorem mem_minCell_iff (P : ExpertiseSet X) {x y : X} :
    y ∈ P.minCell x ↔ ∀ A ∈ P, x ∈ A → y ∈ A := by
  simp [minCell]

/-- Every state `x` belongs to its minimal cell `A_x`. -/
theorem mem_minCell_self (P : ExpertiseSet X) (x : X) : x ∈ P.minCell x :=
  (P.mem_minCell_iff).mpr (fun _ _ hx ↦ hx)

/-- By **(P3)**, each minimal cell `A_x` belongs to `P`. -/
theorem minCell_mem (P : ExpertiseSet X) (x : X) : P.minCell x ∈ P :=
  P.sInter_mem (fun _ hA ↦ hA.1)

/-- `A_x` is the smallest set in `P` containing `x`. -/
theorem minCell_subset (P : ExpertiseSet X) {x : X} {A : Set X} (hA : A ∈ P) (hx : x ∈ A) :
    P.minCell x ⊆ A :=
  fun _ hy ↦ (P.mem_minCell_iff.mp hy) A hA hx

/-- Any two minimal cells `A_x` and `A_y` are either equal or disjoint. -/
theorem minCell_eq_or_disjoint (P : ExpertiseSet X) (x y : X) :
    P.minCell x = P.minCell y ∨ Disjoint (P.minCell x) (P.minCell y) := by
  classical
  by_cases hsub : P.minCell x ⊆ P.minCell y
  · by_cases hsub' : P.minCell y ⊆ P.minCell x
    · exact Or.inl (Set.Subset.antisymm hsub hsub')
    · right
      have hyNot : y ∉ P.minCell x := by
        intro hy
        exact hsub' (P.minCell_subset (P.minCell_mem x) hy)
      have hdiffMem : P.minCell y \ P.minCell x ∈ P :=
        P.diff_mem (P.minCell_mem y) (P.minCell_mem x)
      have hyDiff : y ∈ P.minCell y \ P.minCell x := ⟨P.mem_minCell_self y, hyNot⟩
      have hle : P.minCell y ⊆ P.minCell y \ P.minCell x := P.minCell_subset hdiffMem hyDiff
      exact Set.disjoint_left.mpr (fun z hzx hzy ↦ (hle hzy).2 hzx)
  · right
    have hxNot : x ∉ P.minCell y := by
      intro hx
      exact hsub (P.minCell_subset (P.minCell_mem y) hx)
    have hdiffMem : P.minCell x \ P.minCell y ∈ P :=
      P.diff_mem (P.minCell_mem x) (P.minCell_mem y)
    have hxDiff : x ∈ P.minCell x \ P.minCell y := ⟨P.mem_minCell_self x, hxNot⟩
    have hle : P.minCell x ⊆ P.minCell x \ P.minCell y := P.minCell_subset hdiffMem hxDiff
    exact Set.disjoint_left.mpr (fun z hzx hzy ↦ (hle hzx).2 hzy)

/-- `y ∈ A_x` holds iff `A_x = A_y`. -/
theorem mem_minCell_iff_minCell_eq (P : ExpertiseSet X) {x y : X} :
    y ∈ P.minCell x ↔ P.minCell x = P.minCell y := by
  constructor
  · intro hy
    rcases P.minCell_eq_or_disjoint x y with heq | hdisj
    · exact heq
    · exact False.elim (Set.disjoint_left.mp hdisj hy (P.mem_minCell_self y))
  · intro heq
    rw [heq]
    exact P.mem_minCell_self y

/-- `A_x = A_y` iff `x` and `y` belong to the exact same sets in `P`. -/
theorem minCell_eq_iff_forall_mem (P : ExpertiseSet X) {x y : X} :
    P.minCell x = P.minCell y ↔ ∀ A ∈ P, x ∈ A ↔ y ∈ A := by
  constructor
  · intro heq A hA
    constructor
    · intro hx
      exact P.minCell_subset hA hx (heq ▸ P.mem_minCell_self y)
    · intro hy
      exact P.minCell_subset hA hy (heq.symm ▸ P.mem_minCell_self x)
  · intro h
    apply (P.mem_minCell_iff_minCell_eq).mp
    exact (P.mem_minCell_iff).mpr (fun A hA hx ↦ (h A hA).mp hx)

/-- The collection `Π = {A_x | x ∈ X}` is a partition of `X`. -/
theorem isPartition_range_minCell (P : ExpertiseSet X) :
    Setoid.IsPartition (Set.range P.minCell) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hmem := P.mem_minCell_self x
    rw [hx] at hmem
    exact hmem
  · intro x
    refine ⟨P.minCell x, ⟨⟨x, rfl⟩, P.mem_minCell_self x⟩, ?_⟩
    rintro B ⟨⟨y, rfl⟩, hxy⟩
    exact (P.mem_minCell_iff_minCell_eq).mp hxy

/-- The equivalence relation `R_P` associated to an expertise set `P` (Lemma 1):
`x R_P y ↔ A_x = A_y`. -/
def toSetoid (P : ExpertiseSet X) : Setoid X where
  r x y := P.minCell x = P.minCell y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definition characterization of `R_P`. -/
theorem toSetoid_iff (P : ExpertiseSet X) {x y : X} :
    P.toSetoid x y ↔ P.minCell x = P.minCell y :=
  Iff.rfl

/-- `x R_P y` iff `y ∈ A_x`. -/
theorem toSetoid_iff_mem_minCell (P : ExpertiseSet X) {x y : X} :
    P.toSetoid x y ↔ y ∈ P.minCell x :=
  (P.mem_minCell_iff_minCell_eq).symm

/-- `x R_P y` iff `x` and `y` agree on membership in every set in `P`. -/
theorem toSetoid_iff_forall_mem (P : ExpertiseSet X) {x y : X} :
    P.toSetoid x y ↔ ∀ A ∈ P, x ∈ A ↔ y ∈ A :=
  P.minCell_eq_iff_forall_mem

/-- The equivalence class of `x` under `R_P` is precisely `A_x`. -/
theorem equivClass_toSetoid (P : ExpertiseSet X) (x : X) :
    {y : X | P.toSetoid x y} = P.minCell x := by
  ext y
  exact P.toSetoid_iff_mem_minCell

/-- Equation (1) (`eqn:p_unions_of_equiv_classes`): `A ∈ P` iff `A` is a union of equivalence
classes of `R_P`. -/
theorem mem_iff_iUnion_classes (P : ExpertiseSet X) (A : Set X) :
    A ∈ P ↔ ∃ B : Set X, A = ⋃ x ∈ B, {y : X | P.toSetoid x y} := by
  constructor
  · intro hA
    refine ⟨A, ?_⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, P.toSetoid.refl y⟩
    · rintro ⟨x, hx, hxy⟩
      exact ((P.toSetoid_iff_forall_mem).mp hxy A hA).mp hx
  · rintro ⟨B, rfl⟩
    apply P.iUnion_mem
    intro x
    apply P.iUnion_mem
    intro _
    rw [P.equivClass_toSetoid x]
    exact P.minCell_mem x

/-- Equivalent form of Equation (1) using `Setoid.classes`: `A ∈ P` iff `A = ⋃₀ C` for some
subcollection `C ⊆ P.toSetoid.classes`. -/
theorem mem_iff_sUnion_classes (P : ExpertiseSet X) (A : Set X) :
    A ∈ P ↔ ∃ C : Set (Set X), C ⊆ P.toSetoid.classes ∧ A = ⋃₀ C := by
  rw [P.mem_iff_iUnion_classes]
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨(fun x ↦ {y | P.toSetoid y x}) '' B, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact Setoid.mem_classes P.toSetoid x
    · ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_image]
      constructor
      · rintro ⟨x, hxB, hxy⟩
        exact ⟨{z | P.toSetoid z x}, ⟨x, hxB, rfl⟩, P.toSetoid.symm hxy⟩
      · rintro ⟨_, ⟨x, hxB, rfl⟩, hyx⟩
        exact ⟨x, hxB, P.toSetoid.symm hyx⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨⋃₀ C, ?_⟩
    ext y
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hSC, hyS⟩
      exact ⟨y, ⟨S, hSC, hyS⟩, P.toSetoid.refl y⟩
    · rintro ⟨x, ⟨S, hSC, hxS⟩, hxy⟩
      rcases hC hSC with ⟨z, rfl⟩
      exact ⟨{w | P.toSetoid w z}, hSC, P.toSetoid.trans (P.toSetoid.symm hxy) hxS⟩

/-- Saturation characterization of membership in an expertise set `P` via `R_P`:
`A ∈ P` iff `A` is closed under `R_P`-equivalence. -/
theorem mem_iff_saturated (P : ExpertiseSet X) (A : Set X) :
    A ∈ P ↔ ∀ x ∈ A, ∀ y : X, P.toSetoid x y → y ∈ A := by
  constructor
  · intro hA x hx y hxy
    exact ((P.toSetoid_iff_forall_mem).mp hxy A hA).mp hx
  · intro hsat
    rw [P.mem_iff_iUnion_classes]
    refine ⟨A, ?_⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, P.toSetoid.refl y⟩
    · rintro ⟨x, hxA, hxy⟩
      exact hsat x hxA y hxy

/-- Key semantic characterization of soundness in terms of `R_P`:
`∀ A ∈ P, U ⊆ A → x ∈ A` iff there exists `y ∈ U` with `x R_P y`. -/
theorem forall_superset_mem_iff_exists_toSetoid (P : ExpertiseSet X) (U : Set X) (x : X) :
    (∀ A ∈ P, U ⊆ A → x ∈ A) ↔ ∃ y ∈ U, P.toSetoid x y := by
  constructor
  · intro h
    let A : Set X := ⋃ y ∈ U, P.minCell y
    have hAP : A ∈ P := by
      apply P.iUnion_mem
      intro y
      apply P.iUnion_mem
      intro _
      exact P.minCell_mem y
    have hUA : U ⊆ A := by
      intro y hy
      exact Set.mem_biUnion hy (P.mem_minCell_self y)
    have hxA : x ∈ A := h A hAP hUA
    rcases Set.mem_iUnion₂.mp hxA with ⟨y, hyU, hxy⟩
    exact ⟨y, hyU, P.toSetoid.symm ((P.toSetoid_iff_mem_minCell).mpr hxy)⟩
  · rintro ⟨y, hyU, hxy⟩ A hAP hUA
    exact ((P.toSetoid_iff_forall_mem).mp hxy A hAP).mpr (hUA hyU)

end ExpertiseSet

/-- The expertise set `P_R` consisting of all unions of equivalence classes of an equivalence
relation `R` on `X` (surjectivity construction in Lemma 1). -/
def expertiseSetOfSetoid {X : Type u} (R : Setoid X) : ExpertiseSet X where
  carrier := {A : Set X | ∃ B : Set X, A = ⋃ x ∈ B, {y : X | R x y}}
  univ_mem' := by
    refine ⟨Set.univ, ?_⟩
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨y, trivial, R.refl y⟩
  compl_mem' := by
    rintro A ⟨B, rfl⟩
    refine ⟨(⋃ x ∈ B, {y : X | R x y})ᶜ, ?_⟩
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro hy
      exact ⟨y, hy, R.refl y⟩
    · rintro ⟨z, hz, hzy⟩ x hxB hxy
      exact hz x hxB (R.trans hxy (R.symm hzy))
  sInter_mem' := by
    intro S hS
    refine ⟨⋂₀ S, ?_⟩
    ext y
    simp only [Set.mem_sInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, R.refl y⟩
    · rintro ⟨z, hz, hzy⟩ A hAS
      rcases hS hAS with ⟨B, hAB⟩
      have hzA : z ∈ A := hz A hAS
      rw [hAB] at hzA ⊢
      rcases Set.mem_iUnion₂.mp hzA with ⟨x, hxB, hxz⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxB, R.trans hxz hzy⟩

/-- Membership characterization for `expertiseSetOfSetoid`. -/
theorem mem_expertiseSetOfSetoid_iff {X : Type u} (R : Setoid X) (A : Set X) :
    A ∈ expertiseSetOfSetoid R ↔ ∃ B : Set X, A = ⋃ x ∈ B, {y : X | R x y} :=
  Iff.rfl

/-- Saturation characterization for `expertiseSetOfSetoid`: `A ∈ P_R` iff `A` is closed under
`R`-equivalence. -/
theorem mem_expertiseSetOfSetoid_iff_saturated {X : Type u} (R : Setoid X) (A : Set X) :
    A ∈ expertiseSetOfSetoid R ↔ ∀ x ∈ A, ∀ y : X, R x y → y ∈ A := by
  constructor
  · rintro ⟨B, rfl⟩ x hx y hxy
    rcases Set.mem_iUnion₂.mp hx with ⟨z, hzB, hzx⟩
    exact Set.mem_iUnion₂.mpr ⟨z, hzB, R.trans hzx hxy⟩
  · intro hsat
    refine ⟨A, ?_⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨y, hy, R.refl y⟩
    · rintro ⟨x, hxA, hxy⟩
      exact hsat x hxA y hxy

/-- Left inverse of `ExpertiseSet.toSetoid`: `expertiseSetOfSetoid P.toSetoid = P`. -/
theorem expertiseSetOfSetoid_toSetoid {X : Type u} (P : ExpertiseSet X) :
    expertiseSetOfSetoid P.toSetoid = P := by
  ext A
  exact (P.mem_iff_iUnion_classes A).symm

/-- Right inverse of `ExpertiseSet.toSetoid`: `(expertiseSetOfSetoid R).toSetoid = R`. -/
theorem toSetoid_expertiseSetOfSetoid {X : Type u} (R : Setoid X) :
    (expertiseSetOfSetoid R).toSetoid = R := by
  apply Setoid.ext
  intro x y
  rw [ExpertiseSet.toSetoid_iff_forall_mem]
  constructor
  · intro h
    have hcls : {z : X | R x z} ∈ expertiseSetOfSetoid R := by
      refine ⟨{x}, ?_⟩
      ext z
      simp
    exact (h {z | R x z} hcls).mp (R.refl x)
  · intro hxy A hA
    have hsat := (mem_expertiseSetOfSetoid_iff_saturated R A).mp hA
    exact ⟨fun hx ↦ hsat x hx y hxy, fun hy ↦ hsat y hy x (R.symm hxy)⟩

/-- Lemma 1 (`lemma:expertise_set_equiv_reln`): bijection between the set of expertise sets over
`X` and the set of equivalence relations (`Setoid X`) on `X`. -/
def expertiseSetEquivSetoid (X : Type u) : ExpertiseSet X ≃ Setoid X where
  toFun := ExpertiseSet.toSetoid
  invFun := expertiseSetOfSetoid
  left_inv := expertiseSetOfSetoid_toSetoid
  right_inv := toSetoid_expertiseSetOfSetoid

/-- Equivalent formulation of Lemma 1 into the subtype `{R : X → X → Prop // Equivalence R}` of
equivalence relations on `X`. -/
def expertiseSetEquivEquivalenceRel (X : Type u) :
    ExpertiseSet X ≃ {R : X → X → Prop // Equivalence R} :=
  (expertiseSetEquivSetoid X).trans
    { toFun := fun s ↦ ⟨s.r, s.iseqv⟩
      invFun := fun R ↦ ⟨R.1, R.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Lemma 1 (`lemma:expertise_set_equiv_reln`) stated with its characteristic property
Equation (1) (`eqn:p_unions_of_equiv_classes`). -/
theorem lemma_expertise_set_equiv_reln (X : Type u) :
    Function.Bijective (ExpertiseSet.toSetoid (X := X)) ∧
    ∀ (P : ExpertiseSet X) (A : Set X),
      A ∈ P ↔ ∃ B : Set X, A = ⋃ x ∈ B, {y : X | P.toSetoid x y} :=
  ⟨(expertiseSetEquivSetoid X).bijective, fun P A ↦ P.mem_iff_iUnion_classes A⟩

/-! ### Translation `t : ℒ → ℒ_{KA}` and Theorem 1 (`thm:s5_link`) -/

/-- Translation `t : ℒ → ℒ_{KA}` sending `E φ` to `A(t(φ) → K t(φ))` and `S φ` to `¬K¬t(φ)`. -/
def translateKA {Atom : Type u} : Formula Atom → FormulaKA Atom
  | .atom p => .atom p
  | .neg φ => .neg (translateKA φ)
  | .and φ ψ => .and (translateKA φ) (translateKA ψ)
  | .expert φ => .univ (FormulaKA.imp (translateKA φ) (.know (translateKA φ)))
  | .sound φ => .neg (.know (.neg (translateKA φ)))
  | .univ φ => .univ (translateKA φ)

/-- Translation of an atom. -/
@[simp]
theorem translateKA_atom {Atom : Type u} (p : Atom) :
    translateKA (Formula.atom p) = .atom p := by
  rfl

/-- Translation of negation. -/
@[simp]
theorem translateKA_neg {Atom : Type u} (φ : Formula Atom) :
    translateKA (.neg φ) = .neg (translateKA φ) := by
  rfl

/-- Translation of conjunction. -/
@[simp]
theorem translateKA_and {Atom : Type u} (φ ψ : Formula Atom) :
    translateKA (.and φ ψ) = .and (translateKA φ) (translateKA ψ) := by
  rfl

/-- Translation of `E φ`. -/
@[simp]
theorem translateKA_expert {Atom : Type u} (φ : Formula Atom) :
    translateKA (.expert φ) = .univ (FormulaKA.imp (translateKA φ) (.know (translateKA φ))) := by
  rfl

/-- Translation of `S φ`. -/
@[simp]
theorem translateKA_sound {Atom : Type u} (φ : Formula Atom) :
    translateKA (.sound φ) = .neg (.know (.neg (translateKA φ))) := by
  rfl

/-- Translation of `A φ`. -/
@[simp]
theorem translateKA_univ {Atom : Type u} (φ : Formula Atom) :
    translateKA (.univ φ) = .univ (translateKA φ) := by
  rfl

/-- The S5 relational model `M* = (X, R_P, v)` induced by an expertise model `M = (X, P, v)`. -/
@[expose] def ExpertiseModel.toS5Model {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) : RelationalModel X Atom where
  rel := {p : X × X | M.frame.toSetoid p.1 p.2}
  val := M.val

/-- The accessibility relation of `M.toS5Model` is `R_P`. -/
@[simp]
theorem ExpertiseModel.toS5Model_rel {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) :
    M.toS5Model.rel = {p : X × X | M.frame.toSetoid p.1 p.2} :=
  rfl

/-- The valuation of `M.toS5Model` agrees with that of `M`. -/
@[simp]
theorem ExpertiseModel.toS5Model_val {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) :
    M.toS5Model.val = M.val :=
  rfl

/-- Part 1 of Theorem 1 (`thm:s5_link`): `M* = (X, R_P, v)` is an S5 model. -/
theorem ExpertiseModel.toS5Model_isS5 {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) : M.toS5Model.IsS5 :=
  M.frame.toSetoid.iseqv

/-- Theorem 1 (`thm:s5_link`): for every expertise model `M = (X, P, v)`, `M* = (X, R_P, v)` is
an S5 model and `M, x ⊨ φ ↔ M*, x ⊨ t(φ)` for all `x ∈ X` and `φ ∈ ℒ`. -/
theorem thm_s5_link {X : Type u} {Atom : Type v} (M : ExpertiseModel X Atom)
    (x : X) (φ : Formula Atom) :
    M.Satisfies x φ ↔ M.toS5Model.Satisfies x (translateKA φ) := by
  induction φ generalizing x with
  | atom p =>
    simp
  | neg φ ih =>
    simp only [ExpertiseModel.satisfies_neg, translateKA_neg, RelationalModel.satisfies_neg]
    exact not_congr (ih x)
  | and φ ψ ihφ ihψ =>
    simp only [ExpertiseModel.satisfies_and, translateKA_and, RelationalModel.satisfies_and]
    exact and_congr (ihφ x) (ihψ x)
  | expert φ ih =>
    simp only [ExpertiseModel.satisfies_expert, translateKA_expert,
      RelationalModel.satisfies_univ, RelationalModel.satisfies_imp,
      RelationalModel.satisfies_know]
    rw [M.frame.mem_iff_saturated]
    constructor
    · intro h y hy z hyz
      have hyM : y ∈ M.truthSet φ := (M.mem_truthSet y φ).mpr ((ih y).mpr hy)
      have hzM : z ∈ M.truthSet φ := h y hyM z hyz
      exact (ih z).mp ((M.mem_truthSet z φ).mp hzM)
    · intro h y hy z hyz
      have hyM' : M.toS5Model.Satisfies y (translateKA φ) :=
        (ih y).mp ((M.mem_truthSet y φ).mp hy)
      exact (M.mem_truthSet z φ).mpr ((ih z).mpr (h y hyM' z hyz))
  | sound φ ih =>
    simp only [ExpertiseModel.satisfies_sound, translateKA_sound,
      RelationalModel.satisfies_neg, RelationalModel.satisfies_know]
    rw [M.frame.forall_superset_mem_iff_exists_toSetoid]
    push Not
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hxy, (ih y).mp ((M.mem_truthSet y φ).mp hy)⟩
    · rintro ⟨y, hxy, hy⟩
      exact ⟨y, (M.mem_truthSet y φ).mpr ((ih y).mpr hy), hxy⟩
  | univ φ ih =>
    simp only [ExpertiseModel.satisfies_univ, translateKA_univ, RelationalModel.satisfies_univ]
    exact forall_congr' (fun y ↦ ih y)

/-- Converse of Theorem 1 (`thm:s5_link`): every S5 model `M' = (X, R, v)` arises from a unique
expertise model `M = (X, P, v)` with `M* = M'`, preserving satisfaction under `t`. -/
theorem s5_link_converse {X : Type u} {Atom : Type v} (M' : RelationalModel X Atom)
    (hS5 : M'.IsS5) :
    ∃! M : ExpertiseModel X Atom,
      M.toS5Model = M' ∧ ∀ (x : X) (φ : Formula Atom),
        M.Satisfies x φ ↔ M'.Satisfies x (translateKA φ) := by
  let R : Setoid X := ⟨M'.Rel, hS5⟩
  let M₀ : ExpertiseModel X Atom := ⟨expertiseSetOfSetoid R, M'.val⟩
  have hEq : M₀.toS5Model = M' := by
    apply RelationalModel.ext
    · ext ⟨x, y⟩
      change (expertiseSetOfSetoid R).toSetoid x y ↔ (x, y) ∈ M'.rel
      rw [toSetoid_expertiseSetOfSetoid]
      rfl
    · rfl
  refine ⟨M₀, ⟨hEq, fun x φ ↦ ?_⟩, ?_⟩
  · rw [← hEq]
    exact thm_s5_link M₀ x φ
  · rintro M ⟨hM, _⟩
    have hrel : M.frame.toSetoid = R := by
      apply Setoid.ext
      intro x y
      have := congrArg (fun N : RelationalModel X Atom ↦ (x, y) ∈ N.rel) hM
      exact iff_of_eq this
    have hframe : M.frame = expertiseSetOfSetoid R := by
      rw [← expertiseSetOfSetoid_toSetoid M.frame, hrel]
    have hval : M.val = M'.val := congrArg RelationalModel.val hM
    exact ExpertiseModel.ext hframe hval

/-! ### Expressibility of `E` in Terms of `A` and `S` (Section 3, end) -/

/-- Model-level equivalence `M, x ⊨ E φ ↔ M, x ⊨ A(S φ → φ)`. -/
theorem satisfies_expert_iff_univ_sound_imp {X : Type u} {Atom : Type v}
    (M : ExpertiseModel X Atom) (x : X) (φ : Formula Atom) :
    M.Satisfies x (.expert φ) ↔ M.Satisfies x (.univ (Formula.imp (.sound φ) φ)) := by
  rw [ExpertiseModel.satisfies_expert, ExpertiseModel.satisfies_univ, M.frame.mem_iff_saturated]
  constructor
  · intro h y
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_sound]
    rw [M.frame.forall_superset_mem_iff_exists_toSetoid]
    rintro ⟨z, hz, hyz⟩
    exact (M.mem_truthSet y φ).mp (h z hz y (M.frame.toSetoid.symm hyz))
  · intro h y hy z hyz
    have hz := h z
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_sound] at hz
    rw [M.frame.forall_superset_mem_iff_exists_toSetoid] at hz
    exact (M.mem_truthSet z φ).mpr (hz ⟨y, hy, M.frame.toSetoid.symm hyz⟩)

/-- Semantic equivalence `E φ ≡ A(S φ → φ)` (Section 3 consequence of Theorem 1). -/
theorem semEquiv_expert_univ_sound_imp {Atom : Type u} (φ : Formula Atom) :
    SemEquiv (.expert φ) (.univ (Formula.imp (.sound φ) φ)) := by
  rw [semEquiv_iff]
  intro X M x
  exact satisfies_expert_iff_univ_sound_imp M x φ

/-- Semantic equivalence `¬E φ ≡ Â(S φ ∧ ¬φ)` (Section 3 consequence of Theorem 1). -/
theorem semEquiv_neg_expert_dualUniv_sound_and_neg {Atom : Type u} (φ : Formula Atom) :
    SemEquiv (.neg (.expert φ)) (.dualUniv (.and (.sound φ) (.neg φ))) := by
  rw [semEquiv_iff]
  intro X M x
  rw [ExpertiseModel.satisfies_neg, satisfies_expert_iff_univ_sound_imp,
    ExpertiseModel.satisfies_univ, ExpertiseModel.satisfies_dualUniv]
  push Not
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [ExpertiseModel.satisfies_imp] at hy
    simp only [ExpertiseModel.satisfies_and, ExpertiseModel.satisfies_neg]
    tauto
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simp only [ExpertiseModel.satisfies_and, ExpertiseModel.satisfies_neg] at hy
    simp only [ExpertiseModel.satisfies_imp]
    tauto

/-- Semantic equivalence `¬E φ ≡ Â(φ ∧ S¬φ)` (Section 3 consequence of Theorem 1). -/
theorem semEquiv_neg_expert_dualUniv_and_sound_neg {Atom : Type u} (φ : Formula Atom) :
    SemEquiv (.neg (.expert φ)) (.dualUniv (.and φ (.sound (.neg φ)))) := by
  rw [semEquiv_iff]
  intro X M x
  have h1 := (semEquiv_iff _ _).mp (prop_basic_1_neg φ) X M x
  have h2 := (semEquiv_iff _ _).mp (semEquiv_neg_expert_dualUniv_sound_and_neg (.neg φ)) X M x
  simp only [ExpertiseModel.satisfies_neg, ExpertiseModel.satisfies_dualUniv,
    ExpertiseModel.satisfies_and] at h1 h2 ⊢
  constructor
  · intro h
    rcases h2.mp (fun hE ↦ h (h1.mpr hE)) with ⟨y, hyS, hyNN⟩
    exact ⟨y, by tauto, hyS⟩
  · rintro ⟨y, hy, hyS⟩
    intro hE
    exact h2.mpr ⟨y, hyS, by tauto⟩ (h1.mp hE)

end Papers.arxiv_2107_10832

end
