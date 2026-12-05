module

/- Source paper attribution (adapted work):
Title: Sheffer operation in relational systems
Authors: Ivan Chajda, Helmut Länger
Source: arXiv:2101.12079 (v1), https://arxiv.org/abs/2101.12079
Copyright: Copyright (c) 2021 Ivan Chajda, Helmut Länger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Algebra.Universal.Modularity.Maltsev
public import Papers.arxiv_2101_12079.Representation

import Mathlib.Tactic.FinCases

/-!
# Relational Properties, Bounds, Complements, and Congruence Distributivity

This module formalizes Section 4 of Ivan Chajda and Helmut Länger, *Sheffer operation in relational
systems* (`arXiv:2101.12079v1`):

1. **Identities and quasi-identities for symmetry, antisymmetry, and transitivity**:
   - Characterization of symmetry of $R$ via `((x | y) | (x | y)) | x = x | x` (``,
     `symmetric_iff_sheffer_eq`), together with the joint non-vacuity witness on the 4-element
     symmetric cycle `fin4CycleRelSystem` (`fin4Cycle_assigned_equ7`).
   - Characterization of antisymmetry (`Theorem \ref{th4}`): (i) `antisymmetric_iff_sheffer` and
     `antisymmetric_iff_sheffer_self`, and (ii) commutativity implies antisymmetry
     (`antisymmetric_of_comm`).
   - Characterization of transitivity via the right-associated identity
     `x | ((((x | y) | (x | y)) | z) | (((x | y) | (x | y)) | z)) = ((x | y) | (x | y)) | z`
     (`transitive_iff_sheffer_eq`; repairing the missing outer parentheses in printed ``
     — see `Papers/arxiv_2101_12079/Errata.lean` and `README.md#formalization-notes`).
2. **Bounded and complemented relational systems with involution**:
   - `IsBoundedRelSystem`, `IsComplementedRelSystem`, the lower-cone consequence
     `IsComplementedRelSystem.lowerCone_inv_eq_singleton`, and the Sheffer characterizations
     `isBoundedRelSystem_iff_sheffer` and `isComplementedRelSystem_iff_sheffer`.
3. **Congruence distributivity of weak-commutativity Sheffer varieties**:
   - `shefferLanguage`, `shefferDistFinEquations`, universe-polymorphic `shefferDistVariety`, the
     ternary Jónsson polynomial term `shefferDistJonssonTerms`
     ($m(x, y, z) = ((x \mid y) \mid (x \mid z))' \mid (y \mid z)$),
     `isCongruenceDistributiveClass_shefferDistVariety` proving that the variety of Sheffer
     groupoids satisfying `` and `` (which contains every commutative
     Sheffer groupoid) is congruence distributive via
     `PaperLib.Algebra.Universal.Modularity.Maltsev`, and the sharpness witness
     `ex1_not_mem_shefferDistVariety`.

## Main declarations

- `symmetric_iff_sheffer_eq`, `fin4CycleRel`, `fin4CycleInv`, `fin4CycleRelSystem`,
  `fin4Cycle_symmetric`, `fin4Cycle_not_total`, `fin4Cycle_assigned_equ7`: characterization of
  symmetric relations via `` and 4-cycle witness.
- `antisymmetric_iff_sheffer`, `antisymmetric_iff_sheffer_self`, `antisymmetric_of_comm`:
  characterizations of antisymmetry (``).
- `transitive_iff_sheffer_eq`: characterization of transitivity via right-associated ``.
- `IsBoundedRelSystem`, `IsComplementedRelSystem`,
  `IsComplementedRelSystem.lowerCone_inv_eq_singleton`, `isBoundedRelSystem_iff_sheffer`,
  `isComplementedRelSystem_iff_sheffer`: bounded and complemented relational systems with involution
  and their Sheffer characterizations.
- `shefferLanguage`, `shefferStrokeTerm`, `shefferGroupoid_instStructure`,
  `shefferDistFinEquations`, `shefferDistVariety`, `shefferDistJonssonTerms`,
  `isJonssonTermSeqOn_shefferDist`, `isCongruenceDistributiveClass_shefferDistVariety`,
  `shefferGroupoid_mem_shefferDistVariety_of_comm`, `booleanAlgebra_mem_shefferDistVariety`,
  `ex1_not_mem_shefferDistVariety`: universal-algebraic formalization of the
  congruence-distributive subvariety of Sheffer groupoids satisfying `` and
  ``.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 4, Theorem & Equation `` (lines 290–295): `symmetric_iff_sheffer_eq`,
  `fin4CycleRelSystem`, `fin4Cycle_assigned_equ7`.
- Section 4, Theorem `` (lines 317–323): `antisymmetric_iff_sheffer`,
  `antisymmetric_iff_sheffer_self`, `antisymmetric_of_comm`.
- Section 4, Theorem & repaired Equation `` (lines 335–340):
  `transitive_iff_sheffer_eq`.
- Section 4, Bounded & Complemented definitions and Theorem (lines 360–371):
  `IsBoundedRelSystem`, `IsComplementedRelSystem`,
  `IsComplementedRelSystem.lowerCone_inv_eq_singleton`, `isBoundedRelSystem_iff_sheffer`,
  `isComplementedRelSystem_iff_sheffer`.
- Section 4, Theorem (``, ``, lines 391–398): `shefferLanguage`,
  `shefferDistVariety`, `isCongruenceDistributiveClass_shefferDistVariety`,
  `shefferGroupoid_mem_shefferDistVariety_of_comm`, `ex1_not_mem_shefferDistVariety`.

## Formalization Notes

- Printed Equation `` (line 338) omits the outer parentheses around the second
  occurrence of `(((x|y)|(x|y))|z)`, reading left-associatively `(x | w) | w = w` rather than the
  intended right-associated `x | (w | w) = w` matching lines 348–349 and 355. Here
  `transitive_iff_sheffer_eq` formalizes the repaired right-associated form; see
  `Papers/arxiv_2101_12079/Errata.lean` for a compiling counterexample to the literal
  left-associated form on the two-element Boolean algebra.
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

section ElementaryRelationalProperties

/-- Symmetry of $R$ in a directed relational system with involution `S` holds if and only if
every assigned Sheffer operation `op` satisfies `((x | y) | (x | y)) | x = x | x`. -/
theorem symmetric_iff_sheffer_eq {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) :
    (∀ ⦃x y : A⦄, S.rel x y → S.rel y x) ↔
      ∀ x y : A, op (op (op x y) (op x y)) x = op x x := by
  constructor
  · intro hsymm x y
    have hx : S.rel (S.inv x) (op x y) := (hop.mem_upperCone x y).1
    have hxy : S.rel (op x y) (S.inv x) := hsymm hx
    have hrel : S.rel (S.inv (op (op x y) (op x y))) (S.inv x) := by
      simpa only [hop.op_self (op x y), S.inv_inv] using hxy
    have heq := (hop (op (op x y) (op x y)) x).1 hrel
    simpa only [hop.op_self x] using heq
  · intro heq x y hxy
    have h1 : op (S.inv x) (S.inv y) = y := hop.rel_iff.mp hxy
    have hstep := heq (S.inv x) (S.inv y)
    rw [h1, hop.op_self y, hop.op_self (S.inv x), S.inv_inv x] at hstep
    exact hop.rel_iff.mpr hstep

/-- Symmetric reflexive 4-cycle adjacency on `Fin 4`: `x ~ y` iff `x = y` or
`y ≡ x ± 1 (mod 4)`. -/
def fin4CycleRel (x y : Fin 4) : Prop :=
  x = y ∨ (x.1 + 1) % 4 = y.1 ∨ (y.1 + 1) % 4 = x.1

/-- Antipodal involution `x ↦ x + 2 (mod 4)` on `Fin 4`. -/
def fin4CycleInv (x : Fin 4) : Fin 4 :=
  ⟨(x.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- Concrete 4-element symmetric, non-total directed relational system with involution on
`Fin 4`. -/
def fin4CycleRelSystem : DirectedRelSystemWithInv (Fin 4) where
  nonempty := ⟨0⟩
  rel := fin4CycleRel
  inv := fin4CycleInv
  rel_refl _ := Or.inl rfl
  upper_nonempty x y := by
    simp only [Set.Nonempty, mem_upperCone_iff, fin4CycleRel]
    fin_cases x <;> fin_cases y
    all_goals first
      | exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨1, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  lower_nonempty x y := by
    simp only [Set.Nonempty, mem_lowerCone_iff, fin4CycleRel]
    fin_cases x <;> fin_cases y
    all_goals first
      | exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨1, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  inv_antitone {x y} h := by
    dsimp [fin4CycleRel, fin4CycleInv] at h ⊢
    fin_cases x <;> fin_cases y <;> revert h <;> decide
  inv_inv x := by
    dsimp [fin4CycleInv]
    fin_cases x <;> decide

/-- Evaluation of `fin4CycleRelSystem.rel`. -/
@[simp]
lemma fin4CycleRelSystem_rel : fin4CycleRelSystem.rel = fin4CycleRel := rfl

/-- Evaluation of `fin4CycleRelSystem.inv`. -/
@[simp]
lemma fin4CycleRelSystem_inv : fin4CycleRelSystem.inv = fin4CycleInv := rfl

/-- `fin4CycleRelSystem.rel` is symmetric. -/
theorem fin4Cycle_symmetric :
    ∀ ⦃x y : Fin 4⦄, fin4CycleRelSystem.rel x y → fin4CycleRelSystem.rel y x := by
  intro x y h
  rw [fin4CycleRelSystem_rel] at h ⊢
  dsimp [fin4CycleRel] at h ⊢
  fin_cases x <;> fin_cases y <;> revert h <;> decide

/-- `fin4CycleRelSystem.rel` is not total (`0` and `2` are non-adjacent in $C_4$). -/
theorem fin4Cycle_not_total : ¬ ∀ x y : Fin 4, fin4CycleRelSystem.rel x y := fun h ↦ by
  have h02 : fin4CycleRel ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    simpa only [fin4CycleRelSystem_rel] using h ⟨0, by decide⟩ ⟨2, by decide⟩
  rcases h02 with h1 | h1 | h1 <;> cases h1

/-- Joint non-vacuity witness for `symmetric_iff_sheffer_eq`: any operation assigned to the
4-element symmetric cycle `fin4CycleRelSystem` satisfies ``. -/
theorem fin4Cycle_assigned_equ7 :
    ∀ x y : Fin 4,
      let op := assignedOp fin4CycleRelSystem
      op (op (op x y) (op x y)) x = op x x :=
  (symmetric_iff_sheffer_eq fin4CycleRelSystem
    (isAssignedShefferOp_assignedOp fin4CycleRelSystem)).mp fin4Cycle_symmetric

/-- Antisymmetry of $R$ in a directed relational system with involution `S` holds if and only if
`x | y = y'` and `y | x = x'` imply `x = y` for every assigned operation `op`
(`Theorem \ref{th4}(i)`). -/
theorem antisymmetric_iff_sheffer {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) :
    (∀ ⦃x y : A⦄, S.rel x y → S.rel y x → x = y) ↔
      ∀ x y : A, op x y = S.inv y → op y x = S.inv x → x = y := by
  constructor
  · intro hanti x y h1 h2
    have hxy' : S.rel (S.inv x) (S.inv y) := hop.rel_iff.mpr (by simpa only [S.inv_inv] using h1)
    have hyx' : S.rel (S.inv y) (S.inv x) := hop.rel_iff.mpr (by simpa only [S.inv_inv] using h2)
    have hyx : S.rel y x := S.rel_inv_inv_iff.mp hxy'
    have hxy : S.rel x y := S.rel_inv_inv_iff.mp hyx'
    exact hanti hxy hyx
  · intro h x y hxy hyx
    have h1 : op (S.inv x) (S.inv y) = y := hop.rel_iff.mp hxy
    have h2 : op (S.inv y) (S.inv x) = x := hop.rel_iff.mp hyx
    have hinv_eq : S.inv x = S.inv y :=
      h (S.inv x) (S.inv y) (by simpa only [S.inv_inv y] using h1)
        (by simpa only [S.inv_inv x] using h2)
    simpa only [S.inv_inv] using congrArg S.inv hinv_eq

/-- Equivalent form of `antisymmetric_iff_sheffer` expanding `y'` and `x'` as `y | y` and
`x | x`. -/
theorem antisymmetric_iff_sheffer_self {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) :
    (∀ ⦃x y : A⦄, S.rel x y → S.rel y x → x = y) ↔
      ∀ x y : A, op x y = op y y → op y x = op x x → x = y := by
  rw [antisymmetric_iff_sheffer S hop]
  simp only [hop.op_self]

/-- If an operation `op` assigned to `S` is commutative, then `S.rel` is antisymmetric
(`Theorem \ref{th4}(ii)`). -/
theorem antisymmetric_of_comm {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op)
    (hcomm : ∀ x y : A, op x y = op y x) :
    ∀ ⦃x y : A⦄, S.rel x y → S.rel y x → x = y := by
  refine (antisymmetric_iff_sheffer S hop).mpr fun x y h1 h2 ↦ ?_
  have hinv_eq : S.inv y = S.inv x := h1.symm.trans ((hcomm x y).trans h2)
  simpa only [S.inv_inv] using (congrArg S.inv hinv_eq).symm

/-- Transitivity of $R$ in a directed relational system with involution `S` holds if and only if
every assigned Sheffer operation `op` satisfies the right-associated identity
`x | ((((x | y) | (x | y)) | z) | (((x | y) | (x | y)) | z)) = ((x | y) | (x | y)) | z`. -/
theorem transitive_iff_sheffer_eq {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) :
    (∀ ⦃x y z : A⦄, S.rel x y → S.rel y z → S.rel x z) ↔
      ∀ x y z : A,
        let w := op (op (op x y) (op x y)) z
        op x (op w w) = w := by
  constructor
  · intro htrans x y z
    dsimp only
    have h1 : S.rel (S.inv x) (op x y) := (hop.mem_upperCone x y).1
    have h2 : S.rel (S.inv (S.inv (op x y))) (op (S.inv (op x y)) z) :=
      (hop.mem_upperCone (S.inv (op x y)) z).1
    rw [S.inv_inv] at h2
    have h12 : S.rel (S.inv x) (op (S.inv (op x y)) z) := htrans h1 h2
    have hrel : S.rel (S.inv x) (S.inv (S.inv (op (op (op x y) (op x y)) z))) := by
      simpa only [hop.op_self (op x y), S.inv_inv] using h12
    have heq := (hop x (S.inv (op (op (op x y) (op x y)) z))).1 hrel
    rw [S.inv_inv, ← hop.op_self (op (op (op x y) (op x y)) z)] at heq
    exact heq
  · intro heq x y z hxy hyz
    have h1 : op (S.inv x) (S.inv y) = y := hop.rel_iff.mp hxy
    have h2 : op (S.inv y) (S.inv z) = z := hop.rel_iff.mp hyz
    have hstep := heq (S.inv x) (S.inv y) (S.inv z)
    dsimp only at hstep
    rw [h1, hop.op_self y, h2, hop.op_self z] at hstep
    exact hop.rel_iff.mpr hstep

end ElementaryRelationalProperties

section BoundedAndComplemented

/-- A relational system with involution `S` together with elements `bot, top : A` is **bounded**
if `(bot, x) ∈ R` and `(x, top) ∈ R` for all `x : A`. -/
def IsBoundedRelSystem {A : Type*} (S : DirectedRelSystemWithInv A) (bot top : A) : Prop :=
  (∀ x : A, S.rel bot x) ∧ (∀ x : A, S.rel x top)

/-- Definitional unfolding of `IsBoundedRelSystem`. -/
theorem isBoundedRelSystem_def {A : Type*} (S : DirectedRelSystemWithInv A) (bot top : A) :
    IsBoundedRelSystem S bot top = ((∀ x : A, S.rel bot x) ∧ (∀ x : A, S.rel x top)) := rfl

/-- Characterization of `IsBoundedRelSystem`. -/
@[simp, grind =]
lemma isBoundedRelSystem_iff {A : Type*} (S : DirectedRelSystemWithInv A) (bot top : A) :
    IsBoundedRelSystem S bot top ↔ (∀ x : A, S.rel bot x) ∧ (∀ x : A, S.rel x top) :=
  Iff.rfl

/-- A relational system with involution `S` together with elements `bot, top : A` is
**complemented** if it is bounded, `U(x, x') = {top}` for every `x : A`, and `top = bot'`. -/
def IsComplementedRelSystem {A : Type*} (S : DirectedRelSystemWithInv A) (bot top : A) : Prop :=
  IsBoundedRelSystem S bot top ∧
    (∀ x : A, upperCone S.rel x (S.inv x) = {top}) ∧ top = S.inv bot

/-- Definitional unfolding of `IsComplementedRelSystem`. -/
theorem isComplementedRelSystem_def {A : Type*} (S : DirectedRelSystemWithInv A) (bot top : A) :
    IsComplementedRelSystem S bot top =
      (IsBoundedRelSystem S bot top ∧
        (∀ x : A, upperCone S.rel x (S.inv x) = {top}) ∧ top = S.inv bot) := rfl

/-- Characterization of `IsComplementedRelSystem`. -/
@[simp, grind =]
lemma isComplementedRelSystem_iff {A : Type*} {S : DirectedRelSystemWithInv A} {bot top : A} :
    IsComplementedRelSystem S bot top ↔
      IsBoundedRelSystem S bot top ∧
        (∀ x : A, upperCone S.rel x (S.inv x) = {top}) ∧ top = S.inv bot :=
  Iff.rfl

/-- In any complemented relational system with involution, $L(x, x') = \{\mathrm{bot}\}$
for every $x \in A$. -/
theorem IsComplementedRelSystem.lowerCone_inv_eq_singleton {A : Type*}
    {S : DirectedRelSystemWithInv A} {bot top : A}
    (hcomp : IsComplementedRelSystem S bot top) (x : A) :
    lowerCone S.rel x (S.inv x) = {bot} := by
  rw [S.lowerCone_eq x (S.inv x), S.inv_inv x]
  have hU : upperCone S.rel (S.inv x) x = {top} := by
    have h' := hcomp.2.1 (S.inv x)
    rwa [S.inv_inv x] at h'
  rw [hU, Set.image_singleton, hcomp.2.2, S.inv_inv bot]

/-- Characterization of boundedness via Sheffer identities: `S` is bounded by `bot, top` if and
only if `(bot | bot) | x = x | x` and `x | (top | top) = top` for all `x : A`. -/
theorem isBoundedRelSystem_iff_sheffer {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) (bot top : A) :
    IsBoundedRelSystem S bot top ↔
      (∀ x : A, op (op bot bot) x = op x x) ∧ (∀ x : A, op x (op top top) = top) := by
  simp only [isBoundedRelSystem_iff, hop.op_self]
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have hrel : S.rel bot (S.inv x) := hbot (S.inv x)
      simpa only [S.inv_inv x] using hop.rel_iff.mp hrel
    · have hrel : S.rel (S.inv x) top := htop (S.inv x)
      simpa only [S.inv_inv x] using hop.rel_iff.mp hrel
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have heq := h1 (S.inv x)
      rw [S.inv_inv x] at heq
      exact hop.rel_iff.mpr (by simpa only [S.inv_inv x] using heq)
    · have heq := h2 (S.inv x)
      exact hop.rel_iff.mpr (by simpa only [S.inv_inv x] using heq)

/-- Characterization of complementedness via Sheffer identities and quasi-identities:
`IsComplementedRelSystem S bot top` holds iff `(S, bot, top)` is bounded, `bot | bot = top`,
and `x | (y | y) = y ∧ (x | x) | (y | y) = y → y = top` for all `x, y : A`. -/
theorem isComplementedRelSystem_iff_sheffer {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) (bot top : A) :
    IsComplementedRelSystem S bot top ↔
      IsBoundedRelSystem S bot top ∧ op bot bot = top ∧
        ∀ x y : A, op x (op y y) = y → op (op x x) (op y y) = y → y = top := by
  simp only [isComplementedRelSystem_iff, hop.op_self]
  constructor
  · rintro ⟨hbnd, hU, htop⟩
    refine ⟨hbnd, htop.symm, fun x y hxy hx'y ↦ ?_⟩
    have hyU : y ∈ upperCone S.rel x (S.inv x) := by
      rw [mem_upperCone_iff]
      have hx : S.rel x y := hop.rel_iff.mpr hx'y
      have hx' : S.rel (S.inv x) y :=
        hop.rel_iff.mpr (by simpa only [S.inv_inv x] using hxy)
      exact ⟨hx, hx'⟩
    rw [hU x, Set.mem_singleton_iff] at hyU
    exact hyU
  · rintro ⟨hbnd, hbot, hq⟩
    refine ⟨hbnd, fun x ↦ ?_, hbot.symm⟩
    ext y
    simp only [mem_upperCone_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hx'⟩
      have hxy : op x (S.inv y) = y := by
        simpa only [S.inv_inv x] using hop.rel_iff.mp hx'
      have hx'y : op (S.inv x) (S.inv y) = y := hop.rel_iff.mp hx
      exact hq x y hxy hx'y
    · rintro rfl
      exact ⟨hbnd.2 x, hbnd.2 (S.inv x)⟩

/-- Joint non-vacuity witness: the two-element Boolean algebra `Bool` forms a complemented
relational system with involution under `(≤, !, false, true)`. -/
theorem bool_isComplementedRelSystem :
    IsComplementedRelSystem (DirectedRelSystemWithInv.ofInvolutionLattice Bool) false true := by
  refine ⟨⟨fun _ ↦ Bool.false_le _, fun _ ↦ Bool.le_true _⟩, fun x ↦ ?_, rfl⟩
  ext y
  simp only [mem_upperCone_iff, Set.mem_singleton_iff]
  change (x ≤ y ∧ xᶜ ≤ y) ↔ y = true
  cases x <;> cases y <;> decide

end BoundedAndComplemented

section CongruenceDistributivity

open FirstOrder FirstOrder.Language CategoryTheory

/-- Binary operation symbols for `shefferLanguage`. -/
inductive ShefferFn : ℕ → Type
  /-- The unique binary Sheffer operation symbol. -/
  | stroke : ShefferFn 2

/-- The first-order algebraic language with a single binary function symbol representing the
Sheffer operation `|`. -/
def shefferLanguage : FirstOrder.Language.{0, 0} :=
  ⟨ShefferFn, fun _ ↦ Empty⟩

/-- `shefferLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicShefferLanguage : shefferLanguage.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty Empty)

/-- The unique binary function symbol of `shefferLanguage`. -/
def shefferOp : shefferLanguage.Functions 2 := ShefferFn.stroke

/-- Binary Sheffer term constructor `t₁ | t₂` over `shefferLanguage`. -/
def shefferStrokeTerm {α : Type*} (t₁ t₂ : shefferLanguage.Term α) :
    shefferLanguage.Term α :=
  Term.func shefferOp (Fin.cases t₁ fun _ ↦ t₂)

/-- Every `ShefferGroupoid A` canonically carries a `shefferLanguage.Structure A`. -/
@[instance_reducible]
def shefferGroupoid_instStructure (A : Type*) [ShefferGroupoid A] :
    shefferLanguage.Structure A where
  funMap f x := match f with
    | .stroke => ShefferGroupoid.stroke (x 0) (x 1)
  RelMap r _ := Empty.elim r

/-- Evaluation of `shefferOp` in `shefferGroupoid_instStructure A`. -/
@[simp, grind =]
lemma funMap_shefferOp {A : Type*} [ShefferGroupoid A] (x : Fin 2 → A) :
    @Structure.funMap shefferLanguage A (shefferGroupoid_instStructure A) 2 shefferOp x =
      ShefferGroupoid.stroke (x 0) (x 1) :=
  rfl

/-- Evaluation of `shefferStrokeTerm t₁ t₂` in any `shefferLanguage.Structure A`. -/
@[simp, grind =]
lemma realize_shefferStrokeTerm {A : Type*} [shefferLanguage.Structure A] {α : Type*}
    (t₁ t₂ : shefferLanguage.Term α) (v : α → A) :
    (shefferStrokeTerm t₁ t₂).realize v =
      Structure.funMap (L := shefferLanguage) shefferOp
        ![t₁.realize v, t₂.realize v] := by
  simp only [shefferStrokeTerm, Term.realize_func]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The finite set of four equational axioms defining the variety of Sheffer groupoids satisfying
`(x | y) | (x | x) ≈ (x | x) | (x | y)` and `(x | y) | (y | y) ≈ (y | y) | (x | y)`:
1. `(x₀ | x₁) | (x₀ | x₀) ≈ x₀`,
2. `(x₀ | x₁) | (x₁ | x₁) ≈ x₁`,
3. `(x₀ | x₁) | (x₀ | x₀) ≈ (x₀ | x₀) | (x₀ | x₁)`,
4. `(x₀ | x₁) | (x₁ | x₁) ≈ (x₁ | x₁) | (x₀ | x₁)`. -/
def shefferDistFinEquations : Set shefferLanguage.FinEquation :=
  { ⟨2, shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 1))
        (shefferStrokeTerm (Term.var 0) (Term.var 0)), Term.var 0⟩,
    ⟨2, shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 1))
        (shefferStrokeTerm (Term.var 1) (Term.var 1)), Term.var 1⟩,
    ⟨2, shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 1))
        (shefferStrokeTerm (Term.var 0) (Term.var 0)),
      shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 0))
        (shefferStrokeTerm (Term.var 0) (Term.var 1))⟩,
    ⟨2, shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 1))
        (shefferStrokeTerm (Term.var 1) (Term.var 1)),
      shefferStrokeTerm (shefferStrokeTerm (Term.var 1) (Term.var 1))
        (shefferStrokeTerm (Term.var 0) (Term.var 1))⟩ }

/-- The equational variety `shefferDistVariety` of all `shefferLanguage`-structures satisfying the
Sheffer identities together with `(x | y) | (x | x) ≈ (x | x) | (x | y)` and
`(x | y) | (y | y) ≈ (y | y) | (x | y)`. -/
def shefferDistVariety.{w} : Set (Bundled.{w} shefferLanguage.Structure) :=
  modelsFinEquations shefferDistFinEquations

/-- `shefferDistVariety` is an equational variety (`FirstOrder.Language.IsEquationalVariety`). -/
theorem isEquationalVariety_shefferDistVariety.{w} :
    IsEquationalVariety (shefferDistVariety.{w}) :=
  isEquationalVariety_modelsFinEquations shefferDistFinEquations

/-- Characterization of membership in `shefferDistVariety`. -/
theorem mem_shefferDistVariety_iff {A : Type*} [shefferLanguage.Structure A] :
    Bundled.of (c := shefferLanguage.Structure) A ∈ shefferDistVariety ↔
      let op := fun x y : A ↦ Structure.funMap (L := shefferLanguage) shefferOp ![x, y]
      (∀ x y : A, op (op x y) (op x x) = x) ∧
      (∀ x y : A, op (op x y) (op y y) = y) ∧
      (∀ x y : A, op (op x y) (op x x) = op (op x x) (op x y)) ∧
      (∀ x y : A, op (op x y) (op y y) = op (op y y) (op x y)) := by
  simp only [shefferDistVariety, mem_modelsFinEquations_iff, shefferDistFinEquations,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, satisfiesEquation_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have := h1 ![x, y]
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] using this
    · have := h2 ![x, y]
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] using this
    · have := h3 ![x, y]
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] using this
    · have := h4 ![x, y]
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] using this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · have hv := h1 (v 0) (v 1)
      have hsub : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue, hsub] using hv
    · have hv := h2 (v 0) (v 1)
      have hsub : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue, hsub] using hv
    · have hv := h3 (v 0) (v 1)
      have hsub : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue, hsub] using hv
    · have hv := h4 (v 0) (v 1)
      have hsub : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
      simpa only [realize_shefferStrokeTerm, Term.realize_var, Fin.isValue, hsub] using hv

/-- Every commutative `ShefferGroupoid` belongs to `shefferDistVariety`. -/
theorem shefferGroupoid_mem_shefferDistVariety_of_comm {A : Type*} [ShefferGroupoid A]
    (hcomm : ∀ x y : A, ShefferGroupoid.stroke x y = ShefferGroupoid.stroke y x) :
    @Bundled.of shefferLanguage.Structure A (shefferGroupoid_instStructure A) ∈
      shefferDistVariety := by
  let _ := shefferGroupoid_instStructure A
  rw [mem_shefferDistVariety_iff]
  have hop : ∀ x y : A, Structure.funMap (L := shefferLanguage) shefferOp ![x, y] =
      ShefferGroupoid.stroke x y := fun _ _ ↦ rfl
  simp only [hop]
  exact ⟨ShefferGroupoid.stroke_self_left, ShefferGroupoid.stroke_self_right,
    fun x y ↦ hcomm _ _, fun x y ↦ hcomm _ _⟩

/-- Every Boolean algebra equipped with `booleanAlgebraShefferJoin_groupoid` belongs to
`shefferDistVariety`, witnessing non-vacuous inhabitation of the variety. -/
theorem booleanAlgebra_mem_shefferDistVariety (B : Type*) [BooleanAlgebra B] :
    @Bundled.of shefferLanguage.Structure B
        (@shefferGroupoid_instStructure B (booleanAlgebraShefferJoin_groupoid B)) ∈
      shefferDistVariety :=
  @shefferGroupoid_mem_shefferDistVariety_of_comm B (booleanAlgebraShefferJoin_groupoid B)
    fun x y ↦ sup_comm xᶜ yᶜ

/-- Sharpness witness: the four-element non-commutative Sheffer groupoid `Ex1` does not belong to
`shefferDistVariety` because `(a | b) | (a | a) = c | a = a ≠ d = a | c = (a | a) | (a | b)`
violates ``. -/
theorem ex1_not_mem_shefferDistVariety :
    @Bundled.of shefferLanguage.Structure Ex1 (shefferGroupoid_instStructure Ex1) ∉
      shefferDistVariety := by
  intro h
  let _ := shefferGroupoid_instStructure Ex1
  have h3 := (mem_shefferDistVariety_iff.mp h).2.2.1 Ex1.a Ex1.b
  change Ex1.stroke (Ex1.stroke Ex1.a Ex1.b) (Ex1.stroke Ex1.a Ex1.a) =
    Ex1.stroke (Ex1.stroke Ex1.a Ex1.a) (Ex1.stroke Ex1.a Ex1.b) at h3
  cases h3

/-- Length-`2` Jónsson term sequence `(x₀, m(x₀, x₁, x₂), x₂)` over `shefferLanguage` where
$m(x, y, z) := ((x \mid y) \mid (x \mid z))' \mid (y \mid z)$ and $t' := t \mid t$. -/
def shefferDistJonssonTerms : Fin 3 → shefferLanguage.Term (Fin 3)
  | 0 => Term.var 0
  | 1 =>
    let t : shefferLanguage.Term (Fin 3) :=
      shefferStrokeTerm (shefferStrokeTerm (Term.var 0) (Term.var 1))
        (shefferStrokeTerm (Term.var 0) (Term.var 2))
    shefferStrokeTerm (shefferStrokeTerm t t) (shefferStrokeTerm (Term.var 1) (Term.var 2))
  | 2 => Term.var 2

/-- Every structure `A` in `shefferDistVariety` satisfies the Jónsson identities for
`shefferDistJonssonTerms`. -/
theorem isJonssonTermSeqOn_shefferDist (A : Bundled shefferLanguage.Structure)
    (hA : A ∈ shefferDistVariety) :
    IsJonssonTermSeqOn shefferLanguage A shefferDistJonssonTerms := by
  have hlaws := (mem_shefferDistVariety_iff (A := A)).mp hA
  set op : A → A → A := fun x y ↦ Structure.funMap (L := shefferLanguage) shefferOp ![x, y]
  rcases hlaws with ⟨he1, he2, he3, he9⟩
  have hidem : ∀ u : A, op (op u u) (op u u) = u := fun u ↦ he1 u u
  have hm_eval : ∀ x y z : A,
      (shefferDistJonssonTerms 1).realize ![x, y, z] =
        op (op (op (op x y) (op x z)) (op (op x y) (op x z))) (op y z) := fun x y z ↦ by
    simp only [shefferDistJonssonTerms, realize_shefferStrokeTerm, Term.realize_var,
      Fin.isValue]
    rfl
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i x y ↦ ?_, fun i hi x z ↦ ?_,
    fun i hi x z ↦ ?_⟩
  · fin_cases i
    · rfl
    · change (shefferDistJonssonTerms 1).realize ![x, y, x] = x
      rw [hm_eval]
      have hidem_mid : op (op (op x y) (op x x)) (op (op x y) (op x x)) = op x x := by
        rw [he1 x y]
      rw [hidem_mid, ← he9 y x, he2 y x]
    · rfl
  · fin_cases i
    · change (shefferDistJonssonTerms 0).realize ![x, x, z] =
        (shefferDistJonssonTerms 1).realize ![x, x, z]
      rw [show (shefferDistJonssonTerms 0).realize ![x, x, z] = x from rfl, hm_eval]
      have hmid : op (op (op x x) (op x z)) (op (op x x) (op x z)) = op x x := by
        rw [← he3 x z, he1 x z]
      rw [hmid, ← he3 x z, he1 x z]
    · exact (Nat.not_even_one hi).elim
  · fin_cases i
    · exact (Nat.not_odd_zero hi).elim
    · change (shefferDistJonssonTerms 1).realize ![x, z, z] =
        (shefferDistJonssonTerms 2).realize ![x, z, z]
      rw [hm_eval, hidem (op x z), he2 x z]
      rfl

/-- The equational variety `shefferDistVariety` of Sheffer groupoids satisfying
`(x | y) | (x | x) = (x | x) | (x | y)` and `(x | y) | (y | y) = (y | y) | (x | y)`
(which contains all commutative Sheffer groupoids) is congruence distributive. -/
theorem isCongruenceDistributiveClass_shefferDistVariety.{w} :
    IsCongruenceDistributiveClass (shefferDistVariety.{w}) :=
  (IsEquationalVariety.isCongruenceDistributiveClass_iff
    isEquationalVariety_shefferDistVariety.{w}).mpr
    ⟨2, shefferDistJonssonTerms, isJonssonTermSeqOn_shefferDist⟩

end CongruenceDistributivity

end Papers.arxiv_2101_12079
