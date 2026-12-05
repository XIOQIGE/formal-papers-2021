module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Artamonov, Sucheta Chakrabarti,
   Sharwan K. Tiwari, V. T. Markov, "Algebraic Properties of Subquasigroups and Construction of
   Cryptographically Suitable Finite Quasigroups", arXiv:2112.05516v1,
   https://arxiv.org/abs/2112.05516v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Subquasigroup
public import PaperLib.Algebra.TQuasigroup.Basic
public import PaperLib.Algebra.Universal.MaltsevCompleteness

import Mathlib.Tactic.Abel

/-!
# Preliminaries on Quasigroups, Latin Squares, Isotopy, and Polynomial Completeness

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of the
preliminary definitions and foundational theorem in Section 2 (`Preliminaries`) of V. A. Artamonov,
Sucheta Chakrabarti, Sharwan K. Tiwari, and V. T. Markov, *"Algebraic Properties of
Subquasigroups and Construction of Cryptographically Suitable Finite Quasigroups"*,
`arXiv:2112.05516` (`2021-12-10`).

## Main declarations

- `Papers.«arxiv-2112.05516».IsQuasigroupIdentities`,
  `Papers.«arxiv-2112.05516».ofQuasigroupIdentities`,
  `Papers.«arxiv-2112.05516».quasigroup_variety_identities`,
  `Papers.«arxiv-2112.05516».isQuasigroupIdentities_iff_unique_solutions`,
  `Papers.«arxiv-2112.05516».isLeftRightQuasigroup_iff_exists_isQuasigroupIdentities`,
  `Papers.«arxiv-2112.05516».quasigroup_unique_solutions_iff`:
  unique-solution definition and three-operation equational variety characterization of quasigroups.
- `Papers.«arxiv-2112.05516».quasigroupLatinSquare`, `Papers.«arxiv-2112.05516».rowPerm`,
  `Papers.«arxiv-2112.05516».colPerm`, `Papers.«arxiv-2112.05516».indexedLatinSquare`:
  Latin square representation of a quasigroup and its row (`\sigma_i`) and column (`\tau_j`)
  permutations.
- `Papers.«arxiv-2112.05516».IsIsotope`, `Papers.«arxiv-2112.05516».isotopism_isotopicMap`,
  `Papers.«arxiv-2112.05516».isIsotope_iff_nonempty_isotopism`:
  quasigroup isotopy `x * y = \pi(\pi_1^{-1}(x) \cdot \pi_2^{-1}(y))`, Latin-square entry
  transformation, and equivalence with `Quasigroup.Isotopism`.
- `Papers.«arxiv-2112.05516».multGroup`, `Papers.«arxiv-2112.05516».innerMultGroup`,
  `Papers.«arxiv-2112.05516».innerMultGroup_le_multGroup`,
  `Papers.«arxiv-2112.05516».multGroup_eq_closure`,
  `Papers.«arxiv-2112.05516».innerMultGroup_eq_closure`:
  the multiplication group `\mathrm{Mult}(Q)` and its subgroup `G(Q)`.
- `Papers.«arxiv-2112.05516».IsAffineQuasigroup`,
  `Papers.«arxiv-2112.05516».IsAffineFiniteQuasigroup`,
  `Papers.«arxiv-2112.05516».isAffineQuasigroup_iff_isTQuasigroup`:
  affine finite quasigroups and equivalence with `Quasigroup.IsTQuasigroup`.
- `Papers.«arxiv-2112.05516».quasigroupCongruenceOrderIso`,
  `Papers.«arxiv-2112.05516».isSimple_iff_isSimpleStructure`,
  `Papers.«arxiv-2112.05516».isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup`:
  order isomorphism between `Quasigroup.Congruence Q` and
  `FirstOrder.Language.quasigroupLanguage.Congruence Q`, simplicity equivalence, and the
  Artamonov--Hagemann--Herrmann polynomial completeness theorem for finite nontrivial quasigroups.

## Source correspondence

Section `Preliminaries` in
`ConstructionOfCryptographicallySuitableQuasigroups.tex`:
- Unique-solution definition and variety identities: `IsQuasigroupIdentities`,
  `ofQuasigroupIdentities`, `quasigroup_variety_identities`,
  `isQuasigroupIdentities_iff_unique_solutions`,
  `isLeftRightQuasigroup_iff_exists_isQuasigroupIdentities`, `quasigroup_unique_solutions_iff`.
- Latin square and left/right multiplication permutations: `quasigroupLatinSquare`, `rowPerm`,
  `colPerm`, `quasigroupLatinSquare_rowEquiv`, `quasigroupLatinSquare_colEquiv`,
  `indexedLatinSquare`.
- Isotopy of quasigroup operations and Latin squares: `IsIsotope`, `isotopicMap_mul_eq`,
  `isIsotope_isotopicMap`, `isotopism_isotopicMap`, `isotopic_isotopicMap`,
  `isIsotope_iff_nonempty_isotopism`, `indexedLatinSquare_isotopicMap`, `isotope_mul_eq`.
- Multiplication group `\mathrm{Mult}(Q)` and `G(Q)`: `multGroup`, `innerMultGroup`,
  `innerMultGroup_le_multGroup`, `multGroup_eq_closure`, `multGroup_eq_closure_of_surjective`,
  `multGroup_eq_closure_fin`, `innerMultGroup_eq_closure`,
  `innerMultGroup_eq_closure_of_surjective`, `innerMultGroup_eq_closure_fin`,
  `leftMulPerm_mul_inv_mem_innerMultGroup`, `rightMulPerm_mul_inv_mem_innerMultGroup`.
- Affine finite quasigroups: `IsAffineQuasigroup`, `IsAffineFiniteQuasigroup`,
  `isAffineQuasigroup_iff_isTQuasigroup`, `isAffineFiniteQuasigroup_iff_isTQuasigroup`.
- Simple quasigroups and polynomial completeness: `quasigroupCongruenceOrderIso`,
  `isSimple_iff_isSimpleStructure`, `isSimple_iff_isSimpleStructure_binLanguage`,
  `isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup`,
  `isPolynomiallyComplete_iff_isSimple_and_not_isAffineQuasigroup`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05516

/-! ### Quasigroup Variety Identities and Unique Solutions -/

section QuasigroupVariety

/-- The four equational identities defining the variety of quasigroups with multiplication `*`,
left division `ldiv` (`\`), and right division `rdiv` (`/`):
`(x * y) / y = x`, `(x / y) * y = x`, `x \ (x * y) = y`, and `x * (x \ y) = y`. -/
def IsQuasigroupIdentities (Q : Type*) [Mul Q] (ldiv rdiv : Q → Q → Q) : Prop :=
  (∀ x y : Q, rdiv (x * y) y = x) ∧
    (∀ x y : Q, rdiv x y * y = x) ∧
    (∀ x y : Q, ldiv x (x * y) = y) ∧
    (∀ x y : Q, x * ldiv x y = y)

/-- Definitional unfolding of `IsQuasigroupIdentities`. -/
theorem isQuasigroupIdentities_def (Q : Type*) [Mul Q] (ldiv rdiv : Q → Q → Q) :
    IsQuasigroupIdentities Q ldiv rdiv =
      ((∀ x y : Q, rdiv (x * y) y = x) ∧
        (∀ x y : Q, rdiv x y * y = x) ∧
        (∀ x y : Q, ldiv x (x * y) = y) ∧
        (∀ x y : Q, x * ldiv x y = y)) :=
  rfl

/-- Equational characterization of `IsQuasigroupIdentities`. -/
@[simp, grind =]
theorem isQuasigroupIdentities_iff {Q : Type*} [Mul Q] (ldiv rdiv : Q → Q → Q) :
    IsQuasigroupIdentities Q ldiv rdiv ↔
      (∀ x y : Q, rdiv (x * y) y = x) ∧
        (∀ x y : Q, rdiv x y * y = x) ∧
        (∀ x y : Q, ldiv x (x * y) = y) ∧
        (∀ x y : Q, x * ldiv x y = y) :=
  Iff.rfl

/-- Construct a `Quasigroup Q` sharing the existing `Mul Q` instance from division operations
satisfying `IsQuasigroupIdentities`. -/
@[instance_reducible]
def ofQuasigroupIdentities {Q : Type*} [Mul Q] {ldiv rdiv : Q → Q → Q}
    (h : IsQuasigroupIdentities Q ldiv rdiv) : Quasigroup Q where
  ldiv := ldiv
  rdiv := rdiv
  mul_ldiv_cancel := h.2.2.2
  ldiv_mul_cancel := h.2.2.1
  rdiv_mul_cancel := h.2.1
  mul_rdiv_cancel := h.1

/-- Left division of `ofQuasigroupIdentities h` agrees with `ldiv`. -/
@[simp]
theorem ofQuasigroupIdentities_ldiv {Q : Type*} [Mul Q] {ldiv rdiv : Q → Q → Q}
    (h : IsQuasigroupIdentities Q ldiv rdiv) (x y : Q) :
    @Quasigroup.ldiv Q (ofQuasigroupIdentities h) x y = ldiv x y :=
  rfl

/-- Right division of `ofQuasigroupIdentities h` agrees with `rdiv`. -/
@[simp]
theorem ofQuasigroupIdentities_rdiv {Q : Type*} [Mul Q] {ldiv rdiv : Q → Q → Q}
    (h : IsQuasigroupIdentities Q ldiv rdiv) (x y : Q) :
    @Quasigroup.rdiv Q (ofQuasigroupIdentities h) x y = rdiv x y :=
  rfl

/-- Every quasigroup satisfies the four defining identities of the variety of quasigroups. -/
theorem quasigroup_variety_identities (Q : Type*) [Quasigroup Q] :
    IsQuasigroupIdentities Q Quasigroup.ldiv Quasigroup.rdiv :=
  ⟨Quasigroup.mul_rdiv_cancel, Quasigroup.rdiv_mul_cancel,
    Quasigroup.ldiv_mul_cancel, Quasigroup.mul_ldiv_cancel⟩

/-- On a magma `(Q, *)`, operations `ldiv` and `rdiv` satisfy the four quasigroup identities if
and only if `ldiv a b` is the unique solution to `a * x = b` and `rdiv b a` is the unique solution
to `y * a = b` for all `a, b : Q`. -/
theorem isQuasigroupIdentities_iff_unique_solutions {Q : Type*} [Mul Q] (ldiv rdiv : Q → Q → Q) :
    IsQuasigroupIdentities Q ldiv rdiv ↔
      ∀ a b : Q,
        (a * ldiv a b = b ∧ ∀ x : Q, a * x = b → x = ldiv a b) ∧
        (rdiv b a * a = b ∧ ∀ y : Q, y * a = b → y = rdiv b a) := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩ a b
    refine ⟨⟨h4 a b, fun x hx ↦ ?_⟩, ⟨h2 b a, fun y hy ↦ ?_⟩⟩
    · rw [← hx, h3 a x]
    · rw [← hy, h1 y a]
  · intro h
    refine ⟨fun x y ↦ ((h y (x * y)).2.2 x rfl).symm, fun x y ↦ (h y x).2.1,
      fun x y ↦ ((h x (x * y)).1.2 y rfl).symm, fun x y ↦ (h x y).1.1⟩

/-- A magma `(Q, *)` satisfies unique solvability of `a * x = b` and `y * a = b` if and only if
it admits left and right division operations satisfying the four quasigroup identities. -/
theorem isLeftRightQuasigroup_iff_exists_isQuasigroupIdentities (Q : Type*) [Mul Q] :
    (Quasigroup.IsLeftQuasigroup Q ∧ Quasigroup.IsRightQuasigroup Q) ↔
      ∃ ldiv rdiv : Q → Q → Q, IsQuasigroupIdentities Q ldiv rdiv := by
  constructor
  · rintro ⟨hL, hR⟩
    let inst : Quasigroup Q := Quasigroup.ofLeftRight hL hR
    exact ⟨@Quasigroup.ldiv Q inst, @Quasigroup.rdiv Q inst, @quasigroup_variety_identities Q inst⟩
  · rintro ⟨ldiv, rdiv, h⟩
    let inst : Quasigroup Q := ofQuasigroupIdentities h
    exact ⟨@Quasigroup.isLeftQuasigroup Q inst, @Quasigroup.isRightQuasigroup Q inst⟩

/-- In a quasigroup `Q`, for all `a, b : Q`, `a * x = b` holds iff `x = ldiv a b`, and
`y * a = b` holds iff `y = rdiv b a`. -/
theorem quasigroup_unique_solutions_iff (Q : Type*) [Quasigroup Q] (a b : Q) :
    (∀ x : Q, a * x = b ↔ x = Quasigroup.ldiv a b) ∧
      (∀ y : Q, y * a = b ↔ y = Quasigroup.rdiv b a) := by
  have h := (isQuasigroupIdentities_iff_unique_solutions Quasigroup.ldiv Quasigroup.rdiv).mp
    (quasigroup_variety_identities Q) a b
  exact ⟨fun x ↦ ⟨h.1.2 x, fun hx ↦ hx ▸ h.1.1⟩, fun y ↦ ⟨h.2.2 y, fun hy ↦ hy ▸ h.2.1⟩⟩

end QuasigroupVariety

/-! ### Latin Square Representation and Row/Column Permutations -/

section LatinSquareAndPerms

/-- The multiplication table of a quasigroup `Q` packaged as a `LatinSquare Q`. -/
def quasigroupLatinSquare (Q : Type*) [Quasigroup Q] : LatinSquare Q :=
  Quasigroup.toLatinSquare Q

/-- Definitional unfolding of `quasigroupLatinSquare`. -/
theorem quasigroupLatinSquare_def (Q : Type*) [Quasigroup Q] :
    quasigroupLatinSquare Q = Quasigroup.toLatinSquare Q :=
  rfl

/-- Evaluating `quasigroupLatinSquare Q` at `(x, y)` yields `x * y`. -/
@[simp, grind =]
theorem quasigroupLatinSquare_apply (Q : Type*) [Quasigroup Q] (x y : Q) :
    quasigroupLatinSquare Q x y = x * y :=
  rfl

/-- Left multiplication permutation `σ_i(y) = i * y` induced by row `i` of `Q`. -/
def rowPerm (Q : Type*) [Quasigroup Q] (i : Q) : Equiv.Perm Q :=
  Quasigroup.leftMulPerm i

/-- Definitional unfolding of `rowPerm`. -/
theorem rowPerm_def (Q : Type*) [Quasigroup Q] (i : Q) :
    rowPerm Q i = Quasigroup.leftMulPerm i :=
  rfl

/-- Evaluating `rowPerm Q i` at `y` yields `i * y`. -/
@[simp, grind =]
theorem rowPerm_apply (Q : Type*) [Quasigroup Q] (i y : Q) :
    rowPerm Q i y = i * y :=
  rfl

/-- Evaluating `(rowPerm Q i).symm` at `y` yields `Quasigroup.ldiv i y`. -/
@[simp, grind =]
theorem rowPerm_symm_apply (Q : Type*) [Quasigroup Q] (i y : Q) :
    (rowPerm Q i).symm y = Quasigroup.ldiv i y :=
  rfl

/-- Evaluating `(rowPerm Q i)⁻¹` at `y` yields `Quasigroup.ldiv i y`. -/
theorem rowPerm_inv_apply (Q : Type*) [Quasigroup Q] (i y : Q) :
    (rowPerm Q i)⁻¹ y = Quasigroup.ldiv i y :=
  rfl

/-- Right multiplication permutation `τ_j(x) = x * j` induced by column `j` of `Q`. -/
def colPerm (Q : Type*) [Quasigroup Q] (j : Q) : Equiv.Perm Q :=
  Quasigroup.rightMulPerm j

/-- Definitional unfolding of `colPerm`. -/
theorem colPerm_def (Q : Type*) [Quasigroup Q] (j : Q) :
    colPerm Q j = Quasigroup.rightMulPerm j :=
  rfl

/-- Evaluating `colPerm Q j` at `x` yields `x * j`. -/
@[simp, grind =]
theorem colPerm_apply (Q : Type*) [Quasigroup Q] (j x : Q) :
    colPerm Q j x = x * j :=
  rfl

/-- Evaluating `(colPerm Q j).symm` at `x` yields `Quasigroup.rdiv x j`. -/
@[simp, grind =]
theorem colPerm_symm_apply (Q : Type*) [Quasigroup Q] (j x : Q) :
    (colPerm Q j).symm x = Quasigroup.rdiv x j :=
  rfl

/-- Evaluating `(colPerm Q j)⁻¹` at `x` yields `Quasigroup.rdiv x j`. -/
theorem colPerm_inv_apply (Q : Type*) [Quasigroup Q] (j x : Q) :
    (colPerm Q j)⁻¹ x = Quasigroup.rdiv x j :=
  rfl

/-- The `i`-th row equivalence of `quasigroupLatinSquare Q` coincides with `rowPerm Q i`. -/
theorem quasigroupLatinSquare_rowEquiv (Q : Type*) [Quasigroup Q] (i : Q) :
    (quasigroupLatinSquare Q).rowEquiv i = rowPerm Q i :=
  Equiv.ext fun _ ↦ rfl

/-- The `j`-th column equivalence of `quasigroupLatinSquare Q` coincides with `colPerm Q j`. -/
theorem quasigroupLatinSquare_colEquiv (Q : Type*) [Quasigroup Q] (j : Q) :
    (quasigroupLatinSquare Q).colEquiv j = colPerm Q j :=
  Equiv.ext fun _ ↦ rfl

/-- Given an enumeration `x : Fin n ≃ Q` of a finite quasigroup of order `n`, the `n × n`
Latin square on `Fin n` whose `(i, j)` entry encodes `x i * x j`. -/
def indexedLatinSquare {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q) :
    LatinSquare (Fin n) where
  toFun i j := x.symm (x i * x j)
  row_bijective i := x.symm.bijective.comp ((rowPerm Q (x i)).bijective.comp x.bijective)
  col_bijective j := x.symm.bijective.comp ((colPerm Q (x j)).bijective.comp x.bijective)

/-- Decoding entry `(i, j)` of `indexedLatinSquare x` via `x` recovers `x i * x j`. -/
@[simp, grind =]
theorem indexedLatinSquare_apply {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q)
    (i j : Fin n) : x (indexedLatinSquare x i j) = x i * x j :=
  x.apply_symm_apply _

/-- The `i`-th row permutation of `indexedLatinSquare x` is conjugate via `x` to
`rowPerm Q (x i)`. -/
theorem indexedLatinSquare_rowEquiv {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q)
    (i : Fin n) :
    (indexedLatinSquare x).rowEquiv i = (x.trans (rowPerm Q (x i))).trans x.symm :=
  Equiv.ext fun _ ↦ rfl

/-- The `j`-th column permutation of `indexedLatinSquare x` is conjugate via `x` to
`colPerm Q (x j)`. -/
theorem indexedLatinSquare_colEquiv {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q)
    (j : Fin n) :
    (indexedLatinSquare x).colEquiv j = (x.trans (colPerm Q (x j))).trans x.symm :=
  Equiv.ext fun _ ↦ rfl

end LatinSquareAndPerms

/-! ### Isotopy of Quasigroups -/

section Isotopy

/-- Given two quasigroup structures `inst₁` and `inst₂` on a set `Q`, `inst₂` is an isotope of
`inst₁` if there exist permutations `π, π₁, π₂ : Equiv.Perm Q` such that
`inst₂.mul x y = π (inst₁.mul (π₁⁻¹ x) (π₂⁻¹ y))` for all `x, y : Q`. -/
def IsIsotope {Q : Type*} (inst₁ inst₂ : Quasigroup Q) : Prop :=
  ∃ π π₁ π₂ : Equiv.Perm Q, ∀ x y : Q,
    inst₂.mul x y = π (inst₁.mul (π₁⁻¹ x) (π₂⁻¹ y))

/-- Definitional unfolding of `IsIsotope`. -/
theorem isIsotope_def {Q : Type*} (inst₁ inst₂ : Quasigroup Q) :
    IsIsotope inst₁ inst₂ =
      ∃ π π₁ π₂ : Equiv.Perm Q, ∀ x y : Q,
        inst₂.mul x y = π (inst₁.mul (π₁⁻¹ x) (π₂⁻¹ y)) :=
  rfl

/-- Characterization of `IsIsotope inst₁ inst₂`. -/
@[simp, grind =]
theorem isIsotope_iff {Q : Type*} {inst₁ inst₂ : Quasigroup Q} :
    IsIsotope inst₁ inst₂ ↔
      ∃ π π₁ π₂ : Equiv.Perm Q, ∀ x y : Q,
        inst₂.mul x y = π (inst₁.mul (π₁⁻¹ x) (π₂⁻¹ y)) :=
  Iff.rfl

/-- Multiplication in `Quasigroup.isotopicMap Q π₁ π₂ π` matches `π (π₁⁻¹ x * π₂⁻¹ y)`. -/
theorem isotopicMap_mul_eq (Q : Type*) [inst : Quasigroup Q]
    (π π₁ π₂ : Equiv.Perm Q) (x y : Q) :
    (Quasigroup.isotopicMap Q π₁ π₂ π).mul x y = π (inst.mul (π₁⁻¹ x) (π₂⁻¹ y)) :=
  rfl

/-- `Quasigroup.isotopicMap Q π₁ π₂ π` is an isotope of the given quasigroup structure on `Q`. -/
theorem isIsotope_isotopicMap (Q : Type*) [inst : Quasigroup Q] (π π₁ π₂ : Equiv.Perm Q) :
    IsIsotope inst (Quasigroup.isotopicMap Q π₁ π₂ π) :=
  ⟨π, π₁, π₂, fun _ _ ↦ rfl⟩

/-- Explicit isotopism from `(Q, ·)` to `Quasigroup.isotopicMap Q π₁ π₂ π`. -/
def isotopism_isotopicMap (Q : Type*) [inst : Quasigroup Q] (π π₁ π₂ : Equiv.Perm Q) :
    @Quasigroup.Isotopism Q Q inst (Quasigroup.isotopicMap Q π₁ π₂ π) :=
  @Quasigroup.Isotopism.mk Q Q inst (Quasigroup.isotopicMap Q π₁ π₂ π) π₁ π₂ π fun x y ↦ by
    change π (inst.mul x y) = π (inst.mul (π₁.symm (π₁ x)) (π₂.symm (π₂ y)))
    simp only [Equiv.symm_apply_apply]

/-- `Quasigroup.isotopicMap Q π₁ π₂ π` is isotopic to `(Q, ·)`. -/
theorem isotopic_isotopicMap (Q : Type*) [inst : Quasigroup Q] (π π₁ π₂ : Equiv.Perm Q) :
    Nonempty (@Quasigroup.Isotopism Q Q inst (Quasigroup.isotopicMap Q π₁ π₂ π)) :=
  ⟨isotopism_isotopicMap Q π π₁ π₂⟩

/-- Two quasigroup structures `inst₁` and `inst₂` on `Q` satisfy the isotope formula
`inst₂.mul x y = π (inst₁.mul (π₁⁻¹ x) (π₂⁻¹ y))` if and only if they are related by a
`Quasigroup.Isotopism`. -/
theorem isIsotope_iff_nonempty_isotopism {Q : Type*} (inst₁ inst₂ : Quasigroup Q) :
    IsIsotope inst₁ inst₂ ↔ Nonempty (@Quasigroup.Isotopism Q Q inst₁ inst₂) := by
  constructor
  · rintro ⟨π, π₁, π₂, h⟩
    refine ⟨@Quasigroup.Isotopism.mk Q Q inst₁ inst₂ π₁ π₂ π fun x y ↦ ?_⟩
    have hxy := h (π₁ x) (π₂ y)
    change inst₂.mul (π₁ x) (π₂ y) = π (inst₁.mul (π₁⁻¹ (π₁ x)) (π₂⁻¹ (π₂ y))) at hxy
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hxy
    exact hxy.symm
  · rintro ⟨⟨ρ₁, ρ₂, ρ, hmap⟩⟩
    refine ⟨ρ, ρ₁, ρ₂, fun x y ↦ ?_⟩
    have hxy := hmap (ρ₁⁻¹ x) (ρ₂⁻¹ y)
    change ρ (inst₁.mul (ρ₁⁻¹ x) (ρ₂⁻¹ y)) = inst₂.mul (ρ₁ (ρ₁⁻¹ x)) (ρ₂ (ρ₂⁻¹ y)) at hxy
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hxy
    exact hxy.symm

/-- `IsIsotope` is reflexive on quasigroup structures on `Q`. -/
theorem isIsotope_refl {Q : Type*} (inst : Quasigroup Q) : IsIsotope inst inst :=
  (isIsotope_iff_nonempty_isotopism inst inst).mpr ⟨@Quasigroup.Isotopism.refl Q inst⟩

/-- `IsIsotope` is symmetric on quasigroup structures on `Q`. -/
theorem isIsotope_symm {Q : Type*} {inst₁ inst₂ : Quasigroup Q}
    (h : IsIsotope inst₁ inst₂) : IsIsotope inst₂ inst₁ :=
  (isIsotope_iff_nonempty_isotopism inst₂ inst₁).mpr
    (((isIsotope_iff_nonempty_isotopism inst₁ inst₂).mp h).map
      (@Quasigroup.Isotopism.symm Q Q inst₁ inst₂))

/-- `IsIsotope` is transitive on quasigroup structures on `Q`. -/
theorem isIsotope_trans {Q : Type*} {inst₁ inst₂ inst₃ : Quasigroup Q}
    (h₁₂ : IsIsotope inst₁ inst₂) (h₂₃ : IsIsotope inst₂ inst₃) : IsIsotope inst₁ inst₃ :=
  (isIsotope_iff_nonempty_isotopism inst₁ inst₃).mpr
    (Nonempty.map2 (@Quasigroup.Isotopism.trans Q Q Q inst₁ inst₂ inst₃)
      ((isIsotope_iff_nonempty_isotopism inst₁ inst₂).mp h₁₂)
      ((isIsotope_iff_nonempty_isotopism inst₂ inst₃).mp h₂₃))

/-- Entry `(i, j)` of the Latin square of `Quasigroup.isotopicMap Q π₁ π₂ π` equals
`π (quasigroupLatinSquare Q (π₁⁻¹ (x i)) (π₂⁻¹ (x j)))`. -/
theorem indexedLatinSquare_isotopicMap {Q : Type*} [inst : Quasigroup Q] {n : ℕ}
    (x : Fin n ≃ Q) (π π₁ π₂ : Equiv.Perm Q) (i j : Fin n) :
    x (@indexedLatinSquare Q (Quasigroup.isotopicMap Q π₁ π₂ π) n x i j) =
      π (quasigroupLatinSquare Q (π₁⁻¹ (x i)) (π₂⁻¹ (x j))) := by
  change x (x.symm ((Quasigroup.isotopicMap Q π₁ π₂ π).mul (x i) (x j))) =
    π (inst.mul (π₁⁻¹ (x i)) (π₂⁻¹ (x j)))
  rw [x.apply_symm_apply]
  rfl

/-- Multiplication in the bundled `Quasigroup.Isotope Q π₁ π₂ π` carrier satisfies
`(⟨x⟩ * ⟨y⟩).val = π (π₁⁻¹ x * π₂⁻¹ y)`. -/
theorem isotope_mul_eq (Q : Type*) [Quasigroup Q] (π π₁ π₂ : Equiv.Perm Q) (x y : Q) :
    ((⟨x⟩ : Quasigroup.Isotope Q π₁ π₂ π) * ⟨y⟩).val = π (π₁⁻¹ x * π₂⁻¹ y) :=
  rfl

end Isotopy

/-! ### Multiplication Group and Subgroup `G(Q)` -/

section MultGroup

/-- The multiplication group `\mathrm{Mult}(Q)` of a quasigroup `Q`, generated inside
`Equiv.Perm Q` by all row permutations `σ_i` and column permutations `τ_j`. -/
def multGroup (Q : Type*) [Quasigroup Q] : Subgroup (Equiv.Perm Q) :=
  Quasigroup.mulGroup Q

/-- Definitional unfolding of `multGroup`. -/
theorem multGroup_def (Q : Type*) [Quasigroup Q] :
    multGroup Q = Quasigroup.mulGroup Q :=
  rfl

/-- `multGroup Q` acts pretransitively on `Q`. -/
instance instIsPretransitiveMultGroup (Q : Type*) [Quasigroup Q] :
    MulAction.IsPretransitive (multGroup Q) Q :=
  Quasigroup.instIsPretransitiveMulGroup Q

/-- Every `Quasigroup.Congruence` class is a block for `multGroup Q`. -/
theorem congruence_isBlock_multGroup {Q : Type*} [Quasigroup Q]
    (c : Quasigroup.Congruence Q) (a : Q) :
    MulAction.IsBlock (multGroup Q) {x : Q | c a x} :=
  Quasigroup.Congruence.isBlock_mulGroup c a

/-- The subgroup `G(Q)` of `\mathrm{Mult}(Q)` generated by all quotients `σ_i σ_j⁻¹` and
`τ_i τ_j⁻¹`. -/
def innerMultGroup (Q : Type*) [Quasigroup Q] : Subgroup (Equiv.Perm Q) :=
  Quasigroup.innerMulGroup Q

/-- Definitional unfolding of `innerMultGroup`. -/
theorem innerMultGroup_def (Q : Type*) [Quasigroup Q] :
    innerMultGroup Q = Quasigroup.innerMulGroup Q :=
  rfl

/-- `G(Q)` is a subgroup of `\mathrm{Mult}(Q)`. -/
theorem innerMultGroup_le_multGroup (Q : Type*) [Quasigroup Q] :
    innerMultGroup Q ≤ multGroup Q :=
  Quasigroup.innerMulGroup_le_mulGroup Q

/-- Every row permutation `rowPerm Q i` lies in `multGroup Q`. -/
theorem rowPerm_mem_multGroup {Q : Type*} [Quasigroup Q] (i : Q) :
    rowPerm Q i ∈ multGroup Q :=
  Quasigroup.leftMulPerm_mem_mulGroup i

/-- Every column permutation `colPerm Q j` lies in `multGroup Q`. -/
theorem colPerm_mem_multGroup {Q : Type*} [Quasigroup Q] (j : Q) :
    colPerm Q j ∈ multGroup Q :=
  Quasigroup.rightMulPerm_mem_mulGroup j

/-- Every left-quotient generator `σ_i σ_j⁻¹` lies in `innerMultGroup Q`. -/
theorem leftMulPerm_mul_inv_mem_innerMultGroup {Q : Type*} [Quasigroup Q] (i j : Q) :
    Quasigroup.leftMulPerm i * (Quasigroup.leftMulPerm j)⁻¹ ∈ innerMultGroup Q :=
  Quasigroup.leftMulPerm_mul_inv_mem_innerMulGroup i j

/-- Every right-quotient generator `τ_i τ_j⁻¹` lies in `innerMultGroup Q`. -/
theorem rightMulPerm_mul_inv_mem_innerMultGroup {Q : Type*} [Quasigroup Q] (i j : Q) :
    Quasigroup.rightMulPerm i * (Quasigroup.rightMulPerm j)⁻¹ ∈ innerMultGroup Q :=
  Quasigroup.rightMulPerm_mul_inv_mem_innerMulGroup i j

/-- Generator characterization of `multGroup Q` in terms of `rowPerm` and `colPerm`. -/
theorem multGroup_eq_closure (Q : Type*) [Quasigroup Q] :
    multGroup Q = Subgroup.closure (Set.range (rowPerm Q) ∪ Set.range (colPerm Q)) :=
  rfl

/-- Surjective-indexing generator characterization of `multGroup Q`. -/
theorem multGroup_eq_closure_of_surjective {Q ι : Type*} [Quasigroup Q]
    {f : ι → Q} (hf : Function.Surjective f) :
    multGroup Q = Subgroup.closure
      (Set.range (fun i ↦ rowPerm Q (f i)) ∪ Set.range (fun i ↦ colPerm Q (f i))) := by
  rw [multGroup_eq_closure]
  congr 1
  ext g
  simp only [Set.mem_union, Set.mem_range]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · obtain ⟨i, rfl⟩ := hf q; exact Or.inl ⟨i, rfl⟩
    · obtain ⟨j, rfl⟩ := hf q; exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨f i, rfl⟩
    · exact Or.inr ⟨f j, rfl⟩

/-- Finite-enumeration generator characterization
`\mathrm{Mult}(Q) = \langle \sigma_i, \tau_i \rangle` for a quasigroup `Q` enumerated by
`x : Fin n ≃ Q`. -/
theorem multGroup_eq_closure_fin {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q) :
    multGroup Q = Subgroup.closure
      (Set.range (fun i ↦ rowPerm Q (x i)) ∪ Set.range (fun i ↦ colPerm Q (x i))) :=
  multGroup_eq_closure_of_surjective x.surjective

/-- Generator characterization of `innerMultGroup Q` matching
`G(Q) = \langle \sigma_i \sigma_j^{-1}, \tau_i \tau_j^{-1} \rangle`. -/
theorem innerMultGroup_eq_closure (Q : Type*) [Quasigroup Q] :
    innerMultGroup Q = Subgroup.closure {g : Equiv.Perm Q |
      (∃ i j : Q, g = rowPerm Q i * (rowPerm Q j)⁻¹) ∨
      (∃ i j : Q, g = colPerm Q i * (colPerm Q j)⁻¹)} :=
  rfl

/-- Surjective-indexing generator characterization of `innerMultGroup Q`. -/
theorem innerMultGroup_eq_closure_of_surjective {Q ι : Type*} [Quasigroup Q]
    {f : ι → Q} (hf : Function.Surjective f) :
    innerMultGroup Q = Subgroup.closure {g : Equiv.Perm Q |
      (∃ i j : ι, g = rowPerm Q (f i) * (rowPerm Q (f j))⁻¹) ∨
      (∃ i j : ι, g = colPerm Q (f i) * (colPerm Q (f j))⁻¹)} := by
  rw [innerMultGroup_eq_closure]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · obtain ⟨i, rfl⟩ := hf a; obtain ⟨j, rfl⟩ := hf b; exact Or.inl ⟨i, j, rfl⟩
    · obtain ⟨i, rfl⟩ := hf a; obtain ⟨j, rfl⟩ := hf b; exact Or.inr ⟨i, j, rfl⟩
  · rintro (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨f i, f j, rfl⟩
    · exact Or.inr ⟨f i, f j, rfl⟩

/-- Finite-enumeration generator characterization
`G(Q) = \langle \sigma_i \sigma_j^{-1}, \tau_i \tau_j^{-1} \rangle`
for a quasigroup `Q` enumerated by `x : Fin n ≃ Q`. -/
theorem innerMultGroup_eq_closure_fin {Q : Type*} [Quasigroup Q] {n : ℕ} (x : Fin n ≃ Q) :
    innerMultGroup Q = Subgroup.closure {g : Equiv.Perm Q |
      (∃ i j : Fin n, g = rowPerm Q (x i) * (rowPerm Q (x j))⁻¹) ∨
      (∃ i j : Fin n, g = colPerm Q (x i) * (colPerm Q (x j))⁻¹)} :=
  innerMultGroup_eq_closure_of_surjective x.surjective

end MultGroup

/-! ### Affine Quasigroups -/

section Affine

/-- A magma `(Q, *)` is **affine** if `Q` can be equipped with an additive abelian group structure
`(Q, +)`, automorphisms `α, β : Q ≃+ Q`, and an element `c : Q` such that
`x * y = α x + β y + c` for all `x, y : Q`. -/
def IsAffineQuasigroup (Q : Type*) [Mul Q] : Prop :=
  ∃ (grp : AddCommGroup Q) (α β : @AddEquiv Q Q grp.toAdd grp.toAdd) (c : Q),
    ∀ x y : Q,
      x * y = @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd)
        (@HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) (α x) (β y)) c

/-- Definitional unfolding of `IsAffineQuasigroup`. -/
theorem isAffineQuasigroup_def (Q : Type*) [Mul Q] :
    IsAffineQuasigroup Q =
      ∃ (grp : AddCommGroup Q) (α β : @AddEquiv Q Q grp.toAdd grp.toAdd) (c : Q),
        ∀ x y : Q,
          x * y = @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd)
            (@HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) (α x) (β y)) c :=
  rfl

/-- Equational characterization of `IsAffineQuasigroup`. -/
@[simp, grind =]
theorem isAffineQuasigroup_iff {Q : Type*} [Mul Q] :
    IsAffineQuasigroup Q ↔
      ∃ (grp : AddCommGroup Q) (α β : @AddEquiv Q Q grp.toAdd grp.toAdd) (c : Q),
        ∀ x y : Q,
          x * y = @HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd)
            (@HAdd.hAdd Q Q Q (@instHAdd Q grp.toAdd) (α x) (β y)) c :=
  Iff.rfl

/-- `IsAffineQuasigroup Q` coincides with `Quasigroup.IsTQuasigroup Q`. -/
theorem isAffineQuasigroup_iff_isTQuasigroup (Q : Type*) [Mul Q] :
    IsAffineQuasigroup Q ↔ Quasigroup.IsTQuasigroup Q :=
  Iff.rfl

/-- A quasigroup `(Q, *)` is an **affine finite quasigroup** if `Q` is finite and
`IsAffineQuasigroup Q` holds. -/
def IsAffineFiniteQuasigroup (Q : Type*) [Quasigroup Q] : Prop :=
  Finite Q ∧ IsAffineQuasigroup Q

/-- Definitional unfolding of `IsAffineFiniteQuasigroup`. -/
theorem isAffineFiniteQuasigroup_def (Q : Type*) [Quasigroup Q] :
    IsAffineFiniteQuasigroup Q = (Finite Q ∧ IsAffineQuasigroup Q) :=
  rfl

/-- Characterization of `IsAffineFiniteQuasigroup`. -/
@[simp, grind =]
theorem isAffineFiniteQuasigroup_iff {Q : Type*} [Quasigroup Q] :
    IsAffineFiniteQuasigroup Q ↔ Finite Q ∧ IsAffineQuasigroup Q :=
  Iff.rfl

/-- On any finite quasigroup `Q`, `IsAffineFiniteQuasigroup Q` is equivalent to
`Quasigroup.IsTQuasigroup Q`. -/
theorem isAffineFiniteQuasigroup_iff_isTQuasigroup (Q : Type*) [Quasigroup Q] [Finite Q] :
    IsAffineFiniteQuasigroup Q ↔ Quasigroup.IsTQuasigroup Q :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹Finite Q›, h⟩⟩

/-- Explicit left and right division formulas in an affine quasigroup `x * y = α x + β y + c`. -/
theorem ldiv_rdiv_of_isAffineOp {Q : Type*} [Quasigroup Q] [AddCommGroup Q]
    {α β : Q ≃+ Q} {c : Q} (h : Quasigroup.IsAffineOp α β c) (x y : Q) :
    Quasigroup.ldiv x y = β.symm (y - α x - c) ∧
      Quasigroup.rdiv x y = α.symm (x - β y - c) := by
  rw [Quasigroup.isAffineOp_iff] at h
  refine ⟨Quasigroup.ldiv_eq_iff.mpr ?_, Quasigroup.rdiv_eq_iff.mpr ?_⟩
  · rw [h, β.apply_symm_apply]; abel
  · rw [h, α.apply_symm_apply]; abel

end Affine

/-! ### Simplicity, Congruences, and Polynomial Completeness -/

section SimplicityAndCompleteness

/-- Canonical order isomorphism between `Quasigroup.Congruence Q` and
`FirstOrder.Language.quasigroupLanguage.Congruence Q`. -/
def quasigroupCongruenceOrderIso (Q : Type*) [Quasigroup Q] :
    Quasigroup.Congruence Q ≃o FirstOrder.Language.quasigroupLanguage.Congruence Q where
  toFun c :=
    { toSetoid := c.toSetoid
      fun_equiv' := fun {n} f {_ _} hxy ↦ match n, f with
        | 2, .mul => c.mul_equiv (hxy 0) (hxy 1)
        | 2, .ldiv => c.ldiv_equiv (hxy 0) (hxy 1)
        | 2, .rdiv => c.rdiv_equiv (hxy 0) (hxy 1) }
  invFun d :=
    { toSetoid := d.toSetoid
      mul_equiv' := fun {x₁ x₂ y₁ y₂} hx hy ↦
        d.fun_equiv FirstOrder.Language.QuasigroupOp.mul (x := ![x₁, y₁]) (y := ![x₂, y₂])
          fun i ↦ by fin_cases i; exacts [hx, hy]
      ldiv_equiv' := fun {x₁ x₂ y₁ y₂} hx hy ↦
        d.fun_equiv FirstOrder.Language.QuasigroupOp.ldiv (x := ![x₁, y₁]) (y := ![x₂, y₂])
          fun i ↦ by fin_cases i; exacts [hx, hy]
      rdiv_equiv' := fun {x₁ x₂ y₁ y₂} hx hy ↦
        d.fun_equiv FirstOrder.Language.QuasigroupOp.rdiv (x := ![x₁, y₁]) (y := ![x₂, y₂])
          fun i ↦ by fin_cases i; exacts [hx, hy] }
  left_inv _ := Quasigroup.Congruence.ext fun _ _ ↦ Iff.rfl
  right_inv _ := FirstOrder.Language.Congruence.ext fun _ _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

/-- Applying `quasigroupCongruenceOrderIso Q` preserves the underlying equivalence relation. -/
@[simp, grind =]
theorem quasigroupCongruenceOrderIso_apply (Q : Type*) [Quasigroup Q]
    (c : Quasigroup.Congruence Q) (x y : Q) :
    quasigroupCongruenceOrderIso Q c x y ↔ c x y :=
  Iff.rfl

/-- Applying `(quasigroupCongruenceOrderIso Q).symm` preserves the underlying equivalence
relation. -/
@[simp, grind =]
theorem quasigroupCongruenceOrderIso_symm_apply (Q : Type*) [Quasigroup Q]
    (d : FirstOrder.Language.quasigroupLanguage.Congruence Q) (x y : Q) :
    (quasigroupCongruenceOrderIso Q).symm d x y ↔ d x y :=
  Iff.rfl

/-- Quasigroup simplicity `Quasigroup.IsSimple Q` is equivalent to first-order simplicity
`FirstOrder.Language.IsSimpleStructure FirstOrder.Language.quasigroupLanguage Q`. -/
theorem isSimple_iff_isSimpleStructure (Q : Type*) [Quasigroup Q] :
    Quasigroup.IsSimple Q ↔
      FirstOrder.Language.IsSimpleStructure FirstOrder.Language.quasigroupLanguage Q := by
  let e := quasigroupCongruenceOrderIso Q
  constructor
  · rintro ⟨hnt, hsimple⟩
    refine ⟨hnt, fun d ↦ ?_⟩
    rcases hsimple (e.symm d) with hbot | htop
    · left; simpa [OrderIso.map_bot] using congrArg e hbot
    · right; simpa [OrderIso.map_top] using congrArg e htop
  · rintro ⟨hnt, hsimple⟩
    refine ⟨hnt, fun c ↦ ?_⟩
    rcases hsimple (e c) with hbot | htop
    · left; simpa [OrderIso.map_bot] using congrArg e.symm hbot
    · right; simpa [OrderIso.map_top] using congrArg e.symm htop

open scoped Quasigroup in
/-- On any finite quasigroup `Q`, `Quasigroup.IsSimple Q` is equivalent to simplicity in the
single-binary-operation language `FirstOrder.Language.binLanguage`. -/
theorem isSimple_iff_isSimpleStructure_binLanguage (Q : Type*) [Quasigroup Q] [Finite Q] :
    Quasigroup.IsSimple Q ↔
      FirstOrder.Language.IsSimpleStructure FirstOrder.Language.binLanguage Q := by
  rw [isSimple_iff_isSimpleStructure]
  let e := Quasigroup.binCongruenceOrderIso Q
  constructor
  · rintro ⟨hnt, hsimple⟩
    refine ⟨hnt, fun d ↦ ?_⟩
    rcases hsimple (e d) with hbot | htop
    · left; simpa [OrderIso.map_bot] using congrArg e.symm hbot
    · right; simpa [OrderIso.map_top] using congrArg e.symm htop
  · rintro ⟨hnt, hsimple⟩
    refine ⟨hnt, fun c ↦ ?_⟩
    rcases hsimple (e.symm c) with hbot | htop
    · left; simpa [OrderIso.map_bot] using congrArg e hbot
    · right; simpa [OrderIso.map_top] using congrArg e htop

/-- A finite nontrivial quasigroup `Q` is polynomially complete in `quasigroupLanguage` if and
only if it is simple and non-affine (`¬ Quasigroup.IsTQuasigroup Q`). Nontriviality excludes the
degenerate `1`-element quasigroup, which is trivially polynomially complete and affine. -/
theorem isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup
    (Q : Type*) [Quasigroup Q] [Finite Q] [Nontrivial Q] :
    FirstOrder.Language.IsPolynomiallyComplete FirstOrder.Language.quasigroupLanguage Q ↔
      Quasigroup.IsSimple Q ∧ ¬ Quasigroup.IsTQuasigroup Q := by
  rw [Quasigroup.isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup Q,
    isSimple_iff_isSimpleStructure Q]

/-- Equivalent `IsAffineQuasigroup` formulation of the polynomial completeness criterion for finite
nontrivial quasigroups. -/
theorem isPolynomiallyComplete_iff_isSimple_and_not_isAffineQuasigroup
    (Q : Type*) [Quasigroup Q] [Finite Q] [Nontrivial Q] :
    FirstOrder.Language.IsPolynomiallyComplete FirstOrder.Language.quasigroupLanguage Q ↔
      Quasigroup.IsSimple Q ∧ ¬ IsAffineQuasigroup Q := by
  rw [isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup,
    isAffineQuasigroup_iff_isTQuasigroup]

/-- Equivalent `IsAffineFiniteQuasigroup` formulation of the polynomial completeness criterion for
finite nontrivial quasigroups. -/
theorem isPolynomiallyComplete_iff_isSimple_and_not_isAffineFiniteQuasigroup
    (Q : Type*) [Quasigroup Q] [Finite Q] [Nontrivial Q] :
    FirstOrder.Language.IsPolynomiallyComplete FirstOrder.Language.quasigroupLanguage Q ↔
      Quasigroup.IsSimple Q ∧ ¬ IsAffineFiniteQuasigroup Q := by
  rw [isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup,
    isAffineFiniteQuasigroup_iff_isTQuasigroup]

end SimplicityAndCompleteness

end Papers.arxiv_2112_05516
