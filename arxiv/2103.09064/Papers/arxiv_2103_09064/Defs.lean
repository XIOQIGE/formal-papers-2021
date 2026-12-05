module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Connecting two types of
   representations of a permutation of Fq", arXiv:2103.09064, https://arxiv.org/abs/2103.09064,
   DOI: https://doi.org/10.1016/j.disc.2019.111793. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Option
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Connecting Two Types of Representations of a Permutation of `𝔽_q`: Definitions

Canonical definitions and basic evaluation APIs for Zhiguo Ding, *Connecting two types of
representations of a permutation of `𝔽_q`* (`arXiv:2103.09064`,
DOI `10.1016/j.disc.2019.111793`), working over `OnePoint F` (`ℙ¹(𝔽_q)`), `PGL(2, F)`, and
degree-one polynomials `DegOnePoly F` in `F[X]`.

## Main declarations

- `extendPerm`: unique extension of a permutation of `X` to `OnePoint X` fixing `∞`.
- `swapInfty`, `combWord`: `2`-cycles `(a, ∞)` and combinatorial words `(b_1, ∞) ∘ ⋯ ∘ (b_k, ∞)`.
- `DegOnePoly`, `polyPerm`, `mkDegOnePoly`, `polyToPGL`: degree-one polynomials in `F[X]` and
  their induced permutations and Möbius elements.
- `mkPGL`, `invPGL`, `addPGL`, `subPGL`, `affinePGL`, `combMobius`, `algMobius`, `pglPerm`,
  `invPerm`, `addPerm`, `subPerm`: degree-one rational functions in `PGL(2, F)` and their actions
  on `OnePoint F`.
- `powSubTwoFieldPerm`, `powSubTwoPerm`, `algWord`: the monomial permutation `x^{q - 2}` and
  algebraic words `x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`.
- `cCoeff`, `mapF`, `phiStep`, `phiIter`, `mapG`: the explicit Section 3 maps on `Fin k → F`.
- `carlitzWord`, `HasCarlitzRep`, `carlitzRank`: Carlitz representations and Carlitz rank.
- `AlgRep`, `AlgPolyRep`, `CombRep`, `HasCombRep`: the finite representation spaces `𝒜_{σ, k}`,
  polynomial algebraic representations, and `𝒞_{σ, k}`, with `Finite`/`Fintype` instances.

## Source correspondence

- Section 1 & Section 4 definitions (`main.tex:67-78, 390-434`): `extendPerm`, `swapInfty`,
  `combWord`, `DegOnePoly`, `pglPerm`, `powSubTwoFieldPerm`, `powSubTwoPerm`, `algWord`,
  `AlgRep`, `AlgPolyRep`, `CombRep`, `HasCombRep`, `carlitzWord`, `HasCarlitzRep`, `carlitzRank`.
- Section 3 definitions (`main.tex:176-190`): `cCoeff`, `mapF`, `phiStep`, `phiIter`, `mapG`,
  `combMobius`, `algMobius`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09064

open scoped MatrixGroups
open Polynomial OnePoint

section OnePointBasics

/-- The unique extension of a permutation of `X` to `OnePoint X` fixing `∞`. -/
def extendPerm {X : Type*} : Equiv.Perm X →* Equiv.Perm (OnePoint X) where
  toFun f := Equiv.optionCongr f
  map_one' := Equiv.optionCongr_one
  map_mul' f g := by
    ext x
    cases x <;> rfl

/-- Defining equation for `extendPerm`. -/
theorem extendPerm_def {X : Type*} (f : Equiv.Perm X) : extendPerm f = Equiv.optionCongr f := by
  rfl

@[simp]
theorem extendPerm_apply_coe {X : Type*} (f : Equiv.Perm X) (x : X) :
    extendPerm f (x : OnePoint X) = (f x : OnePoint X) := by
  rfl

@[simp]
theorem extendPerm_apply_infty {X : Type*} (f : Equiv.Perm X) :
    extendPerm f (∞ : OnePoint X) = ∞ := by
  rfl

/-- `extendPerm` is injective. -/
theorem extendPerm_injective {X : Type*} : Function.Injective (extendPerm (X := X)) :=
  Equiv.optionCongr_injective

/-- The `2`-cycle `(a, ∞)` on `OnePoint X`. -/
noncomputable def swapInfty {X : Type*} (a : X) : Equiv.Perm (OnePoint X) := by
  classical
  exact Equiv.swap (a : OnePoint X) ∞

/-- Characterization of `swapInfty` as `Equiv.swap (a : OnePoint X) ∞`. -/
theorem swapInfty_eq_swap {X : Type*} [DecidableEq (OnePoint X)] (a : X) :
    swapInfty a = Equiv.swap (a : OnePoint X) ∞ := by
  ext x
  cases x with
  | infty =>
    simp only [swapInfty, Equiv.swap_apply_right]
  | coe y =>
    simp only [swapInfty, Equiv.swap_apply_def]
    by_cases h : (y : OnePoint X) = (a : OnePoint X) <;> simp [h]

@[simp]
theorem swapInfty_apply_self {X : Type*} (a : X) : swapInfty a (a : OnePoint X) = ∞ := by
  classical
  rw [swapInfty_eq_swap]
  exact Equiv.swap_apply_left _ _

@[simp]
theorem swapInfty_apply_infty {X : Type*} (a : X) : swapInfty a ∞ = (a : OnePoint X) := by
  classical
  rw [swapInfty_eq_swap]
  exact Equiv.swap_apply_right _ _

@[simp]
theorem swapInfty_apply_coe_of_ne {X : Type*} {a x : X} (hx : x ≠ a) :
    swapInfty a (x : OnePoint X) = (x : OnePoint X) := by
  classical
  rw [swapInfty_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (by simpa using hx) (by simp)

@[simp]
theorem swapInfty_mul_self {X : Type*} (a : X) : swapInfty a * swapInfty a = 1 := by
  classical
  rw [swapInfty_eq_swap]
  exact Equiv.swap_mul_self _ _

/-- The combinatorial word `(b_1, ∞) ∘ (b_2, ∞) ∘ ⋯ ∘ (b_k, ∞)` on `OnePoint X`
(0-indexed: `b 0` is on the left, `b (k - 1)` on the right). -/
noncomputable def combWord {X : Type*} : ∀ {k : ℕ}, (Fin k → X) → Equiv.Perm (OnePoint X)
  | 0, _ => 1
  | _ + 1, b => swapInfty (b 0) * combWord (fun i ↦ b i.succ)

@[simp]
theorem combWord_zero {X : Type*} (b : Fin 0 → X) : combWord b = 1 := by
  rfl

theorem combWord_succ {X : Type*} {k : ℕ} (b : Fin (k + 1) → X) :
    combWord b = swapInfty (b 0) * combWord (fun i ↦ b i.succ) := by
  rfl

/-- Splitting `combWord` at the right end. -/
theorem combWord_snoc {X : Type*} {k : ℕ} (b : Fin (k + 1) → X) :
    combWord b = combWord (fun i ↦ b i.castSucc) * swapInfty (b (Fin.last k)) := by
  induction k with
  | zero =>
    simp [combWord_succ]
  | succ k ih =>
    rw [combWord_succ, ih (fun i ↦ b i.succ), ← mul_assoc]
    congr 1

/-- A degree-one polynomial over a semiring `K`. -/
abbrev DegOnePoly (K : Type*) [Semiring K] := { p : K[X] // p.natDegree = 1 }

end OnePointBasics

section FieldAlgebra

variable {F : Type*} [Field F]

/-- Construct an element of `PGL(2, F)` from four entries with nonzero determinant. -/
noncomputable def mkPGL {a b c d : F} (hdet : a * d - b * c ≠ 0) : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
      (by simpa [Matrix.det_fin_two] using hdet))

/-- The inversion element `x ↦ x⁻¹` in `PGL(2, F)`. -/
noncomputable def invPGL : PGL(2, F) :=
  mkPGL (a := (0 : F)) (b := 1) (c := 1) (d := 0) (by simp)

/-- The translation element `x ↦ x + a` in `PGL(2, F)`. -/
noncomputable def addPGL (a : F) : PGL(2, F) :=
  mkPGL (a := (1 : F)) (b := a) (c := 0) (d := 1) (by simp)

/-- The translation element `x ↦ x - a` in `PGL(2, F)`. -/
noncomputable def subPGL (a : F) : PGL(2, F) :=
  addPGL (-a)

/-- The affine element `x ↦ a * x + b` in `PGL(2, F)` for `a ≠ 0`. -/
noncomputable def affinePGL {a : F} (ha : a ≠ 0) (b : F) : PGL(2, F) :=
  mkPGL (a := a) (b := b) (c := 0) (d := 1) (by simpa using ha)

/-- The Möbius transformation `ν_0(x) = x⁻¹ ∘ (x - a_k) ∘ ⋯ ∘ x⁻¹ ∘ (x - a_1)` in `PGL(2, F)`
appearing in Theorem ``. -/
noncomputable def combMobius : ∀ {k : ℕ}, (Fin k → F) → PGL(2, F)
  | 0, _ => 1
  | _ + 1, a => invPGL * subPGL (a (Fin.last _)) * combMobius (fun i ↦ a i.castSucc)

@[simp]
theorem combMobius_zero (a : Fin 0 → F) : combMobius a = 1 := by
  rfl

theorem combMobius_succ {k : ℕ} (a : Fin (k + 1) → F) :
    combMobius a = invPGL * subPGL (a (Fin.last k)) * combMobius (fun i ↦ a i.castSucc) := by
  rfl

/-- The Möbius transformation `μ_0(x) = (x + a_1) ∘ x⁻¹ ∘ ⋯ ∘ (x + a_k) ∘ x⁻¹` in `PGL(2, F)`
appearing in Theorem ``. -/
noncomputable def algMobius : ∀ {k : ℕ}, (Fin k → F) → PGL(2, F)
  | 0, _ => 1
  | _ + 1, a => addPGL (a 0) * invPGL * algMobius (fun i ↦ a i.succ)

@[simp]
theorem algMobius_zero (a : Fin 0 → F) : algMobius a = 1 := by
  rfl

theorem algMobius_succ {k : ℕ} (a : Fin (k + 1) → F) :
    algMobius a = addPGL (a 0) * invPGL * algMobius (fun i ↦ a i.succ) := by
  rfl

/-- Splitting `algMobius` at the right end. -/
theorem algMobius_snoc {k : ℕ} (a : Fin (k + 1) → F) :
    algMobius a = algMobius (fun i ↦ a i.castSucc) * (addPGL (a (Fin.last k)) * invPGL) := by
  induction k with
  | zero =>
    simp [algMobius_succ]
  | succ k ih =>
    rw [algMobius_succ, ih (fun i ↦ a i.succ), ← mul_assoc]
    congr 1

/-- Leading coefficient of a degree-one polynomial is nonzero. -/
theorem degOnePoly_coeff_one_ne_zero (p : DegOnePoly F) : p.1.coeff 1 ≠ 0 := by
  intro h0
  have hlc : p.1.leadingCoeff = p.1.coeff 1 := by rw [Polynomial.leadingCoeff, p.2]
  have hp0 : p.1 = 0 := Polynomial.leadingCoeff_eq_zero.mp (hlc.trans h0)
  have hdeg := p.2
  simp [hp0] at hdeg

/-- The permutation of `F` induced by evaluating a degree-one polynomial `p ∈ F[X]`. -/
noncomputable def polyPerm (p : DegOnePoly F) : Equiv.Perm F :=
  have ha : p.1.coeff 1 ≠ 0 := degOnePoly_coeff_one_ne_zero p
  have hpeval : ∀ x : F, p.1.eval x = p.1.coeff 1 * x + p.1.coeff 0 := fun x ↦ by
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq p.2)
    conv_lhs => rw [hp]
    simp
  { toFun := fun x ↦ p.1.eval x
    invFun := fun y ↦ (y - p.1.coeff 0) / p.1.coeff 1
    left_inv := fun x ↦ by
      dsimp only
      rw [hpeval]
      field_simp [ha]
      ring
    right_inv := fun y ↦ by
      dsimp only
      rw [hpeval]
      field_simp [ha]
      ring }

@[simp]
theorem polyPerm_apply (p : DegOnePoly F) (x : F) : polyPerm p x = p.1.eval x := by
  rfl

/-- Degree-one polynomial `C a * X + C b` for `a ≠ 0`. -/
noncomputable def mkDegOnePoly {a : F} (ha : a ≠ 0) (b : F) : DegOnePoly F :=
  ⟨C a * X + C b, Polynomial.natDegree_linear ha⟩

@[simp]
theorem mkDegOnePoly_eval {a : F} (ha : a ≠ 0) (b x : F) :
    (mkDegOnePoly ha b).1.eval x = a * x + b := by
  simp [mkDegOnePoly]

/-- Evaluation of `polyPerm (mkDegOnePoly ha b)` at `x`. -/
theorem polyPerm_mkDegOnePoly {a : F} (ha : a ≠ 0) (b x : F) :
    polyPerm (mkDegOnePoly ha b) x = a * x + b := by
  simp [polyPerm_apply]

/-- The element of `PGL(2, F)` corresponding to a degree-one polynomial `p ∈ F[X]`. -/
noncomputable def polyToPGL (p : DegOnePoly F) : PGL(2, F) :=
  affinePGL (degOnePoly_coeff_one_ne_zero p) (p.1.coeff 0)

/-- Defining equation for `polyToPGL`. -/
theorem polyToPGL_def (p : DegOnePoly F) :
    polyToPGL p = affinePGL (degOnePoly_coeff_one_ne_zero p) (p.1.coeff 0) := by
  rfl

end FieldAlgebra

section ProjectiveLineAPI

variable {F : Type*} [Field F] [DecidableEq F]

/-- The permutation of `OnePoint F` induced by an element of `PGL(2, F)` (a degree-one rational
function on `ℙ¹(F)`). -/
def pglPerm : PGL(2, F) →* Equiv.Perm (OnePoint F) :=
  MulAction.toPermHom PGL(2, F) (OnePoint F)

/-- Defining equation for `pglPerm`. -/
theorem pglPerm_def (g : PGL(2, F)) : pglPerm g = MulAction.toPerm g := by
  rfl

@[simp]
theorem pglPerm_apply (g : PGL(2, F)) (x : OnePoint F) : pglPerm g x = g • x := by
  rfl

/-- `pglPerm` is injective because `PGL(2, F)` acts faithfully on `OnePoint F`. -/
theorem pglPerm_injective : Function.Injective (pglPerm (F := F)) := by
  intro g₁ g₂ h
  exact eq_of_smul_eq_smul fun x ↦ by
    simpa [pglPerm_apply] using congrArg (fun σ : Equiv.Perm (OnePoint F) ↦ σ x) h

/-- Action of `mkPGL` on `∞`. -/
theorem mkPGL_smul_infty {a b c d : F} (hdet : a * d - b * c ≠ 0) :
    mkPGL hdet • (∞ : OnePoint F) = if c = 0 then ∞ else ((a / c : F) : OnePoint F) := by
  unfold mkPGL
  rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- Action of `mkPGL` on a finite point `x : F`. -/
theorem mkPGL_smul_coe {a b c d : F} (hdet : a * d - b * c ≠ 0) (x : F) :
    mkPGL hdet • (x : OnePoint F) =
      if c * x + d = 0 then ∞ else (((a * x + b) / (c * x + d) : F) : OnePoint F) := by
  unfold mkPGL
  rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The inversion permutation `x⁻¹` on `OnePoint F`, exchanging `0` and `∞`. -/
noncomputable def invPerm : Equiv.Perm (OnePoint F) := pglPerm invPGL

/-- The translation permutation `x + a` on `OnePoint F`. -/
noncomputable def addPerm (a : F) : Equiv.Perm (OnePoint F) := pglPerm (addPGL a)

/-- The translation permutation `x - a` on `OnePoint F`. -/
noncomputable def subPerm (a : F) : Equiv.Perm (OnePoint F) := pglPerm (subPGL a)

/-- Defining equation for `invPerm`. -/
theorem invPerm_def : (invPerm : Equiv.Perm (OnePoint F)) = pglPerm invPGL := by
  rfl

/-- Defining equation for `addPerm`. -/
theorem addPerm_def (a : F) : addPerm a = pglPerm (addPGL a) := by
  rfl

/-- Defining equation for `subPerm`. -/
theorem subPerm_def (a : F) : subPerm a = pglPerm (subPGL a) := by
  rfl

@[simp]
theorem invPGL_smul_infty : (invPGL : PGL(2, F)) • (∞ : OnePoint F) = ((0 : F) : OnePoint F) := by
  rw [invPGL, mkPGL_smul_infty]
  simp

@[simp]
theorem invPGL_smul_zero : (invPGL : PGL(2, F)) • ((0 : F) : OnePoint F) = ∞ := by
  rw [invPGL, mkPGL_smul_coe]
  simp

@[simp]
theorem invPGL_smul_coe_ne_zero {x : F} (hx : x ≠ 0) :
    (invPGL : PGL(2, F)) • (x : OnePoint F) = ((x⁻¹ : F) : OnePoint F) := by
  rw [invPGL, mkPGL_smul_coe]
  simp [hx]

@[simp]
theorem invPerm_apply_infty : (invPerm : Equiv.Perm (OnePoint F)) ∞ = ((0 : F) : OnePoint F) := by
  rw [invPerm_def, pglPerm_apply, invPGL_smul_infty]

@[simp]
theorem invPerm_apply_zero : (invPerm : Equiv.Perm (OnePoint F)) ((0 : F) : OnePoint F) = ∞ := by
  rw [invPerm_def, pglPerm_apply, invPGL_smul_zero]

@[simp]
theorem invPerm_apply_coe_ne_zero {x : F} (hx : x ≠ 0) :
    (invPerm : Equiv.Perm (OnePoint F)) (x : OnePoint F) = ((x⁻¹ : F) : OnePoint F) := by
  rw [invPerm_def, pglPerm_apply, invPGL_smul_coe_ne_zero hx]

@[simp]
theorem addPGL_smul_infty (a : F) : addPGL a • (∞ : OnePoint F) = ∞ := by
  rw [addPGL, mkPGL_smul_infty]; simp

@[simp]
theorem addPGL_smul_coe (a x : F) :
    addPGL a • (x : OnePoint F) = ((x + a : F) : OnePoint F) := by
  rw [addPGL, mkPGL_smul_coe]; simp

@[simp]
theorem addPerm_apply_infty (a : F) : addPerm a (∞ : OnePoint F) = ∞ := by
  rw [addPerm_def, pglPerm_apply, addPGL_smul_infty]

@[simp]
theorem addPerm_apply_coe (a x : F) :
    addPerm a (x : OnePoint F) = ((x + a : F) : OnePoint F) := by
  rw [addPerm_def, pglPerm_apply, addPGL_smul_coe]

@[simp]
theorem subPGL_smul_infty (a : F) : subPGL a • (∞ : OnePoint F) = ∞ := by
  rw [subPGL, addPGL_smul_infty]

@[simp]
theorem subPGL_smul_coe (a x : F) :
    subPGL a • (x : OnePoint F) = ((x - a : F) : OnePoint F) := by
  rw [subPGL, addPGL_smul_coe, sub_eq_add_neg]

@[simp]
theorem subPerm_apply_infty (a : F) : subPerm a (∞ : OnePoint F) = ∞ := by
  rw [subPerm_def, pglPerm_apply, subPGL_smul_infty]

@[simp]
theorem subPerm_apply_coe (a x : F) :
    subPerm a (x : OnePoint F) = ((x - a : F) : OnePoint F) := by
  rw [subPerm_def, pglPerm_apply, subPGL_smul_coe]

@[simp]
theorem affinePGL_smul_infty {a : F} (ha : a ≠ 0) (b : F) :
    affinePGL ha b • (∞ : OnePoint F) = ∞ := by
  rw [affinePGL, mkPGL_smul_infty]; simp

@[simp]
theorem affinePGL_smul_coe {a : F} (ha : a ≠ 0) (b x : F) :
    affinePGL ha b • (x : OnePoint F) = ((a * x + b : F) : OnePoint F) := by
  rw [affinePGL, mkPGL_smul_coe]; simp

/-- The permutation induced on `OnePoint F` by `polyToPGL p` equals `extendPerm (polyPerm p)`. -/
theorem pglPerm_polyToPGL (p : DegOnePoly F) :
    pglPerm (polyToPGL p) = extendPerm (polyPerm p) := by
  ext x
  cases x with
  | infty => simp [polyToPGL]
  | coe y =>
    have hp := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq p.2)
    simp only [pglPerm_apply, polyToPGL, affinePGL_smul_coe, extendPerm_apply_coe, polyPerm_apply]
    congr 1
    conv_rhs => rw [hp]
    simp

end ProjectiveLineAPI

section FiniteFieldDefs

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F` with `q = Fintype.card F > 2`, `x^(q - 2) = x⁻¹` for all `x ∈ F`
(including `x = 0`, where both sides are `0`). -/
theorem pow_card_sub_two_eq_inv (hq : 2 < Fintype.card F) (x : F) :
    x ^ (Fintype.card F - 2) = x⁻¹ := by
  classical
  by_cases hx : x = 0
  · subst hx
    have hpos : Fintype.card F - 2 ≠ 0 := by omega
    simp [zero_pow hpos]
  · have hq1 : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by omega
    have hmul : x ^ (Fintype.card F - 2) * x = 1 := by
      rw [← pow_succ, ← hq1]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    exact eq_inv_of_mul_eq_one_left hmul

/-- Over a finite field `F` with `q > 2`, `(x^(q - 2))^(q - 2) = x` for all `x ∈ F`. -/
private theorem pow_card_sub_two_involutive (hq : 2 < Fintype.card F) (x : F) :
    (x ^ (Fintype.card F - 2)) ^ (Fintype.card F - 2) = x := by
  rw [pow_card_sub_two_eq_inv hq, pow_card_sub_two_eq_inv hq, inv_inv]

/-- The permutation of `F` induced by `x ↦ x^(q - 2)` (which equals `x⁻¹` on `F*` and fixes `0`).
Defined via `pow_card_sub_two_involutive` using `hq : 2 < Fintype.card F`. -/
def powSubTwoFieldPerm (hq : 2 < Fintype.card F) : Equiv.Perm F where
  toFun x := x ^ (Fintype.card F - 2)
  invFun x := x ^ (Fintype.card F - 2)
  left_inv := pow_card_sub_two_involutive hq
  right_inv := pow_card_sub_two_involutive hq

@[simp]
theorem powSubTwoFieldPerm_apply (hq : 2 < Fintype.card F) (x : F) :
    powSubTwoFieldPerm hq x = x ^ (Fintype.card F - 2) := by
  rfl

/-- The permutation `x^(q - 2)` on `OnePoint F`, fixing `∞` and `0` and inverting `F*`. -/
def powSubTwoPerm (hq : 2 < Fintype.card F) : Equiv.Perm (OnePoint F) :=
  extendPerm (powSubTwoFieldPerm hq)

/-- Defining equation for `powSubTwoPerm`. -/
theorem powSubTwoPerm_def (hq : 2 < Fintype.card F) :
    powSubTwoPerm hq = extendPerm (powSubTwoFieldPerm hq) := by
  rfl

@[simp]
theorem powSubTwoPerm_apply_coe (hq : 2 < Fintype.card F) (x : F) :
    powSubTwoPerm hq (x : OnePoint F) = ((x ^ (Fintype.card F - 2) : F) : OnePoint F) := by
  rfl

@[simp]
theorem powSubTwoPerm_apply_infty (hq : 2 < Fintype.card F) :
    powSubTwoPerm hq (∞ : OnePoint F) = ∞ := by
  rfl

/-- `powSubTwoPerm` fixes `0`. -/
theorem powSubTwoPerm_apply_zero (hq : 2 < Fintype.card F) :
    powSubTwoPerm hq ((0 : F) : OnePoint F) = ((0 : F) : OnePoint F) := by
  have hpos : Fintype.card F - 2 ≠ 0 := by omega
  simp [zero_pow hpos]

@[simp]
theorem powSubTwoPerm_mul_self (hq : 2 < Fintype.card F) :
    powSubTwoPerm hq * powSubTwoPerm hq = 1 := by
  ext x
  cases x with
  | infty => simp
  | coe a => simp [pow_card_sub_two_involutive hq]

/-- The inductive sequence `c_{i, j}` from Section 3 (0-indexed on `i : Fin k`):
`c_{i, 0} = 0` and `c_{i, j+1} = c_{i, j}^{q - 2} + a_{i - j}` for `0 ≤ j ≤ i`. -/
def cCoeff {k : ℕ} (a : Fin k → F) (i : Fin k) : ℕ → F
  | 0 => 0
  | j + 1 =>
    if h : j ≤ i.1 then
      (cCoeff a i j) ^ (Fintype.card F - 2) + a ⟨i.1 - j, by omega⟩
    else 0

@[simp]
theorem cCoeff_zero {k : ℕ} (a : Fin k → F) (i : Fin k) :
    cCoeff a i 0 = 0 := by
  rfl

theorem cCoeff_succ {k : ℕ} (a : Fin k → F) (i : Fin k) {j : ℕ} (hj : j ≤ i.1) :
    cCoeff a i (j + 1) = (cCoeff a i j) ^ (Fintype.card F - 2) + a ⟨i.1 - j, by omega⟩ := by
  simp [cCoeff, hj]

theorem cCoeff_succ_of_gt {k : ℕ} (a : Fin k → F) (i : Fin k) {j : ℕ} (hj : i.1 < j) :
    cCoeff a i (j + 1) = 0 := by
  simp [cCoeff, Nat.not_le.mpr hj]

theorem cCoeff_one {k : ℕ} (a : Fin k → F) (hq : 2 < Fintype.card F) (i : Fin k) :
    cCoeff a i 1 = a i := by
  have hpos : Fintype.card F - 2 ≠ 0 := by omega
  simp [cCoeff_succ a i (Nat.zero_le i.1), zero_pow hpos]

/-- The map `F : 𝔽_q^k → 𝔽_q^k` of Section 3: `(mapF a) i = c_{i+1, i+1}`. -/
def mapF {k : ℕ} (a : Fin k → F) : Fin k → F :=
  fun i ↦ cCoeff a i (i.1 + 1)

/-- Defining equation for `mapF`. -/
theorem mapF_def {k : ℕ} (a : Fin k → F) (i : Fin k) :
    mapF a i = cCoeff a i (i.1 + 1) := by
  rfl

/-- The reduction map `Φ_{n+1} : 𝔽_q^{n+1} → 𝔽_q^n` of Section 3, sending
`(e_0, e_1, ..., e_n)` to `((e_1 - e_0)^{q - 2}, ..., (e_n - e_0)^{q - 2})`. -/
def phiStep {n : ℕ} (e : Fin (n + 1) → F) : Fin n → F :=
  fun i ↦ (e i.succ - e 0) ^ (Fintype.card F - 2)

@[simp]
theorem phiStep_apply {n : ℕ} (e : Fin (n + 1) → F) (i : Fin n) :
    phiStep e i = (e i.succ - e 0) ^ (Fintype.card F - 2) := by
  rfl

/-- The iterated reduction `Φ^j : 𝔽_q^k → 𝔽_q^{k - j}` for `j : ℕ` (with `j ≤ k`), defined by
recursion on `j`. -/
def phiIter : ∀ {k : ℕ} (j : ℕ) (_ : j ≤ k), (Fin k → F) → (Fin (k - j) → F)
  | _, 0, _, b => b
  | k, j + 1, h, b =>
    let prev : Fin (k - j) → F := phiIter j (Nat.le_of_succ_le h) b
    let prev' : Fin ((k - (j + 1)) + 1) → F := fun i ↦ prev ⟨i.1, by omega⟩
    phiStep prev'

@[simp]
theorem phiIter_zero {k : ℕ} (b : Fin k → F) :
    phiIter 0 (Nat.zero_le k) b = b := by
  rfl

theorem phiIter_succ_apply {k j : ℕ} (h : j + 1 ≤ k) (b : Fin k → F) (i : Fin (k - (j + 1))) :
    phiIter (j + 1) h b i =
      (phiIter j (Nat.le_of_succ_le h) b ⟨i.1 + 1, by omega⟩ -
        phiIter j (Nat.le_of_succ_le h) b ⟨0, by omega⟩) ^ (Fintype.card F - 2) := by
  rfl

/-- The map `G : 𝔽_q^k → 𝔽_q^k` of Section 3: `(mapG b) i` is the first entry of `Φ^i(b)`. -/
def mapG {k : ℕ} (b : Fin k → F) : Fin k → F :=
  fun i ↦ phiIter i.1 (Nat.le_of_lt i.2) b ⟨0, by omega⟩

/-- Defining equation for `mapG`. -/
theorem mapG_def {k : ℕ} (b : Fin k → F) (i : Fin k) :
    mapG b i = phiIter i.1 (Nat.le_of_lt i.2) b ⟨0, by omega⟩ := by
  rfl

/-- The general algebraic representation of a permutation `f` of `𝔽_q` as a composition
`θ_0 ∘ x^{q - 2} ∘ θ_1 ∘ ⋯ ∘ x^{q - 2} ∘ θ_n` of `n` copies of `x^{q - 2}` and `n + 1`
degree-one polynomials `θ_i ∈ F[X]`. -/
noncomputable def carlitzWord (hq : 2 < Fintype.card F) :
    ∀ {n : ℕ}, (Fin (n + 1) → DegOnePoly F) → Equiv.Perm F
  | 0, θ => polyPerm (θ 0)
  | _ + 1, θ =>
    polyPerm (θ 0) * powSubTwoFieldPerm hq * carlitzWord hq (fun i ↦ θ i.succ)

@[simp]
theorem carlitzWord_zero (hq : 2 < Fintype.card F) (θ : Fin 1 → DegOnePoly F) :
    carlitzWord hq θ = polyPerm (θ 0) := by
  rfl

theorem carlitzWord_succ (hq : 2 < Fintype.card F) {n : ℕ} (θ : Fin (n + 2) → DegOnePoly F) :
    carlitzWord hq θ =
      polyPerm (θ 0) * powSubTwoFieldPerm hq * carlitzWord hq (fun i ↦ θ i.succ) := by
  rfl

/-- Predicate stating that `f : Equiv.Perm F` admits a Carlitz representation with `n` copies of
`x^{q - 2}` and `n + 1` degree-one polynomials. -/
def HasCarlitzRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (n : ℕ) : Prop :=
  ∃ θ : Fin (n + 1) → DegOnePoly F, f = carlitzWord hq θ

/-- Characterization of `HasCarlitzRep`. -/
theorem hasCarlitzRep_iff (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (n : ℕ) :
    HasCarlitzRep hq f n ↔ ∃ θ : Fin (n + 1) → DegOnePoly F, f = carlitzWord hq θ := by
  rfl

/-- The **Carlitz rank** of a permutation `f` of `𝔽_q`: the smallest `n : ℕ` such that `f`
can be written as `θ_0 ∘ x^{q - 2} ∘ θ_1 ∘ ⋯ ∘ x^{q - 2} ∘ θ_n` with each `θ_i ∈ F[X]` of degree
one. -/
noncomputable def carlitzRank (hq : 2 < Fintype.card F) (f : Equiv.Perm F) : ℕ :=
  sInf { n : ℕ | HasCarlitzRep hq f n }

/-- Defining equation for `carlitzRank`. -/
theorem carlitzRank_def (hq : 2 < Fintype.card F) (f : Equiv.Perm F) :
    carlitzRank hq f = sInf { n : ℕ | HasCarlitzRep hq f n } := by
  rfl

end FiniteFieldDefs

section RepresentationSpaces

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The algebraic word
`x^{q - 2} ∘ (x - a_k) ∘ x^{q - 2} ∘ (x - a_{k-1}) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`
on `OnePoint F` (0-indexed: `a 0` is applied first, `a (k - 1)` last). -/
noncomputable def algWord (hq : 2 < Fintype.card F) :
    ∀ {k : ℕ}, (Fin k → F) → Equiv.Perm (OnePoint F)
  | 0, _ => 1
  | _ + 1, a =>
    powSubTwoPerm hq * subPerm (a (Fin.last _)) * algWord hq (fun i ↦ a i.castSucc)

@[simp]
theorem algWord_zero (hq : 2 < Fintype.card F) (a : Fin 0 → F) :
    algWord hq a = 1 := by
  rfl

theorem algWord_succ (hq : 2 < Fintype.card F) {k : ℕ} (a : Fin (k + 1) → F) :
    algWord hq a =
      powSubTwoPerm hq * subPerm (a (Fin.last k)) * algWord hq (fun i ↦ a i.castSucc) := by
  rfl

@[simp]
theorem algWord_apply_infty (hq : 2 < Fintype.card F) :
    ∀ {k : ℕ} (a : Fin k → F), algWord hq a ∞ = ∞
  | 0, _ => rfl
  | _ + 1, a => by
    rw [algWord_succ]
    simp [algWord_apply_infty hq]

/-- An algebraic representation in `𝒜_{σ, k}` of a permutation `σ` of `ℙ¹(𝔽_q)`:
a degree-one rational function `μ ∈ PGL(2, F)` and tuple `a : Fin k → F` satisfying
`σ = μ ∘ x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`. -/
@[ext]
structure AlgRep (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ) where
  /-- The leading degree-one rational function `μ ∈ PGL(2, F)`. -/
  mobius : PGL(2, F)
  /-- The `k`-tuple `(a_1, ..., a_k) ∈ F^k` of translation shifts. -/
  shifts : Fin k → F
  /-- The representation equation `σ = μ ∘ algWord hq shifts`. -/
  eq_perm : σ = pglPerm mobius * algWord hq shifts

/-- A polynomial algebraic representation of a permutation `f` of `𝔽_q`:
a degree-one polynomial `p ∈ F[X]` and tuple `a : Fin k → F` satisfying
`extendPerm f = extendPerm (polyPerm p) ∘ x^{q - 2} ∘ (x - a_k) ∘ ⋯ ∘ x^{q - 2} ∘ (x - a_1)`. -/
@[ext]
structure AlgPolyRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (k : ℕ) where
  /-- The leading degree-one polynomial `p ∈ F[X]`. -/
  poly : DegOnePoly F
  /-- The `k`-tuple `(a_1, ..., a_k) ∈ F^k` of translation shifts. -/
  shifts : Fin k → F
  /-- The representation equation `extendPerm f = extendPerm (polyPerm poly) ∘ algWord`. -/
  eq_perm : extendPerm f = extendPerm (polyPerm poly) * algWord hq shifts

/-- `𝒜_{σ, k}` is finite over a finite field `F`. -/
instance instFiniteAlgRep (hq : 2 < Fintype.card F) (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    Finite (AlgRep hq σ k) :=
  Finite.of_injective (fun r : AlgRep hq σ k ↦ (r.mobius, r.shifts)) fun _ _ h ↦
    AlgRep.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- `Fintype` instance on `𝒜_{σ, k}` over a finite field `F`. -/
noncomputable instance instFintypeAlgRep (hq : 2 < Fintype.card F)
    (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    Fintype (AlgRep hq σ k) :=
  Fintype.ofFinite _

/-- The space `AlgPolyRep hq f k` of polynomial algebraic representations is finite over a finite
field `F`. -/
instance instFiniteAlgPolyRep (hq : 2 < Fintype.card F) (f : Equiv.Perm F) (k : ℕ) :
    Finite (AlgPolyRep hq f k) := by
  refine Finite.of_injective
    (fun r : AlgPolyRep hq f k ↦ ((r.poly.1.coeff 1, r.poly.1.coeff 0), r.shifts)) ?_
  intro r₁ r₂ h
  have h1 := Prod.mk.inj h
  have hcoeff := Prod.mk.inj h1.1
  apply AlgPolyRep.ext
  · apply Subtype.ext
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq r₁.poly.2),
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq r₂.poly.2), hcoeff.1, hcoeff.2]
  · exact h1.2

/-- `Fintype` instance on `AlgPolyRep hq f k` over a finite field `F`. -/
noncomputable instance instFintypeAlgPolyRep (hq : 2 < Fintype.card F)
    (f : Equiv.Perm F) (k : ℕ) :
    Fintype (AlgPolyRep hq f k) :=
  Fintype.ofFinite _

end RepresentationSpaces

section CombRepresentations

variable {F : Type*} [Field F] [DecidableEq F]

/-- A combinatorial representation in `𝒞_{σ, k}` of a permutation `σ` of `ℙ¹(𝔽_q)`:
a degree-one rational function `ν ∈ PGL(2, F)` and tuple `b : Fin k → F` satisfying
`σ = ν ∘ (b_1, ∞) ∘ ⋯ ∘ (b_k, ∞)`. -/
@[ext]
structure CombRep (σ : Equiv.Perm (OnePoint F)) (k : ℕ) where
  /-- The leading degree-one rational function `ν ∈ PGL(2, F)`. -/
  mobius : PGL(2, F)
  /-- The `k`-tuple `(b_1, ..., b_k) ∈ F^k` of transposition endpoints. -/
  points : Fin k → F
  /-- The representation equation `σ = ν ∘ combWord points`. -/
  eq_perm : σ = pglPerm mobius * combWord points

/-- `𝒞_{σ, k}` is finite whenever `F` is finite. -/
instance instFiniteCombRep [Finite F] (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    Finite (CombRep σ k) :=
  Finite.of_injective (fun r : CombRep σ k ↦ (r.mobius, r.points)) fun _ _ h ↦
    CombRep.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- `Fintype` instance on `𝒞_{σ, k}` whenever `F` is finite. -/
noncomputable instance instFintypeCombRep [Finite F] (σ : Equiv.Perm (OnePoint F)) (k : ℕ) :
    Fintype (CombRep σ k) :=
  Fintype.ofFinite _

/-- Predicate stating that `extendPerm f` admits a combinatorial representation with `n`
`2`-cycles `(b_i, ∞)`. -/
def HasCombRep (f : Equiv.Perm F) (n : ℕ) : Prop :=
  Nonempty (CombRep (extendPerm f) n)

/-- Characterization of `HasCombRep`. -/
theorem hasCombRep_iff (f : Equiv.Perm F) (n : ℕ) :
    HasCombRep f n ↔ ∃ (ν : PGL(2, F)) (b : Fin n → F),
      extendPerm f = pglPerm ν * combWord b := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.mobius, r.points, r.eq_perm⟩
  · rintro ⟨ν, b, h⟩
    exact ⟨⟨ν, b, h⟩⟩

end CombRepresentations

end Papers.arxiv_2103_09064
