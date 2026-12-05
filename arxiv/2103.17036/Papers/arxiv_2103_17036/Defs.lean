module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.LagrangeReduction
public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction
public import PaperLib.NumberTheory.BinaryQuadraticForm.Polarization

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Gauss Binary Quadratic Forms (`arXiv:2103.17036v1`)

This module defines the Gauss convention `(a, b, c)` representing `a x² + 2 b x y + c y²` directly
on the canonical carrier `TauCeti.BinaryQuadraticForm ℤ`, together with its determinant, matrix
substitutions, containment and equivalence relations, contiguous forms, quadratic residuosity,
representation roots, Gauss reduction predicates for negative and positive non-square determinants,
Gauss primitivity, particular/complete characters, genus, characteristic numbers, and form
composition.

## Main declarations

* `Papers.arxiv_2103_17036.gaussForm`: `⟨a, 2 * b, c⟩ : TauCeti.BinaryQuadraticForm ℤ`.
* `Papers.arxiv_2103_17036.gaussDet`: the Gauss determinant `(f.b / 2) ^ 2 - f.a * f.c`.
* `Papers.arxiv_2103_17036.substForm`: substitution `f(M(x', y'))` via `adjAct M.adjugate f`.
* `Papers.arxiv_2103_17036.IsContainedIn`, `IsProperlyContainedIn`, `IsImproperlyContainedIn`,
  `IsEquiv`, `IsProperlyEquiv`, `IsImproperlyEquiv`, `IsContiguous`.
* `Papers.arxiv_2103_17036.IsQuadRes`, `reprRoot`, `BelongsToRoot`.
* `Papers.arxiv_2103_17036.IsNegReduced`, `IsPosReduced`.
* `Papers.arxiv_2103_17036.IsGaussPrimitive`, `FormIsQuadResMod`, `ScaledFormIsQuadResMod`,
  `HasPrimeCharRp`, `HasPrimeCharNp`, `HasMod4Char`, `HasMod8Char`, `HasMod8PairChar`,
  `SameGenus`, `IsPrincipalGenus`, `IsCharacteristicNumber`.
* `Papers.arxiv_2103_17036.IsTransformableWith`, `IsTransformableInto`, `compMinorGcd`,
  `IsCompositeOf`.

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), Section 1 (Defs. 1.1–1.15).

## Source notes

* Def. 1.7 (`main.tex:269–271`) prints strict inequalities and omits absolute values; `IsNegReduced`
  uses `gaussDet f < 0 ∧ 2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c|`, matching Section 1.2's
  proofs and examples (e.g. `(10, 5, 11)` and `(-10, -5, -11)` for determinant `-85`).
-/

public section

namespace Papers.arxiv_2103_17036

open Matrix TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Gauss binary quadratic forms and determinant -/

/-- A binary quadratic form `(a, b, c)` in Gauss's convention `a x² + 2 b x y + c y²`, realized as
the canonical `TauCeti.BinaryQuadraticForm ℤ` `⟨a, 2 * b, c⟩`. -/
def gaussForm (a b c : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨a, 2 * b, c⟩

/-- Definitional formula for `gaussForm`. -/
theorem gaussForm_def (a b c : ℤ) :
    gaussForm a b c = ⟨a, 2 * b, c⟩ := by
  rfl

/-- Leading coefficient of `gaussForm a b c`. -/
@[simp]
theorem gaussForm_a (a b c : ℤ) : (gaussForm a b c).a = a := by
  rfl

/-- Middle coefficient of `gaussForm a b c` in `BinaryQuadraticForm ℤ` is `2 * b`. -/
@[simp]
theorem gaussForm_b (a b c : ℤ) : (gaussForm a b c).b = 2 * b := by
  rfl

/-- Last coefficient of `gaussForm a b c`. -/
@[simp]
theorem gaussForm_c (a b c : ℤ) : (gaussForm a b c).c = c := by
  rfl

/-- Evaluating `gaussForm a b c` at `(x, y)` gives `a x² + 2 b x y + c y²`. -/
@[simp]
theorem gaussForm_eval (a b c x y : ℤ) :
    (gaussForm a b c).eval x y = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  simp only [gaussForm_def, eval_mk]

/-- Injectivity of `gaussForm` in its three parameters `(a, b, c)`. -/
@[simp]
theorem gaussForm_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} :
    gaussForm a₁ b₁ c₁ = gaussForm a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have ha : a₁ = a₂ := congrArg BinaryQuadraticForm.a h
    have hb : 2 * b₁ = 2 * b₂ := congrArg BinaryQuadraticForm.b h
    have hc : c₁ = c₂ := congrArg BinaryQuadraticForm.c h
    exact ⟨ha, by omega, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Predicate stating that `f : BinaryQuadraticForm ℤ` has an even middle coefficient, i.e., is
in Gauss's `(a, b, c)` form `a x² + 2 b x y + c y²`. -/
def IsGaussForm (f : BinaryQuadraticForm ℤ) : Prop :=
  2 ∣ f.b

/-- Definitional characterization of `IsGaussForm`. -/
theorem isGaussForm_iff {f : BinaryQuadraticForm ℤ} :
    IsGaussForm f ↔ 2 ∣ f.b :=
  Iff.rfl

/-- Every `gaussForm a b c` satisfies `IsGaussForm`. -/
@[simp]
theorem isGaussForm_gaussForm (a b c : ℤ) : IsGaussForm (gaussForm a b c) :=
  ⟨b, rfl⟩

/-- Scalar multiples preserve `IsGaussForm`. -/
@[simp]
theorem isGaussForm_smul (M : ℤ) {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    IsGaussForm (M • f) := by
  obtain ⟨b, hb⟩ := hf
  exact ⟨M * b, by simp [hb]; ring⟩

/-- The halved middle coefficient `b = f.b / 2` of a Gauss binary quadratic form. -/
def gaussB (f : BinaryQuadraticForm ℤ) : ℤ :=
  f.b / 2

/-- Definitional formula for `gaussB`. -/
theorem gaussB_def (f : BinaryQuadraticForm ℤ) :
    gaussB f = f.b / 2 := by
  rfl

/-- `gaussB` of `gaussForm a b c` is `b`. -/
@[simp]
theorem gaussB_gaussForm (a b c : ℤ) : gaussB (gaussForm a b c) = b := by
  simp [gaussB_def, gaussForm_def]

/-- `gaussB` scales linearly on Gauss forms. -/
@[simp]
theorem gaussB_smul (M : ℤ) {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    gaussB (M • f) = M * gaussB f := by
  obtain ⟨b, hb⟩ := hf
  simp only [gaussB_def, smul_b', smul_eq_mul, hb]
  have h1 : M * (2 * b) = 2 * (M * b) := by ring
  have h2 : 2 * b / 2 = b := by omega
  have h3 : 2 * (M * b) / 2 = M * b := by omega
  rw [h1, h2, h3]

/-- Reconstruction of a Gauss form from `f.a`, `gaussB f`, and `f.c`. -/
theorem gaussForm_reconstruct {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    gaussForm f.a (gaussB f) f.c = f := by
  obtain ⟨k, hk⟩ := hf
  ext <;> simp [gaussForm_def, gaussB_def, hk]

/-- The Gauss determinant `b² - a c` of a form `(a, b, c)` (i.e., `(f.b / 2)² - f.a * f.c`). -/
def gaussDet (f : BinaryQuadraticForm ℤ) : ℤ :=
  (gaussB f) ^ 2 - f.a * f.c

/-- Definitional formula for `gaussDet`. -/
theorem gaussDet_def (f : BinaryQuadraticForm ℤ) :
    gaussDet f = (gaussB f) ^ 2 - f.a * f.c := by
  rfl

/-- Gauss determinant of `gaussForm a b c` is `b² - a c`. -/
@[simp]
theorem gaussDet_gaussForm (a b c : ℤ) :
    gaussDet (gaussForm a b c) = b ^ 2 - a * c := by
  simp [gaussDet_def]

/-- For a Gauss form, `4 * gaussDet f = f.discrim`. -/
theorem four_mul_gaussDet_eq_discrim {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) :
    4 * gaussDet f = f.discrim := by
  obtain ⟨b, hb⟩ := hf
  simp only [gaussDet_def, gaussB_def, hb, discrim_def, _root_.discrim]
  have h2b : 2 * b / 2 = b := by omega
  rw [h2b]
  ring

/-- Discriminant of `gaussForm a b c` is `4 * (b² - a c)`. -/
@[simp]
theorem gaussForm_discrim (a b c : ℤ) :
    (gaussForm a b c).discrim = 4 * (b ^ 2 - a * c) := by
  simpa using (four_mul_gaussDet_eq_discrim (isGaussForm_gaussForm a b c)).symm

/-! ### Linear substitutions, containment, and equivalence -/

/-- The binary quadratic form obtained by linear substitution `(x, y) ↦ M(x', y')` in `f`,
realized via `TauCeti.BinaryQuadraticForm.adjAct M.adjugate f`. -/
def substForm (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    BinaryQuadraticForm ℤ :=
  adjAct M.adjugate f

/-- Definitional formula for `substForm`. -/
theorem substForm_def (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    substForm M f = adjAct M.adjugate f := by
  rfl

/-- Evaluating `substForm M f` at `(x', y')` equals `f.eval (M 0 0 * x' + M 0 1 * y')
(M 1 0 * x' + M 1 1 * y')`. -/
@[simp]
theorem substForm_eval (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ)
    (x' y' : ℤ) :
    (substForm M f).eval x' y' =
      f.eval (M 0 0 * x' + M 0 1 * y') (M 1 0 * x' + M 1 1 * y') := by
  simp only [substForm_def, eval_adjAct, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> ring

/-- Leading coefficient of `substForm M f`. -/
@[simp]
theorem substForm_a (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    (substForm M f).a = f.a * M 0 0 ^ 2 + f.b * M 0 0 * M 1 0 + f.c * M 1 0 ^ 2 := by
  simp only [substForm_def, adjAct_a, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Middle coefficient of `substForm M f`. -/
@[simp]
theorem substForm_b (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    (substForm M f).b =
      2 * f.a * M 0 0 * M 0 1 + f.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
        2 * f.c * M 1 0 * M 1 1 := by
  simp only [substForm_def, adjAct_b, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Last coefficient of `substForm M f`. -/
@[simp]
theorem substForm_c (M : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    (substForm M f).c = f.a * M 0 1 ^ 2 + f.b * M 0 1 * M 1 1 + f.c * M 1 1 ^ 2 := by
  simp only [substForm_def, adjAct_c, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Substitution preserves `IsGaussForm`. -/
@[simp]
theorem isGaussForm_substForm (M : Matrix (Fin 2) (Fin 2) ℤ) {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) : IsGaussForm (substForm M f) := by
  obtain ⟨b, hb⟩ := hf
  rw [isGaussForm_iff, substForm_b, hb]
  refine ⟨f.a * M 0 0 * M 0 1 + b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
    f.c * M 1 0 * M 1 1, ?_⟩
  ring

/-- Substituting into `gaussForm a b c` yields `gaussForm a' b' c'`. -/
theorem substForm_gaussForm (M : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ) :
    substForm M (gaussForm a b c) =
      gaussForm
        (a * M 0 0 ^ 2 + 2 * b * M 0 0 * M 1 0 + c * M 1 0 ^ 2)
        (a * M 0 0 * M 0 1 + b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + c * M 1 0 * M 1 1)
        (a * M 0 1 ^ 2 + 2 * b * M 0 1 * M 1 1 + c * M 1 1 ^ 2) := by
  ext <;> simp only [substForm_a, substForm_b, substForm_c, gaussForm_a, gaussForm_b,
    gaussForm_c]
  ring

/-- Identity matrix substitution fixes every form. -/
@[simp]
theorem substForm_one (f : BinaryQuadraticForm ℤ) :
    substForm (1 : Matrix (Fin 2) (Fin 2) ℤ) f = f := by
  simp [substForm_def]

/-- Sequential substitutions compose contragrediently: `substForm M₂ (substForm M₁ f) =
substForm (M₁ * M₂) f`. -/
theorem substForm_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) (f : BinaryQuadraticForm ℤ) :
    substForm M₂ (substForm M₁ f) = substForm (M₁ * M₂) f := by
  simp only [substForm_def, ← mul_adjAct]
  have hmat : M₂.adjugate * M₁.adjugate = (M₁ * M₂).adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  rw [hmat]

/-- For `γ : SL(2, ℤ)`, `substForm γ f = γ⁻¹ • f`. -/
theorem substForm_coe_specialLinearGroup (γ : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) :
    substForm (γ : Matrix (Fin 2) (Fin 2) ℤ) f = γ⁻¹ • f := by
  rw [substForm_def, ← adjAct_coe_specialLinearGroup]
  have hmat : (γ : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
  rw [hmat]

/-- Determinant scaling law under substitution: `gaussDet (substForm M f) =
gaussDet f * M.det ^ 2`. -/
theorem gaussDet_substForm (M : Matrix (Fin 2) (Fin 2) ℤ) {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) :
    gaussDet (substForm M f) = gaussDet f * M.det ^ 2 := by
  have h4 : 4 * gaussDet (substForm M f) = 4 * (gaussDet f * M.det ^ 2) := by
    rw [four_mul_gaussDet_eq_discrim (isGaussForm_substForm M hf), substForm_def, discrim_adjAct,
      Matrix.det_adjugate, ← four_mul_gaussDet_eq_discrim hf]
    have hn : Fintype.card (Fin 2) - 1 = 1 := by decide
    simp only [hn, pow_one]
    ring
  omega

/-- A form `f` contains `f'` (or `f` implies `f'`) if `f'` arises from `f` by an integer matrix
substitution `M`. -/
def IsContainedIn (f' f : BinaryQuadraticForm ℤ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, substForm M f = f'

/-- Unfolding characterization of `IsContainedIn`. -/
@[simp]
theorem isContainedIn_iff {f' f : BinaryQuadraticForm ℤ} :
    IsContainedIn f' f ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, substForm M f = f' :=
  Iff.rfl

/-- `f'` is properly contained in `f` if `f'` arises from `f` by a transformation of positive
determinant. -/
def IsProperlyContainedIn (f' f : BinaryQuadraticForm ℤ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧ substForm M f = f'

/-- Unfolding characterization of `IsProperlyContainedIn`. -/
@[simp]
theorem isProperlyContainedIn_iff {f' f : BinaryQuadraticForm ℤ} :
    IsProperlyContainedIn f' f ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧ substForm M f = f' :=
  Iff.rfl

/-- `f'` is improperly contained in `f` if `f'` arises from `f` by a transformation of negative
determinant. -/
def IsImproperlyContainedIn (f' f : BinaryQuadraticForm ℤ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det < 0 ∧ substForm M f = f'

/-- Unfolding characterization of `IsImproperlyContainedIn`. -/
@[simp]
theorem isImproperlyContainedIn_iff {f' f : BinaryQuadraticForm ℤ} :
    IsImproperlyContainedIn f' f ↔ ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det < 0 ∧ substForm M f = f' :=
  Iff.rfl

/-- Mutual containment of `f` and `f'` (Gauss equivalence). -/
def IsEquiv (f f' : BinaryQuadraticForm ℤ) : Prop :=
  IsContainedIn f' f ∧ IsContainedIn f f'

/-- Unfolding characterization of `IsEquiv`. -/
@[simp]
theorem isEquiv_iff {f f' : BinaryQuadraticForm ℤ} :
    IsEquiv f f' ↔ IsContainedIn f' f ∧ IsContainedIn f f' :=
  Iff.rfl

/-- Proper equivalence: mutual proper containment. -/
def IsProperlyEquiv (f f' : BinaryQuadraticForm ℤ) : Prop :=
  IsProperlyContainedIn f' f ∧ IsProperlyContainedIn f f'

/-- Unfolding characterization of `IsProperlyEquiv`. -/
@[simp]
theorem isProperlyEquiv_iff {f f' : BinaryQuadraticForm ℤ} :
    IsProperlyEquiv f f' ↔ IsProperlyContainedIn f' f ∧ IsProperlyContainedIn f f' :=
  Iff.rfl

/-- Improper equivalence: mutual improper containment. -/
def IsImproperlyEquiv (f f' : BinaryQuadraticForm ℤ) : Prop :=
  IsImproperlyContainedIn f' f ∧ IsImproperlyContainedIn f f'

/-- Unfolding characterization of `IsImproperlyEquiv`. -/
@[simp]
theorem isImproperlyEquiv_iff {f f' : BinaryQuadraticForm ℤ} :
    IsImproperlyEquiv f f' ↔ IsImproperlyContainedIn f' f ∧ IsImproperlyContainedIn f f' :=
  Iff.rfl

/-- Two forms `f₁ = (a, b, c)` and `f₂ = (a', b', c')` are contiguous (neighbors) if both are
Gauss forms sharing the same Gauss determinant, `f₁.c = f₂.a`, and
`gaussB f₁ ≡ -gaussB f₂ [ZMOD f₁.c]`. -/
def IsContiguous (f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
    gaussDet f₁ = gaussDet f₂ ∧ f₁.c = f₂.a ∧ gaussB f₁ ≡ -gaussB f₂ [ZMOD f₁.c]

/-- Unfolding characterization of `IsContiguous`. -/
@[simp]
theorem isContiguous_iff {f₁ f₂ : BinaryQuadraticForm ℤ} :
    IsContiguous f₁ f₂ ↔
      IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
        gaussDet f₁ = gaussDet f₂ ∧ f₁.c = f₂.a ∧ gaussB f₁ ≡ -gaussB f₂ [ZMOD f₁.c] :=
  Iff.rfl

/-- Left form of a contiguous pair is a Gauss form. -/
theorem IsContiguous.isGaussForm_left {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsContiguous f₁ f₂) : IsGaussForm f₁ :=
  h.1

/-- Right form of a contiguous pair is a Gauss form. -/
theorem IsContiguous.isGaussForm_right {f₁ f₂ : BinaryQuadraticForm ℤ}
    (h : IsContiguous f₁ f₂) : IsGaussForm f₂ :=
  h.2.1

/-! ### Quadratic residues and representation roots -/

/-- `a` is a quadratic residue modulo `m` (`x² ≡ a [ZMOD m]` for some `x : ℤ`). -/
def IsQuadRes (m a : ℤ) : Prop :=
  ∃ x : ℤ, x ^ 2 ≡ a [ZMOD m]

/-- Unfolding characterization of `IsQuadRes`. -/
@[simp]
theorem isQuadRes_iff {m a : ℤ} :
    IsQuadRes m a ↔ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD m] :=
  Iff.rfl

/-- Canonical square root `ϑ = μ (b m + c n) - ν (a m + b n)` attached to a coprime representation
`f.eval m n = M`, constructed using `Int.gcdA m n` and `Int.gcdB m n`. -/
def reprRoot (f : BinaryQuadraticForm ℤ) (m n : ℤ) : ℤ :=
  Int.gcdA m n * (gaussB f * m + f.c * n) - Int.gcdB m n * (f.a * m + gaussB f * n)

/-- Definitional formula for `reprRoot`. -/
theorem reprRoot_def (f : BinaryQuadraticForm ℤ) (m n : ℤ) :
    reprRoot f m n =
      Int.gcdA m n * (gaussB f * m + f.c * n) - Int.gcdB m n * (f.a * m + gaussB f * n) := by
  rfl

/-- The representation `(m, n)` of `M` by a Gauss form `f` belongs to the value `ϑ` of
`√(gaussDet f) mod M`. -/
def BelongsToRoot (f : BinaryQuadraticForm ℤ) (m n ϑ M : ℤ) : Prop :=
  IsGaussForm f ∧ IsCoprime m n ∧ f.eval m n = M ∧
    ∃ μ ν : ℤ, μ * m + ν * n = 1 ∧
      ϑ ≡ μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n) [ZMOD M]

/-- Definitional characterization of `BelongsToRoot`. -/
theorem belongsToRoot_def (f : BinaryQuadraticForm ℤ) (m n ϑ M : ℤ) :
    BelongsToRoot f m n ϑ M =
      (IsGaussForm f ∧ IsCoprime m n ∧ f.eval m n = M ∧
        ∃ μ ν : ℤ, μ * m + ν * n = 1 ∧
          ϑ ≡ μ * (gaussB f * m + f.c * n) - ν * (f.a * m + gaussB f * n) [ZMOD M]) := by
  rfl

/-- A form admitting a representation belonging to a root is a Gauss form. -/
theorem BelongsToRoot.isGaussForm {f : BinaryQuadraticForm ℤ} {m n ϑ M : ℤ}
    (h : BelongsToRoot f m n ϑ M) : IsGaussForm f :=
  h.1

/-! ### Reduced forms for negative and positive non-square determinants -/

/-- A Gauss form `(A, B, C)` of negative determinant `-D < 0` is reduced when
`2 |B| ≤ |A| ≤ |C|`. -/
def IsNegReduced (f : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f ∧ gaussDet f < 0 ∧ 2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c|

/-- Unfolding characterization of `IsNegReduced`. -/
@[simp]
theorem isNegReduced_iff {f : BinaryQuadraticForm ℤ} :
    IsNegReduced f ↔
      IsGaussForm f ∧ gaussDet f < 0 ∧ 2 * |gaussB f| ≤ |f.a| ∧ |f.a| ≤ |f.c| :=
  Iff.rfl

/-- Every negative-determinant reduced form is a Gauss form. -/
theorem IsNegReduced.isGaussForm {f : BinaryQuadraticForm ℤ} (h : IsNegReduced f) :
    IsGaussForm f :=
  h.1

/-- Positive non-vacuity witness for `IsNegReduced`. -/
theorem exists_isNegReduced : ∃ f : BinaryQuadraticForm ℤ, IsNegReduced f :=
  ⟨gaussForm 1 0 1, by simp⟩

/-- Negative non-vacuity witness for `IsNegReduced`. -/
theorem exists_not_isNegReduced : ∃ f : BinaryQuadraticForm ℤ, ¬ IsNegReduced f :=
  ⟨gaussForm 1 0 (-1), by simp⟩

/-- A non-Gauss form `⟨2, 3, 2⟩` (`2 ∤ 3`) is not `IsNegReduced` despite `/ 2` truncation. -/
theorem not_isNegReduced_nonGauss : ¬ IsNegReduced (⟨2, 3, 2⟩ : BinaryQuadraticForm ℤ) := by
  intro h
  have hb : (2 : ℤ) ∣ 3 := h.1
  omega

/-- A Gauss form `(A, B, C)` of positive non-square determinant `D` is reduced when `0 < B < √D`
and `√D - B < |A| < √D + B`. -/
def IsPosReduced (f : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f ∧ 0 < gaussDet f ∧ ¬ IsSquare (gaussDet f) ∧ 0 < gaussB f ∧
    (gaussB f : ℝ) < Real.sqrt (gaussDet f : ℝ) ∧
    Real.sqrt (gaussDet f : ℝ) - gaussB f < |f.a| ∧
    (|f.a| : ℝ) < Real.sqrt (gaussDet f : ℝ) + gaussB f

/-- Unfolding characterization of `IsPosReduced`. -/
@[simp]
theorem isPosReduced_iff {f : BinaryQuadraticForm ℤ} :
    IsPosReduced f ↔
      IsGaussForm f ∧ 0 < gaussDet f ∧ ¬ IsSquare (gaussDet f) ∧ 0 < gaussB f ∧
        (gaussB f : ℝ) < Real.sqrt (gaussDet f : ℝ) ∧
        Real.sqrt (gaussDet f : ℝ) - gaussB f < |f.a| ∧
        (|f.a| : ℝ) < Real.sqrt (gaussDet f : ℝ) + gaussB f :=
  Iff.rfl

/-- Every positive-determinant reduced form is a Gauss form. -/
theorem IsPosReduced.isGaussForm {f : BinaryQuadraticForm ℤ} (h : IsPosReduced f) :
    IsGaussForm f :=
  h.1

/-- A non-Gauss form `⟨1, 3, -1⟩` (`2 ∤ 3`) is not `IsPosReduced` despite `/ 2` truncation. -/
theorem not_isPosReduced_nonGauss : ¬ IsPosReduced (⟨1, 3, -1⟩ : BinaryQuadraticForm ℤ) := by
  intro h
  have hb : (2 : ℤ) ∣ 3 := h.1
  omega

/-! ### Primitivity, quadratic residuosity of forms, characters, and genus -/

/-- A Gauss form `(a, b, c)` is primitive when `gcd(a, b, c) = 1`. -/
def IsGaussPrimitive (f : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f ∧ Int.gcd f.a (Int.gcd (gaussB f) f.c) = 1

/-- Unfolding characterization of `IsGaussPrimitive`. -/
@[simp]
theorem isGaussPrimitive_iff {f : BinaryQuadraticForm ℤ} :
    IsGaussPrimitive f ↔ IsGaussForm f ∧ Int.gcd f.a (Int.gcd (gaussB f) f.c) = 1 :=
  Iff.rfl

/-- Every Gauss-primitive form is a Gauss form. -/
theorem IsGaussPrimitive.isGaussForm {f : BinaryQuadraticForm ℤ} (h : IsGaussPrimitive f) :
    IsGaussForm f :=
  h.1

/-- A non-Gauss form `⟨2, 3, 2⟩` (`2 ∤ 3`) is not `IsGaussPrimitive` despite `/ 2` truncation. -/
theorem not_isGaussPrimitive_nonGauss :
    ¬ IsGaussPrimitive (⟨2, 3, 2⟩ : BinaryQuadraticForm ℤ) := by
  intro h
  have hb : (2 : ℤ) ∣ 3 := h.1
  omega

/-- Every form that is `TauCeti.BinaryQuadraticForm.IsPrimitive` (`gcd(a, 2b, c) = 1`) is also
Gauss-primitive (`gcd(a, b, c) = 1`). -/
theorem isGaussPrimitive_of_isPrimitive {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : f.IsPrimitive) : IsGaussPrimitive f := by
  rw [isGaussPrimitive_iff]
  refine ⟨hf, ?_⟩
  rw [isPrimitive_iff, content_def] at hprim
  obtain ⟨b, hb⟩ := hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  rw [hb] at hprim
  rw [hgb]
  apply Nat.dvd_one.mp
  have hdvd : Int.gcd f.a (Int.gcd b f.c) ∣ Int.gcd f.a (Int.gcd (2 * b) f.c) := by
    refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hbc : Int.gcd b f.c ∣ Int.gcd (2 * b) f.c := by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      rw [← Int.natCast_dvd]
      exact dvd_trans (Int.gcd_dvd_left (a := b) (b := f.c)) (dvd_mul_left b 2)
    exact dvd_trans (Nat.gcd_dvd_right _ _) hbc
  simpa [hprim] using hdvd

/-- A Gauss-primitive form `(a, b, c)` fails proper primitivity only when `a` and `c` are both
even and `b` is odd, forcing `b² - ac ≡ 1 [ZMOD 4]`. Hence `IsGaussPrimitive f` implies
`f.IsPrimitive` whenever `gaussDet f % 4 ≠ 1`. -/
theorem isPrimitive_of_isGaussPrimitive_of_det_mod_four {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hprim : IsGaussPrimitive f) (hdet : gaussDet f % 4 ≠ 1) :
    f.IsPrimitive := by
  obtain ⟨b, hb⟩ := hf
  have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hprim_gcd : Int.gcd f.a (Int.gcd b f.c) = 1 := by
    simpa [isGaussPrimitive_iff, hgb] using hprim.2
  rw [isPrimitive_iff, content_def, hb]
  set g := Int.gcd f.a (Int.gcd (2 * b) f.c)
  have hg2 : g ∣ 2 := by
    have hga : (g : ℤ) ∣ 2 * f.a := dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) 2
    have hgb2 : (g : ℤ) ∣ 2 * b :=
      (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    have hgc : (g : ℤ) ∣ 2 * f.c :=
      dvd_mul_of_dvd_right ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)) 2
    have hd : g ∣ Int.gcd (2 * f.a) (Int.gcd (2 * b) (2 * f.c)) :=
      Int.dvd_gcd hga (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hgb2 hgc))
    have hgcd2 : Int.gcd (2 * f.a) (Int.gcd (2 * b) (2 * f.c)) = 2 := by
      simp [Int.gcd_mul_left, hprim_gcd]
    rwa [hgcd2] at hd
  have hgpos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by rw [hg0] at hg2; omega
  have hgle : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hg_cases : g = 1 ∨ g = 2 := by omega
  rcases hg_cases with h1 | hg
  · exact h1
  · exfalso
    have ha2 : (2 : ℤ) ∣ f.a := by
      have h := Int.gcd_dvd_left f.a (Int.gcd (2 * b) f.c)
      change (g : ℤ) ∣ f.a at h
      rwa [hg, Nat.cast_ofNat] at h
    have hc2 : (2 : ℤ) ∣ f.c := by
      have h := (Int.gcd_dvd_right f.a (Int.gcd (2 * b) f.c)).trans (Int.gcd_dvd_right _ _)
      change (g : ℤ) ∣ f.c at h
      rwa [hg, Nat.cast_ofNat] at h
    rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hd2 : 2 ∣ Int.gcd f.a (Int.gcd b f.c) :=
        Int.dvd_gcd ha2 (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd ⟨m, by omega⟩ hc2))
      rw [hprim_gcd] at hd2
      omega
    · obtain ⟨a', ha'⟩ := ha2
      obtain ⟨c', hc'⟩ := hc2
      have hdet1 : gaussDet f = 4 * (m * (m + 1) - a' * c') + 1 := by
        rw [gaussDet_def, hgb, hm, ha', hc']
        ring
      omega

/-- For any Gauss form with `gaussDet f % 4 ∈ {0, 2, 3}`, proper primitivity (`f.IsPrimitive`)
and Gauss primitivity (`IsGaussPrimitive f`) coincide. -/
theorem isPrimitive_iff_isGaussPrimitive_of_det_mod_four {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f)
    (hdet : gaussDet f % 4 = 0 ∨ gaussDet f % 4 = 2 ∨ gaussDet f % 4 = 3) :
    f.IsPrimitive ↔ IsGaussPrimitive f :=
  ⟨isGaussPrimitive_of_isPrimitive hf,
    fun hprim ↦ isPrimitive_of_isGaussPrimitive_of_det_mod_four hf hprim (by omega)⟩

/-- A Gauss form `f = (a, b, c)` is a quadratic residue modulo `m` with root `(g, h)` if `g² ≡ a`,
`g h ≡ b`, and `h² ≡ c [ZMOD m]`. -/
def FormIsQuadResMod (f : BinaryQuadraticForm ℤ) (m : ℤ) : Prop :=
  IsGaussForm f ∧
    ∃ g h : ℤ, g ^ 2 ≡ f.a [ZMOD m] ∧ g * h ≡ gaussB f [ZMOD m] ∧ h ^ 2 ≡ f.c [ZMOD m]

/-- Unfolding characterization of `FormIsQuadResMod`. -/
@[simp]
theorem formIsQuadResMod_iff {f : BinaryQuadraticForm ℤ} {m : ℤ} :
    FormIsQuadResMod f m ↔
      IsGaussForm f ∧
        ∃ g h : ℤ, g ^ 2 ≡ f.a [ZMOD m] ∧ g * h ≡ gaussB f [ZMOD m] ∧ h ^ 2 ≡ f.c [ZMOD m] :=
  Iff.rfl

/-- A form satisfying `FormIsQuadResMod f m` is a Gauss form. -/
theorem FormIsQuadResMod.isGaussForm {f : BinaryQuadraticForm ℤ} {m : ℤ}
    (h : FormIsQuadResMod f m) : IsGaussForm f :=
  h.1

/-- A scaled form `M • f` (`f` a Gauss form, `M` coprime to `m`) is a quadratic residue
modulo `m`. -/
def ScaledFormIsQuadResMod (M : ℤ) (f : BinaryQuadraticForm ℤ) (m : ℤ) : Prop :=
  IsGaussForm f ∧ IsCoprime M m ∧ FormIsQuadResMod (M • f) m

/-- Unfolding characterization of `ScaledFormIsQuadResMod`. -/
@[simp]
theorem scaledFormIsQuadResMod_iff {M : ℤ} {f : BinaryQuadraticForm ℤ} {m : ℤ} :
    ScaledFormIsQuadResMod M f m ↔ IsGaussForm f ∧ IsCoprime M m ∧ FormIsQuadResMod (M • f) m :=
  Iff.rfl

/-- A form satisfying `ScaledFormIsQuadResMod M f m` is a Gauss form. -/
theorem ScaledFormIsQuadResMod.isGaussForm {M : ℤ} {f : BinaryQuadraticForm ℤ} {m : ℤ}
    (h : ScaledFormIsQuadResMod M f m) : IsGaussForm f :=
  h.1

/-- A non-Gauss form `⟨1, 1, 1⟩` (`2 ∤ 1`) does not satisfy `ScaledFormIsQuadResMod` even for even
scalings `M = 2`. -/
theorem not_scaledFormIsQuadResMod_nonGauss :
    ¬ ScaledFormIsQuadResMod 2 (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ) 3 := by
  intro h
  have hb : (2 : ℤ) ∣ 1 := h.1
  omega

/-- The particular character `Rp` at a prime `p`: every value represented by `f` not divisible by
`p` is a quadratic residue modulo `p`. -/
def HasPrimeCharRp (f : BinaryQuadraticForm ℤ) (p : ℕ) : Prop :=
  ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → ¬ (p : ℤ) ∣ m → IsQuadRes p m

/-- Unfolding characterization of `HasPrimeCharRp`. -/
theorem hasPrimeCharRp_iff {f : BinaryQuadraticForm ℤ} {p : ℕ} :
    HasPrimeCharRp f p ↔
      ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → ¬ (p : ℤ) ∣ m → IsQuadRes p m :=
  Iff.rfl

/-- The particular character `Np` at a prime `p`: every value represented by `f` not divisible by
`p` is a quadratic nonresidue modulo `p`. -/
def HasPrimeCharNp (f : BinaryQuadraticForm ℤ) (p : ℕ) : Prop :=
  ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → ¬ (p : ℤ) ∣ m → ¬ IsQuadRes p m

/-- Unfolding characterization of `HasPrimeCharNp`. -/
theorem hasPrimeCharNp_iff {f : BinaryQuadraticForm ℤ} {p : ℕ} :
    HasPrimeCharNp f p ↔
      ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → ¬ (p : ℤ) ∣ m → ¬ IsQuadRes p m :=
  Iff.rfl

/-- The particular character `r, 4`: every odd integer represented by `f` is congruent to `r`
modulo `4`. -/
def HasMod4Char (f : BinaryQuadraticForm ℤ) (r : ℤ) : Prop :=
  ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 4 = r % 4

/-- Unfolding characterization of `HasMod4Char`. -/
theorem hasMod4Char_iff {f : BinaryQuadraticForm ℤ} {r : ℤ} :
    HasMod4Char f r ↔ ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 4 = r % 4 :=
  Iff.rfl

/-- The particular character `r, 8`: every odd integer represented by `f` is congruent to `r`
modulo `8`. -/
def HasMod8Char (f : BinaryQuadraticForm ℤ) (r : ℤ) : Prop :=
  ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 8 = r % 8

/-- Unfolding characterization of `HasMod8Char`. -/
theorem hasMod8Char_iff {f : BinaryQuadraticForm ℤ} {r : ℤ} :
    HasMod8Char f r ↔ ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 8 = r % 8 :=
  Iff.rfl

/-- The particular character `r₁ & r₂, 8`: every odd integer represented by `f` is congruent to
`r₁` or `r₂` modulo `8`. -/
def HasMod8PairChar (f : BinaryQuadraticForm ℤ) (r₁ r₂ : ℤ) : Prop :=
  ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 8 = r₁ % 8 ∨ m % 8 = r₂ % 8

/-- Unfolding characterization of `HasMod8PairChar`. -/
theorem hasMod8PairChar_iff {f : BinaryQuadraticForm ℤ} {r₁ r₂ : ℤ} :
    HasMod8PairChar f r₁ r₂ ↔
      ∀ m : ℤ, (∃ x y : ℤ, f.eval x y = m) → Odd m → m % 8 = r₁ % 8 ∨ m % 8 = r₂ % 8 :=
  Iff.rfl

/-- Two primitive Gauss forms `f₁, f₂` of the same nonzero determinant `D` lie in the same genus
when they agree on every particular character (`Rp`/`Np` at odd prime divisors of `D`, `mod 4`,
and `mod 8` when applicable). -/
def SameGenus (f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
    gaussDet f₁ = gaussDet f₂ ∧ gaussDet f₁ ≠ 0 ∧
    IsGaussPrimitive f₁ ∧ IsGaussPrimitive f₂ ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ gaussDet f₁ →
      (HasPrimeCharRp f₁ p ↔ HasPrimeCharRp f₂ p)) ∧
    (((4 : ℤ) ∣ gaussDet f₁ ∨ gaussDet f₁ % 4 = 3) →
      (HasMod4Char f₁ 1 ↔ HasMod4Char f₂ 1)) ∧
    ((8 : ℤ) ∣ gaussDet f₁ →
      ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f₁ r ↔ HasMod8Char f₂ r) ∧
    (gaussDet f₁ % 8 = 2 → (HasMod8PairChar f₁ 1 7 ↔ HasMod8PairChar f₂ 1 7)) ∧
    (gaussDet f₁ % 8 = 6 → (HasMod8PairChar f₁ 1 3 ↔ HasMod8PairChar f₂ 1 3))

/-- Unfolding characterization of `SameGenus`. -/
theorem sameGenus_iff {f₁ f₂ : BinaryQuadraticForm ℤ} :
    SameGenus f₁ f₂ ↔
      IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
        gaussDet f₁ = gaussDet f₂ ∧ gaussDet f₁ ≠ 0 ∧
        IsGaussPrimitive f₁ ∧ IsGaussPrimitive f₂ ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ gaussDet f₁ →
          (HasPrimeCharRp f₁ p ↔ HasPrimeCharRp f₂ p)) ∧
        (((4 : ℤ) ∣ gaussDet f₁ ∨ gaussDet f₁ % 4 = 3) →
          (HasMod4Char f₁ 1 ↔ HasMod4Char f₂ 1)) ∧
        ((8 : ℤ) ∣ gaussDet f₁ →
          ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f₁ r ↔ HasMod8Char f₂ r) ∧
        (gaussDet f₁ % 8 = 2 → (HasMod8PairChar f₁ 1 7 ↔ HasMod8PairChar f₂ 1 7)) ∧
        (gaussDet f₁ % 8 = 6 → (HasMod8PairChar f₁ 1 3 ↔ HasMod8PairChar f₂ 1 3)) :=
  Iff.rfl

/-- Left form in `SameGenus` is a Gauss form. -/
theorem SameGenus.isGaussForm_left {f₁ f₂ : BinaryQuadraticForm ℤ} (h : SameGenus f₁ f₂) :
    IsGaussForm f₁ :=
  h.1

/-- Right form in `SameGenus` is a Gauss form. -/
theorem SameGenus.isGaussForm_right {f₁ f₂ : BinaryQuadraticForm ℤ} (h : SameGenus f₁ f₂) :
    IsGaussForm f₂ :=
  h.2.1

/-- A primitive Gauss form lies in the principal genus when it is in the same genus as the
principal form `(1, 0, -gaussDet f)`. -/
def IsPrincipalGenus (f : BinaryQuadraticForm ℤ) : Prop :=
  SameGenus f (gaussForm 1 0 (-gaussDet f))

/-- Unfolding characterization of `IsPrincipalGenus`. -/
@[simp]
theorem isPrincipalGenus_iff {f : BinaryQuadraticForm ℤ} :
    IsPrincipalGenus f ↔ SameGenus f (gaussForm 1 0 (-gaussDet f)) :=
  Iff.rfl

/-- An integer `M` is a characteristic number of a primitive Gauss form `f` of nonzero determinant
`D` when `M` is coprime to `D` and determines all particular characters of `f` at odd primes
dividing `D`, and mod `4` (resp. `8`) whenever `4 ∣ D` (resp. `8 ∣ D`). -/
def IsCharacteristicNumber (M : ℤ) (f : BinaryQuadraticForm ℤ) : Prop :=
  IsGaussForm f ∧ IsGaussPrimitive f ∧ gaussDet f ≠ 0 ∧ IsCoprime M (gaussDet f) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ gaussDet f →
      (HasPrimeCharRp f p ↔ IsQuadRes p M)) ∧
    ((4 : ℤ) ∣ gaussDet f → (HasMod4Char f 1 ↔ M % 4 = 1)) ∧
    ((8 : ℤ) ∣ gaussDet f →
      ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f r ↔ M % 8 = r)

/-- Unfolding characterization of `IsCharacteristicNumber`. -/
theorem isCharacteristicNumber_iff {M : ℤ} {f : BinaryQuadraticForm ℤ} :
    IsCharacteristicNumber M f ↔
      IsGaussForm f ∧ IsGaussPrimitive f ∧ gaussDet f ≠ 0 ∧ IsCoprime M (gaussDet f) ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ gaussDet f →
          (HasPrimeCharRp f p ↔ IsQuadRes p M)) ∧
        ((4 : ℤ) ∣ gaussDet f → (HasMod4Char f 1 ↔ M % 4 = 1)) ∧
        ((8 : ℤ) ∣ gaussDet f →
          ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f r ↔ M % 8 = r) :=
  Iff.rfl

/-- A form having a characteristic number is a Gauss form. -/
theorem IsCharacteristicNumber.isGaussForm {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (h : IsCharacteristicNumber M f) : IsGaussForm f :=
  h.1

/-! ### Composition of binary quadratic forms (Def. 1.15) and power classes -/

/-- `F` transforms into the product `f₁ * f₂` via the specific bilinear substitution
`(p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄)`. -/
def IsTransformableWith (F f₁ f₂ : BinaryQuadraticForm ℤ)
    (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ,
    F.eval (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂)
      (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂) =
      f₁.eval x₁ y₁ * f₂.eval x₂ y₂

/-- Unfolding characterization of `IsTransformableWith`. -/
theorem isTransformableWith_iff {F f₁ f₂ : BinaryQuadraticForm ℤ}
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ} :
    IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ↔
      ∀ x₁ y₁ x₂ y₂ : ℤ,
        F.eval (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂)
          (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂) =
          f₁.eval x₁ y₁ * f₂.eval x₂ y₂ :=
  Iff.rfl

/-- `F` is transformable into `f₁ * f₂` if there exists a bilinear substitution. -/
def IsTransformableInto (F f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  ∃ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ, IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄

/-- Unfolding characterization of `IsTransformableInto`. -/
theorem isTransformableInto_iff {F f₁ f₂ : BinaryQuadraticForm ℤ} :
    IsTransformableInto F f₁ f₂ ↔
      ∃ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ, IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ :=
  Iff.rfl

/-- Greatest common divisor `k` of the six `2 × 2` minors `P, Q, R, S, T, U` of the bilinear
substitution `(p₁..p₄, q₁..q₄)`. -/
def compMinorGcd (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : ℕ :=
  Int.gcd (p₁ * q₂ - q₁ * p₂)
    (Int.gcd (p₁ * q₃ - q₁ * p₃)
      (Int.gcd (p₁ * q₄ - q₁ * p₄)
        (Int.gcd (p₂ * q₃ - q₂ * p₃)
          (Int.gcd (p₂ * q₄ - q₂ * p₄) (p₃ * q₄ - q₃ * p₄)))))

/-- Definitional formula for `compMinorGcd`. -/
theorem compMinorGcd_def (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) :
    compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ =
      Int.gcd (p₁ * q₂ - q₁ * p₂)
        (Int.gcd (p₁ * q₃ - q₁ * p₃)
          (Int.gcd (p₁ * q₄ - q₁ * p₄)
            (Int.gcd (p₂ * q₃ - q₂ * p₃)
              (Int.gcd (p₂ * q₄ - q₂ * p₄) (p₃ * q₄ - q₃ * p₄))))) := by
  rfl

/-- `F` is a composite of `f₁` and `f₂` when `F` transforms into `f₁ * f₂` via a bilinear
substitution whose six minors have gcd `1`. -/
def IsCompositeOf (F f₁ f₂ : BinaryQuadraticForm ℤ) : Prop :=
  ∃ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ,
    IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
      compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 1

/-- Unfolding characterization of `IsCompositeOf`. -/
theorem isCompositeOf_iff {F f₁ f₂ : BinaryQuadraticForm ℤ} :
    IsCompositeOf F f₁ f₂ ↔
      ∃ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ,
        IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
          compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 1 :=
  Iff.rfl

/-- Inductive relation capturing forms in the `n`-th power class `n • C` generated from `C`
via `IsCompositeOf` and `IsProperlyEquiv` (`main.tex:1245-1248`). -/
inductive InPowerClass (f : BinaryQuadraticForm ℤ) : ℕ → BinaryQuadraticForm ℤ → Prop
  | one : InPowerClass f 1 f
  | equiv {n : ℕ} {g g' : BinaryQuadraticForm ℤ} :
      InPowerClass f n g → IsProperlyEquiv g g' → InPowerClass f n g'
  | comp {n m : ℕ} {g h F : BinaryQuadraticForm ℤ} :
      InPowerClass f n g → InPowerClass f m h → IsCompositeOf F g h →
        gaussDet F = gaussDet f → InPowerClass f (n + m) F

end Papers.arxiv_2103_17036
