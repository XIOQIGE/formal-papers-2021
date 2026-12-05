module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2105_00188.Defs
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real

/-!
# Concrete Value Quantales

This module formalizes the concrete value quantales of Uli Fahrenberg, Christian Johnsen, Georg
Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`), wrapped as dedicated structures over canonical `Mathlib` carriers (`Bool`,
`ℝ≥0∞`, and `unitInterval`) under standard Lean axioms:

1. `BoolQuantale`: the Boolean quantale $(2, \le, \sqcap, 1)$ equipped with
   `CompleteAtomicBooleanAlgebra`, `UnitalQuantale`, and `ModalQuantale` (`dom = id`, `cod = id`).
2. `LawvereQuantale`: the Lawvere quantale $(\mathbb{R}_+^\infty, \ge, +, 0)$ equipped with
   `CompleteLinearOrder` (hence `CompleteLattice` and `CompleteDistribLattice`), `UnitalQuantale`,
   and proof of non-Booleanness.
3. `ProbUnitQuantale`: the multiplicative unit-interval quantale $([0, 1], \le, \cdot, 1)$ together
   with the explicit quantale order isomorphism `lawvereEquivProbUnit` via $x \mapsto e^{-x}$ and
   $y \mapsto -\ln y$.
4. `UnitIntervalMinQuantale` $([0, 1], \le, \min, 1)$, `UnitIntervalMaxQuantale`
   $([0, 1], \ge, \max, 0)$, `ENNRealMinQuantale` $(\mathbb{R}_+^\infty, \le, \min, \infty)$, and
   `ENNRealMaxQuantale` $(\mathbb{R}_+^\infty, \ge, \max, 0)$.

## Main declarations

- `Papers.arxiv_2105_00188.BoolQuantale`
- `Papers.arxiv_2105_00188.LawvereQuantale`
- `Papers.arxiv_2105_00188.ProbUnitQuantale`, `Papers.arxiv_2105_00188.lawvereEquivProbUnit`
- `Papers.arxiv_2105_00188.UnitIntervalMinQuantale`,
  `Papers.arxiv_2105_00188.UnitIntervalMaxQuantale`,
  `Papers.arxiv_2105_00188.ENNRealMinQuantale`,
  `Papers.arxiv_2105_00188.ENNRealMaxQuantale`

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 4 (`\label{ex:value-quantales}`, lines 1142–1167).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md` and
`Papers/arxiv_2105_00188/Errata.lean`.
-/

public section

namespace Papers.arxiv_2105_00188

open scoped ENNReal NNReal

private lemma not_exists_compl_of_strict_between {L : Type*} [LinearOrder L] [BoundedOrder L]
    {x : L} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    ¬∃ compl : L → L, ∀ a : L, a ⊓ compl a = ⊥ ∧ a ⊔ compl a = ⊤ := by
  rintro ⟨compl, h⟩
  rcases le_total x (compl x) with hle | hle
  · exact hbot (by rw [← (h x).1, inf_eq_left.mpr hle])
  · exact htop (by rw [← (h x).2, sup_eq_left.mpr hle])

/-! ### 1. The Boolean Quantale `BoolQuantale` -/

/-- Two-element Boolean value quantale `(2, ≤, ⊓, 1)` wrapping `Bool`. -/
@[ext]
structure BoolQuantale where
  /-- Wrap a Boolean truth value `b : Bool` as an element of `BoolQuantale`. -/
  ofBool ::
  /-- Underlying Boolean truth value `b : Bool`. -/
  toBool : Bool
  deriving DecidableEq

namespace BoolQuantale

/-- Equivalence between `BoolQuantale` and `Bool`. -/
def equivBool : BoolQuantale ≃ Bool := ⟨toBool, ofBool, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] lemma equivBool_apply (x : BoolQuantale) : equivBool x = x.toBool := by rfl
@[simp] lemma equivBool_symm_apply (b : Bool) : equivBool.symm b = ofBool b := by rfl

/-- Finite enumeration of `BoolQuantale` inherited from `Bool`. -/
instance instFintype : Fintype BoolQuantale := Fintype.ofEquiv Bool equivBool.symm

/-- Complete atomic Boolean algebra structure on `BoolQuantale`. -/
noncomputable instance instCompleteAtomicBooleanAlgebra :
    CompleteAtomicBooleanAlgebra BoolQuantale :=
  let _ : CompleteAtomicBooleanAlgebra Bool := Fintype.toCompleteAtomicBooleanAlgebra Bool
  equivBool.completeAtomicBooleanAlgebra

@[simp] lemma le_iff {x y : BoolQuantale} : x ≤ y ↔ (x.toBool = true → y.toBool = true) :=
  Bool.le_iff_imp
@[simp] lemma toBool_top : (⊤ : BoolQuantale).toBool = true := by rfl
@[simp] lemma toBool_bot : (⊥ : BoolQuantale).toBool = false := by rfl
@[simp] lemma toBool_sup (x y : BoolQuantale) : (x ⊔ y).toBool = (x.toBool || y.toBool) := by rfl
@[simp] lemma toBool_inf (x y : BoolQuantale) : (x ⊓ y).toBool = (x.toBool && y.toBool) := by rfl
@[simp] lemma toBool_compl (x : BoolQuantale) : xᶜ.toBool = !x.toBool := by rfl

lemma eq_bot_or_eq_top (x : BoolQuantale) : x = ⊥ ∨ x = ⊤ := by
  rcases x with ⟨false | true⟩
  · exact .inl rfl
  · exact .inr rfl

/-- Multiplicative unit `1 = ⊤` (`ofBool true`) on `BoolQuantale`. -/
instance instOne : One BoolQuantale := ⟨ofBool true⟩
/-- Quantale multiplication `x * y = x ⊓ y` on `BoolQuantale`. -/
instance instMul : Mul BoolQuantale := ⟨fun x y ↦ ofBool (x.toBool && y.toBool)⟩

lemma one_def : (1 : BoolQuantale) = ⊤ := by rfl
lemma mul_def (x y : BoolQuantale) : x * y = x ⊓ y := by rfl

@[simp] lemma toBool_one : (1 : BoolQuantale).toBool = true := by rfl
@[simp] lemma toBool_mul (x y : BoolQuantale) : (x * y).toBool = (x.toBool && y.toBool) := by rfl
@[simp] lemma one_ne_bot : (1 : BoolQuantale) ≠ ⊥ := fun h ↦ by simpa using congrArg toBool h
@[simp] lemma top_ne_bot : (⊤ : BoolQuantale) ≠ ⊥ := one_ne_bot

/-- Unital quantale structure on `BoolQuantale` with meet as multiplication and `true` as unit. -/
noncomputable instance instUnitalQuantale : UnitalQuantale BoolQuantale where
  mul_assoc a b c := by simp [mul_def, inf_assoc]
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  mul_sSup_distrib a s := by simp [mul_def, inf_sSup_eq]
  sSup_mul_distrib s b := by simp [mul_def, sSup_inf_eq]

/-- Modal quantale structure on `BoolQuantale` with `dom = id` and `cod = id`. -/
noncomputable instance instModalQuantale : ModalQuantale BoolQuantale where
  dom := id
  cod := id
  le_dom_mul a := by simp [mul_def]
  dom_export _ _ := rfl
  dom_le_one _ := one_def ▸ le_top
  dom_sSup _ := sSup_eq_iSup
  le_mul_cod a := by simp [mul_def]
  cod_export _ _ := rfl
  cod_le_one _ := one_def ▸ le_top
  cod_sSup _ := sSup_eq_iSup
  dom_cod _ := rfl
  cod_dom _ := rfl
  dom_locality _ _ := rfl
  cod_locality _ _ := rfl

@[simp] lemma dom_apply (x : BoolQuantale) : ModalPrequantale.dom x = x := by rfl
@[simp] lemma cod_apply (x : BoolQuantale) : ModalPrequantale.cod x = x := by rfl

end BoolQuantale

/-! ### 2. The Lawvere Quantale `LawvereQuantale` -/

/-- The Lawvere quantale `(ℝ≥0∞, ≥, +, 0)`, ordered by reverse inequality on `ℝ≥0∞` so that
lattice join is `min`/`sInf`, multiplication is extended addition `+`, and unit is `0`. -/
@[ext]
structure LawvereQuantale where
  /-- Wrap `x : ℝ≥0∞` as an element of `LawvereQuantale`. -/
  ofENNReal ::
  /-- Underlying extended nonnegative real `x : ℝ≥0∞`. -/
  toENNReal : ℝ≥0∞

namespace LawvereQuantale

/-- Equivalence between `LawvereQuantale` and `ℝ≥0∞ᵒᵈ`. -/
def equivOrderDual : LawvereQuantale ≃ ℝ≥0∞ᵒᵈ :=
  ⟨fun x ↦ OrderDual.toDual x.toENNReal, fun x ↦ ofENNReal (OrderDual.ofDual x),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order (hence `CompleteLattice` and `CompleteDistribLattice`) on
`LawvereQuantale` induced by `ℝ≥0∞ᵒᵈ`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder LawvereQuantale where
  __ := equivOrderDual.completeDistribLattice
  le_total a b := le_total (equivOrderDual a) (equivOrderDual b)
  toDecidableLE := Classical.decRel _

@[simp] lemma le_iff {x y : LawvereQuantale} : x ≤ y ↔ y.toENNReal ≤ x.toENNReal := by rfl
@[simp] lemma lt_iff {x y : LawvereQuantale} : x < y ↔ y.toENNReal < x.toENNReal := by rfl
@[simp] lemma toENNReal_top : (⊤ : LawvereQuantale).toENNReal = 0 := by rfl
@[simp] lemma toENNReal_bot : (⊥ : LawvereQuantale).toENNReal = ⊤ := by rfl
@[simp] lemma toENNReal_sup (x y : LawvereQuantale) :
    (x ⊔ y).toENNReal = x.toENNReal ⊓ y.toENNReal := by rfl
@[simp] lemma toENNReal_inf (x y : LawvereQuantale) :
    (x ⊓ y).toENNReal = x.toENNReal ⊔ y.toENNReal := by rfl

@[simp] lemma toENNReal_sSup (S : Set LawvereQuantale) :
    (sSup S).toENNReal = ⨅ x ∈ S, x.toENNReal := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ le_iff.mp (le_sSup hx)) ?_
  exact le_iff.mp (sSup_le (a := ofENNReal (⨅ x ∈ S, x.toENNReal)) fun x hx ↦
    le_iff.mpr (iInf₂_le x hx))

@[simp] lemma toENNReal_sInf (S : Set LawvereQuantale) :
    (sInf S).toENNReal = ⨆ x ∈ S, x.toENNReal := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ le_iff.mp (sInf_le hx))
  exact le_iff.mp (le_sInf (a := ofENNReal (⨆ x ∈ S, x.toENNReal)) fun x hx ↦
    le_iff.mpr (le_iSup₂ (f := fun x _ ↦ x.toENNReal) x hx))

@[simp] lemma toENNReal_iSup {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨆ i, f i).toENNReal = ⨅ i, (f i).toENNReal := by rw [iSup, toENNReal_sSup, iInf_range]

@[simp] lemma toENNReal_iInf {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨅ i, f i).toENNReal = ⨆ i, (f i).toENNReal := by rw [iInf, toENNReal_sInf, iSup_range]

/-- Multiplicative identity `0 : ℝ≥0∞` of `LawvereQuantale`. -/
instance instOne : One LawvereQuantale := ⟨ofENNReal 0⟩
/-- Quantale multiplication on `LawvereQuantale` given by extended addition `+` on `ℝ≥0∞`. -/
instance instMul : Mul LawvereQuantale := ⟨fun x y ↦ ofENNReal (x.toENNReal + y.toENNReal)⟩

@[simp] lemma toENNReal_one : (1 : LawvereQuantale).toENNReal = 0 := by rfl
@[simp] lemma toENNReal_mul (x y : LawvereQuantale) :
    (x * y).toENNReal = x.toENNReal + y.toENNReal := by rfl

/-- Unital quantale structure on `LawvereQuantale`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale LawvereQuantale where
  mul_assoc a b c := by ext; exact add_assoc _ _ _
  one_mul a := by ext; exact zero_add _
  mul_one a := by ext; exact add_zero _
  mul_sSup_distrib a s := by
    ext
    rw [toENNReal_mul, toENNReal_sSup, ← sInf_image, ENNReal.add_sInf, iInf_image]
    simp only [toENNReal_iSup, toENNReal_mul]
  sSup_mul_distrib s b := by
    ext
    rw [toENNReal_mul, add_comm, toENNReal_sSup, ← sInf_image, ENNReal.add_sInf, iInf_image]
    simp only [toENNReal_iSup, toENNReal_mul, add_comm b.toENNReal]

/-- The Lawvere quantale is not Boolean: it admits no complement operation. -/
theorem not_boolean :
    ¬∃ compl : LawvereQuantale → LawvereQuantale, ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  exact not_exists_compl_of_strict_between (x := ofENNReal 1)
    (fun h ↦ ENNReal.one_ne_top (congrArg toENNReal h))
    (fun h ↦ one_ne_zero (congrArg toENNReal h))

end LawvereQuantale

/-! ### 3. The Multiplicative Unit-Interval Quantale `ProbUnitQuantale` and Isomorphism -/

/-- Probabilistic unit-interval quantale `([0, 1], ≤, ·, 1)` wrapping `unitInterval`. -/
@[ext]
structure ProbUnitQuantale where
  /-- Wrap `u : unitInterval` as an element of `ProbUnitQuantale`. -/
  ofUnitInterval ::
  /-- Underlying point `u ∈ [0, 1]`. -/
  toUnitInterval : unitInterval

namespace ProbUnitQuantale

/-- Equivalence between `ProbUnitQuantale` and `unitInterval`. -/
def equivUnitInterval : ProbUnitQuantale ≃ unitInterval :=
  ⟨toUnitInterval, ofUnitInterval, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order (hence `CompleteLattice` and `CompleteDistribLattice`) on
`ProbUnitQuantale`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder ProbUnitQuantale :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  { equivUnitInterval.completeDistribLattice with
    le_total a b := le_total (equivUnitInterval a) (equivUnitInterval b)
    toDecidableLE := Classical.decRel _ }

@[simp] lemma le_iff {x y : ProbUnitQuantale} : x ≤ y ↔ x.toUnitInterval ≤ y.toUnitInterval := by
  rfl
@[simp] lemma lt_iff {x y : ProbUnitQuantale} : x < y ↔ x.toUnitInterval < y.toUnitInterval := by
  rfl
@[simp] lemma toUnitInterval_top : (⊤ : ProbUnitQuantale).toUnitInterval = 1 := by rfl
@[simp] lemma toUnitInterval_bot : (⊥ : ProbUnitQuantale).toUnitInterval = 0 := by rfl
@[simp] lemma toUnitInterval_sup (x y : ProbUnitQuantale) :
    (x ⊔ y).toUnitInterval = x.toUnitInterval ⊔ y.toUnitInterval := by rfl
@[simp] lemma toUnitInterval_inf (x y : ProbUnitQuantale) :
    (x ⊓ y).toUnitInterval = x.toUnitInterval ⊓ y.toUnitInterval := by rfl

/-- Multiplicative identity `1` of `ProbUnitQuantale`. -/
instance instOne : One ProbUnitQuantale := ⟨ofUnitInterval 1⟩
/-- Real multiplication on `ProbUnitQuantale`. -/
instance instMul : Mul ProbUnitQuantale :=
  ⟨fun x y ↦ ofUnitInterval (x.toUnitInterval * y.toUnitInterval)⟩

@[simp] lemma toUnitInterval_one : (1 : ProbUnitQuantale).toUnitInterval = 1 := by rfl
@[simp] lemma toUnitInterval_mul (x y : ProbUnitQuantale) :
    (x * y).toUnitInterval = x.toUnitInterval * y.toUnitInterval := by rfl

/-- The multiplicative unit-interval quantale is not Boolean. -/
theorem not_boolean :
    ¬∃ compl : ProbUnitQuantale → ProbUnitQuantale,
      ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  refine not_exists_compl_of_strict_between (x := ofUnitInterval ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · have := congrArg (fun z : ProbUnitQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this
  · have := congrArg (fun z : ProbUnitQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this

end ProbUnitQuantale

/-- Quantale order isomorphism between `LawvereQuantale` and `ProbUnitQuantale`, mapping `∞ ↦ 0`
and finite `x ↦ exp(-x)` with inverse mapping `0 ↦ ∞` and `y > 0 ↦ -log(y)`. -/
noncomputable def lawvereEquivProbUnit : LawvereQuantale ≃o ProbUnitQuantale where
  toFun x :=
    have := Classical.propDecidable (x.toENNReal = ⊤)
    if x.toENNReal = ⊤ then
      ProbUnitQuantale.ofUnitInterval 0
    else
      ProbUnitQuantale.ofUnitInterval
        ⟨Real.exp (-x.toENNReal.toReal), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩
  invFun y :=
    have := Classical.propDecidable ((y.toUnitInterval : ℝ) = 0)
    if (y.toUnitInterval : ℝ) = 0 then
      LawvereQuantale.ofENNReal ⊤
    else
      LawvereQuantale.ofENNReal (ENNReal.ofReal (-Real.log (y.toUnitInterval : ℝ)))
  left_inv x := by
    ext
    rcases eq_or_ne x.toENNReal ⊤ with hx | hx
    · simp [hx]
    · have hexp : Real.exp (-x.toENNReal.toReal) ≠ 0 := (Real.exp_pos _).ne'
      simp [hx, hexp, ENNReal.ofReal_toReal hx]
  right_inv y := by
    ext
    rcases eq_or_ne (y.toUnitInterval : ℝ) 0 with hy | hy
    · simp [hy]
    · have hy_pos : 0 < (y.toUnitInterval : ℝ) :=
        lt_of_le_of_ne y.toUnitInterval.2.1 (Ne.symm hy)
      have hlog : 0 ≤ -Real.log (y.toUnitInterval : ℝ) :=
        neg_nonneg.mpr (Real.log_nonpos hy_pos.le y.toUnitInterval.2.2)
      simp [hy, ENNReal.toReal_ofReal hlog, Real.exp_log hy_pos]
  map_rel_iff' {x₁ x₂} := by
    simp only [Equiv.coe_fn_mk, ProbUnitQuantale.le_iff, LawvereQuantale.le_iff,
      ← Subtype.coe_le_coe]
    rcases eq_or_ne x₁.toENNReal ⊤ with h₁ | h₁
    · simp [h₁, unitInterval.nonneg]
    · rcases eq_or_ne x₂.toENNReal ⊤ with h₂ | h₂
      · simp [h₁, h₂, (Real.exp_pos (-x₁.toENNReal.toReal)).not_ge]
      · simp [h₁, h₂, ENNReal.toReal_le_toReal h₂ h₁]

@[simp]
lemma lawvereEquivProbUnit_ofENNReal_top :
    lawvereEquivProbUnit (LawvereQuantale.ofENNReal ⊤) = ProbUnitQuantale.ofUnitInterval 0 := by
  ext; simp [lawvereEquivProbUnit]

@[simp]
lemma lawvereEquivProbUnit_ofENNReal_coe (x : ℝ≥0) :
    (lawvereEquivProbUnit (LawvereQuantale.ofENNReal x)).toUnitInterval =
      ⟨Real.exp (-(x : ℝ)), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.2)⟩ := by
  ext; simp [lawvereEquivProbUnit]

@[simp]
lemma lawvereEquivProbUnit_symm_zero :
    lawvereEquivProbUnit.symm (ProbUnitQuantale.ofUnitInterval 0) =
      LawvereQuantale.ofENNReal ⊤ := by
  ext; simp [lawvereEquivProbUnit]

lemma lawvereEquivProbUnit_symm_of_pos {y : ProbUnitQuantale}
    (hy : 0 < (y.toUnitInterval : ℝ)) :
    lawvereEquivProbUnit.symm y =
      LawvereQuantale.ofENNReal (ENNReal.ofReal (-Real.log (y.toUnitInterval : ℝ))) := by
  have hy0 : y.toUnitInterval ≠ 0 := fun h ↦ by simp [h] at hy
  ext; simp [lawvereEquivProbUnit, hy0]

/-- `lawvereEquivProbUnit` preserves the multiplicative identity `1`. -/
@[simp]
theorem lawvereEquivProbUnit_one : lawvereEquivProbUnit 1 = 1 := by
  ext; simp [lawvereEquivProbUnit]

/-- `lawvereEquivProbUnit` commutes with quantale multiplication. -/
@[simp]
theorem lawvereEquivProbUnit_mul (x y : LawvereQuantale) :
    lawvereEquivProbUnit (x * y) = lawvereEquivProbUnit x * lawvereEquivProbUnit y := by
  ext
  change (_ : ℝ) = (_ : ℝ) * (_ : ℝ)
  rcases eq_or_ne x.toENNReal ⊤ with hx | hx
  · simp [lawvereEquivProbUnit, hx]
  · rcases eq_or_ne y.toENNReal ⊤ with hy | hy
    · simp [lawvereEquivProbUnit, hx, hy]
    · have hxy : x.toENNReal + y.toENNReal ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
      simp [lawvereEquivProbUnit, hx, hy, hxy, ENNReal.toReal_add hx hy, Real.exp_add, mul_comm]

/-- The inverse of `lawvereEquivProbUnit` preserves the multiplicative identity `1`. -/
@[simp]
theorem lawvereEquivProbUnit_symm_one : lawvereEquivProbUnit.symm 1 = 1 := by
  exact lawvereEquivProbUnit.injective (by simp)

/-- The inverse of `lawvereEquivProbUnit` commutes with quantale multiplication. -/
@[simp]
theorem lawvereEquivProbUnit_symm_mul (x y : ProbUnitQuantale) :
    lawvereEquivProbUnit.symm (x * y) =
      lawvereEquivProbUnit.symm x * lawvereEquivProbUnit.symm y := by
  exact lawvereEquivProbUnit.injective (by simp)

namespace ProbUnitQuantale

/-- Unital quantale structure on `ProbUnitQuantale` `([0, 1], ≤, ·, 1)`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale ProbUnitQuantale where
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  one_mul a := by ext; exact one_mul _
  mul_one a := by ext; exact mul_one _
  mul_sSup_distrib a s := by
    apply lawvereEquivProbUnit.symm.injective
    rw [lawvereEquivProbUnit_symm_mul, lawvereEquivProbUnit.symm.map_sSup, OrderIso.map_iSup]
    simp only [NonUnitalPrequantale.mul_iSup_distrib, OrderIso.map_iSup,
      lawvereEquivProbUnit_symm_mul]
  sSup_mul_distrib s b := by
    apply lawvereEquivProbUnit.symm.injective
    rw [lawvereEquivProbUnit_symm_mul, lawvereEquivProbUnit.symm.map_sSup, OrderIso.map_iSup]
    simp only [NonUnitalPrequantale.iSup_mul_distrib, OrderIso.map_iSup,
      lawvereEquivProbUnit_symm_mul]

end ProbUnitQuantale

/-! ### 4. Min and Max Quantales on `[0, 1]` and `ℝ≥0∞` -/

/-- Unit-interval min quantale `([0, 1], ≤, min, 1)`. -/
@[ext]
structure UnitIntervalMinQuantale where
  /-- Wrap `u : unitInterval` as an element of `UnitIntervalMinQuantale`. -/
  ofUnitInterval ::
  /-- Underlying point `u ∈ [0, 1]`. -/
  toUnitInterval : unitInterval

namespace UnitIntervalMinQuantale

/-- Equivalence between `UnitIntervalMinQuantale` and `unitInterval`. -/
def equivUnitInterval : UnitIntervalMinQuantale ≃ unitInterval :=
  ⟨toUnitInterval, ofUnitInterval, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order on `UnitIntervalMinQuantale`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder UnitIntervalMinQuantale :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  { equivUnitInterval.completeDistribLattice with
    le_total a b := le_total (equivUnitInterval a) (equivUnitInterval b)
    toDecidableLE := Classical.decRel _ }

@[simp]
lemma le_iff {x y : UnitIntervalMinQuantale} : x ≤ y ↔ x.toUnitInterval ≤ y.toUnitInterval :=
  Iff.rfl

@[simp]
lemma lt_iff {x y : UnitIntervalMinQuantale} : x < y ↔ x.toUnitInterval < y.toUnitInterval :=
  Iff.rfl

@[simp] lemma toUnitInterval_top : (⊤ : UnitIntervalMinQuantale).toUnitInterval = 1 := by rfl
@[simp] lemma toUnitInterval_bot : (⊥ : UnitIntervalMinQuantale).toUnitInterval = 0 := by rfl
@[simp] lemma toUnitInterval_sup (x y : UnitIntervalMinQuantale) :
    (x ⊔ y).toUnitInterval = x.toUnitInterval ⊔ y.toUnitInterval := by rfl
@[simp] lemma toUnitInterval_inf (x y : UnitIntervalMinQuantale) :
    (x ⊓ y).toUnitInterval = x.toUnitInterval ⊓ y.toUnitInterval := by rfl

/-- Multiplicative unit `1` on `UnitIntervalMinQuantale`. -/
instance instOne : One UnitIntervalMinQuantale := ⟨ofUnitInterval 1⟩
/-- Quantale multiplication `min` on `UnitIntervalMinQuantale`. -/
instance instMul : Mul UnitIntervalMinQuantale :=
  ⟨fun x y ↦ ofUnitInterval (x.toUnitInterval ⊓ y.toUnitInterval)⟩

lemma one_def : (1 : UnitIntervalMinQuantale) = ⊤ := by rfl
lemma mul_def (x y : UnitIntervalMinQuantale) : x * y = x ⊓ y := by rfl

@[simp] lemma toUnitInterval_one : (1 : UnitIntervalMinQuantale).toUnitInterval = 1 := by rfl
@[simp] lemma toUnitInterval_mul (x y : UnitIntervalMinQuantale) :
    (x * y).toUnitInterval = x.toUnitInterval ⊓ y.toUnitInterval := by rfl

/-- Unital quantale structure on `UnitIntervalMinQuantale`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale UnitIntervalMinQuantale where
  mul_assoc a b c := by simp [mul_def, inf_assoc]
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  mul_sSup_distrib a s := by simp [mul_def, inf_sSup_eq]
  sSup_mul_distrib s b := by simp [mul_def, sSup_inf_eq]

/-- `UnitIntervalMinQuantale` is not Boolean. -/
theorem not_boolean :
    ¬∃ compl : UnitIntervalMinQuantale → UnitIntervalMinQuantale,
      ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  refine not_exists_compl_of_strict_between (x := ofUnitInterval ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · have := congrArg (fun z : UnitIntervalMinQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this
  · have := congrArg (fun z : UnitIntervalMinQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this

end UnitIntervalMinQuantale

/-- Dual unit-interval max quantale `([0, 1], ≥, max, 0)`. -/
@[ext]
structure UnitIntervalMaxQuantale where
  /-- Wrap `u : unitInterval` as an element of `UnitIntervalMaxQuantale`. -/
  ofUnitInterval ::
  /-- Underlying point `u ∈ [0, 1]`. -/
  toUnitInterval : unitInterval

namespace UnitIntervalMaxQuantale

/-- Equivalence between `UnitIntervalMaxQuantale` and `unitIntervalᵒᵈ`. -/
def equivOrderDual : UnitIntervalMaxQuantale ≃ unitIntervalᵒᵈ :=
  ⟨fun x ↦ OrderDual.toDual x.toUnitInterval, fun x ↦ ofUnitInterval (OrderDual.ofDual x),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order on `UnitIntervalMaxQuantale` (reverse order `≥` on `[0, 1]`). -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder UnitIntervalMaxQuantale :=
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  { equivOrderDual.completeDistribLattice with
    le_total a b := le_total (equivOrderDual a) (equivOrderDual b)
    toDecidableLE := Classical.decRel _ }

@[simp]
lemma le_iff {x y : UnitIntervalMaxQuantale} : x ≤ y ↔ y.toUnitInterval ≤ x.toUnitInterval :=
  Iff.rfl

@[simp] lemma toUnitInterval_top : (⊤ : UnitIntervalMaxQuantale).toUnitInterval = 0 := by rfl
@[simp] lemma toUnitInterval_bot : (⊥ : UnitIntervalMaxQuantale).toUnitInterval = 1 := by rfl
@[simp] lemma toUnitInterval_sup (x y : UnitIntervalMaxQuantale) :
    (x ⊔ y).toUnitInterval = x.toUnitInterval ⊓ y.toUnitInterval := by rfl
@[simp] lemma toUnitInterval_inf (x y : UnitIntervalMaxQuantale) :
    (x ⊓ y).toUnitInterval = x.toUnitInterval ⊔ y.toUnitInterval := by rfl

/-- Multiplicative unit `0` on `UnitIntervalMaxQuantale`. -/
instance instOne : One UnitIntervalMaxQuantale := ⟨ofUnitInterval 0⟩
/-- Quantale multiplication `max` on `UnitIntervalMaxQuantale`. -/
instance instMul : Mul UnitIntervalMaxQuantale :=
  ⟨fun x y ↦ ofUnitInterval (x.toUnitInterval ⊔ y.toUnitInterval)⟩

lemma one_def : (1 : UnitIntervalMaxQuantale) = ⊤ := by rfl
lemma mul_def (x y : UnitIntervalMaxQuantale) : x * y = x ⊓ y := by rfl

@[simp] lemma toUnitInterval_one : (1 : UnitIntervalMaxQuantale).toUnitInterval = 0 := by rfl
@[simp] lemma toUnitInterval_mul (x y : UnitIntervalMaxQuantale) :
    (x * y).toUnitInterval = x.toUnitInterval ⊔ y.toUnitInterval := by rfl

/-- Unital quantale structure on `UnitIntervalMaxQuantale`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale UnitIntervalMaxQuantale where
  mul_assoc a b c := by simp [mul_def, inf_assoc]
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  mul_sSup_distrib a s := by simp [mul_def, inf_sSup_eq]
  sSup_mul_distrib s b := by simp [mul_def, sSup_inf_eq]

/-- `UnitIntervalMaxQuantale` is not Boolean. -/
theorem not_boolean :
    ¬∃ compl : UnitIntervalMaxQuantale → UnitIntervalMaxQuantale,
      ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  refine not_exists_compl_of_strict_between (x := ofUnitInterval ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun h ↦ ?_) (fun h ↦ ?_)
  · have := congrArg (fun z : UnitIntervalMaxQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this
  · have := congrArg (fun z : UnitIntervalMaxQuantale ↦ (z.toUnitInterval : ℝ)) h; norm_num at this

end UnitIntervalMaxQuantale

/-- Extended nonnegative real min quantale `(ℝ≥0∞, ≤, min, ⊤)`. -/
@[ext]
structure ENNRealMinQuantale where
  /-- Wrap `x : ℝ≥0∞` as an element of `ENNRealMinQuantale`. -/
  ofENNReal ::
  /-- Underlying extended nonnegative real `x : ℝ≥0∞`. -/
  toENNReal : ℝ≥0∞

namespace ENNRealMinQuantale

/-- Equivalence between `ENNRealMinQuantale` and `ℝ≥0∞`. -/
def equivENNReal : ENNRealMinQuantale ≃ ℝ≥0∞ :=
  ⟨toENNReal, ofENNReal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order on `ENNRealMinQuantale`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder ENNRealMinQuantale where
  __ := equivENNReal.completeDistribLattice
  le_total a b := le_total (equivENNReal a) (equivENNReal b)
  toDecidableLE := Classical.decRel _

@[simp] lemma le_iff {x y : ENNRealMinQuantale} : x ≤ y ↔ x.toENNReal ≤ y.toENNReal := by rfl
@[simp] lemma toENNReal_top : (⊤ : ENNRealMinQuantale).toENNReal = ⊤ := by rfl
@[simp] lemma toENNReal_bot : (⊥ : ENNRealMinQuantale).toENNReal = 0 := by rfl
@[simp] lemma toENNReal_sup (x y : ENNRealMinQuantale) :
    (x ⊔ y).toENNReal = x.toENNReal ⊔ y.toENNReal := by rfl
@[simp] lemma toENNReal_inf (x y : ENNRealMinQuantale) :
    (x ⊓ y).toENNReal = x.toENNReal ⊓ y.toENNReal := by rfl

/-- Multiplicative unit `⊤` (`∞`) on `ENNRealMinQuantale`. -/
instance instOne : One ENNRealMinQuantale := ⟨ofENNReal ⊤⟩
/-- Quantale multiplication `min` on `ENNRealMinQuantale`. -/
instance instMul : Mul ENNRealMinQuantale := ⟨fun x y ↦ ofENNReal (x.toENNReal ⊓ y.toENNReal)⟩

lemma one_def : (1 : ENNRealMinQuantale) = ⊤ := by rfl
lemma mul_def (x y : ENNRealMinQuantale) : x * y = x ⊓ y := by rfl

@[simp] lemma toENNReal_one : (1 : ENNRealMinQuantale).toENNReal = ⊤ := by rfl
@[simp] lemma toENNReal_mul (x y : ENNRealMinQuantale) :
    (x * y).toENNReal = x.toENNReal ⊓ y.toENNReal := by rfl

/-- Unital quantale structure on `ENNRealMinQuantale`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale ENNRealMinQuantale where
  mul_assoc a b c := by simp [mul_def, inf_assoc]
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  mul_sSup_distrib a s := by simp [mul_def, inf_sSup_eq]
  sSup_mul_distrib s b := by simp [mul_def, sSup_inf_eq]

/-- `ENNRealMinQuantale` is not Boolean. -/
theorem not_boolean :
    ¬∃ compl : ENNRealMinQuantale → ENNRealMinQuantale,
      ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  exact not_exists_compl_of_strict_between (x := ofENNReal 1)
    (fun h ↦ one_ne_zero (congrArg toENNReal h))
    (fun h ↦ ENNReal.one_ne_top (congrArg toENNReal h))

end ENNRealMinQuantale

/-- Dual extended nonnegative real max quantale `(ℝ≥0∞, ≥, max, 0)`. -/
@[ext]
structure ENNRealMaxQuantale where
  /-- Wrap `x : ℝ≥0∞` as an element of `ENNRealMaxQuantale`. -/
  ofENNReal ::
  /-- Underlying extended nonnegative real `x : ℝ≥0∞`. -/
  toENNReal : ℝ≥0∞

namespace ENNRealMaxQuantale

/-- Equivalence between `ENNRealMaxQuantale` and `ℝ≥0∞ᵒᵈ`. -/
def equivOrderDual : ENNRealMaxQuantale ≃ ℝ≥0∞ᵒᵈ :=
  ⟨fun x ↦ OrderDual.toDual x.toENNReal, fun x ↦ ofENNReal (OrderDual.ofDual x),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete linear order on `ENNRealMaxQuantale` (reverse order `≥` on `ℝ≥0∞`). -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder ENNRealMaxQuantale where
  __ := equivOrderDual.completeDistribLattice
  le_total a b := le_total (equivOrderDual a) (equivOrderDual b)
  toDecidableLE := Classical.decRel _

@[simp] lemma le_iff {x y : ENNRealMaxQuantale} : x ≤ y ↔ y.toENNReal ≤ x.toENNReal := by rfl
@[simp] lemma toENNReal_top : (⊤ : ENNRealMaxQuantale).toENNReal = 0 := by rfl
@[simp] lemma toENNReal_bot : (⊥ : ENNRealMaxQuantale).toENNReal = ⊤ := by rfl
@[simp] lemma toENNReal_sup (x y : ENNRealMaxQuantale) :
    (x ⊔ y).toENNReal = x.toENNReal ⊓ y.toENNReal := by rfl
@[simp] lemma toENNReal_inf (x y : ENNRealMaxQuantale) :
    (x ⊓ y).toENNReal = x.toENNReal ⊔ y.toENNReal := by rfl

/-- Multiplicative unit `0` on `ENNRealMaxQuantale`. -/
instance instOne : One ENNRealMaxQuantale := ⟨ofENNReal 0⟩
/-- Quantale multiplication `max` on `ENNRealMaxQuantale`. -/
instance instMul : Mul ENNRealMaxQuantale := ⟨fun x y ↦ ofENNReal (x.toENNReal ⊔ y.toENNReal)⟩

lemma one_def : (1 : ENNRealMaxQuantale) = ⊤ := by rfl
lemma mul_def (x y : ENNRealMaxQuantale) : x * y = x ⊓ y := by rfl

@[simp] lemma toENNReal_one : (1 : ENNRealMaxQuantale).toENNReal = 0 := by rfl
@[simp] lemma toENNReal_mul (x y : ENNRealMaxQuantale) :
    (x * y).toENNReal = x.toENNReal ⊔ y.toENNReal := by rfl

/-- Unital quantale structure on `ENNRealMaxQuantale`. -/
noncomputable instance instUnitalQuantale : UnitalQuantale ENNRealMaxQuantale where
  mul_assoc a b c := by simp [mul_def, inf_assoc]
  one_mul a := by simp [mul_def, one_def]
  mul_one a := by simp [mul_def, one_def]
  mul_sSup_distrib a s := by simp [mul_def, inf_sSup_eq]
  sSup_mul_distrib s b := by simp [mul_def, sSup_inf_eq]

/-- `ENNRealMaxQuantale` is not Boolean. -/
theorem not_boolean :
    ¬∃ compl : ENNRealMaxQuantale → ENNRealMaxQuantale,
      ∀ x, x ⊓ compl x = ⊥ ∧ x ⊔ compl x = ⊤ := by
  exact not_exists_compl_of_strict_between (x := ofENNReal 1)
    (fun h ↦ ENNReal.one_ne_top (congrArg toENNReal h))
    (fun h ↦ one_ne_zero (congrArg toENNReal h))

end ENNRealMaxQuantale

end Papers.arxiv_2105_00188
