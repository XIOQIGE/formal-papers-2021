/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karameris, "A computational proof of the
   existence of the Dual Isogeny", arXiv:2104.09213, https://arxiv.org/abs/2104.09213. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2104_09213.Normalized
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Dual
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability

/-!
# Concrete Counterexamples to Compiled Source Discrepancies

Formalizes concrete, compiling counterexamples (together with sharp repairs) on elliptic curves in
short Weierstrass normal form over the perfect fields `ZMod 5` and `F₂₅` (both of characteristic
`5 ≠ 2, 3`, satisfying every standing assumption of `Dual_Iso.tex:40-41`), using only standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2104_09213.ordCurve5`, `Papers.arxiv_2104_09213.ssCurve5`: concrete ordinary
  (`y² = x³ + x + 1`, `a₅ = -3`) and supersingular (`y² = x³ + 1`, `a₅ = 0`) elliptic curves over
  `ZMod 5`.
* `Papers.arxiv_2104_09213.counterexample_reciprocal_scaling_not_normalized` and
  `Papers.arxiv_2104_09213.repair_reciprocal_scaling_normalized`: refute `u = c⁻¹` and verify
  `u = c` for `i(x, y) = (u²x, u³y)` on `[2]` over `ordCurve5` (`Dual_Iso.tex:113-114`).
* `Papers.arxiv_2104_09213.counterexample_supersingular_mulByInt_factorization`: refutes the
  factorization `[5] = π ∘ ψ` with `ψ` separable on `ssCurve5` (`Dual_Iso.tex:93, 113`).
* `Papers.arxiv_2104_09213.counterexample_ordinary_mulByIntSep_scale` and
  `Papers.arxiv_2104_09213.repair_ordinary_mulByIntSep_normalized`: show that on `ordCurve5`,
  `[5]_sep = π̂` has differential scale `a₅ = 2 ≠ 1 = 5/5` (`Dual_Iso.tex:113`), and scaling by
  `u = 2` normalizes it.
* `Papers.arxiv_2104_09213.counterexample_step7_codomain_mismatch` and
  `Papers.arxiv_2104_09213.counterexample_step7_noncommuting_frobenius`: refute the swapped
  composition order `i⁻¹ ∘ π` vs `π ∘ i⁻¹` over `F₂₅` (`Dual_Iso.tex:97`).
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny Polynomial

namespace Papers.arxiv_2104_09213

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instExpCharZMod5 : ExpChar (ZMod 5) 5 := ExpChar.prime (Fact.out : Nat.Prime 5)

/-! ### Section 1: Concrete Curves over `ZMod 5` -/

section ConcreteCurvesZMod5

/-- Standing assumption check: `2 ≠ 0` in `ZMod 5`. -/
private theorem two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide

/-- Standing assumption check: `3 ≠ 0` in `ZMod 5`. -/
private theorem three_ne_zero_zmod5 : (3 : ZMod 5) ≠ 0 := by decide

/-- Standing assumption check: `ZMod 5` is a perfect field. -/
theorem perfectField_zmod5 : PerfectField (ZMod 5) := inferInstance

/-- The concrete ordinary elliptic curve `y² = x³ + x + 1` over `ZMod 5`. -/
def ordCurve5 : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 1, 1⟩

theorem ordCurve5_def : ordCurve5 = ⟨0, 0, 0, 1, 1⟩ := by rfl

instance instIsShortNFOrdCurve5 : ordCurve5.IsShortNF where
  a₁ := by rw [ordCurve5_def]
  a₂ := by rw [ordCurve5_def]
  a₃ := by rw [ordCurve5_def]

theorem ordCurve5_Δ : ordCurve5.Δ = (4 : ZMod 5) := by
  rw [WeierstrassCurve.Δ_of_isShortNF, ordCurve5_def]
  decide

instance instIsEllipticOrdCurve5 : ordCurve5.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ordCurve5_Δ]
  exact isUnit_iff_ne_zero.mpr (by decide)

private theorem card_eq_ordCurve5 :
    Nat.card {p : ZMod 5 × ZMod 5 // ordCurve5.toAffine.Equation p.1 p.2} = 8 := by
  have hiff : ∀ p : ZMod 5 × ZMod 5,
      ordCurve5.toAffine.Equation p.1 p.2 ↔ p.2 ^ 2 = p.1 ^ 3 + p.1 + 1 := by
    intro ⟨x, y⟩
    rw [ordCurve5_def, WeierstrassCurve.Affine.equation_iff]
    simp only [zero_mul, one_mul, add_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]
  decide

/-- `ordCurve5` has exactly `9` rational points over `ZMod 5` (`8` affine points plus `∞`). -/
theorem card_point_ordCurve5 : Nat.card ordCurve5.toAffine.Point = 9 := by
  rw [← ordCurve5.pointCount_eq_card_point, ordCurve5.pointCount_def, card_eq_ordCurve5]

/-- The Frobenius trace of `ordCurve5` over `ZMod 5` is `5 + 1 - 9 = -3`. -/
theorem frobeniusTrace_ordCurve5 : ordCurve5.frobeniusTrace = -3 := by
  rw [ordCurve5.frobeniusTrace_eq_card_point, card_point_ordCurve5, Nat.card_zmod]
  norm_num

/-- `ordCurve5` is ordinary over `ZMod 5` (since `5 ∤ -3`). -/
theorem ordCurve5_isOrdinary : ordCurve5.IsOrdinary 5 := by
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace 5 ordCurve5, frobeniusTrace_ordCurve5]
  omega

/-- The concrete supersingular elliptic curve `y² = x³ + 1` over `ZMod 5`. -/
def ssCurve5 : WeierstrassCurve (ZMod 5) := ⟨0, 0, 0, 0, 1⟩

theorem ssCurve5_def : ssCurve5 = ⟨0, 0, 0, 0, 1⟩ := by rfl

instance instIsShortNFSSCurve5 : ssCurve5.IsShortNF where
  a₁ := by rw [ssCurve5_def]
  a₂ := by rw [ssCurve5_def]
  a₃ := by rw [ssCurve5_def]

theorem ssCurve5_Δ : ssCurve5.Δ = (3 : ZMod 5) := by
  rw [WeierstrassCurve.Δ_of_isShortNF, ssCurve5_def]
  decide

instance instIsEllipticSSCurve5 : ssCurve5.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ssCurve5_Δ]
  exact isUnit_iff_ne_zero.mpr (by decide)

private theorem card_eq_ssCurve5 :
    Nat.card {p : ZMod 5 × ZMod 5 // ssCurve5.toAffine.Equation p.1 p.2} = 5 := by
  have hiff : ∀ p : ZMod 5 × ZMod 5,
      ssCurve5.toAffine.Equation p.1 p.2 ↔ p.2 ^ 2 = p.1 ^ 3 + 1 := by
    intro ⟨x, y⟩
    rw [ssCurve5_def, WeierstrassCurve.Affine.equation_iff]
    simp only [zero_mul, add_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]
  decide

/-- `ssCurve5` has exactly `6` rational points over `ZMod 5` (`5` affine points plus `∞`). -/
theorem card_point_ssCurve5 : Nat.card ssCurve5.toAffine.Point = 6 := by
  rw [← ssCurve5.pointCount_eq_card_point, ssCurve5.pointCount_def, card_eq_ssCurve5]

/-- `ssCurve5` is supersingular over `ZMod 5` (since `#E(𝔽₅) = 5 + 1 = 6`). -/
theorem ssCurve5_isSupersingular : ssCurve5.IsSupersingular 5 := by
  rw [ssCurve5.isSupersingular_iff_card_point_eq (p := 5) (Nat.card_zmod 5) (le_refl 5)]
  exact card_point_ssCurve5

end ConcreteCurvesZMod5

/-! ### Section 2: Erratum 1 Counterexample (`Dual_Iso.tex:113-114`, Reciprocal Scaling) -/

section Erratum1ReciprocalScaling

/-- The separable multiplication-by-2 isogeny `[2]` on `ordCurve5`. -/
noncomputable def mulTwoOrd5 : Isogeny ordCurve5.toAffine ordCurve5.toAffine :=
  mulByIntIsogenyOfNeZero ordCurve5.toAffine (n := 2) (by decide)

theorem mulTwoOrd5_def :
    mulTwoOrd5 = mulByIntIsogenyOfNeZero ordCurve5.toAffine (n := 2) (by decide) := by rfl

theorem isSeparable_mulTwoOrd5 :
    Algebra.IsSeparable mulTwoOrd5.fieldPullback.fieldRange ordCurve5.toAffine.FunctionField := by
  rw [mulTwoOrd5_def, isSeparable_mulByIntIsogeny_iff]
  decide

theorem isogenyDifferentialScale_mulTwoOrd5 :
    isogenyDifferentialScale mulTwoOrd5 = (2 : ZMod 5) := by
  refine isogenyDifferentialScale_eq_of_smul mulTwoOrd5 ?_
  rw [mulTwoOrd5_def, pullbackDifferential_mulByIntIsogeny_invariantDifferential,
    ← Int.cast_smul_eq_zsmul (ZMod 5)]
  rfl

/-- Erratum 1 (`Dual_Iso.tex:113-114`): applying Karameris's scaling `i(x, y) = (u²x, u³y)` with
`u = c⁻¹ = (2 : ZMod 5)⁻¹ = 3` to `[2]` on `ordCurve5` pulls back `ω'` to `4 • ω` (not `ω`), so
`i ∘ [2]` is NOT normalized. -/
theorem counterexample_reciprocal_scaling_not_normalized :
    let u : (ZMod 5)ˣ := (Units.mk0 (2 : ZMod 5) (by decide))⁻¹
    let C : VariableChange (ZMod 5) := ⟨u, 0, 0, 0⟩
    let i := variableChangeIsogeny C⁻¹ (rfl : C⁻¹ • ordCurve5.toAffine = C⁻¹ • ordCurve5.toAffine)
    (i.comp mulTwoOrd5).pullbackDifferential (invariantDifferential (C⁻¹ • ordCurve5.toAffine)) =
        (4 : ZMod 5) • invariantDifferential ordCurve5.toAffine ∧
      ¬ IsNormalized (i.comp mulTwoOrd5) := by
  intro u C i
  constructor
  · rw [Isogeny.pullbackDifferential_comp, LinearMap.comp_apply]
    dsimp only [i, C]
    rw [pullbackDifferential_variableChangeIsogeny_inv, map_smul,
      pullbackDifferential_invariantDifferential_eq_isogenyDifferentialScale,
      isogenyDifferentialScale_mulTwoOrd5, smul_smul]
    have huval : (u : ZMod 5) = (2 : ZMod 5)⁻¹ := by
      dsimp only [u]
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    have hu : (u : ZMod 5)⁻¹ * 2 = 4 := by
      rw [huval, inv_inv]
      decide
    rw [hu]
  · dsimp only [i, C]
    rw [isNormalized_variableChangeIsogeny_inv_comp_iff, isogenyDifferentialScale_mulTwoOrd5]
    have huval : (u : ZMod 5) = (2 : ZMod 5)⁻¹ := by
      dsimp only [u]
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    rw [huval, hinv]
    decide

/-- Sharp repair for Erratum 1: setting `u = c = 2` in `i(x, y) = (u²x, u³y)` normalizes
`i ∘ [2]` on `ordCurve5`. -/
theorem repair_reciprocal_scaling_normalized :
    let u : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
    let C : VariableChange (ZMod 5) := ⟨u, 0, 0, 0⟩
    let i := variableChangeIsogeny C⁻¹ (rfl : C⁻¹ • ordCurve5.toAffine = C⁻¹ • ordCurve5.toAffine)
    IsNormalized (i.comp mulTwoOrd5) := by
  intro u C i
  dsimp only [i, C]
  rw [isNormalized_variableChangeIsogeny_inv_comp_iff, isogenyDifferentialScale_mulTwoOrd5]
  rfl

end Erratum1ReciprocalScaling

/-! ### Section 3: Erratum 2a Counterexample (`Dual_Iso.tex:93, 113`, Supersingular `[m]`) -/

section Erratum2aSupersingularFactorization

/-- Erratum 2a (`Dual_Iso.tex:93, 113`): on the supersingular curve `ssCurve5` over `ZMod 5`,
`m = 5` has `v₅(5) = 1`, yet `[5]` does NOT factor as `π ∘ ψ` with `ψ` separable (its inseparable
degree is `25`, whereas `π ∘ ψ` has inseparable degree `5` for every separable `ψ`). -/
theorem counterexample_supersingular_mulByInt_factorization :
    ¬ ∃ ψ : Isogeny ssCurve5.toAffine ssCurve5.toAffine,
      Algebra.IsSeparable ψ.fieldPullback.fieldRange ssCurve5.toAffine.FunctionField ∧
      (frobeniusIsogeny ssCurve5.toAffine).comp ψ =
        mulByIntIsogenyOfNeZero ssCurve5.toAffine (n := 5) (by decide) := by
  rintro ⟨ψ, hsep, hcomp⟩
  have hcard : (Nat.card (ZMod 5) : ℤ) = 5 := by simp
  have h5 : (frobeniusIsogeny ssCurve5.toAffine).comp (dualFrobeniusIsogeny ssCurve5.toAffine) =
      mulByIntIsogenyOfNeZero ssCurve5.toAffine (n := 5) (by decide) := by
    simpa only [hcard] using frobeniusIsogeny_comp_dualFrobeniusIsogeny ssCurve5.toAffine
  have heq : ((frobeniusIsogeny ssCurve5.toAffine).comp ψ).inseparableDegree =
      ((frobeniusIsogeny ssCurve5.toAffine).comp
        (dualFrobeniusIsogeny ssCurve5.toAffine)).inseparableDegree := by
    rw [hcomp, h5]
  rw [inseparableDegree_comp, inseparableDegree_comp, inseparableDegree_frobeniusIsogeny,
    inseparableDegree_eq_one_of_isSeparable ψ] at heq
  have hpi : IsPurelyInseparable
      (dualFrobeniusIsogeny ssCurve5.toAffine).fieldPullback.fieldRange
      ssCurve5.toAffine.FunctionField :=
    (WeierstrassCurve.isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny 5 ssCurve5).mp
      ssCurve5_isSupersingular
  rw [inseparableDegree_eq_degree_of_isPurelyInseparable (dualFrobeniusIsogeny ssCurve5.toAffine),
    degree_dualFrobeniusIsogeny, Nat.card_zmod] at heq
  norm_num at heq

end Erratum2aSupersingularFactorization

/-! ### Section 4: Erratum 2b Counterexample (`Dual_Iso.tex:113`, Ordinary `[m]_sep` Scale) -/

section Erratum2bOrdinaryScale

/-- On `ordCurve5` over `ZMod 5`, `[5] = π ∘ π̂`. -/
theorem frobenius_comp_dualFrobenius_ordCurve5 :
    (frobeniusIsogeny ordCurve5.toAffine).comp (dualFrobeniusIsogeny ordCurve5.toAffine) =
      mulByIntIsogenyOfNeZero ordCurve5.toAffine (n := 5) (by decide) := by
  have hcard : (Nat.card (ZMod 5) : ℤ) = 5 := by simp
  simpa only [hcard] using frobeniusIsogeny_comp_dualFrobeniusIsogeny ordCurve5.toAffine

/-- On `ordCurve5`, the dual Frobenius `π̂` is separable, so `[5]_sep = π̂`. -/
theorem isSeparable_dualFrobenius_ordCurve5 :
    Algebra.IsSeparable
      (dualFrobeniusIsogeny ordCurve5.toAffine).fieldPullback.fieldRange
      ordCurve5.toAffine.FunctionField :=
  (WeierstrassCurve.isOrdinary_iff_isSeparable_dualFrobeniusIsogeny 5 ordCurve5).mp
    ordCurve5_isOrdinary

/-- Erratum 2b (`Dual_Iso.tex:113`): for `m = 5` (`e = 1`, `m / 5^e = 1`) on `ordCurve5`,
`[5]_sep = π̂` has differential scale `a₅ = -3 ≡ 2 (mod 5)`, NOT `m / 5^e = 1`, so `π̂` is NOT
normalized (neither `u = 1` nor `u = 1⁻¹` normalizes it). -/
theorem counterexample_ordinary_mulByIntSep_scale :
    isogenyDifferentialScale (dualFrobeniusIsogeny ordCurve5.toAffine) = (2 : ZMod 5) ∧
      ¬ IsNormalized (dualFrobeniusIsogeny ordCurve5.toAffine) := by
  have hscale :
      isogenyDifferentialScale (dualFrobeniusIsogeny ordCurve5.toAffine) = (2 : ZMod 5) := by
    refine isogenyDifferentialScale_eq_of_smul (dualFrobeniusIsogeny ordCurve5.toAffine) ?_
    rw [pullbackDifferential_dualFrobeniusIsogeny_invariantDifferential,
      frobeniusTrace_ordCurve5, ← Int.cast_smul_eq_zsmul (ZMod 5)]
    have hcast : ((-3 : ℤ) : ZMod 5) = 2 := by decide
    rw [hcast]
  refine ⟨hscale, ?_⟩
  rw [isNormalized_iff_isogenyDifferentialScale_eq_one, hscale]
  decide

/-- Sharp repair for Erratum 2b: scaling `[5]_sep = π̂` on `ordCurve5` by
`u = (a₅ : ZMod 5) = 2` in `i(x, y) = (u²x, u³y)` yields a normalized isogeny. -/
theorem repair_ordinary_mulByIntSep_normalized :
    let u : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
    let C : VariableChange (ZMod 5) := ⟨u, 0, 0, 0⟩
    let i := variableChangeIsogeny C⁻¹ (rfl : C⁻¹ • ordCurve5.toAffine = C⁻¹ • ordCurve5.toAffine)
    IsNormalized (i.comp (dualFrobeniusIsogeny ordCurve5.toAffine)) := by
  intro u C i
  dsimp only [i, C]
  rw [isNormalized_variableChangeIsogeny_inv_comp_iff,
    counterexample_ordinary_mulByIntSep_scale.1]
  rfl

end Erratum2bOrdinaryScale

/-! ### Section 5: Erratum 3 Counterexample (`Dual_Iso.tex:97`, Swapped Composition Order) -/

section Erratum3SwappedComposition

noncomputable section

/-- The irreducible quadratic polynomial `X² + X + 1` over `ZMod 5`. -/
def polyF25 : Polynomial (ZMod 5) := X ^ 2 + X + 1

theorem polyF25_def : polyF25 = X ^ 2 + X + 1 := by rfl

theorem polyF25_natDegree : polyF25.natDegree = 2 := by
  rw [polyF25_def]
  compute_degree!

theorem polyF25_irreducible : Irreducible polyF25 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [polyF25_natDegree]
    decide
  · intro x hx
    rw [polyF25_def] at hx
    simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> revert hx <;> decide

instance instFactIrreduciblePolyF25 : Fact (Irreducible polyF25) := ⟨polyF25_irreducible⟩

/-- The finite field `𝔽₂₅ = 𝔽₅[X] / (X² + X + 1)`. -/
abbrev F25 : Type := AdjoinRoot polyF25

instance instCharPF25 : CharP F25 5 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 5) F25).injective 5

instance instExpCharF25 : ExpChar F25 5 :=
  ExpChar.prime (Fact.out : Nat.Prime 5)

theorem two_ne_zero_F25 : (2 : F25) ≠ 0 := by
  intro h
  have h' : algebraMap (ZMod 5) F25 2 = algebraMap (ZMod 5) F25 0 := by
    rw [map_ofNat, map_zero, h]
  exact two_ne_zero_zmod5 ((algebraMap (ZMod 5) F25).injective h')

theorem three_ne_zero_F25 : (3 : F25) ≠ 0 := by
  intro h
  have h' : algebraMap (ZMod 5) F25 3 = algebraMap (ZMod 5) F25 0 := by
    rw [map_ofNat, map_zero, h]
  exact three_ne_zero_zmod5 ((algebraMap (ZMod 5) F25).injective h')

instance instFiniteF25 : Finite F25 := by
  have : Module.Finite (ZMod 5) F25 := (AdjoinRoot.powerBasis polyF25_irreducible.ne_zero).finite
  exact Module.finite_of_finite (ZMod 5)

/-- Standing assumption check: `F25` is a perfect field. -/
theorem perfectField_F25 : PerfectField F25 := inferInstance

/-- Primitive cube root of unity `ζ ∈ 𝔽₂₅`, root of `X² + X + 1`. -/
def zeta25 : F25 := AdjoinRoot.root polyF25

theorem zeta25_def : zeta25 = AdjoinRoot.root polyF25 := by rfl

theorem zeta25_sq_add_add_one : zeta25 ^ 2 + zeta25 + 1 = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of polyF25) zeta25 (X ^ 2 + X + 1) = 0 := by
    rw [← polyF25_def, zeta25_def]
    exact AdjoinRoot.eval₂_root polyF25
  simpa using h

theorem zeta25_pow_three : zeta25 ^ 3 = 1 := by
  have h : zeta25 ^ 3 - 1 = (zeta25 - 1) * (zeta25 ^ 2 + zeta25 + 1) := by ring
  rw [zeta25_sq_add_add_one, mul_zero] at h
  exact sub_eq_zero.mp h

theorem zeta25_ne_zero : zeta25 ≠ 0 := by
  intro h
  have h3 := zeta25_pow_three
  rw [h] at h3
  norm_num at h3

theorem zeta25_ne_one : zeta25 ≠ 1 := by
  intro h
  have h0 := zeta25_sq_add_add_one
  rw [h] at h0
  have h3 : (3 : F25) = 0 := by linear_combination h0
  exact three_ne_zero_F25 h3

theorem zeta25_pow_five : zeta25 ^ 5 = zeta25 ^ 2 := by
  calc zeta25 ^ 5 = zeta25 ^ 3 * zeta25 ^ 2 := by ring
    _ = 1 * zeta25 ^ 2 := by rw [zeta25_pow_three]
    _ = zeta25 ^ 2 := one_mul _

theorem zeta25_pow_five_ne : zeta25 ^ 5 ≠ zeta25 := by
  rw [zeta25_pow_five]
  intro h
  have h' : zeta25 * (zeta25 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with hz | hz1
  · exact zeta25_ne_zero hz
  · exact zeta25_ne_one (sub_eq_zero.mp hz1)

/-! #### Counterexample 3a: Codomain Mismatch on a Step 7 Scaling -/

/-- The twisted elliptic curve `y² = x³ + ζx` over `𝔽₂₅`. -/
def twistCurve25 : WeierstrassCurve F25 := ⟨0, 0, 0, zeta25, 0⟩

theorem twistCurve25_def : twistCurve25 = ⟨0, 0, 0, zeta25, 0⟩ := by rfl

/-- The base elliptic curve `y² = x³ + x` over `𝔽₂₅`, fixed by the 5-Frobenius. -/
def baseCurve25 : WeierstrassCurve F25 := ⟨0, 0, 0, 1, 0⟩

theorem baseCurve25_def : baseCurve25 = ⟨0, 0, 0, 1, 0⟩ := by rfl

instance instIsShortNFTwistCurve25 : twistCurve25.IsShortNF where
  a₁ := by rw [twistCurve25_def]
  a₂ := by rw [twistCurve25_def]
  a₃ := by rw [twistCurve25_def]

instance instIsShortNFBaseCurve25 : baseCurve25.IsShortNF where
  a₁ := by rw [baseCurve25_def]
  a₂ := by rw [baseCurve25_def]
  a₃ := by rw [baseCurve25_def]

private theorem neg_64_eq_one_F25 : (-64 : F25) = 1 := by
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  calc (-64 : F25) = -13 * (5 : F25) + 1 := by ring
    _ = 1 := by rw [h5]; ring

instance instIsEllipticTwistCurve25 : twistCurve25.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF, twistCurve25_def]
  have hΔ : (-16 : F25) * (4 * zeta25 ^ 3 + 27 * 0 ^ 2) = 1 := by
    rw [zeta25_pow_three]
    calc (-16 : F25) * (4 * 1 + 27 * 0 ^ 2) = -64 := by ring
      _ = 1 := neg_64_eq_one_F25
  change IsUnit ((-16 : F25) * (4 * zeta25 ^ 3 + 27 * 0 ^ 2))
  rw [hΔ]
  exact isUnit_one

instance instIsEllipticBaseCurve25 : baseCurve25.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF, baseCurve25_def]
  have hΔ : (-16 : F25) * (4 * (1 : F25) ^ 3 + 27 * 0 ^ 2) = 1 := by
    calc (-16 : F25) * (4 * (1 : F25) ^ 3 + 27 * 0 ^ 2) = -64 := by ring
      _ = 1 := neg_64_eq_one_F25
  change IsUnit ((-16 : F25) * (4 * (1 : F25) ^ 3 + 27 * 0 ^ 2))
  rw [hΔ]
  exact isUnit_one

/-- The 5-Frobenius twist of `twistCurve25` is `y² = x³ + ζ²x`. -/
theorem twistCurve25_map_frobenius :
    twistCurve25.map (frobenius F25 5) = ⟨0, 0, 0, zeta25 ^ 2, 0⟩ := by
  rw [twistCurve25_def]
  ext <;> simp [frobenius_def, zeta25_pow_five]

/-- `twistCurve25^{(5)} ≠ twistCurve25`. -/
theorem twistCurve25_map_frobenius_ne :
    twistCurve25.map (frobenius F25 5) ≠ twistCurve25 := by
  intro h
  have ha4 := congrArg WeierstrassCurve.a₄ h
  rw [twistCurve25_map_frobenius, twistCurve25_def] at ha4
  change zeta25 ^ 2 = zeta25 at ha4
  exact zeta25_pow_five_ne (by rw [zeta25_pow_five, ha4])

/-- Applying the 5-Frobenius twice to `twistCurve25` recovers `twistCurve25`. -/
theorem twistCurve25_map_frobenius_twice :
    (twistCurve25.map (frobenius F25 5)).map (frobenius F25 5) = twistCurve25 := by
  rw [twistCurve25_map_frobenius, twistCurve25_def]
  have hpow : (zeta25 ^ 2) ^ 5 = zeta25 := by
    calc (zeta25 ^ 2) ^ 5 = (zeta25 ^ 3) ^ 3 * zeta25 := by ring
      _ = 1 ^ 3 * zeta25 := by rw [zeta25_pow_three]
      _ = zeta25 := by ring
  ext <;> simp [frobenius_def, hpow]

/-- `baseCurve25` is fixed by the 5-Frobenius. -/
theorem baseCurve25_map_frobenius :
    baseCurve25.map (frobenius F25 5) = baseCurve25 := by
  rw [baseCurve25_def]
  ext <;> simp [frobenius_def]

/-- The scaling unit `u₀ = 2ζ ∈ 𝔽₂₅ˣ` satisfying `u₀⁴ = ζ`. -/
def u0F25 : F25ˣ := Units.mk0 (2 * zeta25) (mul_ne_zero two_ne_zero_F25 zeta25_ne_zero)

theorem u0F25_val : (u0F25 : F25) = 2 * zeta25 := by rfl

/-- The variable change `C₀ = ⟨2ζ, 0, 0, 0⟩` over `𝔽₂₅`. -/
def C0F25 : VariableChange F25 := ⟨u0F25, 0, 0, 0⟩

theorem C0F25_def : C0F25 = ⟨u0F25, 0, 0, 0⟩ := by rfl

private theorem u0F25_pow_four : (u0F25 : F25) ^ 4 = zeta25 := by
  rw [u0F25_val]
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  have h16 : (16 : F25) = 1 := by
    calc (16 : F25) = 3 * (5 : F25) + 1 := by ring
      _ = 1 := by rw [h5]; ring
  calc (2 * zeta25) ^ 4 = 16 * (zeta25 ^ 3 * zeta25) := by ring
    _ = 1 * (1 * zeta25) := by rw [h16, zeta25_pow_three]
    _ = zeta25 := by ring

/-- The scaling `i(x, y) = (u₀²x, u₀³y)` maps `twistCurve25^{(5)}` to `baseCurve25`. -/
theorem C0F25_inv_smul_twistCurve25_frob :
    C0F25⁻¹ • (twistCurve25.map (frobenius F25 5)) = baseCurve25 := by
  rw [twistCurve25_map_frobenius, baseCurve25_def, C0F25_def]
  have hprod : zeta25 * zeta25 ^ 2 = 1 := by
    calc zeta25 * zeta25 ^ 2 = zeta25 ^ 3 := by ring
      _ = 1 := zeta25_pow_three
  ext
  · simp [WeierstrassCurve.variableChange_a₁, VariableChange.inv_def]
  · simp [WeierstrassCurve.variableChange_a₂, VariableChange.inv_def]
  · simp [WeierstrassCurve.variableChange_a₃, VariableChange.inv_def]
  · simp [WeierstrassCurve.variableChange_a₄, VariableChange.inv_def, u0F25_pow_four, hprod]
  · simp [WeierstrassCurve.variableChange_a₆, VariableChange.inv_def]

/-- Inverse scaling action: `C₀ • baseCurve25 = twistCurve25^{(5)}`. -/
theorem C0F25_smul_baseCurve25 :
    C0F25 • baseCurve25 = twistCurve25.map (frobenius F25 5) := by
  rw [← C0F25_inv_smul_twistCurve25_frob, smul_inv_smul]

/-- Erratum 3a (`Dual_Iso.tex:97`): with `i : twistCurve25^{(5)} → baseCurve25` and
`i⁻¹ : baseCurve25 → twistCurve25^{(5)}`, the swapped composite `i⁻¹ ∘ π_{baseCurve25}` lands in
`twistCurve25^{(5)} ≠ twistCurve25`, whereas the correct composite
`π_{twistCurve25^{(5)}} ∘ i⁻¹` lands in `twistCurve25`. -/
theorem counterexample_step7_codomain_mismatch :
    let E5 := (twistCurve25.map (frobenius F25 5)).toAffine
    let iInv : Isogeny baseCurve25.toAffine E5 :=
      variableChangeIsogeny C0F25 (congrArg WeierstrassCurve.toAffine C0F25_smul_baseCurve25)
    let hBase : (1 : VariableChange F25) • (baseCurve25.toAffine.map (frobenius F25 5)) =
        baseCurve25.toAffine := by
      rw [one_smul]
      exact congrArg WeierstrassCurve.toAffine baseCurve25_map_frobenius
    let piBase : Isogeny baseCurve25.toAffine baseCurve25.toAffine :=
      (variableChangeIsogeny 1 hBase).comp (relativeFrobeniusIsogeny 5 baseCurve25.toAffine)
    let hE5 : (1 : VariableChange F25) • (E5.map (frobenius F25 5)) = twistCurve25.toAffine := by
      rw [one_smul]
      exact congrArg WeierstrassCurve.toAffine twistCurve25_map_frobenius_twice
    let piE5 : Isogeny E5 twistCurve25.toAffine :=
      (variableChangeIsogeny 1 hE5).comp (relativeFrobeniusIsogeny 5 E5)
    E5 ≠ twistCurve25.toAffine ∧
      (iInv.comp piBase).degree = 5 ∧
      (piE5.comp iInv).degree = 5 := by
  intro E5 iInv hBase piBase hE5 piE5
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact twistCurve25_map_frobenius_ne h
  · rw [Isogeny.degree_comp, degree_variableChangeIsogeny, Isogeny.degree_comp,
      degree_variableChangeIsogeny, degree_relativeFrobeniusIsogeny]
  · rw [Isogeny.degree_comp, Isogeny.degree_comp, degree_variableChangeIsogeny,
      degree_relativeFrobeniusIsogeny, degree_variableChangeIsogeny]

/-! #### Counterexample 3b: Strict Inequality of Endomorphisms of the Same Curve -/

/-- The supersingular curve `y² = x³ + 1` over `𝔽₂₅`. -/
def ssCurve25 : WeierstrassCurve F25 := ⟨0, 0, 0, 0, 1⟩

theorem ssCurve25_def : ssCurve25 = ⟨0, 0, 0, 0, 1⟩ := by rfl

instance instIsShortNFSSCurve25 : ssCurve25.IsShortNF where
  a₁ := by rw [ssCurve25_def]
  a₂ := by rw [ssCurve25_def]
  a₃ := by rw [ssCurve25_def]

instance instIsEllipticSSCurve25 : ssCurve25.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ_of_isShortNF, ssCurve25_def]
  have h5 : (5 : F25) = 0 := CharP.cast_eq_zero F25 5
  have hΔ : (-16 : F25) * (4 * 0 ^ 3 + 27 * (1 : F25) ^ 2) = 3 := by
    calc (-16 : F25) * (4 * 0 ^ 3 + 27 * (1 : F25) ^ 2) = -87 * (5 : F25) + 3 := by ring
      _ = 3 := by rw [h5]; ring
  change IsUnit ((-16 : F25) * (4 * 0 ^ 3 + 27 * (1 : F25) ^ 2))
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr three_ne_zero_F25

/-- `ssCurve25` is fixed by the 5-Frobenius. -/
theorem ssCurve25_map_frobenius :
    ssCurve25.toAffine.map (frobenius F25 5) = ssCurve25.toAffine := by
  have h : ssCurve25.map (frobenius F25 5) = ssCurve25 := by
    rw [ssCurve25_def]
    ext <;> simp [frobenius_def]
  exact congrArg WeierstrassCurve.toAffine h

/-- The relative 5-Frobenius endomorphism `π₅ : ssCurve25 → ssCurve25`. -/
def frob5SSCurve25 : Isogeny ssCurve25.toAffine ssCurve25.toAffine :=
  (variableChangeIsogeny 1 (by rw [one_smul]; exact ssCurve25_map_frobenius)).comp
    (relativeFrobeniusIsogeny 5 ssCurve25.toAffine)

theorem frob5SSCurve25_def :
    frob5SSCurve25 =
      (variableChangeIsogeny 1 (by rw [one_smul]; exact ssCurve25_map_frobenius)).comp
        (relativeFrobeniusIsogeny 5 ssCurve25.toAffine) := by rfl

/-- The unit `ζ ∈ 𝔽₂₅ˣ`. -/
def uZeta25 : F25ˣ := Units.mk0 zeta25 zeta25_ne_zero

theorem uZeta25_val : (uZeta25 : F25) = zeta25 := by rfl

/-- The variable change `C_ζ = ⟨ζ, 0, 0, 0⟩` over `𝔽₂₅`. -/
def CZeta25 : VariableChange F25 := ⟨uZeta25, 0, 0, 0⟩

theorem CZeta25_def : CZeta25 = ⟨uZeta25, 0, 0, 0⟩ := by rfl

theorem CZeta25_smul_ssCurve25 : CZeta25 • ssCurve25.toAffine = ssCurve25.toAffine := by
  have h : CZeta25 • ssCurve25 = ssCurve25 := by
    rw [CZeta25_def, ssCurve25_def]
    have hpow6 : zeta25 ^ 6 = 1 := by
      calc zeta25 ^ 6 = (zeta25 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [zeta25_pow_three]; norm_num
    ext
    · simp [WeierstrassCurve.variableChange_a₁]
    · simp [WeierstrassCurve.variableChange_a₂]
    · simp [WeierstrassCurve.variableChange_a₃]
    · simp [WeierstrassCurve.variableChange_a₄]
    · simp [WeierstrassCurve.variableChange_a₆, uZeta25_val, hpow6]
  exact congrArg WeierstrassCurve.toAffine h

theorem CZeta25_inv_smul_ssCurve25 : CZeta25⁻¹ • ssCurve25.toAffine = ssCurve25.toAffine := by
  rw [← CZeta25_smul_ssCurve25, inv_smul_smul, CZeta25_smul_ssCurve25]

/-- The automorphism `i(x, y) = (ζ²x, ζ³y)` of `ssCurve25`. -/
def autSSCurve25 : Isogeny ssCurve25.toAffine ssCurve25.toAffine :=
  variableChangeIsogeny CZeta25⁻¹ CZeta25_inv_smul_ssCurve25

theorem autSSCurve25_def :
    autSSCurve25 = variableChangeIsogeny CZeta25⁻¹ CZeta25_inv_smul_ssCurve25 := by rfl

/-- The inverse automorphism `i⁻¹(x, y) = (ζ⁻²x, ζ⁻³y) = (ζx, y)` of `ssCurve25`. -/
def autInvSSCurve25 : Isogeny ssCurve25.toAffine ssCurve25.toAffine :=
  variableChangeIsogeny CZeta25 CZeta25_smul_ssCurve25

theorem autInvSSCurve25_def :
    autInvSSCurve25 = variableChangeIsogeny CZeta25 CZeta25_smul_ssCurve25 := by rfl

theorem autInvSSCurve25_comp_autSSCurve25 :
    autInvSSCurve25.comp autSSCurve25 = Isogeny.id ssCurve25.toAffine := by
  rw [autInvSSCurve25_def, autSSCurve25_def, variableChangeIsogeny_comp]
  have h1 : CZeta25 * CZeta25⁻¹ = 1 := mul_inv_cancel CZeta25
  simp [h1]

private theorem fieldPullback_frob5SSCurve25_genericX :
    frob5SSCurve25.fieldPullback ssCurve25.toAffine.genericX =
      ssCurve25.toAffine.genericX ^ 5 := by
  rw [frob5SSCurve25_def, comp_fieldPullback, AlgHom.comp_apply]
  have h1 :
      (variableChangeIsogeny 1 (by rw [one_smul]; exact ssCurve25_map_frobenius)).fieldPullback
        ssCurve25.toAffine.genericX = (ssCurve25.toAffine.map (frobenius F25 5)).genericX := by
    rw [WeierstrassCurve.Affine.genericX_def, fieldPullback_algebraMap,
      variableChangeIsogeny_pullback, variableChangePullback_apply]
    have hX : CoordinateRing.mk ssCurve25.toAffine (C X) =
        AdjoinRoot.of ssCurve25.toAffine.polynomial X := rfl
    rw [hX, CoordinateRing.variableChangeEquiv_symm_of_X, inv_one]
    have h1u : ((1 : VariableChange F25).u : F25) = 1 := rfl
    have h1r : (1 : VariableChange F25).r = 0 := rfl
    rw [h1u, h1r]
    simp [WeierstrassCurve.Affine.genericX_def, CoordinateRing.mk]
  rw [h1, fieldPullback_relativeFrobeniusIsogeny_genericX]

private theorem fieldPullback_autInvSSCurve25_genericX :
    autInvSSCurve25.fieldPullback ssCurve25.toAffine.genericX =
      algebraMap F25 ssCurve25.toAffine.FunctionField zeta25 * ssCurve25.toAffine.genericX := by
  rw [autInvSSCurve25_def, WeierstrassCurve.Affine.genericX_def, fieldPullback_algebraMap,
    variableChangeIsogeny_pullback, variableChangePullback_apply]
  have hX : CoordinateRing.mk ssCurve25.toAffine (C X) =
      AdjoinRoot.of ssCurve25.toAffine.polynomial X := rfl
  rw [hX, CoordinateRing.variableChangeEquiv_symm_of_X]
  have hval : ((CZeta25⁻¹).u : F25) ^ 2 = zeta25 := by
    rw [CZeta25_def, VariableChange.inv_def]
    simp only [Units.val_inv_eq_inv_val, uZeta25_val]
    have h3 := zeta25_pow_three
    calc (zeta25⁻¹) ^ 2 = (zeta25⁻¹) ^ 2 * zeta25 ^ 3 := by rw [h3, mul_one]
      _ = zeta25 := by field_simp [zeta25_ne_zero]
  have hr : (CZeta25⁻¹).r = 0 := by
    rw [CZeta25_def, VariableChange.inv_def]
    simp
  rw [← map_pow, hval, hr, map_zero, add_zero, map_mul,
    ← IsScalarTower.algebraMap_apply F25 ssCurve25.toAffine.CoordinateRing
      ssCurve25.toAffine.FunctionField]

/-- Erratum 3b (`Dual_Iso.tex:97`): even when `i⁻¹` and `π₅` are both endomorphisms of the SAME
elliptic curve `ssCurve25` over `𝔽₂₅`, they do NOT commute: `i⁻¹ ∘ π₅ ≠ π₅ ∘ i⁻¹`. -/
theorem counterexample_step7_noncommuting_frobenius :
    autInvSSCurve25.comp frob5SSCurve25 ≠ frob5SSCurve25.comp autInvSSCurve25 := by
  intro heq
  have hX := congrArg (fun φ : Isogeny ssCurve25.toAffine ssCurve25.toAffine ↦
      φ.fieldPullback ssCurve25.toAffine.genericX) heq
  rw [comp_fieldPullback, comp_fieldPullback, AlgHom.comp_apply, AlgHom.comp_apply,
    fieldPullback_autInvSSCurve25_genericX, fieldPullback_frob5SSCurve25_genericX,
    map_mul, AlgHom.commutes, fieldPullback_frob5SSCurve25_genericX,
    map_pow, fieldPullback_autInvSSCurve25_genericX, mul_pow, ← map_pow] at hX
  have hX5_ne : ssCurve25.toAffine.genericX ^ 5 ≠ 0 :=
    pow_ne_zero 5 (transcendental_genericX ssCurve25.toAffine).ne_zero
  have halg : algebraMap F25 ssCurve25.toAffine.FunctionField zeta25 =
      algebraMap F25 ssCurve25.toAffine.FunctionField (zeta25 ^ 5) :=
    mul_right_cancel₀ hX5_ne hX
  exact zeta25_pow_five_ne ((algebraMap F25 ssCurve25.toAffine.FunctionField).injective halg).symm

end

end Erratum3SwappedComposition

end Papers.arxiv_2104_09213
