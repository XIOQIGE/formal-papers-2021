module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2101_08631.GaloisExtension
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.NumberTheory.Height.Resultant
import Papers.arxiv_2101_08631.Preliminaries
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.RingTheory.Polynomial.GaussNorm
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Bombieri–Zannier Lower Bound for Totally `p`-adic Algebraic Numbers

This module formalizes the Bombieri–Zannier lower bound for the limit infimum of the absolute
logarithmic Weil height on the maximal Galois extension `L` of `ℚ` contained in finitely many
finite extensions `E_i / ℚ_{p_i}` (`0 ≤ i < n`) for distinct primes `p_0, ..., p_{n-1}`,
under standard Lean axioms:

`liminf_{α ∈ L} h(α) ≥ (1 / 2) * ∑ i, log (p i) / (e_i * (p_i ^ f_i + 1))`,

where `e_i` and `f_i` are the ramification index and inertia degree of `E_i / ℚ_{p_i}`.

## Main definitions

* `Papers.«arxiv-2101.08631».maxGaloisContainedPadic`: the maximal Galois extension of `ℚ`
  contained in all `E_i`, realized as an intermediate field of `AlgebraicClosure ℚ / ℚ`.

## Main results

* `Papers.«arxiv-2101.08631».maxGaloisContainedPadic_eq_maxGaloisContained`: identification of
  `maxGaloisContainedPadic` with `maxGaloisContained ℚ E` under `IsScalarTower ℚ ℚ_[p i] (E i)`.
* `Papers.«arxiv-2101.08631».thm_BZ_lower`: the Bombieri–Zannier lower bound on `Filter.liminf`
  along `Filter.cofinite`.
* `Papers.«arxiv-2101.08631».dyadicSqrtTwo_BZ_lower_witness`: concrete intended-domain
  instantiation on `ℚ₂(√2) / ℚ₂` (`e = 2`, `f = 1`), yielding `log 2 / 12 ≤ liminf_{α ∈ L} h(α)`.
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing
open scoped NNReal

namespace Papers.arxiv_2101_08631

/-! ### Maximal Galois Subextension of `ℚ` Inside `p`-adic Extensions -/

section MaxGaloisPadic

/-- The maximal Galois extension of `ℚ` contained in a finite family of `ℚ_[p i]`-algebras
`E i`, realized as an intermediate field of `AlgebraicClosure ℚ / ℚ`. -/
abbrev maxGaloisContainedPadic {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, Algebra ℚ_[p i] (E i)] :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  maxGaloisContainedHom ℚ (fun i ↦ (algebraMap ℚ_[p i] (E i)).comp (algebraMap ℚ ℚ_[p i]))

/-- An element of `AlgebraicClosure ℚ` lies in `maxGaloisContainedPadic p E` if and only if its
minimal polynomial over `ℚ` splits over every `E i`. -/
theorem mem_maxGaloisContainedPadic_iff {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, Algebra ℚ_[p i] (E i)]
    (x : AlgebraicClosure ℚ) :
    x ∈ maxGaloisContainedPadic p E ↔
      ∀ i, ((minpoly ℚ x).map
        ((algebraMap ℚ_[p i] (E i)).comp (algebraMap ℚ ℚ_[p i]))).Splits :=
  Iff.rfl

/-- When each `E i` carries a compatible `ℚ`-algebra structure, `maxGaloisContainedPadic p E`
equals `maxGaloisContained ℚ E`. -/
theorem maxGaloisContainedPadic_eq_maxGaloisContained {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] [∀ i, Algebra ℚ (E i)]
    [∀ i, IsScalarTower ℚ ℚ_[p i] (E i)] :
    maxGaloisContainedPadic p E = maxGaloisContained ℚ E :=
  congrArg (maxGaloisContainedHom ℚ)
    (funext fun i ↦ (IsScalarTower.algebraMap_eq ℚ ℚ_[p i] (E i)).symm)

end MaxGaloisPadic

/-! ### Additive Valuation Helpers on Nonarchimedean Local Fields -/

section ValuationHelpers

private def zval (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℤ := (addVal K x).untopD 0

private lemma coe_zval_eq_addVal {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) : (zval K x : WithTop ℤ) = addVal K x := by
  dsimp [zval]
  cases h : addVal K x with
  | top => exact absurd h ((addVal_eq_top_iff x).not.mpr hx)
  | coe _ => rfl

private lemma zval_eq_iff_addVal_eq {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) (m : ℤ) :
    zval K x = m ↔ addVal K x = (m : WithTop ℤ) := by rw [← coe_zval_eq_addVal hx, WithTop.coe_inj]

private lemma zval_mul {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    zval K (x * y) = zval K x + zval K y := by
  rw [zval_eq_iff_addVal_eq (mul_ne_zero hx hy), addVal_mul, ← coe_zval_eq_addVal hx,
    ← coe_zval_eq_addVal hy, WithTop.coe_add]

private lemma zval_pow {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) (k : ℕ) :
    zval K (x ^ k) = (k : ℤ) * zval K x := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, zval_eq_iff_addVal_eq one_ne_zero, addVal_one,
      WithTop.coe_zero]
  | succ k ih => rw [pow_succ, zval_mul (pow_ne_zero k hx) hx, ih, Nat.cast_succ]; ring

private lemma zval_prod {ι K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    zval K (∏ i ∈ s, f i) = ∑ i ∈ s, zval K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zval_eq_iff_addVal_eq one_ne_zero,
      addVal_one, WithTop.coe_zero]
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      zval_mul (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

private lemma zval_neg {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : zval K (-x) = zval K x := by simp [zval, addVal_neg]

private lemma zval_sub_min {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (zval K x) (zval K y) ≤ zval K (x - y) := by
  rw [← WithTop.coe_le_coe, coe_zval_eq_addVal hxy, WithTop.coe_min, coe_zval_eq_addVal hx,
    coe_zval_eq_addVal hy]
  exact addVal_sub_min x y

private lemma zval_sub_eq_min {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : zval K x ≠ zval K y) : zval K (x - y) = min (zval K x) (zval K y) := by
  have hadv : addVal K x ≠ addVal K (-y) := by
    rw [addVal_neg, ← coe_zval_eq_addVal hx, ← coe_zval_eq_addVal hy, ne_eq, WithTop.coe_inj]
    exact hne
  have hsub : x - y ≠ 0 := fun h0 ↦ hne (by rw [sub_eq_zero.mp h0])
  rw [zval_eq_iff_addVal_eq hsub, sub_eq_add_neg, addVal_add_eq_min hadv, addVal_neg,
    ← coe_zval_eq_addVal hx, ← coe_zval_eq_addVal hy, WithTop.coe_min]

private lemma zval_nonneg_iff_mem_integer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    0 ≤ zval K x ↔ x ∈ 𝒪[K] := by
  rw [mem_integer_iff_zero_le_addVal, ← coe_zval_eq_addVal hx]; exact WithTop.coe_nonneg.symm

private lemma one_le_zval_sub_of_residue_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x y : 𝒪[K]} (hne : (x : K) ≠ (y : K))
    (hres : IsLocalRing.residue 𝒪[K] x = IsLocalRing.residue 𝒪[K] y) :
    1 ≤ zval K ((x : K) - (y : K)) := by
  have hmem : x - y ∈ maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
  have h1 := (mem_maximalIdeal_iff_one_le_addVal (x - y)).mp hmem
  rw [AddSubgroupClass.coe_sub, ← coe_zval_eq_addVal (sub_ne_zero.mpr hne)] at h1
  exact WithTop.coe_le_coe.mp h1

private lemma zval_padic_natCast {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    zval ℚ_[p] (m : ℚ_[p]) = (padicValNat p m : ℤ) := by
  have hmQ : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [zval_eq_iff_addVal_eq hmQ,
    show (m : ℚ_[p]) = ((Units.mk0 (m : ℚ_[p]) hmQ : ℚ_[p]ˣ) : ℚ_[p]) from rfl, addVal_coe,
    TauCeti.toAdd_normalizedValuation_natCast, Padic.natCastValuation_eq_padicValNat]

private lemma zval_padic_intCast {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) :
    zval ℚ_[p] (a : ℚ_[p]) = (padicValNat p a.natAbs : ℤ) := by
  rcases Int.natAbs_eq a with ha_eq | ha_eq
  · conv_lhs => rw [ha_eq, Int.cast_natCast]; exact zval_padic_natCast (Int.natAbs_ne_zero.mpr ha)
  · conv_lhs => rw [ha_eq, Int.cast_neg, Int.cast_natCast, zval_neg]
    exact zval_padic_natCast (Int.natAbs_ne_zero.mpr ha)

private lemma zval_natCast_eq_ramificationIndex_mul_padicValNat {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {m : ℕ} (hm : m ≠ 0) :
    zval K (m : K) = (TauCeti.ramificationIndex ℚ_[p] K : ℤ) * (padicValNat p m : ℤ) := by
  have hmQ : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmK : (m : K) ≠ 0 := fun h ↦ hmQ ((algebraMap ℚ_[p] K).injective (by simpa using h))
  rw [zval_eq_iff_addVal_eq hmK,
    show (m : K) = ((Units.mk0 (m : K) hmK : Kˣ) : K) from rfl, addVal_coe,
    TauCeti.toAdd_normalizedValuation_natCast,
    TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) m hmQ,
    Padic.natCastValuation_eq_padicValNat, Nat.cast_mul]

private lemma zval_intCast_eq_ramificationIndex_mul_padicValNat {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {a : ℤ} (ha : a ≠ 0) :
    zval K (a : K) = (TauCeti.ramificationIndex ℚ_[p] K : ℤ) * (padicValNat p a.natAbs : ℤ) := by
  rcases Int.natAbs_eq a with ha_eq | ha_eq
  · conv_lhs => rw [ha_eq, Int.cast_natCast]
    exact zval_natCast_eq_ramificationIndex_mul_padicValNat K (Int.natAbs_ne_zero.mpr ha)
  · conv_lhs => rw [ha_eq, Int.cast_neg, Int.cast_natCast, zval_neg]
    exact zval_natCast_eq_ramificationIndex_mul_padicValNat K (Int.natAbs_ne_zero.mpr ha)

private def realNormalizedAbsoluteValue (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : AbsoluteValue K ℝ where
  toFun x := TauCeti.normalizedAbsoluteValue K x
  map_mul' _ _ := by simp
  nonneg' _ := NNRat.cast_nonneg _
  eq_zero' _ := by simp
  add_le' x y := by exact_mod_cast (TauCeti.normalizedAbsoluteValue K).add_le x y

private lemma isNonarchimedean_realNormalizedAbsoluteValue (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    IsNonarchimedean (realNormalizedAbsoluteValue K) := fun x y ↦ by
  change ((TauCeti.normalizedAbsoluteValue K (x + y) : ℚ≥0) : ℝ) ≤
    max ((TauCeti.normalizedAbsoluteValue K x : ℚ≥0) : ℝ)
      ((TauCeti.normalizedAbsoluteValue K y : ℚ≥0) : ℝ)
  exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue x y

private lemma realNormalizedAbsoluteValue_eq_zpow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    realNormalizedAbsoluteValue K x = (Nat.card 𝓀[K] : ℝ) ^ (-zval K x) := by
  change ((TauCeti.normalizedAbsoluteValue K x : ℚ≥0) : ℝ) = _
  rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx]; push_cast; congr 2
  have h1 := coe_zval_eq_addVal hx
  conv_rhs at h1 => rw [show x = ((Units.mk0 x hx : Kˣ) : K) from rfl, addVal_coe]
  exact_mod_cast h1.symm

private lemma max_one_realNormalizedAbsoluteValue_eq_zpow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K} (hx : x ≠ 0) :
    max 1 (realNormalizedAbsoluteValue K x) = (Nat.card 𝓀[K] : ℝ) ^ (max (-zval K x) 0) := by
  have hQ1 : (1 : ℝ) ≤ Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le
  rw [realNormalizedAbsoluteValue_eq_zpow hx]
  rcases le_total 0 (-zval K x) with h | h
  · rw [max_eq_right (one_le_zpow₀ hQ1 h), max_eq_left h]
  · rw [max_eq_left (zpow_le_one_of_nonpos₀ hQ1 h), max_eq_right h, zpow_zero]

private lemma zval_leadingCoeff_eq_sum_neg {K : Type*} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {F : ℤ[X]} (hprim : F.IsPrimitive)
    (hFK_split : (F.map (Int.castRingHom K)).Splits)
    {d : ℕ} (β : Fin d → K) (hβ : Polynomial.IsRootEnumeration F β)
    (hβ_ne : ∀ j, β j ≠ 0) (hlc_ne : (F.leadingCoeff : K) ≠ 0) :
    zval K (F.leadingCoeff : K) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ zval K (β j) < 0), (-zval K (β j)) := by
  classical
  have hgauss := hprim.leadingCoeff_mul_prod_roots_max_one_eq_one
    (isNonarchimedean_realNormalizedAbsoluteValue K) hFK_split
  have hroots : (F.map (Int.castRingHom K)).roots = Finset.univ.val.map β :=
    Polynomial.isRootEnumeration_iff.mp hβ
  have hprod_eq :
      ((F.map (Int.castRingHom K)).roots.map
        fun b ↦ max 1 (realNormalizedAbsoluteValue K b)).prod =
      ∏ j : Fin d, max 1 (realNormalizedAbsoluteValue K (β j)) := by
    rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod]; rfl
  have hlc_eq : (F.map (Int.castRingHom K)).leadingCoeff = (F.leadingCoeff : K) := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _) F]; rfl
  rw [hlc_eq, hprod_eq, realNormalizedAbsoluteValue_eq_zpow hlc_ne] at hgauss
  simp_rw [fun j ↦ max_one_realNormalizedAbsoluteValue_eq_zpow (hβ_ne j)] at hgauss
  have hQ_gt1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  set Q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hQ_ne0 : Q ≠ 0 := (zero_lt_one.trans hQ_gt1).ne'
  have hprod_zpow :
      (∏ j : Fin d, Q ^ max (-zval K (β j)) 0) = Q ^ (∑ j : Fin d, max (-zval K (β j)) 0) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hQ_ne0]
  rw [hprod_zpow, ← zpow_add₀ hQ_ne0, ← zpow_zero Q] at hgauss
  have hexp := zpow_right_injective₀ (zero_lt_one.trans hQ_gt1) hQ_gt1.ne' hgauss
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ zval K (β j) < 0)] at hexp
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ zval K (β j) < 0), max (-zval K (β j)) 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ zval K (β j) < 0), (-zval K (β j)) :=
    Finset.sum_congr rfl fun j hj ↦ max_eq_left (by have := (Finset.mem_filter.mp hj).2; omega)
  have h2 :
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ zval K (β j) < 0), max (-zval K (β j)) 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ max_eq_right (by have := (Finset.mem_filter.mp hj).2; omega)
  rw [h1, h2, add_zero] at hexp; omega

end ValuationHelpers

/-! ### Local Discriminant Lower Bound -/

section LocalDiscriminantBound

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma sum_pairs_eq_two_mul_sum_Ioi {d : ℕ} (W : Fin d → Fin d → ℤ)
    (hdiag : ∀ j, W j j = 0) (hsym : ∀ j m, W j m = W m j) :
    (∑ j : Fin d, ∑ m : Fin d, W j m) = 2 * ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, W j m := by
  classical
  have hpt : ∀ j m : Fin d,
      W j m = (if j < m then W j m else 0) + (if m < j then W m j else 0) := fun j m ↦ by
    rcases lt_trichotomy j m with h | rfl | h
    · rw [ite_eq_left h, ite_eq_right h.asymm, add_zero]
    · rw [ite_eq_right (lt_irrefl j), hdiag j, add_zero]
    · rw [ite_eq_right h.asymm, ite_eq_left h, zero_add, hsym j m]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl (fun m _ ↦ hpt j m)]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ j : Fin d, ∑ m : Fin d, if j < m then W j m else 0) =
      ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, W j m := Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_filter]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_Ioi, true_and]
  have h2 : (∑ j : Fin d, ∑ m : Fin d, if m < j then W m j else 0) =
      ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, W j m := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_Ioi, true_and]
  rw [h1, h2, two_mul]

private lemma quad_div_add_sub_sq_le {Q : ℝ} (hQ : 0 < Q) (k d : ℝ) :
    d ^ 2 / (Q + 1) ≤ k ^ 2 / Q + (d - k) ^ 2 := by
  have hQ1 : 0 < Q + 1 := by linarith
  rw [div_add' _ _ _ hQ.ne', div_le_div_iff₀ hQ1 hQ]; nlinarith [sq_nonneg ((Q + 1) * k - Q * d)]

private lemma sum_neg_diag_pairs_le {d : ℕ} (S_neg : Finset (Fin d)) (v : Fin d → ℤ)
    (W : Fin d → Fin d → ℤ)
    (hpt : ∀ j ∈ S_neg, ∀ m ∈ S_neg, (if j = m then (0 : ℤ) else v j + v m + 1) ≤ W j m) :
    2 * ((S_neg.card : ℤ) - 1) * (∑ j ∈ S_neg, v j) +
        (S_neg.card : ℤ) * ((S_neg.card : ℤ) - 1) ≤ ∑ j ∈ S_neg, ∑ m ∈ S_neg, W j m := by
  classical
  have hle1 := Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum (hpt j hj)
  have hinner : ∀ j ∈ S_neg,
      (∑ m ∈ S_neg, if j = m then (0 : ℤ) else v j + v m + 1) =
        ((S_neg.card : ℤ) - 1) * v j + (∑ m ∈ S_neg.erase j, v m) + ((S_neg.card : ℤ) - 1) := by
    intro j hj; rw [← Finset.add_sum_erase S_neg _ hj, ite_eq_left rfl, zero_add]
    have hcon : (∑ m ∈ S_neg.erase j, if j = m then (0 : ℤ) else v j + v m + 1) =
        ∑ m ∈ S_neg.erase j, (v j + v m + 1) :=
      Finset.sum_congr rfl fun m hm ↦ ite_eq_right (Finset.ne_of_mem_erase hm).symm
    rw [hcon, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_erase_of_mem hj, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
  have hswap : (∑ j ∈ S_neg, ∑ m ∈ S_neg.erase j, v m) =
      ((S_neg.card : ℤ) - 1) * ∑ m ∈ S_neg, v m := by
    have h1 : ∀ j ∈ S_neg, (∑ m ∈ S_neg.erase j, v m) = ∑ m ∈ S_neg, if m = j then 0 else v m :=
      fun j hj ↦ by
        rw [← Finset.add_sum_erase S_neg _ hj, ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun m hm ↦ (ite_eq_right (Finset.ne_of_mem_erase hm)).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ m ∈ S_neg,
        (∑ j ∈ S_neg, if m = j then (0 : ℤ) else v m) = ((S_neg.card : ℤ) - 1) * v m :=
      fun m hm ↦ by
        rw [← Finset.add_sum_erase S_neg _ hm, ite_eq_left rfl, zero_add]
        have h3 : (∑ j ∈ S_neg.erase m, if m = j then (0 : ℤ) else v m) =
            ∑ _j ∈ S_neg.erase m, v m :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
        rw [h3, Finset.sum_const, Finset.card_erase_of_mem hm, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr ⟨m, hm⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hswap] at hle1
  have heq1 :
      ((S_neg.card : ℤ) - 1) * ∑ x ∈ S_neg, v x + ((S_neg.card : ℤ) - 1) * ∑ m ∈ S_neg, v m +
        (S_neg.card : ℤ) * ((S_neg.card : ℤ) - 1) =
      2 * ((S_neg.card : ℤ) - 1) * ∑ j ∈ S_neg, v j +
        (S_neg.card : ℤ) * ((S_neg.card : ℤ) - 1) := by ring
  exact heq1 ▸ hle1

private lemma sum_pos_residue_pairs_ge {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S_pos : Finset (Fin d)) (F_res : Fin d → κ) (W : Fin d → Fin d → ℤ)
    (hnonneg : ∀ j ∈ S_pos, ∀ m ∈ S_pos, 0 ≤ W j m)
    (hsame : ∀ j ∈ S_pos, ∀ m ∈ S_pos, j ≠ m → F_res j = F_res m → 1 ≤ W j m) :
    (∑ c : κ, ((S_pos.filter (fun j ↦ F_res j = c)).card : ℤ) ^ 2) - (S_pos.card : ℤ) ≤
      ∑ j ∈ S_pos, ∑ m ∈ S_pos, W j m := by
  set Sc : κ → Finset (Fin d) := fun c ↦ S_pos.filter (fun j ↦ F_res j = c)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S_pos) (t := (Finset.univ : Finset κ))
    (g := F_res) (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ ∑ m ∈ S_pos, W j m)
  rw [← hfib]
  have hc_le : ∀ c : κ, ((Sc c).card : ℤ) * ((Sc c).card : ℤ) - (Sc c).card ≤
      ∑ j ∈ Sc c, ∑ m ∈ S_pos, W j m := fun c ↦ by
    have hj_le : ∀ j ∈ Sc c, ((Sc c).card : ℤ) - 1 ≤ ∑ m ∈ S_pos, W j m := fun j hj ↦ by
      have hsub : Sc c ⊆ S_pos := Finset.filter_subset _ _
      have hstep1 : (∑ m ∈ (Sc c).erase j, W j m) ≤ ∑ m ∈ S_pos, W j m :=
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset j _).trans hsub)
          (fun m hm _ ↦ hnonneg j (hsub hj) m hm)
      have hstep2 : ((Sc c).card : ℤ) - 1 ≤ ∑ m ∈ (Sc c).erase j, W j m := by
        have hones : (∑ _m ∈ (Sc c).erase j, (1 : ℤ)) ≤ ∑ m ∈ (Sc c).erase j, W j m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_sc : m ∈ Sc c := Finset.mem_of_mem_erase hm
          exact hsame j (hsub hj) m (hsub hm_sc) (Finset.ne_of_mem_erase hm).symm
            ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hm_sc).2.symm)
        have hcard_eq : (∑ _m ∈ (Sc c).erase j, (1 : ℤ)) = ((Sc c).card : ℤ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul, mul_one,
            Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
        exact hcard_eq ▸ hones
      exact hstep2.trans hstep1
    calc ((Sc c).card : ℤ) * ((Sc c).card : ℤ) - (Sc c).card
        = ((Sc c).card : ℤ) * (((Sc c).card : ℤ) - 1) := by ring
      _ = ∑ _j ∈ Sc c, (((Sc c).card : ℤ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Sc c, ∑ m ∈ S_pos, W j m := Finset.sum_le_sum hj_le
  have hsum_cards : (∑ c : κ, ((Sc c).card : ℤ)) = (S_pos.card : ℤ) := by
    have hf1 := Finset.sum_fiberwise_of_maps_to (s := S_pos) (t := (Finset.univ : Finset κ))
      (g := F_res) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℤ))
    simpa [Sc, Finset.sum_const] using hf1
  have htotal := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) ↦ hc_le c)
  simp_rw [Finset.sum_sub_distrib, ← sq] at htotal
  change (∑ c : κ, ((Sc c).card : ℤ) ^ 2) - ∑ c : κ, ((Sc c).card : ℤ) ≤
    ∑ j : κ, ∑ i ∈ S_pos with F_res i = j, ∑ m ∈ S_pos, W i m at htotal
  rwa [hsum_cards] at htotal

private lemma ramificationIndex_mul_padicValNat_discr_ge {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    {x : AlgebraicClosure ℚ}
    (hx_alg : IsAlgebraic ℚ x) (hd : 2 ≤ (TauCeti.primitiveMinpoly x).natDegree)
    (hsplit : ((minpoly ℚ x).map
      ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p]))).Splits) :
    ((TauCeti.primitiveMinpoly x).natDegree : ℝ) ^ 2 /
        ((p : ℝ) ^ TauCeti.inertiaDegree ℚ_[p] K + 1) -
        ((TauCeti.primitiveMinpoly x).natDegree : ℝ) ≤
      (TauCeti.ramificationIndex ℚ_[p] K : ℝ) *
        (padicValNat p (TauCeti.primitiveMinpoly x).discr.natAbs : ℝ) := by
  classical
  set F : ℤ[X] := TauCeti.primitiveMinpoly x
  set d : ℕ := F.natDegree
  have hd_pos : 0 < d := by omega
  have hcharK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hFK_deg : (F.map (Int.castRingHom K)).natDegree = d :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) F
  have hFK_ne : F.map (Int.castRingHom K) ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at hFK_deg; exact hd_pos.ne' hFK_deg.symm
  have hFK_split : (F.map (Int.castRingHom K)).Splits := by
    have hcomp : Int.castRingHom K =
        ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map, TauCeti.map_primitiveMinpoly hx_alg, Polynomial.map_mul,
      Polynomial.map_C]
    exact (Splits.C _).mul hsplit
  obtain ⟨β, hβ⟩ := (Polynomial.exists_isRootEnumeration_iff_splits (R := ℤ) (L := K)
    (f := F) (ι := Fin d) (by simpa using hFK_deg)).mpr hFK_split
  have hx_ne : x ≠ 0 := by
    rintro rfl
    have hdeg1 : (TauCeti.primitiveMinpoly (0 : AlgebraicClosure ℚ)).natDegree = 1 := by
      rw [TauCeti.natDegree_primitiveMinpoly, minpoly.zero, natDegree_X]
    have hd0 : 2 ≤ (TauCeti.primitiveMinpoly (0 : AlgebraicClosure ℚ)).natDegree := hd
    rw [hdeg1] at hd0; omega
  have hF0_ne : F.coeff 0 ≠ 0 := TauCeti.coeff_zero_primitiveMinpoly_ne_zero hx_ne
  have hroots : (F.map (Int.castRingHom K)).roots = Finset.univ.val.map β :=
    Polynomial.isRootEnumeration_iff.mp hβ
  have hβ_ne : ∀ j : Fin d, β j ≠ 0 := fun j hj ↦ by
    have hmem : β j ∈ (F.map (Int.castRingHom K)).roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem β (Finset.mem_val.mpr (Finset.mem_univ j))
    have hroot : (F.map (Int.castRingHom K)).IsRoot (β j) := (mem_roots hFK_ne).mp hmem
    rw [IsRoot.def, hj, eval_map, eval₂_at_zero, Int.coe_castRingHom, Int.cast_eq_zero] at hroot
    exact hF0_ne hroot
  have hFK_sep : (F.map (Int.castRingHom K)).Separable := by
    have hQ_sep : (F.map (Int.castRingHom ℚ)).Separable := by
      rw [TauCeti.map_primitiveMinpoly hx_alg]
      have hlcQ : (F.leadingCoeff : ℚ) ≠ 0 := by
        exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos x).ne'
      refine (minpoly.irreducible hx_alg.isIntegral).separable.of_dvd ⟨C (F.leadingCoeff : ℚ)⁻¹, ?_⟩
      rw [mul_comm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlcQ, C_1, one_mul]
    have hcomp : Int.castRingHom K =
        ((algebraMap ℚ_[p] K).comp (algebraMap ℚ ℚ_[p])).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.map_map]; exact hQ_sep.map
  have hβ_inj : Function.Injective β := by
    have hsub : (F.map (Int.castRingHom K)).roots.toFinset ⊆ Finset.univ.image β := fun z hz ↦ by
      rw [Multiset.mem_toFinset, hroots] at hz
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hge : d ≤ (Finset.univ.image β).card := by
      calc d = (F.map (Int.castRingHom K)).roots.card :=
            ((Splits.natDegree_eq_card_roots hFK_split).symm.trans hFK_deg).symm
        _ = (F.map (Int.castRingHom K)).roots.toFinset.card :=
            (Multiset.toFinset_card_of_nodup (nodup_roots hFK_sep)).symm
        _ ≤ (Finset.univ.image β).card := Finset.card_le_card hsub
    have hcard_img : (Finset.univ.image β).card = (Finset.univ : Finset (Fin d)).card := by
      simpa using le_antisymm (Finset.card_image_le.trans (by simp)) hge
    exact fun j m hjm ↦
      (Finset.card_image_iff.mp hcard_img) (Finset.mem_univ j) (Finset.mem_univ m) hjm
  have hlc_ne : (F.leadingCoeff : K) ≠ 0 := by
    exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos x).ne'
  have hdiscr_ne : F.discr ≠ 0 :=
    (TauCeti.irreducible_primitiveMinpoly hx_alg).squarefree.discr_ne_zero
  have hprod_ne : (∏ j : Fin d, ∏ m ∈ Finset.Ioi j, (β j - β m) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun m hm ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hβ_inj.ne (Finset.mem_Ioi.mp hm).ne))
  have hzval_discr :
      zval K (F.discr : K) = ((2 * d - 2 : ℕ) : ℤ) * zval K (F.leadingCoeff : K) +
        2 * ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, zval K (β j - β m) := by
    have h1 := congrArg (zval K) (Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hβ)
    change zval K (F.discr : K) = zval K ((F.leadingCoeff : K) ^ (2 * d - 2) *
      ∏ j : Fin d, ∏ m ∈ Finset.Ioi j, (β j - β m) ^ 2) at h1
    have hzp := zval_prod (Finset.univ : Finset (Fin d))
      (fun j ↦ ∏ m ∈ Finset.Ioi j, (β j - β m) ^ 2)
      (fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun m hm ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (hβ_inj.ne (Finset.mem_Ioi.mp hm).ne)))
    rw [zval_mul (pow_ne_zero _ hlc_ne) hprod_ne, zval_pow hlc_ne, hzp] at h1
    have hinner : (∑ j : Fin d, zval K (∏ m ∈ Finset.Ioi j, (β j - β m) ^ 2)) =
        2 * ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, zval K (β j - β m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zval_prod (Finset.Ioi j) _ (fun m hm ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (hβ_inj.ne (Finset.mem_Ioi.mp hm).ne))), Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [zval_pow (sub_ne_zero.mpr (hβ_inj.ne (Finset.mem_Ioi.mp hm).ne)), Nat.cast_ofNat]
    rwa [hinner] at h1
  set v : Fin d → ℤ := fun j ↦ zval K (β j)
  set S_pos : Finset (Fin d) := Finset.univ.filter (fun j ↦ 0 ≤ v j)
  set S_neg : Finset (Fin d) := Finset.univ.filter (fun j ↦ v j < 0)
  have hS_part : ∀ f : Fin d → ℤ, (∑ j : Fin d, f j) = (∑ j ∈ S_pos, f j) + (∑ j ∈ S_neg, f j) :=
    fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ 0 ≤ v j) f]
      congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, S_neg]
  have ha0 : zval K (F.leadingCoeff : K) = ∑ j ∈ S_neg, (-v j) :=
    zval_leadingCoeff_eq_sum_neg (TauCeti.isPrimitive_primitiveMinpoly x)
      hFK_split β hβ hβ_ne hlc_ne
  set W : Fin d → Fin d → ℤ := fun j m ↦ if j = m then 0 else zval K (β j - β m)
  have hW_sym : ∀ j m, W j m = W m j := fun j m ↦ by
    by_cases hjm : j = m
    · subst hjm; rfl
    · simp only [W, hjm, ↓reduceIte, Ne.symm hjm]; rw [← neg_sub (β m) (β j), zval_neg]
  have hW_sum : (∑ j : Fin d, ∑ m : Fin d, W j m) =
      2 * ∑ j : Fin d, ∑ m ∈ Finset.Ioi j, zval K (β j - β m) := by
    rw [sum_pairs_eq_two_mul_sum_Ioi W (fun j ↦ ite_eq_left rfl) hW_sym]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦
      ite_eq_right (Finset.mem_Ioi.mp hm).ne)
  have hW_split : (∑ j : Fin d, ∑ m : Fin d, W j m) =
      (∑ j ∈ S_pos, ∑ m ∈ S_pos, W j m) + (∑ j ∈ S_pos, ∑ m ∈ S_neg, W j m) +
      (∑ j ∈ S_neg, ∑ m ∈ S_pos, W j m) + (∑ j ∈ S_neg, ∑ m ∈ S_neg, W j m) := by
    rw [hS_part]; simp_rw [fun j ↦ hS_part (W j)]; simp only [Finset.sum_add_distrib]; ring
  have hpos_neg : (∑ j ∈ S_pos, ∑ m ∈ S_neg, W j m) = (S_pos.card : ℤ) * ∑ m ∈ S_neg, v m := by
    have hpt : ∀ j ∈ S_pos, ∀ m ∈ S_neg, W j m = v m := fun j hj m hm ↦ by
      have hj0 : 0 ≤ v j := (Finset.mem_filter.mp hj).2
      have hm0 : v m < 0 := (Finset.mem_filter.mp hm).2
      have hjm : j ≠ m := fun h ↦ by subst h; exact (lt_of_lt_of_le hm0 hj0).false
      simp only [W, hjm, ↓reduceIte,
        zval_sub_eq_min (hβ_ne j) (hβ_ne m) (ne_of_gt (lt_of_lt_of_le hm0 hj0))]
      exact min_eq_right (hm0.le.trans hj0)
    rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl (hpt j hj)]; simp [Finset.sum_const]
  have hneg_pos : (∑ j ∈ S_neg, ∑ m ∈ S_pos, W j m) = (S_pos.card : ℤ) * ∑ j ∈ S_neg, v j := by
    rw [Finset.sum_comm]; simp_rw [hW_sym]; exact hpos_neg
  have hneg_neg : 2 * ((S_neg.card : ℤ) - 1) * (∑ j ∈ S_neg, v j) +
      (S_neg.card : ℤ) * ((S_neg.card : ℤ) - 1) ≤ ∑ j ∈ S_neg, ∑ m ∈ S_neg, W j m := by
    refine sum_neg_diag_pairs_le S_neg v W fun j hj m hm ↦ ?_
    by_cases hjm : j = m
    · subst hjm; simp [W]
    · have hj1 : v j ≤ -1 := by have := (Finset.mem_filter.mp hj).2; omega
      have hm1 : v m ≤ -1 := by have := (Finset.mem_filter.mp hm).2; omega
      simp only [W, hjm, ↓reduceIte]
      have hmin := zval_sub_min (hβ_ne j) (hβ_ne m) (sub_ne_zero.mpr (hβ_inj.ne hjm))
      rcases le_total (v j) (v m) with hle | hle
      · rw [min_eq_left hle] at hmin; linarith
      · rw [min_eq_right hle] at hmin; linarith
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  set F_res : Fin d → 𝓀[K] := fun j ↦
    if h : j ∈ S_pos then IsLocalRing.residue 𝒪[K] ⟨β j,
      (zval_nonneg_iff_mem_integer (hβ_ne j)).mp (Finset.mem_filter.mp h).2⟩ else 0
  set Sc : 𝓀[K] → Finset (Fin d) := fun c ↦ S_pos.filter (fun j ↦ F_res j = c)
  have hpos_pos : (∑ c : 𝓀[K], ((Sc c).card : ℤ) ^ 2) - (S_pos.card : ℤ) ≤
      ∑ j ∈ S_pos, ∑ m ∈ S_pos, W j m := by
    refine sum_pos_residue_pairs_ge S_pos F_res W (fun j hj m hm ↦ ?_) (fun j hj m hm hjm hres ↦ ?_)
    · by_cases hjm : j = m
      · subst hjm; simp [W]
      · simp only [W, hjm, ↓reduceIte]
        exact (le_min (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hm).2).trans
          (zval_sub_min (hβ_ne j) (hβ_ne m) (sub_ne_zero.mpr (hβ_inj.ne hjm)))
    · simp only [W, hjm, ↓reduceIte]
      exact one_le_zval_sub_of_residue_eq (hβ_inj.ne hjm) (by
        simpa [F_res, dite_eq_left hj, dite_eq_left hm] using hres)
  have hcard_add : S_pos.card + S_neg.card = d := by
    have h1 := hS_part (fun _ ↦ (1 : ℤ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  have hdiscr_int_ge : (∑ c : 𝓀[K], ((Sc c).card : ℤ) ^ 2) - (S_pos.card : ℤ) +
      (S_neg.card : ℤ) * ((S_neg.card : ℤ) - 1) ≤ zval K (F.discr : K) := by
    rw [hzval_discr, ← hW_sum, hW_split, ha0, hpos_neg, hneg_pos]
    have h2d : ((2 * d - 2 : ℕ) : ℤ) = 2 * (d : ℤ) - 2 := by omega
    have hsd : (S_pos.card : ℤ) = (d : ℤ) - (S_neg.card : ℤ) := by omega
    have hsm : (∑ m ∈ S_neg, v m) = ∑ j ∈ S_neg, v j := rfl
    rw [h2d, Finset.sum_neg_distrib, hsm, hsd]
    have hid :
        (2 * (d : ℤ) - 2) * (-∑ j ∈ S_neg, v j) +
          (∑ j ∈ S_pos, ∑ m ∈ S_pos, W j m + ((d : ℤ) - (S_neg.card : ℤ)) * ∑ j ∈ S_neg, v j +
            ((d : ℤ) - (S_neg.card : ℤ)) * ∑ j ∈ S_neg, v j + ∑ j ∈ S_neg, ∑ m ∈ S_neg, W j m) =
        ∑ j ∈ S_pos, ∑ m ∈ S_pos, W j m + (∑ j ∈ S_neg, ∑ m ∈ S_neg, W j m -
          2 * ((S_neg.card : ℤ) - 1) * ∑ j ∈ S_neg, v j) := by ring
    rw [hid]; linarith [hpos_pos, hneg_neg]
  have hcs : (S_pos.card : ℝ) ^ 2 ≤
      (p : ℝ) ^ TauCeti.inertiaDegree ℚ_[p] K * ∑ c : 𝓀[K], ((Sc c).card : ℝ) ^ 2 := by
    have hsum_c : (∑ c : 𝓀[K], ((Sc c).card : ℝ)) = (S_pos.card : ℝ) := by
      simpa [Sc, Finset.sum_const] using Finset.sum_fiberwise_of_maps_to (s := S_pos)
        (t := (Finset.univ : Finset (𝓀[K]))) (g := F_res) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ ↦ (1 : ℝ))
    have hcard_k : (Fintype.card 𝓀[K] : ℝ) = (p : ℝ) ^ TauCeti.inertiaDegree ℚ_[p] K := by
      rw [← Nat.card_eq_fintype_card, TauCeti.natCard_residueField ℚ_[p] K,
        Padic.natCard_residueField p]; push_cast; rfl
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (𝓀[K])))
      (f := fun c ↦ ((Sc c).card : ℝ))
    rw [Finset.card_univ, hsum_c, hcard_k] at hsq; exact hsq
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ TauCeti.inertiaDegree ℚ_[p] K :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hdiv_cs : (S_pos.card : ℝ) ^ 2 / (p : ℝ) ^ TauCeti.inertiaDegree ℚ_[p] K ≤
      ∑ c : 𝓀[K], ((Sc c).card : ℝ) ^ 2 := (div_le_iff₀' hp_pos).mpr hcs
  have hquad := quad_div_add_sub_sq_le hp_pos (S_pos.card : ℝ) (d : ℝ)
  have hcdR : (S_neg.card : ℝ) = (d : ℝ) - (S_pos.card : ℝ) := by
    have hcd : (S_pos.card : ℝ) + (S_neg.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_add
    linarith
  have hcast : (∑ c : 𝓀[K], ((Sc c).card : ℝ) ^ 2) - (S_pos.card : ℝ) +
      (S_neg.card : ℝ) * ((S_neg.card : ℝ) - 1) ≤ (zval K (F.discr : K) : ℝ) := by
    exact_mod_cast hdiscr_int_ge
  have hzval_eq : (zval K (F.discr : K) : ℝ) =
      (TauCeti.ramificationIndex ℚ_[p] K : ℝ) * (padicValNat p F.discr.natAbs : ℝ) := by
    exact_mod_cast zval_intCast_eq_ramificationIndex_mul_padicValNat K hdiscr_ne
  rw [hcdR] at hcast; rw [hzval_eq] at hcast; linarith

end LocalDiscriminantBound

/-! ### Global Archimedean Bound and Northcott Finiteness -/

section GlobalHeightBound

private lemma prod_pow_padicValNat_dvd_of_injective {n : ℕ} (p : Fin n → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (m : ℕ) :
    (∏ i : Fin n, (p i) ^ padicValNat (p i) m) ∣ m := by
  classical
  have hind : ∀ s : Finset (Fin n), (∏ i ∈ s, (p i) ^ padicValNat (p i) m) ∣ m := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hdvd_a : (p a) ^ padicValNat (p a) m ∣ m := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd (p a) m
      have hcop : Nat.Coprime ((p a) ^ padicValNat (p a) m)
          (∏ i ∈ s, (p i) ^ padicValNat (p i) m) := by
        refine Nat.Coprime.prod_right fun i hi ↦ ?_
        have hne : p a ≠ p i := hinj.ne (fun h ↦ ha (h ▸ hi))
        exact ((hp a).coprime_iff_not_dvd.mpr fun h ↦
          hne ((Nat.prime_dvd_prime_iff_eq (hp a) (hp i)).mp h)).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd hdvd_a ih
  exact hind Finset.univ

private lemma log_abs_discr_le {x : AlgebraicClosure ℚ}
    (hx_alg : IsAlgebraic ℚ x) (hd : 2 ≤ (TauCeti.primitiveMinpoly x).natDegree) :
    Real.log |((TauCeti.primitiveMinpoly x).discr : ℝ)| ≤
      (TauCeti.primitiveMinpoly x).natDegree * Real.log (TauCeti.primitiveMinpoly x).natDegree +
        2 * ((TauCeti.primitiveMinpoly x).natDegree : ℝ) ^ 2 * NumberField.absLogHeight₁ x := by
  set F : ℤ[X] := TauCeti.primitiveMinpoly x
  set d : ℕ := F.natDegree
  have hdiscr_ne : F.discr ≠ 0 :=
    (TauCeti.irreducible_primitiveMinpoly hx_alg).squarefree.discr_ne_zero
  have hdiscr_pos : (0 : ℝ) < |(F.discr : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdiscr_ne)
  set FC : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hFC_deg : FC.natDegree = d := natDegree_map_eq_of_injective (RingHom.injective_int _) F
  have hFC_discr : ‖FC.discr‖ = |(F.discr : ℝ)| := by
    rw [discr_map_of_natDegree_eq (Int.castRingHom ℂ) hFC_deg, Int.coe_castRingHom,
      Complex.norm_intCast]
  have hFC_mahler : FC.mahlerMeasure = TauCeti.mahlerMeasure x := (TauCeti.mahlerMeasure_def x).symm
  have hmahler_bd := Polynomial.norm_discr_le_natDegree_pow_mul_mahlerMeasure_pow
    (by omega : 1 ≤ FC.natDegree)
  rw [hFC_deg, hFC_discr, hFC_mahler] at hmahler_bd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hM_pos : 0 < TauCeti.mahlerMeasure x :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure x)
  have hlog_le : Real.log |(F.discr : ℝ)| ≤
      Real.log ((d : ℝ) ^ d * TauCeti.mahlerMeasure x ^ (2 * d - 2)) :=
    Real.log_le_log hdiscr_pos hmahler_bd
  rw [Real.log_mul (pow_ne_zero d hd_pos.ne') (pow_ne_zero _ hM_pos.ne'), Real.log_pow,
    Real.log_pow, TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ x,
    show (minpoly ℚ x).natDegree = d from (TauCeti.natDegree_primitiveMinpoly x).symm] at hlog_le
  have hh_nonneg : 0 ≤ NumberField.absLogHeight₁ x := NumberField.zero_le_absLogHeight₁ x
  have h2d : ((2 * d - 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.sub_le (2 * d) 2
  have hmul_le : ((2 * d - 2 : ℕ) : ℝ) * ((d : ℝ) * NumberField.absLogHeight₁ x) ≤
      2 * (d : ℝ) ^ 2 * NumberField.absLogHeight₁ x := by
    calc ((2 * d - 2 : ℕ) : ℝ) * ((d : ℝ) * NumberField.absLogHeight₁ x)
        ≤ (2 * (d : ℝ)) * ((d : ℝ) * NumberField.absLogHeight₁ x) := by gcongr
      _ = 2 * (d : ℝ) ^ 2 * NumberField.absLogHeight₁ x := by ring
  exact hlog_le.trans (add_le_add_right hmul_le _)

private lemma absLogHeight₁_ge_of_mem_maxGaloisContainedPadic {n : ℕ} (p : Fin n → ℕ)
    [hp : ∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] [∀ i, ValuativeExtension ℚ_[p i] (E i)]
    (α : maxGaloisContainedPadic p E)
    (hd : 2 ≤ (minpoly ℚ (α : AlgebraicClosure ℚ)).natDegree) :
    (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
        ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
          ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) -
        (Real.log (minpoly ℚ (α : AlgebraicClosure ℚ)).natDegree +
          ∑ i : Fin n, Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) /
          (2 * ((minpoly ℚ (α : AlgebraicClosure ℚ)).natDegree : ℝ)) ≤
      NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ) := by
  set x : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have hx_alg : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  set F : ℤ[X] := TauCeti.primitiveMinpoly x
  set d : ℕ := F.natDegree
  set d₀ : ℕ := (minpoly ℚ x).natDegree
  have hd₀ : d₀ = d := (TauCeti.natDegree_primitiveMinpoly x).symm
  have hd' : 2 ≤ d := hd₀ ▸ hd
  have hdiscr_ne : F.discr ≠ 0 :=
    (TauCeti.irreducible_primitiveMinpoly hx_alg).squarefree.discr_ne_zero
  have hdvd : (∏ i : Fin n, (p i) ^ padicValNat (p i) F.discr.natAbs) ∣ F.discr.natAbs :=
    prod_pow_padicValNat_dvd_of_injective p (fun i ↦ (hp i).out) hinj F.discr.natAbs
  have hprod_le :
      (∏ i : Fin n, (p i : ℝ) ^ padicValNat (p i) F.discr.natAbs) ≤ |(F.discr : ℝ)| := by
    have hnat : ((∏ i : Fin n, (p i) ^ padicValNat (p i) F.discr.natAbs : ℕ) : ℝ) ≤
        (F.discr.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hdiscr_ne) hdvd
    have habs : |(F.discr : ℝ)| = (F.discr.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]; simpa using hnat
  have hprod_pos : (0 : ℝ) < ∏ i : Fin n, (p i : ℝ) ^ padicValNat (p i) F.discr.natAbs :=
    Finset.prod_pos fun i _ ↦ pow_pos (by exact_mod_cast (hp i).out.pos) _
  have hlog_sum_le :
      (∑ i : Fin n, (padicValNat (p i) F.discr.natAbs : ℝ) * Real.log (p i)) ≤
        Real.log |(F.discr : ℝ)| := by
    have h1 := Real.log_le_log hprod_pos hprod_le
    rw [Real.log_prod (fun i _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).out.ne_zero))] at h1
    simpa [Real.log_pow] using h1
  have hterm_ge : ∀ i : Fin n,
      (d : ℝ) ^ 2 * (Real.log (p i) / ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
          ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1))) -
        (d : ℝ) * (Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) ≤
      (padicValNat (p i) F.discr.natAbs : ℝ) * Real.log (p i) := fun i ↦ by
    have hloc := ramificationIndex_mul_padicValNat_discr_ge (p := p i) (E i) hx_alg hd' (α.2 i)
    have he_pos : (0 : ℝ) < TauCeti.ramificationIndex ℚ_[p i] (E i) := by
      exact_mod_cast TauCeti.ramificationIndex_pos (K := ℚ_[p i]) (L := E i)
    have hlog_nonneg : 0 ≤ Real.log (p i) :=
      Real.log_nonneg (by exact_mod_cast (hp i).out.one_lt.le)
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀' he_pos).mpr hloc) hlog_nonneg
    have heq :
        ((d : ℝ) ^ 2 / ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1) - (d : ℝ)) /
          (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) * Real.log (p i) =
        (d : ℝ) ^ 2 * (Real.log (p i) / ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
          ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1))) -
          (d : ℝ) * (Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) := by
      field_simp
    rwa [heq] at hmul
  have hsum_ge := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i)
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ge
  have harch := log_abs_discr_le hx_alg hd'
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h2d2_pos : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
  have hcomb := hsum_ge.trans (hlog_sum_le.trans harch)
  change (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
      ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
        ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) -
      (Real.log d₀ + ∑ i : Fin n, Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) /
        (2 * (d₀ : ℝ)) ≤ NumberField.absLogHeight₁ x
  rw [hd₀]
  have hmain :
      (2 * (d : ℝ) ^ 2) * ((1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
          ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
            ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) -
        (Real.log d +
          ∑ i : Fin n, Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) /
          (2 * (d : ℝ))) ≤
      (2 * (d : ℝ) ^ 2) * NumberField.absLogHeight₁ x := by
    have heq2 :
        (2 * (d : ℝ) ^ 2) * ((1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
            ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
              ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) -
          (Real.log d +
            ∑ i : Fin n, Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) /
            (2 * (d : ℝ))) =
        (d : ℝ) ^ 2 * (∑ i : Fin n, Real.log (p i) /
            ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
              ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1))) -
          (d : ℝ) * (∑ i : Fin n,
            Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)) -
          (d : ℝ) * Real.log d := by field_simp [hd_pos.ne']; ring
    linarith
  exact le_of_mul_le_mul_left hmain h2d2_pos

private lemma exists_deg_bound_for_eps (C_E : ℝ) (hC_E : 0 ≤ C_E) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ d : ℕ, D₀ ≤ d → (Real.log d + C_E) / (2 * (d : ℝ)) ≤ ε := by
  refine ⟨Nat.ceil ((2 / ε) ^ 2 + C_E / ε) + 2, by omega, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hceil : (2 / ε) ^ 2 + C_E / ε ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 / ε) ^ 2 + C_E / ε) ≤ d))
  have h1 : (2 / ε) ^ 2 ≤ d := by linarith [show 0 ≤ C_E / ε by positivity]
  have h2 : C_E / ε ≤ d := by linarith [show 0 ≤ (2 / ε) ^ 2 by positivity]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have h2_le_sqrt : 2 / ε ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (x := 2 / ε) (by positivity)]; exact Real.sqrt_le_sqrt h1
  have hlog_le : Real.log d ≤ 2 * Real.sqrt d := by
    have hlog_eq : Real.log d = 2 * Real.log (Real.sqrt d) := by
      conv_lhs => rw [← Real.sq_sqrt hd_pos.le]
      rw [Real.log_pow]; ring
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hterm1 : Real.log d / (2 * (d : ℝ)) ≤ ε / 2 := by
    have hdiv_sq : (2 * Real.sqrt d) / (2 * (d : ℝ)) = 1 / Real.sqrt d := by
      rw [div_eq_div_iff (by positivity) hsqrt_pos.ne', one_mul]
      calc 2 * Real.sqrt d * Real.sqrt d = 2 * (Real.sqrt d * Real.sqrt d) := mul_assoc _ _ _
        _ = 2 * d := by rw [Real.mul_self_sqrt hd_pos.le]
    calc Real.log d / (2 * (d : ℝ)) ≤ (2 * Real.sqrt d) / (2 * (d : ℝ)) := by gcongr
      _ = 1 / Real.sqrt d := hdiv_sq
      _ ≤ 1 / (2 / ε) := one_div_le_one_div_of_le (by positivity) h2_le_sqrt
      _ = ε / 2 := by rw [one_div_div]
  have hterm2 : C_E / (2 * (d : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε] at h2; linarith
  rw [add_div]; linarith

private lemma finite_setOf_absLogHeight₁_lt {n : ℕ} (p : Fin n → ℕ)
    [hp : ∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] [∀ i, ValuativeExtension ℚ_[p i] (E i)]
    {ε : ℝ} (hε : 0 < ε) :
    {α : maxGaloisContainedPadic p E |
      NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ) <
        (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
          ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
            ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) - ε}.Finite := by
  set RHS : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
    ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
      ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1))
  set C_E : ℝ := ∑ i : Fin n, Real.log (p i) / (TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ)
  have hC_E : 0 ≤ C_E := Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hp i).out.one_lt.le)) (Nat.cast_nonneg _)
  obtain ⟨D₀, _, hD₀⟩ := exists_deg_bound_for_eps C_E hC_E hε
  refine ((TauCeti.finite_setOf_absMulHeight₁_le (F := AlgebraicClosure ℚ) D₀
    (Real.exp (RHS - ε))).preimage Subtype.val_injective.injOn).subset fun α hα ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  have hdeg_le : (minpoly ℚ (α : AlgebraicClosure ℚ)).natDegree ≤ D₀ := by
    by_contra hgt; push Not at hgt
    have hlow := absLogHeight₁_ge_of_mem_maxGaloisContainedPadic p hinj E α (by omega)
    have heps := hD₀ (minpoly ℚ (α : AlgebraicClosure ℚ)).natDegree (by omega)
    dsimp [C_E, RHS] at heps hα; linarith
  have hmul_le : NumberField.absMulHeight₁ (α : AlgebraicClosure ℚ) ≤ Real.exp (RHS - ε) := by
    change Real.log (NumberField.absMulHeight₁ (α : AlgebraicClosure ℚ)) < RHS - ε at hα
    rw [← Real.exp_log (zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ _))]
    exact (Real.exp_lt_exp.mpr hα).le
  exact ⟨Algebra.IsAlgebraic.isAlgebraic _, hdeg_le, hmul_le⟩

end GlobalHeightBound

/-! ### Coboundedness via Split Integer Polynomials -/

section Coboundedness

private lemma frequently_absLogHeight₁_le_of_zero
    (p : Fin 0 → ℕ) [∀ i, Fact (p i).Prime]
    (E : Fin 0 → Type*) [∀ i, Field (E i)] [∀ i, Algebra ℚ_[p i] (E i)] :
    ∃ᶠ α : maxGaloisContainedPadic p E in Filter.cofinite,
      NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ) ≤ 0 := by
  classical
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_cofinite] at hnot; simp only [not_not] at hnot
  set N : ℕ := hnot.toFinset.card
  have hex : ∀ k : ℕ, ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ (k + 1) := fun k ↦ by
    have hdeg : (cyclotomic (k + 1) (AlgebraicClosure ℚ)).degree ≠ 0 := by
      rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr (Nat.succ_pos k)).ne'
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic (k + 1) (AlgebraicClosure ℚ)) hdeg
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩
  choose ζ hζ using hex
  let φ : Fin (N + 1) → maxGaloisContainedPadic p E := fun k ↦ ⟨ζ k, fun i ↦ Fin.elim0 i⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have hord1 := (hζ k₁).eq_orderOf; have hord2 := (hζ k₂).eq_orderOf
    have hval : ζ k₁ = ζ k₂ := congrArg Subtype.val h
    rw [hval] at hord1; exact Fin.ext (by omega)
  let S : Finset (maxGaloisContainedPadic p E) := Finset.univ.image φ
  have hS_card : S.card = N + 1 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ hnot.toFinset := fun α hα ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hα
    rw [← hk, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hmul : NumberField.absMulHeight₁ (ζ k) = 1 :=
      (NumberField.absMulHeight₁_eq_one_iff (Algebra.IsIntegral.isIntegral _)).mpr
        (Or.inr ((hζ k).isOfFinOrder (Nat.succ_pos k).ne'))
    change Real.log (NumberField.absMulHeight₁ (ζ k)) ≤ 0; rw [hmul, Real.log_one]
  have hle := Finset.card_le_card hS_sub; omega

private lemma prod_range_natAbs_sub_eq_factorial (j : ℕ) :
    (∏ l ∈ Finset.range j, Int.natAbs ((j : ℤ) - l)) = Nat.factorial j := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hcon : (∏ l ∈ Finset.range (k + 1), Int.natAbs (((k + 1 : ℕ) : ℤ) - l)) =
        ∏ l ∈ Finset.range (k + 1), (k + 1 - l) :=
      Finset.prod_congr rfl fun l hl ↦ by have := Finset.mem_range.mp hl; omega
    rw [hcon, Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
    have hcon2 : (∏ x ∈ Finset.range k, (k + 1 - (x + 1))) =
        ∏ l ∈ Finset.range k, Int.natAbs ((k : ℤ) - l) :=
      Finset.prod_congr rfl fun l hl ↦ by have := Finset.mem_range.mp hl; omega
    rw [hcon2, ih, mul_comm]

private lemma prod_erase_natAbs_sub_dvd_factorial {j m : ℕ} (hj : j < m) :
    (∏ l ∈ (Finset.range m).erase j, Int.natAbs ((j : ℤ) - l)) ∣ Nat.factorial (m - 1) := by
  have hsplit : (Finset.range m).erase j = Finset.range j ∪ Finset.Ioo j m := by
    ext l; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ioo j m) := Finset.disjoint_left.mpr fun l h1 h2 ↦
    by rw [Finset.mem_range] at h1; rw [Finset.mem_Ioo] at h2; omega
  have hioo : (∏ l ∈ Finset.Ioo j m, Int.natAbs ((j : ℤ) - l)) = Nat.factorial (m - 1 - j) := by
    have hbij : (∏ l ∈ Finset.Ioo j m, Int.natAbs ((j : ℤ) - l)) =
        ∏ k ∈ Finset.range (m - 1 - j), (k + 1) :=
      Finset.prod_bij' (fun l _ ↦ l - j - 1) (fun k _ ↦ j + 1 + k)
        (fun l hl ↦ by rw [Finset.mem_Ioo] at hl; rw [Finset.mem_range]; omega)
        (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioo]; omega)
        (fun l hl ↦ by rw [Finset.mem_Ioo] at hl; omega) (fun _ _ ↦ by omega)
        (fun l hl ↦ by rw [Finset.mem_Ioo] at hl; omega)
    rw [hbij, Finset.prod_range_add_one_eq_factorial]
  rw [hsplit, Finset.prod_union hdisj, prod_range_natAbs_sub_eq_factorial j, hioo]
  refine ⟨(m - 1).choose j, ?_⟩
  rw [← Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m - 1)]; ring

private lemma padicValNat_le_of_dvd (q : ℕ) [Fact q.Prime] {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat q a ≤ padicValNat q b := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  rw [Nat.padicValNat_def, Nat.padicValNat_def, ← ENat.natCast_le_natCast,
    multiplicity_eq_emultiplicity ha, multiplicity_eq_emultiplicity hb]
  exact emultiplicity_le_emultiplicity_of_dvd_right (a := q) hab

private lemma eval_map_intCast_padic {q : ℕ} [Fact q.Prime] (pZ : ℤ[X]) (z : ℤ) :
    (pZ.map (Int.castRingHom ℚ_[q])).eval (z : ℚ_[q]) = ((pZ.eval z : ℤ) : ℚ_[q]) := by
  rw [← eval₂_eq_eval_map]
  induction pZ using Polynomial.induction_on' with
  | add p r ihp ihr => simp [ihp, ihr] | monomial _ _ => simp

private lemma separable_of_splits_nodup {F : Type*} [Field F] {f : F[X]}
    (hf : f ≠ 0) (hs : f.Splits) (hnodup : f.roots.Nodup) : f.Separable := by
  have hcop_X_sub : ∀ a b : F, a ≠ b → IsCoprime (X - C a) (X - C b) := fun a b hab ↦
    ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
      have hsub : (X - C a) - (X - C b) = C (b - a) := by simp only [map_sub]; ring
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, hsub, ← C_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), C_1]⟩
  have hsep_prod : ∀ s : Multiset F, s.Nodup → (s.map fun a ↦ X - C a).prod.Separable :=
    fun s hs_nodup ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.nodup_cons] at hs_nodup; rw [Multiset.map_cons, Multiset.prod_cons]
        refine Separable.mul separable_X_sub_C (ih hs_nodup.2) ?_; clear ih
        induction s using Multiset.induction_on with
        | empty => exact isCoprime_one_right
        | cons b t iht =>
          rw [Multiset.nodup_cons] at hs_nodup; rw [Multiset.map_cons, Multiset.prod_cons]
          exact (hcop_X_sub a b (fun h ↦ hs_nodup.1 (h ▸ Multiset.mem_cons_self b t))).mul_right
            (iht ⟨fun h ↦ hs_nodup.1 (Multiset.mem_cons_of_mem h), hs_nodup.2.2⟩)
  rw [hs.eq_prod_roots]
  exact (hsep_prod f.roots hnodup).of_dvd ⟨C f.leadingCoeff⁻¹, by
    rw [mul_comm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf), C_1,
      one_mul]⟩

private lemma hensel_splits_perturbed_range_poly (q : ℕ) [Fact q.Prime] (m : ℕ) (hm : 2 ≤ m)
    {M : ℤ} (hM_ne : M ≠ 0) (hM_dvd : (q : ℤ) ^ (2 * m + 1) ∣ M)
    (g h : ℤ[X]) (hh_deg : h.natDegree < m)
    (hgh : (∏ j ∈ Finset.range m, (X - C (j : ℤ))) = g + C M * h) :
    (g.map (Int.castRingHom ℚ_[q])).Separable ∧ (g.map (Int.castRingHom ℚ_[q])).Splits := by
  classical
  set f₀ : ℤ[X] := ∏ j ∈ Finset.range m, (X - C (j : ℤ))
  set gQ : ℚ_[q][X] := g.map (Int.castRingHom ℚ_[q])
  have hM_val : ((2 * m + 1 : ℤ) : WithTop ℤ) ≤ addVal ℚ_[q] (M : ℚ_[q]) := by
    have hMQ : (M : ℚ_[q]) ≠ 0 := Int.cast_ne_zero.mpr hM_ne
    rw [← coe_zval_eq_addVal hMQ, zval_padic_intCast hM_ne, WithTop.coe_le_coe]
    have hdvd_nat : q ^ (2 * m + 1) ∣ M.natAbs := by
      rw [← Int.ofNat_dvd_left, Int.natCast_pow]; exact hM_dvd
    have hle := padicValNat_le_of_dvd q (Int.natAbs_ne_zero.mpr hM_ne) hdvd_nat
    rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow (p := q) (2 * m + 1)] at hle
    exact_mod_cast hle
  have hex_root : ∀ j ∈ Finset.range m, ∃ r : ℚ_[q],
      gQ.eval r = 0 ∧
      ((padicValNat q (∏ l ∈ (Finset.range m).erase j, Int.natAbs ((j : ℤ) - l)) : ℤ) :
        WithTop ℤ) < addVal ℚ_[q] (r - (j : ℚ_[q])) := by
    intro j hj
    set Pj : ℤ[X] := ∏ l ∈ (Finset.range m).erase j, (X - C (l : ℤ))
    have hf₀_fac : f₀ = (X - C (j : ℤ)) * Pj :=
      (Finset.mul_prod_erase (Finset.range m) (fun l ↦ X - C (l : ℤ)) hj).symm
    have hf₀_eval : f₀.eval (j : ℤ) = 0 := by
      rw [hf₀_fac, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
    set Dj : ℤ := ∏ l ∈ (Finset.range m).erase j, ((j : ℤ) - l)
    have hf₀_deriv : f₀.derivative.eval (j : ℤ) = Dj := by
      have hd_eq : f₀.derivative = Pj + (X - C (j : ℤ)) * Pj.derivative := by
        rw [hf₀_fac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      rw [hd_eq, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      simp [Pj, Dj, eval_prod]
    have hDj_ne : Dj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l hl ↦ by
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl; omega
    have hDj_abs : Dj.natAbs = ∏ l ∈ (Finset.range m).erase j, Int.natAbs ((j : ℤ) - l) := by
      dsimp [Dj]
      induction ((Finset.range m).erase j) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    set aj : ℕ := padicValNat q Dj.natAbs
    have haj_le : aj ≤ m - 1 := by
      have hdvd_fac := prod_erase_natAbs_sub_dvd_factorial (Finset.mem_range.mp hj)
      rw [← hDj_abs] at hdvd_fac
      have hle := padicValNat_le_of_dvd q (Nat.factorial_ne_zero (m - 1)) hdvd_fac
      simp only [aj, Nat.padicValNat_def] at hle ⊢
      exact hle.trans (multiplicity_factorial_le q (m - 1))
    have hg_eval_eq : gQ.eval (j : ℚ_[q]) = -((M : ℚ_[q]) * ((h.eval (j : ℤ) : ℤ) : ℚ_[q])) := by
      have hg_int : g = f₀ - C M * h := eq_sub_of_add_eq hgh.symm
      rw [show gQ = g.map (Int.castRingHom ℚ_[q]) from rfl, hg_int, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul, eval_C]
      have hf₀Q := eval_map_intCast_padic (q := q) f₀ j
      have hhQ := eval_map_intCast_padic (q := q) h j
      simp only [Int.cast_natCast, Int.coe_castRingHom] at hf₀Q hhQ ⊢
      rw [hf₀Q, hf₀_eval, Int.cast_zero, hhQ, zero_sub]
    have h1_hensel : (((aj : ℤ) + (aj : ℤ) : ℤ) : WithTop ℤ) <
        addVal ℚ_[q] (gQ.eval (j : ℚ_[q])) := by
      rw [hg_eval_eq, addVal_neg, addVal_mul]
      exact (WithTop.coe_lt_coe.mpr (by omega) :
        (((aj : ℤ) + (aj : ℤ) : ℤ) : WithTop ℤ) < ((2 * m + 1 : ℤ) : WithTop ℤ)).trans_le
        (by simpa using add_le_add hM_val (addVal_intCast_nonneg (E := ℚ_[q]) (h.eval (j : ℤ))))
    have h2_hensel : addVal ℚ_[q] (gQ.derivative.eval (j : ℚ_[q])) ≤ ((aj : ℤ) : WithTop ℤ) := by
      have hg_int : g = f₀ - C M * h := eq_sub_of_add_eq hgh.symm
      have hg_der : g.derivative = f₀.derivative - C M * h.derivative := by
        rw [hg_int, derivative_sub, derivative_C_mul]
      have hder_eval : gQ.derivative.eval (j : ℚ_[q]) =
          ((Dj : ℤ) : ℚ_[q]) + -((M : ℚ_[q]) * ((h.derivative.eval (j : ℤ) : ℤ) : ℚ_[q])) := by
        change (g.map (Int.castRingHom ℚ_[q])).derivative.eval (j : ℚ_[q]) = _
        rw [Polynomial.derivative_map, hg_der, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_C, eval_sub, eval_mul, eval_C]
        have hf0' := eval_map_intCast_padic (q := q) f₀.derivative j
        have hh' := eval_map_intCast_padic (q := q) h.derivative j
        simp only [Int.cast_natCast, Int.coe_castRingHom] at hf0' hh' ⊢
        rw [hf0', hf₀_deriv, hh', sub_eq_add_neg]
      have hDj_val : addVal ℚ_[q] ((Dj : ℤ) : ℚ_[q]) = ((aj : ℤ) : WithTop ℤ) := by
        rw [← coe_zval_eq_addVal (Int.cast_ne_zero.mpr hDj_ne), zval_padic_intCast hDj_ne]
      have hMh'_val : ((2 * m + 1 : ℤ) : WithTop ℤ) ≤
          addVal ℚ_[q] (-((M : ℚ_[q]) * ((h.derivative.eval (j : ℤ) : ℤ) : ℚ_[q]))) := by
        rw [addVal_neg, addVal_mul]
        simpa using add_le_add hM_val
          (addVal_intCast_nonneg (E := ℚ_[q]) (h.derivative.eval (j : ℤ)))
      have hne_val : addVal ℚ_[q] ((Dj : ℤ) : ℚ_[q]) ≠
          addVal ℚ_[q] (-((M : ℚ_[q]) * ((h.derivative.eval (j : ℤ) : ℤ) : ℚ_[q]))) := by
        intro heq; rw [hDj_val] at heq; rw [← heq, WithTop.coe_le_coe] at hMh'_val; omega
      rw [hder_eval, addVal_add_eq_min hne_val, hDj_val]; exact min_le_left _ _
    have h3_hensel : ∀ ν : ℕ, 2 ≤ ν →
        (((aj : ℤ) - ((ν : ℤ) - 1) * (aj : ℤ) : ℤ) : WithTop ℤ) ≤
          addVal ℚ_[q] ((Polynomial.hasseDeriv ν gQ).eval (j : ℚ_[q])) := by
      intro ν hν
      have hhasse : (Polynomial.hasseDeriv ν gQ).eval (j : ℚ_[q]) =
          (((Polynomial.hasseDeriv ν g).eval (j : ℤ) : ℤ) : ℚ_[q]) := by
        rw [show gQ = g.map (Int.castRingHom ℚ_[q]) from rfl, Polynomial.hasseDeriv_map]
        simpa only [Int.cast_natCast] using
          eval_map_intCast_padic (q := q) (Polynomial.hasseDeriv ν g) j
      rw [hhasse]
      exact (WithTop.coe_le_coe.mpr (by nlinarith) :
        (((aj : ℤ) - ((ν : ℤ) - 1) * (aj : ℤ) : ℤ) : WithTop ℤ) ≤ 0).trans
        (addVal_intCast_nonneg _)
    obtain ⟨r, hr_eval, hr_val⟩ :=
      prop_hensel_val gQ (j : ℚ_[q]) aj aj h1_hensel h2_hensel h3_hensel
    exact ⟨r, hr_eval, by simpa [aj, hDj_abs] using hr_val⟩
  choose r hr using hex_root
  have hr_inj : ∀ j ∈ Finset.range m, ∀ l ∈ Finset.range m,
      (hj : j ∈ Finset.range m) → (hl : l ∈ Finset.range m) → r j hj = r l hl → j = l := by
    intro j _ l _ hj hl hjl_eq; by_contra hjl
    set Pj : ℕ := ∏ k ∈ (Finset.range m).erase j, Int.natAbs ((j : ℤ) - k)
    set Pl : ℕ := ∏ k ∈ (Finset.range m).erase l, Int.natAbs ((l : ℤ) - k)
    have hPj_ne : Pj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦
      Int.natAbs_ne_zero.mpr (by have := Finset.ne_of_mem_erase hk; omega)
    have hPl_ne : Pl ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦
      Int.natAbs_ne_zero.mpr (by have := Finset.ne_of_mem_erase hk; omega)
    have hdiff_ne : (j : ℚ_[q]) - (l : ℚ_[q]) ≠ 0 := by
      have : ((j : ℤ) - l : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hdiff_le_j : addVal ℚ_[q] ((j : ℚ_[q]) - (l : ℚ_[q])) ≤
        ((padicValNat q Pj : ℤ) : WithTop ℤ) := by
      rw [← coe_zval_eq_addVal hdiff_ne,
        show (j : ℚ_[q]) - (l : ℚ_[q]) = (((j : ℤ) - l : ℤ) : ℚ_[q]) from by push_cast; ring,
        zval_padic_intCast (by omega), WithTop.coe_le_coe]
      exact_mod_cast padicValNat_le_of_dvd q hPj_ne
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hjl, hl⟩))
    have hdiff_le_l : addVal ℚ_[q] ((j : ℚ_[q]) - (l : ℚ_[q])) ≤
        ((padicValNat q Pl : ℤ) : WithTop ℤ) := by
      rw [← coe_zval_eq_addVal hdiff_ne,
        show (j : ℚ_[q]) - (l : ℚ_[q]) = (((j : ℤ) - l : ℤ) : ℚ_[q]) from by push_cast; ring,
        zval_padic_intCast (by omega), WithTop.coe_le_coe]
      exact_mod_cast padicValNat_le_of_dvd q hPl_ne (by
        have h1 : Int.subNatNat j l = -((l : ℤ) - j) := by simp [Int.subNatNat_eq_coe]
        rw [h1, Int.natAbs_neg]; exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hjl, hj⟩))
    have hj_gt := hdiff_le_j.trans_lt (hr j hj).2
    have hl_gt : addVal ℚ_[q] ((j : ℚ_[q]) - (l : ℚ_[q])) <
        addVal ℚ_[q] ((l : ℚ_[q]) - r l hl) := by
      rw [← neg_sub (r l hl) (l : ℚ_[q]), addVal_neg]; exact hdiff_le_l.trans_lt (hr l hl).2
    have h1 : addVal ℚ_[q] (((j : ℚ_[q]) - (l : ℚ_[q])) + ((l : ℚ_[q]) - r l hl)) =
        addVal ℚ_[q] ((j : ℚ_[q]) - (l : ℚ_[q])) := by
      rw [addVal_add_eq_min hl_gt.ne]; exact min_eq_left hl_gt.le
    have h2 : addVal ℚ_[q] ((r j hj - (j : ℚ_[q])) +
        (((j : ℚ_[q]) - (l : ℚ_[q])) + ((l : ℚ_[q]) - r l hl))) =
        addVal ℚ_[q] ((j : ℚ_[q]) - (l : ℚ_[q])) := by
      rw [addVal_add_eq_min (h1 ▸ hj_gt.ne'), h1]; exact min_eq_right hj_gt.le
    have hzero : (r j hj - (j : ℚ_[q])) +
        (((j : ℚ_[q]) - (l : ℚ_[q])) + ((l : ℚ_[q]) - r l hl)) = 0 := by rw [hjl_eq]; ring
    rw [hzero, addVal_zero, eq_comm, addVal_eq_top_iff] at h2; exact hdiff_ne h2
  have hgQ_deg : gQ.natDegree = m := by
    have hf₀_deg : f₀.natDegree = m := by
      change (∏ j ∈ Finset.range m, (X - C (j : ℤ))).natDegree = m
      rw [natDegree_prod_of_monic (Finset.range m) (fun j : ℕ ↦ X - C (j : ℤ))
        (fun j _ ↦ monic_X_sub_C (j : ℤ))]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hlt : (C M * h).natDegree < f₀.natDegree :=
      (natDegree_C_mul_le (a := M) (f := h)).trans_lt (hf₀_deg.symm ▸ hh_deg)
    have hg_deg : g.natDegree = m := by
      have hadd := natDegree_sub_eq_left_of_natDegree_lt hlt
      rwa [show f₀ - C M * h = g from (eq_sub_of_add_eq hgh.symm).symm, hf₀_deg] at hadd
    rw [show gQ = g.map (Int.castRingHom ℚ_[q]) from rfl,
      natDegree_map_eq_of_injective (RingHom.injective_int _) g, hg_deg]
  have hgQ_ne : gQ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hgQ_deg; omega
  let rootsFin : Finset ℚ_[q] := (Finset.range m).attach.image (fun j ↦ r j.1 j.2)
  have hroots_sub : rootsFin ⊆ gQ.roots.toFinset := fun z hz ↦ by
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hgQ_ne).mpr (hr j hj).1)
  have hroots_card : rootsFin.card = m := by
    rw [Finset.card_image_of_injective _
        (fun j l h ↦ Subtype.ext (hr_inj j.1 j.2 l.1 l.2 j.2 l.2 h)),
      Finset.card_attach, Finset.card_range]
  have hcard_eq : gQ.roots.card = gQ.natDegree := by
    have h1 : m ≤ gQ.roots.card := by
      calc m = rootsFin.card := hroots_card.symm
        _ ≤ gQ.roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ gQ.roots.card := Multiset.toFinset_card_le _
    exact le_antisymm (card_roots' gQ) (hgQ_deg.symm ▸ h1)
  have hgQ_split : gQ.Splits := splits_iff_card_roots.mpr hcard_eq
  have hnodup : gQ.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    exact le_antisymm (Multiset.toFinset_card_le gQ.roots)
      (by rw [hcard_eq, hgQ_deg, ← hroots_card]; exact Finset.card_le_card hroots_sub)
  exact ⟨separable_of_splits_nodup hgQ_ne hgQ_split hnodup, hgQ_split⟩

private lemma sum_absLogHeight₁_roots_le {m : ℕ} (g : ℤ[X])
    (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hg_sep : (g.map (Int.castRingHom ℚ)).Separable)
    {B₀ : ℝ} (hB₀ : 1 ≤ B₀) (hcoeff : ∀ k < m, ‖((g.coeff k : ℤ) : ℝ)‖ < B₀ ^ m) :
    ∃ R : Finset (AlgebraicClosure ℚ), R.card = m ∧
      (∀ z ∈ R, (g.map (Int.castRingHom (AlgebraicClosure ℚ))).IsRoot z) ∧
      ∑ z ∈ R, NumberField.absLogHeight₁ z ≤ m * Real.log (2 * B₀) := by
  classical
  set gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  let L := gQ.SplittingField
  have hcharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have _ : FiniteDimensional ℚ L := inferInstance
  have _ : NumberField L := NumberField.mk
  set gL : L[X] := g.map (Int.castRingHom L)
  have hgL_eq : gL = gQ.map (algebraMap ℚ L) := by dsimp [gL, gQ]; rw [Polynomial.map_map]; congr 1
  have hgL_monic : gL.Monic := hg_monic.map _
  have hgL_deg : gL.natDegree = m := (hg_monic.natDegree_map _).trans hg_deg
  have hgL_split : gL.Splits := hgL_eq ▸ SplittingField.splits gQ
  set rootsL : Multiset L := gL.roots
  have hrootsL_card : rootsL.card = m := hgL_split.natDegree_eq_card_roots.symm.trans hgL_deg
  have hrootsL_nodup : rootsL.Nodup := nodup_roots (hgL_eq ▸ hg_sep.map)
  have hmulHeight_inf : ∀ r ∈ rootsL,
      Height.mulHeight₁ r = ∏ v : NumberField.InfinitePlace L, max (v r) 1 ^ v.mult := fun r hr ↦ by
    have heval : eval₂ (algebraMap ℤ L) r g = 0 := by
      rw [show algebraMap ℤ L = Int.castRingHom L from RingHom.ext_int _ _, eval₂_eq_eval_map]
      exact (mem_roots hgL_monic.ne_zero).mp hr
    have hint_Z : IsIntegral ℤ r := ⟨g, hg_monic, heval⟩
    have hint_OL : IsIntegral (NumberField.RingOfIntegers L) r := IsIntegral.tower_top hint_Z
    obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_OL
    have hfin : ∀ w : NumberField.FinitePlace L, max (w r) 1 = 1 := fun w ↦ by
      rw [max_eq_right_iff, ← hr₀, ← NumberField.FinitePlace.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one L w.maximalIdeal r₀
    rw [NumberField.mulHeight₁_eq, finprod_eq_one_of_forall_eq_one hfin, mul_one]
  have hmahler_v : ∀ v : NumberField.InfinitePlace L,
      (rootsL.map fun r ↦ max (v r) 1).prod ≤ (2 * B₀) ^ m := fun v ↦ by
    set gC : ℂ[X] := g.map (Int.castRingHom ℂ)
    have hgC_eq : gC = gL.map v.embedding := by
      dsimp [gC, gL]; rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
    have hgC_deg : gC.natDegree = m :=
      (natDegree_map_eq_of_injective (RingHom.injective_int _) g).trans hg_deg
    have hgC_prod : (rootsL.map fun r ↦ max (v r) 1).prod = gC.mahlerMeasure := by
      rw [gC.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
        (hg_monic.map (Int.castRingHom ℂ)).leadingCoeff, norm_one, one_mul, hgC_eq,
        hgL_split.roots_map v.embedding, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by
        simp [v.norm_embedding_eq, max_comm])
    have hsup_le : gC.supNorm ≤ B₀ ^ m := by
      rw [supNorm_eq_iSup]
      refine ciSup_le fun k ↦ ?_
      rcases lt_trichotomy k m with hk | rfl | hk
      · rw [show gC.coeff k = ((g.coeff k : ℤ) : ℂ) by simp [gC], Complex.norm_intCast]
        exact (hcoeff k hk).le
      · have hlc : gC.coeff k = 1 := by
          change (g.map (Int.castRingHom ℂ)).coeff k = 1
          rw [← hgC_deg]; exact (hg_monic.map (Int.castRingHom ℂ)).leadingCoeff
        rw [hlc, norm_one]; exact one_le_pow₀ hB₀
      · rw [coeff_eq_zero_of_natDegree_lt (hgC_deg ▸ hk), norm_zero]; positivity
    have hsqrt_le : Real.sqrt ((m : ℝ) + 1) ≤ 2 ^ m := by
      have hnat : ∀ n : ℕ, n + 1 ≤ 4 ^ n := fun n ↦ by
        induction n with | zero => norm_num | succ k ih =>
          have := Nat.one_le_pow k 4 (by norm_num); rw [pow_succ]; omega
      have hm1 : (m : ℝ) + 1 ≤ (2 ^ m) ^ 2 := by
        have hreal : (m : ℝ) + 1 ≤ (4 : ℝ) ^ m := by exact_mod_cast hnat m
        have h4eq : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        linarith
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((2 ^ m) ^ 2) := Real.sqrt_le_sqrt hm1
        _ = 2 ^ m := Real.sqrt_sq (by positivity)
    have hlandau := gC.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    rw [hgC_deg, ← hgC_prod] at hlandau
    calc (rootsL.map fun r ↦ max (v r) 1).prod ≤ Real.sqrt ((m : ℝ) + 1) * gC.supNorm := hlandau
      _ ≤ 2 ^ m * B₀ ^ m := mul_le_mul hsqrt_le hsup_le (supNorm_nonneg _) (by positivity)
      _ = (2 * B₀) ^ m := (mul_pow 2 B₀ m).symm
  have hmultiset_swap : ∀ (s : Multiset L) (F : NumberField.InfinitePlace L → L → ℝ),
      (s.map fun r ↦ ∏ v : NumberField.InfinitePlace L, F v r).prod =
        ∏ v : NumberField.InfinitePlace L, (s.map (F v)).prod := fun s F ↦ by
    induction s using Multiset.induction_on with
    | empty => simp | cons a t ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih,
        Finset.prod_mul_distrib]
  have hprod_height :
      (rootsL.map Height.mulHeight₁).prod ≤ ((2 * B₀) ^ m) ^ Module.finrank ℚ L := by
    rw [Multiset.map_congr rfl hmulHeight_inf, hmultiset_swap]; simp_rw [Multiset.prod_map_pow]
    rw [← NumberField.InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Multiset.prod_nonneg fun z hz ↦ ?_) _)
      (fun v _ ↦ pow_le_pow_left₀ (Multiset.prod_nonneg fun z hz ↦ ?_) (hmahler_v v) _)
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz; exact zero_le_one.trans (le_max_right _ _)
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz; exact zero_le_one.trans (le_max_right _ _)
  have h2B₀_pos : 0 < 2 * B₀ := by positivity
  have hprod_pos : 0 < (rootsL.map Height.mulHeight₁).prod := Multiset.prod_pos fun z hz ↦ by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz; exact Height.mulHeight₁_pos r
  have hlog_prod : (rootsL.map fun r ↦ Real.log (Height.mulHeight₁ r)).sum ≤
      Module.finrank ℚ L * (m * Real.log (2 * B₀)) := by
    have h1 := Real.log_le_log hprod_pos hprod_height; rw [Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (rootsL.map Height.mulHeight₁).prod =
        (rootsL.map fun r ↦ Real.log (Height.mulHeight₁ r)).sum := by
      change Real.log (rootsL.map Height.mulHeight₁).prod =
        (rootsL.map (Real.log ∘ Height.mulHeight₁)).sum
      rw [← Multiset.map_map]; exact Real.log_multiset_prod fun z hz ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz; exact (Height.mulHeight₁_pos r).ne'
    exact h2 ▸ h1
  have hdim_pos : (0 : ℝ) < Module.finrank ℚ L := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := L)
  have hsum_L : (rootsL.map NumberField.absLogHeight₁).sum ≤ m * Real.log (2 * B₀) := by
    have hmap : rootsL.map NumberField.absLogHeight₁ =
        rootsL.map (fun r ↦ Real.log (Height.mulHeight₁ r) * (Module.finrank ℚ L : ℝ)⁻¹) :=
      Multiset.map_congr rfl fun r _ ↦ by
        rw [NumberField.absLogHeight₁_eq_div, Height.logHeight₁_eq_log_mulHeight₁, div_eq_mul_inv]
    rw [hmap, Multiset.sum_map_mul_right, ← div_eq_mul_inv]
    exact (div_le_iff₀ hdim_pos).2 (by simpa [mul_comm] using hlog_prod)
  let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := Polynomial.SplittingField.lift gQ
    (IsAlgClosed.splits (gQ.map (algebraMap ℚ (AlgebraicClosure ℚ))))
  let rootsAlg : Multiset (AlgebraicClosure ℚ) := rootsL.map φ
  have hrootsAlg_nodup : rootsAlg.Nodup := hrootsL_nodup.map φ.injective
  refine ⟨rootsAlg.toFinset, ?_, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hrootsAlg_nodup, Multiset.card_map, hrootsL_card]
  · intro z hz; obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    have hmap_alg : g.map (Int.castRingHom (AlgebraicClosure ℚ)) = gL.map φ.toRingHom := by
      dsimp [gL]; rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
    rw [hmap_alg]; exact ((mem_roots hgL_monic.ne_zero).mp hr).map φ.toRingHom
  · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hrootsAlg_nodup, Multiset.map_map]
    have hmap_h : (rootsL.map (NumberField.absLogHeight₁ ∘ φ)) =
        rootsL.map NumberField.absLogHeight₁ :=
      Multiset.map_congr rfl fun r _ ↦ NumberField.absLogHeight₁_map φ.toRingHom r
    rwa [hmap_h]

private lemma frequently_absLogHeight₁_le_of_pos {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ)
    [hp : ∀ i, Fact (p i).Prime] (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] :
    ∃ᶠ α : maxGaloisContainedPadic p E in Filter.cofinite,
      NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ) ≤
        2 * Real.log (2 * (4 * ((∏ i : Fin n, p i : ℕ) : ℝ) ^ 3)) := by
  classical
  set P : ℕ := ∏ i : Fin n, p i
  have hP1 : 1 ≤ P := Finset.one_le_prod fun i _ ↦ (hp i).out.pos
  set B₀ : ℝ := 4 * (P : ℝ) ^ 3
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hP3 : (1 : ℝ) ≤ (P : ℝ) ^ 3 := one_le_pow₀ hPR
  have hB₀4 : 4 ≤ B₀ := by dsimp [B₀]; linarith
  have hB₀1 : 1 ≤ B₀ := by linarith
  set C₀ : ℝ := Real.log (2 * B₀)
  have hC₀_nonneg : 0 ≤ C₀ := Real.log_nonneg (by linarith)
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_cofinite] at hnot; simp only [not_not] at hnot
  set N : ℕ := hnot.toFinset.card; set m : ℕ := 2 * N + 2
  have hm2 : 2 ≤ m := by omega
  set f₀ : ℤ[X] := ∏ j ∈ Finset.range m, (X - C (j : ℤ))
  set M : ℤ := (P : ℤ) ^ (2 * m + 1)
  have hM_pos : 0 < M := pow_pos (by exact_mod_cast hP1) _
  set g : ℤ[X] := X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k
  set h : ℤ[X] := ∑ k ∈ Finset.range m, C ((f₀.coeff k).ediv M) * X ^ k
  have hf₀_monic : f₀.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (j : ℤ)
  have hf₀_deg : f₀.natDegree = m := by
    change (∏ j ∈ Finset.range m, (X - C (j : ℤ))).natDegree = m
    rw [natDegree_prod_of_monic (Finset.range m) (fun j : ℕ ↦ X - C (j : ℤ))
      (fun j _ ↦ monic_X_sub_C (j : ℤ))]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hh_le : h.natDegree ≤ m - 1 :=
    natDegree_sum_le_of_forall_le (Finset.range m) _ fun k hk ↦
      (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)
  have hh_deg : h.natDegree < m := by omega
  have hgh : f₀ = g + C M * h := by
    ext k
    change f₀.coeff k = (X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k +
      C M * ∑ k ∈ Finset.range m, C ((f₀.coeff k).ediv M) * X ^ k).coeff k
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_finset_sum, coeff_finset_sum]
    simp only [coeff_C_mul_X_pow, coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    rcases lt_trichotomy k m with hk | rfl | hk
    · simp only [hk.ne, ↓reduceIte, hk, zero_add]; exact (Int.emod_add_mul_ediv (f₀.coeff k) M).symm
    · simp only [↓reduceIte, lt_self_iff_false, mul_zero, add_zero]
      exact hf₀_deg ▸ hf₀_monic.leadingCoeff
    · have hlt : ¬ k < m := by omega
      simp only [hk.ne', ↓reduceIte, hlt, mul_zero, add_zero]
      exact coeff_eq_zero_of_natDegree_lt (hf₀_deg ▸ hk)
  have hg_coeff_lt : ∀ k < m, ‖((g.coeff k : ℤ) : ℝ)‖ < B₀ ^ m := fun k hk ↦ by
    have hgk : g.coeff k = (f₀.coeff k).emod M := by
      change (X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k).coeff k = _
      rw [coeff_add, coeff_X_pow, coeff_finset_sum]; simp [Finset.sum_ite_eq, hk, hk.ne]
    have hnonneg : 0 ≤ g.coeff k := hgk ▸ Int.emod_nonneg _ hM_pos.ne'
    have hltR : ((g.coeff k : ℤ) : ℝ) < (M : ℝ) := by
      exact_mod_cast (hgk ▸ Int.emod_lt_of_pos _ hM_pos : g.coeff k < M)
    have habs : ‖((g.coeff k : ℤ) : ℝ)‖ = (g.coeff k : ℝ) :=
      Real.norm_of_nonneg (by exact_mod_cast hnonneg)
    have hMR : (M : ℝ) = (P : ℝ) ^ (2 * m + 1) := by dsimp [M]; push_cast; rfl
    have hpow1 : (P : ℝ) ^ (2 * m + 1) ≤ (P : ℝ) ^ (3 * m) :=
      pow_le_pow_right₀ (by exact_mod_cast hP1) (by omega)
    have hpow2 : (P : ℝ) ^ (3 * m) < B₀ ^ m := by
      rw [show (P : ℝ) ^ (3 * m) = ((P : ℝ) ^ 3) ^ m by ring]
      exact pow_lt_pow_left₀ (by dsimp [B₀]; linarith) (by positivity) (by omega)
    linarith
  have hg_deg : g.natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · change (X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k).natDegree ≤ m
      exact (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le m)
        (natDegree_sum_le_of_forall_le _ _ fun k hk ↦
          (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega)))
    · change (X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k).coeff m ≠ 0
      rw [coeff_add, coeff_X_pow, coeff_finset_sum]; simp [Finset.sum_ite_eq]
  have hg_monic : g.Monic := by
    rw [Monic, leadingCoeff, hg_deg]
    change (X ^ m + ∑ k ∈ Finset.range m, C ((f₀.coeff k).emod M) * X ^ k).coeff m = 1
    rw [coeff_add, coeff_X_pow, coeff_finset_sum]; simp [Finset.sum_ite_eq]
  have hlocal_split : ∀ i : Fin n,
      (g.map (Int.castRingHom ℚ_[p i])).Separable ∧
        (g.map (Int.castRingHom ℚ_[p i])).Splits := fun i ↦ by
    have hdvd_P : (p i : ℤ) ∣ P := by exact_mod_cast (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
    exact hensel_splits_perturbed_range_poly (p i) m hm2 hM_pos.ne'
      (pow_dvd_pow_of_dvd hdvd_P (2 * m + 1)) g h hh_deg hgh
  have hgQ_sep : (g.map (Int.castRingHom ℚ)).Separable := by
    let i₀ : Fin n := ⟨0, hn⟩; have _ : Nontrivial ℚ_[p i₀] := Field.toNontrivial
    have hcomp : Int.castRingHom ℚ_[p i₀] =
        (algebraMap ℚ ℚ_[p i₀]).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    have hsep := (hlocal_split i₀).1; rw [hcomp, ← Polynomial.map_map] at hsep
    exact (separable_map (algebraMap ℚ ℚ_[p i₀])).mp hsep
  obtain ⟨R, hR_card, hR_root, hR_sum⟩ :=
    sum_absLogHeight₁_roots_le g hg_monic hg_deg hgQ_sep hB₀1 hg_coeff_lt
  set R_good : Finset (AlgebraicClosure ℚ) :=
    R.filter (fun z ↦ NumberField.absLogHeight₁ z ≤ 2 * C₀)
  have hR_good_card : N + 1 ≤ R_good.card := by
    by_contra! hlt
    set R_bad : Finset (AlgebraicClosure ℚ) :=
      R.filter (fun z ↦ ¬ NumberField.absLogHeight₁ z ≤ 2 * C₀)
    have hpart := Finset.card_filter_add_card_filter_not (s := R)
      (p := fun z ↦ NumberField.absLogHeight₁ z ≤ 2 * C₀)
    have hR_bad_card : N + 2 ≤ R_bad.card := by
      have h1 : R_good.card + R_bad.card = m := hpart.trans hR_card; omega
    have hR_bad_ne : R_bad.Nonempty := Finset.card_pos.mp (by omega)
    have hbad_lt : (R_bad.card : ℝ) * (2 * C₀) < ∑ z ∈ R_bad, NumberField.absLogHeight₁ z := by
      simpa [Finset.sum_const] using Finset.sum_lt_sum_of_nonempty hR_bad_ne
        (fun z hz ↦ lt_of_not_ge (Finset.mem_filter.mp hz).2)
    have hbad_le_R :
        ∑ z ∈ R_bad, NumberField.absLogHeight₁ z ≤ ∑ z ∈ R, NumberField.absLogHeight₁ z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun z _ _ ↦ NumberField.zero_le_absLogHeight₁ z)
    have hm_le_bad : (m : ℝ) ≤ 2 * (R_bad.card : ℝ) := by
      exact_mod_cast (by omega : m ≤ 2 * R_bad.card)
    have hmul_le : (m : ℝ) * C₀ ≤ (R_bad.card : ℝ) * (2 * C₀) := by
      calc (m : ℝ) * C₀ ≤ (2 * (R_bad.card : ℝ)) * C₀ := by gcongr
        _ = (R_bad.card : ℝ) * (2 * C₀) := by ring
    linarith
  have hR_mem : ∀ z ∈ R_good, z ∈ maxGaloisContainedPadic p E := fun z hz ↦ by
    have hzR : z ∈ R := (Finset.mem_filter.mp hz).1
    have hg_Qrat : (g.map (Int.castRingHom (NumberField.RingOfIntegers ℚ))).Monic := hg_monic.map _
    have hsplit_E : ∀ i : Fin n,
        ((g.map (Int.castRingHom (NumberField.RingOfIntegers ℚ))).map
          (((algebraMap ℚ_[p i] (E i)).comp (algebraMap ℚ ℚ_[p i])).comp
            (algebraMap (NumberField.RingOfIntegers ℚ) ℚ))).Splits := fun i ↦ by
      have hcomp1 : (((algebraMap ℚ_[p i] (E i)).comp (algebraMap ℚ ℚ_[p i])).comp
          (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)).comp
          (Int.castRingHom (NumberField.RingOfIntegers ℚ)) =
          (algebraMap ℚ_[p i] (E i)).comp (Int.castRingHom ℚ_[p i]) := RingHom.ext_int _ _
      rw [Polynomial.map_map, hcomp1, ← Polynomial.map_map]
      exact (hlocal_split i).2.map (algebraMap ℚ_[p i] (E i))
    have hroot_Qrat : ((g.map (Int.castRingHom (NumberField.RingOfIntegers ℚ))).map
        (algebraMap (NumberField.RingOfIntegers ℚ) (AlgebraicClosure ℚ))).IsRoot z := by
      have hcomp : (algebraMap (NumberField.RingOfIntegers ℚ) (AlgebraicClosure ℚ)).comp
          (Int.castRingHom (NumberField.RingOfIntegers ℚ)) =
          Int.castRingHom (AlgebraicClosure ℚ) := RingHom.ext_int _ _
      rw [Polynomial.map_map, hcomp]; exact hR_root z hzR
    exact (root_mem_ringOfIntegers_maxGaloisContainedHom
      (fun i ↦ (algebraMap ℚ_[p i] (E i)).comp (algebraMap ℚ ℚ_[p i]))
      (g.map (Int.castRingHom (NumberField.RingOfIntegers ℚ)))
      hg_Qrat hsplit_E z hroot_Qrat).1
  let S : Finset (maxGaloisContainedPadic p E) :=
    R_good.attach.image (fun z ↦ ⟨z.1, hR_mem z.1 z.2⟩)
  have hS_card : S.card = R_good.card := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.mk.inj h)),
      Finset.card_attach]
  have hS_sub : S ⊆ hnot.toFinset := fun α hα ↦ by
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hα
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact (Finset.mem_filter.mp hz).2
  have hle := Finset.card_le_card hS_sub; omega

private lemma isCoboundedUnder_absLogHeight₁ {n : ℕ} (p : Fin n → ℕ)
    [∀ i, Fact (p i).Prime] (E : Fin n → Type*) [∀ i, Field (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] :
    Filter.cofinite.IsCoboundedUnder (· ≥ ·)
      (fun α : maxGaloisContainedPadic p E ↦
        NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Filter.IsCoboundedUnder.of_frequently_le (frequently_absLogHeight₁_le_of_zero p E)
  · exact Filter.IsCoboundedUnder.of_frequently_le (frequently_absLogHeight₁_le_of_pos hn p E)

end Coboundedness

/-! ### Main Theorem and Concrete Witness -/

section MainTheorem

/-- **Bombieri–Zannier lower bound**: for distinct primes `p_0, ..., p_{n-1}` and nonarchimedean
local field extensions `E_i / ℚ_{p_i}`, the limit infimum of the absolute logarithmic Weil height
on the maximal Galois extension `L` of `ℚ` contained in all `E_i` satisfies
`(1 / 2) * ∑ i, log (p i) / (e_i * (p_i ^ f_i + 1)) ≤ liminf_{α ∈ L} h(α)`. -/
theorem thm_BZ_lower {n : ℕ} (p : Fin n → ℕ) [∀ i, Fact (p i).Prime]
    (hinj : Function.Injective p)
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, ValuativeRel (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    [∀ i, Algebra ℚ_[p i] (E i)] [∀ i, ValuativeExtension ℚ_[p i] (E i)] :
    (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p i) /
        ((TauCeti.ramificationIndex ℚ_[p i] (E i) : ℝ) *
          ((p i : ℝ) ^ TauCeti.inertiaDegree ℚ_[p i] (E i) + 1)) ≤
      Filter.liminf
        (fun α : maxGaloisContainedPadic p E ↦
          NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
        Filter.cofinite := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  refine Filter.le_liminf_of_le (isCoboundedUnder_absLogHeight₁ p E) ?_
  rw [Filter.eventually_cofinite]
  simpa only [not_le] using finite_setOf_absLogHeight₁_lt p hinj E hε

/-- **Concrete intended-domain witness**: instantiating `thm_BZ_lower` on the wildly ramified
quadratic extension `ℚ₂(√2) / ℚ₂` (`e = 2`, `f = 1`) yields
`Real.log 2 / 12 ≤ Filter.liminf (fun α ↦ NumberField.absLogHeight₁ α) Filter.cofinite`. -/
theorem dyadicSqrtTwo_BZ_lower_witness :
    let _ : ∀ _ : Fin 1, Fact ((2 : ℕ).Prime) := fun _ ↦ ⟨Nat.prime_two⟩
    Real.log 2 / 12 ≤
      Filter.liminf
        (fun α : maxGaloisContainedPadic (fun _ : Fin 1 ↦ 2)
            (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo) ↦
          NumberField.absLogHeight₁ (α : AlgebraicClosure ℚ))
        Filter.cofinite := by
  let _ : ∀ _ : Fin 1, Fact ((2 : ℕ).Prime) := fun _ ↦ ⟨Nat.prime_two⟩
  have hlow := thm_BZ_lower (fun _ : Fin 1 ↦ 2) (fun i j _ ↦ Subsingleton.elim i j)
    (fun _ : Fin 1 ↦ TauCeti.DyadicSqrtTwo)
  have hsum :
      (1 / 2 : ℝ) * ∑ _ : Fin 1, Real.log 2 /
          ((TauCeti.ramificationIndex ℚ_[2] TauCeti.DyadicSqrtTwo : ℝ) *
            ((2 : ℝ) ^ TauCeti.inertiaDegree ℚ_[2] TauCeti.DyadicSqrtTwo + 1)) =
        Real.log 2 / 12 := by
    rw [Fin.sum_univ_one, TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two,
      TauCeti.DyadicSqrtTwo.inertiaDegree_eq_one]
    norm_num; ring
  exact hsum ▸ hlow

end MainTheorem

end Papers.arxiv_2101_08631
