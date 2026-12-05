module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848, https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Papers.arxiv_2109_09848.LocalUnits
import Papers.arxiv_2109_09848.OddPrimeCharacters
import Papers.arxiv_2109_09848.UnramifiedTwoFields
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Dyadic Conductors and Local Euler Factors for Unramified $2$

This module formalizes Lemma `\label{conductor}` of Section 6 (`thesis.tex`, lines 358–368) and
the dyadic signed local factor theorems of Section 7 (`thesis.tex`, lines 478–495) of
Alexandr Beneš, *Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.«arxiv-2109.09848».splitTwo_conductor_counts`,
  `Papers.«arxiv-2109.09848».localFactor_split_two`, and
  `Papers.«arxiv-2109.09848».oddLocalFactor_split_two`: for a split prime $v$ above $2$, there
  are $4$ quadratic characters on $\mathcal{U}_v$ ($1$ trivial of conductor $0$, $1$ odd of
  conductor $2$, $2$ of conductor $3$ with $1$ even and $1$ odd), yielding
  $g_v(s) = 1 + N(v)^{-2s} + 2 N(v)^{-3s}$ and $g_-(s)_v = 1 - N(v)^{-2s}$.
* `Papers.«arxiv-2109.09848».inertTwo_conductor_counts`,
  `Papers.«arxiv-2109.09848».localFactor_inert_two`, and
  `Papers.«arxiv-2109.09848».oddLocalFactor_inert_two`: for an inert prime $v$ above $2$, there
  are $8$ quadratic characters on $\mathcal{U}_v$ ($1$ trivial of conductor $0$, $3$ of conductor
  $2$ with $1$ even and $2$ odd, $4$ of conductor $3$ with $2$ even and $2$ odd), yielding
  $g_v(s) = 1 + 3 N(v)^{-2s} + 4 N(v)^{-3s}$ and $g_-(s)_v = 1 - N(v)^{-2s}$.
* `Papers.«arxiv-2109.09848».inertTwo_conductor_erratum_counterexample`: explicit witness on
  $\mathbb{Q}(\sqrt{-11})$ refuting the typo *"3 of them with local conductor 3 and 4 with local
  conductor 3"* in `thesis.tex` (line 361).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti

/-! ### Section 6 (`\label{conductor}`), dyadic Euler factors & erratum counterexample -/

section DyadicConductors

/-- When `e(A/ℚ_2) = 1`, `U_A^(3) ≤ (Aˣ)^2`, so every quadratic character vanishes on `U_A^(3)`. -/
theorem unitFiltration_three_le_ker_of_e_one {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : (2 : A) ≠ 0)
    (he : TauCeti.natCastValuation A 2 h2 = 1)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) {u : Aˣ}
    (hu : u ∈ TauCeti.unitFiltration A 3) :
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 3) hu⟩ = 1 :=
  ker_of_unitFiltration_le_powTwo (by
    have h := TauCeti.unitFiltration_le_range_powMonoidHom_two h2; rwa [he] at h) χ hu

/-- Every quadratic character on a local field with `e(A/ℚ_2) = 1` has Artin conductor `≤ 3`. -/
theorem localArtinConductor_le_three_of_e_one {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : (2 : A) ≠ 0)
    (he : TauCeti.natCastValuation A 2 h2 = 1)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ 3 :=
  localArtinConductor_le_of_unitFiltration_le_powTwo (by
    have h := TauCeti.unitFiltration_le_range_powMonoidHom_two h2; rwa [he] at h) χ

private lemma localArtinConductor_le_one_iff_eq_one_of_card_eq_two {A : Type*} [Field A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A]
    (hk : Nat.card 𝓀[A] = 2) (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ 1 ↔ χ = 1 := by
  have h10 := (TauCeti.unitFiltration_one_eq_unitFiltration_zero_iff (K := A)).mpr hk
  rw [localArtinConductor_le_iff_zmod χ 1]
  exact ⟨fun h ↦ MonoidHom.ext fun x ↦ h x.1 (h10.symm ▸ x.2), fun h u _ ↦ by rw [h]; rfl⟩

private lemma localArtinConductor_le_one_iff_eq_one_of_card_eq_four {A : Type*} [Field A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A]
    (hk : Nat.card 𝓀[A] = 4) (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ 1 ↔ χ = 1 := by
  rw [localArtinConductor_le_iff_zmod χ 1]
  refine ⟨fun h ↦ MonoidHom.ext fun u ↦ ?_, fun h u _ ↦ by rw [h]; rfl⟩
  have hq : Nat.card (TauCeti.UnitFiltrationGraded A 0) = 3 := by
    rw [TauCeti.natCard_unitFiltrationGraded_zero, hk]
  let _ := Fintype.ofFinite (TauCeti.UnitFiltrationGraded A 0)
  have hpow3 : (QuotientGroup.mk u : TauCeti.UnitFiltrationGraded A 0) ^ 3 = 1 := by
    rw [← hq, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hpow3
  have hc3 : (χ u) ^ 3 = 1 := by rw [← map_pow]; exact h (u.1 ^ 3) hpow3
  have hc2 : (χ u) ^ 2 = 1 := mul_zmod_two_sq_eq_one (χ u)
  calc χ u = (χ u) ^ 3 * ((χ u) ^ 2)⁻¹ := by group
    _ = 1 := by rw [hc3, hc2, inv_one, mul_one]

private def u8_5 : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩

private lemma pow_zmod_val_add {G : Type*} [Monoid G] {u : G} {n : ℕ} [NeZero n]
    (hu : u ^ n = 1) (a b : ZMod n) : u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rw [ZMod.val_add]
  calc u ^ ((a.val + b.val) % n)
      = (u ^ n) ^ ((a.val + b.val) / n) * u ^ ((a.val + b.val) % n) := by
        rw [hu, one_pow, one_mul]
    _ = u ^ (n * ((a.val + b.val) / n) + (a.val + b.val) % n) := by rw [pow_add, pow_mul]
    _ = u ^ (a.val + b.val) := by rw [Nat.div_add_mod]
    _ = u ^ a.val * u ^ b.val := pow_add _ _ _

private def splitMod8Hom :
    (ZMod 8)ˣ ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  let g : Multiplicative (ZMod 2 × ZMod 2) →* (ZMod 8)ˣ :=
    { toFun := fun x ↦ (-1 : (ZMod 8)ˣ) ^ x.toAdd.1.val * u8_5 ^ x.toAdd.2.val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
          pow_zmod_val_add (by decide : (-1 : (ZMod 8)ˣ) ^ 2 = 1),
          pow_zmod_val_add (by decide : u8_5 ^ 2 = 1)]
        ac_rfl }
  (MulEquiv.ofBijective g (by
    have hbij : ∀ a b : ZMod 2, ∀ u : (ZMod 8)ˣ,
        (g (Multiplicative.ofAdd (a, b)) = u ↔
          (a, b) = (if u = 1 ∨ u = u8_5 then 0 else 1,
            if u = 1 ∨ u = -1 then 0 else 1)) := by
      decide
    refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
      rw [Multiplicative.ofAdd.apply_eq_iff_eq]
      exact ((hbij a₁ b₁ _).mp rfl).trans ((hbij a₂ b₂ _).mp hxy.symm).symm
    · exact ⟨Multiplicative.ofAdd (_, _), (hbij _ _ u).mpr rfl⟩)).symm

private lemma splitMod8Hom_neg_one :
    splitMod8Hom (-1) = Multiplicative.ofAdd (1, 0) := by
  apply splitMod8Hom.symm.injective; rw [splitMod8Hom.symm_apply_apply]; decide

private lemma splitMod8Hom_u8_5 :
    splitMod8Hom u8_5 = Multiplicative.ofAdd (0, 1) := by
  apply splitMod8Hom.symm.injective; rw [splitMod8Hom.symm_apply_apply]; decide

private def fiveLocalUnit : TauCeti.unitFiltration ℚ_[2] 0 :=
  TauCeti.unitFiltrationZeroEquivIntegerUnits.symm
    (Padic.isUnit_intCast_integerRing (p := 2) (m := 5) (by decide)).unit

private lemma coe_fiveLocalUnit : ((fiveLocalUnit : ℚ_[2]ˣ) : ℚ_[2]) = 5 := by
  change (((TauCeti.unitFiltrationZeroEquivIntegerUnits.symm
    (Padic.isUnit_intCast_integerRing (p := 2) (m := 5) (by decide)).unit :
      TauCeti.unitFiltration ℚ_[2] 0) : ℚ_[2]ˣ) : ℚ_[2]) = 5
  rw [TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm, IsUnit.unit_spec]
  norm_cast

private lemma fiveLocalUnit_mem_two :
    (fiveLocalUnit : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 2 := by
  rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le two_ne_zero
    (TauCeti.Padic.irreducible_natCast_self (p := 2))]
  have hsub : ((fiveLocalUnit : ℚ_[2]ˣ) : ℚ_[2]) - 1 =
      (((2 : ℕ) : 𝒪[ℚ_[2]]) : ℚ_[2]) ^ 2 := by
    rw [coe_fiveLocalUnit]; norm_cast
  rw [hsub, map_pow]

private def padicTwoMod8Hom :
    TauCeti.unitFiltration ℚ_[2] 0 →* Multiplicative (ZMod 2 × ZMod 2) :=
  splitMod8Hom.toMonoidHom.comp (padicTwoModHom 3)

private lemma padicTwoMod8Hom_ker :
    padicTwoMod8Hom.ker = (TauCeti.unitFiltration ℚ_[2] 3).subgroupOf _ := by
  ext u
  rw [padicTwoMod8Hom, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_eq_one_iff _ splitMod8Hom.injective, ← MonoidHom.mem_ker,
    padicTwoModHom_ker (n := 3) (by decide)]

private lemma padicTwoMod8Hom_negOne :
    padicTwoMod8Hom (negOneLocalUnit ℚ_[2]) = Multiplicative.ofAdd (1, 0) := by
  rw [padicTwoMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    padicTwoModHom_negOne, splitMod8Hom_neg_one]

private lemma padicTwoMod8Hom_five :
    padicTwoMod8Hom fiveLocalUnit = Multiplicative.ofAdd (0, 1) := by
  have h3 : padicTwoModHom 3 fiveLocalUnit = u8_5 := by
    apply Units.ext
    have hval : (TauCeti.unitFiltrationToIntegerUnits 0 fiveLocalUnit : 𝒪[ℚ_[2]]) =
        (5 : 𝒪[ℚ_[2]]) := by
      apply Subtype.coe_injective
      change (((TauCeti.unitFiltrationToIntegerUnits 0 fiveLocalUnit : 𝒪[ℚ_[2]]ˣ) :
        𝒪[ℚ_[2]]) : ℚ_[2]) = ((5 : 𝒪[ℚ_[2]]) : ℚ_[2])
      rw [TauCeti.coe_unitFiltrationToIntegerUnits, coe_fiveLocalUnit]
      norm_cast
    exact (padicTwoModHom_of_natCast (n := 3) (m := 5) fiveLocalUnit hval).trans (by decide)
  rw [padicTwoMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h3, splitMod8Hom_u8_5]

private lemma padicTwoMod8Hom_of_mem_two {u : TauCeti.unitFiltration ℚ_[2] 0}
    (hu : (u : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 2) :
    padicTwoMod8Hom u = 1 ∨ padicTwoMod8Hom u = Multiplicative.ofAdd (0, 1) := by
  have h1 : padicTwoModHom 2 u = 1 := by
    rw [← MonoidHom.mem_ker, padicTwoModHom_ker (n := 2) (by decide)]
    exact hu
  have hcompat := padicTwoModHom_two_eq_unitsMap u
  rw [h1] at hcompat
  have h8 : padicTwoModHom 3 u = 1 ∨ padicTwoModHom 3 u = u8_5 :=
    (by decide : ∀ w : (ZMod 8)ˣ, ZMod.unitsMap (by decide : 4 ∣ 8) w = 1 →
      w = 1 ∨ w = u8_5) _ hcompat
  rcases h8 with h | h
  · left; rw [padicTwoMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, map_one]
  · right; rw [padicTwoMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
      splitMod8Hom_u8_5]

private def prodTwoMulChar (a b : ZMod 2) :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun p ↦ a * p.1 + b * p.2
      map_zero' := by simp
      map_add' := fun x y ↦ by simp; ring }

private def padicTwoCharEquiv :
    (TauCeti.unitFiltration ℚ_[2] 0 →* Multiplicative (ZMod 2)) ≃ ZMod 2 × ZMod 2 where
  toFun χ := (Multiplicative.toAdd (χ (negOneLocalUnit ℚ_[2])),
    Multiplicative.toAdd (χ fiveLocalUnit))
  invFun p := (prodTwoMulChar p.1 p.2).comp padicTwoMod8Hom
  left_inv χ := by
    ext u
    have hker3 : ∀ w : TauCeti.unitFiltration ℚ_[2] 0,
        padicTwoMod8Hom w = 1 → χ w = 1 := fun w hw ↦ by
      rw [← MonoidHom.mem_ker, padicTwoMod8Hom_ker] at hw
      exact unitFiltration_three_le_ker_of_e_one two_ne_zero
        (Padic.natCastValuation_self (p := 2)) χ hw
    obtain ⟨⟨a, b⟩, hab⟩ := Multiplicative.ofAdd.surjective (padicTwoMod8Hom u)
    let g := (negOneLocalUnit ℚ_[2]) ^ a.val * fiveLocalUnit ^ b.val
    have hg_eq : padicTwoMod8Hom g = padicTwoMod8Hom u := by
      have ha1 : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ^ a.val =
          Multiplicative.ofAdd (a, (0 : ZMod 2)) := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow]
        ext <;> simp [nsmul_eq_mul]
      have hb1 : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ^ b.val =
          Multiplicative.ofAdd ((0 : ZMod 2), b) := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow]
        ext <;> simp [nsmul_eq_mul]
      calc padicTwoMod8Hom g
          = padicTwoMod8Hom (negOneLocalUnit ℚ_[2]) ^ a.val *
              padicTwoMod8Hom fiveLocalUnit ^ b.val := by simp [g]
        _ = Multiplicative.ofAdd (a, (0 : ZMod 2)) *
              Multiplicative.ofAdd ((0 : ZMod 2), b) := by
            rw [padicTwoMod8Hom_negOne, padicTwoMod8Hom_five, ha1, hb1]
        _ = padicTwoMod8Hom u := by
            rw [← hab]; apply Multiplicative.toAdd.injective; rw [toAdd_mul]; ext <;> simp
    have hu_g : χ u = χ g := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      exact hker3 (u * g⁻¹) (by rw [map_mul, map_inv, hg_eq, mul_inv_cancel])
    rw [hu_g]
    change (prodTwoMulChar (Multiplicative.toAdd (χ (negOneLocalUnit ℚ_[2])))
        (Multiplicative.toAdd (χ fiveLocalUnit))) (padicTwoMod8Hom u) = χ g
    rw [← hab]
    apply Multiplicative.toAdd.injective
    simp only [g, map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul,
      prodTwoMulChar, AddMonoidHom.coe_toMultiplicative, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Function.comp_apply, toAdd_ofAdd, ZMod.natCast_zmod_val]
    ring
  right_inv p := by
    ext <;> simp [prodTwoMulChar, padicTwoMod8Hom_negOne, padicTwoMod8Hom_five]

private lemma padicTwoCharEquiv_conductor_isEven
    (χ : TauCeti.unitFiltration ℚ_[2] 0 →* Multiplicative (ZMod 2)) :
    (localArtinConductor χ =
      if padicTwoCharEquiv χ = (0, 0) then 0
      else if (padicTwoCharEquiv χ).2 = 0 then 2 else 3) ∧
    (IsEvenLocalChar χ ↔ (padicTwoCharEquiv χ).1 = 0) := by
  have he : TauCeti.natCastValuation ℚ_[2] 2 two_ne_zero = 1 :=
    Padic.natCastValuation_self (p := 2)
  have hk2 : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  have hle3 := localArtinConductor_le_three_of_e_one two_ne_zero he χ
  have hle1 : localArtinConductor χ ≤ 1 ↔ χ = 1 :=
    localArtinConductor_le_one_iff_eq_one_of_card_eq_two hk2 χ
  have hχ1 : χ = 1 ↔ padicTwoCharEquiv χ = (0, 0) := by
    rw [← padicTwoCharEquiv.apply_eq_iff_eq]; simp [padicTwoCharEquiv]
  have hle2 : localArtinConductor χ ≤ 2 ↔ (padicTwoCharEquiv χ).2 = 0 := by
    rw [localArtinConductor_le_iff_zmod χ 2]
    constructor
    · intro h
      have h5 := h _ fiveLocalUnit_mem_two
      simpa [padicTwoCharEquiv] using congrArg Multiplicative.toAdd h5
    · intro hb u hu
      have hχ_eq : χ = padicTwoCharEquiv.symm (padicTwoCharEquiv χ) :=
        (padicTwoCharEquiv.symm_apply_apply χ).symm
      rw [hχ_eq]
      change prodTwoMulChar (padicTwoCharEquiv χ).1 (padicTwoCharEquiv χ).2
        (padicTwoMod8Hom ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 2) hu⟩) = 1
      rcases padicTwoMod8Hom_of_mem_two (u := ⟨u, TauCeti.unitFiltration_antitone
        (Nat.zero_le 2) hu⟩) hu with h0 | h0 <;> rw [h0]
      · simp
      · simp [prodTwoMulChar, hb]
  refine ⟨?_, ?_⟩
  · by_cases h0 : padicTwoCharEquiv χ = (0, 0)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hχ1.mpr h0, localArtinConductor_one]
    · rw [ite_eq_right_iff.mpr (fun he0 ↦ absurd he0 h0)]
      have hgt1 : 1 < localArtinConductor χ := by
        by_contra hle; exact h0 (hχ1.mp (hle1.mp (by omega)))
      by_cases hb : (padicTwoCharEquiv χ).2 = 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)]; have := hle2.mpr hb; omega
      · rw [ite_eq_right_iff.mpr (fun he0 ↦ absurd he0 hb)]
        have : ¬ localArtinConductor χ ≤ 2 := fun h ↦ hb (hle2.mp h); omega
  · rw [isEvenLocalChar_iff]
    change χ (negOneLocalUnit ℚ_[2]) = 1 ↔ Multiplicative.toAdd (χ (negOneLocalUnit ℚ_[2])) = 0
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩

private def charEquivOfAlgEquiv {A B : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A] [ValuativeExtension ℚ_[2] A]
    [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
    [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B] [Algebra.IsAlgebraic ℚ_[2] B]
    (e : A ≃ₐ[ℚ_[2]] B) :
    (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) ≃
      (TauCeti.unitFiltration B 0 →* Multiplicative (ZMod 2)) where
  toFun χ := χ.comp (unitFiltrationZeroEquivOfAlgEquiv e).symm.toMonoidHom
  invFun ψ := ψ.comp (unitFiltrationZeroEquivOfAlgEquiv e).toMonoidHom
  left_inv χ := by ext u; simp
  right_inv ψ := by ext u; simp

private lemma charEquivOfAlgEquiv_symm_conductor {A B : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A]
    [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor (charEquivOfAlgEquiv e χ) = localArtinConductor χ := by
  have h : χ = (charEquivOfAlgEquiv e χ).comp (unitFiltrationZeroEquivOfAlgEquiv e).toMonoidHom :=
    ((charEquivOfAlgEquiv e).left_inv χ).symm
  conv_rhs => rw [h]
  exact (localArtinConductor_comp_unitFiltrationZeroEquivOfAlgEquiv e _).symm

private lemma charEquivOfAlgEquiv_symm_isEven {A B : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A]
    [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    IsEvenLocalChar (charEquivOfAlgEquiv e χ) ↔ IsEvenLocalChar χ := by
  have h : χ = (charEquivOfAlgEquiv e χ).comp (unitFiltrationZeroEquivOfAlgEquiv e).toMonoidHom :=
    ((charEquivOfAlgEquiv e).left_inv χ).symm
  conv_rhs => rw [h]
  exact (isEvenLocalChar_comp_unitFiltrationZeroEquivOfAlgEquiv e _).symm

private def splitTwoCharEquiv {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) ≃
      ZMod 2 × ZMod 2 :=
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ : ValuativeExtension ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toValuativeExtension
  have _ : Algebra.IsAlgebraic ℚ_[2] ℚ_[2] := isAlgebraic_padicTwo
  let eA := (nonempty_adicCompletion_algEquiv_padicTwo_of_split he hf).some
  (charEquivOfAlgEquiv eA).trans padicTwoCharEquiv

private lemma splitTwoCharEquiv_spec {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    let p := splitTwoCharEquiv hv he hf χ
    (localArtinConductor χ = if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) ∧
      (IsEvenLocalChar χ ↔ p.1 = 0) := by
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ := (finitePadicExtensionAdicCompletion (p := 2) v).toValuativeExtension
  have _ := isAlgebraic_padicTwo
  let eA := (nonempty_adicCompletion_algEquiv_padicTwo_of_split he hf).some
  exact ⟨(charEquivOfAlgEquiv_symm_conductor eA χ).symm ▸
      (padicTwoCharEquiv_conductor_isEven (charEquivOfAlgEquiv eA χ)).1,
    (charEquivOfAlgEquiv_symm_isEven eA χ).symm.trans
      (padicTwoCharEquiv_conductor_isEven (charEquivOfAlgEquiv eA χ)).2⟩

private lemma splitTwoCharEquiv_conductor {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    let p := splitTwoCharEquiv hv he hf χ
    localArtinConductor χ = if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3 :=
  (splitTwoCharEquiv_spec hv he hf χ).1

private lemma splitTwoCharEquiv_isEven {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    IsEvenLocalChar χ ↔ (splitTwoCharEquiv hv he hf χ).1 = 0 :=
  (splitTwoCharEquiv_spec hv he hf χ).2

/-- **Section 6, Lemma `\label{conductor}` (split case)** and **Section 7 parity counts**:
At a split prime `v` over `2`, there are `4` quadratic characters on `U_v`: `1` trivial
(conductor `0`, even), `1` of conductor `2` (odd), and `2` of conductor `3` (`1` even, `1` odd). -/
theorem splitTwo_conductor_counts {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) = 4 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 0} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3} = 2 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2 ∧ IsEvenLocalChar χ} = 0 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2 ∧ ¬ IsEvenLocalChar χ} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3 ∧ IsEvenLocalChar χ} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3 ∧ ¬ IsEvenLocalChar χ} = 1 := by
  let E := splitTwoCharEquiv hv he hf
  have hcond := splitTwoCharEquiv_conductor hv he hf
  have hev := splitTwoCharEquiv_isEven hv he hf
  have hsub {P : (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → Prop}
      {Q : ZMod 2 × ZMod 2 → Prop} [DecidablePred Q] (hPQ : ∀ χ, P χ ↔ Q (E χ)) (k : ℕ)
      (hk : Fintype.card {p : ZMod 2 × ZMod 2 // Q p} = k) :
      Nat.card {χ // P χ} = k := by
    rw [Nat.card_congr (Equiv.subtypeEquiv E fun χ ↦ hPQ χ), Nat.card_eq_fintype_card]; exact hk
  refine ⟨by rw [Nat.card_congr E, Nat.card_prod, Nat.card_zmod],
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 0)
      (fun χ ↦ by rw [hcond χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 2)
      (fun χ ↦ by rw [hcond χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 3)
      (fun χ ↦ by rw [hcond χ]) 2 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 2 ∧ p.1 = 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 0 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 2 ∧ p.1 ≠ 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 3 ∧ p.1 = 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0) then 0 else if p.2 = 0 then 2 else 3) = 3 ∧ p.1 ≠ 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 1 (by decide)⟩

/-- Local Euler factor `g_v(s) = 1 + N(v)^{-2s} + 2 N(v)^{-3s}` at a split prime `v` over `2`. -/
theorem localFactor_split_two {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) (s : ℂ) :
    localFactor v s =
      1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) +
        2 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-3 * s) := by
  classical
  let E := splitTwoCharEquiv hv he hf
  let _ := Fintype.ofEquiv (ZMod 2 × ZMod 2) E.symm
  rw [localFactor_def, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv E _
    (fun p ↦ (Ideal.absNorm v.asIdeal : ℂ) ^
      (-(if p = (0, 0) then (0 : ℕ) else if p.2 = 0 then 2 else 3 : ℂ) * s))
    fun χ ↦ ?_).trans ?_
  · rw [splitTwoCharEquiv_conductor hv he hf χ]; split_ifs <;> simp
  · rw [Fintype.sum_prod_type, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), Prod.mk.injEq, and_true,
      and_false, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0), CharP.cast_eq_zero, neg_zero,
      zero_mul, Complex.cpow_zero]
    ring

/-- Signed local Euler factor `g_-(s)_v = 1 - N(v)^{-2s}` at a split prime `v` over `2`. -/
theorem oddLocalFactor_split_two {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) (s : ℂ) :
    oddLocalFactor v s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) := by
  classical
  let E := splitTwoCharEquiv hv he hf
  let _ := Fintype.ofEquiv (ZMod 2 × ZMod 2) E.symm
  rw [oddLocalFactor_def, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv E _
    (fun p ↦ (if p.1 = 0 then (1 : ℂ) else -1) *
      (Ideal.absNorm v.asIdeal : ℂ) ^
        (-(if p = (0, 0) then (0 : ℕ) else if p.2 = 0 then 2 else 3 : ℂ) * s))
    fun χ ↦ ?_).trans ?_
  · rw [splitTwoCharEquiv_conductor hv he hf χ,
      localCharParitySign_eq_ite (p := (E χ).1 = 0) (splitTwoCharEquiv_isEven hv he hf χ)]
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), Prod.mk.injEq, and_true,
      and_false, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0), CharP.cast_eq_zero, neg_zero,
      zero_mul, Complex.cpow_zero]
    ring

private lemma zetaThree_mem_integerRing :
    TauCeti.UnramifiedQuadratic.zetaThree ∈ 𝒪[TauCeti.UnramifiedQuadratic] := by
  change ValuativeRel.valuation TauCeti.UnramifiedQuadratic
    TauCeti.UnramifiedQuadratic.zetaThree ≤ 1
  by_contra hlt
  have h1 : 1 < ValuativeRel.valuation TauCeti.UnramifiedQuadratic
      TauCeti.UnramifiedQuadratic.zetaThree := lt_of_not_ge hlt
  have hpow : ValuativeRel.valuation TauCeti.UnramifiedQuadratic
      TauCeti.UnramifiedQuadratic.zetaThree ^ 3 = 1 := by
    rw [← map_pow, TauCeti.UnramifiedQuadratic.isPrimitiveRoot_zetaThree.pow_eq_one, map_one]
  exact (one_lt_pow₀ h1 (by decide)).ne' hpow

private def unramifiedQuadOmega : 𝒪[TauCeti.UnramifiedQuadratic] :=
  ⟨TauCeti.UnramifiedQuadratic.zetaThree, zetaThree_mem_integerRing⟩

private lemma unramifiedQuadOmega_sq_add :
    unramifiedQuadOmega ^ 2 + unramifiedQuadOmega + 1 = 0 := by
  apply Subtype.ext
  exact TauCeti.UnramifiedQuadratic.zetaThree_sq_add_zetaThree_add_one

private def unramifiedQuadBasis :
    Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[TauCeti.UnramifiedQuadratic] := by
  classical
  let _ : Algebra 𝒪[ℚ_[2]] 𝒪[TauCeti.UnramifiedQuadratic] := inferInstance
  let _ : Algebra 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] := inferInstance
  let _ : Module 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] := Algebra.toModule
  let r : 𝓀[TauCeti.UnramifiedQuadratic] :=
    IsLocalRing.residue 𝒪[TauCeti.UnramifiedQuadratic] unramifiedQuadOmega
  have hr_eq : r ^ 2 + r + 1 = 0 := by
    have h := congrArg (IsLocalRing.residue 𝒪[TauCeti.UnramifiedQuadratic])
      unramifiedQuadOmega_sq_add
    simpa [r] using h
  have hk2_card : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  have hk2_01 : ∀ c : 𝓀[ℚ_[2]], c = 0 ∨ c = 1 := fun c ↦ by
    let _ := Fintype.ofFinite 𝓀[ℚ_[2]]
    have huniv : ({0, 1} : Finset 𝓀[ℚ_[2]]) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_pair zero_ne_one, ← Nat.card_eq_fintype_card, hk2_card])
    have hc := Finset.mem_univ c
    rw [← huniv, Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc
  have hr_notMem : r ∉ Set.range (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic]) := by
    rintro ⟨c, hc⟩
    rcases hk2_01 c with rfl | rfl
    · rw [map_zero] at hc; rw [← hc] at hr_eq; simp at hr_eq
    · rw [map_one] at hc; rw [← hc] at hr_eq
      have _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 :=
        TauCeti.charP_residueField TauCeti.UnramifiedQuadratic 2
      have h3 : ((3 : ℕ) : 𝓀[TauCeti.UnramifiedQuadratic]) = 0 := by linear_combination hr_eq
      rw [CharP.cast_eq_zero_iff 𝓀[TauCeti.UnramifiedQuadratic] 2 3] at h3
      omega
  have hli : LinearIndependent 𝓀[ℚ_[2]] ![1, r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    simp only [Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hr_notMem
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      rw [map_mul, map_neg, map_inv₀]
      have hne' : algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 1) ≠ 0 := by
        simpa using (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic]).injective.ne hne
      calc -(algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 1))⁻¹ *
            algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 0)
          = (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 1))⁻¹ *
              (-(algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 0))) := by ring
        _ = (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 1))⁻¹ *
              (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] (g 1) * r) := by
            congr 1; linear_combination -hg
        _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hne', one_mul]
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (algebraMap 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic]).injective (by simpa using hg)
    fin_cases i <;> assumption
  have hfin_res : Module.finrank 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] = 2 := by
    let _ := Fintype.ofFinite 𝓀[ℚ_[2]]
    let _ := Fintype.ofFinite 𝓀[TauCeti.UnramifiedQuadratic]
    have hcardU : Fintype.card 𝓀[TauCeti.UnramifiedQuadratic] = 4 := by
      have _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 :=
        TauCeti.charP_residueField TauCeti.UnramifiedQuadratic 2
      rw [← Nat.card_eq_fintype_card, TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree,
        ← TauCeti.eq_residueChar_of_charP_residueField TauCeti.UnramifiedQuadratic 2,
        ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree TauCeti.UnramifiedQuadratic 2,
        TauCeti.IsUnramified.inertiaDegree_eq_finrank, TauCeti.UnramifiedQuadratic.finrank_eq_two]
      norm_num
    have hpow := Module.card_eq_pow_finrank (K := 𝓀[ℚ_[2]]) (V := 𝓀[TauCeti.UnramifiedQuadratic])
    rw [hcardU, ← Nat.card_eq_fintype_card, hk2_card] at hpow
    have : 2 ^ 2 = 2 ^ Module.finrank 𝓀[ℚ_[2]] 𝓀[TauCeti.UnramifiedQuadratic] := by
      simpa using hpow
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) this).symm
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin_res])
  exact TauCeti.IsUnramified.basisOfResidueBasis b ![1, unramifiedQuadOmega]
    (fun i ↦ by
      fin_cases i
      · simp [b]
      · simp [b]; rfl)

private lemma unramifiedQuadBasis_zero : unramifiedQuadBasis 0 = 1 := by
  simp [unramifiedQuadBasis, TauCeti.IsUnramified.coe_basisOfResidueBasis]

private lemma unramifiedQuadBasis_one : unramifiedQuadBasis 1 = unramifiedQuadOmega := by
  simp [unramifiedQuadBasis, TauCeti.IsUnramified.coe_basisOfResidueBasis]

private def unramifiedQuadIntEquiv :
    QuadraticAlgebra ℤ_[2] (-1) (-1) ≃+* 𝒪[TauCeti.UnramifiedQuadratic] := by
  have hω : unramifiedQuadOmega * unramifiedQuadOmega =
      (-1 : 𝒪[ℚ_[2]]) • 1 + (-1 : 𝒪[ℚ_[2]]) • unramifiedQuadOmega := by
    simp only [neg_smul, one_smul]
    linear_combination unramifiedQuadOmega_sq_add
  let fAlg : QuadraticAlgebra 𝒪[ℚ_[2]] (-1) (-1) →ₐ[𝒪[ℚ_[2]]]
      𝒪[TauCeti.UnramifiedQuadratic] :=
    QuadraticAlgebra.lift ⟨unramifiedQuadOmega, hω⟩
  have hfAlg_apply : ∀ z : QuadraticAlgebra 𝒪[ℚ_[2]] (-1) (-1),
      fAlg z = z.re • unramifiedQuadBasis 0 + z.im • unramifiedQuadBasis 1 := fun z ↦ by
    conv_lhs => rw [← QuadraticAlgebra.re_smul_add_im_smul z]
    rw [map_add, map_smul, map_smul, map_one]
    have hω_val : fAlg QuadraticAlgebra.omega = unramifiedQuadOmega := by
      simp [fAlg, QuadraticAlgebra.lift]
    rw [hω_val, unramifiedQuadBasis_zero, unramifiedQuadBasis_one]
  let e0 : QuadraticAlgebra 𝒪[ℚ_[2]] (-1) (-1) ≃+* 𝒪[TauCeti.UnramifiedQuadratic] :=
    { toFun := fAlg
      invFun := fun x ↦ ⟨unramifiedQuadBasis.repr x 0, unramifiedQuadBasis.repr x 1⟩
      left_inv := fun z ↦ by
        dsimp only
        rw [hfAlg_apply, map_add, map_smul, map_smul, unramifiedQuadBasis.repr_self,
          unramifiedQuadBasis.repr_self]
        ext <;> simp
      right_inv := fun x ↦ by
        dsimp only
        rw [hfAlg_apply, ← Fin.sum_univ_two (fun i ↦ unramifiedQuadBasis.repr x i •
          unramifiedQuadBasis i), unramifiedQuadBasis.sum_repr]
      map_mul' := fAlg.map_mul
      map_add' := fAlg.map_add }
  let eZ : QuadraticAlgebra ℤ_[2] (-1) (-1) ≃+* QuadraticAlgebra 𝒪[ℚ_[2]] (-1) (-1) :=
    { toFun := fun z ↦ ⟨(Padic.integerRingEquiv 2).symm z.re,
        (Padic.integerRingEquiv 2).symm z.im⟩
      invFun := fun z ↦ ⟨Padic.integerRingEquiv 2 z.re, Padic.integerRingEquiv 2 z.im⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp [map_add, map_mul]
      map_add' := fun x y ↦ by ext <;> simp }
  exact eZ.trans e0

private lemma unramifiedQuadIntEquiv_mem_maximalIdeal_pow_iff (n : ℕ)
    (z : QuadraticAlgebra ℤ_[2] (-1) (-1)) :
    unramifiedQuadIntEquiv z ∈ 𝓂[TauCeti.UnramifiedQuadratic] ^ n ↔
      z.re ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ n} ∧
        z.im ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ n} := by
  have hmax : (𝓂[TauCeti.UnramifiedQuadratic] : Ideal 𝒪[TauCeti.UnramifiedQuadratic]) =
      Ideal.span {(2 : 𝒪[TauCeti.UnramifiedQuadratic])} := by
    rw [← TauCeti.IsUnramified.map_maximalIdeal (K := ℚ_[2]) (L := TauCeti.UnramifiedQuadratic),
      (TauCeti.Padic.irreducible_natCast_self (p := 2)).maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton, map_natCast, Nat.cast_ofNat]
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  have h2n : ((2 : ℕ) : QuadraticAlgebra ℤ_[2] (-1) (-1)) ^ n =
      ⟨((2 : ℕ) : ℤ_[2]) ^ n, 0⟩ := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact QuadraticAlgebra.ext QuadraticAlgebra.re_one QuadraticAlgebra.im_one
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      refine QuadraticAlgebra.ext ?_ ?_
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        dsimp only; ring
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
        dsimp only; ring
  have h2pow : ((2 : 𝒪[TauCeti.UnramifiedQuadratic]) ^ n) =
      unramifiedQuadIntEquiv (((2 : ℕ) : QuadraticAlgebra ℤ_[2] (-1) (-1)) ^ n) := by
    rw [map_pow, map_natCast]; rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z', rfl⟩ := unramifiedQuadIntEquiv.surjective w
    have hz : z = ((2 : ℕ) : QuadraticAlgebra ℤ_[2] (-1) (-1)) ^ n * z' := by
      apply unramifiedQuadIntEquiv.injective
      rw [map_mul, ← h2pow, hw]
    rw [h2n] at hz
    refine ⟨⟨z'.re, ?_⟩, ⟨z'.im, ?_⟩⟩
    · rw [hz, QuadraticAlgebra.re_mul]
      dsimp only; ring
    · rw [hz, QuadraticAlgebra.im_mul]
      dsimp only; ring
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    refine ⟨unramifiedQuadIntEquiv ⟨a', b'⟩, ?_⟩
    rw [h2pow, ← map_mul, h2n]
    congr 1; refine QuadraticAlgebra.ext ?_ ?_
    · rw [QuadraticAlgebra.re_mul]; dsimp only; rw [ha']; ring
    · rw [QuadraticAlgebra.im_mul]; dsimp only; rw [hb']; ring

private def qaToMod2Pow (n : ℕ) :
    QuadraticAlgebra ℤ_[2] (-1) (-1) →+* QuadraticAlgebra (ZMod (2 ^ n)) (-1) (-1) where
  toFun z := ⟨PadicInt.toZModPow n z.re, PadicInt.toZModPow n z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private def unramifiedQuadModPowHom (n : ℕ) :
    TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 →*
      (QuadraticAlgebra (ZMod (2 ^ n)) (-1) (-1))ˣ :=
  (Units.map (qaToMod2Pow n).toMonoidHom).comp
    ((Units.map unramifiedQuadIntEquiv.symm.toMonoidHom).comp
      (TauCeti.unitFiltrationToIntegerUnits 0))

private lemma unramifiedQuadModPowHom_ker {n : ℕ} (hn : 1 ≤ n) :
    (unramifiedQuadModPowHom n).ker =
      (TauCeti.unitFiltration TauCeti.UnramifiedQuadratic n).subgroupOf _ := by
  let U := TauCeti.UnramifiedQuadratic
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  ext u
  have hsub : Units.map (Subring.subtype 𝒪[U]).toMonoidHom
      (TauCeti.unitFiltrationToIntegerUnits 0 u) = (u : Uˣ) :=
    TauCeti.unitsMap_subtype_unitFiltrationToIntegerUnits 0 u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Units.ext_iff]
  let z := unramifiedQuadIntEquiv.symm (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[U])
  change qaToMod2Pow (m + 1) z = 1 ↔ (u : Uˣ) ∈ TauCeti.unitFiltration U (m + 1)
  rw [← hsub, TauCeti.mem_unitFiltration_succ_congr]
  have hzeq : (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[U]) - 1 =
      unramifiedQuadIntEquiv (z - 1) := by
    rw [map_sub, map_one, unramifiedQuadIntEquiv.apply_symm_apply]
  rw [hzeq, unramifiedQuadIntEquiv_mem_maximalIdeal_pow_iff, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, RingHom.mem_ker]
  simp only [QuadraticAlgebra.ext_iff, qaToMod2Pow, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub, map_sub, map_one, map_zero, sub_eq_zero]

private def unramifiedQuadMod8Hom :
    TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 →*
      Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4) :=
  qa8UnitsEquiv.toMonoidHom.comp (unramifiedQuadModPowHom 3)

private lemma unramifiedQuadMod8Hom_ker :
    unramifiedQuadMod8Hom.ker =
      (TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 3).subgroupOf _ := by
  ext u
  rw [unramifiedQuadMod8Hom, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_eq_one_iff _ qa8UnitsEquiv.injective, ← MonoidHom.mem_ker,
    unramifiedQuadModPowHom_ker (n := 3) (by decide)]

private lemma isUnit_of_sub_one_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x - 1 ∈ IsLocalRing.maximalIdeal R) : IsUnit x :=
  IsLocalRing.notMem_maximalIdeal.mp fun hxm ↦
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using (IsLocalRing.maximalIdeal R).sub_mem hxm hx) isUnit_one)

private def uU_2b : TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 :=
  TauCeti.unitFiltrationZeroEquivIntegerUnits.symm
    (isUnit_of_sub_one_mem_maximalIdeal (Ideal.pow_le_self (by decide : 2 ≠ 0) (by
      rw [← map_one unramifiedQuadIntEquiv, ← map_sub]
      exact (unramifiedQuadIntEquiv_mem_maximalIdeal_pow_iff 2
        ((⟨1, 4⟩ : QuadraticAlgebra ℤ_[2] (-1) (-1)) - 1)).mpr
        ⟨by simp [QuadraticAlgebra.re_one], Ideal.mem_span_singleton.mpr
          ⟨1, by simp [QuadraticAlgebra.im_one]; norm_num⟩⟩))).unit

private def uU_4 : TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 :=
  TauCeti.unitFiltrationZeroEquivIntegerUnits.symm
    (isUnit_of_sub_one_mem_maximalIdeal (by
      rw [← pow_one 𝓂[TauCeti.UnramifiedQuadratic], ← map_one unramifiedQuadIntEquiv, ← map_sub]
      exact (unramifiedQuadIntEquiv_mem_maximalIdeal_pow_iff 1
        ((⟨1, 2⟩ : QuadraticAlgebra ℤ_[2] (-1) (-1)) - 1)).mpr
        ⟨by simp [QuadraticAlgebra.re_one], Ideal.mem_span_singleton.mpr
          ⟨1, by simp [QuadraticAlgebra.im_one]⟩⟩)).unit

private lemma unitFiltrationToIntegerUnits_symm_coe {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] (u : 𝒪[A]ˣ) :
    (TauCeti.unitFiltrationToIntegerUnits 0
      ((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm u) : 𝒪[A]) = (u : 𝒪[A]) := by
  apply Subtype.coe_injective
  change (((TauCeti.unitFiltrationToIntegerUnits 0
    ((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).symm u) : 𝒪[A]ˣ) : 𝒪[A]) : A) =
    ((u : 𝒪[A]) : A)
  rw [TauCeti.coe_unitFiltrationToIntegerUnits,
    TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm]

private lemma unramifiedQuadMod8Hom_negOne :
    unramifiedQuadMod8Hom (negOneLocalUnit TauCeti.UnramifiedQuadratic) =
      Multiplicative.ofAdd (0, 1, 0, 0) := by
  have h8 : unramifiedQuadModPowHom 3 (negOneLocalUnit TauCeti.UnramifiedQuadratic) = qa8_u2a := by
    apply Units.ext
    rw [qa8_u2a_eq, Units.val_neg, Units.val_one]
    change qaToMod2Pow 3 (unramifiedQuadIntEquiv.symm
      (TauCeti.unitFiltrationToIntegerUnits 0 (negOneLocalUnit TauCeti.UnramifiedQuadratic) :
        𝒪[TauCeti.UnramifiedQuadratic])) = -1
    rw [unitFiltrationZeroToIntegerUnits_negOne, Units.val_neg, Units.val_one, map_neg, map_one,
      map_neg, map_one]
  rw [unramifiedQuadMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h8]
  apply qa8UnitsEquiv.symm.injective
  rw [qa8UnitsEquiv.symm_apply_apply, qa8UnitsEquiv_symm_eq, qa8MulHom_one_zero_zero]

private lemma unramifiedQuadMod8Hom_uU_2b :
    unramifiedQuadMod8Hom uU_2b = Multiplicative.ofAdd (0, 0, 1, 0) := by
  have h8 : unramifiedQuadModPowHom 3 uU_2b = qa8_u2b := by
    apply Units.ext
    change qaToMod2Pow 3 (unramifiedQuadIntEquiv.symm
      (TauCeti.unitFiltrationToIntegerUnits 0 uU_2b : 𝒪[TauCeti.UnramifiedQuadratic])) =
      (qa8_u2b : QuadraticAlgebra (ZMod 8) (-1) (-1))
    rw [uU_2b, unitFiltrationToIntegerUnits_symm_coe (A := TauCeti.UnramifiedQuadratic)]
    change qaToMod2Pow 3 (unramifiedQuadIntEquiv.symm (unramifiedQuadIntEquiv ⟨1, 4⟩)) = _
    rw [unramifiedQuadIntEquiv.symm_apply_apply, qa8_u2b_val]
    ext
    · simp [qaToMod2Pow]
    · simp only [qaToMod2Pow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [show (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) from rfl, map_natCast]; decide
  rw [unramifiedQuadMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h8]
  apply qa8UnitsEquiv.symm.injective
  rw [qa8UnitsEquiv.symm_apply_apply, qa8UnitsEquiv_symm_eq, qa8MulHom_zero_one_zero]

private lemma unramifiedQuadMod8Hom_uU_4 :
    unramifiedQuadMod8Hom uU_4 = Multiplicative.ofAdd (0, 0, 0, 1) := by
  have h8 : unramifiedQuadModPowHom 3 uU_4 = qa8_u4 := by
    apply Units.ext
    change qaToMod2Pow 3 (unramifiedQuadIntEquiv.symm
      (TauCeti.unitFiltrationToIntegerUnits 0 uU_4 : 𝒪[TauCeti.UnramifiedQuadratic])) =
      (qa8_u4 : QuadraticAlgebra (ZMod 8) (-1) (-1))
    rw [uU_4, unitFiltrationToIntegerUnits_symm_coe (A := TauCeti.UnramifiedQuadratic)]
    change qaToMod2Pow 3 (unramifiedQuadIntEquiv.symm (unramifiedQuadIntEquiv ⟨1, 2⟩)) = _
    rw [unramifiedQuadIntEquiv.symm_apply_apply, qa8_u4_val]
    ext
    · simp [qaToMod2Pow]
    · simp only [qaToMod2Pow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, map_natCast]; decide
  rw [unramifiedQuadMod8Hom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h8]
  apply qa8UnitsEquiv.symm.injective
  rw [qa8UnitsEquiv.symm_apply_apply, qa8UnitsEquiv_symm_eq, qa8MulHom_zero_zero_one]

private lemma uU_2b_mem_two :
    (uU_2b : TauCeti.UnramifiedQuadraticˣ) ∈
      TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 2 := by
  have hker : uU_2b ∈ (unramifiedQuadModPowHom 2).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change qaToMod2Pow 2 (unramifiedQuadIntEquiv.symm
      (TauCeti.unitFiltrationToIntegerUnits 0 uU_2b : 𝒪[TauCeti.UnramifiedQuadratic])) = 1
    rw [uU_2b, unitFiltrationToIntegerUnits_symm_coe (A := TauCeti.UnramifiedQuadratic)]
    change qaToMod2Pow 2 (unramifiedQuadIntEquiv.symm (unramifiedQuadIntEquiv ⟨1, 4⟩)) = 1
    rw [unramifiedQuadIntEquiv.symm_apply_apply]
    ext
    · simp [qaToMod2Pow, QuadraticAlgebra.re_one]
    · simp only [qaToMod2Pow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_one]
      rw [show (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) from rfl, map_natCast]; decide
  rw [unramifiedQuadModPowHom_ker (n := 2) (by decide)] at hker
  exact hker

private def qaCast48 :
    QuadraticAlgebra (ZMod 8) (-1) (-1) →+* QuadraticAlgebra (ZMod 4) (-1) (-1) where
  toFun z := ⟨ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) z.re,
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp [map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private lemma unramifiedQuadMod8Hom_of_mem_two
    {u : TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0}
    (hu : (u : TauCeti.UnramifiedQuadraticˣ) ∈
      TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 2) :
    let p := (unramifiedQuadMod8Hom u).toAdd
    p.1 = 0 ∧ p.2.1 = 0 ∧ (p.2.2.2 = 0 ∨ p.2.2.2 = 2) := by
  have h2 : unramifiedQuadModPowHom 2 u = 1 := by
    rw [← MonoidHom.mem_ker, unramifiedQuadModPowHom_ker (n := 2) (by decide)]; exact hu
  have hcompat : qaCast48 (unramifiedQuadModPowHom 3 u).1 = 1 := by
    have h2v : (unramifiedQuadModPowHom 2 u).1 = 1 := congrArg Units.val h2
    rw [← h2v]
    let z := unramifiedQuadIntEquiv.symm (TauCeti.unitFiltrationToIntegerUnits 0 u : _)
    change qaCast48 (qaToMod2Pow 3 z) = qaToMod2Pow 2 z
    ext
    · exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow 2 3 (by decide)))
        z.re
    · exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow 2 3 (by decide)))
        z.im
  obtain ⟨p, hp⟩ := Multiplicative.ofAdd.surjective (unramifiedQuadMod8Hom u)
  have hp8 : unramifiedQuadModPowHom 3 u = qa8MulHom (Multiplicative.ofAdd p) := by
    apply qa8UnitsEquiv.injective
    calc qa8UnitsEquiv (unramifiedQuadModPowHom 3 u)
        = unramifiedQuadMod8Hom u := rfl
      _ = Multiplicative.ofAdd p := hp.symm
      _ = qa8UnitsEquiv (qa8MulHom (Multiplicative.ofAdd p)) := by
          rw [← qa8UnitsEquiv_symm_eq, qa8UnitsEquiv.apply_symm_apply]
  rw [hp8] at hcompat
  have hre : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
      (qa8MulHom (Multiplicative.ofAdd p) : QuadraticAlgebra (ZMod 8) (-1) (-1)).re = 1 := by
    simpa [qaCast48, QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re hcompat
  have him : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
      (qa8MulHom (Multiplicative.ofAdd p) : QuadraticAlgebra (ZMod 8) (-1) (-1)).im = 0 := by
    simpa [qaCast48, QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im hcompat
  rw [← hp]
  exact qa8MulHom_cast_four_eq_one p hre him

private def prodThreeTwoTwoFourChar (β γ δ : ZMod 2) :
    Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun p ↦ β * p.2.1 + γ * p.2.2.1 +
        δ * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.2.2.2
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add]; ring }

private def unramifiedQuadCharEquiv :
    (TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 →* Multiplicative (ZMod 2)) ≃
      ZMod 2 × ZMod 2 × ZMod 2 where
  toFun χ := (Multiplicative.toAdd (χ (negOneLocalUnit TauCeti.UnramifiedQuadratic)),
    Multiplicative.toAdd (χ uU_2b), Multiplicative.toAdd (χ uU_4))
  invFun p := (prodThreeTwoTwoFourChar p.1 p.2.1 p.2.2).comp unramifiedQuadMod8Hom
  left_inv χ := by
    ext u
    have he : TauCeti.natCastValuation TauCeti.UnramifiedQuadratic 2 two_ne_zero = 1 := by
      rw [TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[2])
        (L := TauCeti.UnramifiedQuadratic) 2 two_ne_zero,
        TauCeti.IsUnramified.ramificationIndex_eq_one, Padic.natCastValuation_self, one_mul]
    have hker3 : ∀ w : TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0,
        unramifiedQuadMod8Hom w = 1 → χ w = 1 := fun w hw ↦ by
      rw [← MonoidHom.mem_ker, unramifiedQuadMod8Hom_ker] at hw
      exact unitFiltration_three_le_ker_of_e_one two_ne_zero he χ hw
    obtain ⟨⟨a, b, c, d⟩, hab⟩ := Multiplicative.ofAdd.surjective (unramifiedQuadMod8Hom u)
    let g := (negOneLocalUnit TauCeti.UnramifiedQuadratic) ^ b.val * uU_2b ^ c.val * uU_4 ^ d.val
    have hg_eq : unramifiedQuadMod8Hom g = Multiplicative.ofAdd ((0 : ZMod 3), b, c, d) := by
      have hb1 : Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 4)) ^
          b.val = Multiplicative.ofAdd ((0 : ZMod 3), b, (0 : ZMod 2), (0 : ZMod 4)) := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow]; ext <;> simp [nsmul_eq_mul]
      have hc1 : Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 4)) ^
          c.val = Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), c, (0 : ZMod 4)) := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow]; ext <;> simp [nsmul_eq_mul]
      have hd1 : Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 4)) ^
          d.val = Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), (0 : ZMod 2), d) := by
        apply Multiplicative.toAdd.injective; rw [toAdd_pow]; ext <;> simp [nsmul_eq_mul]
      calc unramifiedQuadMod8Hom g
          = unramifiedQuadMod8Hom (negOneLocalUnit TauCeti.UnramifiedQuadratic) ^ b.val *
              unramifiedQuadMod8Hom uU_2b ^ c.val * unramifiedQuadMod8Hom uU_4 ^ d.val := by
            simp [g]
        _ = Multiplicative.ofAdd ((0 : ZMod 3), b, (0 : ZMod 2), (0 : ZMod 4)) *
              Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), c, (0 : ZMod 4)) *
              Multiplicative.ofAdd ((0 : ZMod 3), (0 : ZMod 2), (0 : ZMod 2), d) := by
            rw [unramifiedQuadMod8Hom_negOne, unramifiedQuadMod8Hom_uU_2b,
              unramifiedQuadMod8Hom_uU_4, hb1, hc1, hd1]
        _ = Multiplicative.ofAdd ((0 : ZMod 3), b, c, d) := by
            apply Multiplicative.toAdd.injective; rw [toAdd_mul, toAdd_mul]; ext <;> simp
    have hpow3 : unramifiedQuadMod8Hom ((u * g⁻¹) ^ 3) = 1 := by
      rw [map_pow, map_mul, map_inv, ← hab, hg_eq]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_mul, toAdd_inv, toAdd_one, toAdd_ofAdd, toAdd_ofAdd,
        show (a, b, c, d) + -(0, b, c, d) = (a, (0 : ZMod 2), (0 : ZMod 2), (0 : ZMod 4)) by
          ext <;> dsimp <;> abel]
      ext
      · change (3 : ℕ) • a = 0; fin_cases a <;> decide
      · simp
      · simp
      · simp
    have hc3 : (χ (u * g⁻¹)) ^ 3 = 1 := by rw [← map_pow]; exact hker3 _ hpow3
    have hc2 : (χ (u * g⁻¹)) ^ 2 = 1 := mul_zmod_two_sq_eq_one _
    have hu_g : χ u = χ g := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      calc χ (u * g⁻¹) = (χ (u * g⁻¹)) ^ 3 * ((χ (u * g⁻¹)) ^ 2)⁻¹ := by group
        _ = 1 := by rw [hc3, hc2, inv_one, mul_one]
    have hd_cast : ((d.val : ℕ) : ZMod 2) = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d := by
      conv_rhs => rw [← ZMod.natCast_zmod_val d]
      rw [map_natCast]
    rw [hu_g]
    change (prodThreeTwoTwoFourChar
        (Multiplicative.toAdd (χ (negOneLocalUnit TauCeti.UnramifiedQuadratic)))
        (Multiplicative.toAdd (χ uU_2b)) (Multiplicative.toAdd (χ uU_4)))
        (unramifiedQuadMod8Hom u) = χ g
    rw [← hab]
    apply Multiplicative.toAdd.injective
    simp only [g, map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul,
      prodThreeTwoTwoFourChar, AddMonoidHom.coe_toMultiplicative, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Function.comp_apply, toAdd_ofAdd, ZMod.natCast_zmod_val, hd_cast]
    ring
  right_inv p := by
    ext <;> simp [prodThreeTwoTwoFourChar, unramifiedQuadMod8Hom_negOne,
      unramifiedQuadMod8Hom_uU_2b, unramifiedQuadMod8Hom_uU_4]

private lemma unramifiedQuadCharEquiv_conductor_isEven
    (χ : TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 →* Multiplicative (ZMod 2)) :
    (localArtinConductor χ =
      if unramifiedQuadCharEquiv χ = (0, 0, 0) then 0
      else if (unramifiedQuadCharEquiv χ).2.1 = 0 then 2 else 3) ∧
    (IsEvenLocalChar χ ↔ (unramifiedQuadCharEquiv χ).1 = 0) := by
  have he : TauCeti.natCastValuation TauCeti.UnramifiedQuadratic 2 two_ne_zero = 1 := by
    rw [TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[2])
      (L := TauCeti.UnramifiedQuadratic) 2 two_ne_zero,
      TauCeti.IsUnramified.ramificationIndex_eq_one, Padic.natCastValuation_self, one_mul]
  have hk4 : Nat.card 𝓀[TauCeti.UnramifiedQuadratic] = 4 := by
    have _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 := TauCeti.charP_residueField _ 2
    rw [TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree,
      ← TauCeti.eq_residueChar_of_charP_residueField TauCeti.UnramifiedQuadratic 2,
      ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree TauCeti.UnramifiedQuadratic 2,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, TauCeti.UnramifiedQuadratic.finrank_eq_two]
    norm_num
  have hle3 := localArtinConductor_le_three_of_e_one two_ne_zero he χ
  have hle1 : localArtinConductor χ ≤ 1 ↔ χ = 1 :=
    localArtinConductor_le_one_iff_eq_one_of_card_eq_four hk4 χ
  have hχ1 : χ = 1 ↔ unramifiedQuadCharEquiv χ = (0, 0, 0) := by
    rw [← unramifiedQuadCharEquiv.apply_eq_iff_eq]; simp [unramifiedQuadCharEquiv]
  have hle2 : localArtinConductor χ ≤ 2 ↔ (unramifiedQuadCharEquiv χ).2.1 = 0 := by
    rw [localArtinConductor_le_iff_zmod χ 2]
    constructor
    · intro h
      have h2b := h _ uU_2b_mem_two
      simpa [unramifiedQuadCharEquiv] using congrArg Multiplicative.toAdd h2b
    · intro hγ u hu
      have hχ_eq : χ = unramifiedQuadCharEquiv.symm (unramifiedQuadCharEquiv χ) :=
        (unramifiedQuadCharEquiv.symm_apply_apply χ).symm
      rw [hχ_eq]
      change prodThreeTwoTwoFourChar (unramifiedQuadCharEquiv χ).1
        (unramifiedQuadCharEquiv χ).2.1 (unramifiedQuadCharEquiv χ).2.2
        (unramifiedQuadMod8Hom ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 2) hu⟩) = 1
      have hm := unramifiedQuadMod8Hom_of_mem_two
        (u := ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 2) hu⟩) hu
      dsimp only at hm
      obtain ⟨_, hb0, hd02⟩ := hm
      have hdcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
          (unramifiedQuadMod8Hom
            ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le 2) hu⟩).toAdd.2.2.2 = 0 := by
        rcases hd02 with h02 | h02 <;> rw [h02] <;> decide
      apply Multiplicative.toAdd.injective
      simp only [prodThreeTwoTwoFourChar, AddMonoidHom.coe_toMultiplicative,
        Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        hb0, hγ, hdcast, mul_zero, zero_mul, add_zero, toAdd_ofAdd, toAdd_one]
  refine ⟨?_, ?_⟩
  · by_cases h0 : unramifiedQuadCharEquiv χ = (0, 0, 0)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), hχ1.mpr h0, localArtinConductor_one]
    · rw [ite_eq_right_iff.mpr (fun he0 ↦ absurd he0 h0)]
      have hgt1 : 1 < localArtinConductor χ := by
        by_contra hle; exact h0 (hχ1.mp (hle1.mp (by omega)))
      by_cases hγ : (unramifiedQuadCharEquiv χ).2.1 = 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hγ hn)]; have := hle2.mpr hγ; omega
      · rw [ite_eq_right_iff.mpr (fun he0 ↦ absurd he0 hγ)]
        have : ¬ localArtinConductor χ ≤ 2 := fun h ↦ hγ (hle2.mp h); omega
  · rw [isEvenLocalChar_iff]
    change χ (negOneLocalUnit TauCeti.UnramifiedQuadratic) = 1 ↔
      Multiplicative.toAdd (χ (negOneLocalUnit TauCeti.UnramifiedQuadratic)) = 0
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩

private def inertTwoCharEquiv {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2) :
    (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) ≃
      ZMod 2 × ZMod 2 × ZMod 2 :=
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ : ValuativeExtension ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toValuativeExtension
  have _ : Algebra.IsAlgebraic ℚ_[2] TauCeti.UnramifiedQuadratic := isAlgebraic_unramifiedQuadratic
  let eA := (nonempty_adicCompletion_algEquiv_unramifiedQuadratic_of_inert he hf).some
  (charEquivOfAlgEquiv eA).trans unramifiedQuadCharEquiv

private lemma inertTwoCharEquiv_spec {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    let p := inertTwoCharEquiv hv he hf χ
    (localArtinConductor χ = if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) ∧
      (IsEvenLocalChar χ ↔ p.1 = 0) := by
  have _ := isAlgebraic_unramifiedQuadratic
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ := (finitePadicExtensionAdicCompletion (p := 2) v).toValuativeExtension
  let eA := (nonempty_adicCompletion_algEquiv_unramifiedQuadratic_of_inert he hf).some
  exact ⟨(charEquivOfAlgEquiv_symm_conductor eA χ).symm ▸
      (unramifiedQuadCharEquiv_conductor_isEven (charEquivOfAlgEquiv eA χ)).1,
    (charEquivOfAlgEquiv_symm_isEven eA χ).symm.trans
      (unramifiedQuadCharEquiv_conductor_isEven (charEquivOfAlgEquiv eA χ)).2⟩

private lemma inertTwoCharEquiv_conductor {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    let p := inertTwoCharEquiv hv he hf χ
    localArtinConductor χ = if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3 :=
  (inertTwoCharEquiv_spec hv he hf χ).1

private lemma inertTwoCharEquiv_isEven {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2)
    (χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    IsEvenLocalChar χ ↔ (inertTwoCharEquiv hv he hf χ).1 = 0 :=
  (inertTwoCharEquiv_spec hv he hf χ).2

/-- **Section 6, Lemma `\label{conductor}` (inert case)** and **Section 7 parity counts**:
At an inert prime `v` over `2` (`e = 1`, `f = 2`), there are `8` quadratic characters on `U_v`:
`1` trivial (conductor `0`, even), `3` of conductor `2` (`1` even, `2` odd), and `4` of
conductor `3` (`2` even, `2` odd). -/
theorem inertTwo_conductor_counts {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2) :
    Nat.card (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) = 8 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 0} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2} = 3 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3} = 4 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2 ∧ IsEvenLocalChar χ} = 1 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 2 ∧ ¬ IsEvenLocalChar χ} = 2 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3 ∧ IsEvenLocalChar χ} = 2 ∧
      Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = 3 ∧ ¬ IsEvenLocalChar χ} = 2 := by
  let E := inertTwoCharEquiv hv he hf
  have hcond := inertTwoCharEquiv_conductor hv he hf
  have hev := inertTwoCharEquiv_isEven hv he hf
  have hsub {P : (TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) → Prop}
      {Q : ZMod 2 × ZMod 2 × ZMod 2 → Prop} [DecidablePred Q] (hPQ : ∀ χ, P χ ↔ Q (E χ)) (k : ℕ)
      (hk : Fintype.card {p : ZMod 2 × ZMod 2 × ZMod 2 // Q p} = k) :
      Nat.card {χ // P χ} = k := by
    rw [Nat.card_congr (Equiv.subtypeEquiv E fun χ ↦ hPQ χ), Nat.card_eq_fintype_card]; exact hk
  refine ⟨by rw [Nat.card_congr E, Nat.card_prod, Nat.card_prod, Nat.card_zmod],
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 0)
      (fun χ ↦ by rw [hcond χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 2)
      (fun χ ↦ by rw [hcond χ]) 3 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 3)
      (fun χ ↦ by rw [hcond χ]) 4 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 2 ∧ p.1 = 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 1 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 2 ∧ p.1 ≠ 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 2 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 3 ∧ p.1 = 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 2 (by decide),
    hsub (Q := fun p ↦ (if p = (0, 0, 0) then 0 else if p.2.1 = 0 then 2 else 3) = 3 ∧ p.1 ≠ 0)
      (fun χ ↦ by rw [hcond χ, hev χ]) 2 (by decide)⟩

/-- Local Euler factor `g_v(s) = 1 + 3 N(v)^{-2s} + 4 N(v)^{-3s}` at an inert prime `v` over `2`. -/
theorem localFactor_inert_two {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2) (s : ℂ) :
    localFactor v s =
      1 + 3 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) +
        4 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-3 * s) := by
  classical
  let E := inertTwoCharEquiv hv he hf
  let _ := Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) E.symm
  rw [localFactor_def, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv E _
    (fun p ↦ (Ideal.absNorm v.asIdeal : ℂ) ^
      (-(if p = (0, 0, 0) then (0 : ℕ) else if p.2.1 = 0 then 2 else 3 : ℂ) * s))
    fun χ ↦ ?_).trans ?_
  · rw [inertTwoCharEquiv_conductor hv he hf χ]; split_ifs <;> simp
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [Prod.mk.injEq, and_true, and_false, ↓reduceIte,
      (by decide : (1 : ZMod 2) ≠ 0), CharP.cast_eq_zero, neg_zero, zero_mul,
      Complex.cpow_zero]
    ring

/-- Signed local Euler factor `g_-(s)_v = 1 - N(v)^{-2s}` at an inert prime `v` over `2`. -/
theorem oddLocalFactor_inert_two {K : Type*} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2) (s : ℂ) :
    oddLocalFactor v s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) := by
  classical
  let E := inertTwoCharEquiv hv he hf
  let _ := Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) E.symm
  rw [oddLocalFactor_def, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv E _
    (fun p ↦ (if p.1 = 0 then (1 : ℂ) else -1) *
      (Ideal.absNorm v.asIdeal : ℂ) ^
        (-(if p = (0, 0, 0) then (0 : ℕ) else if p.2.1 = 0 then 2 else 3 : ℂ) * s))
    fun χ ↦ ?_).trans ?_
  · rw [inertTwoCharEquiv_conductor hv he hf χ,
      localCharParitySign_eq_ite (p := (E χ).1 = 0) (inertTwoCharEquiv_isEven hv he hf χ)]
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [Prod.mk.injEq, and_true, and_false, ↓reduceIte,
      (by decide : (1 : ZMod 2) ≠ 0), CharP.cast_eq_zero, neg_zero, zero_mul,
      Complex.cpow_zero]
    ring

/-- **Source erratum counterexample (`thesis.tex`, line 361)**:
`thesis.tex` (Lemma `\label{conductor}`) writes that when `2` is inert, there are `7` nontrivial
characters, *"3 of them with local conductor 3 and 4 with local conductor 3"*. On the imaginary
quadratic field `K = ℚ(√(-11))` (class number `1`, discriminant `-11`, `2` inert), `3` nontrivial
characters have conductor `2` and `4` have conductor `3`, refuting `7` of conductor `3`. -/
theorem inertTwo_conductor_erratum_counterexample :
    let K := QuadraticAlgebra ℚ ((-(11 : ℕ) : ℤ) : ℚ) 0
    Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧ NumberField.classNumber K = 1 ∧
      NumberField.discr K = -11 ∧ 2 ∉ NumberField.ramifiedPrimes K ∧
      ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1 ∧
      ∃ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal ∧
        Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
          χ ≠ 1 ∧ localArtinConductor χ = 2} = 3 ∧
        Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
          χ ≠ 1 ∧ localArtinConductor χ = 3} = 4 ∧
        Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
          χ ≠ 1 ∧ localArtinConductor χ = 3} ≠ 7 := by
  intro K
  let θ : 𝓞 K := NumberField.integralSqrt
    (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -(11 : ℕ)))
  have hmin : minpoly ℤ θ = X ^ 2 - C (-(11 : ℕ) : ℤ) :=
    QuadraticAlgebra.minpoly_integralSqrt_omega
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := QuadraticAlgebra.adjoin_integralSqrt_omega
  have hsf : Squarefree ((-(11 : ℕ) : ℤ)) :=
    Int.squarefree_natAbs.mp (by decide : Nat.Prime 11).squarefree
  have hK : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have htc : IsTotallyComplex K :=
    NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin (by decide)
  have hdisc : NumberField.discr K = -11 :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf (by decide)
  have h2_not_ram : 2 ∉ NumberField.ramifiedPrimes K := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hdisc]; decide
  have h2_inert : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1 :=
    (NumberField.ncard_primesOver_two_eq_one_iff_of_mod_four_eq_one hmin hgen
      (by decide)).mpr (by decide)
  have hnr : InfinitePlace.nrComplexPlaces K = 1 :=
    QuadraticAlgebra.nrComplexPlaces_eq_one (by norm_num)
  have hM : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 3 := by
    rw [hnr, hK, hdisc]
    norm_num
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt : Real.sqrt 11 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    calc 4 / Real.pi * ((1 / 2 : ℝ) * Real.sqrt 11)
        = 2 * Real.sqrt 11 / Real.pi := by ring
      _ < 2 * 4 / 3 := by gcongr
      _ < 3 := by norm_num
  open NumberField.RingOfIntegers in
  have hpid : IsPrincipalIdealRing (𝓞 K) := by
    refine isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
      fun p hp_mem hp P hP hp_le ↦ ?_
    have hfl : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
        ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
          (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
          Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ ≤ 2 := by
      have hfl3 : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
            (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
            Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ < 3 :=
        (Nat.floor_lt (by positivity)).mpr hM
      omega
    have hp_eq2 : p = 2 := by
      rw [Finset.mem_Icc] at hp_mem
      have := hp.two_le; omega
    subst hp_eq2
    obtain ⟨v, hv_eq, hv_mem⟩ := heightOneOfMemPrimesOver Nat.prime_two hP
    have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
      liesOver_span_natCast_of_mem Nat.prime_two hv_mem
    have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
      rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at h2_not_ram
      exact h2_not_ram Nat.prime_two
    have := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
    have : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunramIn v.asIdeal v.isPrime hv_lies
    have he : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal
    have hf : v.asIdeal.inertiaDeg ℤ = 2 := by
      have hmul := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK Nat.prime_two h2_inert (v := v)
      rwa [he, one_mul] at hmul
    rw [hv_eq] at hf
    rw [hf] at hp_le
    omega
  have hclass : NumberField.classNumber K = 1 := NumberField.classNumber_eq_one_iff.mpr hpid
  obtain ⟨v, hv_mem, hv_uniq⟩ :=
    existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one Nat.prime_two h2_inert
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv_mem
  have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
    rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at h2_not_ram
    exact h2_not_ram Nat.prime_two
  have := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunramIn v.asIdeal v.isPrime hv_lies
  have he : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal
  have hf : v.asIdeal.inertiaDeg ℤ = 2 := by
    have hmul := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK Nat.prime_two h2_inert (v := v)
    rwa [he, one_mul] at hmul
  have hcounts := inertTwo_conductor_counts hv_mem he hf
  have hc2 : Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →*
      Multiplicative (ZMod 2) // χ ≠ 1 ∧ localArtinConductor χ = 2} = 3 := by
    rw [← hcounts.2.2.1]
    refine Nat.card_congr ⟨fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ.2⟩,
      fun ⟨χ, hχ⟩ ↦ ⟨χ, ⟨fun h1 ↦ by subst h1; simp [localArtinConductor_one] at hχ, hχ⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc3 : Nat.card {χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →*
      Multiplicative (ZMod 2) // χ ≠ 1 ∧ localArtinConductor χ = 3} = 4 := by
    rw [← hcounts.2.2.2.1]
    refine Nat.card_congr ⟨fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ.2⟩,
      fun ⟨χ, hχ⟩ ↦ ⟨χ, ⟨fun h1 ↦ by subst h1; simp [localArtinConductor_one] at hχ, hχ⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨hK, htc, hclass, hdisc, h2_not_ram, h2_inert, v, hv_mem, hc2, hc3, by omega⟩

end DyadicConductors

end Papers.arxiv_2109_09848
