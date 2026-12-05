module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

import PaperLib.AlgebraicGeometry.Geometrically.Irreducible
import PaperLib.RingTheory.RootsOfUnity.KummerElimination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Unramified.Field
import TauCeti.FieldTheory.PurelyInseparable.BaseChange
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Idempotent

/-!
# Unit Power-Class Quotients and Tensor-Product Locality of Finite Local Algebras

This module formalizes the commutative-algebraic and field-theoretic foundations for centers of
multilinear maps over a field `k` inside `namespace Papers.arxiv_2110_07915`:

1. **Unit `d`-th power-class quotients of finite local `k`-algebras**: when `0 < d` and
   `ringChar k = 0` or `(ringChar k).Coprime d`, every principal unit `u ∈ 1 + 𝔪_A` of a
   finite-dimensional commutative local `k`-algebra `A` is a `d`-th power in `Aˣ`, and the residue
   map induces a canonical multiplicative isomorphism
   `Aˣ ⧸ (Aˣ)^d ≃* Kˣ ⧸ (Kˣ)^d` where `K = IsLocalRing.ResidueField A`.
2. **Unit `d`-th power-class quotients of purely inseparable field extensions**: when `K / k` is
   purely inseparable, `0 < d`, and `ringChar k = 0` or `(ringChar k).Coprime d`, scalar extension
   induces an isomorphism `Kˣ ⧸ (Kˣ)^d ≃* kˣ ⧸ (kˣ)^d`. Combining this with residue lifting yields
   `Aˣ ⧸ (Aˣ)^d ≃* kˣ ⧸ (kˣ)^d` and the unit factorization `u = a · b^d` (`a ∈ kˣ`, `b ∈ Aˣ`) for
   finite local `k`-algebras with purely inseparable residue field.
3. **Unit root extraction in finite-dimensional real local algebras**: over `ℝ`, the residue field
   of a finite-dimensional commutative local algebra is isomorphic as an `ℝ`-algebra to `ℝ` or `ℂ`
   (hence has `ℝ`-dimension `1` or `2`), every unit is an odd `d`-th power, and for positive even
   `d` every unit `u` satisfies `b ^ d = u` or `b ^ d = -u` for some `b ∈ Aˣ`.
4. **Universal field-base-change locality criterion**: a finite field extension `K / k` is purely
   inseparable if and only if `k' ⊗[k] K` is a local ring for every field extension `k' / k`, and a
   finite-dimensional commutative `k`-algebra `A` remains local after every field extension `k' / k`
   if and only if `A` is local and `IsLocalRing.ResidueField A` is purely inseparable over `k`.

## Main declarations

* `exists_pow_eq_of_sub_one_mem_maximalIdeal`,
  `unitsPowerClassQuotientEquivResidueField`,
  `unitsPowerClassQuotientEquivResidueField_toMonoidHom`,
  `unitsPowerClassQuotientEquivResidueField_apply`,
  `unitsPowerClassQuotientEquivResidueField_powerClassHom`
* `unitsPowerClassQuotientEquiv`,
  `unitsPowerClassQuotientEquiv_symm_toMonoidHom`,
  `unitsPowerClassQuotientEquiv_symm_apply`,
  `unitsPowerClassQuotientEquiv_symm_powerClassHom`,
  `unitsPowerClassQuotientEquiv_powerClassMap`,
  `powerClassMap_unitsPowerClassQuotientEquiv`,
  `unitsPowerClassQuotientEquiv_mk_map`,
  `unitsPowerClassQuotientEquiv_powerClassHom_map`
* `residueFieldUnitsPowerClassQuotientEquiv`,
  `residueFieldUnitsPowerClassQuotientEquiv_def`,
  `residueFieldUnitsPowerClassQuotientEquiv_apply`,
  `residueFieldUnitsPowerClassQuotientEquiv_symm_apply`,
  `unitsPowerClassQuotientEquivBaseField`,
  `unitsPowerClassQuotientEquivBaseField_symm_toMonoidHom`,
  `unitsPowerClassQuotientEquivBaseField_symm_apply`,
  `unitsPowerClassQuotientEquivBaseField_powerClassMap`,
  `powerClassMap_unitsPowerClassQuotientEquivBaseField`,
  `unitsPowerClassQuotientEquivBaseField_mk_map`,
  `exists_eq_units_map_mul_pow`,
  `exists_inv_mul_eq_pow`,
  `exists_algebraMap_inv_mul_eq_pow`
* `finrank_residueField_real_eq_one_or_two`,
  `nonempty_residueField_algEquiv_real_or_complex`,
  `exists_pow_eq_of_odd_real`,
  `exists_pow_eq_or_neg_of_even_real`
* `iff_forall_isLocalRing_tensorProduct`,
  `isLocalRing_tensorProduct_of_forall`,
  `isLocalRing_tensorProduct_of_isPurelyInseparable_residueField`,
  `forall_isLocalRing_tensorProduct_iff`,
  `algebra_isLocalRing_tensorProduct_of_forall`

## Source correspondence

* `main.tex`:
  * `\label{dth}` (lines 292–304) —
    `exists_pow_eq_of_sub_one_mem_maximalIdeal`,
    `unitsPowerClassQuotientEquivResidueField`,
    `unitsPowerClassQuotientEquiv`,
    `residueFieldUnitsPowerClassQuotientEquiv`,
    `unitsPowerClassQuotientEquivBaseField`,
    `exists_eq_units_map_mul_pow`,
    `exists_inv_mul_eq_pow`,
    `exists_algebraMap_inv_mul_eq_pow`.
  * `\label{pi}` (algebraic core, lines 306–314) —
    `iff_forall_isLocalRing_tensorProduct`,
    `isLocalRing_tensorProduct_of_forall`,
    `isLocalRing_tensorProduct_of_isPurelyInseparable_residueField`,
    `forall_isLocalRing_tensorProduct_iff`,
    `algebra_isLocalRing_tensorProduct_of_forall`.
  * Real local algebra unit root lemmas (lines 358–370) —
    `finrank_residueField_real_eq_one_or_two`,
    `nonempty_residueField_algEquiv_real_or_complex`,
    `exists_pow_eq_of_odd_real`,
    `exists_pow_eq_or_neg_of_even_real`.
-/

public section

namespace Papers.arxiv_2110_07915

open scoped TensorProduct Polynomial

universe u v w

/-! ### Private Commutative-Algebraic Helpers -/

section PrivateHelpers

private theorem natCast_ne_zero_of_char_zero_or_coprime {k : Type*} [Field k] {d : ℕ}
    (hd : 0 < d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) : (d : k) ≠ 0 := by
  intro hd0
  have hdvd : ringChar k ∣ d := (ringChar.spec k d).mp hd0
  rcases hchar with h0 | hcop
  · rw [h0, zero_dvd_iff] at hdvd
    exact hd.ne' hdvd
  · have h1 : ringChar k = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
    exact CharP.char_ne_one k (ringChar k) h1

private theorem isUnit_natCast_of_char_zero_or_coprime (k : Type*) {A : Type*} [Field k]
    [CommRing A] [Algebra k A] {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) : IsUnit (d : A) := by
  have hk : IsUnit (d : k) := IsUnit.mk0 (d : k) (natCast_ne_zero_of_char_zero_or_coprime hd hchar)
  simpa only [map_natCast] using hk.map (algebraMap k A)

private theorem henselianLocalRing_of_finiteDimensional (k A : Type*) [Field k] [CommRing A]
    [IsLocalRing A] [Algebra k A] [FiniteDimensional k A] : HenselianLocalRing A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson A
  obtain ⟨n, hn⟩ := hnil
  have hbot : IsLocalRing.maximalIdeal A ^ n • (⊤ : Submodule A A) = ⊥ := by
    rw [hn, zero_smul, Submodule.zero_eq_bot]
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot hbot
  exact TauCeti.IsAdicComplete.henselianLocalRing A

private theorem coprime_ringExpChar_pow_of_char_zero_or_coprime {k : Type*} [Field k] {d : ℕ}
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (n : ℕ) :
    Nat.Coprime d (ringExpChar k ^ n) := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · have : Fact (ringChar k).Prime := ⟨hp⟩
    have hexp : ringExpChar k = ringChar k := ringExpChar.eq k (ringChar k)
    rcases hchar with h0 | hcop
    · exact False.elim (hp.ne_zero h0)
    · rw [hexp]
      exact hcop.symm.pow_right n
  · have : CharP k 0 := h0 ▸ ringChar.charP k
    have : CharZero k := CharP.charP_to_charZero k
    have hexp : ringExpChar k = 1 := ringExpChar.eq k 1
    rw [hexp, one_pow]
    exact Nat.coprime_one_right d

private theorem isIdempotentElem_eq_zero_or_one_of_isLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu1
  · exact .inr (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)).symm
  · exact .inl (hu1.mul_left_eq_zero.mp hmul)

end PrivateHelpers

/-! ### Unit Power-Class Quotient of a Finite Local Algebra -/

section FiniteLocalUnits

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [FiniteDimensional k A]

/-- In a finite-dimensional commutative local `k`-algebra `A`, if `0 < d` and `ringChar k` is zero
or coprime to `d`, every element `u ∈ A` with `u - 1 ∈ maximalIdeal A` is the `d`-th power of a
unit of `A`. -/
theorem exists_pow_eq_of_sub_one_mem_maximalIdeal {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) {u : A}
    (hu : u - 1 ∈ IsLocalRing.maximalIdeal A) :
    ∃ y : Aˣ, (y : A) ^ d = u := by
  have : HenselianLocalRing A := henselianLocalRing_of_finiteDimensional k A
  have hd_unit : IsUnit (d : A) := isUnit_natCast_of_char_zero_or_coprime k hd hchar
  have hres : IsLocalRing.residue A 1 ^ d = IsLocalRing.residue A u := by
    have hu1 : IsLocalRing.residue A u = 1 := by
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue A), ← map_sub,
        IsLocalRing.residue_eq_zero_iff]
      exact hu
    rw [hu1, map_one, one_pow]
  obtain ⟨y, hy_pow, hy_res⟩ :=
    TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hd_unit isUnit_one hres
  have hy_unit : IsUnit y := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hy_res, map_one]
    exact one_ne_zero
  exact ⟨hy_unit.unit, hy_pow⟩

private theorem bijective_powerClassMap_residue {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    Function.Bijective
      (TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)) := by
  refine ⟨?_, TauCeti.powerClassMap_units_surjective_of_isLocalRing d (IsLocalRing.residue A)
    IsLocalRing.residue_surjective⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro c hc
  obtain ⟨u, rfl⟩ := TauCeti.powerClassHom_surjective Aˣ d c
  rw [MonoidHom.mem_ker] at hc
  have hmap :
      TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)
        (TauCeti.powerClassHom Aˣ d u) =
      TauCeti.powerClassHom (IsLocalRing.ResidueField A)ˣ d
        (Units.map (IsLocalRing.residue A).toMonoidHom u) := by
    simp
  rw [hmap] at hc
  have hmem : Units.map (IsLocalRing.residue A).toMonoidHom u ∈
      TauCeti.powerSubgroup (IsLocalRing.ResidueField A)ˣ d := by
    rwa [← TauCeti.ker_powerClassHom, MonoidHom.mem_ker]
  obtain ⟨vbar, hvbar⟩ := (TauCeti.mem_powerSubgroup_iff d).mp hmem
  obtain ⟨v, rfl⟩ :=
    IsLocalRing.units_map_surjective_of_surjective (IsLocalRing.residue A)
      IsLocalRing.residue_surjective vbar
  let w : Aˣ := (v ^ d)⁻¹ * u
  have hw_mem : (w : A) - 1 ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    have hunit_eq : Units.map (IsLocalRing.residue A).toMonoidHom w = 1 := by
      rw [map_mul, map_inv, map_pow, hvbar, inv_mul_cancel]
    exact congrArg Units.val hunit_eq
  obtain ⟨y, hy⟩ := exists_pow_eq_of_sub_one_mem_maximalIdeal (k := k) hd hchar hw_mem
  have hy_units : y ^ d = w := Units.ext hy
  have hu_pow : (v * y) ^ d = u := by
    rw [mul_pow, hy_units]
    exact mul_inv_cancel_left (v ^ d) u
  rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, TauCeti.ker_powerClassHom,
    TauCeti.mem_powerSubgroup_iff]
  exact ⟨v * y, hu_pow⟩

/-- In a finite-dimensional commutative local `k`-algebra `A`, if `0 < d` and `ringChar k` is zero
or coprime to `d`, the residue homomorphism induces a multiplicative equivalence
`Aˣ ⧸ (Aˣ)^d ≃* Kˣ ⧸ (Kˣ)^d` where `K = IsLocalRing.ResidueField A`. -/
noncomputable def unitsPowerClassQuotientEquivResidueField {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    TauCeti.powerClassQuotient Aˣ d ≃*
      TauCeti.powerClassQuotient (IsLocalRing.ResidueField A)ˣ d :=
  MulEquiv.ofBijective
    (TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom))
    (bijective_powerClassMap_residue (k := k) hd hchar)

/-- The underlying `MonoidHom` of `unitsPowerClassQuotientEquivResidueField` is
`TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)`. -/
theorem unitsPowerClassQuotientEquivResidueField_toMonoidHom {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    (unitsPowerClassQuotientEquivResidueField (k := k) (A := A) hd hchar).toMonoidHom =
      TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom) := by
  ext x
  rfl

/-- `unitsPowerClassQuotientEquivResidueField` acts as `TauCeti.powerClassMap` along
the unit residue map. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquivResidueField_apply {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient Aˣ d) :
    unitsPowerClassQuotientEquivResidueField (k := k) hd hchar x =
      TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom) x := by
  rfl

/-- `unitsPowerClassQuotientEquivResidueField` sends the `d`-th power class of a unit
`u : Aˣ` to the `d`-th power class of its residue unit. -/
@[grind =]
theorem unitsPowerClassQuotientEquivResidueField_powerClassHom {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (u : Aˣ) :
    unitsPowerClassQuotientEquivResidueField (k := k) hd hchar (TauCeti.powerClassHom Aˣ d u) =
      TauCeti.powerClassHom (IsLocalRing.ResidueField A)ˣ d
        (Units.map (IsLocalRing.residue A).toMonoidHom u) := by
  simp

end FiniteLocalUnits


/-! ### Purely Inseparable Unit Power-Class Quotient and Factorization -/


section PurelyInseparableUnits

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]

private theorem bijective_powerClassMap_algebraMap {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    Function.Bijective (TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom)) := by
  set ψ := TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom)
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro c hc
    obtain ⟨a, rfl⟩ := TauCeti.powerClassHom_surjective kˣ d c
    rw [MonoidHom.mem_ker] at hc
    have hmap : ψ (TauCeti.powerClassHom kˣ d a) =
        TauCeti.powerClassHom Kˣ d (Units.map (algebraMap k K).toMonoidHom a) := by
      simp [ψ]
    rw [hmap] at hc
    have hmem : Units.map (algebraMap k K).toMonoidHom a ∈ TauCeti.powerSubgroup Kˣ d := by
      rwa [← TauCeti.ker_powerClassHom, MonoidHom.mem_ker]
    obtain ⟨u, hu⟩ := (TauCeti.mem_powerSubgroup_iff d).mp hmem
    have hu_val : (u : K) ^ d = algebraMap k K (a : k) := congrArg Units.val hu
    have hf_sep : (Polynomial.X ^ d - Polynomial.C (a : k)).Separable :=
      Polynomial.separable_X_pow_sub_C (a : k)
        (natCast_ne_zero_of_char_zero_or_coprime hd hchar) a.ne_zero
    have haeval : Polynomial.aeval (u : K) (Polynomial.X ^ d - Polynomial.C (a : k)) = 0 := by
      simp [hu_val]
    have hu_sep : IsSeparable k (u : K) :=
      hf_sep.of_dvd (minpoly.dvd k (u : K) haeval)
    obtain ⟨b₀, hb₀⟩ := IsPurelyInseparable.inseparable k (u : K) hu_sep
    have hb₀_ne : b₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb₀
      exact u.ne_zero hb₀.symm
    let b : kˣ := Units.mk0 b₀ hb₀_ne
    have hb_pow : b ^ d = a := by
      apply Units.ext
      apply (algebraMap k K).injective
      calc
        algebraMap k K ((b ^ d : kˣ) : k) = (algebraMap k K b₀) ^ d := by simp [b]
        _ = (u : K) ^ d := by rw [hb₀]
        _ = algebraMap k K (a : k) := hu_val
    rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, TauCeti.ker_powerClassHom,
      TauCeti.mem_powerSubgroup_iff]
    exact ⟨b, hb_pow⟩
  · intro y
    obtain ⟨u, rfl⟩ := TauCeti.powerClassHom_surjective Kˣ d y
    let q := ringExpChar k
    obtain ⟨n, b₀, hb₀⟩ := IsPurelyInseparable.pow_mem k q (u : K)
    have hb₀_ne : b₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb₀
      exact (pow_ne_zero (q ^ n) u.ne_zero) hb₀.symm
    let b : kˣ := Units.mk0 b₀ hb₀_ne
    have hb_map : Units.map (algebraMap k K).toMonoidHom b = u ^ (q ^ n) :=
      Units.ext hb₀
    have hzpow : (TauCeti.powerClassHom Kˣ d u) ^ ((q ^ n : ℕ) : ℤ) ∈ ψ.range := by
      refine ⟨TauCeti.powerClassHom kˣ d b, ?_⟩
      rw [zpow_natCast, ← map_pow, ← hb_map]
      simp [ψ]
    have hcop : Nat.Coprime d ((q ^ n : ℕ) : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using
        coprime_ringExpChar_pow_of_char_zero_or_coprime hchar n
    exact TauCeti.mem_of_zpow_mem_powerClassQuotient_of_coprime ψ.range hzpow hcop

/-- For a purely inseparable field extension `K / k`, if `0 < d` and `ringChar k` is zero or
coprime to `d`, scalar extension induces a multiplicative equivalence
`Kˣ ⧸ (Kˣ)^d ≃* kˣ ⧸ (kˣ)^d` whose inverse is
`TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom)`. -/
noncomputable def unitsPowerClassQuotientEquiv {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    TauCeti.powerClassQuotient Kˣ d ≃* TauCeti.powerClassQuotient kˣ d :=
  (MulEquiv.ofBijective
    (TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom))
    (bijective_powerClassMap_algebraMap (k := k) (K := K) hd hchar)).symm

/-- The inverse of `unitsPowerClassQuotientEquiv` has underlying `MonoidHom`
`TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom)`. -/
theorem unitsPowerClassQuotientEquiv_symm_toMonoidHom {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).symm.toMonoidHom =
      TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom) := by
  ext x
  rfl

/-- The inverse of `unitsPowerClassQuotientEquiv` acts by scalar extension on
`d`-th power classes. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquiv_symm_apply {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient kˣ d) :
    (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).symm x =
      TauCeti.powerClassMap d (Units.map (algebraMap k K).toMonoidHom) x := by
  rfl

/-- The inverse of `unitsPowerClassQuotientEquiv` sends the `d`-th power class
of `a : kˣ` to the `d`-th power class of its image in `Kˣ`. -/
@[grind =]
theorem unitsPowerClassQuotientEquiv_symm_powerClassHom {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (a : kˣ) :
    (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).symm (TauCeti.powerClassHom kˣ d a) =
      TauCeti.powerClassHom Kˣ d (Units.map (algebraMap k K).toMonoidHom a) := by
  simp

/-- `unitsPowerClassQuotientEquiv` is left inverse to scalar extension on
`d`-th power classes. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquiv_powerClassMap {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient kˣ d) :
    unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar
      (TauCeti.powerClassMap d (Units.map (algebraMap k K : k →* K)) x) = x := by
  exact (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).apply_symm_apply x

/-- Scalar extension on `d`-th power classes is left inverse to
`unitsPowerClassQuotientEquiv`. -/
@[simp, grind =]
theorem powerClassMap_unitsPowerClassQuotientEquiv {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (y : TauCeti.powerClassQuotient Kˣ d) :
    TauCeti.powerClassMap d (Units.map (algebraMap k K : k →* K))
      (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar y) = y := by
  exact (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).symm_apply_apply y

/-- `unitsPowerClassQuotientEquiv` sends the quotient class of an extended base
unit back to its class in `kˣ ⧸ (kˣ)^d`. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquiv_mk_map {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (a : kˣ) :
    unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar
      (QuotientGroup.mk (Units.map (algebraMap k K : k →* K) a)) = QuotientGroup.mk a := by
  rw [← TauCeti.powerClassMap_mk d (Units.map (algebraMap k K : k →* K)) a,
    unitsPowerClassQuotientEquiv_powerClassMap]

/-- `unitsPowerClassQuotientEquiv` sends the `d`-th power class of an extended
base unit back to `TauCeti.powerClassHom kˣ d a`. -/
@[grind =]
theorem unitsPowerClassQuotientEquiv_powerClassHom_map {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (a : kˣ) :
    unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar
      (TauCeti.powerClassHom Kˣ d (Units.map (algebraMap k K).toMonoidHom a)) =
      TauCeti.powerClassHom kˣ d a := by
  simp

end PurelyInseparableUnits



section PurelyInseparableResidueField

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [IsPurelyInseparable k (IsLocalRing.ResidueField A)]

/-- If the residue field `K = IsLocalRing.ResidueField A` of a commutative local `k`-algebra `A` is
purely inseparable over `k`, and `0 < d` with `ringChar k = 0` or `(ringChar k).Coprime d`, then
`Kˣ ⧸ (Kˣ)^d ≃* kˣ ⧸ (kˣ)^d`. -/
noncomputable def residueFieldUnitsPowerClassQuotientEquiv {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    TauCeti.powerClassQuotient (IsLocalRing.ResidueField A)ˣ d ≃*
      TauCeti.powerClassQuotient kˣ d :=
  unitsPowerClassQuotientEquiv
    (k := k) (K := IsLocalRing.ResidueField A) hd hchar

/-- Explicit definition of `residueFieldUnitsPowerClassQuotientEquiv`. -/
theorem residueFieldUnitsPowerClassQuotientEquiv_def {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    residueFieldUnitsPowerClassQuotientEquiv (k := k) (A := A) hd hchar =
      unitsPowerClassQuotientEquiv
        (k := k) (K := IsLocalRing.ResidueField A) hd hchar := by
  rfl

/-- Evaluation of `residueFieldUnitsPowerClassQuotientEquiv` via
`unitsPowerClassQuotientEquiv`. -/
@[simp, grind =]
theorem residueFieldUnitsPowerClassQuotientEquiv_apply {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    (x : TauCeti.powerClassQuotient (IsLocalRing.ResidueField A)ˣ d) :
    residueFieldUnitsPowerClassQuotientEquiv (k := k) (A := A) hd hchar x =
      unitsPowerClassQuotientEquiv
        (k := k) (K := IsLocalRing.ResidueField A) hd hchar x := by
  rfl

/-- The inverse of `residueFieldUnitsPowerClassQuotientEquiv` acts by scalar extension
into `(IsLocalRing.ResidueField A)ˣ`. -/
@[simp, grind =]
theorem residueFieldUnitsPowerClassQuotientEquiv_symm_apply {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient kˣ d) :
    (residueFieldUnitsPowerClassQuotientEquiv (k := k) (A := A) hd hchar).symm x =
      TauCeti.powerClassMap d
        (Units.map (algebraMap k (IsLocalRing.ResidueField A)).toMonoidHom) x := by
  rfl

end PurelyInseparableResidueField

section FiniteLocalPurelyInseparable

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [FiniteDimensional k A]
  [IsPurelyInseparable k (IsLocalRing.ResidueField A)]

private theorem bijective_powerClassMap_algebraMap_local {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    Function.Bijective (TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom)) := by
  have hcomp_units :
      (Units.map (IsLocalRing.residue A).toMonoidHom).comp
          (Units.map (algebraMap k A).toMonoidHom) =
        Units.map (algebraMap k (IsLocalRing.ResidueField A)).toMonoidHom := by
    ext x
    exact (IsScalarTower.algebraMap_apply k A (IsLocalRing.ResidueField A) (x : k)).symm
  have hcomp :
      (TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)).comp
          (TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom)) =
        TauCeti.powerClassMap d
          (Units.map (algebraMap k (IsLocalRing.ResidueField A)).toMonoidHom) := by
    rw [← TauCeti.powerClassMap_comp, hcomp_units]
  have hbij_res :
      Function.Bijective
        (TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)) :=
    (unitsPowerClassQuotientEquivResidueField (k := k) (A := A) hd hchar).bijective
  have hbij_tot :
      Function.Bijective
        (TauCeti.powerClassMap d
          (Units.map (algebraMap k (IsLocalRing.ResidueField A)).toMonoidHom)) :=
    (residueFieldUnitsPowerClassQuotientEquiv (k := k) (A := A) hd hchar).symm.bijective
  have hcomp_fn :
      ⇑(TauCeti.powerClassMap d (Units.map (IsLocalRing.residue A).toMonoidHom)) ∘
          ⇑(TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom)) =
        ⇑(TauCeti.powerClassMap d
          (Units.map (algebraMap k (IsLocalRing.ResidueField A)).toMonoidHom)) := by
    rw [← MonoidHom.coe_comp, hcomp]
  rw [← hcomp_fn] at hbij_tot
  exact (Function.Bijective.of_comp_iff' hbij_res _).mp hbij_tot

/-- For a finite-dimensional commutative local `k`-algebra `A` whose residue field is purely
inseparable over `k`, if `0 < d` and `ringChar k` is zero or coprime to `d`, scalar extension
induces a multiplicative equivalence `Aˣ ⧸ (Aˣ)^d ≃* kˣ ⧸ (kˣ)^d` whose inverse is
`TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom)`. -/
noncomputable def unitsPowerClassQuotientEquivBaseField {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    TauCeti.powerClassQuotient Aˣ d ≃* TauCeti.powerClassQuotient kˣ d :=
  (MulEquiv.ofBijective
    (TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom))
    (bijective_powerClassMap_algebraMap_local (k := k) (A := A) hd hchar)).symm

/-- The inverse of `unitsPowerClassQuotientEquivBaseField` has underlying `MonoidHom`
`TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom)`. -/
theorem unitsPowerClassQuotientEquivBaseField_symm_toMonoidHom {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) :
    (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar).symm.toMonoidHom =
      TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom) := by
  ext x
  rfl

/-- The inverse of `unitsPowerClassQuotientEquivBaseField` acts by scalar extension on
`d`-th power classes. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquivBaseField_symm_apply {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient kˣ d) :
    (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar).symm x =
      TauCeti.powerClassMap d (Units.map (algebraMap k A).toMonoidHom) x := by
  rfl

/-- `unitsPowerClassQuotientEquivBaseField` is left inverse to scalar extension on
`d`-th power classes. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquivBaseField_powerClassMap {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (x : TauCeti.powerClassQuotient kˣ d) :
    unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar
      (TauCeti.powerClassMap d (Units.map (algebraMap k A : k →* A)) x) = x := by
  exact (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar).apply_symm_apply x

/-- Scalar extension on `d`-th power classes is left inverse to
`unitsPowerClassQuotientEquivBaseField`. -/
@[simp, grind =]
theorem powerClassMap_unitsPowerClassQuotientEquivBaseField {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (y : TauCeti.powerClassQuotient Aˣ d) :
    TauCeti.powerClassMap d (Units.map (algebraMap k A : k →* A))
      (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar y) = y := by
  exact (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar).symm_apply_apply y

/-- `unitsPowerClassQuotientEquivBaseField` sends the quotient class of an extended base
unit back to its class in `kˣ ⧸ (kˣ)^d`. -/
@[simp, grind =]
theorem unitsPowerClassQuotientEquivBaseField_mk_map {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (a : kˣ) :
    unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar
      (QuotientGroup.mk (Units.map (algebraMap k A : k →* A) a)) = QuotientGroup.mk a := by
  rw [← TauCeti.powerClassMap_mk d (Units.map (algebraMap k A : k →* A)) a,
    unitsPowerClassQuotientEquivBaseField_powerClassMap]

/-- In a finite-dimensional commutative local `k`-algebra `A` whose residue field is purely
inseparable over `k`, if `0 < d` and `ringChar k` is zero or coprime to `d`, every unit `u : Aˣ`
factors as `Units.map (algebraMap k A).toMonoidHom a * b ^ d` for some `a : kˣ` and `b : Aˣ`. -/
theorem exists_eq_units_map_mul_pow {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (u : Aˣ) :
    ∃ (a : kˣ) (b : Aˣ), u = Units.map (algebraMap k A).toMonoidHom a * b ^ d := by
  obtain ⟨a, ha⟩ := TauCeti.powerClassHom_surjective kˣ d
    (unitsPowerClassQuotientEquivBaseField (k := k) (A := A) hd hchar
      (TauCeti.powerClassHom Aˣ d u))
  have hmap : TauCeti.powerClassHom Aˣ d (Units.map (algebraMap k A).toMonoidHom a) =
      TauCeti.powerClassHom Aˣ d u := by
    calc
      TauCeti.powerClassHom Aˣ d (Units.map (algebraMap k A).toMonoidHom a) =
          TauCeti.powerClassMap d (Units.map (algebraMap k A : k →* A))
            (TauCeti.powerClassHom kˣ d a) := by simp
      _ = TauCeti.powerClassHom Aˣ d u := by
        rw [ha, powerClassMap_unitsPowerClassQuotientEquivBaseField]
  have hmem : (Units.map (algebraMap k A).toMonoidHom a)⁻¹ * u ∈ TauCeti.powerSubgroup Aˣ d := by
    rw [← TauCeti.ker_powerClassHom, MonoidHom.mem_ker, map_mul, map_inv, hmap, inv_mul_cancel]
  obtain ⟨b, hb⟩ := (TauCeti.mem_powerSubgroup_iff d).mp hmem
  exact ⟨a, b, by rw [hb, mul_inv_cancel_left]⟩

/-- Unit-group form of `exists_eq_units_map_mul_pow`: `(a_A)⁻¹ * u = b ^ d` in `Aˣ`. -/
theorem exists_inv_mul_eq_pow {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (u : Aˣ) :
    ∃ (a : kˣ) (b : Aˣ), (Units.map (algebraMap k A).toMonoidHom a)⁻¹ * u = b ^ d := by
  obtain ⟨a, b, hab⟩ := exists_eq_units_map_mul_pow (k := k) hd hchar u
  exact ⟨a, b, by rw [hab, inv_mul_cancel_left]⟩

/-- Underlying ring-element form of `exists_eq_units_map_mul_pow`: in a
finite-dimensional commutative local `k`-algebra `A` whose residue field is purely inseparable over
`k`, if `0 < d` and `ringChar k` is zero or coprime to `d`, every unit `u : Aˣ` admits `a : kˣ` and
`b : Aˣ` such that `algebraMap k A (a : k)⁻¹ * (u : A) = (b : A) ^ d`. -/
theorem exists_algebraMap_inv_mul_eq_pow {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (u : Aˣ) :
    ∃ (a : kˣ) (b : Aˣ), algebraMap k A (a : k)⁻¹ * (u : A) = (b : A) ^ d := by
  obtain ⟨a, b, hab⟩ := exists_inv_mul_eq_pow (k := k) hd hchar u
  refine ⟨a, b, ?_⟩
  rw [← map_inv] at hab
  have hval := congrArg Units.val hab
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val] using hval

end FiniteLocalPurelyInseparable

/-! ### Real Finite Local Algebra Unit Power Lemmas -/

section RealLocalUnits

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

/-- The residue field of a finite-dimensional commutative local `ℝ`-algebra has `ℝ`-dimension `1`
or `2`. -/
theorem finrank_residueField_real_eq_one_or_two :
    Module.finrank ℝ (IsLocalRing.ResidueField A) = 1 ∨
      Module.finrank ℝ (IsLocalRing.ResidueField A) = 2 := by
  let φ : IsLocalRing.ResidueField A →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hpos : 0 < Module.finrank ℝ (IsLocalRing.ResidueField A) := Module.finrank_pos
  have hle : Module.finrank ℝ (IsLocalRing.ResidueField A) ≤ 2 := by
    rw [← Complex.finrank_real_complex]
    exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
  omega

/-- The residue field of a finite-dimensional commutative local `ℝ`-algebra is isomorphic as an
`ℝ`-algebra to either `ℝ` or `ℂ`. -/
theorem nonempty_residueField_algEquiv_real_or_complex :
    Nonempty (IsLocalRing.ResidueField A ≃ₐ[ℝ] ℝ) ∨
      Nonempty (IsLocalRing.ResidueField A ≃ₐ[ℝ] ℂ) := by
  rcases finrank_residueField_real_eq_one_or_two (A := A) with h1 | h2
  · left
    let ι := Algebra.ofId ℝ (IsLocalRing.ResidueField A)
    have hinj : Function.Injective ι.toLinearMap :=
      (algebraMap ℝ (IsLocalRing.ResidueField A)).injective
    have hdim : Module.finrank ℝ ℝ = Module.finrank ℝ (IsLocalRing.ResidueField A) := by
      rw [Module.finrank_self, h1]
    have hsurj : Function.Surjective ι.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    exact ⟨(AlgEquiv.ofBijective ι ⟨hinj, hsurj⟩).symm⟩
  · right
    let φ : IsLocalRing.ResidueField A →ₐ[ℝ] ℂ := IsAlgClosed.lift
    have hinj : Function.Injective φ.toLinearMap := φ.injective
    have hdim : Module.finrank ℝ (IsLocalRing.ResidueField A) = Module.finrank ℝ ℂ := by
      rw [h2, Complex.finrank_real_complex]
    have hsurj : Function.Surjective φ.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

private theorem exists_pos_pow_eq_real {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ y ^ d = x := by
  have h0_le : (0 : ℝ) ≤ max 1 x := le_max_of_le_left zero_le_one
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ d) (Set.Icc 0 (max 1 x)) :=
    (continuous_pow d).continuousOn
  have hx_mem : x ∈ Set.Icc ((0 : ℝ) ^ d) ((max 1 x) ^ d) := by
    rw [zero_pow hd.ne']
    exact ⟨hx.le, (le_max_right 1 x).trans (le_self_pow₀ (le_max_left 1 x) hd.ne')⟩
  obtain ⟨y, hy_mem, hy_pow⟩ := intermediate_value_Icc h0_le hcont hx_mem
  dsimp only at hy_pow
  have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h0 ↦ by
    rw [← h0, zero_pow hd.ne'] at hy_pow
    exact hx.ne hy_pow
  exact ⟨y, hy_pos, hy_pow⟩

private theorem exists_pow_eq_complex_unit {d : ℕ} (hd : 0 < d) (z : ℂˣ) :
    ∃ w : ℂˣ, w ^ d = z := by
  have hdeg : (Polynomial.X ^ d - Polynomial.C (z : ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hd (z : ℂ), ne_eq, Nat.cast_eq_zero]
    exact hd.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ d - Polynomial.C (z : ℂ)) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hw
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hd.ne'] at hw
    exact z.ne_zero hw.symm
  exact ⟨Units.mk0 w hw_ne, Units.ext hw⟩

private theorem exists_unit_pow_eq_of_residue_pow_eq_real {d : ℕ} (hd : 0 < d) {u : Aˣ}
    (hres : ∃ c : (IsLocalRing.ResidueField A)ˣ,
      c ^ d = Units.map (IsLocalRing.residue A).toMonoidHom u) :
    ∃ b : Aˣ, b ^ d = u := by
  have hchar : ringChar ℝ = 0 ∨ (ringChar ℝ).Coprime d := Or.inl (ringChar.eq ℝ 0)
  have hmem_res : Units.map (IsLocalRing.residue A).toMonoidHom u ∈
      TauCeti.powerSubgroup (IsLocalRing.ResidueField A)ˣ d :=
    (TauCeti.mem_powerSubgroup_iff d).mpr hres
  have hhom_res : TauCeti.powerClassHom (IsLocalRing.ResidueField A)ˣ d
      (Units.map (IsLocalRing.residue A).toMonoidHom u) = 1 := by
    rwa [← MonoidHom.mem_ker, TauCeti.ker_powerClassHom]
  have hhom : TauCeti.powerClassHom Aˣ d u = 1 := by
    apply (unitsPowerClassQuotientEquivResidueField (k := ℝ) (A := A) hd hchar).injective
    rw [map_one, unitsPowerClassQuotientEquivResidueField_powerClassHom]
    exact hhom_res
  have hmem : u ∈ TauCeti.powerSubgroup Aˣ d := by
    rwa [← TauCeti.ker_powerClassHom, MonoidHom.mem_ker]
  exact (TauCeti.mem_powerSubgroup_iff d).mp hmem

/-- In a finite-dimensional commutative local `ℝ`-algebra `A`, every unit has an odd `d`-th root in
`Aˣ`. -/
theorem exists_pow_eq_of_odd_real {d : ℕ} (hd : Odd d) (u : Aˣ) :
    ∃ b : Aˣ, b ^ d = u := by
  have hd0 : 0 < d := hd.pos
  apply exists_unit_pow_eq_of_residue_pow_eq_real hd0
  set v := Units.map (IsLocalRing.residue A).toMonoidHom u
  rcases nonempty_residueField_algEquiv_real_or_complex (A := A) with hR | hC
  · obtain ⟨e⟩ := hR
    let r : ℝˣ := Units.map e.toRingHom.toMonoidHom v
    have hr_root : ∃ s : ℝˣ, s ^ d = r := by
      rcases lt_or_gt_of_ne r.ne_zero with hneg | hpos
      · obtain ⟨y, hy_pos, hy_pow⟩ := exists_pos_pow_eq_real hd0 (neg_pos.mpr hneg)
        refine ⟨Units.mk0 (-y) (neg_ne_zero.mpr hy_pos.ne'), Units.ext ?_⟩
        simp [hd.neg_pow, hy_pow]
      · obtain ⟨y, hy_pos, hy_pow⟩ := exists_pos_pow_eq_real hd0 hpos
        exact ⟨Units.mk0 y hy_pos.ne', Units.ext hy_pow⟩
    obtain ⟨s, hs⟩ := hr_root
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom s, ?_⟩
    rw [← map_pow, hs]
    ext
    exact e.symm_apply_apply _
  · obtain ⟨e⟩ := hC
    let z : ℂˣ := Units.map e.toRingHom.toMonoidHom v
    obtain ⟨w, hw⟩ := exists_pow_eq_complex_unit hd0 z
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom w, ?_⟩
    rw [← map_pow, hw]
    ext
    exact e.symm_apply_apply _

/-- In a finite-dimensional commutative local `ℝ`-algebra `A`, for any positive even integer `d` and
every unit `u : Aˣ`, either `u` or `-u` is a `d`-th power in `Aˣ`. -/
theorem exists_pow_eq_or_neg_of_even_real {d : ℕ} (hd0 : 0 < d) (hd : Even d) (u : Aˣ) :
    (∃ b : Aˣ, b ^ d = u) ∨ (∃ b : Aˣ, b ^ d = -u) := by
  obtain ⟨k, rfl⟩ := hd
  have hk0 : 0 < k := by omega
  set v := Units.map (IsLocalRing.residue A).toMonoidHom u
  rcases nonempty_residueField_algEquiv_real_or_complex (A := A) with hR | hC
  · obtain ⟨e⟩ := hR
    let r : ℝˣ := Units.map e.toRingHom.toMonoidHom v
    obtain ⟨w, hw_pos, hw_sq⟩ := exists_pos_pow_eq_real two_pos (abs_pos.mpr r.ne_zero)
    obtain ⟨y, hy_pos, hy_pow⟩ := exists_pos_pow_eq_real hk0 hw_pos
    have hy_2k : y ^ (k + k) = |(r : ℝ)| := by
      rw [pow_add, hy_pow, ← sq, hw_sq]
    let s : ℝˣ := Units.mk0 y hy_pos.ne'
    rcases abs_choice (r : ℝ) with hr_pos | hr_neg
    · left
      apply exists_unit_pow_eq_of_residue_pow_eq_real hd0
      refine ⟨Units.map e.symm.toRingHom.toMonoidHom s, ?_⟩
      apply Units.ext
      rw [← map_pow]
      change e.symm (y ^ (k + k)) = (v : _)
      rw [hy_2k, hr_pos]
      exact e.symm_apply_apply _
    · right
      apply exists_unit_pow_eq_of_residue_pow_eq_real hd0
      refine ⟨Units.map e.symm.toRingHom.toMonoidHom s, ?_⟩
      apply Units.ext
      have hneg_map : ((Units.map (IsLocalRing.residue A).toMonoidHom (-u) :
          (IsLocalRing.ResidueField A)ˣ) : IsLocalRing.ResidueField A) = -(v : _) := by
        simp [v]
      rw [hneg_map, ← map_pow]
      change e.symm (y ^ (k + k)) = -(v : _)
      rw [hy_2k, hr_neg]
      change e.symm (-e (v : _)) = -(v : _)
      rw [map_neg, e.symm_apply_apply]
  · obtain ⟨e⟩ := hC
    left
    apply exists_unit_pow_eq_of_residue_pow_eq_real hd0
    let z : ℂˣ := Units.map e.toRingHom.toMonoidHom v
    obtain ⟨w, hw⟩ := exists_pow_eq_complex_unit hd0 z
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom w, ?_⟩
    rw [← map_pow, hw]
    ext
    exact e.symm_apply_apply _

end RealLocalUnits


/-! ### Universal Field-Base-Change Locality Criterion -/


/-- A finite field extension `K / k` is purely inseparable if and only if `k' ⊗[k] K` is a local
ring for every field extension `k' / k` in the universe of `k`. -/
theorem iff_forall_isLocalRing_tensorProduct {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] :
    IsPurelyInseparable k K ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IsLocalRing (k' ⊗[k] K) := by
  refine ⟨fun _ k' _ _ ↦ TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct k K k', fun h ↦ ?_⟩
  let Ω : Type u := AlgebraicClosure k
  have : IsLocalRing (Ω ⊗[k] K) := h Ω
  let M : IntermediateField k K := separableClosure k K
  let ι : Ω ⊗[k] M →ₐ[k] Ω ⊗[k] K :=
    Algebra.TensorProduct.map (AlgHom.id k Ω) M.val
  have hι_inj : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap M.val.toLinearMap M.val.injective
  have : IsArtinianRing (Ω ⊗[k] M) := IsArtinianRing.of_finite Ω (Ω ⊗[k] M)
  have : IsLocalRing (Ω ⊗[k] M) :=
    TauCeti.IsArtinianRing.isLocalRing_of_forall_isIdempotentElem fun e he ↦ by
      rcases isIdempotentElem_eq_zero_or_one_of_isLocalRing (he.map ι.toRingHom) with h0 | h1
      · exact .inl (hι_inj (h0.trans (map_zero ι).symm))
      · exact .inr (hι_inj (h1.trans (map_one ι).symm))
  have : Algebra.FormallyUnramified k M := Algebra.FormallyUnramified.of_isSeparable k M
  have : Algebra.Unramified k M := {}
  have hbij : Function.Bijective (algebraMap Ω (Ω ⊗[k] M)) :=
    Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing Ω (Ω ⊗[k] M)
  let eΩ : Ω ≃ₐ[Ω] Ω ⊗[k] M := AlgEquiv.ofBijective (Algebra.ofId Ω (Ω ⊗[k] M)) hbij
  have hfin : Module.finrank k M = 1 := by
    calc
      Module.finrank k M = Module.finrank Ω (Ω ⊗[k] M) := Module.finrank_baseChange.symm
      _ = Module.finrank Ω Ω := eΩ.symm.toLinearEquiv.finrank_eq
      _ = 1 := Module.finrank_self Ω
  have hM_bot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin
  exact separableClosure.eq_bot_iff.mp hM_bot

/-- Universe-polymorphic transfer for field extensions: if `K / k` is finite and `k' ⊗[k] K` is
local for all `k' : Type u`, then `k' ⊗[k] K` is local for every field extension `k' : Type w`. -/
theorem isLocalRing_tensorProduct_of_forall {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K]
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'], IsLocalRing (k' ⊗[k] K))
    (k' : Type w) [Field k'] [Algebra k k'] :
    IsLocalRing (k' ⊗[k] K) := by
  have : IsPurelyInseparable k K := iff_forall_isLocalRing_tensorProduct.mpr h
  exact TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct k K k'


section AlgebraTensorLocality

private theorem isLocalRing_of_surjective_of_ker_le_nilradical {S T : Type*} [CommRing S]
    [CommRing T] [IsLocalRing T] (f : S →+* T) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ nilradical S) : IsLocalRing S := by
  have : IsLocalHom f := ⟨fun s hs ↦ by
    obtain ⟨t, ht⟩ := hf (↑hs.unit⁻¹ : T)
    have hmem : s * t - 1 ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, ht]
      change (hs.unit : T) * (↑hs.unit⁻¹ : T) - 1 = 0
      rw [Units.mul_inv, sub_self]
    have hnil : IsNilpotent (s * t - 1) := mem_nilradical.mp (hker hmem)
    have hunit : IsUnit (s * t) := by
      rw [show s * t = 1 + (s * t - 1) by ring]
      exact IsNilpotent.isUnit_one_add hnil
    exact isUnit_of_mul_isUnit_left hunit⟩
  exact f.domain_isLocalRing


/-- Universe-polymorphic base-change locality: if `A` is a finite-dimensional commutative local
`k`-algebra whose residue field is purely inseparable over `k`, then `k' ⊗[k] A` is a local ring for
every field extension `k' / k` in any universe `w`. -/
theorem isLocalRing_tensorProduct_of_isPurelyInseparable_residueField {k : Type u} {A : Type v}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A] [FiniteDimensional k A]
    [IsPurelyInseparable k (IsLocalRing.ResidueField A)] (k' : Type w) [Field k'] [Algebra k k'] :
    IsLocalRing (k' ⊗[k] A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsArtinianRing.isNilpotent_jacobson A
  have hle_nil : IsLocalRing.maximalIdeal A ≤ nilradical A := by
    obtain ⟨n, hn⟩ := hnil
    intro x hx
    exact mem_nilradical.mpr ⟨n, by
      rw [← Ideal.mem_bot, ← Ideal.zero_eq_bot, ← hn]
      exact Ideal.pow_mem_pow hx n⟩
  let π := Algebra.TensorProduct.map (AlgHom.id k k')
    (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal A))
  have hπ_surj : Function.Surjective π.toRingHom :=
    Algebra.TensorProduct.map_surjective (AlgHom.id k k')
      (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal A))
      Function.surjective_id Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π.toRingHom ≤ nilradical (k' ⊗[k] A) :=
    Algebra.TensorProduct.ker_lTensor_quotientMk_le_nilradical (R := k) hle_nil
  have : IsLocalRing (k' ⊗[k] (A ⧸ IsLocalRing.maximalIdeal A)) :=
    TauCeti.IsPurelyInseparable.isLocalRing_tensorProduct k (IsLocalRing.ResidueField A) k'
  exact isLocalRing_of_surjective_of_ker_le_nilradical π.toRingHom hπ_surj hker



/-- A finite-dimensional commutative `k`-algebra `A` remains a local ring after base change to every
field extension `k' / k` (in the universe of `k`) if and only if `A` is local and
`IsLocalRing.ResidueField A` is purely inseparable over `k`. -/
theorem forall_isLocalRing_tensorProduct_iff {k : Type u} {A : Type v} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] :
    (∀ (k' : Type u) [Field k'] [Algebra k k'], IsLocalRing (k' ⊗[k] A)) ↔
      ∃ (_ : IsLocalRing A), IsPurelyInseparable k (IsLocalRing.ResidueField A) := by
  refine ⟨fun h ↦ ?_, fun ⟨hloc, hpi⟩ k' _ _ ↦
    isLocalRing_tensorProduct_of_isPurelyInseparable_residueField (k := k) k'⟩
  have hlock : IsLocalRing (k ⊗[k] A) := h k
  have hlocA : IsLocalRing A := (Algebra.TensorProduct.lid k A).toRingEquiv.isLocalRing
  refine ⟨hlocA, iff_forall_isLocalRing_tensorProduct.mpr fun k' _ _ ↦ ?_⟩
  have : IsLocalRing (k' ⊗[k] A) := h k'
  let π := Algebra.TensorProduct.map (AlgHom.id k k')
    (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A))
  have hπ_surj : Function.Surjective π.toRingHom :=
    Algebra.TensorProduct.map_surjective (AlgHom.id k k')
      (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A))
      Function.surjective_id IsLocalRing.residue_surjective
  exact IsLocalRing.of_surjective' π.toRingHom hπ_surj

/-- Universe-polymorphic base-change transfer for finite-dimensional commutative `k`-algebras: if
`k' ⊗[k] A` is local for every `k' : Type u`, then `k' ⊗[k] A` is local for every field extension
`k' : Type w` in any universe `w`. -/
theorem algebra_isLocalRing_tensorProduct_of_forall {k : Type u} {A : Type v} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A]
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'], IsLocalRing (k' ⊗[k] A))
    (k' : Type w) [Field k'] [Algebra k k'] :
    IsLocalRing (k' ⊗[k] A) := by
  obtain ⟨hloc, hpi⟩ := (forall_isLocalRing_tensorProduct_iff (k := k) (A := A)).mp h
  exact isLocalRing_tensorProduct_of_isPurelyInseparable_residueField (k := k) k'


end AlgebraTensorLocality

end Papers.arxiv_2110_07915
