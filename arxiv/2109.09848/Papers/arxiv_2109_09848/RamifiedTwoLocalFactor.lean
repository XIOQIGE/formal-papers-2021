module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848 (v1), https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Basic
import Papers.arxiv_2109_09848.ConductorsDiscriminant
import Papers.arxiv_2109_09848.LocalUnits
import TauCeti.Algebra.Group.PowerClassGroup.Basic
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Local Euler Factor at a Ramified Dyadic Prime

This module formalizes the local conductor distribution and local Euler factor $g_{\mathfrak{p}}(s)$
at a ramified prime above $2$ in a quadratic number field, as used in Section 9 ("Special cases",
`thesis.tex`, lines 652 and 661–664) of Alexandr Beneš, *Counting extensions of imaginary
quadratic fields* (`arXiv:2109.09848v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* **Ramified dyadic character counts**: for any finite extension $A / \mathbb{Q}_2$ with residue
  field of cardinality $2$ and absolute ramification index $e = 2$, there are $8$ quadratic
  characters $\chi : \mathcal{U}_A \to \mathbb{Z}/2\mathbb{Z}$, all of local Artin conductor
  $\le 5$, distributed by exact conductor as $(1, 0, 1, 0, 2, 4)$ for $f_\chi = 0, 1, 2, 3, 4, 5$.
* `Papers.«arxiv-2109.09848».localFactor_of_ramified_two`: for a quadratic number field $K$ and a
  prime $v$ above $2$ with ramification index $2$, $v$ has inertia degree $1$, norm $2$, and
  local Euler factor $g_v(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$.
* **Explicit instantiations on $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$**: unique prime above
  $2$, ramification index $2$, and the explicit ramified-$2$ Euler factor formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti

/-! ### Helper lemmas for quadratic characters of commutative groups -/

section GroupHelpers

private lemma mul_zmod_two_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [← ofAdd_nsmul]
  have h2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
  rw [h2 a, ofAdd_zero]

private def monoidHomZModTwoEquivAdd (H : Type*) [Group H] :
    (H →* Multiplicative (ZMod 2)) ≃ (Additive H →+ ZMod 2) where
  toFun φ :=
    { toFun := fun x ↦ (φ x.toMul).toAdd
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  invFun ψ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ψ (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  left_inv φ := by ext x; simp
  right_inv ψ := by ext x; simp

private def zmodTwoHomEquivPowerClassQuotient (G : Type*) [CommGroup G] :
    (G →* Multiplicative (ZMod 2)) ≃
      (TauCeti.powerClassQuotient G 2 →* Multiplicative (ZMod 2)) where
  toFun χ := QuotientGroup.lift (TauCeti.powerSubgroup G 2) χ fun x hx ↦ by
    rw [TauCeti.mem_powerSubgroup_iff] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [MonoidHom.mem_ker, map_pow]
    exact mul_zmod_two_sq_eq_one (χ y)
  invFun ψ := ψ.comp (TauCeti.powerClassHom G 2)
  left_inv χ := by ext g; simp [TauCeti.powerClassHom_apply]
  right_inv ψ := by
    refine MonoidHom.ext fun q ↦ ?_
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    simp [TauCeti.powerClassHom_apply]

private lemma natCard_hom_zmodTwo_eq_of_sq_eq_one (H : Type*) [CommGroup H]
    (hsq : ∀ x : H, x ^ 2 = 1) :
    Nat.card (H →* Multiplicative (ZMod 2)) = Nat.card H := by
  have hkill : ∀ x : Additive H, (2 : ℕ) • x = 0 := fun x ↦ by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hsq x.toMul
  rw [Nat.card_congr (monoidHomZModTwoEquivAdd H),
    TauCeti.natCard_addMonoidHom_zmod hkill, Nat.card_congr Additive.toMul]

private lemma natCard_hom_zmodTwo_eq_powerClassQuotient (G : Type*) [CommGroup G] :
    Nat.card (G →* Multiplicative (ZMod 2)) = Nat.card (TauCeti.powerClassQuotient G 2) := by
  rw [Nat.card_congr (zmodTwoHomEquivPowerClassQuotient G)]
  exact natCard_hom_zmodTwo_eq_of_sq_eq_one (TauCeti.powerClassQuotient G 2)
    (fun x ↦ TauCeti.powerClassQuotient_pow_eq_one 2 x)

private lemma natCard_hom_zmodTwo_eq_quot_range (G : Type*) [CommGroup G] :
    Nat.card (G →* Multiplicative (ZMod 2)) =
      Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) := by
  rw [natCard_hom_zmodTwo_eq_powerClassQuotient]
  exact Nat.card_congr
    (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.powerSubgroup_eq_range_powMonoidHom (G := G) (n := 2))).toEquiv

private def prodHomEquiv (G₁ G₂ M : Type*) [Group G₁] [Group G₂] [CommMonoid M] :
    (G₁ × G₂ →* M) ≃ (G₁ →* M) × (G₂ →* M) where
  toFun f := (f.comp (MonoidHom.inl G₁ G₂), f.comp (MonoidHom.inr G₁ G₂))
  invFun p :=
    { toFun := fun x ↦ p.1 x.1 * p.2 x.2
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [map_mul, mul_mul_mul_comm] }
  left_inv f := by
    ext ⟨x, y⟩
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  right_inv p := by
    refine Prod.ext (MonoidHom.ext fun x ↦ by simp) (MonoidHom.ext fun y ↦ by simp)

private def multIntHomZModTwoEquiv :
    (Multiplicative ℤ →* Multiplicative (ZMod 2)) ≃ ZMod 2 where
  toFun f := (f (Multiplicative.ofAdd 1)).toAdd
  invFun c :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((x.toAdd : ZMod 2) * c)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [add_mul] }
  left_inv f := by
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hpow : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
    change Multiplicative.ofAdd (((Multiplicative.ofAdd n).toAdd : ZMod 2) *
      (f (Multiplicative.ofAdd 1)).toAdd) = f (Multiplicative.ofAdd n)
    rw [toAdd_ofAdd]
    conv_rhs =>
      rw [hpow, map_zpow, ← ofAdd_toAdd (f (Multiplicative.ofAdd 1)), ← ofAdd_zsmul, zsmul_eq_mul]
  right_inv c := by simp

private lemma natCard_multInt_hom_zmodTwo :
    Nat.card (Multiplicative ℤ →* Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_congr multIntHomZModTwoEquiv, Nat.card_zmod]

private lemma natCard_hom_zmodTwo_of_pow_four (G : Type*) [CommGroup G] [Finite G]
    (hpow4 : ∀ x : G, x ^ 4 = 1) (hu : ∃ u : G, u ^ 2 ≠ 1)
    (hcard : Nat.card G = 4 ∨ Nat.card G = 8) :
    Nat.card (G →* Multiplicative (ZMod 2)) = Nat.card G / 2 := by
  let sq : G →* G := powMonoidHom 2
  have hle : sq.range ≤ sq.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul]
    exact hpow4 x
  have hr_ge : 2 ≤ Nat.card sq.range := by
    obtain ⟨u, hu2⟩ := hu
    have hne : (1 : sq.range) ≠ ⟨u ^ 2, ⟨u, rfl⟩⟩ := fun h ↦
      hu2 (congrArg Subtype.val h).symm
    have hgt : 1 < Nat.card sq.range :=
      Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨1, ⟨u ^ 2, ⟨u, rfl⟩⟩, hne⟩⟩
    omega
  have hr_le : Nat.card sq.range ≤ Nat.card sq.ker := by
    let _ := Fintype.ofFinite sq.ker
    let _ := Fintype.ofFinite sq.range
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)
  have hker_idx : sq.ker.index = Nat.card sq.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange sq).toEquiv
  have hprod_rk : Nat.card sq.range * Nat.card sq.ker = Nat.card G := by
    rw [← hker_idx, mul_comm]
    exact Subgroup.card_mul_index sq.ker
  have hr_eq : Nat.card sq.range = 2 := by
    rcases hcard with h4 | h8
    · rw [h4] at hprod_rk; nlinarith
    · rw [h8] at hprod_rk; nlinarith
  have hidx_range : sq.range.index = Nat.card G / 2 := by
    have hmul : Nat.card sq.range * sq.range.index = Nat.card G := Subgroup.card_mul_index sq.range
    rw [hr_eq] at hmul
    omega
  rw [natCard_hom_zmodTwo_eq_quot_range, ← Subgroup.index_eq_card]
  exact hidx_range

end GroupHelpers

/-! ### Uniform conductor distribution for ramified dyadic local fields (`thesis.tex:652`) -/

section RamifiedDyadicLocal

variable {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]

private def unitQuotZeroEquivOne (n : ℕ)
    (h10 : TauCeti.unitFiltration A 1 = TauCeti.unitFiltration A 0) :
    (TauCeti.unitFiltration A 0 ⧸
        (TauCeti.unitFiltration A (n + 1)).subgroupOf (TauCeti.unitFiltration A 0)) ≃*
      (TauCeti.unitFiltration A 1 ⧸
        (TauCeti.unitFiltration A (n + 1)).subgroupOf (TauCeti.unitFiltration A 1)) :=
  let eSub : TauCeti.unitFiltration A 0 ≃* TauCeti.unitFiltration A 1 :=
    MulEquiv.subgroupCongr h10.symm
  { toFun := QuotientGroup.lift _ ((QuotientGroup.mk' _).comp eSub.toMonoidHom) fun x hx ↦ by
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx ⊢
      exact hx
    invFun := QuotientGroup.lift _ ((QuotientGroup.mk' _).comp eSub.symm.toMonoidHom)
      fun x hx ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx ⊢
        exact hx
    left_inv := fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp
    right_inv := fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp
    map_mul' := fun q₁ q₂ ↦ by
      rcases QuotientGroup.mk_surjective q₁ with ⟨x, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨y, rfl⟩
      simp only [← QuotientGroup.mk_mul, QuotientGroup.lift_mk, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, map_mul] }

private def zmodTwoHomLeEquivQuot [CharZero A] (m : ℕ) :
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) // localArtinConductor χ ≤ m} ≃
      (TauCeti.unitFiltration A 0 ⧸
        (TauCeti.unitFiltration A m).subgroupOf (TauCeti.unitFiltration A 0) →*
          Multiplicative (ZMod 2)) where
  toFun χ := QuotientGroup.lift _ χ.1
    ((localArtinConductor_le_iff_subgroupOf_le_ker two_ne_zero mul_zmod_two_sq_eq_one χ.1 m).mp χ.2)
  invFun ψ := ⟨ψ.comp (QuotientGroup.mk' _),
    (localArtinConductor_le_iff_subgroupOf_le_ker two_ne_zero mul_zmod_two_sq_eq_one _ m).mpr
      fun x hx ↦ by
        change ψ (QuotientGroup.mk' _ x) = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
  left_inv χ := by ext x; rfl
  right_inv ψ := by
    refine MonoidHom.ext fun q ↦ ?_
    rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
    rfl

private lemma unitQuot_card_eq_two_pow (hk : Nat.card 𝓀[A] = 2) (n : ℕ) :
    Nat.card (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A (n + 1)).subgroupOf (TauCeti.unitFiltration A 0)) = 2 ^ n := by
  have h10 : TauCeti.unitFiltration A 1 = TauCeti.unitFiltration A 0 :=
    (TauCeti.unitFiltration_one_eq_unitFiltration_zero_iff (K := A)).mpr hk
  rw [Nat.card_congr (unitQuotZeroEquivOne (A := A) n h10).toEquiv]
  simpa using TauCeti.natCard_unitFiltration_succ_quotient_add_succ (K := A) 0 n |>.trans
    (by rw [hk])

private lemma exists_unit_sq_notMem_unitFiltration_three [TauCeti.FinitePadicExtension A 2]
    (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    ∃ u : TauCeti.unitFiltration A 0,
      (u : Aˣ) ^ 2 ∉ TauCeti.unitFiltration A 3 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[A]
  have hπm : π ∈ 𝓂[A] := by rw [hπ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self π
  have hu_unit : IsUnit (1 + π) := by
    simpa only [sub_neg_eq_add] using
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        ((IsLocalRing.mem_maximalIdeal _).mp (neg_mem hπm))
  let u₀ : 𝒪[A]ˣ := hu_unit.unit
  have hu₀_spec : (u₀ : 𝒪[A]) = 1 + π := hu_unit.unit_spec
  let u₁ : Aˣ := Units.map (Subring.subtype 𝒪[A]).toMonoidHom u₀
  have hu₁ : u₁ ∈ TauCeti.unitFiltration A 1 :=
    (TauCeti.mem_unitFiltration_succ_congr 0 u₀).mpr (by
      rw [pow_one, hu₀_spec, add_sub_cancel_left]
      exact hπm)
  have hu₀_mem : u₁ ∈ TauCeti.unitFiltration A 0 :=
    TauCeti.unitFiltration_antitone (Nat.zero_le 1) hu₁
  refine ⟨⟨u₁, hu₀_mem⟩, ?_⟩
  change u₁ ^ 2 ∉ TauCeti.unitFiltration A 3
  rw [show u₁ ^ 2 = Units.map (Subring.subtype 𝒪[A]).toMonoidHom (u₀ ^ 2) by simp [u₁],
    TauCeti.mem_unitFiltration_succ_congr 2 (u₀ ^ 2)]
  have h2_span : Ideal.span {(2 : 𝒪[A])} = 𝓂[A] ^ 2 := by
    have hv := TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := A) (p := 2)
    rw [he] at hv
    have hs := TauCeti.span_natCast_eq_maximalIdeal_pow A 2 two_ne_zero
    rw [← hv] at hs
    simpa using hs
  have h2_mem : (2 : 𝒪[A]) ∈ 𝓂[A] ^ 2 := by
    rw [← h2_span]
    exact Ideal.mem_span_singleton_self 2
  have h2π_mem : 2 * π ∈ 𝓂[A] ^ 3 := by
    have := Ideal.mul_mem_mul h2_mem hπm
    simpa [pow_succ] using this
  have hπ2_not : π ^ 2 ∉ 𝓂[A] ^ 3 := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hmul : π ^ 2 * 1 = π ^ 2 * (π * r) := by
      calc π ^ 2 * 1 = π ^ 2 := mul_one _
        _ = π ^ 3 * r := hr
        _ = π ^ 2 * (π * r) := by ring
    have h1 : 1 = π * r := mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) hmul
    exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, h1.symm⟩)
  intro hmem
  have hdiff : ((u₀ ^ 2 : 𝒪[A]ˣ) : 𝒪[A]) - 1 = 2 * π + π ^ 2 := by
    rw [Units.val_pow_eq_pow_val, hu₀_spec]
    ring
  rw [hdiff] at hmem
  exact hπ2_not (by simpa using (𝓂[A] ^ 3).sub_mem hmem h2π_mem)

private lemma unitFiltrationZero_pow_four_mem_unitFiltration_four [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2)
    (v : TauCeti.unitFiltration A 0) :
    (v : Aˣ) ^ 4 ∈ TauCeti.unitFiltration A 4 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  have h10 : TauCeti.unitFiltration A 1 = TauCeti.unitFiltration A 0 :=
    (TauCeti.unitFiltration_one_eq_unitFiltration_zero_iff (K := A)).mpr hk
  have hv1 : (v : Aˣ) ∈ TauCeti.unitFiltration A 1 := h10.symm ▸ v.2
  let w : 𝒪[A]ˣ := TauCeti.unitFiltrationToIntegerUnits 1 ⟨v.1, hv1⟩
  have hw_sub : Units.map (Subring.subtype 𝒪[A]).toMonoidHom w = v.1 :=
    TauCeti.unitsMap_subtype_unitFiltrationToIntegerUnits 1 ⟨v.1, hv1⟩
  have hw_mem : (w : 𝒪[A]) - 1 ∈ 𝓂[A] := by
    have h := (TauCeti.mem_unitFiltration_succ_congr 0 w).mp (hw_sub ▸ hv1)
    simpa using h
  set z : 𝒪[A] := (w : 𝒪[A]) - 1
  have hw_eq : (w : 𝒪[A]) = 1 + z := by simp [z]
  have h2_span : Ideal.span {(2 : 𝒪[A])} = 𝓂[A] ^ 2 := by
    have hv := TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := A) (p := 2)
    rw [he] at hv
    have hs := TauCeti.span_natCast_eq_maximalIdeal_pow A 2 two_ne_zero
    rw [← hv] at hs
    simpa using hs
  have h2_mem : (2 : 𝒪[A]) ∈ 𝓂[A] ^ 2 := by
    rw [← h2_span]
    exact Ideal.mem_span_singleton_self 2
  have h4_mem : (4 : 𝒪[A]) ∈ 𝓂[A] ^ 4 := by
    have h := Ideal.mul_mem_mul h2_mem h2_mem
    simpa [show (2 : 𝒪[A]) * 2 = 4 by norm_num, ← pow_add] using h
  have h6z2_mem : (6 : 𝒪[A]) * z ^ 2 ∈ 𝓂[A] ^ 4 := by
    have hz2 : z ^ 2 ∈ 𝓂[A] ^ 2 := Ideal.pow_mem_pow hw_mem 2
    have h6 : (6 : 𝒪[A]) ∈ 𝓂[A] ^ 2 := by
      rw [show (6 : 𝒪[A]) = 3 * 2 by norm_num]
      exact (𝓂[A] ^ 2).mul_mem_left 3 h2_mem
    simpa [← pow_add] using Ideal.mul_mem_mul h6 hz2
  have hz4_mem : z ^ 4 ∈ 𝓂[A] ^ 4 := Ideal.pow_mem_pow hw_mem 4
  have h4z_mem : 4 * z ∈ 𝓂[A] ^ 4 := (𝓂[A] ^ 4).mul_mem_right z h4_mem
  have h4z3_mem : 4 * z ^ 3 ∈ 𝓂[A] ^ 4 := (𝓂[A] ^ 4).mul_mem_right (z ^ 3) h4_mem
  rw [← hw_sub, ← map_pow, TauCeti.mem_unitFiltration_succ_congr 3 (w ^ 4)]
  have hexp : ((w ^ 4 : 𝒪[A]ˣ) : 𝒪[A]) - 1 = 4 * z + 6 * z ^ 2 + 4 * z ^ 3 + z ^ 4 := by
    rw [Units.val_pow_eq_pow_val, hw_eq]
    ring
  rw [hexp]
  exact (𝓂[A] ^ 4).add_mem ((𝓂[A] ^ 4).add_mem ((𝓂[A] ^ 4).add_mem h4z_mem h6z2_mem) h4z3_mem)
    hz4_mem

/-- For a ramified dyadic local field $A$ with residue field of order $2$ and absolute ramification
index $2$, there are exactly $8$ quadratic characters $\mathcal{U}_A \to \mathbb{Z}/2\mathbb{Z}$
(`thesis.tex`, lines 652, 661–664). -/
theorem natCard_unitFiltrationZero_hom_zmodTwo_of_ramified_dyadic
    [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) = 8 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[A]
  have hA_card : Nat.card (Aˣ →* Multiplicative (ZMod 2)) = 16 := by
    rw [natCard_hom_zmodTwo_eq_quot_range, TauCeti.card_squareClasses two_ne_zero,
      ← TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := A) (p := 2), hk, he]
    norm_num
  have hsplit : Nat.card (Aˣ →* Multiplicative (ZMod 2)) =
      2 * Nat.card (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) := by
    let e := (MulEquiv.monoidHomCongrLeft (unitsEquivProdUnitZero (A := A) hπ)
      (N := Multiplicative (ZMod 2))).toEquiv.trans
      (prodHomEquiv (Multiplicative ℤ) (TauCeti.unitFiltration A 0) (Multiplicative (ZMod 2)))
    rw [Nat.card_congr e, Nat.card_prod, natCard_multInt_hom_zmodTwo]
  omega

/-- Every quadratic character on $\mathcal{U}_A$ of a ramified dyadic local field with
$e(A/\mathbb{Q}_2) = 2$ has local Artin conductor $\le 5$ (`thesis.tex`, lines 652, 661–664). -/
theorem localArtinConductor_le_five_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (he : TauCeti.absoluteRamificationIndex A 2 = 2)
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localArtinConductor χ ≤ 5 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  have h5 : TauCeti.unitFiltration A 5 ≤ (powMonoidHom 2 : Aˣ →* Aˣ).range := by
    have hv := TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := A) (p := 2)
    rw [he] at hv
    have hle := TauCeti.unitFiltration_le_range_powMonoidHom_two (K := A) two_ne_zero
    rwa [← hv] at hle
  refine (localArtinConductor_le_iff_zmod χ 5).mpr fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := h5 hu
  have hx' : x ^ 2 = u := hx
  have hu0 : u ∈ TauCeti.unitFiltration A 0 := TauCeti.unitFiltration_antitone (Nat.zero_le 5) hu
  have hval_u : ValuativeRel.valuation A (u : A) = 1 :=
    (TauCeti.mem_unitFiltration_zero u).mp hu0
  have hval_pow : ValuativeRel.valuation A (x : A) ^ 2 = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hx']
    exact hval_u
  have hval_x : ValuativeRel.valuation A (x : A) = 1 := by
    rcases lt_trichotomy (ValuativeRel.valuation A (x : A)) 1 with hlt | heq | hgt
    · exact False.elim ((pow_lt_one₀ zero_le hlt two_ne_zero).ne hval_pow)
    · exact heq
    · exact False.elim ((one_lt_pow₀ hgt two_ne_zero).ne' hval_pow)
  have hx0 : x ∈ TauCeti.unitFiltration A 0 := (TauCeti.mem_unitFiltration_zero x).mpr hval_x
  have hsub :
      (⟨u, hu0⟩ : TauCeti.unitFiltration A 0) = (⟨x, hx0⟩ : TauCeti.unitFiltration A 0) ^ 2 :=
    Subtype.ext hx'.symm
  rw [hsub, map_pow]
  exact mul_zmod_two_sq_eq_one _

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $0$ is $1$. -/
theorem natCard_localArtinConductor_le_zero_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2] :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 0} = 1 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  rw [Nat.card_congr (zmodTwoHomLeEquivQuot (A := A) 0)]
  have hsub : Subsingleton (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 0).subgroupOf (TauCeti.unitFiltration A 0)) := by
    refine ⟨fun a b ↦ ?_⟩
    rcases QuotientGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientGroup.mk_surjective b with ⟨y, rfl⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact (TauCeti.unitFiltration A 0).mul_mem ((TauCeti.unitFiltration A 0).inv_mem x.2) y.2
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g ↦ ?_⟩, ⟨1⟩⟩
  refine MonoidHom.ext fun x ↦ ?_
  have hx : x = 1 := hsub.elim x 1
  rw [hx, map_one, map_one]

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $\le 1$ is $1$. -/
theorem natCard_localArtinConductor_le_one_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 1} = 1 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  rw [Nat.card_congr (zmodTwoHomLeEquivQuot (A := A) 1)]
  have h10 : TauCeti.unitFiltration A 1 = TauCeti.unitFiltration A 0 :=
    (TauCeti.unitFiltration_one_eq_unitFiltration_zero_iff (K := A)).mpr hk
  have hsub : Subsingleton (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 1).subgroupOf (TauCeti.unitFiltration A 0)) := by
    refine ⟨fun a b ↦ ?_⟩
    rcases QuotientGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientGroup.mk_surjective b with ⟨y, rfl⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, h10]
    exact (TauCeti.unitFiltration A 0).mul_mem ((TauCeti.unitFiltration A 0).inv_mem x.2) y.2
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g ↦ ?_⟩, ⟨1⟩⟩
  refine MonoidHom.ext fun x ↦ ?_
  have hx : x = 1 := hsub.elim x 1
  rw [hx, map_one, map_one]

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $\le 2$ is $2$. -/
theorem natCard_localArtinConductor_le_two_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 2} = 2 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  rw [Nat.card_congr (zmodTwoHomLeEquivQuot (A := A) 2)]
  have hcard : Nat.card (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 2).subgroupOf (TauCeti.unitFiltration A 0)) = 2 := by
    simpa using unitQuot_card_eq_two_pow hk 1
  have _ : Finite (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 2).subgroupOf (TauCeti.unitFiltration A 0)) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (TauCeti.unitFiltration A 0 ⧸
    (TauCeti.unitFiltration A 2).subgroupOf (TauCeti.unitFiltration A 0))
  rw [natCard_hom_zmodTwo_eq_of_sq_eq_one _ (fun x ↦ by
    have hpow := pow_card_eq_one (x := x)
    rwa [← Nat.card_eq_fintype_card, hcard] at hpow), hcard]

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $\le 3$ is $2$. -/
theorem natCard_localArtinConductor_le_three_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 3} = 2 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  rw [Nat.card_congr (zmodTwoHomLeEquivQuot (A := A) 3)]
  have hcard : Nat.card (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0)) = 4 := by
    simpa using unitQuot_card_eq_two_pow hk 2
  have _ : Finite (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0)) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (TauCeti.unitFiltration A 0 ⧸
    (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0))
  have hpow4 : ∀ x : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0), x ^ 4 = 1 := by
    intro x
    have hpow := pow_card_eq_one (x := x)
    rwa [← Nat.card_eq_fintype_card, hcard] at hpow
  obtain ⟨u, hu⟩ := exists_unit_sq_notMem_unitFiltration_three (A := A) he
  have hq : (QuotientGroup.mk u : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0)) ^ 2 ≠ 1 := by
    change (QuotientGroup.mk (u ^ 2) : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 3).subgroupOf (TauCeti.unitFiltration A 0)) ≠ 1
    rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hu
  rw [natCard_hom_zmodTwo_of_pow_four _ hpow4 ⟨_, hq⟩ (Or.inl hcard), hcard]

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $\le 4$ is $4$. -/
theorem natCard_localArtinConductor_le_four_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 4} = 4 := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  rw [Nat.card_congr (zmodTwoHomLeEquivQuot (A := A) 4)]
  have hcard : Nat.card (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0)) = 8 := by
    simpa using unitQuot_card_eq_two_pow hk 3
  have _ : Finite (TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0)) :=
    Nat.finite_of_card_ne_zero (by omega)
  have hpow4 : ∀ x : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0), x ^ 4 = 1 := by
    intro x
    rcases QuotientGroup.mk_surjective x with ⟨v, rfl⟩
    change (QuotientGroup.mk (v ^ 4) : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0)) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact unitFiltrationZero_pow_four_mem_unitFiltration_four hk he v
  obtain ⟨u, hu⟩ := exists_unit_sq_notMem_unitFiltration_three (A := A) he
  have hq : (QuotientGroup.mk u : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0)) ^ 2 ≠ 1 := by
    change (QuotientGroup.mk (u ^ 2) : TauCeti.unitFiltration A 0 ⧸
      (TauCeti.unitFiltration A 4).subgroupOf (TauCeti.unitFiltration A 0)) ≠ 1
    rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    intro h4
    exact hu (TauCeti.unitFiltration_antitone (by decide : 3 ≤ 4) h4)
  rw [natCard_hom_zmodTwo_of_pow_four _ hpow4 ⟨_, hq⟩ (Or.inr hcard), hcard]

/-- Number of quadratic characters on $\mathcal{U}_A$ with conductor $\le 5$ is $8$. -/
theorem natCard_localArtinConductor_le_five_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 5} = 8 := by
  let e : {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ 5} ≃ (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :=
    { toFun := Subtype.val
      invFun := fun χ ↦ ⟨χ, localArtinConductor_le_five_of_ramified_dyadic he χ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]
  exact natCard_unitFiltrationZero_hom_zmodTwo_of_ramified_dyadic hk he

private lemma natCard_localArtinConductor_le_succ_eq [TauCeti.FinitePadicExtension A 2] (m : ℕ) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ ≤ m + 1} =
      Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
          localArtinConductor χ ≤ m} +
        Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
          localArtinConductor χ = m + 1} := by
  have _ := TauCeti.FinitePadicExtension.charZero A 2
  classical
  let e : {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ ≤ m + 1} ≃
      {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) // localArtinConductor χ ≤ m} ⊕
      {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ = m + 1} :=
    { toFun := fun ⟨χ, h⟩ ↦
        if hm : localArtinConductor χ ≤ m then Sum.inl ⟨χ, hm⟩
        else Sum.inr ⟨χ, by omega⟩
      invFun := Sum.elim (fun ⟨χ, h⟩ ↦ ⟨χ, Nat.le_succ_of_le h⟩) (fun ⟨χ, h⟩ ↦ ⟨χ, h.le⟩)
      left_inv := fun ⟨χ, h⟩ ↦ by
        by_cases hm : localArtinConductor χ ≤ m <;> simp [hm]
      right_inv := by
        rintro (⟨χ, h⟩ | ⟨χ, h⟩)
        · simp [h]
        · have hnot : ¬ localArtinConductor χ ≤ m := by omega
          simp [hnot] }
  rw [Nat.card_congr e, Nat.card_sum]

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $0$ is $1$. -/
theorem natCard_localArtinConductor_eq_zero_of_ramified_dyadic
    [TauCeti.FinitePadicExtension A 2] :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 0} = 1 := by
  let e : {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 0} ≃
      {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
        localArtinConductor χ ≤ 0} :=
    Equiv.subtypeEquivRight fun _ ↦ Nat.le_zero.symm
  rw [Nat.card_congr e]
  exact natCard_localArtinConductor_le_zero_of_ramified_dyadic

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $1$ is $0$. -/
theorem natCard_localArtinConductor_eq_one_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 1} = 0 := by
  have h := natCard_localArtinConductor_le_succ_eq (A := A) 0
  rw [show (0 + 1 : ℕ) = 1 from rfl, natCard_localArtinConductor_le_zero_of_ramified_dyadic,
    natCard_localArtinConductor_le_one_of_ramified_dyadic hk] at h
  omega

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $2$ is $1$. -/
theorem natCard_localArtinConductor_eq_two_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 2} = 1 := by
  have h := natCard_localArtinConductor_le_succ_eq (A := A) 1
  rw [show (1 + 1 : ℕ) = 2 from rfl, natCard_localArtinConductor_le_one_of_ramified_dyadic hk,
    natCard_localArtinConductor_le_two_of_ramified_dyadic hk] at h
  omega

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $3$ is $0$. -/
theorem natCard_localArtinConductor_eq_three_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 3} = 0 := by
  have h := natCard_localArtinConductor_le_succ_eq (A := A) 2
  rw [show (2 + 1 : ℕ) = 3 from rfl, natCard_localArtinConductor_le_two_of_ramified_dyadic hk,
    natCard_localArtinConductor_le_three_of_ramified_dyadic hk he] at h
  omega

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $4$ is $2$. -/
theorem natCard_localArtinConductor_eq_four_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 4} = 2 := by
  have h := natCard_localArtinConductor_le_succ_eq (A := A) 3
  rw [show (3 + 1 : ℕ) = 4 from rfl, natCard_localArtinConductor_le_three_of_ramified_dyadic hk he,
    natCard_localArtinConductor_le_four_of_ramified_dyadic hk he] at h
  omega

/-- Exact count of quadratic characters on $\mathcal{U}_A$ with conductor $5$ is $4$. -/
theorem natCard_localArtinConductor_eq_five_of_ramified_dyadic [TauCeti.FinitePadicExtension A 2]
    (hk : Nat.card 𝓀[A] = 2) (he : TauCeti.absoluteRamificationIndex A 2 = 2) :
    Nat.card {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2) //
      localArtinConductor χ = 5} = 4 := by
  have h := natCard_localArtinConductor_le_succ_eq (A := A) 4
  rw [show (4 + 1 : ℕ) = 5 from rfl, natCard_localArtinConductor_le_four_of_ramified_dyadic hk he,
    natCard_localArtinConductor_le_five_of_ramified_dyadic hk he] at h
  omega

end RamifiedDyadicLocal

/-! ### Global ramified-$2$ local factor formula (`thesis.tex:652, 661–664`) -/

section GlobalRamifiedTwo

private lemma liesOver_span_two_of_mem {K : Type*} [Field K] {v : HeightOneSpectrum (𝓞 K)}
    (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  have hprime : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hle : Ideal.span {(2 : ℤ)} ≤ v.asIdeal.under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_ofNat]
    exact hv
  exact ⟨hmax.eq_of_le hprime.ne_top hle⟩

/-- In a quadratic number field $K$, any prime $v$ above $2$ with ramification index $2$ has
inertia degree $1$. -/
theorem inertiaDeg_eq_one_of_ramified_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 2) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_two_of_mem hv
  let _ : Fintype ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) (𝓞 K)).fintype
  have hsum : ∑ q : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = 2 := by
    rw [Ideal.sum_ramification_inertia_eq_finrank, (IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K).symm, hK]
  have hmem : v.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) := ⟨v.isPrime, hv_lies⟩
  have hle : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ 2 := by
    calc v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
        ≤ ∑ q : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K),
            q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
          let f : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) → ℕ :=
            fun q ↦ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ
          exact Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ ⟨v.asIdeal, hmem⟩)
      _ = 2 := hsum
  have hf_pos : 0 < v.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos (R := ℤ) (q := v.asIdeal)
  rw [hram] at hle
  omega

/-- In a quadratic number field $K$, any prime $v$ above $2$ with ramification index $2$ has
absolute norm $2$. -/
theorem absNorm_eq_two_of_ramified_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 2) :
    Ideal.absNorm v.asIdeal = 2 := by
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_two_of_mem hv
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := inertiaDeg_eq_one_of_ramified_two hK hv hram
  rw [← Ideal.pow_inertiaDeg 2 v.asIdeal, hf, pow_one]

/-- **Local Euler factor at a ramified dyadic prime** (`thesis.tex`, lines 652, 661–664), expressed
in terms of $N(\mathfrak{p})$: $g_{\mathfrak{p}}(s) = 1 + N(\mathfrak{p})^{-2s} +
2 N(\mathfrak{p})^{-4s} + 4 N(\mathfrak{p})^{-5s}$. -/
theorem localFactor_of_ramified_two_absNorm {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 2) (s : ℂ) :
    localFactor v s =
      1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s) +
        2 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-4 * s) +
        4 * (Ideal.absNorm v.asIdeal : ℂ) ^ (-5 * s) := by
  let A := v.adicCompletion K
  have _ : CharZero A :=
    charZero_of_injective_algebraMap (algebraMap K A).injective
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_two_of_mem hv
  have hnorm : Ideal.absNorm v.asIdeal = 2 := absNorm_eq_two_of_ramified_two hK hv hram
  have hk : Nat.card 𝓀[A] = 2 := by
    rw [v.natCard_residueField_adicCompletion_eq_absNorm, hnorm]
  have hchar : CharP 𝓀[A] 2 := by
    have hdvd : ringChar 𝓀[A] ∣ 2 :=
      (v.ringChar_residueField_adicCompletion_dvd_iff (K := K) (n := 2)).mpr hv
    have hrc : (ringChar 𝓀[A]).Prime := CharP.prime_ringChar 𝓀[A]
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hrc.ne_one) ▸ ringChar.charP 𝓀[A]
  let _ : TauCeti.FinitePadicExtension A 2 := TauCeti.finitePadicExtensionOfCharZero A 2
  have he : TauCeti.absoluteRamificationIndex A 2 = 2 := by
    have hmap : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) =
        Ideal.span {((2 : ℕ) : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton, map_ofNat, Nat.cast_ofNat]
    have hne : (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
      rw [hmap, Nat.cast_ofNat, ne_eq, Ideal.span_singleton_eq_bot]
      exact two_ne_zero
    rw [TauCeti.absoluteRamificationIndex_eq_natCastValuation (K := A) (p := 2),
      v.natCastValuation_completion_eq_multiplicity_span 2 two_ne_zero, ← hmap,
      ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(2 : ℤ)}) v.asIdeal hne,
      hram]
  let X := TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)
  let _ := Fintype.ofFinite X
  have hle5 : ∀ χ : X, localArtinConductor χ ≤ 5 :=
    localArtinConductor_le_five_of_ramified_dyadic he
  rw [localFactor_def, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset X)) (t := Finset.range 6)
    (g := fun χ : X ↦ localArtinConductor χ)
    (f := fun χ : X ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s))
    (fun χ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle5 χ)))]
  have hfib : ∀ m : ℕ,
      (∑ χ ∈ Finset.univ.filter (fun χ : X ↦ localArtinConductor χ = m),
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s)) =
        (Nat.card {χ : X // localArtinConductor χ = m} : ℂ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(m : ℂ) * s) := by
    intro m
    have hcongr : ∑ χ ∈ Finset.univ.filter (fun χ : X ↦ localArtinConductor χ = m),
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) =
        ∑ _χ ∈ Finset.univ.filter (fun χ : X ↦ localArtinConductor χ = m),
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(m : ℂ) * s) :=
      Finset.sum_congr rfl fun χ hχ ↦ by
        rw [(Finset.mem_filter.mp hχ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp_rw [hfib]
  have h0 := natCard_localArtinConductor_eq_zero_of_ramified_dyadic (A := A)
  have h1 := natCard_localArtinConductor_eq_one_of_ramified_dyadic (A := A) hk
  have h2 := natCard_localArtinConductor_eq_two_of_ramified_dyadic (A := A) hk
  have h3 := natCard_localArtinConductor_eq_three_of_ramified_dyadic (A := A) hk he
  have h4 := natCard_localArtinConductor_eq_four_of_ramified_dyadic (A := A) hk he
  have h5 := natCard_localArtinConductor_eq_five_of_ramified_dyadic (A := A) hk he
  change (Nat.card {χ : X // localArtinConductor χ = 0}) = 1 at h0
  change (Nat.card {χ : X // localArtinConductor χ = 1}) = 0 at h1
  change (Nat.card {χ : X // localArtinConductor χ = 2}) = 1 at h2
  change (Nat.card {χ : X // localArtinConductor χ = 3}) = 0 at h3
  change (Nat.card {χ : X // localArtinConductor χ = 4}) = 2 at h4
  change (Nat.card {χ : X // localArtinConductor χ = 5}) = 4 at h5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h0, h1, h2, h3, h4, h5]
  norm_num [Complex.cpow_zero]

/-- **Local Euler factor at a ramified dyadic prime** (`thesis.tex`, lines 652, 661–664):
$g_{\mathfrak{p}}(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$. -/
theorem localFactor_of_ramified_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hram : v.asIdeal.ramificationIdx ℤ = 2) (s : ℂ) :
    localFactor v s =
      1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) := by
  rw [localFactor_of_ramified_two_absNorm hK hv hram s, absNorm_eq_two_of_ramified_two hK hv hram]
  norm_num

/-- In any quadratic number field in which $2$ ramifies, there is a unique prime ideal $v$ above
$2$. -/
theorem existsUnique_prime_above_two_of_mem_ramifiedPrimes {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h2 : 2 ∈ NumberField.ramifiedPrimes K) :
    ∃! v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal := by
  have h1 : ((Ideal.span {(2 : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1 :=
    NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK h2
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp h1
  have hmem : P ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) := hP ▸ Set.mem_singleton P
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : ℤ) ∈ P.under ℤ := by
      rw [← hmem.2.over]
      exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    rw [hbot] at h2mem
    simp at h2mem
  let v₀ : HeightOneSpectrum (𝓞 K) := ⟨P, hmem.1, hP_ne_bot⟩
  have hv₀_mem : (2 : 𝓞 K) ∈ v₀.asIdeal := by
    have h2mem : (2 : ℤ) ∈ P.under ℤ := by
      rw [← hmem.2.over]
      exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    simpa only [Ideal.mem_comap, map_ofNat] using h2mem
  refine ⟨v₀, hv₀_mem, fun v hv ↦ ?_⟩
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_two_of_mem hv
  have hv_mem : v.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) := ⟨v.isPrime, hv_lies⟩
  rw [hP, Set.mem_singleton_iff] at hv_mem
  exact HeightOneSpectrum.ext hv_mem

/-- In any quadratic number field in which $2$ ramifies, the prime above $2$ has ramification index
$2$. -/
theorem ramificationIdx_eq_two_of_mem_ramifiedPrimes_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h2 : 2 ∈ NumberField.ramifiedPrimes K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ = 2 := by
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_two_of_mem hv
  exact NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hK h2 v.asIdeal

/-- In any quadratic number field in which $2$ ramifies, any prime $v$ above $2$ has local factor
$g_v(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$. -/
theorem localFactor_of_mem_ramifiedPrimes_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h2 : 2 ∈ NumberField.ramifiedPrimes K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal) (s : ℂ) :
    localFactor v s =
      1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) :=
  localFactor_of_ramified_two hK hv
    (ramificationIdx_eq_two_of_mem_ramifiedPrimes_two hK h2 hv) s

end GlobalRamifiedTwo

/-! ### Instantiation on $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$ (`thesis.tex:661–664`) -/

section ConcreteQuadraticFields

scoped instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

scoped instance instFactNotIsSquareNegTwoRat : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

private lemma two_mem_ramifiedPrimes_of_omega_sq {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {d : ℤ} (hsf : Squarefree d)
    (hd2 : (2 : ℤ) ∣ TauCeti.Multiquadratic.fundamentalDiscriminant d) {z : K}
    (hz2 : z ^ 2 = (d : K)) (hzQ : z ∉ Set.range (algebraMap ℚ K)) :
    2 ∈ NumberField.ramifiedPrimes K := by
  have _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨θ, hmin, hgen⟩ := NumberField.exists_gen_of_sq_eq_intCast hz2 hzQ
  exact (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant hmin hgen hsf
    Nat.prime_two).mpr hd2

/-- The prime $2$ ramifies in $\mathbb{Q}(i) = \mathrm{QuadraticAlgebra}\ \mathbb{Q}\ (-1)\ 0$. -/
theorem two_mem_ramifiedPrimes_gaussian :
    2 ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (-1 : ℚ) 0) := by
  let K := QuadraticAlgebra ℚ (-1 : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hsf : Squarefree (-1 : ℤ) := (IsUnit.neg isUnit_one).squarefree
  have hd2 : (2 : ℤ) ∣ TauCeti.Multiquadratic.fundamentalDiscriminant (-1) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
    decide
  have hsq : (QuadraticAlgebra.omega : K) ^ 2 = ((-1 : ℤ) : K) := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero]
    rw [← map_intCast (algebraMap ℚ K), Algebra.algebraMap_eq_smul_one]
    simp
  have hnotQ : (QuadraticAlgebra.omega : K) ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨r, hr⟩
    rw [Algebra.algebraMap_eq_smul_one] at hr
    have him := congrArg QuadraticAlgebra.im hr
    rw [QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one, smul_zero,
      QuadraticAlgebra.im_omega] at him
    exact zero_ne_one him
  exact two_mem_ramifiedPrimes_of_omega_sq hK hsf hd2 hsq hnotQ

/-- In $\mathbb{Q}(i)$, there is a unique prime $v$ above $2$. -/
theorem gaussian_existsUnique_prime_above_two :
    ∃! v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)),
      (2 : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ∈ v.asIdeal :=
  existsUnique_prime_above_two_of_mem_ramifiedPrimes
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_gaussian

/-- Every prime $v$ above $2$ in $\mathbb{Q}(i)$ has ramification index $2$. -/
theorem gaussian_ramificationIdx_above_two
    {v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))}
    (hv : (2 : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ∈ v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ = 2 :=
  ramificationIdx_eq_two_of_mem_ramifiedPrimes_two
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_gaussian hv

/-- Local Euler factor at the unique prime above $2$ in $\mathbb{Q}(i)$ (`thesis.tex`, line 664):
$g_{1+i}(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$. -/
theorem gaussian_localFactor_above_two
    {v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))}
    (hv : (2 : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ∈ v.asIdeal) (s : ℂ) :
    localFactor v s =
      1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) :=
  localFactor_of_mem_ramifiedPrimes_two
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_gaussian hv s

/-- Combined unique prime, ramification index, and local factor statement for $\mathbb{Q}(i)$
(`thesis.tex`, lines 652, 664). -/
theorem gaussian_ramified_two_localFactor :
    ∃! v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)),
      (2 : 𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0)) ∈ v.asIdeal ∧
        v.asIdeal.ramificationIdx ℤ = 2 ∧
        ∀ s : ℂ, localFactor v s =
          1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) := by
  obtain ⟨v, hv, huniq⟩ := gaussian_existsUnique_prime_above_two
  exact ⟨v, ⟨hv, gaussian_ramificationIdx_above_two hv, gaussian_localFactor_above_two hv⟩,
    fun w hw ↦ huniq w hw.1⟩

/-- The prime $2$ ramifies in
$\mathbb{Q}(\sqrt{-2}) = \mathrm{QuadraticAlgebra}\ \mathbb{Q}\ (-2)\ 0$. -/
theorem two_mem_ramifiedPrimes_sqrtNegTwo :
    2 ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (-2 : ℚ) 0) := by
  let K := QuadraticAlgebra ℚ (-2 : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hsf : Squarefree (-2 : ℤ) := fun x hx ↦ Int.prime_two.squarefree x (dvd_neg.mp hx)
  have hd2 : (2 : ℤ) ∣ TauCeti.Multiquadratic.fundamentalDiscriminant (-2) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide)]
    decide
  have hsq : (QuadraticAlgebra.omega : K) ^ 2 = ((-2 : ℤ) : K) := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero]
    rw [← map_intCast (algebraMap ℚ K), Algebra.algebraMap_eq_smul_one]
    simp
  have hnotQ : (QuadraticAlgebra.omega : K) ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨r, hr⟩
    rw [Algebra.algebraMap_eq_smul_one] at hr
    have him := congrArg QuadraticAlgebra.im hr
    rw [QuadraticAlgebra.im_smul, QuadraticAlgebra.im_one, smul_zero,
      QuadraticAlgebra.im_omega] at him
    exact zero_ne_one him
  exact two_mem_ramifiedPrimes_of_omega_sq hK hsf hd2 hsq hnotQ

/-- In $\mathbb{Q}(\sqrt{-2})$, there is a unique prime $v$ above $2$. -/
theorem sqrtNegTwo_existsUnique_prime_above_two :
    ∃! v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)),
      (2 : 𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)) ∈ v.asIdeal :=
  existsUnique_prime_above_two_of_mem_ramifiedPrimes
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_sqrtNegTwo

/-- Every prime $v$ above $2$ in $\mathbb{Q}(\sqrt{-2})$ has ramification index $2$. -/
theorem sqrtNegTwo_ramificationIdx_above_two
    {v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0))}
    (hv : (2 : 𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)) ∈ v.asIdeal) :
    v.asIdeal.ramificationIdx ℤ = 2 :=
  ramificationIdx_eq_two_of_mem_ramifiedPrimes_two
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_sqrtNegTwo hv

/-- Local Euler factor at the unique prime above $2$ in $\mathbb{Q}(\sqrt{-2})$ (`thesis.tex`,
lines 661–663): $g_{\sqrt{-2}}(s) = 1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$. -/
theorem sqrtNegTwo_localFactor_above_two
    {v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0))}
    (hv : (2 : 𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)) ∈ v.asIdeal) (s : ℂ) :
    localFactor v s =
      1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) :=
  localFactor_of_mem_ramifiedPrimes_two
    (QuadraticAlgebra.finrank_eq_two _ _) two_mem_ramifiedPrimes_sqrtNegTwo hv s

/-- Combined unique prime, ramification index, and local factor statement for
$\mathbb{Q}(\sqrt{-2})$ (`thesis.tex`, lines 652, 661–663). -/
theorem sqrtNegTwo_ramified_two_localFactor :
    ∃! v : HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)),
      (2 : 𝓞 (QuadraticAlgebra ℚ (-2 : ℚ) 0)) ∈ v.asIdeal ∧
        v.asIdeal.ramificationIdx ℤ = 2 ∧
        ∀ s : ℂ, localFactor v s =
          1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s) := by
  obtain ⟨v, hv, huniq⟩ := sqrtNegTwo_existsUnique_prime_above_two
  exact ⟨v, ⟨hv, sqrtNegTwo_ramificationIdx_above_two hv, sqrtNegTwo_localFactor_above_two hv⟩,
    fun w hw ↦ huniq w hw.1⟩

end ConcreteQuadraticFields

end Papers.arxiv_2109_09848
