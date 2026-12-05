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

public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
public import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup

/-!
# Conductors and Discriminants

This module formalizes Section 6 ("Conductors", first half) of Alexandr Beneš,
*Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`), covering finiteness
and continuity of finite-order local characters, decomposition of global integral-idèle
conductors, Hasse's conductor–discriminant formula for abelian extensions and its quadratic
specialization, and the discriminant tower formula.

## Main results

* `Papers.«arxiv-2109.09848».exists_mem_unitFiltration_map_eq_one_of_pow_eq_one`,
  `Papers.«arxiv-2109.09848».continuous_unitFiltration_monoidHom_zmod`, and
  `Papers.«arxiv-2109.09848».finite_unitFiltration_monoidHom_zmod`: finiteness of the local Artin
  conductor, automatic continuity, and finiteness of `Hom(U_A, ℤ/nℤ)`.
* `Papers.«arxiv-2109.09848».finite_support_localArtinConductor_localComponent`,
  `Papers.«arxiv-2109.09848».integralIdeleConductor_eq_finprod`, and
  `Papers.«arxiv-2109.09848».absIntegralIdeleConductor_eq_finprod`: conductor decomposition for
  continuous characters of `𝕀_K^∞` and finite sums of local characters.
* `Papers.«arxiv-2109.09848».localArtinConductor_localCharOfAbelianGalois`,
  `Papers.«arxiv-2109.09848».relDiscr_eq_finprod_galoisCharConductor`, and
  `Papers.«arxiv-2109.09848».relDiscr_eq_integralIdeleConductor_of_ker_eq`: the global
  conductor–discriminant formula and its specialization to quadratic extensions.
* `Papers.«arxiv-2109.09848».relDiscr_tower_formula`,
  `Papers.«arxiv-2109.09848».natAbs_discr_eq_absNorm_relDiscr_mul`, and
  `Papers.«arxiv-2109.09848».quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul_of_ker_eq`: the
  tower formula for relative and absolute discriminants of quadratic extensions.

## Source correspondence

* Section 6, Lemma (`thesis.tex`, lines 263–265, `\label{finite}`):
  `exists_mem_unitFiltration_map_eq_one_zmod`, `localArtinConductor_le_iff_zmod`,
  `continuous_unitFiltration_monoidHom_zmod`, and `finite_unitFiltration_monoidHom_zmod`.
* Section 6, Theorem (`thesis.tex`, lines 270–272, `\label{sums}`):
  `finite_support_localArtinConductor_localComponent`, `integralIdeleConductor_eq_finprod`,
  `absIntegralIdeleConductor_eq_finprod`, and `integralIdeleConductor_sum_localUnitToDual`.
* Section 6, Theorem (`thesis.tex`, lines 280–286, `\label{disc}`):
  `relDiscr_eq_finprod_galoisCharConductor`, `relDiscr_eq_galoisCharConductor_of_finrank_eq_two`,
  and `relDiscr_eq_integralIdeleConductor_of_ker_eq`.
* Section 6, Theorem (`thesis.tex`, lines 291–297, `\label{discriminant}`):
  `relDiscr_tower_formula`, `natAbs_discr_eq_absNorm_relDiscr_mul`, and
  `quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul_of_ker_eq`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped Topology

/-! ### Lemma `\label{finite}`: finiteness of local Artin conductors -/

section LocalConductorFinite

open ValuativeRel IsNonarchimedeanLocalField

private lemma valuation_eq_one_of_pow_eq_one {A : Type*} [Field A] [ValuativeRel A]
    {n : ℕ} (hn : n ≠ 0) {x : Aˣ} (hx : valuation A ((x ^ n : Aˣ) : A) = 1) :
    valuation A (x : A) = 1 := by
  have hpow : valuation A (x : A) ^ n = 1 := by
    simpa only [Units.val_pow_eq_pow_val, map_pow] using hx
  rcases lt_trichotomy (valuation A (x : A)) 1 with hlt | heq | hgt
  · exact False.elim ((pow_lt_one₀ (zero_le : 0 ≤ valuation A (x : A)) hlt hn).ne hpow)
  · exact heq
  · exact False.elim ((one_lt_pow₀ hgt hn).ne' hpow)

private lemma exists_uniform_unitFiltration_pow_eq_one (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A]
    {n : ℕ} (hn : n ≠ 0) :
    ∃ m : ℕ, ∀ {H : Type*} [Group H], (∀ h : H, h ^ n = 1) →
      ∀ (χ : TauCeti.unitFiltration A 0 →* H) (u : Aˣ) (hu : u ∈ TauCeti.unitFiltration A m),
        χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1 := by
  have hnA : (n : A) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let v := TauCeti.natCastValuation A n hnA
  refine ⟨v + 1 + v, fun hpow χ u hu ↦ ?_⟩
  have hle : TauCeti.unitFiltration A (v + 1 + v) ≤ (powMonoidHom n : Aˣ →* Aˣ).range :=
    TauCeti.unitFiltration_le_range_powMonoidHom hnA fun p hp hpA hpn ↦
      TauCeti.natCastValuation_lt_sub_one_mul_of_lt_of_dvd hnA (Nat.lt_succ_self v) hp hpA hpn
  obtain ⟨x, hx⟩ := hle hu
  have hu0 : u ∈ TauCeti.unitFiltration A 0 :=
    TauCeti.unitFiltration_antitone (Nat.zero_le _) hu
  have hval_u : valuation A (u : A) = 1 := (TauCeti.mem_unitFiltration_zero u).mp hu0
  have hval_pow : valuation A (((x ^ n : Aˣ) : A)) = 1 := by
    have hx' := congrArg (fun z : Aˣ ↦ valuation A (z : A)) hx
    simpa only [powMonoidHom_apply] using hx'.trans hval_u
  have hx0 : x ∈ TauCeti.unitFiltration A 0 := by
    rw [TauCeti.mem_unitFiltration_zero]
    exact valuation_eq_one_of_pow_eq_one hn hval_pow
  have hsub :
      (⟨u, hu0⟩ : TauCeti.unitFiltration A 0) = (⟨x, hx0⟩ : TauCeti.unitFiltration A 0) ^ n := by
    apply Subtype.ext
    simpa only [SubgroupClass.coe_pow, powMonoidHom_apply] using hx.symm
  rw [hsub, map_pow, hpow]

private lemma zmod_pow_eq_one {n : ℕ} (h : Multiplicative (ZMod n)) : h ^ n = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Every character `χ : U_A →* H` into a group of finite exponent `n ≠ 0` over a
characteristic-`0` non-archimedean local field `A` vanishes on some `U_A^{(m)}`
(`thesis.tex`, lines 263–265, Lemma `\label{finite}`). -/
theorem exists_mem_unitFiltration_map_eq_one_of_pow_eq_one {A H : Type*} [Field A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A]
    [Group H] {n : ℕ} (hn : n ≠ 0) (hpow : ∀ h : H, h ^ n = 1)
    (χ : TauCeti.unitFiltration A 0 →* H) :
    ∃ m : ℕ, ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1 := by
  obtain ⟨m, hm⟩ := exists_uniform_unitFiltration_pow_eq_one A hn
  exact ⟨m, fun u hu ↦ hm hpow χ u hu⟩

/-- Every homomorphism `χ : U_A →* Multiplicative (ZMod n)` (`[NeZero n]`) over a
characteristic-`0` non-archimedean local field `A` vanishes on some `U_A^{(m)}`
(`thesis.tex`, lines 263–265, Lemma `\label{finite}`). -/
theorem exists_mem_unitFiltration_map_eq_one_zmod {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] {n : ℕ} [NeZero n]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) :
    ∃ m : ℕ, ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1 :=
  exists_mem_unitFiltration_map_eq_one_of_pow_eq_one (NeZero.ne n) zmod_pow_eq_one χ

/-- A character `χ : U_A →* H` into a group of finite exponent vanishes on `U_A^{(f_χ)}`, where
`f_χ = localArtinConductor χ` (`thesis.tex`, lines 258–265). -/
theorem unitFiltration_localArtinConductor_eq_one {A H : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] [Group H]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ h : H, h ^ n = 1)
    (χ : TauCeti.unitFiltration A 0 →* H) {u : Aˣ}
    (hu : u ∈ TauCeti.unitFiltration A (localArtinConductor χ)) :
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le _) hu⟩ = 1 := by
  have hex : Set.Nonempty {m : ℕ | ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1} :=
    exists_mem_unitFiltration_map_eq_one_of_pow_eq_one hn hpow χ
  rw [localArtinConductor_def] at hu
  exact Nat.sInf_mem hex u hu

/-- A character `χ : U_A →* Multiplicative (ZMod n)` vanishes on `U_A^{(f_χ)}`. -/
theorem unitFiltration_localArtinConductor_eq_one_zmod {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] {n : ℕ} [NeZero n]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) {u : Aˣ}
    (hu : u ∈ TauCeti.unitFiltration A (localArtinConductor χ)) :
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le _) hu⟩ = 1 :=
  unitFiltration_localArtinConductor_eq_one (NeZero.ne n) zmod_pow_eq_one χ hu

/-- Characterization `f_χ ≤ m ↔ U_A^{(m)} ⊆ ker χ` for finite-exponent characters
(`thesis.tex`, lines 258–265). -/
theorem localArtinConductor_le_iff_of_pow_eq_one {A H : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] [Group H]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ h : H, h ^ n = 1)
    (χ : TauCeti.unitFiltration A 0 →* H) (m : ℕ) :
    localArtinConductor χ ≤ m ↔
      ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
        χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1 :=
  localArtinConductor_le_iff_of_exists
    (exists_mem_unitFiltration_map_eq_one_of_pow_eq_one hn hpow χ) m

/-- Characterization `f_χ ≤ m ↔ U_A^{(m)} ⊆ ker χ` for `Multiplicative (ZMod n)` characters. -/
theorem localArtinConductor_le_iff_zmod {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] {n : ℕ} [NeZero n]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) (m : ℕ) :
    localArtinConductor χ ≤ m ↔
      ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
        χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1 :=
  localArtinConductor_le_iff_of_pow_eq_one (NeZero.ne n) zmod_pow_eq_one χ m

/-- Subgroup form of `localArtinConductor_le_iff_zmod`. -/
theorem localArtinConductor_le_iff_subgroupOf_le_ker {A H : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] [Group H]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ h : H, h ^ n = 1)
    (χ : TauCeti.unitFiltration A 0 →* H) (m : ℕ) :
    localArtinConductor χ ≤ m ↔
      (TauCeti.unitFiltration A m).subgroupOf (TauCeti.unitFiltration A 0) ≤ χ.ker := by
  rw [localArtinConductor_le_iff_of_pow_eq_one hn hpow]
  constructor
  · intro h x hx
    exact h x.1 hx
  · intro h u hu
    exact h (x := ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩) hu

/-- A character `χ : U_A →* Multiplicative (ZMod n)` has conductor `0` if and only if it is
trivial. -/
theorem localArtinConductor_eq_zero_iff_zmod {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] {n : ℕ} [NeZero n]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) :
    localArtinConductor χ = 0 ↔ χ = 1 := by
  rw [← Nat.le_zero, localArtinConductor_le_iff_zmod]
  constructor
  · intro h
    ext x
    exact h x.1 x.2
  · rintro rfl u _
    rfl

/-- Any homomorphism `χ : U_A →* H` trivial on some `U_A^{(m)}` is continuous for any topology
on `H`. -/
theorem continuous_of_unitFiltration_le_ker {A H : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Group H] [TopologicalSpace H]
    (χ : TauCeti.unitFiltration A 0 →* H)
    (hex : ∃ m : ℕ, ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1) :
    Continuous χ := by
  obtain ⟨m, hm⟩ := hex
  let K : Subgroup (TauCeti.unitFiltration A 0) :=
    (TauCeti.unitFiltration A m).subgroupOf (TauCeti.unitFiltration A 0)
  have hKopen : IsOpen (K : Set (TauCeti.unitFiltration A 0)) :=
    (TauCeti.isOpen_unitFiltration m).preimage continuous_subtype_val
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y : TauCeti.unitFiltration A 0 ↦ x⁻¹ * y) ⁻¹' (K : Set _), ?_, ?_, ?_⟩
  · intro y hy
    have hxy : χ (x⁻¹ * y) = 1 := hm _ hy
    have hEq : χ y = χ x := by
      calc
        χ y = χ (x * (x⁻¹ * y)) := by simp
        _ = χ x * χ (x⁻¹ * y) := map_mul χ x _
        _ = χ x := by rw [hxy, mul_one]
    rw [Set.mem_preimage, hEq]
    exact hx
  · exact hKopen.preimage (continuous_const.mul continuous_id)
  · simp [K]

/-- Every homomorphism `χ : U_A →* Multiplicative (ZMod n)` over a characteristic-`0`
non-archimedean local field `A` is continuous (`thesis.tex`, lines 263–265). -/
theorem continuous_unitFiltration_monoidHom_zmod {A : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] {n : ℕ} [NeZero n]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) :
    Continuous χ :=
  continuous_of_unitFiltration_le_ker χ (exists_mem_unitFiltration_map_eq_one_zmod χ)

/-- There are only finitely many homomorphisms `U_A →* Multiplicative (ZMod n)` over a
characteristic-`0` non-archimedean local field `A` (`thesis.tex`, lines 263–265). -/
theorem finite_unitFiltration_monoidHom_zmod (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] (n : ℕ) [NeZero n] :
    Finite (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) := by
  obtain ⟨m, hm⟩ := exists_uniform_unitFiltration_pow_eq_one A (NeZero.ne n)
  let K : Subgroup (TauCeti.unitFiltration A 0) :=
    (TauCeti.unitFiltration A m).subgroupOf (TauCeti.unitFiltration A 0)
  have hfinIdx : K.FiniteIndex := by
    rw [← Subgroup.isFiniteRelIndex_iff_finiteIndex]
    exact TauCeti.unitFiltration_isFiniteRelIndex_zero m
  have hfinQ : Finite (TauCeti.unitFiltration A 0 ⧸ K) :=
    Subgroup.finite_quotient_of_finiteIndex
  let liftFn :
      (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) →
        (TauCeti.unitFiltration A 0 ⧸ K →* Multiplicative (ZMod n)) :=
    fun χ ↦ QuotientGroup.lift K χ fun x hx ↦
      hm zmod_pow_eq_one χ x.1 (Subgroup.mem_subgroupOf.mp hx)
  have hinj : Function.Injective liftFn := by
    intro χ₁ χ₂ h
    refine MonoidHom.ext fun x ↦ ?_
    have h1 := DFunLike.congr_fun h (QuotientGroup.mk' K x)
    dsimp only [liftFn] at h1
    exact h1
  exact Finite.of_injective liftFn hinj

scoped instance instFiniteUnitFiltrationMonoidHomZMod (A : Type*) [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [CharZero A] (n : ℕ) [NeZero n] :
    Finite (TauCeti.unitFiltration A 0 →* Multiplicative (ZMod n)) :=
  finite_unitFiltration_monoidHom_zmod A n

end LocalConductorFinite

/-! ### Theorem `\label{sums}`: conductors of continuous integral-idèle characters -/

section IntegralIdeleConductors

/-- Only finitely many finite places have nonzero local Artin conductor for a continuous character
`χ : 𝕀_K^∞ → ℤ/2ℤ` (`thesis.tex`, lines 270–272). -/
theorem finite_support_localArtinConductor_localComponent {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    Set.Finite
      {v : HeightOneSpectrum (𝓞 K) | localArtinConductor (localComponent K v χ) ≠ 0} := by
  have hfin_comp : Set.Finite {v : HeightOneSpectrum (𝓞 K) | localComponent K v χ ≠ 1} := by
    have hopen :
        IsOpen ((χ.toMul ⁻¹' {(1 : Multiplicative (ZMod 2))}) : Set (integralIdeles K)) :=
      χ.toMul.continuous.isOpen_preimage _ (isOpen_discrete _)
    have hnhds0 : (χ.toMul ⁻¹' {(1 : Multiplicative (ZMod 2))}) ∈ 𝓝 (1 : integralIdeles K) :=
      hopen.mem_nhds (by simp)
    rw [nhds_subtype_eq_comap] at hnhds0
    obtain ⟨N, hN, hNsub⟩ := Filter.mem_comap.mp hnhds0
    obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_ofFiniteIdele_mem_of_mem_nhds hN
    refine 𝔪.support.finite_toSet.subset fun v hv ↦ ?_
    by_contra hv_not
    have hexp0 : 𝔪.exponent v = 0 := by
      by_contra hne
      exact hv_not ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne)
    apply hv
    ext u
    have hu_mem : IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1 ∈ ideleCongruenceSubgroup 𝔪 := by
      rw [ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hexp0]
      exact u.2
    have hfin :
        IdeleGroup.ofFiniteIdele (𝓞 K) K
            (IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1)) =
          IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1 := by
      apply Units.ext
      rw [IdeleGroup.coe_ofFiniteIdele, IdeleGroup.coe_toFiniteIdele,
        IdeleGroup.val_ofAdicCompletion_apply]
    have hmemN : (ofLocalUnit K v u : IdeleGroup (𝓞 K) K) ∈ N := by
      simpa [coe_ofLocalUnit_apply, hfin] using h𝔪 _ hu_mem
    have hval : χ.toMul (ofLocalUnit K v u) ∈ ({(1 : Multiplicative (ZMod 2))} : Set _) :=
      hNsub hmemN
    simpa [localComponent_apply] using hval
  refine hfin_comp.subset fun v hv ↦ ?_
  intro h1
  apply hv
  rw [h1, localArtinConductor_one]

/-- Conductor ideal decomposition `𝔣_χ = ∏_v 𝔭_v^{f_{χ_v}}` (`thesis.tex`, lines 270–272,
Theorem `\label{sums}`). -/
theorem integralIdeleConductor_eq_finprod {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    integralIdeleConductor χ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (localComponent K v χ) :=
  integralIdeleConductor_def χ

/-- Finite-set product expression for `integralIdeleConductor χ`. -/
theorem integralIdeleConductor_eq_prod {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
    {s : Finset (HeightOneSpectrum (𝓞 K))}
    (hs : ∀ v ∉ s, localArtinConductor (localComponent K v χ) = 0) :
    integralIdeleConductor χ =
      ∏ v ∈ s, v.asIdeal ^ localArtinConductor (localComponent K v χ) := by
  rw [integralIdeleConductor_def]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvs
  simp only [Function.mem_mulSupport, Ideal.one_eq_top] at hv
  exact hv (by rw [hs v hvs, pow_zero, Ideal.one_eq_top])

/-- The conductor ideal of a continuous quadratic integral-idèle character is nonzero. -/
theorem integralIdeleConductor_ne_bot {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    integralIdeleConductor χ ≠ ⊥ := by
  have hfin := finite_support_localArtinConductor_localComponent χ
  rw [integralIdeleConductor_eq_prod χ (s := hfin.toFinset) fun v hv ↦ by
    simpa [Set.Finite.mem_toFinset] using hv, ← Ideal.zero_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
    pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)

/-- Absolute norm decomposition `N(𝔣_χ) = ∏_v N(𝔭_v)^{f_{χ_v}}` (`thesis.tex`, lines 270–272,
Theorem `\label{sums}`). -/
theorem absIntegralIdeleConductor_eq_finprod {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    absIntegralIdeleConductor χ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        Ideal.absNorm v.asIdeal ^ localArtinConductor (localComponent K v χ) := by
  have hfin := finite_support_localArtinConductor_localComponent χ
  let s := hfin.toFinset
  have hs : ∀ v ∉ s, localArtinConductor (localComponent K v χ) = 0 := fun v hv ↦ by
    simpa [s, Set.Finite.mem_toFinset] using hv
  rw [absIntegralIdeleConductor_def, integralIdeleConductor_eq_prod χ hs, map_prod]
  simp_rw [map_pow]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_).symm
  by_contra hvs
  simp only [Function.mem_mulSupport] at hv
  exact hv (by rw [hs v hvs, pow_zero])

/-- The absolute conductor of a continuous quadratic integral-idèle character is positive. -/
theorem absIntegralIdeleConductor_pos {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    0 < absIntegralIdeleConductor χ := by
  rw [absIntegralIdeleConductor_def]
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (integralIdeleConductor_ne_bot χ))

/-- Embed a local quadratic unit character `ψ : U_v →* Multiplicative (ZMod 2)` into the
continuous dual of `𝕀_K^∞` via `integralIdeleUnitCoord K v` (`thesis.tex`, lines 245, 270–275). -/
def localUnitToDual (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (ψ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    TauCeti.continuousZModDual 2 (integralIdeles K) :=
  Additive.ofMul
    (ContinuousMonoidHom.comp
      ⟨ψ, continuous_unitFiltration_monoidHom_zmod ψ⟩
      (integralIdeleUnitCoord K v))

@[simp]
theorem localUnitToDual_apply {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (ψ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    (x : integralIdeles K) :
    (localUnitToDual K v ψ).toMul x = ψ (integralIdeleUnitCoord K v x) := by
  rfl

@[simp]
theorem localComponent_localUnitToDual_self {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (ψ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    localComponent K v (localUnitToDual K v ψ) = ψ := by
  ext u
  simp [localComponent_apply]

@[simp]
theorem localComponent_localUnitToDual_of_ne {K : Type*} [Field K] [NumberField K]
    {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w)
    (ψ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    localComponent K w (localUnitToDual K v ψ) = 1 := by
  ext u
  simp [localComponent_apply, integralIdeleUnitCoord_ofLocalUnit_of_ne hvw u]

private theorem localComponent_sum {K : Type*} [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (v : HeightOneSpectrum (𝓞 K))
    (f : ι → TauCeti.continuousZModDual 2 (integralIdeles K)) :
    localComponent K v (∑ i ∈ s, f i) = ∏ i ∈ s, localComponent K v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, localComponent_add, ih]

/-- Local component at `v ∈ s` of a finite sum of local characters recovers `φ v`
(`thesis.tex`, lines 270–275). -/
@[simp]
theorem localComponent_sum_localUnitToDual_of_mem {K : Type*} [Field K] [NumberField K]
    {s : Finset (HeightOneSpectrum (𝓞 K))}
    (φ : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ s) :
    localComponent K v (∑ w ∈ s, localUnitToDual K w (φ w)) = φ v := by
  rw [localComponent_sum, Finset.prod_eq_single v]
  · exact localComponent_localUnitToDual_self v (φ v)
  · intro w _ hwv
    exact localComponent_localUnitToDual_of_ne hwv (φ w)
  · intro h
    exact absurd hv h

/-- Local component at `v ∉ s` of a finite sum of local characters is trivial
(`thesis.tex`, lines 270–275). -/
@[simp]
theorem localComponent_sum_localUnitToDual_of_notMem {K : Type*} [Field K] [NumberField K]
    {s : Finset (HeightOneSpectrum (𝓞 K))}
    (φ : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ s) :
    localComponent K v (∑ w ∈ s, localUnitToDual K w (φ w)) = 1 := by
  rw [localComponent_sum]
  refine Finset.prod_eq_one fun w hw ↦ ?_
  exact localComponent_localUnitToDual_of_ne (fun h : w = v ↦ hv (h ▸ hw)) (φ w)

/-- Conductor ideal of a finite sum of local characters (`thesis.tex`, lines 270–272,
Theorem `\label{sums}`). -/
theorem integralIdeleConductor_sum_localUnitToDual {K : Type*} [Field K] [NumberField K]
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (φ : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    integralIdeleConductor (∑ w ∈ s, localUnitToDual K w (φ w)) =
      ∏ w ∈ s, w.asIdeal ^ localArtinConductor (φ w) := by
  rw [integralIdeleConductor_eq_prod _ (s := s) fun v hv ↦ by
    rw [localComponent_sum_localUnitToDual_of_notMem φ hv, localArtinConductor_one]]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [localComponent_sum_localUnitToDual_of_mem φ hv]

/-- Absolute conductor of a finite sum of local characters (`thesis.tex`, lines 270–272). -/
theorem absIntegralIdeleConductor_sum_localUnitToDual {K : Type*} [Field K] [NumberField K]
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (φ : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)) :
    absIntegralIdeleConductor (∑ w ∈ s, localUnitToDual K w (φ w)) =
      ∏ w ∈ s, Ideal.absNorm w.asIdeal ^ localArtinConductor (φ w) := by
  rw [absIntegralIdeleConductor_def, integralIdeleConductor_sum_localUnitToDual, map_prod]
  simp_rw [map_pow]

/-- Conductor ideal of a finitely supported sum `∑ᶠ w, localUnitToDual K w (φ w)`
(`thesis.tex`, lines 270–272, Theorem `\label{sums}`). -/
theorem integralIdeleConductor_finsum_localUnitToDual {K : Type*} [Field K] [NumberField K]
    (φ : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2))
    (hfin : Set.Finite {v : HeightOneSpectrum (𝓞 K) | φ v ≠ 1}) :
    integralIdeleConductor (∑ᶠ w : HeightOneSpectrum (𝓞 K), localUnitToDual K w (φ w)) =
      ∏ᶠ w : HeightOneSpectrum (𝓞 K), w.asIdeal ^ localArtinConductor (φ w) := by
  classical
  let s := hfin.toFinset
  have hs : ∀ v ∉ s, φ v = 1 := fun v hv ↦ by
    simpa [s, Set.Finite.mem_toFinset] using hv
  have hsum : (∑ᶠ w : HeightOneSpectrum (𝓞 K), localUnitToDual K w (φ w)) =
      ∑ w ∈ s, localUnitToDual K w (φ w) := by
    refine finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_
    by_contra hvs
    simp only [Function.mem_support, ne_eq] at hv
    apply hv
    rw [hs v hvs]
    ext x
    simp
  rw [hsum, integralIdeleConductor_sum_localUnitToDual]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_).symm
  by_contra hvs
  simp only [Function.mem_mulSupport, Ideal.one_eq_top] at hv
  exact hv (by rw [hs v hvs, localArtinConductor_one, pow_zero, Ideal.one_eq_top])

end IntegralIdeleConductors

/-! ### Theorem `\label{disc}`: Hasse's conductor–discriminant formula -/

section ConductorDiscriminant

private lemma complex_hasEnoughRootsOfUnity (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- Every degree-`2` extension of characteristic-`0` fields is abelian Galois. -/
theorem isAbelianGalois_of_finrank_eq_two {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] (hL : Module.finrank K L = 2) : IsAbelianGalois K L := by
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  have : IsGalois K L := Algebra.IsQuadraticExtension.isGalois K L
  have : IsCyclic (L ≃ₐ[K] L) := Algebra.IsQuadraticExtension.isCyclic K L
  have : IsMulCommutative (L ≃ₐ[K] L) := inferInstance
  exact {}

/-- The unique nontrivial `Multiplicative (ZMod 2)`-valued character on the Galois group of a
quadratic extension (`thesis.tex`, line 290). -/
def quadGaloisZModChar (K L : Type*) [Field K] [Field L] [Algebra K L]
    (hL : Module.finrank K L = 2) :
    (L ≃ₐ[K] L) →* Multiplicative (ZMod 2) where
  toFun σ := by
    classical
    exact if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by simp
  map_mul' σ τ := by
    classical
    have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add]
      change Multiplicative.ofAdd (1 + 1 : ZMod 2) = Multiplicative.ofAdd 0
      rw [show (1 + 1 : ZMod 2) = 0 by decide]
    rcases eq_or_ne σ 1 with rfl | hσ
    · simp
    · rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ τ with rfl | rfl
      · simp [hσ]
      · simp [hσ, hsq]

@[simp]
theorem quadGaloisZModChar_apply_one (K L : Type*) [Field K] [Field L] [Algebra K L]
    (hL : Module.finrank K L = 2) :
    quadGaloisZModChar K L hL 1 = 1 :=
  map_one _

theorem quadGaloisZModChar_apply_of_ne_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hL : Module.finrank K L = 2) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    quadGaloisZModChar K L hL σ = Multiplicative.ofAdd (1 : ZMod 2) := by
  classical
  simp [quadGaloisZModChar, hσ]

theorem quadGaloisZModChar_ne_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (hL : Module.finrank K L = 2) :
    quadGaloisZModChar K L hL ≠ 1 := by
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  intro h
  have h1 := DFunLike.congr_fun h σ
  rw [quadGaloisZModChar_apply_of_ne_one hL hσ, MonoidHom.one_apply] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h1)

/-- On a separable quadratic extension, any character `Gal(L/K) →* Multiplicative (ZMod 2)` is
either trivial or `quadGaloisZModChar`. -/
theorem eq_one_or_eq_quadGaloisZModChar {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (hL : Module.finrank K L = 2)
    (η : (L ≃ₐ[K] L) →* Multiplicative (ZMod 2)) :
    η = 1 ∨ η = quadGaloisZModChar K L hL := by
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  have hz : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
    intro x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    have h2 : a = 0 ∨ a = 1 := by revert a; decide
    rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hz (η σ) with h1 | h1
  · left
    ext φ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl <;>
      simp [h1]
  · right
    ext φ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl
    · simp
    · simp [h1, quadGaloisZModChar_apply_of_ne_one hL hσ]

/-- The unique nontrivial complex character `Gal(L/K) →* ℂˣ` of a quadratic extension
(`thesis.tex`, line 290). -/
def quadGaloisComplexChar (K L : Type*) [Field K] [Field L] [Algebra K L]
    (hL : Module.finrank K L = 2) :
    (L ≃ₐ[K] L) →* ℂˣ :=
  quadSignHom.comp (quadGaloisZModChar K L hL)

theorem quadGaloisComplexChar_ne_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (hL : Module.finrank K L = 2) :
    quadGaloisComplexChar K L hL ≠ 1 := by
  intro h
  apply quadGaloisZModChar_ne_one hL
  ext σ
  have h1 := DFunLike.congr_fun h σ
  rw [quadGaloisComplexChar, MonoidHom.comp_apply, MonoidHom.one_apply, ← map_one quadSignHom]
    at h1
  exact quadSignHom_injective h1

/-- On a separable quadratic extension, any complex character `Gal(L/K) →* ℂˣ` is either trivial
or `quadGaloisComplexChar`. -/
theorem eq_one_or_eq_quadGaloisComplexChar {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] (hL : Module.finrank K L = 2)
    (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    χ = 1 ∨ χ = quadGaloisComplexChar K L hL := by
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K L
  have hsq : χ σ ^ 2 = 1 := by
    rw [← map_pow, sq, Algebra.IsQuadraticExtension.algEquiv_mul_self K L σ, map_one]
  have hpm : χ σ = 1 ∨ χ σ = -1 := by
    have hval : (χ σ : ℂ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hsq
    rcases sq_eq_one_iff.mp hval with h1 | hm1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext hm1)
  have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  rcases hpm with h1 | hm1
  · left
    ext φ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl <;>
      simp [h1]
  · right
    ext φ
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq K L hσ φ with rfl | rfl
    · simp
    · simp [quadGaloisComplexChar, quadGaloisZModChar_apply_of_ne_one hL hσ, hne1, hm1]

private def quadExtIdeleClassZModHom (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2) :=
  let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  (quadGaloisZModChar K L.1 L.2).comp (ideleClassArtinMap K L.1)

/-- The continuous idèle-class character `C_K →ₜ* ℤ/2ℤ` attached to `L : QuadraticExtensions K`
via the global Artin map. -/
def quadExtIdeleClassZModChar (K : Type) [Field K] [NumberField K] (L : QuadraticExtensions K) :
    IdeleClassGroup (𝓞 K) K →ₜ* Multiplicative (ZMod 2) where
  toMonoidHom := quadExtIdeleClassZModHom K L
  continuous_toFun := by
    let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
    let φ : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2) := quadExtIdeleClassZModHom K L
    have hopenK : IsOpen ((ideleClassNormMap K L.1 :
        IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range :
        Set (IdeleClassGroup (𝓞 K) K)) := isOpen_range_ideleClassNormMap K L.1
    have hker : (ideleClassNormMap K L.1 :
        IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range ≤ φ.ker := by
      intro c hc
      rw [← ker_ideleClassArtinMap (K := K) (L := L.1)] at hc
      rw [MonoidHom.mem_ker]
      change (quadGaloisZModChar K L.1 L.2) (ideleClassArtinMap K L.1 c) = 1
      rw [MonoidHom.mem_ker.mp hc, map_one]
    have hker_open : IsOpen (φ.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
      Subgroup.isOpen_mono hker hopenK
    rw [continuous_def]
    intro s _
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun y : IdeleClassGroup (𝓞 K) K ↦ x⁻¹ * y) ⁻¹' (φ.ker : Set _), ?_, ?_, ?_⟩
    · intro y hy
      have hxy : φ (x⁻¹ * y) = 1 := hy
      have hEq : φ y = φ x := by
        calc
          φ y = φ (x * (x⁻¹ * y)) := by simp
          _ = φ x * φ (x⁻¹ * y) := map_mul φ x _
          _ = φ x := by rw [hxy, mul_one]
      change φ y ∈ s
      rw [hEq]
      exact hx
    · exact hker_open.preimage (continuous_const.mul continuous_id)
    · simp

theorem quadExtIdeleClassZModChar_apply (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) (c : IdeleClassGroup (𝓞 K) K) :
    let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
    quadExtIdeleClassZModChar K L c =
      quadGaloisZModChar K L.1 L.2 (ideleClassArtinMap K L.1 c) := by
  rfl

private def integralIdelesIncl (K : Type*) [Field K] [NumberField K] :
    integralIdeles K →ₜ* IdeleGroup (𝓞 K) K where
  toMonoidHom := (integralIdeles K).subtype
  continuous_toFun := continuous_subtype_val

/-- The continuous integral-idèle character `ψ_L ∈ Hom_c(𝕀_K^∞, ℤ/2ℤ)` obtained by restricting
`quadExtIdeleClassZModChar K L` along `𝕀_K^∞ → C_K`. -/
def quadExtIntegralIdeleZModChar (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    TauCeti.continuousZModDual 2 (integralIdeles K) :=
  Additive.ofMul
    ((quadExtIdeleClassZModChar K L).comp
      ((Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
        (integralIdelesIncl K)))

@[simp]
theorem quadExtIntegralIdeleZModChar_apply (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) (x : integralIdeles K) :
    (quadExtIntegralIdeleZModChar K L).toMul x =
      quadExtIdeleClassZModChar K L (x : IdeleClassGroup (𝓞 K) K) := by
  rw [quadExtIntegralIdeleZModChar, toMul_ofMul, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply]
  rfl

/-- Any nontrivial character `χ_C : C_K →* Multiplicative (ZMod 2)` vanishing on the norm group
`N_{L/K}(C_L)` of a quadratic extension `L/K` factors through `quadGaloisZModChar K L`. -/
theorem eq_quadGaloisZModChar_comp_ideleClassArtinMap {K : Type} [Field K] [NumberField K]
    (L : QuadraticExtensions K) (χ_C : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2))
    (hχ_ne : χ_C ≠ 1)
    (hnorm : (ideleClassNormMap K L.1 :
      IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range ≤ χ_C.ker) :
    let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
    χ_C = (quadGaloisZModChar K L.1 L.2).comp (ideleClassArtinMap K L.1) := by
  have : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  have hker : (ideleClassArtinMap K L.1).ker ≤ χ_C.ker := by
    rw [ker_ideleClassArtinMap]
    exact hnorm
  let q := QuotientGroup.lift (ideleClassArtinMap K L.1).ker χ_C hker
  let e : IdeleClassGroup (𝓞 K) K ⧸ (ideleClassArtinMap K L.1).ker ≃* (L.1 ≃ₐ[K] L.1) :=
    QuotientGroup.quotientKerEquivOfSurjective (ideleClassArtinMap K L.1)
      (ideleClassArtinMap_surjective K L.1)
  let η : (L.1 ≃ₐ[K] L.1) →* Multiplicative (ZMod 2) := q.comp e.symm.toMonoidHom
  have hfac : χ_C = η.comp (ideleClassArtinMap K L.1) := by
    ext c
    have h1 : e.symm (ideleClassArtinMap K L.1 c) =
        (QuotientGroup.mk c :
          IdeleClassGroup (𝓞 K) K ⧸ (ideleClassArtinMap K L.1).ker) := by
      apply e.injective
      exact e.apply_symm_apply _
    simp [η, q, h1]
  have hη_ne : η ≠ 1 := by
    intro h
    apply hχ_ne
    rw [hfac, h, MonoidHom.one_comp]
  have hη : η = quadGaloisZModChar K L.1 L.2 :=
    (eq_one_or_eq_quadGaloisZModChar L.2 η).resolve_left hη_ne
  rw [hfac, hη]

private lemma mem_range_ideleClassNormMap_fixedField_ker_iff {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {A : Type*} [Group A] (χ : (L ≃ₐ[K] L) →* A) (c : IdeleClassGroup (𝓞 K) K) :
    c ∈ (ideleClassNormMap K (IntermediateField.fixedField χ.ker) :
      IdeleClassGroup (𝓞 (IntermediateField.fixedField χ.ker))
        (IntermediateField.fixedField χ.ker) →*
      IdeleClassGroup (𝓞 K) K).range ↔ χ (ideleClassArtinMap K L c) = 1 := by
  let M := IntermediateField.fixedField χ.ker
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [← globalArtinMap_eq_zero_iff K M (ι.comp M.val) c]
  have hcomp := DFunLike.congr_fun (globalArtinMap_comp K L M.val ι) (Additive.ofMul c)
  rw [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply] at hcomp
  rw [← hcomp]
  have hof := of_ideleClassArtinMap K L ι c
  rw [← hof, Group.Abelianization.map_of, IntermediateField.restrictNormalHom_val]
  simp only [ofMul_eq_zero]
  rw [TauCeti.abelianization_of_restrictNormalHom_fixedField_eq_one_iff χ.ker, MonoidHom.mem_ker]

/-- The local Artin conductor of `localCharOfAbelianGalois v χ` equals the `v`-exponent of the
abelian conductor of the fixed field of `ker χ` (`thesis.tex`, lines 258–260, 280–286). -/
theorem localArtinConductor_localCharOfAbelianGalois {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    localArtinConductor (localCharOfAbelianGalois v χ) =
      (abelianConductor K (IntermediateField.fixedField χ.ker)).exponent v := by
  have hiff (n : ℕ) :
      (∀ u : (v.adicCompletion K)ˣ, (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) →
        localCharOfAbelianGalois v χ
          ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le n) hu⟩ = 1) ↔
      (abelianConductor K (IntermediateField.fixedField χ.ker)).exponent v ≤ n := by
    rw [exponent_abelianConductor_le_iff]
    refine forall₂_congr fun u _ ↦ ?_
    rw [mem_range_ideleClassNormMap_fixedField_ker_iff, localCharOfAbelianGalois_apply]
  have hex : ∃ n : ℕ, ∀ u : (v.adicCompletion K)ˣ,
      (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) →
      localCharOfAbelianGalois v χ
        ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le n) hu⟩ = 1 :=
    ⟨_, (hiff _).mpr le_rfl⟩
  have hle (n : ℕ) : localArtinConductor (localCharOfAbelianGalois v χ) ≤ n ↔
      (abelianConductor K (IntermediateField.fixedField χ.ker)).exponent v ≤ n := by
    rw [localArtinConductor_le_iff_of_exists hex, hiff]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private lemma finitePart_abelianConductor_fixedField_ker {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    (abelianConductor K (IntermediateField.fixedField χ.ker)).finitePart =
      galoisCharConductor χ := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity
    (Modulus.finitePart_ne_bot (abelianConductor K (IntermediateField.fixedField χ.ker)))
  rw [galoisCharConductor_def]
  refine hfac.symm.trans (finprod_congr fun v ↦ ?_)
  rw [← Modulus.exponent_eq_multiplicity, localArtinConductor_localCharOfAbelianGalois]

/-- **Conductor–discriminant formula** for a finite abelian extension `L/K` of number fields:
`𝔡_{L/K} = ∏_{χ ∈ Gal(L/K)̂} 𝔣_χ` (`thesis.tex`, lines 280–286, Theorem `\label{disc}`). -/
theorem relDiscr_eq_finprod_galoisCharConductor {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = ∏ᶠ χ : (L ≃ₐ[K] L) →* ℂˣ, galoisCharConductor χ := by
  have hexp : NeZero (Monoid.exponent (L ≃ₐ[K] L)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (L ≃ₐ[K] L)) :=
    complex_hasEnoughRootsOfUnity (Monoid.exponent (L ≃ₐ[K] L))
  rw [relDiscr_eq_finprod_finitePart_abelianConductor (K := K) (L := L) ℂ]
  exact finprod_congr fun χ ↦ finitePart_abelianConductor_fixedField_ker χ

/-- The global Artin conductor of the trivial Galois character is `⊤ = (1)`
(`thesis.tex`, lines 282–283). -/
@[simp]
theorem galoisCharConductor_one {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    galoisCharConductor (1 : (L ≃ₐ[K] L) →* ℂˣ) = ⊤ := by
  rw [galoisCharConductor_def, ← Ideal.one_eq_top]
  refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
  have hloc : localCharOfAbelianGalois v (1 : (L ≃ₐ[K] L) →* ℂˣ) = 1 := by
    ext u
    simp
  rw [hloc, localArtinConductor_one, pow_zero]

/-- For a quadratic extension `L/K` of number fields, `𝔡_{L/K} = 𝔣_{χ_L}` where `χ_L` is the
unique nontrivial complex character of `Gal(L/K)` (`thesis.tex`, lines 280–290,
Theorem `\label{disc}`). -/
theorem relDiscr_eq_galoisCharConductor_of_finrank_eq_two {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (hL : Module.finrank K L = 2) :
    let : IsAbelianGalois K L := isAbelianGalois_of_finrank_eq_two hL
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = galoisCharConductor (quadGaloisComplexChar K L hL) := by
  have : IsAbelianGalois K L := isAbelianGalois_of_finrank_eq_two hL
  rw [relDiscr_eq_finprod_galoisCharConductor]
  refine finprod_eq_single _ (quadGaloisComplexChar K L hL) fun χ hχ ↦ ?_
  rcases eq_one_or_eq_quadGaloisComplexChar hL χ with rfl | rfl
  · rw [galoisCharConductor_one, Ideal.one_eq_top]
  · exact absurd rfl hχ

/-- For `L : QuadraticExtensions K`, the conductor of `quadGaloisComplexChar K L.1 L.2` equals the
conductor of `quadExtIntegralIdeleZModChar K L` (`thesis.tex`, lines 280–290). -/
theorem galoisCharConductor_quadExt {K : Type} [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
    galoisCharConductor (quadGaloisComplexChar K L.1 L.2) =
      integralIdeleConductor (quadExtIntegralIdeleZModChar K L) := by
  have : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  dsimp only
  rw [galoisCharConductor_def, integralIdeleConductor_def]
  refine finprod_congr fun v ↦ ?_
  have hcomp : localCharOfAbelianGalois v (quadGaloisComplexChar K L.1 L.2) =
      quadSignHom.comp (localComponent K v (quadExtIntegralIdeleZModChar K L)) := by
    ext u
    simp [quadGaloisComplexChar, quadExtIdeleClassZModChar_apply, coe_ofLocalUnit_apply]
  rw [hcomp, localArtinConductor_comp_injective quadSignHom_injective]

/-- If `χ_C : C_K →* ℤ/2ℤ` is nontrivial, vanishes on `N_{L/K}(C_L)`, and restricts on `𝕀_K^∞` to
`ψ`, then `𝔣_{χ_L} = 𝔣_ψ` (`thesis.tex`, lines 280–290). -/
theorem galoisCharConductor_eq_integralIdeleConductor_of_ker_eq {K : Type} [Field K]
    [NumberField K] (L : QuadraticExtensions K)
    (χ_C : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)) (hχ_ne : χ_C ≠ 1)
    (hnorm : (ideleClassNormMap K L.1 :
      IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range ≤ χ_C.ker)
    (ψ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (hψ : ∀ u : integralIdeles K, ψ.toMul u = χ_C (u : IdeleClassGroup (𝓞 K) K)) :
    let : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
    galoisCharConductor (quadGaloisComplexChar K L.1 L.2) = integralIdeleConductor ψ := by
  have : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  have hfac := eq_quadGaloisZModChar_comp_ideleClassArtinMap L χ_C hχ_ne hnorm
  have hEq : ψ = quadExtIntegralIdeleZModChar K L := by
    ext1
    ext u
    rw [hψ u, quadExtIntegralIdeleZModChar_apply, quadExtIdeleClassZModChar_apply]
    exact DFunLike.congr_fun hfac (u : IdeleClassGroup (𝓞 K) K)
  rw [hEq]
  exact galoisCharConductor_quadExt L

/-- For `L : QuadraticExtensions K`, the relative discriminant ideal `𝔡_{L/K}` equals the
conductor ideal `𝔣_{ψ_L}` of the attached integral-idèle character `ψ_L`
(`thesis.tex`, lines 280–289, Theorem `\label{disc}`). -/
theorem relDiscr_eq_integralIdeleConductor_quadExt {K : Type} [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    TauCeti.relDiscr (𝓞 K) (𝓞 L.1) =
      integralIdeleConductor (quadExtIntegralIdeleZModChar K L) := by
  have : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  rw [relDiscr_eq_galoisCharConductor_of_finrank_eq_two L.2, galoisCharConductor_quadExt]

/-- If `χ_C : C_K →* ℤ/2ℤ` is nontrivial, vanishes on `N_{L/K}(C_L)`, and restricts on `𝕀_K^∞` to
`ψ`, then `𝔡_{L/K} = 𝔣_ψ` (`thesis.tex`, lines 280–289, Theorem `\label{disc}`). -/
theorem relDiscr_eq_integralIdeleConductor_of_ker_eq {K : Type} [Field K] [NumberField K]
    (L : QuadraticExtensions K) (χ_C : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2))
    (hχ_ne : χ_C ≠ 1)
    (hnorm : (ideleClassNormMap K L.1 :
      IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range ≤ χ_C.ker)
    (ψ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (hψ : ∀ u : integralIdeles K, ψ.toMul u = χ_C (u : IdeleClassGroup (𝓞 K) K)) :
    TauCeti.relDiscr (𝓞 K) (𝓞 L.1) = integralIdeleConductor ψ := by
  have : IsAbelianGalois K L.1 := isAbelianGalois_of_finrank_eq_two L.2
  rw [relDiscr_eq_galoisCharConductor_of_finrank_eq_two L.2,
    galoisCharConductor_eq_integralIdeleConductor_of_ker_eq L χ_C hχ_ne hnorm ψ hψ]

end ConductorDiscriminant

/-! ### Theorem `\label{discriminant}`: discriminant tower formula -/

section DiscriminantTower

/-- **Discriminant tower formula**: for a tower of number fields `L/K/S`,
`𝔡_{L/S} = N_{K/S}(𝔡_{L/K}) · 𝔡_{K/S}^{[L:K]}`
(`thesis.tex`, lines 291–297, Theorem `\label{discriminant}`). -/
theorem relDiscr_tower_formula {S K L : Type*} [Field S] [NumberField S] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra S K] [Algebra K L] [Algebra S L] [IsScalarTower S K L] :
    TauCeti.relDiscr (𝓞 S) (𝓞 L) =
      Ideal.relNorm (𝓞 S) (TauCeti.relDiscr (𝓞 K) (𝓞 L)) *
        TauCeti.relDiscr (𝓞 S) (𝓞 K) ^ Module.finrank K L := by
  rw [TauCeti.NumberField.relDiscr_tower (K := S) (L := K) (M := L), mul_comm]

/-- Specialization of the tower formula to `S = ℚ`:
`|disc(L)| = N_{K/ℚ}(𝔡_{L/K}) · |disc(K)|^{[L:K]}` (`thesis.tex`, lines 291–297). -/
theorem natAbs_discr_eq_absNorm_relDiscr_mul {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    (NumberField.discr L).natAbs =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) *
        (NumberField.discr K).natAbs ^ Module.finrank K L := by
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 L)
  have hnorm := congrArg (Ideal.absNorm (S := ℤ)) htower
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers K,
    Ideal.absNorm_span_singleton, map_mul, map_pow, Ideal.absNorm_span_singleton,
    Algebra.norm_self, MonoidHom.id_apply,
    Ideal.absNorm_relNorm ℤ (𝓞 K) (TauCeti.relDiscr (𝓞 K) (𝓞 L)),
    ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, mul_comm] at hnorm
  exact hnorm

/-- For a quadratic extension `L/K`, `𝔡_L = N(𝔡_{L/K}) · |disc(K)|^2`. -/
theorem quadExtAbsDiscr_eq_absNorm_relDiscr_mul {K : Type*} [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    quadExtAbsDiscr L =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L.1)) *
        (NumberField.discr K).natAbs ^ 2 := by
  rw [quadExtAbsDiscr_def, natAbs_discr_eq_absNorm_relDiscr_mul (K := K) (L := L.1), L.2]

/-- **Discriminant-conductor formula for quadratic extensions**:
`𝔡_L = N(𝔣_{ψ_L}) · |disc(K)|^2` (`thesis.tex`, lines 291–297, Theorem `\label{discriminant}`). -/
theorem quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul {K : Type} [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    quadExtAbsDiscr L =
      absIntegralIdeleConductor (quadExtIntegralIdeleZModChar K L) *
        (NumberField.discr K).natAbs ^ 2 := by
  rw [quadExtAbsDiscr_eq_absNorm_relDiscr_mul, relDiscr_eq_integralIdeleConductor_quadExt,
    absIntegralIdeleConductor_def]

/-- **Discriminant-conductor formula** for a quadratic extension `L/K` and integral-idèle
character `ψ` attached via `χ_C` (`thesis.tex`, lines 291–297, Theorem `\label{discriminant}`). -/
theorem quadExtAbsDiscr_eq_absIntegralIdeleConductor_mul_of_ker_eq {K : Type} [Field K]
    [NumberField K] (L : QuadraticExtensions K)
    (χ_C : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2))
    (hχ_ne : χ_C ≠ 1)
    (hnorm : (ideleClassNormMap K L.1 :
      IdeleClassGroup (𝓞 L.1) L.1 →* IdeleClassGroup (𝓞 K) K).range ≤ χ_C.ker)
    (ψ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (hψ : ∀ u : integralIdeles K, ψ.toMul u = χ_C (u : IdeleClassGroup (𝓞 K) K)) :
    quadExtAbsDiscr L = absIntegralIdeleConductor ψ * (NumberField.discr K).natAbs ^ 2 := by
  rw [quadExtAbsDiscr_eq_absNorm_relDiscr_mul,
    relDiscr_eq_integralIdeleConductor_of_ker_eq L χ_C hχ_ne hnorm ψ hψ,
    absIntegralIdeleConductor_def]

end DiscriminantTower

end Papers.arxiv_2109_09848

end
