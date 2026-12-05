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

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.AbsoluteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.ContinuousZModDual
import TauCeti.NumberTheory.EffectiveBounds.IdealCount.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Shared Definitions for Counting Extensions of Quadratic Fields

This module defines the idelic, character-theoretic, conductor, and Dirichlet-series objects used
across the formalization of Alexandr Beneš, *Counting extensions of imaginary quadratic fields*
(`arXiv:2109.09848v1`), built directly on the canonical local-field, idèle-group, class-field, and
quadratic-character carriers of `Mathlib` and `TauCeti`.

## Main declarations

* `Papers.«arxiv-2109.09848».integralIdeles`: the subgroup $\mathbb{I}_K^\infty$ of idèles that are
  local units at every finite place, together with its coordinate projections
  `integralIdeleUnitCoord`, local embeddings `ofLocalUnit` and `ofInfiniteUnit`, image
  `integralIdeleClassSubgroup` in $C_K$, and principal intersection `principalIntegralIdeles`.
* `Papers.«arxiv-2109.09848».localArtinConductor`, `integralIdeleConductor`,
  `absIntegralIdeleConductor`, `globalArtinConductor`, and `galoisCharConductor`: local and global
  Artin conductors of unit, idèle, and Galois characters.
* `Papers.«arxiv-2109.09848».QuadraticExtensions`, `quadExtAbsDiscr`, `quadExtCountExact`,
  `quadExtCountLE`, and `countingFunction`: quadratic extensions $L/K$ inside $K^{\mathrm{sep}}$,
  their absolute discriminants $\mathfrak{d}_L$, and the counting series $f_K(s)$.
* `Papers.«arxiv-2109.09848».localFactor`, `oddLocalFactor`, `simplifiedCountingFunction`, and
  `signedCountingFunction`: the local Euler factors $g_{\mathfrak{p}}(s)$ and
  $g_-(s)_{\mathfrak{p}}$ and global character generating series $f_0(s)$ and $f_-(s)$.
* `Papers.«arxiv-2109.09848».dirichletCharModFour`, `quadraticDirichletChar`, and `twoZetaFactor`:
  the Dirichlet characters $\chi_4$, $\chi_K$, and $2$-adic Euler factor $B(s)$ of $\zeta_K(2s)$.

## Source correspondence

* Section 3, Definition (`thesis.tex`, lines 133–135): represented directly by
  `TauCeti.inertiaDegree`, `TauCeti.ramificationIndex`, and `TauCeti.IsUnramified`.
* Section 4, Definition (`thesis.tex`, lines 152–166): `NumberField.IdeleGroup`,
  `NumberField.IdeleClassGroup`, and `integralIdeles` ($\mathbb{I}_K^\infty$).
* Section 6, Definition (`thesis.tex`, lines 258–260): `localArtinConductor`,
  `globalArtinConductor`, `galoisCharConductor`, and `integralIdeleConductor`.
* Section 7, Definitions (`thesis.tex`, lines 372–389, 454–460): `countingFunction`,
  `localFactor`, `oddLocalFactor`, `simplifiedCountingFunction`, and `signedCountingFunction`.
* Section 8 (`thesis.tex`, lines 562–599): `dirichletCharModFour`, `quadraticDirichletChar`, and
  `twoZetaFactor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory

/-! ### Local completions of number fields -/

/-- Every nonzero prime ideal of the ring of integers of a number field has finite residue ring,
enabling `IsNonarchimedeanLocalField (v.adicCompletion K)` inside this namespace. -/
scoped instance instFiniteQuotientHeightOneSpectrum {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-! ### Integral idèles $\mathbb{I}_K^\infty$ and coordinate embeddings -/

/-- The subgroup $\mathbb{I}_K^\infty = \prod_{w \mid \infty} K_w^\times \times
\prod_{\mathfrak{p} \nmid \infty} \mathcal{U}_{\mathfrak{p}}$ of idèles of $K$ whose finite
components are local units at all finite places (`thesis.tex`, line 166). -/
def integralIdeles (K : Type*) [Field K] [NumberField K] : Subgroup (IdeleGroup (𝓞 K) K) :=
  sIdeles K (∅ : Set (HeightOneSpectrum (𝓞 K)))

theorem integralIdeles_def (K : Type*) [Field K] [NumberField K] :
    integralIdeles K = sIdeles K (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
  rfl

@[simp]
theorem mem_integralIdeles_iff {K : Type*} [Field K] [NumberField K]
    {x : IdeleGroup (𝓞 K) K} :
    x ∈ integralIdeles K ↔
      ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  simp [integralIdeles]

/-- Continuous projection $\mathbb{I}_K^\infty \to \mathcal{U}_v$ onto the local unit component at
a finite place $v$. -/
def integralIdeleUnitCoord (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    integralIdeles K →ₜ* TauCeti.unitFiltration (v.adicCompletion K) 0 where
  toFun x := ⟨v.ideleFiniteCoord x.1,
    (v.mem_unitFiltration_zero_adicCompletion_iff (K := K)).2 (mem_integralIdeles_iff.1 x.2 v)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hfst : Continuous fun x : integralIdeles K ↦
        (IdeleGroup.localUnitsEquiv (𝓞 K) K x.1).2 v :=
      (RestrictedProduct.continuous_eval v).comp
        (continuous_snd.comp ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp
          continuous_subtype_val))
    exact hfst.congr fun x ↦ IdeleGroup.localUnitsEquiv_apply_snd x.1 v

@[simp]
theorem coe_integralIdeleUnitCoord_apply {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : integralIdeles K) :
    ((integralIdeleUnitCoord K v x : TauCeti.unitFiltration (v.adicCompletion K) 0) :
        (v.adicCompletion K)ˣ) = v.ideleFiniteCoord x.1 := by
  rfl

/-- Continuous inclusion $\mathcal{U}_v \hookrightarrow \mathbb{I}_K^\infty$ sending a local unit
$u \in \mathcal{U}_v$ to $(1, \dots, u, \dots, 1)$ (`thesis.tex`, lines 245, 254, 259). -/
def ofLocalUnit (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.unitFiltration (v.adicCompletion K) 0 →ₜ* integralIdeles K where
  toFun u := ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1, mem_integralIdeles_iff.2 fun w ↦ by
    classical
    rcases eq_or_ne w v with rfl | hwv
    · rw [coe_ideleFiniteCoord]
      change Valued.v (Function.update (1 : ∀ q : HeightOneSpectrum (𝓞 K), q.adicCompletion K)
        w (u.1 : w.adicCompletion K) w) = 1
      rw [Function.update_self]
      exact (w.mem_unitFiltration_zero_adicCompletion_iff (K := K)).1 u.2
    · rw [coe_ideleFiniteCoord]
      change Valued.v (Function.update (1 : ∀ q : HeightOneSpectrum (𝓞 K), q.adicCompletion K)
        v (u.1 : v.adicCompletion K) w) = 1
      rw [Function.update_of_ne hwv]
      exact map_one _⟩
  map_one' := by ext1; simp
  map_mul' u₁ u₂ := by ext1; simp
  continuous_toFun :=
    ((IdeleGroup.continuous_ofAdicCompletion (𝓞 K) K v).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_ofLocalUnit_apply {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    (ofLocalUnit K v u : IdeleGroup (𝓞 K) K) = IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1 := by
  rfl

@[simp]
theorem integralIdeleUnitCoord_ofLocalUnit_self {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    integralIdeleUnitCoord K v (ofLocalUnit K v u) = u := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_integralIdeleUnitCoord_apply, coe_ofLocalUnit_apply, coe_ideleFiniteCoord]
  classical
  change Function.update (1 : ∀ q : HeightOneSpectrum (𝓞 K), q.adicCompletion K) v
    (u.1 : v.adicCompletion K) v = (u.1 : v.adicCompletion K)
  exact Function.update_self v (u.1 : v.adicCompletion K) 1

theorem integralIdeleUnitCoord_ofLocalUnit_of_ne {K : Type*} [Field K] [NumberField K]
    {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w)
    (u : TauCeti.unitFiltration (w.adicCompletion K) 0) :
    integralIdeleUnitCoord K v (ofLocalUnit K w u) = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_integralIdeleUnitCoord_apply, coe_ofLocalUnit_apply, coe_ideleFiniteCoord]
  classical
  change Function.update (1 : ∀ q : HeightOneSpectrum (𝓞 K), q.adicCompletion K) w
    (u.1 : w.adicCompletion K) v = 1
  exact Function.update_of_ne hvw (u.1 : w.adicCompletion K) 1

/-- Continuous inclusion $K_w^\times \hookrightarrow \mathbb{I}_K^\infty$ at an infinite place
$w$. -/
def ofInfiniteUnit (K : Type*) [Field K] [NumberField K] (w : InfinitePlace K) :
    w.Completionˣ →ₜ* integralIdeles K where
  toFun u := ⟨IdeleGroup.ofCompletion (𝓞 K) K w u, mem_integralIdeles_iff.2 fun v ↦ by
    have hfin := congrArg (fun a : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ (a : FiniteAdeleRing (𝓞 K) K) v)
      (IdeleGroup.toFiniteIdele_ofCompletion (𝓞 K) K w u)
    rw [coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, hfin]
    exact map_one _⟩
  map_one' := by ext1; simp
  map_mul' u₁ u₂ := by ext1; simp
  continuous_toFun := (IdeleGroup.continuous_ofCompletion (𝓞 K) K w).subtype_mk _

@[simp]
theorem coe_ofInfiniteUnit_apply {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (u : w.Completionˣ) :
    (ofInfiniteUnit K w u : IdeleGroup (𝓞 K) K) = IdeleGroup.ofCompletion (𝓞 K) K w u := by
  rfl

@[simp]
theorem integralIdeleUnitCoord_ofInfiniteUnit {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) (u : w.Completionˣ) :
    integralIdeleUnitCoord K v (ofInfiniteUnit K w u) = 1 := by
  apply Subtype.ext
  apply Units.ext
  have hfin := congrArg (fun a : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ (a : FiniteAdeleRing (𝓞 K) K) v)
    (IdeleGroup.toFiniteIdele_ofCompletion (𝓞 K) K w u)
  rw [coe_integralIdeleUnitCoord_apply, coe_ofInfiniteUnit_apply, coe_ideleFiniteCoord,
    ← IdeleGroup.coe_toFiniteIdele, hfin]
  rfl

/-- The image subgroup $\mathbb{I}_K^\infty K^\times / K^\times \le C_K$ inside the idèle class
group (`thesis.tex`, lines 172, 204). -/
def integralIdeleClassSubgroup (K : Type*) [Field K] [NumberField K] :
    Subgroup (IdeleClassGroup (𝓞 K) K) :=
  (integralIdeles K).map (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K))

theorem integralIdeleClassSubgroup_def (K : Type*) [Field K] [NumberField K] :
    integralIdeleClassSubgroup K =
      (integralIdeles K).map (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  rfl

@[simp]
theorem mem_integralIdeleClassSubgroup_iff {K : Type*} [Field K] [NumberField K]
    {c : IdeleClassGroup (𝓞 K) K} :
    c ∈ integralIdeleClassSubgroup K ↔
      ∃ x ∈ integralIdeles K, (x : IdeleClassGroup (𝓞 K) K) = c := by
  exact Subgroup.mem_map

/-- The subgroup $\mathbb{I}_K^\infty \cap K^\times \le \mathbb{I}_K^\infty$ of principal integral
idèles (`thesis.tex`, lines 179, 226, 243, 254). -/
def principalIntegralIdeles (K : Type*) [Field K] [NumberField K] : Subgroup (integralIdeles K) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).comap (integralIdeles K).subtype

theorem principalIntegralIdeles_def (K : Type*) [Field K] [NumberField K] :
    principalIntegralIdeles K =
      (IdeleGroup.principalSubgroup (𝓞 K) K).comap (integralIdeles K).subtype := by
  rfl

@[simp]
theorem mem_principalIntegralIdeles_iff {K : Type*} [Field K] [NumberField K]
    {x : integralIdeles K} :
    x ∈ principalIntegralIdeles K ↔
      (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
  rfl

/-- Diagonal embedding $\mathcal{O}_K^\times \hookrightarrow \mathbb{I}_K^\infty$ of global units
into the integral idèles (`thesis.tex`, line 243). -/
def unitToIntegralIdele (K : Type*) [Field K] [NumberField K] : (𝓞 K)ˣ →* integralIdeles K where
  toFun u := ⟨IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u),
    by
      rw [integralIdeles_def, unitEmbedding_mem_sIdeles_iff]
      intro v _
      have hle : v.valuation K ((u : 𝓞 K) : K) ≤ 1 := v.valuation_le_one (u : 𝓞 K)
      have hle_inv : v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 :=
        v.valuation_le_one ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
      have hmul : v.valuation K ((u : 𝓞 K) : K) * v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
          1 := by
        rw [← map_mul, ← map_mul (algebraMap (𝓞 K) K), Units.mul_inv, map_one, map_one]
      exact le_antisymm hle (by
        have hpos : v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hmul
          exact zero_ne_one hmul
        calc (1 : WithZero (Multiplicative ℤ))
            = v.valuation K ((u : 𝓞 K) : K) * v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) :=
              hmul.symm
          _ ≤ v.valuation K ((u : 𝓞 K) : K) * 1 := mul_le_mul_right hle_inv _
          _ = v.valuation K ((u : 𝓞 K) : K) := mul_one _)⟩
  map_one' := by ext1; simp
  map_mul' u₁ u₂ := by ext1; simp

@[simp]
theorem coe_unitToIntegralIdele_apply {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    (unitToIntegralIdele K u : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) := by
  rfl

/-! ### Quadratic characters, parity, and Artin conductors -/

/-- Canonical injective homomorphism $\mathbb{Z}/2\mathbb{Z} \hookrightarrow \{+1, -1\} \subset
\mathbb{C}^\times$ identifying additive modulo-$2$ characters with complex quadratic characters
(`thesis.tex`, lines 261–262). -/
def quadSignHom : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
      intro h
      exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
    have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add]
      change Multiplicative.ofAdd ((1 + 1 : ZMod 2)) = Multiplicative.ofAdd 0
      rw [show (1 + 1 : ZMod 2) = 0 by decide]
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> ext <;> simp [hne, hsq]

@[simp]
theorem quadSignHom_apply (x : Multiplicative (ZMod 2)) :
    quadSignHom x = if x = 1 then 1 else -1 := by
  rfl

theorem quadSignHom_injective : Function.Injective quadSignHom := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  intro x y h
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · rfl
  · exfalso
    have hval := congrArg Units.val h
    simp [quadSignHom, hne] at hval
    norm_num at hval
  · exfalso
    have hval := congrArg Units.val h
    simp [quadSignHom, hne] at hval
    norm_num at hval
  · rfl

/-- The local unit $-1 \in \mathcal{U}_A = \mathcal{U}_A^{(0)}$ of a non-archimedean local field
$A$. -/
def negOneLocalUnit (A : Type*) [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] : TauCeti.unitFiltration A 0 :=
  ⟨-1, (TauCeti.mem_unitFiltration_zero (-1 : Aˣ)).2 (by simp)⟩

@[simp]
theorem coe_negOneLocalUnit (A : Type*) [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] :
    (negOneLocalUnit A : Aˣ) = -1 := by
  rfl

/-- The local character $\chi_v : \mathcal{U}_v \to \mathbb{Z}/2\mathbb{Z}$ induced by a continuous
character $\chi \in \mathrm{Hom}_c(\mathbb{I}_K^\infty, \mathbb{Z}/2\mathbb{Z})$ via the inclusion
$\mathcal{U}_v \hookrightarrow \mathbb{I}_K^\infty$ (`thesis.tex`, lines 245, 254, 274). -/
def localComponent (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) :=
  χ.toMul.toMonoidHom.comp (ofLocalUnit K v).toMonoidHom

@[simp]
theorem localComponent_apply {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    localComponent K v χ u = χ.toMul (ofLocalUnit K v u) := by
  rfl

@[simp]
theorem localComponent_zero {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    localComponent K v 0 = 1 := by
  ext
  rfl

@[simp]
theorem localComponent_add {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (χ₁ χ₂ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    localComponent K v (χ₁ + χ₂) = localComponent K v χ₁ * localComponent K v χ₂ := by
  ext u
  simp [localComponent, toMul_add]

/-- A local quadratic character $\chi : \mathcal{U}_A \to \mathbb{Z}/2\mathbb{Z}$ is *even* if it
sends $-1$ to $0 \in \mathbb{Z}/2\mathbb{Z}$, and *odd* otherwise (`thesis.tex`, line 452). -/
def IsEvenLocalChar {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) : Prop :=
  χ (negOneLocalUnit A) = 1

@[simp]
theorem isEvenLocalChar_iff {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    IsEvenLocalChar χ ↔ χ (negOneLocalUnit A) = 1 := by
  rfl

/-- Parity sign $\sigma_\chi \in \{+1, -1\} \subset \mathbb{C}$ of a local quadratic character:
$+1$ if $\chi$ is even and $-1$ if $\chi$ is odd (`thesis.tex`, line 459). -/
def localCharParitySign {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) : ℂ := by
  classical
  exact if IsEvenLocalChar χ then 1 else -1

theorem localCharParitySign_def {A : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    localCharParitySign χ = ((quadSignHom (χ (negOneLocalUnit A)) : ℂˣ) : ℂ) := by
  classical
  simp only [localCharParitySign, isEvenLocalChar_iff, quadSignHom_apply]
  split_ifs <;> simp

/-- A continuous integral-idèle character $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$
is *even* if it sends the global unit $-1$ to $0 \in \mathbb{Z}/2\mathbb{Z}$ (`thesis.tex`,
line 452). -/
def IsEvenIntegralIdeleChar {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) : Prop :=
  χ.toMul (unitToIntegralIdele K (-1)) = 1

@[simp]
theorem isEvenIntegralIdeleChar_iff {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    IsEvenIntegralIdeleChar χ ↔ χ.toMul (unitToIntegralIdele K (-1)) = 1 := by
  rfl

/-- Local Artin conductor $f_\chi \in \mathbb{N}$ of a character $\chi : \mathcal{U}_A \to H$ on
the unit group of a non-archimedean local field $A$, defined as the smallest $m \in \mathbb{N}$
such that $\mathcal{U}_A^{(m)} \subseteq \ker \chi$ (`thesis.tex`, lines 258–259). -/
def localArtinConductor {A H : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Group H]
    (χ : TauCeti.unitFiltration A 0 →* H) : ℕ :=
  sInf {m : ℕ | ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
    χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1}

theorem localArtinConductor_def {A H : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Group H]
    (χ : TauCeti.unitFiltration A 0 →* H) :
    localArtinConductor χ = sInf {m : ℕ | ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1} := by
  rfl

@[simp]
theorem localArtinConductor_one {A H : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A]
    [IsNonarchimedeanLocalField A] [Group H] :
    localArtinConductor (1 : TauCeti.unitFiltration A 0 →* H) = 0 := by
  simp [localArtinConductor]

theorem localArtinConductor_le_iff_of_exists {A H : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Group H]
    {χ : TauCeti.unitFiltration A 0 →* H}
    (hex : ∃ m : ℕ, ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
      χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1)
    (n : ℕ) :
    localArtinConductor χ ≤ n ↔
      ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A n) →
        χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le n) hu⟩ = 1 := by
  constructor
  · intro hle u hu
    have hmem : localArtinConductor χ ∈ {m : ℕ | ∀ u : Aˣ, (hu : u ∈ TauCeti.unitFiltration A m) →
        χ ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩ = 1} :=
      Nat.sInf_mem hex
    exact hmem u (TauCeti.unitFiltration_antitone hle hu)
  · intro hn
    exact Nat.sInf_le hn

theorem localArtinConductor_comp_injective {A H H' : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Group H] [Group H']
    {ι : H →* H'} (hι : Function.Injective ι) (χ : TauCeti.unitFiltration A 0 →* H) :
    localArtinConductor (ι.comp χ) = localArtinConductor χ := by
  simp only [localArtinConductor]
  refine congrArg sInf (Set.ext fun m ↦ ?_)
  simp [map_eq_one_iff ι hι]

/-- Global conductor ideal $\mathfrak{f}_\chi = \prod_v \mathfrak{p}_v^{f_{\chi_v}}$ of a continuous
character $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ (`thesis.tex`, lines 270–272). -/
def integralIdeleConductor {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (localComponent K v χ)

theorem integralIdeleConductor_def {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    integralIdeleConductor χ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (localComponent K v χ) := by
  rfl

/-- Absolute conductor $N(\mathfrak{f}_\chi) \in \mathbb{N}$ of a continuous character
$\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ (`thesis.tex`, line 382). -/
def absIntegralIdeleConductor {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) : ℕ :=
  Ideal.absNorm (integralIdeleConductor χ)

theorem absIntegralIdeleConductor_def {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    absIntegralIdeleConductor χ = Ideal.absNorm (integralIdeleConductor χ) := by
  rfl

/-- The global Artin homomorphism $C_K \to \mathrm{Gal}(K)^{\mathrm{ab}}$ read multiplicatively
from the global class formation (`thesis.tex`, lines 183–190). -/
def globalAbsoluteArtinHom (K : Type) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K →* TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  MonoidHom.toAdditive.symm
    (((globalClassFormation K).absoluteArtinMap).comp (globalGroundEquiv K).toAddMonoidHom)

@[simp]
theorem ofMul_globalAbsoluteArtinHom_apply {K : Type} [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    Additive.ofMul (globalAbsoluteArtinHom K c) =
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c)) := by
  rfl

/-- Local character $\mathcal{U}_v \to \mathbb{C}^\times$ induced from a character
$\chi : \mathrm{Gal}(K)^{\mathrm{ab}} \to \mathbb{C}^\times$ along $\mathcal{U}_v \to \mathbb{I}_K
\to C_K \to \mathrm{Gal}(K)^{\mathrm{ab}}$ (`thesis.tex`, lines 259–260). -/
def localCharOfGlobalGalois {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TopologicalAbelianization (AbsoluteGaloisGroup K) →* ℂˣ) :
    TauCeti.unitFiltration (v.adicCompletion K) 0 →* ℂˣ :=
  χ.comp ((globalAbsoluteArtinHom K).comp
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      ((integralIdeles K).subtype.comp (ofLocalUnit K v).toMonoidHom)))

theorem localCharOfGlobalGalois_def {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TopologicalAbelianization (AbsoluteGaloisGroup K) →* ℂˣ) :
    localCharOfGlobalGalois v χ =
      χ.comp ((globalAbsoluteArtinHom K).comp
        ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
          ((integralIdeles K).subtype.comp (ofLocalUnit K v).toMonoidHom))) := by
  rfl

@[simp]
theorem localCharOfGlobalGalois_apply {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (χ : TopologicalAbelianization (AbsoluteGaloisGroup K) →* ℂˣ)
    (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    localCharOfGlobalGalois v χ u =
      χ (globalAbsoluteArtinHom K
        ((IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1 : IdeleGroup (𝓞 K) K) :
          IdeleClassGroup (𝓞 K) K)) := by
  rfl

/-- Global Artin conductor $\mathfrak{f}_\chi = \prod_v \mathfrak{p}_v^{f_{\chi_v}}$ of a character
$\chi : \mathrm{Gal}(K)^{\mathrm{ab}} \to \mathbb{C}^\times$ (`thesis.tex`, lines 259–260). -/
def globalArtinConductor {K : Type} [Field K] [NumberField K]
    (χ : TopologicalAbelianization (AbsoluteGaloisGroup K) →* ℂˣ) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (localCharOfGlobalGalois v χ)

theorem globalArtinConductor_def {K : Type} [Field K] [NumberField K]
    (χ : TopologicalAbelianization (AbsoluteGaloisGroup K) →* ℂˣ) :
    globalArtinConductor χ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ localArtinConductor (localCharOfGlobalGalois v χ) := by
  rfl

/-- Local character $\mathcal{U}_v \to \mathbb{C}^\times$ induced from a character
$\chi : \mathrm{Gal}(L/K) \to \mathbb{C}^\times$ of a finite abelian extension $L/K$ along the
Artin map $\mathcal{U}_v \to \mathbb{I}_K \to C_K \to \mathrm{Gal}(L/K)$ (`thesis.tex`,
lines 259–260, 280–286). -/
def localCharOfAbelianGalois {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    TauCeti.unitFiltration (v.adicCompletion K) 0 →* ℂˣ :=
  χ.comp ((ideleClassArtinMap K L).comp
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      ((integralIdeles K).subtype.comp (ofLocalUnit K v).toMonoidHom)))

theorem localCharOfAbelianGalois_def {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    localCharOfAbelianGalois v χ =
      χ.comp ((ideleClassArtinMap K L).comp
        ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
          ((integralIdeles K).subtype.comp (ofLocalUnit K v).toMonoidHom))) := by
  rfl

@[simp]
theorem localCharOfAbelianGalois_apply {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (χ : (L ≃ₐ[K] L) →* ℂˣ) (u : TauCeti.unitFiltration (v.adicCompletion K) 0) :
    localCharOfAbelianGalois v χ u =
      χ (ideleClassArtinMap K L
        ((IdeleGroup.ofAdicCompletion (𝓞 K) K v u.1 : IdeleGroup (𝓞 K) K) :
          IdeleClassGroup (𝓞 K) K)) := by
  rfl

/-- Global Artin conductor $\mathfrak{f}_\chi = \prod_v \mathfrak{p}_v^{f_{\chi_v}}$ of a character
$\chi : \mathrm{Gal}(L/K) \to \mathbb{C}^\times$ of a finite abelian extension $L/K$ (`thesis.tex`,
lines 280–286). -/
def galoisCharConductor {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (χ : (L ≃ₐ[K] L) →* ℂˣ) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ localArtinConductor (localCharOfAbelianGalois v χ)

theorem galoisCharConductor_def {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (χ : (L ≃ₐ[K] L) →* ℂˣ) :
    galoisCharConductor χ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ localArtinConductor (localCharOfAbelianGalois v χ) := by
  rfl

/-! ### Quadratic extensions, discriminants, and counting functions -/

/-- The type of quadratic field extensions $L/K$ inside the separable closure $K^{\mathrm{sep}}$,
representing isomorphism classes of degree-$2$ extensions of $K$ (`thesis.tex`, lines 59, 200,
237). -/
abbrev QuadraticExtensions (K : Type*) [Field K] : Type _ :=
  {L : IntermediateField K (SeparableClosure K) // Module.finrank K L = 2}

/-- Every quadratic extension $L \in \mathrm{QuadraticExtensions}(K)$ is finite-dimensional over
$K$. -/
instance instFiniteDimensionalQuadraticExtension {K : Type*} [Field K]
    (L : QuadraticExtensions K) : FiniteDimensional K L.1 :=
  Module.finite_of_finrank_pos (by have h := L.2; omega)

/-- Every quadratic extension of a number field $K$ inside $K^{\mathrm{sep}}$ is itself a number
field. -/
instance instNumberFieldQuadraticExtension {K : Type*} [Field K] [NumberField K]
    (L : QuadraticExtensions K) : NumberField L.1 where
  to_charZero := Algebra.charZero_of_charZero K L.1
  to_finiteDimensional := Module.Finite.trans K L.1

/-- Absolute discriminant $\mathfrak{d}_L = |\mathrm{disc}(L)| \in \mathbb{N}$ of a quadratic
extension $L/K$ (`thesis.tex`, lines 59, 82, 377). -/
def quadExtAbsDiscr {K : Type*} [Field K] [NumberField K] (L : QuadraticExtensions K) : ℕ :=
  (NumberField.discr L.1).natAbs

theorem quadExtAbsDiscr_def {K : Type*} [Field K] [NumberField K] (L : QuadraticExtensions K) :
    quadExtAbsDiscr L = (NumberField.discr L.1).natAbs := by
  rfl

/-- Number $a_n$ of quadratic extensions $L/K$ with exact absolute discriminant $\mathfrak{d}_L = n$
(`thesis.tex`, line 377). -/
def quadExtCountExact (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {L : QuadraticExtensions K // quadExtAbsDiscr L = n}

theorem quadExtCountExact_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    quadExtCountExact K n = Nat.card {L : QuadraticExtensions K // quadExtAbsDiscr L = n} := by
  rfl

/-- Cumulative counting function $a_K(n) = \#\{L/K \mid \deg(L/K) = 2,\ \mathfrak{d}_L \le n\}$
(`thesis.tex`, lines 59, 623, 639, 698). -/
def quadExtCountLE (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ n}

theorem quadExtCountLE_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    quadExtCountLE K n = Nat.card {L : QuadraticExtensions K // quadExtAbsDiscr L ≤ n} := by
  rfl

/-- The quadratic-extension counting Dirichlet series $f_K(s) = \sum_{n=1}^\infty a_n n^{-s}$ of a
number field $K$ (`thesis.tex`, lines 373–377; note $a_0 = 0$ since $\mathfrak{d}_L \ge 1$). -/
def countingFunction (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (quadExtCountExact K n : ℂ)) s

theorem countingFunction_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    countingFunction K s = LSeries (fun n ↦ (quadExtCountExact K n : ℂ)) s := by
  rfl

/-- Local Euler factor $g_{\mathfrak{p}}(s) = \sum_\chi N(\mathfrak{p})^{-f_\chi s}$ at a finite
place $\mathfrak{p}$ of $K$, summed over all quadratic characters $\chi : \mathcal{U}_{\mathfrak{p}}
\to \mathbb{Z}/2\mathbb{Z}$ (`thesis.tex`, lines 384–388). -/
def localFactor {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
    (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s)

theorem localFactor_def {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localFactor v s =
      ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) := by
  rfl

/-- Signed ("odd") local Euler factor $g_-(s)_{\mathfrak{p}} = \sum_\chi \sigma_\chi
N(\mathfrak{p})^{-f_\chi s}$ at a finite place $\mathfrak{p}$ of $K$ (`thesis.tex`,
lines 455–459). -/
def oddLocalFactor {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
    localCharParitySign χ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s)

theorem oddLocalFactor_def {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    oddLocalFactor v s =
      ∑ᶠ χ : TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2),
        localCharParitySign χ *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(localArtinConductor χ : ℂ) * s) := by
  rfl

/-- Number of continuous characters $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ with
absolute conductor $n$ (`thesis.tex`, line 412). -/
def charCountExact (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) // absIntegralIdeleConductor χ = n}

theorem charCountExact_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    charCountExact K n =
      Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        absIntegralIdeleConductor χ = n} := by
  rfl

/-- Simplified character counting series $f_0(s) = \sum_{n \ge 1} a_n n^{-s}$ counting continuous
characters $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ by absolute conductor
(`thesis.tex`, line 412). -/
def simplifiedCountingFunction (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (charCountExact K n : ℂ)) s

theorem simplifiedCountingFunction_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    simplifiedCountingFunction K s = LSeries (fun n ↦ (charCountExact K n : ℂ)) s := by
  rfl

/-- Signed character count $b_n$ of continuous characters $\chi : \mathbb{I}_K^\infty \to
\mathbb{Z}/2\mathbb{Z}$ of absolute conductor $n$ that are even minus those that are odd
(`thesis.tex`, line 498). -/
def signedCharCountExact (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℤ :=
  (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n ∧ IsEvenIntegralIdeleChar χ} : ℤ) -
    (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      absIntegralIdeleConductor χ = n ∧ ¬ IsEvenIntegralIdeleChar χ} : ℤ)

theorem signedCharCountExact_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    signedCharCountExact K n =
      (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = n ∧ IsEvenIntegralIdeleChar χ} : ℤ) -
        (Nat.card {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
          absIntegralIdeleConductor χ = n ∧ ¬ IsEvenIntegralIdeleChar χ} : ℤ) := by
  rfl

/-- Signed character counting series $f_-(s) = \sum_{n \ge 1} b_n n^{-s}$ (`thesis.tex`,
line 498). -/
def signedCountingFunction (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (signedCharCountExact K n : ℂ)) s

theorem signedCountingFunction_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    signedCountingFunction K s = LSeries (fun n ↦ (signedCharCountExact K n : ℂ)) s := by
  rfl

/-! ### Dirichlet characters $\chi_4$, $\chi_K$, and $2$-adic Euler factor $B(s)$ -/

/-- Auxiliary computable $\mathbb{Z}$-valued multiplicative character modulo $4$. -/
private def dirichletCharModFourInt : MulChar (ZMod 4) ℤ where
  toFun a := if a = 1 then 1 else if a = 3 then -1 else 0
  map_one' := by decide
  map_mul' a b := by
    have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h4 a with rfl | rfl | rfl | rfl <;>
      rcases h4 b with rfl | rfl | rfl | rfl <;> decide
  map_nonunit' a ha := by
    have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h4 a with rfl | rfl | rfl | rfl
    · decide
    · exact absurd isUnit_one ha
    · have h21 : (2 : ZMod 4) ≠ 1 := by decide
      have h23 : (2 : ZMod 4) ≠ 3 := by decide
      simp [h21, h23]
    · exact absurd (by decide : IsUnit (3 : ZMod 4)) ha

/-- The unique nontrivial Dirichlet character $\chi_4 : (\mathbb{Z}/4\mathbb{Z})^\times \to
\mathbb{C}^\times$ sending $3 \mapsto -1$ (`thesis.tex`, line 563). -/
def dirichletCharModFour : DirichletCharacter ℂ 4 :=
  dirichletCharModFourInt.ringHomComp (Int.castRingHom ℂ)

@[simp]
theorem dirichletCharModFour_zero : dirichletCharModFour (0 : ZMod 4) = 0 := by
  rw [dirichletCharModFour, MulChar.ringHomComp_apply]
  have h0 : dirichletCharModFourInt (0 : ZMod 4) = 0 := by decide
  rw [h0, map_zero]

@[simp]
theorem dirichletCharModFour_one : dirichletCharModFour (1 : ZMod 4) = 1 := by
  exact map_one dirichletCharModFour

@[simp]
theorem dirichletCharModFour_two : dirichletCharModFour (2 : ZMod 4) = 0 := by
  rw [dirichletCharModFour, MulChar.ringHomComp_apply]
  have h2 : dirichletCharModFourInt (2 : ZMod 4) = 0 := by decide
  rw [h2, map_zero]

@[simp]
theorem dirichletCharModFour_three : dirichletCharModFour (3 : ZMod 4) = -1 := by
  rw [dirichletCharModFour, MulChar.ringHomComp_apply]
  have h3 : dirichletCharModFourInt (3 : ZMod 4) = -1 := by decide
  rw [h3, map_neg, map_one]

/-- The Kronecker–Dirichlet character $\chi_K : (\mathbb{Z}/\mathfrak{d}_K\mathbb{Z})^\times \to
\mathbb{C}^\times$ associated to a quadratic number field $K$ (`thesis.tex`, line 564). -/
def quadraticDirichletChar (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    DirichletCharacter ℂ (NumberField.discr K).natAbs :=
  (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)

theorem quadraticDirichletChar_def (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    quadraticDirichletChar K hK =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ) := by
  rfl

/-- The $2$-adic Euler factor $B(s) = \prod_{\mathfrak{p} \mid 2} (1 - N(\mathfrak{p})^{-2s})^{-1}$
of $\zeta_K(2s)$ (`thesis.tex`, line 597). -/
def twoZetaFactor (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
    (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s))⁻¹

theorem twoZetaFactor_def (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    twoZetaFactor K s =
      ∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-2 * s))⁻¹ := by
  rfl

end Papers.arxiv_2109_09848
