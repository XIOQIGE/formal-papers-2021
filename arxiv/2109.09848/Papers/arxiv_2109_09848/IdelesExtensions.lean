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
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2109_09848.Defs
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Existence
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdentityComponent
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Idèles, Artin Reciprocity, and Quadratic Extensions

This module formalizes Sections 4 and 5 of Alexandr Beneš, *Counting extensions of imaginary
quadratic fields* (`arXiv:2109.09848v1`), building on the shared definitions in `Defs.lean` and
the global class field theory of `TauCeti`.

## Main declarations

* `Papers.«arxiv-2109.09848».ideleClassToClassGroup`: the surjective homomorphism
  $C_K \to \mathrm{Cl}_K$ with kernel $\mathbb{I}_K^\infty K^\times / K^\times$, together with
  `integralIdelesQuotEquivClassSubgroup` and `range_unitToIntegralIdele`.
* `Papers.«arxiv-2109.09848».continuous_globalAbsoluteArtinHom`,
  `surjective_globalAbsoluteArtinHom`, `ker_globalAbsoluteArtinHom`, and
  `ideleClassQuotConnectedEquivAbelianization`: global Artin reciprocity
  $C_K / C_K^\circ \simeq_t \mathrm{Gal}(K)^{\mathrm{ab}}$.
* `Papers.«arxiv-2109.09848».ideleClassHomZModTwoEquiv` and
  `ideleClassDualEquivIntegralIdelesQuotDual`: restriction isomorphisms for abstract and
  continuous $\mathbb{Z}/2\mathbb{Z}$-characters when $h_K$ is odd.
* `Papers.«arxiv-2109.09848».quadraticExtensionsEquivDual`: bijection between quadratic extensions
  $L/K$ and nonzero continuous characters $C_K \to \mathbb{Z}/2\mathbb{Z}$ via the Artin map.
* `Papers.«arxiv-2109.09848».integralIdeleDualEquivLocalChars`: decomposition of continuous
  characters $\mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ as finitely supported products of
  local characters $\mathcal{U}_{\mathfrak{p}} \to \mathbb{Z}/2\mathbb{Z}$.
* `Papers.«arxiv-2109.09848».quadraticExtensionsEquivLocalCharFamilies`: classification of quadratic
  extensions of totally complex number fields with odd class number, together with
  `counterexample_zero_family_no_quadratic_extension` documenting the omitted nontriviality
  condition in Theorem `\label{galois}`.

## Source correspondence

* Section 4 (`thesis.tex`, lines 167–179, 243): `ideleClassToClassGroup`,
  `ker_ideleClassToClassGroup`, `integralIdelesQuotEquivClassSubgroup`, and
  `range_unitToIntegralIdele`.
* Section 4, Theorem (`thesis.tex`, lines 183–190): `continuous_globalAbsoluteArtinHom`,
  `surjective_globalAbsoluteArtinHom`, `ker_globalAbsoluteArtinHom`, and
  `ideleClassQuotConnectedEquivAbelianization`.
* Section 5, Theorems (`thesis.tex`, lines 203–205, 227–229): `ideleClassHomZModTwoEquiv` and
  `ideleClassDualEquivIntegralIdelesQuotDual`.
* Section 5, Lemma `\label{correspond}` (`thesis.tex`, lines 236–238):
  `quadraticExtensionsEquivDual`.
* Section 5, Lemma `\label{technic}` (`thesis.tex`, lines 244–246):
  `integralIdeleDualEquivLocalChars`.
* Section 5, Theorem `\label{galois}` (`thesis.tex`, lines 253–255):
  `quadraticExtensionsEquivLocalCharFamilies` and
  `quadraticExtensionsEquivEvenLocalCharFamilies`.

## Formalization notes

In `thesis.tex` (lines 253–255), Theorem `\label{galois}` omits the condition $\chi \neq 0$ (which
is subtracted later in Section 7 at line 521). See
`counterexample_zero_family_no_quadratic_extension` for a witness on $\mathbb{Q}(\sqrt{-7})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory

/-! ### Helper lemmas -/

private theorem mul_zmod_two_eq_one_or_ofAdd_one (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem mul_zmod_two_sq_eq_one (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [← ofAdd_nsmul]
  change Multiplicative.ofAdd (2 • a) = Multiplicative.ofAdd 0
  have h2 : ∀ x : ZMod 2, 2 • x = 0 := by decide
  rw [h2 a]

private theorem mul_zmod_two_pow_odd_eq_self (z : Multiplicative (ZMod 2)) {n : ℕ}
    (hn : Odd n) : z ^ n = z := by
  rcases hn with ⟨k, rfl⟩
  rw [pow_add, pow_mul, mul_zmod_two_sq_eq_one, one_pow, one_mul, pow_one]

private theorem mul_zmod_two_hom_eq_of_ker_eq {G : Type*} [Group G]
    {f g : G →* Multiplicative (ZMod 2)} (hker : f.ker = g.ker) : f = g := by
  ext x
  have hiff : f x = 1 ↔ g x = 1 := by rw [← MonoidHom.mem_ker, hker, MonoidHom.mem_ker]
  rcases mul_zmod_two_eq_one_or_ofAdd_one (f x) with hf | hf <;>
    rcases mul_zmod_two_eq_one_or_ofAdd_one (g x) with hg | hg
  · rw [hf, hg]
  · exfalso
    have h1 : g x = 1 := hiff.mp hf
    rw [hg] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  · exfalso
    have h1 : f x = 1 := hiff.mpr hg
    rw [hf] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  · rw [hf, hg]

private theorem mul_zmod_two_hom_surjective_iff_ne_one {G : Type*} [Group G]
    (f : G →* Multiplicative (ZMod 2)) : Function.Surjective f ↔ f ≠ 1 := by
  constructor
  · intro hsurj h1
    obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 2))
    rw [h1, MonoidHom.one_apply] at hx
    exact absurd (Multiplicative.ofAdd.injective hx.symm) (by decide)
  · intro hne y
    have hex : ∃ x : G, f x ≠ 1 := by
      by_contra h
      push Not at h
      exact hne (MonoidHom.ext h)
    obtain ⟨x, hx⟩ := hex
    rcases mul_zmod_two_eq_one_or_ofAdd_one (f x) with h1 | hx1
    · exact absurd h1 hx
    · rcases mul_zmod_two_eq_one_or_ofAdd_one y with rfl | rfl
      · exact ⟨1, map_one f⟩
      · exact ⟨x, hx1⟩

private theorem continuous_finset_prod {ι X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x ↦ ∏ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.mul hfs).congr fun x ↦ (Finset.prod_insert (f := fun i ↦ f i x) ha).symm

/-! ### Idèle exact sequence and second isomorphism theorem (`thesis.tex:167-179, 243`) -/

/-- The integral idèles $\mathbb{I}_K^\infty$ coincide with
`ideleCongruenceSubgroup (Modulus.one K)`. -/
theorem integralIdeles_eq_ideleCongruenceSubgroup_one (K : Type*) [Field K] [NumberField K] :
    integralIdeles K = ideleCongruenceSubgroup (Modulus.one K) := by
  ext x
  rw [mem_integralIdeles_iff, mem_ideleCongruenceSubgroup_one_iff]

/-- The subgroup $\mathbb{I}_K^\infty$ is open in the idèle group $\mathbb{I}_K$
(`thesis.tex`, line 233). -/
theorem isOpen_integralIdeles (K : Type*) [Field K] [NumberField K] :
    IsOpen (integralIdeles K : Set (IdeleGroup (𝓞 K) K)) := by
  rw [integralIdeles_eq_ideleCongruenceSubgroup_one]
  exact isOpen_ideleCongruenceSubgroup (Modulus.one K)

/-- The idèle-class subgroup $\mathbb{I}_K^\infty K^\times / K^\times$ coincides with
`raySubgroup (Modulus.one K)`. -/
theorem integralIdeleClassSubgroup_eq_raySubgroup_one (K : Type*) [Field K] [NumberField K] :
    integralIdeleClassSubgroup K = raySubgroup (Modulus.one K) := by
  ext c
  rw [mem_integralIdeleClassSubgroup_iff, mem_raySubgroup_iff,
    integralIdeles_eq_ideleCongruenceSubgroup_one]
  rfl

/-- The subgroup $\mathbb{I}_K^\infty K^\times / K^\times$ is open in $C_K$
(`thesis.tex`, line 233). -/
theorem isOpen_integralIdeleClassSubgroup (K : Type*) [Field K] [NumberField K] :
    IsOpen (integralIdeleClassSubgroup K : Set (IdeleClassGroup (𝓞 K) K)) := by
  rw [integralIdeleClassSubgroup_eq_raySubgroup_one]
  exact isOpen_raySubgroup (Modulus.one K)

/-- Canonical surjective homomorphism $C_K \to \mathrm{Cl}_K$ (`thesis.tex`, lines 164, 172). -/
def ideleClassToClassGroup (K : Type*) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K →* ClassGroup (𝓞 K) :=
  (oneEquivClassGroup (K := K)).toMonoidHom.comp (rayClassQuotient (Modulus.one K))

theorem ideleClassToClassGroup_def (K : Type*) [Field K] [NumberField K] :
    ideleClassToClassGroup K =
      (oneEquivClassGroup (K := K)).toMonoidHom.comp (rayClassQuotient (Modulus.one K)) := by
  rfl

@[simp]
theorem ideleClassToClassGroup_apply (K : Type*) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassToClassGroup K c = oneEquivClassGroup (rayClassQuotient (Modulus.one K) c) := by
  rfl

/-- The homomorphism $C_K \to \mathrm{Cl}_K$ is surjective (`thesis.tex`, lines 164, 172). -/
theorem ideleClassToClassGroup_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (ideleClassToClassGroup K) :=
  oneEquivClassGroup.surjective.comp (rayClassQuotient_surjective (Modulus.one K))

/-- The kernel of $C_K \to \mathrm{Cl}_K$ is $\mathbb{I}_K^\infty K^\times / K^\times$
(`thesis.tex`, lines 167–175). -/
@[simp]
theorem ker_ideleClassToClassGroup (K : Type*) [Field K] [NumberField K] :
    (ideleClassToClassGroup K).ker = integralIdeleClassSubgroup K := by
  ext c
  rw [MonoidHom.mem_ker, ideleClassToClassGroup_apply, MulEquiv.map_eq_one_iff,
    ← MonoidHom.mem_ker, ker_rayClassQuotient, integralIdeleClassSubgroup_eq_raySubgroup_one]

/-- Exactness of $0 \to \mathbb{I}_K^\infty K^\times / K^\times \to C_K \to \mathrm{Cl}_K \to 0$
(`thesis.tex`, lines 167–175). -/
theorem range_integralIdeleClass_subtype (K : Type*) [Field K] [NumberField K] :
    (integralIdeleClassSubgroup K).subtype.range = (ideleClassToClassGroup K).ker := by
  rw [Subgroup.range_subtype, ker_ideleClassToClassGroup]

/-- Isomorphism $C_K / (\mathbb{I}_K^\infty K^\times / K^\times) \simeq^* \mathrm{Cl}_K$
(`thesis.tex`, lines 167–175). -/
def ideleClassQuotEquivClassGroup (K : Type*) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K ⧸ integralIdeleClassSubgroup K ≃* ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_ideleClassToClassGroup K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ideleClassToClassGroup K)
      (ideleClassToClassGroup_surjective K))

@[simp]
theorem ideleClassQuotEquivClassGroup_mk (K : Type*) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassQuotEquivClassGroup K (QuotientGroup.mk c) = ideleClassToClassGroup K c := by
  rw [ideleClassQuotEquivClassGroup, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ c

/-- Continuous surjective homomorphism $\mathbb{I}_K^\infty \to
\mathbb{I}_K^\infty K^\times / K^\times$. -/
def integralIdelesToClassSubgroup (K : Type*) [Field K] [NumberField K] :
    integralIdeles K →ₜ* integralIdeleClassSubgroup K where
  toFun x := ⟨(x : IdeleClassGroup (𝓞 K) K), mem_integralIdeleClassSubgroup_iff.2 ⟨x.1, x.2, rfl⟩⟩
  map_one' := by ext1; simp
  map_mul' x y := by ext1; simp
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_integralIdelesToClassSubgroup_apply (K : Type*) [Field K] [NumberField K]
    (x : integralIdeles K) :
    (integralIdelesToClassSubgroup K x : IdeleClassGroup (𝓞 K) K) =
      (x : IdeleClassGroup (𝓞 K) K) := by
  rfl

private theorem integralIdelesToClassSubgroup_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (integralIdelesToClassSubgroup K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, rfl⟩ := mem_integralIdeleClassSubgroup_iff.1 hc
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem ker_integralIdelesToClassSubgroup (K : Type*) [Field K] [NumberField K] :
    (integralIdelesToClassSubgroup K).toMonoidHom.ker = principalIntegralIdeles K := by
  ext x
  simp [integralIdelesToClassSubgroup, QuotientGroup.eq_one_iff]

private theorem isOpenMap_integralIdelesToClassSubgroup (K : Type*) [Field K] [NumberField K] :
    IsOpenMap (integralIdelesToClassSubgroup K) := by
  intro U hU
  have hU_open_G : IsOpen ((Subtype.val : integralIdeles K → IdeleGroup (𝓞 K) K) '' U) :=
    (isOpen_integralIdeles K).isOpenMap_subtype_val U hU
  have hmk_open : IsOpen ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
      ((Subtype.val : integralIdeles K → IdeleGroup (𝓞 K) K) '' U)) :=
    (QuotientGroup.isOpenQuotientMap_mk (G := IdeleGroup (𝓞 K) K)
      (N := IdeleGroup.principalSubgroup (𝓞 K) K)).isOpenMap _ hU_open_G
  have himg : (integralIdelesToClassSubgroup K) '' U =
      (Subtype.val : integralIdeleClassSubgroup K → IdeleClassGroup (𝓞 K) K) ⁻¹'
        ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
          ((Subtype.val : integralIdeles K → IdeleGroup (𝓞 K) K) '' U)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hxU, hxy⟩
      exact ⟨x.1, ⟨x, hxU, rfl⟩, by simpa using congrArg Subtype.val hxy⟩
    · rintro ⟨a, ⟨x, hxU, rfl⟩, hax⟩
      exact ⟨x, hxU, Subtype.ext hax⟩
  rw [himg]
  exact hmk_open.preimage continuous_subtype_val

/-- Topological second isomorphism theorem
$\mathbb{I}_K^\infty / (\mathbb{I}_K^\infty \cap K^\times) \simeq_t^*
\mathbb{I}_K^\infty K^\times / K^\times$ (`thesis.tex`, lines 179, 226, 233). -/
def integralIdelesQuotEquivClassSubgroup (K : Type*) [Field K] [NumberField K] :
    integralIdeles K ⧸ principalIntegralIdeles K ≃ₜ* integralIdeleClassSubgroup K :=
  let e : integralIdeles K ⧸ principalIntegralIdeles K ≃* integralIdeleClassSubgroup K :=
    (QuotientGroup.quotientMulEquivOfEq (ker_integralIdelesToClassSubgroup K).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (integralIdelesToClassSubgroup K).toMonoidHom
        (integralIdelesToClassSubgroup_surjective K))
  have he_mk : ∀ x : integralIdeles K,
      e (QuotientGroup.mk x) = integralIdelesToClassSubgroup K x := fun x ↦ by
    change QuotientGroup.quotientKerEquivOfSurjective
        (integralIdelesToClassSubgroup K).toMonoidHom
        (integralIdelesToClassSubgroup_surjective K)
        (QuotientGroup.quotientMulEquivOfEq (ker_integralIdelesToClassSubgroup K).symm
          (QuotientGroup.mk x)) = integralIdelesToClassSubgroup K x
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ x
  have hcont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk (principalIntegralIdeles K)).continuous_iff]
    exact (integralIdelesToClassSubgroup K).continuous_toFun.congr fun x ↦ (he_mk x).symm
  have hcont_symm : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : e.symm ⁻¹' U = e '' U := by
      ext y
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, by
        rintro ⟨x, hx, rfl⟩
        rw [Set.mem_preimage, e.symm_apply_apply]
        exact hx⟩
    rw [hpre]
    have hmk_pre : IsOpen ((QuotientGroup.mk :
        integralIdeles K → integralIdeles K ⧸ principalIntegralIdeles K) ⁻¹' U) :=
      hU.preimage QuotientGroup.continuous_mk
    have himg : e '' U = (integralIdelesToClassSubgroup K) ''
        ((QuotientGroup.mk :
          integralIdeles K → integralIdeles K ⧸ principalIntegralIdeles K) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨x, hqU, (he_mk x).symm⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨QuotientGroup.mk x, hxU, he_mk x⟩
    rw [himg]
    exact isOpenMap_integralIdelesToClassSubgroup K _ hmk_pre
  { e with
    continuous_toFun := hcont
    continuous_invFun := hcont_symm }

@[simp]
theorem integralIdelesQuotEquivClassSubgroup_mk (K : Type*) [Field K] [NumberField K]
    (x : integralIdeles K) :
    integralIdelesQuotEquivClassSubgroup K (QuotientGroup.mk x) =
      integralIdelesToClassSubgroup K x := by
  change QuotientGroup.quotientKerEquivOfSurjective
      (integralIdelesToClassSubgroup K).toMonoidHom
      (integralIdelesToClassSubgroup_surjective K)
      (QuotientGroup.quotientMulEquivOfEq (ker_integralIdelesToClassSubgroup K).symm
        (QuotientGroup.mk x)) = integralIdelesToClassSubgroup K x
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ x

/-- Continuous inclusion $\mathbb{I}_K^\infty / (\mathbb{I}_K^\infty \cap K^\times) \hookrightarrow
C_K$ (`thesis.tex`, lines 226, 232). -/
def integralIdelesQuotToIdeleClass (K : Type*) [Field K] [NumberField K] :
    integralIdeles K ⧸ principalIntegralIdeles K →ₜ* IdeleClassGroup (𝓞 K) K :=
  (TauCeti.ContinuousMonoidHom.subgroupSubtype (integralIdeleClassSubgroup K)).comp
    (integralIdelesQuotEquivClassSubgroup K :
      integralIdeles K ⧸ principalIntegralIdeles K →ₜ* integralIdeleClassSubgroup K)

@[simp]
theorem integralIdelesQuotToIdeleClass_mk (K : Type*) [Field K] [NumberField K]
    (x : integralIdeles K) :
    integralIdelesQuotToIdeleClass K (QuotientGroup.mk x) = (x : IdeleClassGroup (𝓞 K) K) := by
  rw [integralIdelesQuotToIdeleClass, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_coe, ContinuousMonoidHom.subgroupSubtype_apply,
    integralIdelesQuotEquivClassSubgroup_mk, coe_integralIdelesToClassSubgroup_apply]

/-- The diagonal embedding $\mathcal{O}_K^\times \to \mathbb{I}_K^\infty$ is injective. -/
theorem unitToIntegralIdele_injective (K : Type*) [Field K] [NumberField K] :
    Function.Injective (unitToIntegralIdele K) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun x : integralIdeles K ↦ ((x : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) h
  rw [coe_unitToIntegralIdele_apply, coe_unitToIntegralIdele_apply] at h1
  change algebraMap K (AdeleRing (𝓞 K) K) ((u₁ : 𝓞 K) : K) =
    algebraMap K (AdeleRing (𝓞 K) K) ((u₂ : 𝓞 K) : K) at h1
  exact Units.ext ((IsFractionRing.injective (𝓞 K) K)
    ((NumberField.AdeleRing.algebraMap_injective (𝓞 K) K) h1))

/-- Principal integral idèles are precisely the global units: $\mathbb{I}_K^\infty \cap K^\times
= \mathcal{O}_K^\times$ (`thesis.tex`, line 243). -/
@[simp]
theorem range_unitToIntegralIdele (K : Type*) [Field K] [NumberField K] :
    (unitToIntegralIdele K).range = principalIntegralIdeles K := by
  ext x
  rw [MonoidHom.mem_range, mem_principalIntegralIdeles_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u,
      (coe_unitToIntegralIdele_apply u).symm⟩
  · rintro ⟨a, ha⟩
    have hx_mem : (x : IdeleGroup (𝓞 K) K) ∈ ideleCongruenceSubgroup (Modulus.one K) := by
      rw [← integralIdeles_eq_ideleCongruenceSubgroup_one]
      exact x.2
    have hunit_mem : IdeleGroup.unitEmbedding (𝓞 K) K a ∈
        ideleCongruenceSubgroup (Modulus.one K) := by
      simpa [ha] using hx_mem
    obtain ⟨u, -, hu⟩ := unitEmbedding_mem_ideleCongruenceSubgroup_iff.1 hunit_mem
    refine ⟨u, Subtype.ext ?_⟩
    rw [coe_unitToIntegralIdele_apply, hu]
    exact ha

/-- For an imaginary quadratic field $K$ of discriminant $\neq -4, -3$, every principal integral
idèle is $1$ or the image of $-1$ (`thesis.tex`, line 243). -/
theorem eq_one_or_neg_one_of_mem_principalIntegralIdeles {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (h4 : NumberField.discr K ≠ -4) (h3 : NumberField.discr K ≠ -3)
    {x : integralIdeles K} (hx : x ∈ principalIntegralIdeles K) :
    x = 1 ∨ x = unitToIntegralIdele K (-1) := by
  rw [← range_unitToIntegralIdele] at hx
  rcases hx with ⟨u, rfl⟩
  rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK h4 h3 u with rfl | rfl
  · exact Or.inl (map_one _)
  · exact Or.inr rfl

/-! ### Global Artin reciprocity (`thesis.tex:183-190`) -/

/-- The global Artin homomorphism $C_K \to \mathrm{Gal}(K)^{\mathrm{ab}}$ is continuous
(`thesis.tex`, lines 183–189). -/
theorem continuous_globalAbsoluteArtinHom (K : Type) [Field K] [NumberField K] :
    Continuous (globalAbsoluteArtinHom K) := by
  have hclosed : IsClosed ((commutator (AbsoluteGaloisGroup K)).topologicalClosure :
      Set (AbsoluteGaloisGroup K)) := Subgroup.isClosed_topologicalClosure _
  rw [TauCeti.continuous_iff_forall_continuous_mk]
  intro U
  let Uopen : OpenSubgroup (TopologicalAbelianization (AbsoluteGaloisGroup K)) := U.toOpenSubgroup
  obtain ⟨V, hV⟩ := ClassFormation.exists_absoluteArtinMap_mem_iff (globalClassFormation K) Uopen
  let q : IdeleClassGroup (𝓞 K) K →*
      TopologicalAbelianization (AbsoluteGaloisGroup K) ⧸ U.toSubgroup :=
    (QuotientGroup.mk' U.toSubgroup).comp (globalAbsoluteArtinHom K)
  have hker : q.ker = globalNormSubgroup K V := by
    ext c
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    have hga : globalAbsoluteArtinHom K c =
        ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul :=
      congrArg Additive.toMul (ofMul_globalAbsoluteArtinHom_apply c)
    change globalAbsoluteArtinHom K c ∈ Uopen ↔ c ∈ globalNormSubgroup K V
    rw [hga, mem_globalNormSubgroup_iff, hV]
  exact MonoidHom.continuous_of_isOpen_ker q (by rw [hker]; exact isOpen_globalNormSubgroup K V)

/-- The global Artin homomorphism bundled as a continuous homomorphism
$C_K \to_t^* \mathrm{Gal}(K)^{\mathrm{ab}}$ (`thesis.tex`, lines 183–189). -/
def globalAbsoluteArtinHomCont (K : Type) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K →ₜ* TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  ⟨globalAbsoluteArtinHom K, continuous_globalAbsoluteArtinHom K⟩

@[simp]
theorem coe_globalAbsoluteArtinHomCont (K : Type) [Field K] [NumberField K] :
    (globalAbsoluteArtinHomCont K : IdeleClassGroup (𝓞 K) K →*
      TopologicalAbelianization (AbsoluteGaloisGroup K)) = globalAbsoluteArtinHom K := by
  rfl

/-- The kernel of the global Artin map $C_K \to \mathrm{Gal}(K)^{\mathrm{ab}}$ is $C_K^\circ$
(`thesis.tex`, lines 189–190). -/
@[simp]
theorem ker_globalAbsoluteArtinHom (K : Type) [Field K] [NumberField K] :
    (globalAbsoluteArtinHom K).ker =
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) := by
  ext c
  rw [MonoidHom.mem_ker]
  have hiff : globalAbsoluteArtinHom K c = 1 ↔
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c)) = 0 := by
    rw [← ofMul_globalAbsoluteArtinHom_apply]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Additive.ofMul.injective h⟩
  rw [hiff, ClassFormation.absoluteArtinMap_eq_zero_iff]
  constructor
  · intro h
    rw [← iInf_raySubgroup, Subgroup.mem_iInf]
    intro 𝔪
    obtain ⟨V, -, hV⟩ := globalAbelianExistence (K := K) (isOpen_raySubgroup 𝔪)
    rw [← hV, mem_globalNormSubgroup_iff]
    exact h V
  · intro hc V
    rw [← mem_globalNormSubgroup_iff]
    exact Subgroup.connectedComponentOfOne_le_of_isOpen (isOpen_globalNormSubgroup K V) hc

private theorem t2Space_topologicalAbelianization (K : Type) [Field K] :
    T2Space (TopologicalAbelianization (AbsoluteGaloisGroup K)) := by
  have hclosed : IsClosed ((commutator (AbsoluteGaloisGroup K)).topologicalClosure :
      Set (AbsoluteGaloisGroup K)) := Subgroup.isClosed_topologicalClosure _
  have hT3 : T3Space (TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    QuotientGroup.instT3Space _ (hN := hclosed)
  exact @T25Space.t2Space _ _ hT3.t25Space

/-- The global Artin map $C_K \to \mathrm{Gal}(K)^{\mathrm{ab}}$ is surjective
(`thesis.tex`, lines 189–190). -/
theorem surjective_globalAbsoluteArtinHom (K : Type) [Field K] [NumberField K] :
    Function.Surjective (globalAbsoluteArtinHom K) := by
  have hT2 := t2Space_topologicalAbelianization K
  have hd : DenseRange (globalAbsoluteArtinHom K) := by
    have hda := ClassFormation.denseRange_absoluteArtinMap (globalClassFormation K)
    have hfun : (globalAbsoluteArtinHom K : IdeleClassGroup (𝓞 K) K →
        TopologicalAbelianization (AbsoluteGaloisGroup K)) =
        Additive.toMul ∘ (globalClassFormation K).absoluteArtinMap ∘
          (globalGroundEquiv K) ∘ Additive.ofMul := by
      ext c
      exact congrArg Additive.toMul (ofMul_globalAbsoluteArtinHom_apply c)
    have hsurj : Function.Surjective (⇑(globalGroundEquiv K) ∘ ⇑Additive.ofMul) :=
      (globalGroundEquiv K).surjective.comp Additive.ofMul.surjective
    rw [hfun, DenseRange, ← Function.comp_assoc,
      hsurj.range_comp (⇑Additive.toMul ∘ ⇑(globalClassFormation K).absoluteArtinMap)]
    exact Additive.toMul.surjective.denseRange.comp hda continuous_toMul
  let qbar : IdeleClassGroup (𝓞 K) K ⧸
        Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) →*
      TopologicalAbelianization (AbsoluteGaloisGroup K) :=
    QuotientGroup.lift _ (globalAbsoluteArtinHom K) (fun _ hc ↦
      (ker_globalAbsoluteArtinHom K).ge hc)
  have hcont_qbar : Continuous qbar := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact (continuous_globalAbsoluteArtinHom K).congr fun _ ↦ rfl
  have hcompact_range : IsCompact (Set.range qbar) := isCompact_range hcont_qbar
  have hrange_eq : Set.range qbar = Set.range (globalAbsoluteArtinHom K) := by
    ext g
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨QuotientGroup.mk c, hc⟩⟩
    rintro ⟨q, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨c, rfl⟩
  have hclosed_range : IsClosed (Set.range (globalAbsoluteArtinHom K)) :=
    @IsCompact.isClosed _ _ hT2 _ (by rw [← hrange_eq]; exact hcompact_range)
  rw [← Set.range_eq_univ, ← hclosed_range.closure_eq, hd.closure_range]

/-- Artin reciprocity as a topological group isomorphism
$C_K / C_K^\circ \simeq_t^* \mathrm{Gal}(K)^{\mathrm{ab}}$ (`thesis.tex`, lines 183–190, 240). -/
def ideleClassQuotConnectedEquivAbelianization (K : Type) [Field K] [NumberField K] :
    IdeleClassGroup (𝓞 K) K ⧸ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≃ₜ*
      TopologicalAbelianization (AbsoluteGaloisGroup K) :=
  have _hT2 : T2Space (TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    t2Space_topologicalAbelianization K
  let e : IdeleClassGroup (𝓞 K) K ⧸
        Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≃*
      TopologicalAbelianization (AbsoluteGaloisGroup K) :=
    (QuotientGroup.quotientMulEquivOfEq (ker_globalAbsoluteArtinHom K).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (globalAbsoluteArtinHom K)
        (surjective_globalAbsoluteArtinHom K))
  have he_mk : ∀ c : IdeleClassGroup (𝓞 K) K,
      e (QuotientGroup.mk c) = globalAbsoluteArtinHom K c := fun c ↦ by
    change QuotientGroup.quotientKerEquivOfSurjective (globalAbsoluteArtinHom K)
        (surjective_globalAbsoluteArtinHom K)
        (QuotientGroup.quotientMulEquivOfEq (ker_globalAbsoluteArtinHom K).symm
          (QuotientGroup.mk c)) = globalAbsoluteArtinHom K c
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ c
  have hcont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact (continuous_globalAbsoluteArtinHom K).congr fun c ↦ (he_mk c).symm
  { e with
    continuous_toFun := hcont
    continuous_invFun := hcont.continuous_symm_of_equiv_compact_to_t2 }

@[simp]
theorem ideleClassQuotConnectedEquivAbelianization_mk (K : Type) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassQuotConnectedEquivAbelianization K (QuotientGroup.mk c) =
      globalAbsoluteArtinHom K c := by
  change QuotientGroup.quotientKerEquivOfSurjective (globalAbsoluteArtinHom K)
      (surjective_globalAbsoluteArtinHom K)
      (QuotientGroup.quotientMulEquivOfEq (ker_globalAbsoluteArtinHom K).symm
        (QuotientGroup.mk c)) = globalAbsoluteArtinHom K c
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk _ _ c

/-! ### Restriction isomorphisms for odd class number (`thesis.tex:203-205, 227-229`) -/

/-- Raising any idèle class to the class number $h_K$ lands in
$\mathbb{I}_K^\infty K^\times / K^\times$. -/
theorem pow_classNumber_mem_integralIdeleClassSubgroup (K : Type*) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    c ^ NumberField.classNumber K ∈ integralIdeleClassSubgroup K := by
  rw [← ker_ideleClassToClassGroup, MonoidHom.mem_ker, map_pow, NumberField.classNumber]
  exact pow_card_eq_one

/-- For a number field $K$ with odd class number, restriction induces an isomorphism
$\mathrm{Hom}(C_K, \mathbb{Z}/2\mathbb{Z}) \simeq^*
\mathrm{Hom}(\mathbb{I}_K^\infty K^\times / K^\times, \mathbb{Z}/2\mathbb{Z})$
(`thesis.tex`, lines 203–205). -/
def ideleClassHomZModTwoEquiv (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) :
    (IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)) ≃*
      (integralIdeleClassSubgroup K →* Multiplicative (ZMod 2)) where
  toFun ψ := ψ.comp (integralIdeleClassSubgroup K).subtype
  invFun φ :=
    { toFun c :=
        φ ⟨c ^ NumberField.classNumber K, pow_classNumber_mem_integralIdeleClassSubgroup K c⟩
      map_one' := by
        have h1 : (⟨(1 : IdeleClassGroup (𝓞 K) K) ^ NumberField.classNumber K,
            pow_classNumber_mem_integralIdeleClassSubgroup K 1⟩ :
            integralIdeleClassSubgroup K) = 1 := by ext1; simp
        rw [h1, map_one]
      map_mul' c₁ c₂ := by
        have hm : (⟨(c₁ * c₂) ^ NumberField.classNumber K,
            pow_classNumber_mem_integralIdeleClassSubgroup K (c₁ * c₂)⟩ :
            integralIdeleClassSubgroup K) =
            ⟨c₁ ^ NumberField.classNumber K,
              pow_classNumber_mem_integralIdeleClassSubgroup K c₁⟩ *
            ⟨c₂ ^ NumberField.classNumber K,
              pow_classNumber_mem_integralIdeleClassSubgroup K c₂⟩ := by
          ext1; exact mul_pow c₁ c₂ (NumberField.classNumber K)
        rw [hm, map_mul] }
  left_inv ψ := by
    ext c
    change ψ (c ^ NumberField.classNumber K) = ψ c
    rw [map_pow]
    exact mul_zmod_two_pow_odd_eq_self (ψ c) hodd
  right_inv φ := by
    ext ⟨c, hc⟩
    change φ ⟨c ^ NumberField.classNumber K, pow_classNumber_mem_integralIdeleClassSubgroup K c⟩ =
      φ ⟨c, hc⟩
    have hpow : (⟨c ^ NumberField.classNumber K,
        pow_classNumber_mem_integralIdeleClassSubgroup K c⟩ : integralIdeleClassSubgroup K) =
        (⟨c, hc⟩ : integralIdeleClassSubgroup K) ^ NumberField.classNumber K := by ext1; simp
    rw [hpow, map_pow]
    exact mul_zmod_two_pow_odd_eq_self (φ ⟨c, hc⟩) hodd
  map_mul' _ _ := rfl

@[simp]
theorem ideleClassHomZModTwoEquiv_apply (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K))
    (ψ : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)) :
    ideleClassHomZModTwoEquiv K hodd ψ = ψ.comp (integralIdeleClassSubgroup K).subtype := by
  rfl

@[simp]
theorem ideleClassHomZModTwoEquiv_symm_apply (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K))
    (φ : integralIdeleClassSubgroup K →* Multiplicative (ZMod 2))
    (c : IdeleClassGroup (𝓞 K) K) :
    (ideleClassHomZModTwoEquiv K hodd).symm φ c =
      φ ⟨c ^ NumberField.classNumber K, pow_classNumber_mem_integralIdeleClassSubgroup K c⟩ := by
  rfl

/-- For a number field $K$ with odd class number, restriction along the open inclusion
$\mathbb{I}_K^\infty K^\times / K^\times \hookrightarrow C_K$ induces a linear isomorphism of
continuous $\mathbb{Z}/2\mathbb{Z}$-duals (`thesis.tex`, lines 227–234). -/
def ideleClassDualEquivIntegralClassDual (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) :
    TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) ≃ₗ[ZMod 2]
      TauCeti.continuousZModDual 2 (integralIdeleClassSubgroup K) :=
  let f : integralIdeleClassSubgroup K →ₜ* IdeleClassGroup (𝓞 K) K :=
    TauCeti.ContinuousMonoidHom.subgroupSubtype (integralIdeleClassSubgroup K)
  have hbij : Function.Bijective (f.continuousZModDualMap (n := 2)) := by
    constructor
    · intro χ₁ χ₂ h
      apply Additive.toMul.injective
      apply ContinuousMonoidHom.toMonoidHom_injective
      apply (ideleClassHomZModTwoEquiv K hodd).injective
      ext ⟨c, hc⟩
      have h' := congrArg (fun ξ : TauCeti.continuousZModDual 2 (integralIdeleClassSubgroup K) ↦
        ξ.toMul ⟨c, hc⟩) h
      simpa [f] using h'
    · intro φ
      let ψ₀ : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2) :=
        (ideleClassHomZModTwoEquiv K hodd).symm φ.toMul.toMonoidHom
      have hker_φ : IsOpen (φ.toMul.toMonoidHom.ker : Set (integralIdeleClassSubgroup K)) :=
        φ.toMul.continuous_toFun.isOpen_preimage {1} (isOpen_discrete _)
      have hmap_open : IsOpen ((φ.toMul.toMonoidHom.ker.map
          (integralIdeleClassSubgroup K).subtype : Subgroup (IdeleClassGroup (𝓞 K) K)) :
          Set (IdeleClassGroup (𝓞 K) K)) :=
        (isOpen_integralIdeleClassSubgroup K).isOpenMap_subtype_val _ hker_φ
      have hle : φ.toMul.toMonoidHom.ker.map (integralIdeleClassSubgroup K).subtype ≤ ψ₀.ker := by
        rintro _ ⟨⟨c, hc⟩, hc_ker, rfl⟩
        have hc_ker' : φ.toMul ⟨c, hc⟩ = 1 := hc_ker
        have hψc : ψ₀ c = φ.toMul ⟨c, hc⟩ :=
          DFunLike.congr_fun
            ((ideleClassHomZModTwoEquiv K hodd).apply_symm_apply φ.toMul.toMonoidHom) ⟨c, hc⟩
        rw [MonoidHom.mem_ker, Subgroup.coe_subtype, hψc, hc_ker']
      have hcont_ψ₀ : Continuous ψ₀ :=
        MonoidHom.continuous_of_isOpen_ker ψ₀ (Subgroup.isOpen_mono hle hmap_open)
      refine ⟨Additive.ofMul ⟨ψ₀, hcont_ψ₀⟩, Additive.toMul.injective ?_⟩
      ext ⟨c, hc⟩
      rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
      exact DFunLike.congr_fun
        ((ideleClassHomZModTwoEquiv K hodd).apply_symm_apply φ.toMul.toMonoidHom) ⟨c, hc⟩
  LinearEquiv.ofBijective (f.continuousZModDualMap (n := 2)) hbij

@[simp]
theorem ideleClassDualEquivIntegralClassDual_apply (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K))
    (χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K))
    (c : integralIdeleClassSubgroup K) :
    (ideleClassDualEquivIntegralClassDual K hodd χ).toMul c = χ.toMul c.1 :=
  ContinuousMonoidHom.toMul_continuousZModDualMap_apply _ χ c

/-- For a number field $K$ with odd class number, restriction along
$\mathbb{I}_K^\infty / (\mathbb{I}_K^\infty \cap K^\times) \hookrightarrow C_K$ induces an
isomorphism of continuous $\mathbb{Z}/2\mathbb{Z}$-characters (`thesis.tex`, lines 227–229). -/
def ideleClassDualEquivIntegralIdelesQuotDual (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K)) :
    TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) ≃ₗ[ZMod 2]
      TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) :=
  (ideleClassDualEquivIntegralClassDual K hodd).trans <|
    LinearEquiv.ofBijective
      ((integralIdelesQuotEquivClassSubgroup K :
        integralIdeles K ⧸ principalIntegralIdeles K →ₜ*
          integralIdeleClassSubgroup K).continuousZModDualMap (n := 2))
      (ContinuousMulEquiv.continuousZModDualMap_bijective
        (integralIdelesQuotEquivClassSubgroup K))

@[simp]
theorem ideleClassDualEquivIntegralIdelesQuotDual_apply (K : Type*) [Field K] [NumberField K]
    (hodd : Odd (NumberField.classNumber K))
    (χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K))
    (x : integralIdeles K) :
    (ideleClassDualEquivIntegralIdelesQuotDual K hodd χ).toMul (QuotientGroup.mk x) =
      χ.toMul (x : IdeleClassGroup (𝓞 K) K) := by
  simp [ideleClassDualEquivIntegralIdelesQuotDual]

private def quotientToVanishingDual (K : Type*) [Field K] [NumberField K]
    (ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K)) :
    {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
  ⟨(Subgroup.quotientMkContinuousMonoidHom (principalIntegralIdeles K)).continuousZModDualMap ξ,
    fun u ↦ by
      rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply]
      have hu : unitToIntegralIdele K u ∈ principalIntegralIdeles K := by
        rw [← range_unitToIntegralIdele]
        exact ⟨u, rfl⟩
      rw [(QuotientGroup.eq_one_iff _).mpr hu, map_one]⟩

private def vanishingToQuotientDual (K : Type*) [Field K] [NumberField K]
    (χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1}) :
    TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) :=
  have hle : principalIntegralIdeles K ≤ χ.1.toMul.toMonoidHom.ker := by
    intro x hx
    rw [← range_unitToIntegralIdele] at hx
    rcases hx with ⟨u, rfl⟩
    exact χ.2 u
  Additive.ofMul (χ.1.toMul.quotientLift (principalIntegralIdeles K) hle)

/-- Continuous $\mathbb{Z}/2\mathbb{Z}$-characters of
$\mathbb{I}_K^\infty / (\mathbb{I}_K^\infty \cap K^\times)$ correspond bijectively to continuous
characters of $\mathbb{I}_K^\infty$ vanishing on $\mathbb{I}_K^\infty \cap K^\times$
(`thesis.tex`, lines 243–244, 254). -/
def integralIdelesQuotDualEquivVanishing (K : Type*) [Field K] [NumberField K] :
    TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) ≃
      {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} where
  toFun := quotientToVanishingDual K
  invFun := vanishingToQuotientDual K
  left_inv ξ := by
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 := ContinuousMonoidHom.quotientLift_mk
      (quotientToVanishingDual K ξ).1.toMul (principalIntegralIdeles K) (fun z hz ↦ by
        obtain ⟨u, rfl⟩ := (range_unitToIntegralIdele K).ge hz
        exact (quotientToVanishingDual K ξ).2 u) x
    have h2 := ContinuousMonoidHom.toMul_continuousZModDualMap_apply
      (Subgroup.quotientMkContinuousMonoidHom (principalIntegralIdeles K)) ξ x
    exact h1.trans (h2.trans (congrArg (ξ.toMul ·)
      (Subgroup.quotientMkContinuousMonoidHom_apply _ x)))
  right_inv χ := by
    apply Subtype.ext
    apply Additive.toMul.injective
    ext x
    rw [quotientToVanishingDual, ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
      Subgroup.quotientMkContinuousMonoidHom_apply]
    exact ContinuousMonoidHom.quotientLift_mk χ.1.toMul (principalIntegralIdeles K) (fun z hz ↦ by
      obtain ⟨u, rfl⟩ := (range_unitToIntegralIdele K).ge hz
      exact χ.2 u) x

@[simp]
theorem integralIdelesQuotDualEquivVanishing_apply_apply (K : Type*) [Field K] [NumberField K]
    (ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K))
    (x : integralIdeles K) :
    (integralIdelesQuotDualEquivVanishing K ξ).1.toMul x = ξ.toMul (QuotientGroup.mk x) :=
  (ContinuousMonoidHom.toMul_continuousZModDualMap_apply
    (Subgroup.quotientMkContinuousMonoidHom (principalIntegralIdeles K)) ξ x).trans
    (congrArg (ξ.toMul ·) (Subgroup.quotientMkContinuousMonoidHom_apply _ x))

@[simp]
theorem integralIdelesQuotDualEquivVanishing_symm_apply_mk (K : Type*) [Field K]
    [NumberField K] (χ : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
      ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1})
    (x : integralIdeles K) :
    ((integralIdelesQuotDualEquivVanishing K).symm χ).toMul (QuotientGroup.mk x) =
      χ.1.toMul x :=
  ContinuousMonoidHom.quotientLift_mk χ.1.toMul (principalIntegralIdeles K) _ x

private theorem integralIdelesQuotDualEquivVanishing_eq_zero_iff {K : Type*} [Field K]
    [NumberField K]
    (ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K)) :
    (integralIdelesQuotDualEquivVanishing K ξ).1 = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    apply Additive.toMul.injective
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hx := congrArg (fun z : TauCeti.continuousZModDual 2 (integralIdeles K) ↦ z.toMul x) h
    rw [integralIdelesQuotDualEquivVanishing_apply_apply] at hx
    simpa using hx
  · rintro rfl
    apply Additive.toMul.injective
    ext x
    rw [integralIdelesQuotDualEquivVanishing_apply_apply]
    simp

/-! ### Quadratic-extension correspondence (`thesis.tex:236-238`, `\label{correspond}`) -/

private theorem isGalois_quadraticExtension {K : Type*} [Field K]
    (L : QuadraticExtensions K) : IsGalois K L.1 := by
  have : Algebra.IsQuadraticExtension K L.1 := ⟨L.2⟩
  exact ⟨⟩

private theorem natCard_gal_quadraticExtension {K : Type*} [Field K]
    (L : QuadraticExtensions K) : Nat.card (L.1 ≃ₐ[K] L.1) = 2 := by
  have := isGalois_quadraticExtension L
  rw [IsGalois.card_aut_eq_finrank, L.2]

private theorem isAbelianGalois_quadraticExtension {K : Type*} [Field K]
    (L : QuadraticExtensions K) : IsAbelianGalois K L.1 := by
  have := isGalois_quadraticExtension L
  have : IsCyclic (L.1 ≃ₐ[K] L.1) := isCyclic_of_prime_card (natCard_gal_quadraticExtension L)
  exact ⟨⟩

private theorem eq_of_ne_one_of_card_two {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = 2) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  classical
  have hs : ({1, a} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard, Finset.card_pair ha.symm]
  have ht : b ∈ ({1, a} : Finset G) := hs ▸ Finset.mem_univ b
  rcases Finset.mem_insert.mp ht with rfl | hba
  · exact absurd rfl hb
  · exact (Finset.mem_singleton.mp hba).symm

private def quadExtGalEquivZModTwo {K : Type*} [Field K]
    (L : QuadraticExtensions K) : (L.1 ≃ₐ[K] L.1) ≃* Multiplicative (ZMod 2) := by
  classical
  have hcard : Fintype.card (L.1 ≃ₐ[K] L.1) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_gal_quadraticExtension]
  let f : (L.1 ≃ₐ[K] L.1) →* Multiplicative (ZMod 2) :=
    { toFun σ := if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' σ₁ σ₂ := by
        have hsq : ∀ σ : (L.1 ≃ₐ[K] L.1), σ * σ = 1 := fun σ ↦ by
          by_cases h1 : σ = 1
          · rw [h1, mul_one]
          · by_cases h2 : σ * σ = 1
            · exact h2
            · exact absurd (mul_left_cancel (a := σ)
                (by simpa using eq_of_ne_one_of_card_two hcard h2 h1)) h1
        by_cases h1 : σ₁ = 1 <;> by_cases h2 : σ₂ = 1 <;>
          simp only [h1, h2, mul_one, one_mul, ↓reduceIte]
        obtain rfl := eq_of_ne_one_of_card_two hcard h1 h2
        simp only [↓reduceIte, hsq σ₁]
        rw [← ofAdd_add]
        change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
        rw [show (1 + 1 : ZMod 2) = 0 by decide] }
  have hinj : Function.Injective f := by
    intro σ₁ σ₂ heq
    have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := fun h ↦
      absurd (Multiplicative.ofAdd.injective h) (by decide)
    by_cases h1 : σ₁ = 1
    · by_cases h2 : σ₂ = 1
      · rw [h1, h2]
      · simp only [h1, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, h2, f] at heq
        exact absurd heq hne
    · by_cases h2 : σ₂ = 1
      · simp [f, h1, h2] at heq
      · exact eq_of_ne_one_of_card_two hcard h1 h2
  exact MulEquiv.ofBijective f
    ⟨hinj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [hcard]; decide⟩ |>.2⟩

/-- Continuous nontrivial character $C_K \to_t^* \mathbb{Z}/2\mathbb{Z}$ attached to a quadratic
extension $L/K$ via the Artin map (`thesis.tex`, lines 236–241). -/
def quadraticExtensionToDual (K : Type) [Field K] [NumberField K] (L : QuadraticExtensions K) :
    {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0} :=
  have := isGalois_quadraticExtension L
  have := isAbelianGalois_quadraticExtension L
  let φ : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2) :=
    (quadExtGalEquivZModTwo L).toMonoidHom.comp (ideleClassArtinMap K L.1)
  have hker : φ.ker = globalNormSubgroup K (fixingOpenNormalSubgroup K L.1) := by
    rw [globalNormSubgroup_fixingOpenNormalSubgroup, ← ker_ideleClassArtinMap]
    ext c
    simp [φ, MonoidHom.mem_ker]
  have hopen : IsOpen (φ.ker : Set (IdeleClassGroup (𝓞 K) K)) := by
    rw [hker]
    exact isOpen_globalNormSubgroup K (fixingOpenNormalSubgroup K L.1)
  let χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) :=
    Additive.ofMul ⟨φ, MonoidHom.continuous_of_isOpen_ker φ hopen⟩
  have hsurj : Function.Surjective φ :=
    (quadExtGalEquivZModTwo L).surjective.comp (ideleClassArtinMap_surjective K L.1)
  have hne : χ ≠ 0 := fun h0 ↦
    ((mul_zmod_two_hom_surjective_iff_ne_one φ).1 hsurj)
      (congrArg ContinuousMonoidHom.toMonoidHom (congrArg Additive.toMul h0))
  ⟨χ, hne⟩

/-- The kernel of the character attached to $L$ is the global norm subgroup of $L/K$. -/
@[simp]
theorem ker_quadraticExtensionToDual (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    ((quadraticExtensionToDual K L).1.toMul :
      IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)).ker =
      globalNormSubgroup K (fixingOpenNormalSubgroup K L.1) := by
  have := isGalois_quadraticExtension L
  have := isAbelianGalois_quadraticExtension L
  rw [globalNormSubgroup_fixingOpenNormalSubgroup, ← ker_ideleClassArtinMap]
  ext c
  change (quadExtGalEquivZModTwo L) (ideleClassArtinMap K L.1 c) = 1 ↔
    ideleClassArtinMap K L.1 c = 1
  exact map_eq_one_iff _ (quadExtGalEquivZModTwo L).injective

/-- Uniqueness of the nontrivial character $C_K \to_t^* \mathbb{Z}/2\mathbb{Z}$ with kernel equal
to the global norm subgroup of $L/K$. -/
theorem eq_quadraticExtensionToDual_of_ker_eq (K : Type) [Field K] [NumberField K]
    {L : QuadraticExtensions K} {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K)}
    (hker : (χ.toMul : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)).ker =
      globalNormSubgroup K (fixingOpenNormalSubgroup K L.1)) :
    χ = (quadraticExtensionToDual K L).1 := by
  apply Additive.toMul.injective
  apply ContinuousMonoidHom.toMonoidHom_injective
  exact mul_zmod_two_hom_eq_of_ker_eq (by
    rw [ContinuousMonoidHom.coe_toMonoidHom]
    exact hker.trans (ker_quadraticExtensionToDual K L).symm)

private def dualToGlobalNormSubgroup (K : Type) [Field K] [NumberField K]
    (χ : {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0}) :
    GlobalNormSubgroups K :=
  have hsurj : Function.Surjective χ.1.toMul.toMonoidHom := by
    rw [mul_zmod_two_hom_surjective_iff_ne_one]
    intro h1
    exact χ.2 (Additive.toMul.injective (ContinuousMonoidHom.toMonoidHom_injective h1))
  have hopen : IsOpen (χ.1.toMul.toMonoidHom.ker : Set (IdeleClassGroup (𝓞 K) K)) :=
    χ.1.toMul.continuous_toFun.isOpen_preimage {1} (isOpen_discrete _)
  let eqv := QuotientGroup.quotientKerEquivOfSurjective χ.1.toMul.toMonoidHom hsurj
  have hcard : Nat.card (IdeleClassGroup (𝓞 K) K ⧸ χ.1.toMul.toMonoidHom.ker) = 2 := by
    rw [Nat.card_congr eqv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hfin : χ.1.toMul.toMonoidHom.ker.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card, hcard]
    omega
  ⟨⟨χ.1.toMul.toMonoidHom.ker, hopen⟩, hfin⟩

private def dualToQuadraticExtension (K : Type) [Field K] [NumberField K]
    (χ : {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0}) :
    QuadraticExtensions K :=
  let N := dualToGlobalNormSubgroup K χ
  let L := classField K (globalClassField N).1
  have hsurj : Function.Surjective χ.1.toMul.toMonoidHom := by
    rw [mul_zmod_two_hom_surjective_iff_ne_one]
    intro h1
    exact χ.2 (Additive.toMul.injective (ContinuousMonoidHom.toMonoidHom_injective h1))
  let eqv := QuotientGroup.quotientKerEquivOfSurjective χ.1.toMul.toMonoidHom hsurj
  have hcard : Nat.card (IdeleClassGroup (𝓞 K) K ⧸ N.1.toSubgroup) = 2 := by
    change Nat.card (IdeleClassGroup (𝓞 K) K ⧸ χ.1.toMul.toMonoidHom.ker) = 2
    rw [Nat.card_congr eqv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hdeg : Module.finrank K L = 2 := by
    rw [← IsGalois.card_aut_eq_finrank,
      Nat.card_congr (galClassFieldEquiv (globalClassField N).1).toEquiv,
      Nat.card_congr (globalClassFieldGaloisEquiv N).symm.toEquiv, hcard]
  ⟨L, hdeg⟩

/-- **Lemma `\label{correspond}` (`thesis.tex:236-238`)**: Bijection between quadratic extensions
of a number field $K$ and nonzero continuous characters $C_K \to \mathbb{Z}/2\mathbb{Z}$, given by
the Artin map. -/
def quadraticExtensionsEquivDual (K : Type) [Field K] [NumberField K] :
    QuadraticExtensions K ≃
      {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0} where
  toFun := quadraticExtensionToDual K
  invFun := dualToQuadraticExtension K
  left_inv L := by
    have := isGalois_quadraticExtension L
    have := isAbelianGalois_quadraticExtension L
    apply Subtype.ext
    have hVab : (fixingOpenNormalSubgroup K L.1).IsAbelianClassFieldLayer :=
      isAbelianClassFieldLayer_fixingOpenNormalSubgroup
    have hlayer : globalClassField (dualToGlobalNormSubgroup K (quadraticExtensionToDual K L)) =
        ⟨fixingOpenNormalSubgroup K L.1, hVab⟩ := by
      rw [globalClassField_eq_iff]
      change globalNormSubgroup K (fixingOpenNormalSubgroup K L.1) =
        ((quadraticExtensionToDual K L).1.toMul :
          IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)).ker
      exact (ker_quadraticExtensionToDual K L).symm
    change classField K (globalClassField
      (dualToGlobalNormSubgroup K (quadraticExtensionToDual K L))).1 = L.1
    rw [hlayer]
    exact (classField_fixingOpenNormalSubgroup L.1.val).trans (IntermediateField.fieldRange_val L.1)
  right_inv χ := by
    apply Subtype.ext
    symm
    apply eq_quadraticExtensionToDual_of_ker_eq
    change (χ.1.toMul : IdeleClassGroup (𝓞 K) K →* Multiplicative (ZMod 2)).ker =
      globalNormSubgroup K (fixingOpenNormalSubgroup K
        (classField K (globalClassField (dualToGlobalNormSubgroup K χ)).1))
    rw [fixingOpenNormalSubgroup_classField, globalClassField_normSubgroup]
    rfl

@[simp]
theorem quadraticExtensionsEquivDual_apply (K : Type) [Field K] [NumberField K]
    (L : QuadraticExtensions K) :
    quadraticExtensionsEquivDual K L = quadraticExtensionToDual K L := by
  rfl

/-- Every continuous character $C_K \to_t^* \mathbb{Z}/2\mathbb{Z}$ vanishes on the connected
component $C_K^\circ$ (`thesis.tex`, line 240). -/
theorem mem_ker_of_mem_connectedComponentOfOne (K : Type*) [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K)) :
    Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) ≤
      χ.toMul.toMonoidHom.ker :=
  Subgroup.connectedComponentOfOne_le_of_isOpen
    (χ.toMul.continuous_toFun.isOpen_preimage {1} (isOpen_discrete _))

/-- Equivalence between nonzero elements of `continuousZModDual 2 G` and continuous surjective
homomorphisms $G \to_t^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
(`thesis.tex`, line 237). -/
def continuousZModDualNeZeroEquivSurjective (G : Type*) [Group G] [TopologicalSpace G] :
    {χ : TauCeti.continuousZModDual 2 G // χ ≠ 0} ≃
      {f : G →ₜ* Multiplicative (ZMod 2) // Function.Surjective f} where
  toFun χ := ⟨χ.1.toMul, (mul_zmod_two_hom_surjective_iff_ne_one χ.1.toMul.toMonoidHom).2 fun h ↦
    χ.2 (Additive.toMul.injective (ContinuousMonoidHom.toMonoidHom_injective h))⟩
  invFun f := ⟨Additive.ofMul f.1, fun h ↦
    (mul_zmod_two_hom_surjective_iff_ne_one f.1.toMonoidHom).1 f.2
      (congrArg ContinuousMonoidHom.toMonoidHom (congrArg Additive.toMul h))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Local decomposition (`thesis.tex:244-246`, Lemma `\label{technic}`) -/

/-- Every homomorphism $\chi : \mathcal{U}_A \to \mathbb{Z}/2\mathbb{Z}$ on the unit group of a
characteristic-$0$ non-archimedean local field vanishes on some higher unit group
$\mathcal{U}_A^{(n)}$. -/
theorem localUnitChar_vanishes_on_deep_filtration {A : Type*} [Field A] [CharZero A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    ∃ n : ℕ, ∀ u : TauCeti.unitFiltration A 0,
      (u : Aˣ) ∈ TauCeti.unitFiltration A n → χ u = 1 := by
  have h2 : (2 : A) ≠ 0 := by norm_num
  refine ⟨2 * TauCeti.natCastValuation A 2 h2 + 1, fun u hu ↦ ?_⟩
  obtain ⟨a, ha⟩ := TauCeti.unitFiltration_le_range_powMonoidHom_two h2 hu
  have ha0 : a ∈ TauCeti.unitFiltration A 0 := by
    rw [TauCeti.mem_unitFiltration_zero]
    have hsq : ValuativeRel.valuation A ((a : A) ^ 2) = 1 := by
      have ha' : a ^ 2 = (u : Aˣ) := ha
      rw [← Units.val_pow_eq_pow_val, ha']
      exact (TauCeti.mem_unitFiltration_zero (u : Aˣ)).1 u.2
    have hval := Valuation.map_pow (ValuativeRel.valuation A) (a : A) 2
    rw [hsq] at hval
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp hval.symm
  have hsq_u : (⟨a, ha0⟩ : TauCeti.unitFiltration A 0) ^ 2 = u := Subtype.ext ha
  rw [← hsq_u, map_pow]
  exact mul_zmod_two_sq_eq_one _

/-- Every homomorphism $\chi : \mathcal{U}_A \to \mathbb{Z}/2\mathbb{Z}$ on the unit group of a
characteristic-$0$ non-archimedean local field is automatically continuous. -/
theorem localUnitChar_continuous {A : Type*} [Field A] [CharZero A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    (χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)) :
    Continuous χ := by
  obtain ⟨n, hn⟩ := localUnitChar_vanishes_on_deep_filtration χ
  have hopen_n : IsOpen ((Subtype.val : TauCeti.unitFiltration A 0 → Aˣ) ⁻¹'
      (TauCeti.unitFiltration A n : Set Aˣ)) :=
    (TauCeti.isOpen_unitFiltration n).preimage continuous_subtype_val
  have hle : (TauCeti.unitFiltration A n).comap (TauCeti.unitFiltration A 0).subtype ≤ χ.ker :=
    fun u hu ↦ hn u hu
  exact MonoidHom.continuous_of_isOpen_ker χ (Subgroup.isOpen_mono hle hopen_n)

/-- At a complex infinite place $w$, every homomorphism $K_w^\times \to \mathbb{Z}/2\mathbb{Z}$
is trivial because $\mathbb{C}^\times$ is $2$-divisible (`thesis.tex`, line 249). -/
theorem infinitePlaceChar_eq_one_of_isComplex {K : Type*} [Field K]
    {w : InfinitePlace K} (hw : w.IsComplex)
    (φ : w.Completionˣ →* Multiplicative (ZMod 2)) : φ = 1 := by
  ext u
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (u : w.Completion)) two_pos
  have hzw : (e.symm z) ^ 2 = (u : w.Completion) := by
    apply e.injective
    rw [map_pow, e.apply_symm_apply, hz]
  have hz_ne : e.symm z ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hzw
    exact u.ne_zero hzw.symm
  let v : w.Completionˣ := Units.mk0 (e.symm z) hz_ne
  have hv2 : v ^ 2 = u := Units.ext hzw
  rw [← hv2, map_pow]
  exact mul_zmod_two_sq_eq_one _

private theorem exists_modulus_le_map_ker {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    ∃ 𝔪 : Modulus K, ideleCongruenceSubgroup 𝔪 ≤
      χ.toMul.toMonoidHom.ker.map (integralIdeles K).subtype := by
  have hker_open : IsOpen (χ.toMul.toMonoidHom.ker : Set (integralIdeles K)) :=
    χ.toMul.continuous_toFun.isOpen_preimage {1} (isOpen_discrete _)
  have hV_open : IsOpen ((χ.toMul.toMonoidHom.ker.map (integralIdeles K).subtype :
      Subgroup (IdeleGroup (𝓞 K) K)) : Set (IdeleGroup (𝓞 K) K)) :=
    (isOpen_integralIdeles K).isOpenMap_subtype_val _ hker_open
  exact exists_ideleCongruenceSubgroup_le_of_isOpen _ hV_open

private theorem localComponent_eq_one_of_notMem_support {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) {𝔪 : Modulus K}
    (h𝔪 : ideleCongruenceSubgroup 𝔪 ≤ χ.toMul.toMonoidHom.ker.map (integralIdeles K).subtype)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) :
    localComponent K v χ = 1 := by
  ext u
  have hexp : 𝔪.exponent v = 0 := by
    by_contra hne
    exact hv ((𝔪.mem_support_iff_exponent_ne_zero v).mpr hne)
  have hmem_cong : (ofLocalUnit K v u : IdeleGroup (𝓞 K) K) ∈ ideleCongruenceSubgroup 𝔪 := by
    rw [coe_ofLocalUnit_apply, ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hexp]
    exact u.2
  obtain ⟨y, hy_ker, hy_eq⟩ := h𝔪 hmem_cong
  have hyu : y = ofLocalUnit K v u := Subtype.ext hy_eq
  rw [localComponent_apply, ← hyu]
  exact MonoidHom.mem_ker.mp hy_ker

/-- For a continuous character $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$, all but
finitely many local components $\chi_{\mathfrak{p}}$ are trivial (`thesis.tex`, line 249). -/
theorem finite_support_localComponent {K : Type*} [Field K] [NumberField K]
    (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) | localComponent K v χ ≠ 1} := by
  obtain ⟨𝔪, h𝔪⟩ := exists_modulus_le_map_ker χ
  refine 𝔪.support.finite_toSet.subset fun v hv ↦ ?_
  rw [Finset.mem_coe]
  by_contra hvn
  exact hv (localComponent_eq_one_of_notMem_support χ h𝔪 hvn)

/-- A continuous character $\chi : \mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ of a totally
complex number field factors as the finite product of its local components (`thesis.tex`,
line 249). -/
theorem integralIdeleChar_eq_finprod_localComponent {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (x : integralIdeles K) :
    χ.toMul x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), localComponent K v χ (integralIdeleUnitCoord K v x) := by
  classical
  obtain ⟨𝔪, h𝔪⟩ := exists_modulus_le_map_ker χ
  let p : integralIdeles K := ∏ v ∈ 𝔪.support, ofLocalUnit K v (integralIdeleUnitCoord K v x)
  let y : integralIdeles K := p⁻¹ * x
  have hy_coord : ∀ v : HeightOneSpectrum (𝓞 K),
      v.ideleFiniteCoord y.1 = if v ∈ 𝔪.support then 1 else v.ideleFiniteCoord x.1 := by
    intro v
    have hp_coord : integralIdeleUnitCoord K v p =
        if v ∈ 𝔪.support then integralIdeleUnitCoord K v x else 1 := by
      simp only [p, map_prod]
      by_cases hv : v ∈ 𝔪.support
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv h), Finset.prod_eq_single v]
        · exact integralIdeleUnitCoord_ofLocalUnit_self v _
        · intro w _ hwv
          exact integralIdeleUnitCoord_ofLocalUnit_of_ne hwv.symm _
        · intro h
          exact absurd hv h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv), Finset.prod_eq_one]
        intro w hw
        have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
        exact integralIdeleUnitCoord_ofLocalUnit_of_ne hvw _
    rw [← coe_integralIdeleUnitCoord_apply, map_mul, map_inv, hp_coord]
    split_ifs <;> simp
  have hy_mem : y.1 ∈ ideleCongruenceSubgroup 𝔪 := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hy_coord]
      split_ifs
      · simp
      · exact mem_integralIdeles_iff.1 x.2 v
    · have hv_supp : v ∈ 𝔪.support := (𝔪.mem_support_iff v).mpr hv
      rw [hy_coord, ite_eq_left_iff.mpr (fun h ↦ absurd hv_supp h), Units.val_one, sub_self,
        map_zero]
      exact zero_le
    · exact absurd w.2
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
          (NumberField.IsTotallyComplex.isComplex w.1))
  obtain ⟨z, hz_ker, hzy⟩ := h𝔪 hy_mem
  have hy_ker : χ.toMul y = 1 := (Subtype.ext hzy) ▸ MonoidHom.mem_ker.mp hz_ker
  have hxp : χ.toMul x = χ.toMul p := by
    have hmul : χ.toMul p⁻¹ * χ.toMul x = 1 := by rw [← map_mul]; exact hy_ker
    rw [map_inv, inv_mul_eq_one] at hmul
    exact hmul.symm
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ localComponent K v χ (integralIdeleUnitCoord K v x)) ⊆
      𝔪.support := by
    intro v hv
    rw [Finset.mem_coe]
    by_contra hvn
    apply hv
    change localComponent K v χ (integralIdeleUnitCoord K v x) = 1
    rw [localComponent_eq_one_of_notMem_support χ h𝔪 hvn, MonoidHom.one_apply]
  rw [hxp, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  simp only [p, map_prod, localComponent_apply]

/-- **Lemma `\label{technic}` (`thesis.tex:244-246`)**: For a totally complex number field $K$,
continuous characters $\mathbb{I}_K^\infty \to \mathbb{Z}/2\mathbb{Z}$ correspond bijectively to
finitely supported families of local characters
$\mathcal{U}_{\mathfrak{p}} \to \mathbb{Z}/2\mathbb{Z}$. -/
def integralIdeleDualEquivLocalChars (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    TauCeti.continuousZModDual 2 (integralIdeles K) ≃
      {f : ∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        Set.Finite {v | f v ≠ 1}} where
  toFun χ := ⟨fun v ↦ localComponent K v χ, finite_support_localComponent χ⟩
  invFun f :=
    let S : Finset (HeightOneSpectrum (𝓞 K)) := f.2.toFinset
    let ψ : integralIdeles K →* Multiplicative (ZMod 2) :=
      { toFun x := ∏ v ∈ S, f.1 v (integralIdeleUnitCoord K v x)
        map_one' := by simp
        map_mul' x y := by simp only [map_mul]; exact Finset.prod_mul_distrib }
    have hcont : Continuous ψ := continuous_finset_prod S fun v _ ↦
      (localUnitChar_continuous (f.1 v)).comp (integralIdeleUnitCoord K v).continuous_toFun
    Additive.ofMul ⟨ψ, hcont⟩
  left_inv χ := by
    apply Additive.toMul.injective
    ext x
    change ∏ v ∈ (finite_support_localComponent χ).toFinset,
      localComponent K v χ (integralIdeleUnitCoord K v x) = χ.toMul x
    have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
        localComponent K v χ (integralIdeleUnitCoord K v x)) ⊆
        (finite_support_localComponent χ).toFinset := by
      intro v hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h1
      apply hv
      dsimp only
      rw [h1, MonoidHom.one_apply]
    rw [← finprod_eq_prod_of_mulSupport_subset _ hsub]
    exact (integralIdeleChar_eq_finprod_localComponent χ x).symm
  right_inv f := by
    apply Subtype.ext
    funext v
    apply MonoidHom.ext
    intro u
    dsimp only
    rw [localComponent_apply]
    change ∏ w ∈ f.2.toFinset, f.1 w (integralIdeleUnitCoord K w (ofLocalUnit K v u)) = f.1 v u
    by_cases hv : v ∈ f.2.toFinset
    · rw [Finset.prod_eq_single v]
      · rw [integralIdeleUnitCoord_ofLocalUnit_self]
      · intro w _ hwv
        rw [integralIdeleUnitCoord_ofLocalUnit_of_ne hwv, map_one]
      · intro h
        exact absurd hv h
    · have hf1 : f.1 v = 1 := by
        by_contra hne
        exact hv (f.2.mem_toFinset.mpr hne)
      rw [hf1, MonoidHom.one_apply, Finset.prod_eq_one]
      intro w hw
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      rw [integralIdeleUnitCoord_ofLocalUnit_of_ne hwv, map_one]

@[simp]
theorem integralIdeleDualEquivLocalChars_apply (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K))
    (v : HeightOneSpectrum (𝓞 K)) :
    (integralIdeleDualEquivLocalChars K χ).1 v = localComponent K v χ := by
  rfl

@[simp]
theorem integralIdeleDualEquivLocalChars_symm_apply (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K]
    (f : {f : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
      Set.Finite {v | f v ≠ 1}})
    (x : integralIdeles K) :
    ((integralIdeleDualEquivLocalChars K).symm f).toMul x =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), f.1 v (integralIdeleUnitCoord K v x) := by
  have hsub : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
      f.1 v (integralIdeleUnitCoord K v x)) ⊆ f.2.toFinset := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1
    apply hv
    dsimp only
    rw [h1, MonoidHom.one_apply]
  exact (finprod_eq_prod_of_mulSupport_subset _ hsub).symm

@[simp]
theorem integralIdeleDualEquivLocalChars_zero (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] :
    (integralIdeleDualEquivLocalChars K 0).1 = 1 := by
  ext v u
  simp

@[simp]
theorem integralIdeleDualEquivLocalChars_eq_one_iff (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (χ : TauCeti.continuousZModDual 2 (integralIdeles K)) :
    (integralIdeleDualEquivLocalChars K χ).1 = 1 ↔ χ = 0 := by
  constructor
  · intro h
    apply (integralIdeleDualEquivLocalChars K).injective
    apply Subtype.ext
    simpa using h
  · rintro rfl
    exact integralIdeleDualEquivLocalChars_zero K

/-! ### Classification theorem (`thesis.tex:253-255`, `\label{galois}`) & erratum witness -/

/-- **Theorem `\label{galois}` (`thesis.tex:253-255`, corrected with nontriviality)**: For a
totally complex number field $K$ with odd class number, quadratic extensions of $K$ are in
bijection with nonzero finitely supported families $(f_v)_v$ of local characters
$\mathcal{U}_v \to \mathbb{Z}/2\mathbb{Z}$ whose finite product vanishes on all global units
$u \in \mathcal{O}_K^\times$. -/
def quadraticExtensionsEquivLocalCharFamilies (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (hodd : Odd (NumberField.classNumber K)) :
    QuadraticExtensions K ≃
      {f : ∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        Set.Finite {v | f v ≠ 1} ∧ f ≠ 1 ∧
          ∀ u : (𝓞 K)ˣ, (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            f v (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) = 1} :=
  let e1 := quadraticExtensionsEquivDual K
  let e2 : {χ : TauCeti.continuousZModDual 2 (IdeleClassGroup (𝓞 K) K) // χ ≠ 0} ≃
      {ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) //
        ξ ≠ 0} :=
    { toFun χ := ⟨ideleClassDualEquivIntegralIdelesQuotDual K hodd χ.1, fun h ↦
        χ.2 ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).map_eq_zero_iff.mp h)⟩
      invFun ξ := ⟨(ideleClassDualEquivIntegralIdelesQuotDual K hodd).symm ξ.1, fun h ↦
        ξ.2 ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).symm.map_eq_zero_iff.mp h)⟩
      left_inv χ := Subtype.ext ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).left_inv χ.1)
      right_inv ξ :=
        Subtype.ext ((ideleClassDualEquivIntegralIdelesQuotDual K hodd).right_inv ξ.1) }
  let e3 : {ξ : TauCeti.continuousZModDual 2 (integralIdeles K ⧸ principalIntegralIdeles K) //
        ξ ≠ 0} ≃
      {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        χ ≠ 0 ∧ ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} :=
    { toFun ξ :=
        let χ := integralIdelesQuotDualEquivVanishing K ξ.1
        ⟨χ.1, fun h0 ↦ ξ.2 ((integralIdelesQuotDualEquivVanishing_eq_zero_iff ξ.1).mp h0), χ.2⟩
      invFun χ :=
        ⟨(integralIdelesQuotDualEquivVanishing K).symm ⟨χ.1, χ.2.2⟩, fun h0 ↦
          χ.2.1 (by
            have h := (integralIdelesQuotDualEquivVanishing_eq_zero_iff
              ((integralIdelesQuotDualEquivVanishing K).symm ⟨χ.1, χ.2.2⟩)).mpr h0
            rwa [(integralIdelesQuotDualEquivVanishing K).apply_symm_apply ⟨χ.1, χ.2.2⟩] at h)⟩
      left_inv ξ := Subtype.ext ((integralIdelesQuotDualEquivVanishing K).left_inv ξ.1)
      right_inv χ := by
        dsimp only
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          ((integralIdelesQuotDualEquivVanishing K).apply_symm_apply ⟨χ.1, χ.2.2⟩) }
  let e4 : {χ : TauCeti.continuousZModDual 2 (integralIdeles K) //
        χ ≠ 0 ∧ ∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1} ≃
      {f : ∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        Set.Finite {v | f v ≠ 1} ∧ f ≠ 1 ∧
          ∀ u : (𝓞 K)ˣ, (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            f v (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) = 1} :=
    { toFun χ :=
        let f := integralIdeleDualEquivLocalChars K χ.1
        ⟨f.1, f.2, fun hf ↦ χ.2.1 ((integralIdeleDualEquivLocalChars_eq_one_iff K χ.1).1 hf),
          fun u ↦ by
            have h := χ.2.2 u
            rwa [integralIdeleChar_eq_finprod_localComponent χ.1 (unitToIntegralIdele K u)] at h⟩
      invFun f :=
        let χ := (integralIdeleDualEquivLocalChars K).symm ⟨f.1, f.2.1⟩
        ⟨χ, fun h0 ↦ f.2.2.1 (by
          have h := congrArg (fun z ↦ (integralIdeleDualEquivLocalChars K z).1) h0
          simpa [χ] using h),
          fun u ↦ by
            simpa [χ, integralIdeleDualEquivLocalChars_symm_apply] using f.2.2.2 u⟩
      left_inv χ := Subtype.ext ((integralIdeleDualEquivLocalChars K).left_inv χ.1)
      right_inv f := by
        dsimp only
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          ((integralIdeleDualEquivLocalChars K).apply_symm_apply ⟨f.1, f.2.1⟩) }
  e1.trans (e2.trans (e3.trans e4))

/-- Simplified global-unit condition for imaginary quadratic fields with $\mathfrak{d}_K \neq
-4, -3$, where $\mathcal{O}_K^\times = \{+1, -1\}$ (`thesis.tex`, line 243). -/
def quadraticExtensionsEquivEvenLocalCharFamilies (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (h4 : NumberField.discr K ≠ -4) (h3 : NumberField.discr K ≠ -3)
    (hodd : Odd (NumberField.classNumber K)) :
    QuadraticExtensions K ≃
      {f : ∀ v : HeightOneSpectrum (𝓞 K),
        TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) //
        Set.Finite {v | f v ≠ 1} ∧ f ≠ 1 ∧
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            f v (integralIdeleUnitCoord K v (unitToIntegralIdele K (-1)))) = 1} :=
  let hred : ∀ (f : ∀ v : HeightOneSpectrum (𝓞 K),
      TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)),
      (∀ u : (𝓞 K)ˣ, (∏ᶠ v, f v (integralIdeleUnitCoord K v (unitToIntegralIdele K u))) = 1) ↔
      (∏ᶠ v, f v (integralIdeleUnitCoord K v (unitToIntegralIdele K (-1)))) = 1 := by
    intro f
    refine ⟨fun h ↦ h (-1), fun hm u ↦ ?_⟩
    rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK h4 h3 u with
      rfl | rfl
    · simp
    · exact hm
  (quadraticExtensionsEquivLocalCharFamilies K hodd).trans
    { toFun f := ⟨f.1, f.2.1, f.2.2.1, (hred f.1).1 f.2.2.2⟩
      invFun f := ⟨f.1, f.2.1, f.2.2.1, (hred f.1).2 f.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **Erratum counterexample for `thesis.tex` (lines 253–255, Theorem `\label{galois}`)**:
For $K = \mathbb{Q}(\sqrt{-7})$ (class number $1$, discriminant $-7$), the zero family
$f_0 = (1)_v$ has finite support and vanishes on $\mathbb{I}_K^\infty \cap K^\times$, yet
corresponds to $0 \in \mathrm{Hom}_c(C_K, \mathbb{Z}/2\mathbb{Z})$ whose kernel $C_K$ has index
$1$, whereas every $L \in \mathrm{QuadraticExtensions}(K)$ has Artin norm subgroup of index $2$. -/
theorem counterexample_zero_family_no_quadratic_extension :
    let K := QuadraticAlgebra ℚ ((-(7 : ℕ) : ℤ) : ℚ) 0
    IsTotallyComplex K ∧ Module.finrank ℚ K = 2 ∧ NumberField.classNumber K = 1 ∧
      let f₀ : ∀ v : HeightOneSpectrum (𝓞 K),
          TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2) :=
        fun _ ↦ 1
      Set.Finite {v | f₀ v ≠ 1} ∧
        (∀ x ∈ principalIntegralIdeles K,
          (∏ᶠ v : HeightOneSpectrum (𝓞 K), f₀ v (integralIdeleUnitCoord K v x)) = 1) ∧
        (∀ L : QuadraticExtensions K,
          globalNormSubgroup K (fixingOpenNormalSubgroup K L.1) ≠
            (⊤ : Subgroup (IdeleClassGroup (𝓞 K) K))) ∧
        (∀ L : QuadraticExtensions K,
          (quadraticExtensionsEquivDual K L).1 ≠ 0) := by
  let K := QuadraticAlgebra ℚ ((-(7 : ℕ) : ℤ) : ℚ) 0
  have hcomp : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hcl : NumberField.classNumber K = 1 :=
    QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (by decide) (by decide)
  refine ⟨hcomp, hdeg, hcl, ?_, ?_, ?_, ?_⟩
  · exact Set.finite_empty.subset fun v hv ↦ absurd rfl hv
  · intro x _
    simp only [MonoidHom.one_apply, finprod_one]
  · intro L htop
    have hidx : (globalNormSubgroup K (fixingOpenNormalSubgroup K L.1)).index = 2 := by
      have := isGalois_quadraticExtension L
      have := isAbelianGalois_quadraticExtension L
      rw [← ker_quadraticExtensionToDual K L, ← ContinuousMonoidHom.coe_toMonoidHom]
      have hsurj : Function.Surjective (quadraticExtensionToDual K L).1.toMul.toMonoidHom :=
        (mul_zmod_two_hom_surjective_iff_ne_one _).2 fun h1 ↦
          (quadraticExtensionToDual K L).2
            (Additive.toMul.injective (ContinuousMonoidHom.toMonoidHom_injective h1))
      let eqv := QuotientGroup.quotientKerEquivOfSurjective
        (quadraticExtensionToDual K L).1.toMul.toMonoidHom hsurj
      rw [Subgroup.index_eq_card, Nat.card_congr eqv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card]
    rw [htop, Subgroup.index_top] at hidx
    exact absurd hidx (by decide)
  · intro L h0
    exact (quadraticExtensionsEquivDual K L).2 h0

end Papers.arxiv_2109_09848
