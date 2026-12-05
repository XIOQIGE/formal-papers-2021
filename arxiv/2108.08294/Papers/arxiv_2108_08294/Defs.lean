module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, Yunhe Sheng, "Representations
   and cohomologies of relative Rota-Baxter Lie algebras and applications", arXiv:2108.08294,
   https://arxiv.org/abs/2108.08294, DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LieTwoAlgebra
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PreLieModule

/-!
# Relative Rota--Baxter Lie Algebras and Their Representations

This module formalizes relative Rota--Baxter Lie algebras, their morphisms and equivalences,
their representations on 2-term complexes of Lie modules, the semidirect product and dual
constructions, and the induced representations on the underlying left pre-Lie algebras, over an
arbitrary commutative ring `R`.

## Main declarations

* `Papers.arxiv_2108_08294.IsRelRotaBaxterOp`, `Papers.arxiv_2108_08294.isRelRotaBaxterOp_def`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterOp_iff`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterOp_self_iff_isLieRotaBaxterOp`
* `Papers.arxiv_2108_08294.RelRBHom`, `Papers.arxiv_2108_08294.RelRBHom.id`,
  `Papers.arxiv_2108_08294.RelRBHom.comp`, `Papers.arxiv_2108_08294.RelRBEquiv`,
  `Papers.arxiv_2108_08294.RelRBEquiv.toRelRBHom`, `Papers.arxiv_2108_08294.RelRBEquiv.refl`,
  `Papers.arxiv_2108_08294.RelRBEquiv.symm`, `Papers.arxiv_2108_08294.RelRBEquiv.trans`,
  `Papers.arxiv_2108_08294.RelRBEquiv.isRelRotaBaxterOp_iff`
* `Papers.arxiv_2108_08294.EndZeroTargetHom`, `Papers.arxiv_2108_08294.EndZeroTargetHom.ofHom`,
  `Papers.arxiv_2108_08294.endZeroOmega`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterOp_endZeroOmega`
* `Papers.arxiv_2108_08294.IsRelRotaBaxterRep`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterRep_def`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterRep_iff`
* `Papers.arxiv_2108_08294.adjMu`, `Papers.arxiv_2108_08294.isRelRotaBaxterRep_adjoint`,
  `Papers.arxiv_2108_08294.instIsRelRotaBaxterRepAdjoint`
* `Papers.arxiv_2108_08294.SemidirectLie`,
  `Papers.arxiv_2108_08294.SemidirectLie.ofProdLinearEquiv`,
  `Papers.arxiv_2108_08294.SemidirectLie.proj`, `Papers.arxiv_2108_08294.SemidirectLie.incl`,
  `Papers.arxiv_2108_08294.SemidirectMod`, `Papers.arxiv_2108_08294.SemidirectMod.ofProd`,
  `Papers.arxiv_2108_08294.semidirectRelRB`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterOp_semidirectRelRB`
* `Papers.arxiv_2108_08294.dualMu`, `Papers.arxiv_2108_08294.isRelRotaBaxterRep_dual`,
  `Papers.arxiv_2108_08294.coadjointMu`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterRep_coadjoint`
* `Papers.arxiv_2108_08294.RelRBPreLie`, `Papers.arxiv_2108_08294.RelRBPreLie.ofRelRB`,
  `Papers.arxiv_2108_08294.relRBPreLieTheta`, `Papers.arxiv_2108_08294.relRBPreLieVartheta`,
  `Papers.arxiv_2108_08294.isLeftPreLieModule_relRBPreLie`

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 2, ``,
lines 367--617):
* Definition 2.1 (lines 372--388): `IsRelRotaBaxterOp`,
  `isRelRotaBaxterOp_self_iff_isLieRotaBaxterOp`.
* Definition 2.2 (lines 389--395): `RelRBHom`, `RelRBEquiv`.
* Example 2.3 (lines 399--419): `EndZeroTargetHom`, `endZeroOmega`,
  `isRelRotaBaxterOp_endZeroOmega`.
* Definition 2.4 (``, ``, lines 422--434): `IsRelRotaBaxterRep`.
* Example 2.5 (``, lines 437--444): `adjMu`, `isRelRotaBaxterRep_adjoint`.
* Proposition 2.6 (``, lines 451--516): `SemidirectLie`, `SemidirectMod`,
  `semidirectRelRB`, `isRelRotaBaxterOp_semidirectRelRB`.
* Proposition 2.7 (``, lines 518--560) and Example 2.8 (lines 562--566):
  `dualMu`, `isRelRotaBaxterRep_dual`, `coadjointMu`, `isRelRotaBaxterRep_coadjoint`.
* Proposition 2.9 (``, lines 579--616): `RelRBPreLie`,
  `relRBPreLieTheta`, `relRBPreLieVartheta`, `isLeftPreLieModule_relRBPreLie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open LieAlgebra

/-! ### Relative Rota--Baxter Operators and Morphisms -/

section Operators
/-- An `R`-linear map `T : V →ₗ[R] g` from a `g`-Lie module `V` to a Lie `R`-algebra `g` is a
**relative Rota--Baxter operator** if `⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)` for all `u, v : V`.
-/
class IsRelRotaBaxterOp {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    (T : V →ₗ[R] g) : Prop where
  /-- The relative Rota--Baxter identity `⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)`. -/
  map_lie_relRB (u v : V) : ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆)

/-- Definitional characterization of `IsRelRotaBaxterOp`. -/
theorem isRelRotaBaxterOp_def {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] (T : V →ₗ[R] g) :
    IsRelRotaBaxterOp T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  ⟨fun h ↦ h.map_lie_relRB, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `IsRelRotaBaxterOp T`. -/
@[simp, grind =]
theorem isRelRotaBaxterOp_iff {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] {T : V →ₗ[R] g} :
    IsRelRotaBaxterOp T ↔ ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆) :=
  isRelRotaBaxterOp_def T

/-- A relative Rota--Baxter operator with respect to the adjoint representation of `g` on itself
is equivalent to a Lie Rota--Baxter operator of weight `0`. -/
theorem isRelRotaBaxterOp_self_iff_isLieRotaBaxterOp {R g : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] (T : g →ₗ[R] g) :
    IsRelRotaBaxterOp T ↔ RotaBaxter.IsLieRotaBaxterOp (0 : R) T := by
  simp [isRelRotaBaxterOp_iff, RotaBaxter.isLieRotaBaxterOp_iff, sub_eq_add_neg, lie_skew]
end Operators

section Morphisms
/-- A homomorphism from `(g, V, T)` to `(g', V', T')` consists of `toLieHom : g →ₗ⁅R⁆ g'` and
`toLinearMap : V →ₗ[R] V'` satisfying `T' ∘ₗ toLinearMap = toLieHom.toLinearMap ∘ₗ T` and
`toLinearMap ⁅x, u⁆ = ⁅toLieHom x, toLinearMap u⁆`. -/
@[ext]
structure RelRBHom {R g V g' V' : Type*} [CommRing R]
    [LieRing g] [LieAlgebra R g] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V]
    [LieRing g'] [LieAlgebra R g'] [AddCommGroup V'] [Module R V']
    [LieRingModule g' V'] [LieModule R g' V']
    (T : V →ₗ[R] g) (T' : V' →ₗ[R] g') where
  /-- The underlying Lie algebra homomorphism `g →ₗ⁅R⁆ g'`. -/
  toLieHom : g →ₗ⁅R⁆ g'
  /-- The underlying `R`-linear map `V →ₗ[R] V'`. -/
  toLinearMap : V →ₗ[R] V'
  /-- Compatibility of `T` and `T'`: `T' ∘ₗ toLinearMap = toLieHom.toLinearMap ∘ₗ T`. -/
  comp_eq : T' ∘ₗ toLinearMap = toLieHom.toLinearMap ∘ₗ T
  /-- Module equivariance: `toLinearMap ⁅x, u⁆ = ⁅toLieHom x, toLinearMap u⁆`. -/
  map_lie' (x : g) (u : V) : toLinearMap ⁅x, u⁆ = ⁅toLieHom x, toLinearMap u⁆

namespace RelRBHom
section Id
variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

/-- The identity morphism on `T : V →ₗ[R] g`. -/
def id (T : V →ₗ[R] g) : RelRBHom T T where
  toLieHom := LieHom.id; toLinearMap := LinearMap.id; comp_eq := rfl; map_lie' _ _ := rfl
@[simp] theorem id_toLieHom (T : V →ₗ[R] g) : (id T).toLieHom = LieHom.id := by rfl
@[simp] theorem id_toLinearMap (T : V →ₗ[R] g) : (id T).toLinearMap = LinearMap.id := by rfl
end Id

section Two
variable {R g V g' V' : Type*} [CommRing R]
  [LieRing g] [LieAlgebra R g] [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing g'] [LieAlgebra R g'] [AddCommGroup V'] [Module R V']
  [LieRingModule g' V'] [LieModule R g' V'] {T : V →ₗ[R] g} {T' : V' →ₗ[R] g'}

/-- Pointwise intertwining equation `T' (f.toLinearMap u) = f.toLieHom (T u)`. -/
@[simp, grind =] theorem map_apply (f : RelRBHom T T') (u : V) :
    T' (f.toLinearMap u) = f.toLieHom (T u) := LinearMap.congr_fun f.comp_eq u

/-- Pointwise equivariance `f.toLinearMap ⁅x, u⁆ = ⁅f.toLieHom x, f.toLinearMap u⁆`. -/
@[simp, grind =] theorem map_lie (f : RelRBHom T T') (x : g) (u : V) :
    f.toLinearMap ⁅x, u⁆ = ⁅f.toLieHom x, f.toLinearMap u⁆ := f.map_lie' x u

section Comp
variable {g'' V'' : Type*} [LieRing g''] [LieAlgebra R g'']
  [AddCommGroup V''] [Module R V''] [LieRingModule g'' V''] [LieModule R g'' V'']
  {T'' : V'' →ₗ[R] g''}

/-- Composition `h.comp f` of morphisms `f : RelRBHom T T'` and `h : RelRBHom T' T''`. -/
def comp (h : RelRBHom T' T'') (f : RelRBHom T T') : RelRBHom T T'' where
  toLieHom := h.toLieHom.comp f.toLieHom
  toLinearMap := h.toLinearMap ∘ₗ f.toLinearMap
  comp_eq := by ext u; simp
  map_lie' x u := by simp
@[simp] theorem comp_toLieHom (h : RelRBHom T' T'') (f : RelRBHom T T') :
    (h.comp f).toLieHom = h.toLieHom.comp f.toLieHom := by rfl
@[simp] theorem comp_toLinearMap (h : RelRBHom T' T'') (f : RelRBHom T T') :
    (h.comp f).toLinearMap = h.toLinearMap ∘ₗ f.toLinearMap := by rfl
@[simp] theorem id_comp (f : RelRBHom T T') : (id T').comp f = f := by ext <;> simp
@[simp] theorem comp_id (f : RelRBHom T T') : f.comp (id T) = f := by ext <;> simp

section Assoc
variable {g''' V''' : Type*} [LieRing g'''] [LieAlgebra R g''']
  [AddCommGroup V'''] [Module R V'''] [LieRingModule g''' V'''] [LieModule R g''' V''']
  {T''' : V''' →ₗ[R] g'''}
@[simp] theorem comp_assoc (k : RelRBHom T'' T''') (h : RelRBHom T' T'') (f : RelRBHom T T') :
    (k.comp h).comp f = k.comp (h.comp f) := by ext <;> rfl
end Assoc
end Comp
end Two
end RelRBHom

/-- An equivalence from `(g, V, T)` to `(g', V', T')` consists of `toLieEquiv : g ≃ₗ⁅R⁆ g'` and
`toLinearEquiv : V ≃ₗ[R] V'` satisfying
`T' ∘ₗ toLinearEquiv.toLinearMap = toLieEquiv.toLieHom.toLinearMap ∘ₗ T` and
`toLinearEquiv ⁅x, u⁆ = ⁅toLieEquiv x, toLinearEquiv u⁆`. -/
@[ext]
structure RelRBEquiv {R g V g' V' : Type*} [CommRing R]
    [LieRing g] [LieAlgebra R g] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V]
    [LieRing g'] [LieAlgebra R g'] [AddCommGroup V'] [Module R V']
    [LieRingModule g' V'] [LieModule R g' V']
    (T : V →ₗ[R] g) (T' : V' →ₗ[R] g') where
  /-- The underlying Lie algebra equivalence `g ≃ₗ⁅R⁆ g'`. -/
  toLieEquiv : g ≃ₗ⁅R⁆ g'
  /-- The underlying `R`-linear equivalence `V ≃ₗ[R] V'`. -/
  toLinearEquiv : V ≃ₗ[R] V'
  /-- Compatibility of `T` and `T'` along the equivalences. -/
  comp_eq : T' ∘ₗ toLinearEquiv.toLinearMap = toLieEquiv.toLieHom.toLinearMap ∘ₗ T
  /-- Module equivariance: `toLinearEquiv ⁅x, u⁆ = ⁅toLieEquiv x, toLinearEquiv u⁆`. -/
  map_lie' (x : g) (u : V) : toLinearEquiv ⁅x, u⁆ = ⁅toLieEquiv x, toLinearEquiv u⁆

namespace RelRBEquiv
section Refl
variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

/-- The identity equivalence on `T : V →ₗ[R] g`. -/
def refl (T : V →ₗ[R] g) : RelRBEquiv T T where
  toLieEquiv := LieEquiv.refl; toLinearEquiv := LinearEquiv.refl R V
  comp_eq := rfl; map_lie' _ _ := rfl
@[simp] theorem refl_toLieEquiv (T : V →ₗ[R] g) : (refl T).toLieEquiv = LieEquiv.refl := by rfl
@[simp] theorem refl_toLinearEquiv (T : V →ₗ[R] g) :
    (refl T).toLinearEquiv = LinearEquiv.refl R V := by rfl
end Refl

section Two
variable {R g V g' V' : Type*} [CommRing R]
  [LieRing g] [LieAlgebra R g] [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing g'] [LieAlgebra R g'] [AddCommGroup V'] [Module R V']
  [LieRingModule g' V'] [LieModule R g' V'] {T : V →ₗ[R] g} {T' : V' →ₗ[R] g'}

/-- Pointwise intertwining equation `T' (e.toLinearEquiv u) = e.toLieEquiv (T u)`. -/
@[simp, grind =] theorem map_apply (e : RelRBEquiv T T') (u : V) :
    T' (e.toLinearEquiv u) = e.toLieEquiv (T u) := LinearMap.congr_fun e.comp_eq u

/-- Pointwise equivariance `e.toLinearEquiv ⁅x, u⁆ = ⁅e.toLieEquiv x, e.toLinearEquiv u⁆`. -/
@[simp, grind =] theorem map_lie (e : RelRBEquiv T T') (x : g) (u : V) :
    e.toLinearEquiv ⁅x, u⁆ = ⁅e.toLieEquiv x, e.toLinearEquiv u⁆ := e.map_lie' x u

/-- Forgetful map sending a `RelRBEquiv T T'` to the underlying `RelRBHom T T'`. -/
def toRelRBHom (e : RelRBEquiv T T') : RelRBHom T T' where
  toLieHom := e.toLieEquiv.toLieHom; toLinearMap := e.toLinearEquiv.toLinearMap
  comp_eq := e.comp_eq; map_lie' := e.map_lie'
@[simp] theorem toRelRBHom_toLieHom (e : RelRBEquiv T T') :
    e.toRelRBHom.toLieHom = e.toLieEquiv.toLieHom := by rfl
@[simp] theorem toRelRBHom_toLinearMap (e : RelRBEquiv T T') :
    e.toRelRBHom.toLinearMap = e.toLinearEquiv.toLinearMap := by rfl
@[simp] theorem toRelRBHom_refl (T : V →ₗ[R] g) : (refl T).toRelRBHom = RelRBHom.id T := by rfl

/-- The inverse equivalence of `e : RelRBEquiv T T'`. -/
@[symm]
def symm (e : RelRBEquiv T T') : RelRBEquiv T' T where
  toLieEquiv := e.toLieEquiv.symm
  toLinearEquiv := e.toLinearEquiv.symm
  comp_eq := by
    ext u'; apply e.toLieEquiv.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap,
      LieEquiv.coe_coe, LieEquiv.apply_symm_apply, ← e.map_apply, LinearEquiv.apply_symm_apply]
  map_lie' x' u' := by
    apply e.toLinearEquiv.injective
    simp only [LinearEquiv.apply_symm_apply, map_lie, LieEquiv.apply_symm_apply]
@[simp] theorem symm_toLieEquiv (e : RelRBEquiv T T') :
    e.symm.toLieEquiv = e.toLieEquiv.symm := by rfl
@[simp] theorem symm_toLinearEquiv (e : RelRBEquiv T T') :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl
@[simp] theorem symm_symm (e : RelRBEquiv T T') : e.symm.symm = e := by rfl

theorem toLieEquiv_symm_apply_apply (e : RelRBEquiv T T') (x : g) :
    e.symm.toLieEquiv (e.toLieEquiv x) = x := e.toLieEquiv.symm_apply_apply x
theorem toLieEquiv_apply_symm_apply (e : RelRBEquiv T T') (x' : g') :
    e.toLieEquiv (e.symm.toLieEquiv x') = x' := e.toLieEquiv.apply_symm_apply x'
theorem toLinearEquiv_symm_apply_apply (e : RelRBEquiv T T') (u : V) :
    e.symm.toLinearEquiv (e.toLinearEquiv u) = u := e.toLinearEquiv.symm_apply_apply u
theorem toLinearEquiv_apply_symm_apply (e : RelRBEquiv T T') (u' : V') :
    e.toLinearEquiv (e.symm.toLinearEquiv u') = u' := e.toLinearEquiv.apply_symm_apply u'
@[simp] theorem toRelRBHom_symm_comp (e : RelRBEquiv T T') :
    e.symm.toRelRBHom.comp e.toRelRBHom = RelRBHom.id T := by ext x <;> simp
@[simp] theorem toRelRBHom_comp_symm (e : RelRBEquiv T T') :
    e.toRelRBHom.comp e.symm.toRelRBHom = RelRBHom.id T' := by ext x <;> simp

/-- Transfer of `IsRelRotaBaxterOp` along a `RelRBEquiv`. -/
theorem isRelRotaBaxterOp_iff (e : RelRBEquiv T T') :
    IsRelRotaBaxterOp T ↔ IsRelRotaBaxterOp T' := by
  constructor
  · intro hT; refine ⟨fun u' v' ↦ ?_⟩
    have h0 := congrArg e.toLieEquiv
      (hT.map_lie_relRB (e.toLinearEquiv.symm u') (e.toLinearEquiv.symm v'))
    simp only [LieEquiv.map_lie, ← e.map_apply, map_sub, e.map_lie,
      LinearEquiv.apply_symm_apply] at h0
    simpa only [map_sub] using h0
  · intro hT'; refine ⟨fun u v ↦ e.toLieEquiv.injective ?_⟩
    have h0 := hT'.map_lie_relRB (e.toLinearEquiv u) (e.toLinearEquiv v)
    simp only [e.map_apply, ← LieEquiv.map_lie, ← e.map_lie, ← map_sub] at h0
    exact h0

section Trans
variable {g'' V'' : Type*} [LieRing g''] [LieAlgebra R g'']
  [AddCommGroup V''] [Module R V''] [LieRingModule g'' V''] [LieModule R g'' V'']
  {T'' : V'' →ₗ[R] g''}

/-- Composition `e₁.trans e₂` of equivalences `e₁ : RelRBEquiv T T'` and
`e₂ : RelRBEquiv T' T''`. -/
@[trans]
def trans (e₁ : RelRBEquiv T T') (e₂ : RelRBEquiv T' T'') : RelRBEquiv T T'' where
  toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  comp_eq := by ext u; simp
  map_lie' x u := by simp
@[simp] theorem trans_toLieEquiv (e₁ : RelRBEquiv T T') (e₂ : RelRBEquiv T' T'') :
    (e₁.trans e₂).toLieEquiv = e₁.toLieEquiv.trans e₂.toLieEquiv := by rfl
@[simp] theorem trans_toLinearEquiv (e₁ : RelRBEquiv T T') (e₂ : RelRBEquiv T' T'') :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl
@[simp] theorem toRelRBHom_trans (e₁ : RelRBEquiv T T') (e₂ : RelRBEquiv T' T'') :
    (e₁.trans e₂).toRelRBHom = e₂.toRelRBHom.comp e₁.toRelRBHom := by ext <;> rfl
end Trans

@[simp] theorem self_trans_symm (e : RelRBEquiv T T') :
    e.trans e.symm = refl T := by ext x <;> simp
@[simp] theorem symm_trans_self (e : RelRBEquiv T T') :
    e.symm.trans e = refl T' := by ext x <;> simp
end Two
end RelRBEquiv
end Morphisms

/-! ### Endomorphism Complex Example -/

section EndZeroExample
variable {R W h : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup h] [Module R h]

/-- The module `Hom_R(h, ker tau)` equipped with the natural Lie action of
`TwoTermComplex.EndZero tau` given by `⁅(A₀, A₁), Φ⁆ = A₁ ∘ Φ - Φ ∘ A₀`. -/
@[expose] def EndZeroTargetHom (tau : W →ₗ[R] h) : Type _ := h →ₗ[R] LinearMap.ker tau

namespace EndZeroTargetHom
variable {tau : W →ₗ[R] h}
/-- Additive commutative group structure on `EndZeroTargetHom tau` inherited from linear maps. -/
instance instAddCommGroup : AddCommGroup (EndZeroTargetHom tau) :=
  inferInstanceAs (AddCommGroup (h →ₗ[R] LinearMap.ker tau))
/-- `R`-module structure on `EndZeroTargetHom tau` inherited from linear maps. -/
instance instModule : Module R (EndZeroTargetHom tau) :=
  inferInstanceAs (Module R (h →ₗ[R] LinearMap.ker tau))

variable (tau) in
/-- Canonical `R`-linear equivalence `(h →ₗ[R] LinearMap.ker tau) ≃ₗ[R] EndZeroTargetHom tau`. -/
def ofHom : (h →ₗ[R] LinearMap.ker tau) ≃ₗ[R] EndZeroTargetHom tau :=
  LinearEquiv.refl R (h →ₗ[R] LinearMap.ker tau)

/-- Definitional characterization of `EndZeroTargetHom.ofHom`. -/
theorem ofHom_def (f : h →ₗ[R] LinearMap.ker tau) :
    (ofHom tau).symm (ofHom tau f) = f := by rfl

/-- Extensionality for `EndZeroTargetHom tau`. -/
@[ext] theorem ext {Φ Ψ : EndZeroTargetHom tau}
    (h : ∀ α : h, ((ofHom tau).symm Φ α : LinearMap.ker tau) =
      ((ofHom tau).symm Ψ α : LinearMap.ker tau)) : Φ = Ψ :=
  (ofHom tau).symm.injective (LinearMap.ext h)

/-- Lie action of `TwoTermComplex.EndZero tau` on `EndZeroTargetHom tau` via
`⁅A, Φ⁆ = A.1.2 ∘ Φ - Φ ∘ A.1.1`. -/
instance instBracket : Bracket (TwoTermComplex.EndZero tau) (EndZeroTargetHom tau) where
  bracket A Φ := ofHom tau
    { toFun α :=
        ⟨A.1.2 (((ofHom tau).symm Φ α : LinearMap.ker tau) : W) -
          (((ofHom tau).symm Φ (A.1.1 α) : LinearMap.ker tau) : W), by
          have hA : A.1.1 ∘ₗ tau = tau ∘ₗ A.1.2 := TwoTermComplex.mem_endZero_iff.mp A.2
          have h1 : tau (A.1.2 (((ofHom tau).symm Φ α : LinearMap.ker tau) : W)) =
              A.1.1 (tau (((ofHom tau).symm Φ α : LinearMap.ker tau) : W)) :=
            (LinearMap.congr_fun hA _).symm
          rw [LinearMap.mem_ker, map_sub, h1, ((ofHom tau).symm Φ α).2, map_zero,
            ((ofHom tau).symm Φ (A.1.1 α)).2, sub_zero]⟩
      map_add' α β := Subtype.ext <| by simp only [map_add, Submodule.coe_add]; abel
      map_smul' r α := Subtype.ext <| by
        simp only [map_smul, RingHom.id_apply, SetLike.val_smul, smul_sub] }

/-- Pointwise formula for the action of `TwoTermComplex.EndZero tau` on `EndZeroTargetHom tau`. -/
@[simp, grind =] theorem symm_lie_coe (A : TwoTermComplex.EndZero tau)
    (Φ : EndZeroTargetHom tau) (α : h) :
    (((ofHom tau).symm ⁅A, Φ⁆ α : LinearMap.ker tau) : W) =
      A.1.2 (((ofHom tau).symm Φ α : LinearMap.ker tau) : W) -
        (((ofHom tau).symm Φ (A.1.1 α) : LinearMap.ker tau) : W) := by rfl

/-- `LieRingModule` instance for `TwoTermComplex.EndZero tau` acting on `EndZeroTargetHom tau`. -/
instance instLieRingModule :
    LieRingModule (TwoTermComplex.EndZero tau) (EndZeroTargetHom tau) where
  add_lie A B Φ := (ofHom tau).symm.injective <| by
    ext α
    have h1 : (A + B).1.1 = A.1.1 + B.1.1 := rfl
    have h2 : (A + B).1.2 = A.1.2 + B.1.2 := rfl
    simp only [symm_lie_coe, h1, h2, map_add, LinearMap.add_apply, Submodule.coe_add]; abel
  lie_add A Φ Ψ := (ofHom tau).symm.injective <| by
    ext α
    simp only [symm_lie_coe, map_add, LinearMap.add_apply, Submodule.coe_add]; abel
  leibniz_lie A B Φ := (ofHom tau).symm.injective <| by
    ext α
    have h1 : (⁅A, B⁆ : TwoTermComplex.EndZero tau).1.1 = A.1.1 ∘ₗ B.1.1 - B.1.1 ∘ₗ A.1.1 := rfl
    have h2 : (⁅A, B⁆ : TwoTermComplex.EndZero tau).1.2 = A.1.2 ∘ₗ B.1.2 - B.1.2 ∘ₗ A.1.2 := rfl
    simp only [symm_lie_coe, h1, h2, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_add, Submodule.coe_sub]; abel

/-- `LieModule R` instance for `TwoTermComplex.EndZero tau` acting on `EndZeroTargetHom tau`. -/
instance instLieModule : LieModule R (TwoTermComplex.EndZero tau) (EndZeroTargetHom tau) where
  smul_lie r A Φ := (ofHom tau).symm.injective <| by
    ext α
    have hf : (r • A).1.1 = r • A.1.1 := rfl
    have hs : (r • A).1.2 = r • A.1.2 := rfl
    rw [symm_lie_coe, hf, hs]
    simp only [symm_lie_coe, LinearMap.smul_apply, map_smul, SetLike.val_smul, smul_sub]
  lie_smul r A Φ := (ofHom tau).symm.injective <| by
    ext α; simp only [symm_lie_coe, map_smul, LinearMap.smul_apply, SetLike.val_smul, smul_sub]
end EndZeroTargetHom

/-- The relative Rota--Baxter operator `Ω : EndZeroTargetHom tau →ₗ[R] TwoTermComplex.EndZero tau`
sending `Φ ↦ (0, Φ ∘ tau)`. -/
def endZeroOmega (tau : W →ₗ[R] h) : EndZeroTargetHom tau →ₗ[R] TwoTermComplex.EndZero tau where
  toFun Φ :=
    ⟨(0, (LinearMap.ker tau).subtype ∘ₗ (EndZeroTargetHom.ofHom tau).symm Φ ∘ₗ tau), by
      rw [TwoTermComplex.mem_endZero_iff]; ext w
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype,
        LinearMap.mem_ker.mp ((EndZeroTargetHom.ofHom tau).symm Φ (tau w)).2]⟩
  map_add' _ _ := Subtype.ext <| by ext x <;> simp
  map_smul' _ _ := Subtype.ext <| by ext x <;> simp

/-- Underlying endomorphism pair of `endZeroOmega tau Φ`. -/
@[simp, grind =] theorem coe_endZeroOmega (tau : W →ₗ[R] h) (Φ : EndZeroTargetHom tau) :
    ((endZeroOmega tau Φ : TwoTermComplex.EndZero tau) : Module.End R h × Module.End R W) =
      (0, (LinearMap.ker tau).subtype ∘ₗ (EndZeroTargetHom.ofHom tau).symm Φ ∘ₗ tau) := by rfl

/-- `endZeroOmega tau` is a relative Rota--Baxter operator on `TwoTermComplex.EndZero tau`. -/
theorem isRelRotaBaxterOp_endZeroOmega (tau : W →ₗ[R] h) :
    IsRelRotaBaxterOp (endZeroOmega tau) := by
  refine ⟨fun Φ Ψ ↦ ?_⟩
  have hkill (Y : EndZeroTargetHom tau) (w : W) :
      tau (((EndZeroTargetHom.ofHom tau).symm Y (tau w) : LinearMap.ker tau) : W) = 0 :=
    ((EndZeroTargetHom.ofHom tau).symm Y (tau w)).2
  have h1 : ⁅endZeroOmega tau Φ, endZeroOmega tau Ψ⁆ = 0 := by
    apply Subtype.ext; ext α <;> simp [coe_endZeroOmega, hkill]
  have h2 : ⁅endZeroOmega tau Φ, Ψ⁆ = 0 := by
    apply (EndZeroTargetHom.ofHom tau).symm.injective; ext α
    simp [EndZeroTargetHom.symm_lie_coe, coe_endZeroOmega]
  have h3 : ⁅endZeroOmega tau Ψ, Φ⁆ = 0 := by
    apply (EndZeroTargetHom.ofHom tau).symm.injective; ext α
    simp [EndZeroTargetHom.symm_lie_coe, coe_endZeroOmega]
  rw [h1, h2, h3, sub_zero, map_zero]

/-- Typeclass instance showing `endZeroOmega tau` is a relative Rota--Baxter operator. -/
instance instIsRelRotaBaxterOpEndZeroOmega (tau : W →ₗ[R] h) :
    IsRelRotaBaxterOp (endZeroOmega tau) := isRelRotaBaxterOp_endZeroOmega tau
end EndZeroExample

/-! ### Representations and Adjoint Representation -/

section Representations
/-- A **representation** of a relative Rota--Baxter operator `T : V →ₗ[R] g` on a 2-term complex
of `g`-Lie modules `tau : W →ₗ[R] h` consists of an `R`-linear map `mu : V →ₗ[R] h →ₗ[R] W`
satisfying `mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆` and
`⁅T u, tau ξ⁆ = tau ⁅T u, ξ⁆ + tau (mu u (tau ξ))`. -/
class IsRelRotaBaxterRep {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) : Prop where
  /-- Equivariance of `mu`: `mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆`. -/
  map_lie_mu (x : g) (u : V) (α : h) : mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆
  /-- Compatibility of `T`, `tau`, and `mu`: `⁅T u, tau ξ⁆ = tau ⁅T u, ξ⁆ + tau (mu u (tau ξ))`.
  -/
  map_lie_tau (u : V) (ξ : W) : ⁅T u, tau ξ⁆ = tau ⁅T u, ξ⁆ + tau (mu u (tau ξ))

/-- Definitional characterization of `IsRelRotaBaxterRep`. -/
theorem isRelRotaBaxterRep_def {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    IsRelRotaBaxterRep T tau mu ↔
      (∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆) ∧
        (∀ (u : V) (ξ : W), ⁅T u, tau ξ⁆ = tau ⁅T u, ξ⁆ + tau (mu u (tau ξ))) :=
  ⟨fun h ↦ ⟨h.map_lie_mu, h.map_lie_tau⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Simplification characterization of `IsRelRotaBaxterRep T tau mu`. -/
@[simp, grind =]
theorem isRelRotaBaxterRep_iff {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W} :
    IsRelRotaBaxterRep T tau mu ↔
      (∀ (x : g) (u : V) (α : h), mu ⁅x, u⁆ α = ⁅x, mu u α⁆ - mu u ⁅x, α⁆) ∧
        (∀ (u : V) (ξ : W), ⁅T u, tau ξ⁆ = tau ⁅T u, ξ⁆ + tau (mu u (tau ξ))) :=
  isRelRotaBaxterRep_def T tau mu

section Adjoint
variable (R g V : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

/-- The adjoint action map `adjMu R g V : V →ₗ[R] g →ₗ[R] V` defined by
`adjMu R g V u x = -⁅x, u⁆`. -/
def adjMu : V →ₗ[R] g →ₗ[R] V :=
  LinearMap.mk₂ R (fun u x ↦ -⁅x, u⁆)
    (fun _ _ _ ↦ by simp only [lie_add, neg_add]) (fun _ _ _ ↦ by simp only [lie_smul, smul_neg])
    (fun _ _ _ ↦ by simp only [add_lie, neg_add]) (fun _ _ _ ↦ by simp only [smul_lie, smul_neg])

/-- Definitional formula for `adjMu`. -/
theorem adjMu_def (u : V) (x : g) : adjMu R g V u x = -⁅x, u⁆ := by rfl

/-- Evaluation formula `adjMu R g V u x = -⁅x, u⁆`. -/
@[simp, grind =] theorem adjMu_apply (u : V) (x : g) : adjMu R g V u x = -⁅x, u⁆ := by rfl

variable {R g V}
/-- Every relative Rota--Baxter operator `T : V →ₗ[R] g` admits the **adjoint representation** on
the 2-term complex `T : V →ₗ[R] g` with `mu = adjMu R g V`. -/
theorem isRelRotaBaxterRep_adjoint (T : V →ₗ[R] g) [hT : IsRelRotaBaxterOp T] :
    IsRelRotaBaxterRep T T (adjMu R g V) where
  map_lie_mu x u α := by
    rw [adjMu_apply, adjMu_apply, adjMu_apply, lie_neg, leibniz_lie x α u]; abel
  map_lie_tau u ξ := by simp only [adjMu_apply, hT.map_lie_relRB u ξ, map_sub, map_neg]; abel

/-- Typeclass instance for the adjoint representation of a relative Rota--Baxter operator. -/
instance instIsRelRotaBaxterRepAdjoint (T : V →ₗ[R] g) [IsRelRotaBaxterOp T] :
    IsRelRotaBaxterRep T T (adjMu R g V) := isRelRotaBaxterRep_adjoint T
end Adjoint
end Representations

/-! ### Semidirect Product Relative Rota--Baxter Lie Algebra -/

section Semidirect
/-- The semidirect product Lie algebra `g ⋉ h` of a Lie algebra `g` and a `g`-Lie module `h`,
with Lie bracket `⁅(x, α), (y, β)⁆ = (⁅x, y⁆, ⁅x, β⁆ - ⁅y, α⁆)`. -/
@[ext]
structure SemidirectLie (g h : Type*) where
  /-- First component in the Lie algebra `g`. -/
  fst : g
  /-- Second component in the Lie module `h`. -/
  snd : h

namespace SemidirectLie
/-- Raw equivalence between `SemidirectLie g h` and the product type `g × h`. -/
@[expose] def toProd {g h : Type*} : SemidirectLie g h ≃ g × h where
  toFun x := (x.fst, x.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

section AddModule
variable {R g h : Type*} [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup h] [Module R h]
/-- Additive commutative group structure on `SemidirectLie g h` transported from `g × h`. -/
instance instAddCommGroup : AddCommGroup (SemidirectLie g h) := toProd.addCommGroup
@[simp, grind =] theorem zero_fst : (0 : SemidirectLie g h).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : SemidirectLie g h).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (x y : SemidirectLie g h) : (x + y).fst = x.fst + y.fst := by rfl
@[simp, grind =] theorem add_snd (x y : SemidirectLie g h) : (x + y).snd = x.snd + y.snd := by rfl
@[simp, grind =] theorem sub_fst (x y : SemidirectLie g h) : (x - y).fst = x.fst - y.fst := by rfl
@[simp, grind =] theorem sub_snd (x y : SemidirectLie g h) : (x - y).snd = x.snd - y.snd := by rfl
@[simp, grind =] theorem neg_fst (x : SemidirectLie g h) : (-x).fst = -x.fst := by rfl
@[simp, grind =] theorem neg_snd (x : SemidirectLie g h) : (-x).snd = -x.snd := by rfl

/-- `R`-module structure on `SemidirectLie g h` transported from `g × h`. -/
instance instModule : Module R (SemidirectLie g h) :=
  { toProd with map_add' _ _ := rfl : SemidirectLie g h ≃+ g × h }.module R
@[simp, grind =] theorem smul_fst (r : R) (x : SemidirectLie g h) :
    (r • x).fst = r • x.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (x : SemidirectLie g h) :
    (r • x).snd = r • x.snd := by rfl

variable (R) in
/-- Canonical `R`-linear equivalence `(g × h) ≃ₗ[R] SemidirectLie g h`. -/
def ofProdLinearEquiv : (g × h) ≃ₗ[R] SemidirectLie g h where
  toFun p := ⟨p.1, p.2⟩; invFun x := (x.fst, x.snd)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem ofProdLinearEquiv_apply (p : g × h) :
    (ofProdLinearEquiv R p : SemidirectLie g h) = ⟨p.1, p.2⟩ := by rfl
@[simp, grind =] theorem ofProdLinearEquiv_symm_apply (x : SemidirectLie g h) :
    ((ofProdLinearEquiv R).symm x : g × h) = (x.fst, x.snd) := by rfl
end AddModule

section Lie
variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
/-- Semidirect product Lie bracket `⁅(x, α), (y, β)⁆ = (⁅x, y⁆, ⁅x, β⁆ - ⁅y, α⁆)` on
`SemidirectLie g h`. -/
instance instBracket : Bracket (SemidirectLie g h) (SemidirectLie g h) where
  bracket x y := ⟨⁅x.fst, y.fst⁆, ⁅x.fst, y.snd⁆ - ⁅y.fst, x.snd⁆⟩
@[simp, grind =] theorem lie_fst (x y : SemidirectLie g h) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := by rfl
@[simp, grind =] theorem lie_snd (x y : SemidirectLie g h) :
    ⁅x, y⁆.snd = ⁅x.fst, y.snd⁆ - ⁅y.fst, x.snd⁆ := by rfl

/-- Lie ring structure on the semidirect product `SemidirectLie g h`. -/
instance instLieRing : LieRing (SemidirectLie g h) where
  add_lie x y z := by
    ext
    · exact add_lie _ _ _
    · simp only [lie_snd, add_fst, add_snd, add_lie, lie_add]; abel
  lie_add x y z := by
    ext
    · exact lie_add _ _ _
    · simp only [lie_snd, add_fst, add_snd, lie_add, add_lie]; abel
  lie_self x := by
    ext
    · exact lie_self _
    · simp only [lie_snd, zero_snd, sub_self]
  leibniz_lie x y z := by
    ext
    · exact leibniz_lie _ _ _
    · have h1 := leibniz_lie x.fst y.fst z.snd
      have h2 := leibniz_lie x.fst z.fst y.snd
      have h3 := leibniz_lie y.fst z.fst x.snd
      simp only [lie_snd, lie_fst, add_snd, lie_sub, h1, h2, h3]; abel

/-- Lie `R`-algebra structure on the semidirect product `SemidirectLie g h`. -/
instance instLieAlgebra : LieAlgebra R (SemidirectLie g h) where
  lie_smul r x y := by
    ext
    · exact lie_smul _ _ _
    · simp only [lie_snd, smul_fst, smul_snd, lie_smul, smul_lie, smul_sub]

variable (R) in
/-- Canonical Lie algebra projection `SemidirectLie g h →ₗ⁅R⁆ g`. -/
def proj : SemidirectLie g h →ₗ⁅R⁆ g where
  toFun x := x.fst; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
@[simp, grind =] theorem proj_apply (x : SemidirectLie g h) : proj R x = x.fst := by rfl

variable (R) in
/-- Canonical Lie algebra inclusion `g →ₗ⁅R⁆ SemidirectLie g h`. -/
def incl : g →ₗ⁅R⁆ SemidirectLie g h where
  toFun x := ⟨x, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_lie' {x y} := by ext <;> simp
@[simp, grind =] theorem incl_apply (x : g) : (incl R x : SemidirectLie g h) = ⟨x, 0⟩ := by rfl
end Lie
end SemidirectLie

/-- The semidirect product Lie module `V ⊕ W` over `SemidirectLie g h` determined by a
representation `(T, tau, mu)`. -/
@[expose] def SemidirectMod {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (_T : V →ₗ[R] g) (_tau : W →ₗ[R] h) (_mu : V →ₗ[R] h →ₗ[R] W) : Type _ :=
  V × W

namespace SemidirectMod
section Basic
variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}

/-- Additive commutative group structure on `SemidirectMod T tau mu` inherited from `V × W`. -/
instance instAddCommGroup : AddCommGroup (SemidirectMod T tau mu) :=
  inferInstanceAs (AddCommGroup (V × W))
/-- `R`-module structure on `SemidirectMod T tau mu` inherited from `V × W`. -/
instance instModule : Module R (SemidirectMod T tau mu) := inferInstanceAs (Module R (V × W))
variable (T tau mu) in
/-- Canonical `R`-linear equivalence `(V × W) ≃ₗ[R] SemidirectMod T tau mu`. -/
def ofProd : (V × W) ≃ₗ[R] SemidirectMod T tau mu := LinearEquiv.refl R (V × W)

/-- First coordinate in `V` of an element of `SemidirectMod T tau mu`. -/
def fst (m : SemidirectMod T tau mu) : V := ((ofProd T tau mu).symm m).1
/-- Second coordinate in `W` of an element of `SemidirectMod T tau mu`. -/
def snd (m : SemidirectMod T tau mu) : W := ((ofProd T tau mu).symm m).2

/-- Extensionality for `SemidirectMod T tau mu` by coordinates `fst` and `snd`. -/
@[ext] theorem ext {m n : SemidirectMod T tau mu} (h1 : m.fst = n.fst) (h2 : m.snd = n.snd) :
    m = n := (ofProd T tau mu).symm.injective (Prod.ext h1 h2)
@[simp, grind =] theorem zero_fst : (0 : SemidirectMod T tau mu).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : SemidirectMod T tau mu).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (m n : SemidirectMod T tau mu) :
    (m + n).fst = m.fst + n.fst := by rfl
@[simp, grind =] theorem add_snd (m n : SemidirectMod T tau mu) :
    (m + n).snd = m.snd + n.snd := by rfl
@[simp, grind =] theorem sub_fst (m n : SemidirectMod T tau mu) :
    (m - n).fst = m.fst - n.fst := by rfl
@[simp, grind =] theorem sub_snd (m n : SemidirectMod T tau mu) :
    (m - n).snd = m.snd - n.snd := by rfl
@[simp, grind =] theorem neg_fst (m : SemidirectMod T tau mu) : (-m).fst = -m.fst := by rfl
@[simp, grind =] theorem neg_snd (m : SemidirectMod T tau mu) : (-m).snd = -m.snd := by rfl
@[simp, grind =] theorem smul_fst (r : R) (m : SemidirectMod T tau mu) :
    (r • m).fst = r • m.fst := by rfl
@[simp, grind =] theorem smul_snd (r : R) (m : SemidirectMod T tau mu) :
    (r • m).snd = r • m.snd := by rfl
@[simp, grind =] theorem ofProd_fst (p : V × W) : (ofProd T tau mu p).fst = p.1 := by rfl
@[simp, grind =] theorem ofProd_snd (p : V × W) : (ofProd T tau mu p).snd = p.2 := by rfl
@[simp, grind =] theorem ofProd_symm_apply (m : SemidirectMod T tau mu) :
    (ofProd T tau mu).symm m = (m.fst, m.snd) := by rfl
@[simp, grind =] theorem ofProd_fst_snd (m : SemidirectMod T tau mu) :
    ofProd T tau mu (m.fst, m.snd) = m := by rfl
end Basic

section Bracket
variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [LieRingModule g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}

/-- Bracket action of `SemidirectLie g h` on `SemidirectMod T tau mu` given by
`⁅(x, α), (u, ξ)⁆ = (⁅x, u⁆, ⁅x, ξ⁆ - mu u α)`. -/
instance instBracket : Bracket (SemidirectLie g h) (SemidirectMod T tau mu) where
  bracket x m := ofProd T tau mu (⁅x.fst, m.fst⁆, ⁅x.fst, m.snd⁆ - mu m.fst x.snd)
@[simp, grind =] theorem lie_fst (x : SemidirectLie g h) (m : SemidirectMod T tau mu) :
    ⁅x, m⁆.fst = ⁅x.fst, m.fst⁆ := by rfl
@[simp, grind =] theorem lie_snd (x : SemidirectLie g h) (m : SemidirectMod T tau mu) :
    ⁅x, m⁆.snd = ⁅x.fst, m.snd⁆ - mu m.fst x.snd := by rfl
end Bracket

section LieModule
variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}

/-- `LieRingModule` instance for `SemidirectLie g h` acting on `SemidirectMod T tau mu`. -/
instance instLieRingModule [hrep : IsRelRotaBaxterRep T tau mu] :
    LieRingModule (SemidirectLie g h) (SemidirectMod T tau mu) where
  add_lie x y m := by
    ext
    · exact add_lie _ _ _
    · simp only [lie_snd, SemidirectLie.add_fst, SemidirectLie.add_snd, add_snd, add_lie, map_add]
      abel
  lie_add x m n := by
    ext
    · exact lie_add _ _ _
    · simp only [lie_snd, add_fst, add_snd, lie_add, map_add, LinearMap.add_apply]; abel
  leibniz_lie x y m := by
    ext
    · exact leibniz_lie _ _ _
    · have h1 := leibniz_lie x.fst y.fst m.snd
      have h2 := hrep.map_lie_mu x.fst m.fst y.snd
      have h3 := hrep.map_lie_mu y.fst m.fst x.snd
      simp only [lie_snd, lie_fst, SemidirectLie.lie_fst, SemidirectLie.lie_snd, add_snd,
        lie_sub, map_sub, h1, h2, h3]; abel

/-- `LieModule R` instance for `SemidirectLie g h` acting on `SemidirectMod T tau mu`. -/
instance instLieModule [IsRelRotaBaxterRep T tau mu] :
    LieModule R (SemidirectLie g h) (SemidirectMod T tau mu) where
  smul_lie r x m := by
    ext
    · exact smul_lie _ _ _
    · simp only [lie_snd, SemidirectLie.smul_fst, SemidirectLie.smul_snd, smul_snd,
        smul_lie, map_smul, smul_sub]
  lie_smul r x m := by
    ext
    · exact lie_smul _ _ _
    · simp only [lie_snd, smul_fst, smul_snd, lie_smul, map_smul, LinearMap.smul_apply, smul_sub]
end LieModule
end SemidirectMod

section SemidirectMap
variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The direct-sum linear map `T + tau : SemidirectMod T tau mu →ₗ[R] SemidirectLie g h`
sending `(u, ξ) ↦ (T u, tau ξ)`. -/
def semidirectRelRB (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) :
    SemidirectMod T tau mu →ₗ[R] SemidirectLie g h where
  toFun m := ⟨T m.fst, tau m.snd⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
@[simp, grind =] theorem semidirectRelRB_apply (T : V →ₗ[R] g) (tau : W →ₗ[R] h)
    (mu : V →ₗ[R] h →ₗ[R] W) (m : SemidirectMod T tau mu) :
    semidirectRelRB T tau mu m = ⟨T m.fst, tau m.snd⟩ := by rfl

/-- When `T` is a relative Rota--Baxter operator and `(T, tau, mu)` satisfies
`IsRelRotaBaxterRep`, `semidirectRelRB T tau mu` is a relative Rota--Baxter operator on
`SemidirectLie g h`. -/
theorem isRelRotaBaxterOp_semidirectRelRB [LieRingModule g h] [LieModule R g h]
    [LieRingModule g V] [LieModule R g V] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [hT : IsRelRotaBaxterOp T] [hrep : IsRelRotaBaxterRep T tau mu] :
    IsRelRotaBaxterOp (semidirectRelRB T tau mu) where
  map_lie_relRB m n := by
    ext
    · exact hT.map_lie_relRB m.fst n.fst
    · simp only [map_sub, semidirectRelRB_apply, SemidirectLie.lie_snd, SemidirectLie.sub_snd,
        SemidirectMod.lie_snd, hrep.map_lie_tau]; abel

/-- Typeclass instance for `isRelRotaBaxterOp_semidirectRelRB`. -/
instance instIsRelRotaBaxterOpSemidirectRelRB [LieRingModule g h] [LieModule R g h]
    [LieRingModule g V] [LieModule R g V] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    IsRelRotaBaxterOp (semidirectRelRB T tau mu) :=
  isRelRotaBaxterOp_semidirectRelRB T tau mu
end SemidirectMap
end Semidirect

/-! ### Dual and Coadjoint Representations -/

section Dual
section DualDef
variable {R h V W : Type*} [CommRing R] [AddCommGroup h] [Module R h]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The dual action map `mu* : V →ₗ[R] Module.Dual R W →ₗ[R] Module.Dual R h` defined by
`dualMu mu u ε α = -ε (mu u α)`. -/
def dualMu (mu : V →ₗ[R] h →ₗ[R] W) : V →ₗ[R] Module.Dual R W →ₗ[R] Module.Dual R h where
  toFun u := -(mu u).dualMap
  map_add' u v := by
    ext ε α
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.add_apply, map_add]; abel
  map_smul' r u := by
    ext ε α
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, smul_neg]

/-- Definitional formula for `dualMu`. -/
theorem dualMu_def (mu : V →ₗ[R] h →ₗ[R] W) (u : V) : dualMu mu u = -(mu u).dualMap := by rfl

/-- Evaluation formula `dualMu mu u ε α = -ε (mu u α)`. -/
@[simp, grind =] theorem dualMu_apply (mu : V →ₗ[R] h →ₗ[R] W) (u : V)
    (ε : Module.Dual R W) (α : h) : dualMu mu u ε α = -ε (mu u α) := by rfl
end DualDef

/-- The dual representation of `[W →^tau h, mu]` on `Module.Dual R h →^{-tau*} Module.Dual R W`
with action map `dualMu mu`. -/
theorem isRelRotaBaxterRep_dual {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [hrep : IsRelRotaBaxterRep T tau mu] :
    IsRelRotaBaxterRep T (-tau.dualMap) (dualMu mu) where
  map_lie_mu x u ε := by
    ext α
    simp only [dualMu_apply, LinearMap.sub_apply, Module.Dual.lie_apply, hrep.map_lie_mu, map_sub]
    abel
  map_lie_tau u ζ := by
    ext ξ
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, Module.Dual.lie_apply,
      LinearMap.add_apply, dualMu_apply, hrep.map_lie_tau u ξ, map_add, map_neg, neg_neg]; abel

/-- Typeclass instance for the dual representation `isRelRotaBaxterRep_dual`. -/
instance instIsRelRotaBaxterRepDual {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W) [IsRelRotaBaxterRep T tau mu] :
    IsRelRotaBaxterRep T (-tau.dualMap) (dualMu mu) := isRelRotaBaxterRep_dual T tau mu

section Coadjoint
variable (R g V : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

/-- The coadjoint action map `coadjointMu R g V := dualMu (adjMu R g V)`. -/
def coadjointMu : V →ₗ[R] Module.Dual R V →ₗ[R] Module.Dual R g := dualMu (adjMu R g V)

/-- Definitional formula for `coadjointMu`. -/
theorem coadjointMu_def : coadjointMu R g V = dualMu (adjMu R g V) := by rfl

/-- Evaluation formula `coadjointMu R g V u ε x = ε ⁅x, u⁆`. -/
@[simp, grind =] theorem coadjointMu_apply (u : V) (ε : Module.Dual R V) (x : g) :
    coadjointMu R g V u ε x = ε ⁅x, u⁆ := by simp [coadjointMu]

variable {R g V}
/-- Every relative Rota--Baxter operator `T : V →ₗ[R] g` admits the **coadjoint representation**
on `Module.Dual R g →^{-T*} Module.Dual R V` with `mu = coadjointMu R g V`. -/
theorem isRelRotaBaxterRep_coadjoint (T : V →ₗ[R] g) [IsRelRotaBaxterOp T] :
    IsRelRotaBaxterRep T (-T.dualMap) (coadjointMu R g V) :=
  isRelRotaBaxterRep_dual T T (adjMu R g V)

/-- Typeclass instance for the coadjoint representation of a relative Rota--Baxter operator. -/
instance instIsRelRotaBaxterRepCoadjoint (T : V →ₗ[R] g) [IsRelRotaBaxterOp T] :
    IsRelRotaBaxterRep T (-T.dualMap) (coadjointMu R g V) := isRelRotaBaxterRep_coadjoint T
end Coadjoint
end Dual

/-! ### Underlying Left Pre-Lie Algebra and Induced Pre-Lie Bimodule -/

section PreLie
/-- Type synonym equipping `V` with the multiplication `u * v = ⁅T u, v⁆`, which forms a left
pre-Lie algebra whenever `T : V →ₗ[R] g` is a relative Rota--Baxter operator. -/
@[expose] def RelRBPreLie {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] (_T : V →ₗ[R] g) : Type _ := V
namespace RelRBPreLie
/-- Canonical equivalence between `V` and `RelRBPreLie T`. -/
def ofRelRB {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] (T : V →ₗ[R] g) : V ≃ RelRBPreLie T := Equiv.refl V

section Ring
variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] {T : V →ₗ[R] g}
/-- Additive commutative group structure on `RelRBPreLie T` inherited from `V`. -/
instance instAddCommGroup : AddCommGroup (RelRBPreLie T) := inferInstanceAs (AddCommGroup V)
/-- `R`-module structure on `RelRBPreLie T` inherited from `V`. -/
instance instModule : Module R (RelRBPreLie T) := inferInstanceAs (Module R V)
@[simp, grind =] theorem symm_zero : (ofRelRB T).symm 0 = 0 := by rfl
@[simp, grind =] theorem symm_add (x y : RelRBPreLie T) :
    (ofRelRB T).symm (x + y) = (ofRelRB T).symm x + (ofRelRB T).symm y := by rfl
@[simp, grind =] theorem symm_neg (x : RelRBPreLie T) :
    (ofRelRB T).symm (-x) = -(ofRelRB T).symm x := by rfl
@[simp, grind =] theorem symm_sub (x y : RelRBPreLie T) :
    (ofRelRB T).symm (x - y) = (ofRelRB T).symm x - (ofRelRB T).symm y := by rfl
@[simp, grind =] theorem symm_smul (r : R) (x : RelRBPreLie T) :
    (ofRelRB T).symm (r • x) = r • (ofRelRB T).symm x := by rfl
@[simp, grind =] theorem ofRelRB_zero : ofRelRB T (0 : V) = 0 := by rfl
@[simp, grind =] theorem ofRelRB_add (u v : V) :
    ofRelRB T (u + v) = ofRelRB T u + ofRelRB T v := by rfl
@[simp, grind =] theorem ofRelRB_neg (u : V) : ofRelRB T (-u) = -ofRelRB T u := by rfl
@[simp, grind =] theorem ofRelRB_sub (u v : V) :
    ofRelRB T (u - v) = ofRelRB T u - ofRelRB T v := by rfl
@[simp, grind =] theorem ofRelRB_smul (r : R) (u : V) :
    ofRelRB T (r • u) = r • ofRelRB T u := by rfl

variable (T) in
/-- Canonical `R`-linear equivalence `V ≃ₗ[R] RelRBPreLie T`. -/
def ofRelRBLinearEquiv : V ≃ₗ[R] RelRBPreLie T where
  toEquiv := ofRelRB T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ofRelRBLinearEquiv_apply (u : V) : ofRelRBLinearEquiv T u = ofRelRB T u := by rfl
theorem ofRelRBLinearEquiv_symm_apply (x : RelRBPreLie T) :
    (ofRelRBLinearEquiv T).symm x = (ofRelRB T).symm x := by rfl

variable [LieRingModule g V]
/-- Pre-Lie multiplication `x * y = ⁅T x, y⁆` on `RelRBPreLie T`. -/
instance instMul : Mul (RelRBPreLie T) where
  mul x y := ofRelRB T ⁅T ((ofRelRB T).symm x), (ofRelRB T).symm y⁆
@[simp, grind =] theorem symm_mul (x y : RelRBPreLie T) :
    (ofRelRB T).symm (x * y) = ⁅T ((ofRelRB T).symm x), (ofRelRB T).symm y⁆ := by rfl
/-- Evaluation of the pre-Lie product `u * v = ⁅T u, v⁆` in `RelRBPreLie T`. -/
theorem ofRelRB_mul (u v : V) : ofRelRB T u * ofRelRB T v = ofRelRB T ⁅T u, v⁆ := by rfl

/-- Distributive non-unital non-associative ring structure on `RelRBPreLie T`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (RelRBPreLie T) where
  left_distrib x y z := (ofRelRB T).symm.injective <| by simp [lie_add]
  right_distrib x y z := (ofRelRB T).symm.injective <| by simp [map_add, add_lie]
  zero_mul x := (ofRelRB T).symm.injective <| by simp
  mul_zero x := (ofRelRB T).symm.injective <| by simp

variable [LieModule R g V]
/-- Every relative Rota--Baxter operator `T : V →ₗ[R] g` equips `RelRBPreLie T` with a
`LeftPreLieRing` structure via `x * y = ⁅T x, y⁆`. -/
instance instLeftPreLieRing [hT : IsRelRotaBaxterOp T] : LeftPreLieRing (RelRBPreLie T) where
  __ := (inferInstance : NonUnitalNonAssocRing (RelRBPreLie T))
  assoc_symm' x y z := (ofRelRB T).symm.injective <| by
    let u := (ofRelRB T).symm x; let v := (ofRelRB T).symm y; let w := (ofRelRB T).symm z
    change ⁅T ⁅T u, v⁆, w⁆ - ⁅T u, ⁅T v, w⁆⁆ = ⁅T ⁅T v, u⁆, w⁆ - ⁅T v, ⁅T u, w⁆⁆
    rw [← sub_eq_zero]
    have hjac := leibniz_lie (T u) (T v) w
    have hrb := hT.map_lie_relRB u v
    calc
      (⁅T ⁅T u, v⁆, w⁆ - ⁅T u, ⁅T v, w⁆⁆) - (⁅T ⁅T v, u⁆, w⁆ - ⁅T v, ⁅T u, w⁆⁆)
          = ⁅T (⁅T u, v⁆ - ⁅T v, u⁆), w⁆ - (⁅T u, ⁅T v, w⁆⁆ - ⁅T v, ⁅T u, w⁆⁆) := by
            rw [map_sub, sub_lie]; abel
      _ = ⁅⁅T u, T v⁆, w⁆ - ⁅⁅T u, T v⁆, w⁆ := by rw [← hrb, hjac, add_sub_cancel_right]
      _ = 0 := sub_self _

/-- Every relative Rota--Baxter operator `T : V →ₗ[R] g` equips `RelRBPreLie T` with a
`LeftPreLieAlgebra R` structure. -/
instance instLeftPreLieAlgebra [IsRelRotaBaxterOp T] :
    LeftPreLieAlgebra R (RelRBPreLie T) where
  smul_assoc r x y := (ofRelRB T).symm.injective <| by simp [map_smul, smul_lie]
  smul_comm r x y := (ofRelRB T).symm.injective <| by simp [lie_smul]

section LieBracket
attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

/-- Sub-adjacent Lie bracket formula on `RelRBPreLie T`:
`(ofRelRB T).symm ⁅x, y⁆ = ⁅T ((ofRelRB T).symm x), (ofRelRB T).symm y⁆ -`
`⁅T ((ofRelRB T).symm y), (ofRelRB T).symm x⁆`. -/
@[simp, grind =] theorem symm_lie [IsRelRotaBaxterOp T] (x y : RelRBPreLie T) :
    (ofRelRB T).symm ⁅x, y⁆ =
      ⁅T ((ofRelRB T).symm x), (ofRelRB T).symm y⁆ -
        ⁅T ((ofRelRB T).symm y), (ofRelRB T).symm x⁆ := by
  rfl

/-- Sub-adjacent Lie bracket on embedded elements `ofRelRB T u` and `ofRelRB T v`. -/
theorem ofRelRB_lie [IsRelRotaBaxterOp T] (u v : V) :
    ⁅ofRelRB T u, ofRelRB T v⁆ = ofRelRB T (⁅T u, v⁆ - ⁅T v, u⁆) := by
  rfl
end LieBracket
end Ring
end RelRBPreLie

section PreLieRep
attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra
attribute [local instance 200] LieRing.ofAssociativeRing

section Actions
variable {R g V : Type*} (W : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [LieRingModule g W] [LieModule R g W] (T : V →ₗ[R] g)

/-- Left pre-Lie action `theta(u)(ξ) = ⁅T u, ξ⁆` on `W` induced by a representation of
`T : V →ₗ[R] g` on `W →^tau h`. -/
def relRBPreLieTheta : RelRBPreLie T →ₗ[R] Module.End R W where
  toFun u :=
    { toFun := fun ξ ↦ ⁅T ((RelRBPreLie.ofRelRB T).symm u), ξ⁆
      map_add' := fun _ _ ↦ lie_add _ _ _
      map_smul' := fun _ _ ↦ lie_smul _ _ _ }
  map_add' u v := by ext ξ; simp [add_lie]
  map_smul' r u := by ext ξ; simp [smul_lie]

/-- Definitional formula for `relRBPreLieTheta`. -/
theorem relRBPreLieTheta_def (u : RelRBPreLie T) :
    ⇑(relRBPreLieTheta W T u) = fun ξ ↦ ⁅T ((RelRBPreLie.ofRelRB T).symm u), ξ⁆ := by rfl

/-- Evaluation formula `relRBPreLieTheta W T u ξ = ⁅T ((ofRelRB T).symm u), ξ⁆`. -/
@[simp, grind =] theorem relRBPreLieTheta_apply (u : RelRBPreLie T) (ξ : W) :
    relRBPreLieTheta W T u ξ = ⁅T ((RelRBPreLie.ofRelRB T).symm u), ξ⁆ := by rfl
end Actions

section VarthetaAction
variable {R g h V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup h] [Module R h] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)

/-- Right pre-Lie action `vartheta(u)(ξ) = -mu u (tau ξ)` on `W` induced by a representation
of `T : V →ₗ[R] g` on `W →^tau h`. -/
def relRBPreLieVartheta : RelRBPreLie T →ₗ[R] Module.End R W where
  toFun u :=
    { toFun := fun ξ ↦ -mu ((RelRBPreLie.ofRelRB T).symm u) (tau ξ)
      map_add' := fun _ _ ↦ by simp only [map_add]; abel
      map_smul' := fun _ _ ↦ by simp [map_smul, smul_neg] }
  map_add' u v := by
    ext ξ
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, RelRBPreLie.symm_add,
      map_add]; abel
  map_smul' r u := by ext ξ; simp [smul_neg]

/-- Definitional formula for `relRBPreLieVartheta`. -/
theorem relRBPreLieVartheta_def (u : RelRBPreLie T) :
    ⇑(relRBPreLieVartheta T tau mu u) =
      fun ξ ↦ -mu ((RelRBPreLie.ofRelRB T).symm u) (tau ξ) := by rfl

/-- Evaluation formula `relRBPreLieVartheta T tau mu u ξ = -mu ((ofRelRB T).symm u) (tau ξ)`. -/
@[simp, grind =] theorem relRBPreLieVartheta_apply (u : RelRBPreLie T) (ξ : W) :
    relRBPreLieVartheta T tau mu u ξ = -mu ((RelRBPreLie.ofRelRB T).symm u) (tau ξ) := by rfl
end VarthetaAction

/-- Any representation `(T, tau, mu)` of a relative Rota--Baxter operator `T` induces a left
pre-Lie bimodule `(relRBPreLieTheta W T, relRBPreLieVartheta T tau mu)` on `W` over
`RelRBPreLie T`. -/
theorem isLeftPreLieModule_relRBPreLie {R g h V W : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [hT : IsRelRotaBaxterOp T] [hrep : IsRelRotaBaxterRep T tau mu] :
    LeftPreLieAlgebra.IsLeftPreLieModule
      (relRBPreLieTheta W T) (relRBPreLieVartheta T tau mu) where
  map_lie_theta x y := by
    ext ξ
    have hxy : ⁅x, y⁆ = x * y - y * x := Ring.lie_def x y
    have hrb := hT.map_lie_relRB
      ((RelRBPreLie.ofRelRB T).symm x) ((RelRBPreLie.ofRelRB T).symm y)
    have hjac := leibniz_lie
      (T ((RelRBPreLie.ofRelRB T).symm x)) (T ((RelRBPreLie.ofRelRB T).symm y)) ξ
    rw [hxy, relRBPreLieTheta_apply, RelRBPreLie.symm_sub, RelRBPreLie.symm_mul,
      RelRBPreLie.symm_mul, ← hrb]
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      relRBPreLieTheta_apply]
    rw [hjac]; abel
  compat x y := by
    ext ξ
    have hmu := hrep.map_lie_mu
      (T ((RelRBPreLie.ofRelRB T).symm x)) ((RelRBPreLie.ofRelRB T).symm y) (tau ξ)
    have htau := hrep.map_lie_tau ((RelRBPreLie.ofRelRB T).symm x) ξ
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.comp_apply, relRBPreLieTheta_apply, relRBPreLieVartheta_apply,
      RelRBPreLie.symm_mul, map_neg]
    rw [hmu, htau, map_add]; abel

/-- Typeclass instance for the induced left pre-Lie bimodule `isLeftPreLieModule_relRBPreLie`. -/
instance instIsLeftPreLieModuleRelRBPreLie {R g h V W : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    LeftPreLieAlgebra.IsLeftPreLieModule
      (relRBPreLieTheta W T) (relRBPreLieVartheta T tau mu) :=
  isLeftPreLieModule_relRBPreLie T tau mu
end PreLieRep
end PreLie
end Papers.arxiv_2108_08294
