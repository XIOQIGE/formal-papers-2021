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

public import Papers.arxiv_2108_08294.Cohomology
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Module.Projective

/-!
# Abelian Extensions and 2-Cocycles of Relative Rota--Baxter Lie Algebras

This module formalizes the first part of Section 4 (`arXiv:2108.08294`) over an arbitrary
commutative ring `R` under standard Lean axioms: extensions and abelian extensions
(`RelRBExtension`, `IsAbelian`), sections (`RelRBSection`), the section-independent induced
representation (`indRhoH`, `indRhoW`, `indMu`, `InducesRep`), the section 2-cocycle (`twoCochain`)
and its cohomology class, and extension isomorphisms (`RelRBExtEquiv`). The converse cocycle
construction and `ℋ^2` classification bijection are in `AbelianExtensionClass`.

## Main declarations

* `Papers.arxiv_2108_08294.RelRBExtension`,
  `Papers.arxiv_2108_08294.RelRBExtension.IsAbelian`,
  `Papers.arxiv_2108_08294.RelRBSection`,
  `Papers.arxiv_2108_08294.RelRBSection.nonempty`,
  `Papers.arxiv_2108_08294.RelRBSection.exists_section`: extensions, abelian extensions,
  and linear sections over projective modules.
* `Papers.arxiv_2108_08294.RelRBSection.indRhoH`,
  `Papers.arxiv_2108_08294.RelRBSection.indRhoW`,
  `Papers.arxiv_2108_08294.RelRBSection.indMu`,
  `Papers.arxiv_2108_08294.RelRBSection.isRelRotaBaxterRep_induced`,
  `Papers.arxiv_2108_08294.RelRBSection.indRhoH_eq`,
  `Papers.arxiv_2108_08294.RelRBSection.indRhoW_eq`,
  `Papers.arxiv_2108_08294.RelRBSection.indMu_eq`,
  `Papers.arxiv_2108_08294.RelRBExtension.InducesRep`: induced representation and section
  independence.
* `Papers.arxiv_2108_08294.RelRBSection.twoCochain`,
  `Papers.arxiv_2108_08294.RelRBSection.twoCochain_mem_ker_dRelRB`,
  `Papers.arxiv_2108_08294.RelRBSection.twoCochain_sub_eq_dRelRB`,
  `Papers.arxiv_2108_08294.RelRBExtEquiv`: section 2-cocycle, cohomology class independence,
  and isomorphisms of extensions.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 4, ``,
lines 901--1089):
* Definition 4.1 (lines 905--916): `RelRBExtension`, `RelRBExtension.IsAbelian`.
* Definition 4.2 (lines 917--922): `RelRBSection`, `RelRBSection.nonempty`,
  `RelRBSection.exists_section`.
* Proposition 4.3 (``, lines 923--999): `indRhoH`, `indRhoW`, `indMu`,
  `isRelRotaBaxterRep_induced`, `indRhoH_eq`, `indRhoW_eq`, `indMu_eq`, `InducesRep`.
* Theorem 4.4 (``, lines 1000--1078): `twoCochain`,
  `twoCochain_mem_ker_dRelRB`, `twoCochain_sub_eq_dRelRB`.
* Definition 4.5 (lines 1081--1089): `RelRBExtEquiv`.

## Formalization Notes

None. (On line 1071 of `main.tex`, the intermediate display omits `ρ_h(x) N(y) - ρ_h(y) N(x)`
before writing `= d_CE N(x, y)`, matching `RelRBSection.twoCochain_sub_eq_dRelRB`.)
-/

public section

namespace Papers.arxiv_2108_08294

open LieAlgebra

/-! ### 1. Extensions, Abelian Extensions, and Sections -/

section Extensions

universe u v₁ v₂ v₃ v₄ w₁ w₂

/-- An **extension** of `(g, V, T)` by `(h, W, tau)` is a short exact sequence of relative
Rota--Baxter Lie algebra homomorphisms `(h, W, tau) → (gHat, VHat, THat) → (g, V, T)`. -/
structure RelRBExtension {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
    [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [LieRing h] [LieAlgebra R h]
    [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) :
    Type (max u v₁ v₂ v₃ v₄ (w₁ + 1) (w₂ + 1)) where
  /-- Extended Lie algebra `ĝ`. -/
  gHat : Type w₁
  /-- Extended Lie module `V̂`. -/
  VHat : Type w₂
  /-- Lie ring structure on `gHat`. -/
  [instLieRing : LieRing gHat]
  /-- Lie algebra structure on `gHat`. -/
  [instLieAlgebra : LieAlgebra R gHat]
  /-- Additive group structure on `VHat`. -/
  [instAddCommGroup : AddCommGroup VHat]
  /-- `R`-module structure on `VHat`. -/
  [instModule : Module R VHat]
  /-- Lie ring module action of `gHat` on `VHat`. -/
  [instLieRingModule : LieRingModule gHat VHat]
  /-- Lie module action of `gHat` on `VHat`. -/
  [instLieModule : LieModule R gHat VHat]
  /-- Extended relative Rota--Baxter operator `T̂ : VHat →ₗ[R] gHat`. -/
  THat : VHat →ₗ[R] gHat
  /-- Relative Rota--Baxter property of `THat`. -/
  [instRelRBOp : IsRelRotaBaxterOp THat]
  /-- Inclusion morphism `(𝔦, i) : (h, W, tau) → (gHat, VHat, THat)`. -/
  inclHom : RelRBHom tau THat
  /-- Projection morphism `(𝔭, p) : (gHat, VHat, THat) → (g, V, T)`. -/
  projHom : RelRBHom THat T
  /-- Exactness of the Lie algebra row `0 → h → gHat → g → 0`. -/
  gExt : LieAlgebra.IsExtension inclHom.toLieHom projHom.toLieHom
  /-- Injectivity of the module inclusion `i : W →ₗ[R] VHat`. -/
  vIncl_ker : LinearMap.ker inclHom.toLinearMap = ⊥
  /-- Surjectivity of the module projection `p : VHat →ₗ[R] V`. -/
  vProj_range : LinearMap.range projHom.toLinearMap = ⊤
  /-- Exactness at `VHat` of the module row `0 → W → VHat → V → 0`. -/
  vExact : LinearMap.range inclHom.toLinearMap = LinearMap.ker projHom.toLinearMap

namespace RelRBExtension

variable {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h] [AddCommGroup W] [Module R W]
  [LieRingModule h W] [LieModule R h W] {T : V →ₗ[R] g} {tau : W →ₗ[R] h}

/-- Lie ring instance on the extended Lie algebra `E.gHat`. -/
instance (E : RelRBExtension T tau) : LieRing E.gHat := E.instLieRing
/-- Lie algebra instance on `E.gHat`. -/
instance (E : RelRBExtension T tau) : LieAlgebra R E.gHat := E.instLieAlgebra
/-- Additive group instance on the extended module `E.VHat`. -/
instance (E : RelRBExtension T tau) : AddCommGroup E.VHat := E.instAddCommGroup
/-- `R`-module instance on `E.VHat`. -/
instance (E : RelRBExtension T tau) : Module R E.VHat := E.instModule
/-- Lie ring module instance of `E.gHat` on `E.VHat`. -/
instance (E : RelRBExtension T tau) : LieRingModule E.gHat E.VHat := E.instLieRingModule
/-- Lie module instance of `E.gHat` on `E.VHat`. -/
instance (E : RelRBExtension T tau) : LieModule R E.gHat E.VHat := E.instLieModule
/-- Relative Rota--Baxter operator instance on `E.THat`. -/
instance (E : RelRBExtension T tau) : IsRelRotaBaxterOp E.THat := E.instRelRBOp

/-- Underlying Lie algebra inclusion `𝔦 : h →ₗ⁅R⁆ E.gHat`. -/
abbrev gIncl (E : RelRBExtension T tau) : h →ₗ⁅R⁆ E.gHat := E.inclHom.toLieHom
/-- Underlying Lie algebra projection `𝔭 : E.gHat →ₗ⁅R⁆ g`. -/
abbrev gProj (E : RelRBExtension T tau) : E.gHat →ₗ⁅R⁆ g := E.projHom.toLieHom
/-- Underlying `R`-linear inclusion `i : W →ₗ[R] E.VHat`. -/
abbrev vIncl (E : RelRBExtension T tau) : W →ₗ[R] E.VHat := E.inclHom.toLinearMap
/-- Underlying `R`-linear projection `p : E.VHat →ₗ[R] V`. -/
abbrev vProj (E : RelRBExtension T tau) : E.VHat →ₗ[R] V := E.projHom.toLinearMap

/-- Lie algebra extension instance on `0 → h → E.gHat → g → 0`. -/
instance (E : RelRBExtension T tau) : LieAlgebra.IsExtension E.gIncl E.gProj := E.gExt

/-- An extension of `(g, V, T)` by `(h, W, tau)` is **abelian** if `h` is an abelian Lie algebra
and `W` carries the trivial `h`-module action. -/
def IsAbelian (_E : RelRBExtension T tau) : Prop := IsLieAbelian h ∧ LieModule.IsTrivial h W

/-- Definitional characterization of `RelRBExtension.IsAbelian`. -/
theorem isAbelian_def (E : RelRBExtension T tau) :
    E.IsAbelian ↔ IsLieAbelian h ∧ LieModule.IsTrivial h W := Iff.rfl

/-- Simplification lemma for `RelRBExtension.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff (E : RelRBExtension T tau) :
    E.IsAbelian ↔ IsLieAbelian h ∧ LieModule.IsTrivial h W := Iff.rfl

/-- On an abelian Lie algebra `h` acting trivially on `W`, any `tau : W →ₗ[R] h` is a relative
Rota--Baxter operator. -/
theorem isRelRotaBaxterOp_of_abelian (tau : W →ₗ[R] h) [IsLieAbelian h]
    [LieModule.IsTrivial h W] : IsRelRotaBaxterOp tau where
  map_lie_relRB u v := by
    rw [trivial_lie_zero h h (tau u) (tau v), trivial_lie_zero h W (tau u) v,
      trivial_lie_zero h W (tau v) u, sub_self, map_zero]

/-- Injectivity of `E.gIncl : h →ₗ⁅R⁆ E.gHat`. -/
theorem gIncl_injective (E : RelRBExtension T tau) : Function.Injective E.gIncl :=
  (LieHom.ker_eq_bot E.gIncl).mp E.gExt.ker_eq_bot

/-- Surjectivity of `E.gProj : E.gHat →ₗ⁅R⁆ g`. -/
theorem gProj_surjective (E : RelRBExtension T tau) : Function.Surjective E.gProj :=
  (LieHom.range_eq_top E.gProj).mp E.gExt.range_eq_top

/-- Range of `E.gProj.toLinearMap` equals `⊤`. -/
theorem gProj_range_eq_top (E : RelRBExtension T tau) :
    LinearMap.range E.gProj.toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr E.gProj_surjective

/-- Injectivity of `E.vIncl : W →ₗ[R] E.VHat`. -/
theorem vIncl_injective (E : RelRBExtension T tau) : Function.Injective E.vIncl :=
  LinearMap.ker_eq_bot.mp E.vIncl_ker

/-- Surjectivity of `E.vProj : E.VHat →ₗ[R] V`. -/
theorem vProj_surjective (E : RelRBExtension T tau) : Function.Surjective E.vProj :=
  LinearMap.range_eq_top.mp E.vProj_range

/-- Vanishing of `E.gProj (E.gIncl α) = 0`. -/
@[simp, grind =]
theorem gProj_gIncl (E : RelRBExtension T tau) (α : h) : E.gProj (E.gIncl α) = 0 :=
  E.gExt.extension.proj_incl α

/-- Vanishing of `E.vProj (E.vIncl ξ) = 0`. -/
@[simp, grind =]
theorem vProj_vIncl (E : RelRBExtension T tau) (ξ : W) : E.vProj (E.vIncl ξ) = 0 :=
  LinearMap.mem_ker.mp (E.vExact ▸ LinearMap.mem_range_self E.vIncl ξ)

/-- Linear exactness `range E.gIncl = ker E.gProj`. -/
theorem gExact_linear (E : RelRBExtension T tau) :
    LinearMap.range E.gIncl.toLinearMap = LinearMap.ker E.gProj.toLinearMap := by
  ext z; exact SetLike.ext_iff.mp E.gExt.exact z

/-- Linear isomorphism `h ≃ₗ[R] ker E.gProj.toLinearMap` induced by `E.gIncl`. -/
noncomputable def gKerEquiv (E : RelRBExtension T tau) :
    h ≃ₗ[R] LinearMap.ker E.gProj.toLinearMap :=
  (LinearEquiv.ofInjective E.gIncl.toLinearMap E.gIncl_injective).trans
    (LinearEquiv.ofEq _ _ E.gExact_linear)

/-- Linear isomorphism `W ≃ₗ[R] ker E.vProj` induced by `E.vIncl`. -/
noncomputable def vKerEquiv (E : RelRBExtension T tau) : W ≃ₗ[R] LinearMap.ker E.vProj :=
  (LinearEquiv.ofInjective E.vIncl E.vIncl_injective).trans (LinearEquiv.ofEq _ _ E.vExact)

/-- Evaluation of `E.gKerEquiv α` in `E.gHat`. -/
@[simp, grind =]
theorem coe_gKerEquiv (E : RelRBExtension T tau) (α : h) :
    (E.gKerEquiv α : E.gHat) = E.gIncl α := by simp [gKerEquiv]

/-- Evaluation of `E.vKerEquiv ξ` in `E.VHat`. -/
@[simp, grind =]
theorem coe_vKerEquiv (E : RelRBExtension T tau) (ξ : W) :
    (E.vKerEquiv ξ : E.VHat) = E.vIncl ξ := by simp [vKerEquiv]

/-- Unique lift in `h` of an element `z : E.gHat` in `ker E.gProj`. -/
noncomputable def liftH (E : RelRBExtension T tau) (z : E.gHat) (hz : E.gProj z = 0) : h :=
  E.gKerEquiv.symm ⟨z, hz⟩

/-- Inversion property `E.gIncl (E.liftH z hz) = z`. -/
@[simp, grind =]
theorem gIncl_liftH (E : RelRBExtension T tau) (z : E.gHat) (hz : E.gProj z = 0) :
    E.gIncl (E.liftH z hz) = z := by
  rw [liftH, ← coe_gKerEquiv, E.gKerEquiv.apply_symm_apply]

/-- Unique lift in `W` of an element `m : E.VHat` in `ker E.vProj`. -/
noncomputable def liftW (E : RelRBExtension T tau) (m : E.VHat) (hm : E.vProj m = 0) : W :=
  E.vKerEquiv.symm ⟨m, hm⟩

/-- Inversion property `E.vIncl (E.liftW m hm) = m`. -/
@[simp, grind =]
theorem vIncl_liftW (E : RelRBExtension T tau) (m : E.VHat) (hm : E.vProj m = 0) :
    E.vIncl (E.liftW m hm) = m := by
  rw [liftW, ← coe_vKerEquiv, E.vKerEquiv.apply_symm_apply]

end RelRBExtension

/-- A **section** of an extension `E : RelRBExtension T tau` consists of `R`-linear maps
`sg : g →ₗ[R] E.gHat` and `sV : V →ₗ[R] E.VHat` satisfying `E.gProj ∘ sg = id` and
`E.vProj ∘ sV = id`. -/
@[ext]
structure RelRBSection {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
    [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [LieRing h] [LieAlgebra R h]
    [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} (E : RelRBExtension T tau) where
  /-- Section `sg : g →ₗ[R] E.gHat` of `E.gProj`. -/
  sg : g →ₗ[R] E.gHat
  /-- Section `sV : V →ₗ[R] E.VHat` of `E.vProj`. -/
  sV : V →ₗ[R] E.VHat
  /-- Splitting property `E.gProj ∘ₗ sg = id`. -/
  gProj_comp_sg : E.gProj.toLinearMap ∘ₗ sg = LinearMap.id
  /-- Splitting property `E.vProj ∘ₗ sV = id`. -/
  vProj_comp_sV : E.vProj ∘ₗ sV = LinearMap.id

namespace RelRBSection

variable {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h]
  [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h}

/-- Pointwise section identity `E.gProj (s.sg x) = x`. -/
@[simp, grind =]
theorem gProj_sg (E : RelRBExtension T tau) (s : RelRBSection E) (x : g) :
    E.gProj (s.sg x) = x := LinearMap.congr_fun s.gProj_comp_sg x

/-- Pointwise section identity `E.vProj (s.sV u) = u`. -/
@[simp, grind =]
theorem vProj_sV (E : RelRBExtension T tau) (s : RelRBSection E) (u : V) :
    E.vProj (s.sV u) = u := LinearMap.congr_fun s.vProj_comp_sV u

/-- Any extension over projective `R`-modules `g` and `V` admits a linear section. -/
theorem nonempty [Module.Projective R g] [Module.Projective R V] (E : RelRBExtension T tau) :
    Nonempty (RelRBSection E) := by
  obtain ⟨sg, hsg⟩ :=
    LinearMap.exists_rightInverse_of_surjective E.gProj.toLinearMap E.gProj_range_eq_top
  obtain ⟨sV, hsV⟩ := LinearMap.exists_rightInverse_of_surjective E.vProj E.vProj_range
  exact ⟨⟨sg, sV, hsg, hsV⟩⟩

/-- Existence of a section `(sg, sV)` when `g` and `V` are projective `R`-modules. -/
theorem exists_section [Module.Projective R g] [Module.Projective R V]
    (E : RelRBExtension T tau) :
    ∃ s : RelRBSection E,
      E.gProj.toLinearMap ∘ₗ s.sg = LinearMap.id ∧ E.vProj ∘ₗ s.sV = LinearMap.id := by
  obtain ⟨s⟩ := nonempty E; exact ⟨s, s.gProj_comp_sg, s.vProj_comp_sV⟩

end RelRBSection

end Extensions


/-! ### 2. Induced Representation of an Abelian Extension and Independence of Section -/

section InducedRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v₁ v₂ v₃ v₄ w₁ w₂

/-- Type synonym equipping an `R`-module `M` with the `g`-Lie module structure given by a Lie
algebra representation `ρ : g →ₗ⁅R⁆ Module.End R M`. -/
@[ext]
structure InducedLieMod {R : Type u} {g : Type v₁} {M : Type v₂}
    [CommRing R] [LieRing g] [LieAlgebra R g] [AddCommGroup M] [Module R M]
    (_ρ : g →ₗ⁅R⁆ Module.End R M) : Type v₂ where
  /-- Underlying element of `M`. -/
  val : M

namespace InducedLieMod

section InducedLieModAPI

variable {R : Type u} {g : Type v₁} {M : Type v₂}
  [CommRing R] [LieRing g] [LieAlgebra R g] [AddCommGroup M] [Module R M]
  {ρ : g →ₗ⁅R⁆ Module.End R M}

/-- Raw equivalence between `InducedLieMod ρ` and `M`. -/
@[expose] def toCarrier : InducedLieMod ρ ≃ M where
  toFun x := x.val; invFun m := ⟨m⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Additive group instance on `InducedLieMod ρ`. -/
instance instAddCommGroup : AddCommGroup (InducedLieMod ρ) := toCarrier.addCommGroup
/-- `R`-module instance on `InducedLieMod ρ`. -/
instance instModule : Module R (InducedLieMod ρ) :=
  { toCarrier with map_add' _ _ := rfl : InducedLieMod ρ ≃+ M }.module R

/-- Underlying value of `0 : InducedLieMod ρ`. -/
@[simp, grind =] theorem zero_val : (0 : InducedLieMod ρ).val = 0 := by rfl
/-- Underlying value of `x + y : InducedLieMod ρ`. -/
@[simp, grind =] theorem add_val (x y : InducedLieMod ρ) : (x + y).val = x.val + y.val := by rfl
/-- Underlying value of `x - y : InducedLieMod ρ`. -/
@[simp, grind =] theorem sub_val (x y : InducedLieMod ρ) : (x - y).val = x.val - y.val := by rfl
/-- Underlying value of `-x : InducedLieMod ρ`. -/
@[simp, grind =] theorem neg_val (x : InducedLieMod ρ) : (-x).val = -x.val := by rfl
/-- Underlying value of `r • x : InducedLieMod ρ`. -/
@[simp, grind =] theorem smul_val (r : R) (x : InducedLieMod ρ) :
    (r • x).val = r • x.val := by rfl

/-- Bracket `⁅x, m⁆` on `InducedLieMod ρ` induced by `ρ`. -/
instance instBracket : Bracket g (InducedLieMod ρ) where bracket x m := ⟨ρ x m.val⟩

/-- Underlying value of `⁅x, m⁆` in `InducedLieMod ρ`. -/
@[simp, grind =] theorem lie_val (x : g) (m : InducedLieMod ρ) :
    ⁅x, m⁆.val = ρ x m.val := by rfl

/-- `LieRingModule` instance on `InducedLieMod ρ`. -/
instance instLieRingModule : LieRingModule g (InducedLieMod ρ) where
  add_lie x y m := by ext; simp
  lie_add x m n := by ext; simp
  leibniz_lie x y m := by
    ext; simp only [lie_val, add_val, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp]; abel

/-- `LieModule` instance on `InducedLieMod ρ`. -/
instance instLieModule : LieModule R g (InducedLieMod ρ) where
  smul_lie r x m := by ext; simp
  lie_smul r x m := by ext; simp

variable (ρ) in
/-- Canonical `R`-linear equivalence `M ≃ₗ[R] InducedLieMod ρ`. -/
def ofLinearEquiv : M ≃ₗ[R] InducedLieMod ρ where
  toFun m := ⟨m⟩; invFun x := x.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Value of `ofLinearEquiv ρ m`. -/
@[simp, grind =] theorem ofLinearEquiv_val (m : M) : (ofLinearEquiv ρ m).val = m := by rfl
/-- Value of `(ofLinearEquiv ρ).symm x`. -/
@[simp, grind =] theorem ofLinearEquiv_symm_apply (x : InducedLieMod ρ) :
    (ofLinearEquiv ρ).symm x = x.val := by rfl

end InducedLieModAPI

end InducedLieMod

namespace RelRBSection

variable {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h]
  [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {E : RelRBExtension T tau}

private lemma lie_ker_gIncl_eq_zero [IsLieAbelian h] {z : E.gHat} (hz : E.gProj z = 0) (α : h) :
    ⁅z, E.gIncl α⁆ = 0 := by
  rw [← E.gIncl_liftH z hz, ← LieHom.map_lie, trivial_lie_zero h h, map_zero]

private lemma lie_ker_vIncl_eq_zero [LieModule.IsTrivial h W] {z : E.gHat} (hz : E.gProj z = 0)
    (ξ : W) : ⁅z, E.vIncl ξ⁆ = 0 := by
  rw [← E.gIncl_liftH z hz, ← E.inclHom.map_lie, trivial_lie_zero h W, map_zero]

private lemma lie_gIncl_ker_eq_zero [LieModule.IsTrivial h W] (α : h) {m : E.VHat}
    (hm : E.vProj m = 0) : ⁅E.gIncl α, m⁆ = 0 := by
  rw [← E.vIncl_liftW m hm, ← E.inclHom.map_lie, trivial_lie_zero h W, map_zero]

private lemma gProj_lie_sg_sub_sg (s : RelRBSection E) (x y : g) :
    E.gProj (⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆) = 0 := by
  rw [map_sub, LieHom.map_lie, s.gProj_sg, s.gProj_sg, s.gProj_sg, sub_self]

private lemma vProj_lie_sg_sV_sub (s : RelRBSection E) (x : g) (u : V) :
    E.vProj (⁅s.sg x, s.sV u⁆ - s.sV ⁅x, u⁆) = 0 := by
  rw [map_sub, E.projHom.map_lie, s.gProj_sg, s.vProj_sV, s.vProj_sV, sub_self]

private lemma gProj_THat_sV_sub (s : RelRBSection E) (u : V) :
    E.gProj (E.THat (s.sV u) - s.sg (T u)) = 0 := by
  rw [map_sub]
  change E.projHom.toLieHom (E.THat (s.sV u)) - E.gProj (s.sg (T u)) = 0
  rw [← E.projHom.map_apply (s.sV u), s.vProj_sV, s.gProj_sg, sub_self]

private noncomputable def indRhoHLinear (s : RelRBSection E) : g →ₗ[R] Module.End R h :=
  LinearMap.mk₂ R
    (fun x α ↦ E.liftH ⁅s.sg x, E.gIncl α⁆ (by rw [LieHom.map_lie, E.gProj_gIncl, lie_zero]))
    (fun _ _ _ ↦ E.gIncl_injective <| by simp [add_lie])
    (fun _ _ _ ↦ E.gIncl_injective <| by simp [smul_lie])
    (fun _ _ _ ↦ E.gIncl_injective <| by simp [lie_add])
    (fun _ _ _ ↦ E.gIncl_injective <| by simp [lie_smul])

/-- For an abelian extension, `ρ_h : g →ₗ⁅R⁆ Module.End R h` is a Lie algebra representation of
`g` on `h` defined by `E.gIncl (s.indRhoH x α) = ⁅s.sg x, E.gIncl α⁆`. -/
noncomputable def indRhoH [IsLieAbelian h] (s : RelRBSection E) : g →ₗ⁅R⁆ Module.End R h :=
  { s.indRhoHLinear with
    map_lie' {x y} := by
      ext α; apply E.gIncl_injective
      have hker : E.gProj (s.sg ⁅x, y⁆ - ⁅s.sg x, s.sg y⁆) = 0 := by
        rw [← neg_sub, map_neg, s.gProj_lie_sg_sub_sg, neg_zero]
      have hsub : ⁅s.sg ⁅x, y⁆, E.gIncl α⁆ = ⁅⁅s.sg x, s.sg y⁆, E.gIncl α⁆ :=
        sub_eq_zero.mp <| by rw [← sub_lie]; exact lie_ker_gIncl_eq_zero hker α
      change E.gIncl (s.indRhoHLinear ⁅x, y⁆ α) =
        E.gIncl ((s.indRhoHLinear x * s.indRhoHLinear y -
          s.indRhoHLinear y * s.indRhoHLinear x) α)
      simp only [indRhoHLinear, LinearMap.mk₂_apply, E.gIncl_liftH, hsub, LinearMap.sub_apply,
        mul_apply_eq_comp, map_sub, leibniz_lie (s.sg x) (s.sg y) (E.gIncl α),
        ← lie_skew (s.sg y) ⁅s.sg x, E.gIncl α⁆]; abel }

/-- Defining identity `E.gIncl (s.indRhoH x α) = ⁅s.sg x, E.gIncl α⁆`. -/
@[simp, grind =]
theorem gIncl_indRhoH [IsLieAbelian h] (s : RelRBSection E) (x : g) (α : h) :
    E.gIncl (s.indRhoH x α) = ⁅s.sg x, E.gIncl α⁆ := E.gIncl_liftH _ _

private noncomputable def indRhoWLinear (s : RelRBSection E) : g →ₗ[R] Module.End R W :=
  LinearMap.mk₂ R
    (fun x ξ ↦ E.liftW ⁅s.sg x, E.vIncl ξ⁆ (by rw [E.projHom.map_lie, E.vProj_vIncl, lie_zero]))
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [add_lie])
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [smul_lie])
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [lie_add])
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [lie_smul])

/-- When `W` is a trivial `h`-module, `ρ_W : g →ₗ⁅R⁆ Module.End R W` is a Lie algebra
representation of `g` on `W` defined by `E.vIncl (s.indRhoW x ξ) = ⁅s.sg x, E.vIncl ξ⁆`. -/
noncomputable def indRhoW [LieModule.IsTrivial h W] (s : RelRBSection E) :
    g →ₗ⁅R⁆ Module.End R W :=
  { s.indRhoWLinear with
    map_lie' {x y} := by
      ext ξ; apply E.vIncl_injective
      have hker : E.gProj (s.sg ⁅x, y⁆ - ⁅s.sg x, s.sg y⁆) = 0 := by
        rw [← neg_sub, map_neg, s.gProj_lie_sg_sub_sg, neg_zero]
      have hsub : ⁅s.sg ⁅x, y⁆, E.vIncl ξ⁆ = ⁅⁅s.sg x, s.sg y⁆, E.vIncl ξ⁆ :=
        sub_eq_zero.mp <| by rw [← sub_lie]; exact lie_ker_vIncl_eq_zero hker ξ
      change E.vIncl (s.indRhoWLinear ⁅x, y⁆ ξ) =
        E.vIncl ((s.indRhoWLinear x * s.indRhoWLinear y -
          s.indRhoWLinear y * s.indRhoWLinear x) ξ)
      simp only [indRhoWLinear, LinearMap.mk₂_apply, E.vIncl_liftW, hsub, LinearMap.sub_apply,
        mul_apply_eq_comp, map_sub, leibniz_lie (s.sg x) (s.sg y) (E.vIncl ξ)]; abel }

/-- Defining identity `E.vIncl (s.indRhoW x ξ) = ⁅s.sg x, E.vIncl ξ⁆`. -/
@[simp, grind =]
theorem vIncl_indRhoW [LieModule.IsTrivial h W] (s : RelRBSection E) (x : g) (ξ : W) :
    E.vIncl (s.indRhoW x ξ) = ⁅s.sg x, E.vIncl ξ⁆ := E.vIncl_liftW _ _

/-- Induced action map `μ : V →ₗ[R] h →ₗ[R] W` defined by
`E.vIncl (s.indMu u α) = -⁅E.gIncl α, s.sV u⁆`. -/
noncomputable def indMu (s : RelRBSection E) : V →ₗ[R] h →ₗ[R] W :=
  LinearMap.mk₂ R
    (fun u α ↦ E.liftW (-⁅E.gIncl α, s.sV u⁆)
      (by rw [map_neg, E.projHom.map_lie, E.gProj_gIncl, zero_lie, neg_zero]))
    (fun _ _ _ ↦ E.vIncl_injective <| by
      simp only [map_add, lie_add, RelRBExtension.vIncl_liftW]; abel)
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [lie_smul, smul_neg])
    (fun _ _ _ ↦ E.vIncl_injective <| by
      simp only [map_add, add_lie, RelRBExtension.vIncl_liftW]; abel)
    (fun _ _ _ ↦ E.vIncl_injective <| by simp [smul_lie, smul_neg])

/-- Defining identity `E.vIncl (s.indMu u α) = -⁅E.gIncl α, s.sV u⁆`. -/
@[simp, grind =]
theorem vIncl_indMu (s : RelRBSection E) (u : V) (α : h) :
    E.vIncl (s.indMu u α) = -⁅E.gIncl α, s.sV u⁆ := E.vIncl_liftW _ _

/-- Equivariance `μ(⁅x, u⁆) α = ρ_W(x)(μ(u) α) - μ(u)(ρ_h(x) α)`. -/
theorem indMu_lie [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E)
    (x : g) (u : V) (α : h) :
    s.indMu ⁅x, u⁆ α = s.indRhoW x (s.indMu u α) - s.indMu u (s.indRhoH x α) := by
  apply E.vIncl_injective
  have hker := lie_gIncl_ker_eq_zero α (s.vProj_lie_sg_sV_sub x u)
  have hsub : -⁅E.gIncl α, s.sV ⁅x, u⁆⁆ = -⁅E.gIncl α, ⁅s.sg x, s.sV u⁆⁆ := by
    rw [lie_sub] at hker; exact neg_inj.mpr (sub_eq_zero.mp hker).symm
  rw [vIncl_indMu, hsub, map_sub, vIncl_indRhoW, vIncl_indMu, vIncl_indMu, gIncl_indRhoH,
    lie_neg, leibniz_lie (s.sg x) (E.gIncl α) (s.sV u)]; abel

/-- Operator compatibility `ρ_h(T u)(tau ξ) = tau(ρ_W(T u) ξ) + tau(μ(u)(tau ξ))`. -/
theorem indRhoH_T_tau [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E)
    (u : V) (ξ : W) :
    s.indRhoH (T u) (tau ξ) = tau (s.indRhoW (T u) ξ) + tau (s.indMu u (tau ξ)) := by
  apply E.gIncl_injective
  have hker : E.gProj (s.sg (T u) - E.THat (s.sV u)) = 0 := by
    rw [← neg_sub, map_neg, s.gProj_THat_sV_sub, neg_zero]
  have h2 : ⁅s.sg (T u), E.gIncl (tau ξ)⁆ = ⁅E.THat (s.sV u), E.THat (E.vIncl ξ)⁆ := by
    rw [E.inclHom.map_apply]
    exact sub_eq_zero.mp <| by rw [← sub_lie]; exact lie_ker_gIncl_eq_zero hker _
  have h4 : ⁅E.THat (s.sV u), E.vIncl ξ⁆ = ⁅s.sg (T u), E.vIncl ξ⁆ :=
    sub_eq_zero.mp <| by rw [← sub_lie]; exact lie_ker_vIncl_eq_zero (s.gProj_THat_sV_sub u) ξ
  rw [gIncl_indRhoH, h2, IsRelRotaBaxterOp.map_lie_relRB (T := E.THat), map_add,
    ← E.inclHom.map_apply, ← E.inclHom.map_apply, vIncl_indRhoW, vIncl_indMu, map_sub, h4,
    E.inclHom.map_apply, map_neg, sub_eq_add_neg]

/-- Complex differential `tau` transported to
`InducedLieMod s.indRhoW →ₗ[R] InducedLieMod s.indRhoH`. -/
noncomputable def inducedTau [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E) :
    InducedLieMod s.indRhoW →ₗ[R] InducedLieMod s.indRhoH :=
  (InducedLieMod.ofLinearEquiv s.indRhoH).toLinearMap ∘ₗ tau ∘ₗ
    (InducedLieMod.ofLinearEquiv s.indRhoW).symm.toLinearMap

/-- Action map `s.indMu` transported to
`V →ₗ[R] InducedLieMod s.indRhoH →ₗ[R] InducedLieMod s.indRhoW`. -/
noncomputable def inducedMu [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E) :
    V →ₗ[R] InducedLieMod s.indRhoH →ₗ[R] InducedLieMod s.indRhoW where
  toFun u :=
    (InducedLieMod.ofLinearEquiv s.indRhoW).toLinearMap ∘ₗ s.indMu u ∘ₗ
      (InducedLieMod.ofLinearEquiv s.indRhoH).symm.toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Underlying value of `s.inducedTau ξ`. -/
@[simp, grind =]
theorem inducedTau_val [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E)
    (ξ : InducedLieMod s.indRhoW) : (s.inducedTau ξ).val = tau ξ.val := by simp [inducedTau]

/-- Underlying value of `s.inducedMu u α`. -/
@[simp, grind =]
theorem inducedMu_val [IsLieAbelian h] [LieModule.IsTrivial h W] (s : RelRBSection E)
    (u : V) (α : InducedLieMod s.indRhoH) : (s.inducedMu u α).val = s.indMu u α.val := by
  simp [inducedMu]

/-- The triple `(s.indRhoH, s.indRhoW, s.indMu)` induced by a section `s` of an abelian extension
forms a representation (`IsRelRotaBaxterRep`) of `(g, V, T)` on `W →^{tau} h`. -/
theorem isRelRotaBaxterRep_induced [IsLieAbelian h] [LieModule.IsTrivial h W]
    (s : RelRBSection E) : IsRelRotaBaxterRep T s.inducedTau s.inducedMu where
  map_lie_mu x u α := by ext; simp [s.indMu_lie x u α.val]
  map_lie_tau u ξ := by ext; simp [s.indRhoH_T_tau u ξ.val]

/-- Section-independence of `indRhoH`: any two sections induce the same `g`-action on `h`. -/
theorem indRhoH_eq [IsLieAbelian h] (s s' : RelRBSection E) : s.indRhoH = s'.indRhoH := by
  ext x α; apply E.gIncl_injective
  rw [gIncl_indRhoH, gIncl_indRhoH, ← sub_eq_zero, ← sub_lie]
  exact lie_ker_gIncl_eq_zero (by rw [map_sub, s.gProj_sg, s'.gProj_sg, sub_self]) α

/-- Section-independence of `indRhoW`: any two sections induce the same `g`-action on `W`. -/
theorem indRhoW_eq [LieModule.IsTrivial h W] (s s' : RelRBSection E) :
    s.indRhoW = s'.indRhoW := by
  ext x ξ; apply E.vIncl_injective
  rw [vIncl_indRhoW, vIncl_indRhoW, ← sub_eq_zero, ← sub_lie]
  exact lie_ker_vIncl_eq_zero (by rw [map_sub, s.gProj_sg, s'.gProj_sg, sub_self]) ξ

/-- Section-independence of `indMu`: any two sections induce the same bilinear map
`V →ₗ[R] h →ₗ[R] W`. -/
theorem indMu_eq [LieModule.IsTrivial h W] (s s' : RelRBSection E) : s.indMu = s'.indMu := by
  ext u α; apply E.vIncl_injective
  rw [vIncl_indMu, vIncl_indMu, ← sub_eq_zero, neg_sub_neg, ← lie_sub]
  exact lie_gIncl_ker_eq_zero α (by rw [map_sub, s'.vProj_sV, s.vProj_sV, sub_self])

end RelRBSection

namespace RelRBExtension

variable {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h] [LieRingModule g h] [LieModule R g h]
  [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
  [LieRingModule g W] [LieModule R g W] {T : V →ₗ[R] g} {tau : W →ₗ[R] h}

/-- Section-free predicate stating that an extension `E : RelRBExtension T tau` induces the fixed
representation `(⁅·, ·⁆_h, ⁅·, ·⁆_W, mu)` of `(g, V, T)` on `(h, W, tau)`. -/
structure InducesRep (E : RelRBExtension T tau) (mu : V →ₗ[R] h →ₗ[R] W) : Prop where
  /-- Compatibility on `h`: `⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆`. -/
  lie_gIncl (z : E.gHat) (α : h) : ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆
  /-- Compatibility on `W`: `⁅z, E.vIncl ξ⁆ = E.vIncl ⁅E.gProj z, ξ⁆`. -/
  lie_vIncl (z : E.gHat) (ξ : W) : ⁅z, E.vIncl ξ⁆ = E.vIncl ⁅E.gProj z, ξ⁆
  /-- Compatibility of `μ`: `⁅E.gIncl α, m⁆ = -E.vIncl (mu (E.vProj m) α)`. -/
  gIncl_lie (α : h) (m : E.VHat) : ⁅E.gIncl α, m⁆ = -E.vIncl (mu (E.vProj m) α)

omit [LieModule R g h] [LieModule R g W] in
/-- Definitional characterization of `RelRBExtension.InducesRep`. -/
theorem inducesRep_def (E : RelRBExtension T tau) (mu : V →ₗ[R] h →ₗ[R] W) :
    E.InducesRep mu ↔
      (∀ (z : E.gHat) (α : h), ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆) ∧
        (∀ (z : E.gHat) (ξ : W), ⁅z, E.vIncl ξ⁆ = E.vIncl ⁅E.gProj z, ξ⁆) ∧
        (∀ (α : h) (m : E.VHat), ⁅E.gIncl α, m⁆ = -E.vIncl (mu (E.vProj m) α)) :=
  ⟨fun h ↦ ⟨h.lie_gIncl, h.lie_vIncl, h.gIncl_lie⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

omit [LieModule R g h] [LieModule R g W] in
/-- Simplification lemma for `RelRBExtension.InducesRep`. -/
@[simp, grind =]
theorem inducesRep_iff (E : RelRBExtension T tau) {mu : V →ₗ[R] h →ₗ[R] W} :
    E.InducesRep mu ↔
      (∀ (z : E.gHat) (α : h), ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆) ∧
        (∀ (z : E.gHat) (ξ : W), ⁅z, E.vIncl ξ⁆ = E.vIncl ⁅E.gProj z, ξ⁆) ∧
        (∀ (α : h) (m : E.VHat), ⁅E.gIncl α, m⁆ = -E.vIncl (mu (E.vProj m) α)) :=
  inducesRep_def E mu

omit [LieModule R g h] [LieModule R g W] in
/-- For any section `s : RelRBSection E` of an abelian extension `E`, `E.InducesRep mu` holds if
and only if `(s.indRhoH, s.indRhoW, s.indMu)` agrees with `(⁅·, ·⁆_h, ⁅·, ·⁆_W, mu)`. -/
theorem inducesRep_iff_section [IsLieAbelian h] [LieModule.IsTrivial h W]
    (E : RelRBExtension T tau) (s : RelRBSection E) (mu : V →ₗ[R] h →ₗ[R] W) :
    E.InducesRep mu ↔
      (∀ (x : g) (α : h), s.indRhoH x α = ⁅x, α⁆) ∧
        (∀ (x : g) (ξ : W), s.indRhoW x ξ = ⁅x, ξ⁆) ∧ s.indMu = mu := by
  constructor
  · rintro ⟨hg, hW, hmu⟩
    refine ⟨fun x α ↦ E.gIncl_injective ?_, fun x ξ ↦ E.vIncl_injective ?_, ?_⟩
    · rw [s.gIncl_indRhoH, hg, s.gProj_sg]
    · rw [s.vIncl_indRhoW, hW, s.gProj_sg]
    · ext u α; apply E.vIncl_injective; rw [s.vIncl_indMu, hmu, s.vProj_sV, neg_neg]
  · rintro ⟨hg, hW, rfl⟩
    refine ⟨fun z α ↦ ?_, fun z ξ ↦ ?_, fun α m ↦ ?_⟩
    · have hz : E.gProj (z - s.sg (E.gProj z)) = 0 := by rw [map_sub, s.gProj_sg, sub_self]
      nth_rw 1 [show z = s.sg (E.gProj z) + E.gIncl (E.liftH _ hz) by rw [E.gIncl_liftH]; abel]
      rw [add_lie, ← s.gIncl_indRhoH, hg, ← LieHom.map_lie, trivial_lie_zero h h, map_zero,
        add_zero]
    · have hz : E.gProj (z - s.sg (E.gProj z)) = 0 := by rw [map_sub, s.gProj_sg, sub_self]
      nth_rw 1 [show z = s.sg (E.gProj z) + E.gIncl (E.liftH _ hz) by rw [E.gIncl_liftH]; abel]
      rw [add_lie, ← s.vIncl_indRhoW, hW, ← E.inclHom.map_lie, trivial_lie_zero h W, map_zero,
        add_zero]
    · have hm : E.vProj (m - s.sV (E.vProj m)) = 0 := by rw [map_sub, s.vProj_sV, sub_self]
      nth_rw 1 [show m = s.sV (E.vProj m) + E.vIncl (E.liftW _ hm) by rw [E.vIncl_liftW]; abel]
      rw [lie_add, ← neg_neg ⁅E.gIncl α, s.sV (E.vProj m)⁆, ← s.vIncl_indMu, ← E.inclHom.map_lie,
        trivial_lie_zero h W, map_zero, add_zero]

end RelRBExtension

end InducedRepresentation

/-! ### 3. The Section 2-Cocycle and Independence of Cohomology Class -/

section SectionTwoCocycle

universe u v₁ v₂ v₃ v₄ w₁ w₂

namespace RelRBSection

variable {R : Type u} {g : Type v₁} {V : Type v₂} {h : Type v₃} {W : Type v₄}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h] [AddCommGroup W] [Module R W]
  [LieRingModule h W] [LieModule R h W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {E : RelRBExtension T tau}

/-- The Lie-algebra 2-cochain `ω ∈ Hom(⋀² g, h)` attached to a section `s : RelRBSection E`. -/
noncomputable def cocycleOmega (s : RelRBSection E) : g [⋀^Fin 2]→ₗ[R] h :=
  (TauCeti.LieModule.Cohomology.twoCochainEquiv R g h).symm
    ⟨LinearMap.mk₂ R
        (fun x y ↦ E.liftH (⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆) (s.gProj_lie_sg_sub_sg x y))
        (fun _ _ _ ↦ E.gIncl_injective <| by simp [add_lie]; abel)
        (fun _ _ _ ↦ E.gIncl_injective <| by simp [smul_lie, smul_sub])
        (fun _ _ _ ↦ E.gIncl_injective <| by simp [lie_add]; abel)
        (fun _ _ _ ↦ E.gIncl_injective <| by simp [lie_smul, smul_sub]),
      fun _ ↦ E.gIncl_injective <| by simp⟩

/-- Defining identity `E.gIncl (s.cocycleOmega ![x, y]) = ⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆`. -/
@[simp, grind =]
theorem gIncl_cocycleOmega (s : RelRBSection E) (x y : g) :
    E.gIncl (s.cocycleOmega ![x, y]) = ⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆ := by
  change E.gIncl ((TauCeti.LieModule.Cohomology.twoCochainEquiv R g h).symm _ ![x, y]) = _
  rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply]; exact E.gIncl_liftH _ _

/-- The module-action 2-cochain `ϖ ∈ Hom(g ⊗ V, W)` attached to a section `s : RelRBSection E`. -/
noncomputable def cocycleVarpi (s : RelRBSection E) : g [⋀^Fin 1]→ₗ[R] (V →ₗ[R] W) :=
  (AlternatingMap.ofSubsingleton R g (V →ₗ[R] W) 0).toFun <|
    LinearMap.mk₂ R
      (fun x u ↦ E.liftW (⁅s.sg x, s.sV u⁆ - s.sV ⁅x, u⁆) (s.vProj_lie_sg_sV_sub x u))
      (fun _ _ _ ↦ E.vIncl_injective <| by simp [add_lie]; abel)
      (fun _ _ _ ↦ E.vIncl_injective <| by simp [smul_lie, smul_sub])
      (fun _ _ _ ↦ E.vIncl_injective <| by simp [lie_add]; abel)
      (fun _ _ _ ↦ E.vIncl_injective <| by simp [lie_smul, smul_sub])

/-- Defining identity `E.vIncl (s.cocycleVarpi ![x] u) = ⁅s.sg x, s.sV u⁆ - s.sV ⁅x, u⁆`. -/
@[simp, grind =]
theorem vIncl_cocycleVarpi (s : RelRBSection E) (x : g) (u : V) :
    E.vIncl (s.cocycleVarpi ![x] u) = ⁅s.sg x, s.sV u⁆ - s.sV ⁅x, u⁆ := E.vIncl_liftW _ _

/-- The operator 2-cochain `χ ∈ Hom(V, h)` attached to a section `s : RelRBSection E`. -/
noncomputable def cocycleChi (s : RelRBSection E) : V [⋀^Fin 1]→ₗ[R] h :=
  (AlternatingMap.ofSubsingleton R V h 0).toFun
    { toFun u := E.liftH (E.THat (s.sV u) - s.sg (T u)) (s.gProj_THat_sV_sub u)
      map_add' _ _ := E.gIncl_injective <| by simp; abel
      map_smul' _ _ := E.gIncl_injective <| by simp [smul_sub] }

/-- Defining identity `E.gIncl (s.cocycleChi ![u]) = E.THat (s.sV u) - s.sg (T u)`. -/
@[simp, grind =]
theorem gIncl_cocycleChi (s : RelRBSection E) (u : V) :
    E.gIncl (s.cocycleChi ![u]) = E.THat (s.sV u) - s.sg (T u) := E.gIncl_liftH _ _

/-- The degree-2 relative Rota--Baxter cochain `((ω, ϖ), χ) : relRBCochain R g V h W 2`. -/
noncomputable def twoCochain (s : RelRBSection E) : relRBCochain R g V h W 2 :=
  ((s.cocycleOmega, s.cocycleVarpi), s.cocycleChi)

/-- First Lie-cochain component of `s.twoCochain`. -/
@[simp, grind =] theorem twoCochain_fst_fst (s : RelRBSection E) :
    s.twoCochain.1.1 = s.cocycleOmega := by rfl
/-- Module-action component of `s.twoCochain`. -/
@[simp, grind =] theorem twoCochain_fst_snd (s : RelRBSection E) :
    s.twoCochain.1.2 = s.cocycleVarpi := by rfl
/-- Operator component of `s.twoCochain`. -/
@[simp, grind =] theorem twoCochain_snd (s : RelRBSection E) :
    s.twoCochain.2 = s.cocycleChi := by rfl

private lemma gIncl_twoCochain_ce_zero [LieRingModule g h] [LieRingModule g W]
    {mu : V →ₗ[R] h →ₗ[R] W} (s : RelRBSection E) (hrep : E.InducesRep mu) (x y z : g) :
    ⁅x, s.cocycleOmega ![y, z]⁆ - ⁅y, s.cocycleOmega ![x, z]⁆ + ⁅z, s.cocycleOmega ![x, y]⁆ -
      s.cocycleOmega ![⁅x, y⁆, z] + s.cocycleOmega ![⁅x, z⁆, y] -
      s.cocycleOmega ![⁅y, z⁆, x] = 0 := by
  apply E.gIncl_injective
  have hx := hrep.lie_gIncl (s.sg x) (s.cocycleOmega ![y, z])
  have hy := hrep.lie_gIncl (s.sg y) (s.cocycleOmega ![x, z])
  have hz := hrep.lie_gIncl (s.sg z) (s.cocycleOmega ![x, y])
  simp only [s.gProj_sg] at hx hy hz
  simp only [map_zero, map_sub, map_add, ← hx, ← hy, ← hz, gIncl_cocycleOmega, lie_sub]
  have h1 := lie_jacobi (s.sg x) (s.sg y) (s.sg z)
  have h2 : s.sg ⁅x, ⁅y, z⁆⁆ + s.sg ⁅y, ⁅z, x⁆⁆ + s.sg ⁅z, ⁅x, y⁆⁆ = 0 := by
    simpa [map_add, map_zero] using congrArg s.sg (lie_jacobi x y z)
  rw [← lie_skew (s.sg z) (s.sg x), lie_neg] at h1
  rw [← lie_skew z x, lie_neg, map_neg] at h2
  rw [← lie_skew x ⁅y, z⁆, ← lie_skew y ⁅x, z⁆, ← lie_skew z ⁅x, y⁆, map_neg, map_neg, map_neg]
    at h2
  rw [← lie_skew (s.sg x) (s.sg ⁅y, z⁆), ← lie_skew (s.sg y) (s.sg ⁅x, z⁆),
    ← lie_skew (s.sg z) (s.sg ⁅x, y⁆)]
  exact Eq.trans (by abel) (congrArg₂ (· - ·) h1 h2 |>.trans (sub_self 0))

private lemma vIncl_twoCochain_delta_zero [LieRingModule g h] [LieRingModule g W]
    {mu : V →ₗ[R] h →ₗ[R] W} (s : RelRBSection E) (hrep : E.InducesRep mu) (x y : g) (u : V) :
    -s.cocycleVarpi ![⁅x, y⁆] u + mu u (s.cocycleOmega ![x, y]) +
      ⁅x, s.cocycleVarpi ![y] u⁆ - s.cocycleVarpi ![y] ⁅x, u⁆ -
      ⁅y, s.cocycleVarpi ![x] u⁆ + s.cocycleVarpi ![x] ⁅y, u⁆ = 0 := by
  apply E.vIncl_injective
  have hx := hrep.lie_vIncl (s.sg x) (s.cocycleVarpi ![y] u)
  have hy := hrep.lie_vIncl (s.sg y) (s.cocycleVarpi ![x] u)
  have hmu := hrep.gIncl_lie (s.cocycleOmega ![x, y]) (s.sV u)
  simp only [s.gProj_sg, s.vProj_sV] at hx hy hmu
  simp only [map_zero, map_add, map_sub, map_neg, vIncl_cocycleVarpi, ← hx, ← hy]
  rw [← neg_neg (E.vIncl (mu u (s.cocycleOmega ![x, y]))), ← hmu, gIncl_cocycleOmega,
    sub_lie, lie_sub, lie_sub, leibniz_lie (s.sg x) (s.sg y) (s.sV u),
    leibniz_lie x y u, map_add]; abel

private lemma gIncl_twoCochain_relRB_zero [LieRingModule g h] [LieRingModule g W]
    [IsLieAbelian h] [IsRelRotaBaxterOp T]
    {mu : V →ₗ[R] h →ₗ[R] W} (s : RelRBSection E) (hrep : E.InducesRep mu) (u v : V) :
    ⁅T u, s.cocycleChi ![v]⁆ - ⁅T v, s.cocycleChi ![u]⁆ -
      tau (mu u (s.cocycleChi ![v])) + tau (mu v (s.cocycleChi ![u])) -
      s.cocycleChi ![⁅T u, v⁆ - ⁅T v, u⁆] + s.cocycleOmega ![T u, T v] +
      tau (s.cocycleVarpi ![T v] u) - tau (s.cocycleVarpi ![T u] v) = 0 := by
  apply E.gIncl_injective
  have hTu := hrep.lie_gIncl (s.sg (T u)) (s.cocycleChi ![v])
  have hTv := hrep.lie_gIncl (s.sg (T v)) (s.cocycleChi ![u])
  have hmuU := hrep.gIncl_lie (s.cocycleChi ![v]) (s.sV u)
  have hmuV := hrep.gIncl_lie (s.cocycleChi ![u]) (s.sV v)
  simp only [s.gProj_sg, s.vProj_sV] at hTu hTv hmuU hmuV
  have htau1 : E.gIncl (tau (mu u (s.cocycleChi ![v]))) =
      -E.THat ⁅E.gIncl (s.cocycleChi ![v]), s.sV u⁆ := by
    rw [← E.inclHom.map_apply, ← neg_neg (E.vIncl _), ← hmuU, map_neg]
  have htau2 : E.gIncl (tau (mu v (s.cocycleChi ![u]))) =
      -E.THat ⁅E.gIncl (s.cocycleChi ![u]), s.sV v⁆ := by
    rw [← E.inclHom.map_apply, ← neg_neg (E.vIncl _), ← hmuV, map_neg]
  have hRB := IsRelRotaBaxterOp.map_lie_relRB (T := E.THat) (s.sV u) (s.sV v)
  have h1 : ⁅E.gIncl (s.cocycleChi ![u]), E.gIncl (s.cocycleChi ![v])⁆ = 0 := by
    rw [← LieHom.map_lie, trivial_lie_zero h h, map_zero]
  have hcu : E.THat (s.sV u) = s.sg (T u) + E.gIncl (s.cocycleChi ![u]) := by
    rw [gIncl_cocycleChi]; abel
  have hcv : E.THat (s.sV v) = s.sg (T v) + E.gIncl (s.cocycleChi ![v]) := by
    rw [gIncl_cocycleChi]; abel
  rw [hcu, hcv, add_lie, lie_add, lie_add, add_lie, h1, add_zero,
    ← lie_skew (E.gIncl (s.cocycleChi ![u])) (s.sg (T v))] at hRB
  have hlin : E.gIncl (s.cocycleChi ![⁅T u, v⁆ - ⁅T v, u⁆]) =
      E.THat (s.sV ⁅T u, v⁆) - E.THat (s.sV ⁅T v, u⁆) - s.sg ⁅T u, T v⁆ := by
    rw [gIncl_cocycleChi, map_sub, map_sub, ← IsRelRotaBaxterOp.map_lie_relRB (T := T) u v]
  simp only [map_zero, map_sub, map_add, ← hTu, ← hTv, htau1, htau2, ← E.inclHom.map_apply,
    vIncl_cocycleVarpi, gIncl_cocycleOmega, hlin]
  simp only [map_sub, map_add, add_lie] at hRB
  exact Eq.trans (by abel) (sub_eq_zero.mpr hRB)

/-- For an abelian extension `E` inducing `(tau, mu)`, `s.twoCochain` is a 2-cocycle. -/
theorem twoCochain_mem_ker_dRelRB [LieRingModule g h] [LieModule R g h]
    [LieRingModule g W] [LieModule R g W] [IsLieAbelian h]
    [IsRelRotaBaxterOp T] {mu : V →ₗ[R] h →ₗ[R] W} [IsRelRotaBaxterRep T tau mu]
    (s : RelRBSection E) (hrep : E.InducesRep mu) :
    s.twoCochain ∈ LinearMap.ker (dRelRB T tau mu 2) := by
  rw [mem_ker_dRelRB_two_iff]
  exact ⟨s.gIncl_twoCochain_ce_zero hrep, s.vIncl_twoCochain_delta_zero hrep,
    s.gIncl_twoCochain_relRB_zero hrep⟩

/-- Difference 1-cochain `((N, S), 0) : relRBCochain R g V h W 1` attached to sections
`s₁, s₂`. -/
noncomputable def diffOneCochain (s₁ s₂ : RelRBSection E) : relRBCochain R g V h W 1 :=
  (({ toFun x := E.liftH (s₁.sg x - s₂.sg x) (by rw [map_sub, s₁.gProj_sg, s₂.gProj_sg, sub_self])
      map_add' _ _ := E.gIncl_injective <| by simp; abel
      map_smul' _ _ := E.gIncl_injective <| by simp [smul_sub] },
    { toFun u := E.liftW (s₁.sV u - s₂.sV u) (by rw [map_sub, s₁.vProj_sV, s₂.vProj_sV, sub_self])
      map_add' _ _ := E.vIncl_injective <| by simp; abel
      map_smul' _ _ := E.vIncl_injective <| by simp [smul_sub] }), 0)

/-- Evaluation of `E.gIncl ((diffOneCochain s₁ s₂).1.1 x)`. -/
@[simp, grind =]
theorem gIncl_diffOneCochain_fst (s₁ s₂ : RelRBSection E) (x : g) :
    E.gIncl ((diffOneCochain s₁ s₂).1.1 x) = s₁.sg x - s₂.sg x := by
  change E.gIncl (E.liftH _ _) = _; exact E.gIncl_liftH _ _

/-- Evaluation of `E.vIncl ((diffOneCochain s₁ s₂).1.2 u)`. -/
@[simp, grind =]
theorem vIncl_diffOneCochain_snd (s₁ s₂ : RelRBSection E) (u : V) :
    E.vIncl ((diffOneCochain s₁ s₂).1.2 u) = s₁.sV u - s₂.sV u := by
  change E.vIncl (E.liftW _ _) = _; exact E.vIncl_liftW _ _

/-- Changing the section shifts the associated 2-cocycle by the coboundary of
`diffOneCochain s₁ s₂`, proving section independence of the cohomology class in `ℋ^2`. -/
theorem twoCochain_sub_eq_dRelRB [LieRingModule g h] [LieModule R g h]
    [LieRingModule g W] [LieModule R g W] [IsLieAbelian h] [LieModule.IsTrivial h W]
    [IsRelRotaBaxterOp T] {mu : V →ₗ[R] h →ₗ[R] W} [IsRelRotaBaxterRep T tau mu]
    (s₁ s₂ : RelRBSection E) (hrep : E.InducesRep mu) :
    s₁.twoCochain - s₂.twoCochain = dRelRB T tau mu 1 (diffOneCochain s₁ s₂) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext v; rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl]
    apply E.gIncl_injective
    have hx := hrep.lie_gIncl (s₂.sg (v 0)) ((diffOneCochain s₁ s₂).1.1 (v 1))
    have hy := hrep.lie_gIncl (s₂.sg (v 1)) ((diffOneCochain s₁ s₂).1.1 (v 0))
    simp only [s₂.gProj_sg] at hx hy
    have hkill : ⁅E.gIncl ((diffOneCochain s₁ s₂).1.1 (v 0)),
        E.gIncl ((diffOneCochain s₁ s₂).1.1 (v 1))⁆ = 0 := by
      rw [← LieHom.map_lie, trivial_lie_zero h h, map_zero]
    rw [gIncl_diffOneCochain_fst, gIncl_diffOneCochain_fst] at hkill
    rw [Prod.fst_sub, Prod.fst_sub, sub_apply, twoCochain_fst_fst, twoCochain_fst_fst, map_sub,
      gIncl_cocycleOmega, gIncl_cocycleOmega, dRelRB_one_fst_fst_apply, map_sub, map_sub,
      ← hx, ← hy, gIncl_diffOneCochain_fst, gIncl_diffOneCochain_fst, gIncl_diffOneCochain_fst]
    nth_rw 1 [show s₁.sg (v 0) = s₂.sg (v 0) + (s₁.sg (v 0) - s₂.sg (v 0)) by abel,
      show s₁.sg (v 1) = s₂.sg (v 1) + (s₁.sg (v 1) - s₂.sg (v 1)) by abel]
    rw [add_lie, lie_add, lie_add, hkill, add_zero, ← lie_skew (s₂.sg (v 1))]; abel
  · ext v u; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
    apply E.vIncl_injective
    have hx := hrep.lie_vIncl (s₂.sg (v 0)) ((diffOneCochain s₁ s₂).1.2 u)
    have hmu := hrep.gIncl_lie ((diffOneCochain s₁ s₂).1.1 (v 0)) (s₂.sV u)
    simp only [s₂.gProj_sg, s₂.vProj_sV] at hx hmu
    have hkill : ⁅E.gIncl ((diffOneCochain s₁ s₂).1.1 (v 0)),
        E.vIncl ((diffOneCochain s₁ s₂).1.2 u)⁆ = 0 := by
      rw [← E.inclHom.map_lie, trivial_lie_zero h W, map_zero]
    rw [gIncl_diffOneCochain_fst, vIncl_diffOneCochain_snd] at hkill
    rw [Prod.fst_sub, Prod.snd_sub, sub_apply, LinearMap.sub_apply, twoCochain_fst_snd,
      twoCochain_fst_snd, map_sub, vIncl_cocycleVarpi, vIncl_cocycleVarpi,
      dRelRB_one_fst_snd_apply, map_sub, map_add, map_neg, ← hx, ← hmu, vIncl_diffOneCochain_snd,
      vIncl_diffOneCochain_snd, gIncl_diffOneCochain_fst]
    nth_rw 1 [show s₁.sg (v 0) = s₂.sg (v 0) + (s₁.sg (v 0) - s₂.sg (v 0)) by abel,
      show s₁.sV u = s₂.sV u + (s₁.sV u - s₂.sV u) by abel]
    rw [add_lie, lie_add, lie_add, hkill, add_zero]; abel
  · ext v; rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl]
    apply E.gIncl_injective
    rw [Prod.snd_sub, sub_apply, twoCochain_snd, twoCochain_snd, map_sub, gIncl_cocycleChi,
      gIncl_cocycleChi, dRelRB_one_snd_apply, map_add, map_neg, ← E.inclHom.map_apply,
      vIncl_diffOneCochain_snd, gIncl_diffOneCochain_fst, map_sub]; abel

end RelRBSection

end SectionTwoCocycle

/-! ### 4. Extension Equivalences and Classification by `ℋ^2` -/

section Classification

universe u v w

section Equiv

variable {R : Type u} {g V h W : Type v}
  [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
  [LieRing h] [LieAlgebra R h]
  [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
  {T : V →ₗ[R] g} {tau : W →ₗ[R] h}

/-- An **isomorphism** between extensions `E₁` and `E₂` of `(g, V, T)` by `(h, W, tau)` is a
`RelRBEquiv E₁.THat E₂.THat` commuting with the inclusions and projections. -/
@[ext]
structure RelRBExtEquiv (E₁ E₂ : RelRBExtension T tau) where
  /-- Underlying relative Rota--Baxter Lie algebra equivalence. -/
  equiv : RelRBEquiv E₁.THat E₂.THat
  /-- Commutativity with inclusions: `equiv ∘ E₁.inclHom = E₂.inclHom`. -/
  comp_incl : equiv.toRelRBHom.comp E₁.inclHom = E₂.inclHom
  /-- Commutativity with projections: `E₂.projHom ∘ equiv = E₁.projHom`. -/
  proj_comp : E₂.projHom.comp equiv.toRelRBHom = E₁.projHom

namespace RelRBExtEquiv

/-- Equivariance of `e` with respect to the Lie inclusion `gIncl`. -/
@[simp, grind =]
theorem equiv_gIncl {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) (α : h) :
    e.equiv.toLieEquiv (E₁.gIncl α) = E₂.gIncl α := by
  simpa [RelRBHom.comp_toLieHom] using congrArg (fun f ↦ f.toLieHom α) e.comp_incl

/-- Equivariance of `e` with respect to the module inclusion `vIncl`. -/
@[simp, grind =]
theorem equiv_vIncl {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) (ξ : W) :
    e.equiv.toLinearEquiv (E₁.vIncl ξ) = E₂.vIncl ξ := by
  simpa [RelRBHom.comp_toLinearMap] using congrArg (fun f ↦ f.toLinearMap ξ) e.comp_incl

/-- Equivariance of `e` with respect to the Lie projection `gProj`. -/
@[simp, grind =]
theorem gProj_equiv {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) (z : E₁.gHat) :
    E₂.gProj (e.equiv.toLieEquiv z) = E₁.gProj z := by
  simpa [RelRBHom.comp_toLieHom] using congrArg (fun f ↦ f.toLieHom z) e.proj_comp

/-- Equivariance of `e` with respect to the module projection `vProj`. -/
@[simp, grind =]
theorem vProj_equiv {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) (m : E₁.VHat) :
    E₂.vProj (e.equiv.toLinearEquiv m) = E₁.vProj m := by
  simpa [RelRBHom.comp_toLinearMap] using congrArg (fun f ↦ f.toLinearMap m) e.proj_comp

/-- Identity isomorphism on an extension `E`. -/
def refl (E : RelRBExtension T tau) : RelRBExtEquiv E E where
  equiv := RelRBEquiv.refl E.THat
  comp_incl := by simp
  proj_comp := by simp

/-- Inverse isomorphism of `e : RelRBExtEquiv E₁ E₂`. -/
@[symm]
def symm {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) : RelRBExtEquiv E₂ E₁ where
  equiv := e.equiv.symm
  comp_incl := by
    ext x
    · exact e.equiv.toLieEquiv.injective <| by simp
    · exact e.equiv.toLinearEquiv.injective <| by simp
  proj_comp := by
    ext x
    · simpa using (e.gProj_equiv (e.equiv.toLieEquiv.symm x)).symm
    · simpa using (e.vProj_equiv (e.equiv.toLinearEquiv.symm x)).symm

/-- Composition of extension isomorphisms. -/
@[trans]
def trans {E₁ E₂ E₃ : RelRBExtension T tau}
    (e₁ : RelRBExtEquiv E₁ E₂) (e₂ : RelRBExtEquiv E₂ E₃) : RelRBExtEquiv E₁ E₃ where
  equiv := e₁.equiv.trans e₂.equiv
  comp_incl := by ext x <;> simp
  proj_comp := by ext x <;> simp

/-- Existence of a `RelRBExtEquiv` is an equivalence relation on fixed-universe extensions. -/
theorem equivalence :
    Equivalence (fun E₁ E₂ : RelRBExtension.{u, v, v, v, v, w, w} T tau ↦
      Nonempty (RelRBExtEquiv E₁ E₂)) :=
  ⟨fun E ↦ ⟨refl E⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Transport a section `s : RelRBSection E₁` forward along `e : RelRBExtEquiv E₁ E₂`. -/
def mapSection {E₁ E₂ : RelRBExtension T tau}
    (e : RelRBExtEquiv E₁ E₂) (s : RelRBSection E₁) : RelRBSection E₂ where
  sg := e.equiv.toLieEquiv.toLinearEquiv.toLinearMap ∘ₗ s.sg
  sV := e.equiv.toLinearEquiv.toLinearMap ∘ₗ s.sV
  gProj_comp_sg := by ext x; simp
  vProj_comp_sV := by ext u; simp

/-- Transferring a section along `e : RelRBExtEquiv E₁ E₂` preserves the 2-cochain `(ω, ϖ, χ)`. -/
theorem mapSection_twoCochain {E₁ E₂ : RelRBExtension T tau}
    (e : RelRBExtEquiv E₁ E₂) (s : RelRBSection E₁) :
    (e.mapSection s).twoCochain = s.twoCochain := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext v; have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv]; apply E₂.gIncl_injective
    rw [RelRBSection.twoCochain_fst_fst, RelRBSection.twoCochain_fst_fst,
      RelRBSection.gIncl_cocycleOmega, ← e.equiv_gIncl, RelRBSection.gIncl_cocycleOmega]
    simp [mapSection, LieEquiv.map_lie]
  · ext v u; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv]; apply E₂.vIncl_injective
    rw [RelRBSection.twoCochain_fst_snd, RelRBSection.twoCochain_fst_snd,
      RelRBSection.vIncl_cocycleVarpi, ← e.equiv_vIncl, RelRBSection.vIncl_cocycleVarpi]
    simp [mapSection]
  · ext v; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv]; apply E₂.gIncl_injective
    rw [RelRBSection.twoCochain_snd, RelRBSection.twoCochain_snd,
      RelRBSection.gIncl_cocycleChi, ← e.equiv_gIncl, RelRBSection.gIncl_cocycleChi]
    simp [mapSection]

/-- Transport `InducesRep` along an extension isomorphism. -/
theorem inducesRep_iff [LieRingModule g h] [LieRingModule g W]
    {E₁ E₂ : RelRBExtension T tau} (e : RelRBExtEquiv E₁ E₂) (mu : V →ₗ[R] h →ₗ[R] W) :
    E₁.InducesRep mu ↔ E₂.InducesRep mu := by
  constructor
  · rintro ⟨hg, hW, hmu⟩
    refine ⟨fun z α ↦ ?_, fun z ξ ↦ ?_, fun α m ↦ ?_⟩
    · have hz := e.equiv.toLieEquiv.apply_symm_apply z
      have hp : E₁.gProj (e.equiv.toLieEquiv.symm z) = E₂.gProj z := by rw [← e.gProj_equiv, hz]
      nth_rw 1 [← hz, ← e.equiv_gIncl]; rw [← LieEquiv.map_lie, hg, e.equiv_gIncl, hp]
    · have hz := e.equiv.toLieEquiv.apply_symm_apply z
      have hp : E₁.gProj (e.equiv.toLieEquiv.symm z) = E₂.gProj z := by rw [← e.gProj_equiv, hz]
      nth_rw 1 [← hz, ← e.equiv_vIncl]; rw [← e.equiv.map_lie, hW, e.equiv_vIncl, hp]
    · have hm := e.equiv.toLinearEquiv.apply_symm_apply m
      have hp : E₁.vProj (e.equiv.toLinearEquiv.symm m) = E₂.vProj m := by
        rw [← e.vProj_equiv, hm]
      nth_rw 1 [← hm, ← e.equiv_gIncl]; rw [← e.equiv.map_lie, hmu, map_neg, e.equiv_vIncl, hp]
  · rintro ⟨hg, hW, hmu⟩
    refine ⟨fun z α ↦ e.equiv.toLieEquiv.injective ?_,
        fun z ξ ↦ e.equiv.toLinearEquiv.injective ?_,
        fun α m ↦ e.equiv.toLinearEquiv.injective ?_⟩
    · change e.equiv.toLieEquiv ⁅z, E₁.gIncl α⁆ = e.equiv.toLieEquiv (E₁.gIncl ⁅E₁.gProj z, α⁆)
      rw [LieEquiv.map_lie, e.equiv_gIncl, hg, e.gProj_equiv, e.equiv_gIncl]
    · rw [e.equiv.map_lie, e.equiv_vIncl, hW, e.gProj_equiv, e.equiv_vIncl]
    · rw [e.equiv.map_lie, e.equiv_gIncl, hmu, map_neg, e.equiv_vIncl, e.vProj_equiv]

end RelRBExtEquiv

end Equiv

end Classification

end Papers.arxiv_2108_08294
