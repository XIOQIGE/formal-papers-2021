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

public import Papers.arxiv_2108_08294.AbelianExtensionClass
public import Papers.arxiv_2108_08294.RelativeRBLieTwo
public import Papers.arxiv_2108_08294.RotaBaxterSpecialization

/-!
# Abelian Extensions of Rota--Baxter Lie Algebras and Rota--Baxter Lie 2-Algebras

Formalization of Sections 6.3 and 6.4 of `arXiv:2108.08294` over a commutative ring `R` under
standard Lean axioms: abelian extensions (`RBLieAbelianExtension`, `RBLieSection`, `indRhoH`,
`InducedRBLieMod`, `twoCochain`, `RBLieExtEquiv`, `rbExtOfTwoCocycle`,
`splitRBLieAbelianExtEquivSecondCohomology`, `rbAbelianExtEquivSecondCohomology`) and
Rota--Baxter Lie 2-algebras (`RBLieTwoOp`, `rbLieTwo_op_zero_iff`, `rbLieTwo_op_mixed_iff`,
`rbLieTwo_op_three_iff`, `rbSkeletalT0`, `rbSkeletalT1`, `rbSkeletalThreeCochain`,
`ofThreeCocycleRBLieTwo`, `SkeletalRBLieTwoFiber`, `skeletalRBLieTwoEquivThreeCocycle`).

## Main declarations

* `Papers.arxiv_2108_08294.RBLieAbelianExtension`, `Papers.arxiv_2108_08294.RBLieSection`,
  `Papers.arxiv_2108_08294.RBLieSection.indRhoH`,
  `Papers.arxiv_2108_08294.RBLieSection.isLieRotaBaxterRep_induced`,
  `Papers.arxiv_2108_08294.RBLieSection.twoCochain`,
  `Papers.arxiv_2108_08294.RBLieSection.twoCochain_mem_ker_dRB`,
  `Papers.arxiv_2108_08294.RBLieSection.twoCochain_sub_eq_dRB`,
  `Papers.arxiv_2108_08294.RBLieExtEquiv`: abelian extensions, sections, induced representations,
  and section 2-cocycles of Rota--Baxter Lie algebras.
* `Papers.arxiv_2108_08294.rbExtOfTwoCocycle`,
  `Papers.arxiv_2108_08294.rbExtOfTwoCocycle_equiv_of_cohomologous`,
  `Papers.arxiv_2108_08294.splitRBLieAbelianExtEquivSecondCohomology`,
  `Papers.arxiv_2108_08294.rbAbelianExtEquivSecondCohomology`: classification of abelian
  extensions of Rota--Baxter Lie algebras by `rbCohomology T tau 2`.
* `Papers.arxiv_2108_08294.RBLieTwoOp`, `Papers.arxiv_2108_08294.rbLieTwo_op_zero_iff`,
  `Papers.arxiv_2108_08294.rbLieTwo_op_mixed_iff`,
  `Papers.arxiv_2108_08294.rbLieTwo_op_three_iff`,
  `Papers.arxiv_2108_08294.rbSkeletalT0`, `Papers.arxiv_2108_08294.rbSkeletalT1`,
  `Papers.arxiv_2108_08294.rbSkeletalThreeCocycle`,
  `Papers.arxiv_2108_08294.ofThreeCocycleRBLieTwo`,
  `Papers.arxiv_2108_08294.SkeletalRBLieTwoFiber`,
  `Papers.arxiv_2108_08294.skeletalRBLieTwoEquivThreeCocycle`: Rota--Baxter Lie 2-algebras and
  skeletal classification by 3-cocycles.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Sections 6.3--6.4, lines
1450--1536):
* Definition 6.10 (lines 1452--1461): `RBLieAbelianExtension`.
* Definition 6.11 (lines 1462--1467): `RBLieSection`, `RBLieSection.nonempty`,
  `RBLieSection.exists_section`.
* Definition 6.12 (lines 1469--1477): `RBLieExtEquiv`.
* Induced representation and 2-cocycle (lines 1479--1492): `RBLieSection.indRhoH`,
  `RBLieSection.isLieRotaBaxterRep_induced`, `RBLieSection.twoCochain`,
  `RBLieSection.twoCochain_mem_ker_dRB`, `RBLieSection.twoCochain_sub_eq_dRB`.
* Theorem 6.13 (lines 1495--1508): `rbExtOfTwoCocycle`,
  `rbExtOfTwoCocycle_equiv_of_cohomologous`, `splitRBLieAbelianExtEquivSecondCohomology`,
  `rbAbelianExtEquivSecondCohomology`.
* Definition 6.14 (lines 1511--1525): `RBLieTwoOp`, `rbLieTwo_op_zero_iff`,
  `rbLieTwo_op_mixed_iff`, `rbLieTwo_op_three_iff`.
* Theorem 6.15 (lines 1527--1535): `rbSkeletalT0`, `rbSkeletalT1`, `rbSkeletalThreeCocycle`,
  `ofThreeCocycleRBLieTwo`, `SkeletalRBLieTwoFiber`, `skeletalRBLieTwoEquivThreeCocycle`.

## Formalization Notes
None. (`main.tex` Theorem 6.13 prints `V ⊕ W` and `u ∈ V, ξ ∈ W` from Theorem 4.6 for `g ⊕ h`.)
-/

public section
namespace Papers.arxiv_2108_08294
open LieAlgebra

private lemma vec1 {α} (v : Fin 1 → α) : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
private lemma vec2 {α} (v : Fin 2 → α) : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
private lemma vec3 {α : Type*} (v : Fin 3 → α) : v = ![v 0, v 1, v 2] :=
  funext fun i ↦ by fin_cases i <;> rfl
private lemma alt2_swap {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) :
    f ![y, x] = -f ![x, y] := by
  rw [← (show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from
    funext fun i ↦ by fin_cases i <;> rfl), f.map_swap ![x, y] (by decide)]
private lemma alt2_neg_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) :
    f ![-x, y] = -f ![x, y] := by
  rw [show (![-x, y] : Fin 2 → M) = Function.update ![x, y] 0 (-x) from
    funext fun i ↦ by fin_cases i <;> rfl, f.map_update_neg,
    show Function.update ![x, y] 0 x = ![x, y] from funext fun i ↦ by fin_cases i <;> rfl]
private lemma alt3_cycle {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 3]→ₗ[R] N) (x y z : M) :
    f ![y, z, x] = f ![x, y, z] := by
  rw [← (show ![y, x, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![y, z, x] from
      funext fun i ↦ by fin_cases i <;> rfl), f.map_swap _ (by decide),
    ← (show ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] from
      funext fun i ↦ by fin_cases i <;> rfl), f.map_swap _ (by decide), neg_neg]

/-! ### 1. Abelian Extensions and Sections of Rota--Baxter Lie Algebras -/

section AbelianExtensions
universe u v

/-- An **abelian extension** of `(g, T)` by an abelian Rota--Baxter Lie algebra `(h, tau)`:
short exact `0 → h → gHat → g → 0` with weight-`0` Rota--Baxter operator `THat` on `gHat`. -/
structure RBLieAbelianExtension {R : Type u} {g h : Type v} [CommRing R] [LieRing g]
    [LieAlgebra R g] [LieRing h] [LieAlgebra R h] [IsLieAbelian h]
    (T : g →ₗ[R] g) (tau : h →ₗ[R] h) : Type (max u (v + 1)) where
  /-- Extended Lie algebra `ĝ`. -/ gHat : Type v
  /-- Lie ring on `gHat`. -/ [instLieRing : LieRing gHat]
  /-- Lie algebra on `gHat`. -/ [instLieAlgebra : LieAlgebra R gHat]
  /-- Extended weight-`0` Rota--Baxter operator `T̂`. -/ THat : gHat →ₗ[R] gHat
  /-- Weight-`0` RB property of `THat`. -/ [instRBOp : RotaBaxter.IsLieRotaBaxterOp (0 : R) THat]
  /-- Inclusion Lie homomorphism `𝔦 : h →ₗ⁅R⁆ gHat`. -/ gIncl : h →ₗ⁅R⁆ gHat
  /-- Projection Lie homomorphism `𝔭 : gHat →ₗ⁅R⁆ g`. -/ gProj : gHat →ₗ⁅R⁆ g
  /-- Short exactness of `0 → h → gHat → g → 0`. -/ gExt : LieAlgebra.IsExtension gIncl gProj
  /-- Compatibility `THat ∘ₗ gIncl = gIncl ∘ₗ tau`. -/
  incl_comm : THat ∘ₗ gIncl.toLinearMap = gIncl.toLinearMap ∘ₗ tau
  /-- Compatibility `T ∘ₗ gProj = gProj ∘ₗ THat`. -/
  proj_comm : T ∘ₗ gProj.toLinearMap = gProj.toLinearMap ∘ₗ THat

namespace RBLieAbelianExtension
variable {R : Type u} {g h : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [IsLieAbelian h] {T : g →ₗ[R] g} {tau : h →ₗ[R] h}
section
variable (E : RBLieAbelianExtension T tau)
/-- Lie ring on `E.gHat`. -/ instance instLieRingHat : LieRing E.gHat := E.instLieRing
/-- Lie algebra on `E.gHat`. -/
instance instLieAlgebraHat : LieAlgebra R E.gHat := E.instLieAlgebra
/-- Weight-`0` RB on `E.THat`. -/
instance instRBOpHat : RotaBaxter.IsLieRotaBaxterOp (0 : R) E.THat := E.instRBOp
/-- Lie extension on `0 → h → E.gHat → g → 0`. -/
instance instIsExtension : LieAlgebra.IsExtension E.gIncl E.gProj := E.gExt
/-- Injectivity of `E.gIncl`. -/ theorem gIncl_injective : Function.Injective E.gIncl :=
  (LieHom.ker_eq_bot E.gIncl).mp E.gExt.ker_eq_bot
/-- Surjectivity of `E.gProj`. -/ theorem gProj_surjective : Function.Surjective E.gProj :=
  (LieHom.range_eq_top E.gProj).mp E.gExt.range_eq_top
/-- Vanishing `E.gProj (E.gIncl α) = 0`. -/ @[simp, grind =] theorem gProj_gIncl (α : h) :
    E.gProj (E.gIncl α) = 0 := E.gExt.extension.proj_incl α
/-- Intertwining `E.THat (E.gIncl α)`. -/ @[simp, grind =] theorem incl_map_apply (α : h) :
    E.THat (E.gIncl α) = E.gIncl (tau α) := LinearMap.congr_fun E.incl_comm α
/-- Intertwining `E.gProj (E.THat z)`. -/ @[simp, grind =] theorem proj_map_apply (z : E.gHat) :
    E.gProj (E.THat z) = T (E.gProj z) := (LinearMap.congr_fun E.proj_comm z).symm
/-- Linear exactness `range E.gIncl = ker E.gProj`. -/ theorem gExact_linear :
    LinearMap.range E.gIncl.toLinearMap = LinearMap.ker E.gProj.toLinearMap :=
  Submodule.ext fun _ ↦ SetLike.ext_iff.mp E.gExt.exact _
/-- View `E : RBLieAbelianExtension T tau` as `RelRBExtension T tau` with `VHat := E.gHat`. -/
def toRelRBExtension : RelRBExtension.{u, v, v, v, v, v, v} T tau where
  gHat := E.gHat; VHat := E.gHat; THat := E.THat
  inclHom := ⟨E.gIncl, E.gIncl.toLinearMap, E.incl_comm, fun _ _ ↦ by simp⟩
  projHom := ⟨E.gProj, E.gProj.toLinearMap, E.proj_comm, fun _ _ ↦ by simp⟩
  gExt := E.gExt; vIncl_ker := LinearMap.ker_eq_bot.mpr E.gIncl_injective
  vProj_range := LinearMap.range_eq_top.mpr E.gProj_surjective; vExact := E.gExact_linear
/-- Unique lift in `h` of `z ∈ ker E.gProj`. -/ noncomputable def liftH (z : E.gHat)
    (hz : E.gProj z = 0) : h := E.toRelRBExtension.liftH z hz
/-- Inversion `E.gIncl (E.liftH z hz) = z`. -/ @[simp, grind =] theorem gIncl_liftH (z : E.gHat)
    (hz : E.gProj z = 0) : E.gIncl (E.liftH z hz) = z := E.toRelRBExtension.gIncl_liftH z hz
end
/-- On abelian `h`, any linear map is a weight-`0` Lie Rota--Baxter operator. -/
theorem isLieRotaBaxterOp_of_abelian (tau' : h →ₗ[R] h) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) tau' :=
  ⟨fun _ _ ↦ by simp only [zero_smul, add_zero, trivial_lie_zero h h, map_zero]⟩
end RBLieAbelianExtension

/-- A **section** of `E` is `sg : g →ₗ[R] E.gHat` with `E.gProj ∘ₗ sg = id`. -/
@[ext] structure RBLieSection {R : Type u} {g h : Type v} [CommRing R] [LieRing g]
    [LieAlgebra R g] [LieRing h] [LieAlgebra R h] [IsLieAbelian h] {T : g →ₗ[R] g}
    {tau : h →ₗ[R] h} (E : RBLieAbelianExtension T tau) where
  /-- Section map `sg : g →ₗ[R] E.gHat`. -/ sg : g →ₗ[R] E.gHat
  /-- Splitting property `E.gProj ∘ₗ sg = id`. -/ gProj_comp_sg : E.gProj.toLinearMap ∘ₗ sg = .id

namespace RBLieSection
variable {R : Type u} {g h : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [IsLieAbelian h] {T : g →ₗ[R] g} {tau : h →ₗ[R] h}
/-- Pointwise splitting `E.gProj (s.sg x) = x`. -/ @[simp, grind =] theorem gProj_sg
    (E : RBLieAbelianExtension T tau) (s : RBLieSection E) (x : g) : E.gProj (s.sg x) = x :=
  LinearMap.congr_fun s.gProj_comp_sg x
/-- View `s : RBLieSection E` as a relative Rota--Baxter section `(s.sg, s.sg)`. -/
def toRelRBSection {E : RBLieAbelianExtension T tau} (s : RBLieSection E) :
    RelRBSection E.toRelRBExtension where
  sg := s.sg; sV := s.sg; gProj_comp_sg := s.gProj_comp_sg; vProj_comp_sV := s.gProj_comp_sg
/-- Any abelian extension over a projective `R`-module `g` admits a linear section. -/
theorem nonempty [Module.Projective R g] (E : RBLieAbelianExtension T tau) :
    Nonempty (RBLieSection E) :=
  let ⟨sg, hsg⟩ := LinearMap.exists_rightInverse_of_surjective E.gProj.toLinearMap
    (LinearMap.range_eq_top.mpr E.gProj_surjective)
  ⟨⟨sg, hsg⟩⟩
/-- Existence of a section `s` satisfying `E.gProj ∘ₗ s.sg = LinearMap.id` for projective `g`. -/
theorem exists_section [Module.Projective R g] (E : RBLieAbelianExtension T tau) :
    ∃ s : RBLieSection E, E.gProj.toLinearMap ∘ₗ s.sg = LinearMap.id :=
  let ⟨s⟩ := nonempty E; ⟨s, s.gProj_comp_sg⟩
end RBLieSection

section InducedRepAndCocycle
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type u} {g h : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [IsLieAbelian h] {T : g →ₗ[R] g} {tau : h →ₗ[R] h}
section
variable {E : RBLieAbelianExtension T tau} (s : RBLieSection E)
/-- The `g`-representation `ρ_h : g →ₗ⁅R⁆ Module.End R h` induced by `s`. -/
noncomputable def RBLieSection.indRhoH : g →ₗ⁅R⁆ Module.End R h := s.toRelRBSection.indRhoH
/-- Defining identity `E.gIncl (s.indRhoH x α) = ⁅s.sg x, E.gIncl α⁆`. -/ @[simp, grind =] theorem
    RBLieSection.gIncl_indRhoH (x : g) (α : h) :
    E.gIncl (s.indRhoH x α) = ⁅s.sg x, E.gIncl α⁆ := s.toRelRBSection.gIncl_indRhoH x α
/-- The `g`-Lie module structure on `h` induced by a section `s`. -/
abbrev InducedRBLieMod : Type v := InducedLieMod s.indRhoH
/-- Endomorphism `tau` transported to `InducedRBLieMod s`. -/
noncomputable def RBLieSection.inducedTau : InducedRBLieMod s →ₗ[R] InducedRBLieMod s :=
  (InducedLieMod.ofLinearEquiv s.indRhoH).toLinearMap ∘ₗ tau ∘ₗ
    (InducedLieMod.ofLinearEquiv s.indRhoH).symm.toLinearMap
/-- Underlying value of `s.inducedTau α`. -/ @[simp, grind =] theorem
    RBLieSection.inducedTau_val (α : InducedRBLieMod s) : (s.inducedTau α).val = tau α.val := by
  simp [inducedTau, InducedLieMod.ofLinearEquiv_val, InducedLieMod.ofLinearEquiv_symm_apply]
/-- `(InducedRBLieMod s, s.inducedTau)` is a Rota--Baxter Lie representation of `(g, T)`. -/
theorem RBLieSection.isLieRotaBaxterRep_induced : IsLieRotaBaxterRep T s.inducedTau where
  map_lie_rb_tau x α := by
    ext; have htau := s.toRelRBSection.indRhoH_T_tau x α.val
    have hH : s.toRelRBSection.indRhoH = s.indRhoH := rfl
    have hW : s.toRelRBSection.indRhoW = s.indRhoH := by
      ext y β; exact E.gIncl_injective
        ((s.toRelRBSection.vIncl_indRhoW y β).trans (s.gIncl_indRhoH y β).symm)
    have hmu : ∀ y β, s.toRelRBSection.indMu y β = s.indRhoH y β := fun y β ↦ by
      apply E.gIncl_injective; have hm := s.toRelRBSection.vIncl_indMu y β
      change E.gIncl (s.toRelRBSection.indMu y β) = -⁅E.gIncl β, s.sg y⁆ at hm
      rw [← lie_skew (E.gIncl β), neg_neg] at hm; exact hm.trans (s.gIncl_indRhoH y β).symm
    rw [hH, hW, hmu] at htau
    simpa only [InducedLieMod.add_val, InducedLieMod.lie_val, inducedTau_val] using htau
end
/-- Section-independence of `indRhoH`. -/ theorem RBLieSection.indRhoH_eq
    {E : RBLieAbelianExtension T tau} (s₁ s₂ : RBLieSection E) : s₁.indRhoH = s₂.indRhoH :=
  RelRBSection.indRhoH_eq s₁.toRelRBSection s₂.toRelRBSection
/-- Section-free predicate: `E` induces the fixed `g`-Lie module structure on `h`. -/
def RBLieAbelianExtension.InducesRep [LieRingModule g h] (E : RBLieAbelianExtension T tau) :
    Prop := ∀ (z : E.gHat) (α : h), ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆
/-- Definitional characterization of `InducesRep`. -/ theorem RBLieAbelianExtension.inducesRep_def
    [LieRingModule g h] (E : RBLieAbelianExtension T tau) :
    E.InducesRep ↔ ∀ (z : E.gHat) (α : h), ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆ := Iff.rfl
/-- Simplification lemma for `InducesRep`. -/ @[simp, grind =] theorem
    RBLieAbelianExtension.inducesRep_iff [LieRingModule g h] (E : RBLieAbelianExtension T tau) :
    E.InducesRep ↔ ∀ (z : E.gHat) (α : h), ⁅z, E.gIncl α⁆ = E.gIncl ⁅E.gProj z, α⁆ := Iff.rfl
/-- Equivalence between `E.InducesRep` and `E.toRelRBExtension.InducesRep (toEnd R g h)`. -/
theorem RBLieAbelianExtension.inducesRep_iff_toRelRBExtension [LieRingModule g h]
    [LieModule R g h] (E : RBLieAbelianExtension T tau) :
    E.InducesRep ↔ E.toRelRBExtension.InducesRep (LieModule.toEnd R g h) := by
  rw [inducesRep_iff, RelRBExtension.inducesRep_iff]; dsimp only [toRelRBExtension]
  refine ⟨fun h ↦ ⟨h, h, fun α z ↦ ?_⟩, fun ⟨h, _, _⟩ ↦ h⟩
  change ⁅E.gIncl α, z⁆ = -E.gIncl ⁅E.gProj z, α⁆; rw [← lie_skew (E.gIncl α) z, h z α]
/-- Section-level characterization of `E.InducesRep`. -/
theorem RBLieAbelianExtension.inducesRep_iff_section [LieRingModule g h]
    (E : RBLieAbelianExtension T tau) (s : RBLieSection E) :
    E.InducesRep ↔ ∀ (x : g) (α : h), s.indRhoH x α = ⁅x, α⁆ := by
  refine ⟨fun h x α ↦ E.gIncl_injective (by rw [s.gIncl_indRhoH, h, s.gProj_sg]), fun hs z α ↦ ?_⟩
  have hz : E.gProj (z - s.sg (E.gProj z)) = 0 := by rw [map_sub, s.gProj_sg, sub_self]
  nth_rw 1 [show z = s.sg (E.gProj z) + E.gIncl (E.liftH _ hz) by rw [E.gIncl_liftH]; abel]
  rw [add_lie, ← s.gIncl_indRhoH, hs, ← LieHom.map_lie, trivial_lie_zero h h, map_zero, add_zero]

namespace RBLieSection
section
variable {E : RBLieAbelianExtension T tau} (s : RBLieSection E)
/-- Lie-algebra `2`-cochain `ω ∈ Hom(⋀² g, h)` attached to `s`. -/
noncomputable def cocycleOmega : g [⋀^Fin 2]→ₗ[R] h := s.toRelRBSection.cocycleOmega
/-- Defining identity `E.gIncl (s.cocycleOmega ![x, y]) = ⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆`. -/
@[simp, grind =] theorem gIncl_cocycleOmega (x y : g) :
    E.gIncl (s.cocycleOmega ![x, y]) = ⁅s.sg x, s.sg y⁆ - s.sg ⁅x, y⁆ :=
  s.toRelRBSection.gIncl_cocycleOmega x y
/-- Operator `2`-cochain `χ ∈ Hom(g, h)` attached to `s`. -/
noncomputable def cocycleChi : g [⋀^Fin 1]→ₗ[R] h := s.toRelRBSection.cocycleChi
/-- Defining identity `E.gIncl (s.cocycleChi ![x]) = E.THat (s.sg x) - s.sg (T x)`. -/
@[simp, grind =] theorem gIncl_cocycleChi (x : g) :
    E.gIncl (s.cocycleChi ![x]) = E.THat (s.sg x) - s.sg (T x) :=
  s.toRelRBSection.gIncl_cocycleChi x
/-- Degree-`2` Rota--Baxter cochain `(ω, χ)` attached to `s`. -/
noncomputable def twoCochain : rbCochain R g h 2 := (s.cocycleOmega, s.cocycleChi)
/-- First component of `s.twoCochain`. -/ @[simp, grind =] theorem twoCochain_fst :
    s.twoCochain.1 = s.cocycleOmega := by rfl
/-- Second component of `s.twoCochain`. -/ @[simp, grind =] theorem twoCochain_snd :
    s.twoCochain.2 = s.cocycleChi := by rfl
/-- Under `rbCochainIncl`, `s.twoCochain` agrees with `s.toRelRBSection.twoCochain`. -/
theorem rbCochainIncl_twoCochain :
    rbCochainIncl T tau 2 s.twoCochain = s.toRelRBSection.twoCochain := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [rbCochainIncl_succ_fst_fst, twoCochain_fst, RelRBSection.twoCochain_fst_fst]; rfl
  · ext v y; rw [vec1 v, rbCochainIncl_succ_fst_snd_apply, twoCochain_fst,
      show Fin.snoc ![v 0] y = ![v 0, y] from vec2 _]
    apply E.gIncl_injective; rw [gIncl_cocycleOmega, RelRBSection.twoCochain_fst_snd]
    exact (s.toRelRBSection.vIncl_cocycleVarpi (v 0) y).symm
  · rw [rbCochainIncl_succ_snd, twoCochain_snd, RelRBSection.twoCochain_snd]; rfl
end
section
variable {E : RBLieAbelianExtension T tau} (s₁ s₂ : RBLieSection E)
/-- Difference `1`-cochain attached to `s₁, s₂ : RBLieSection E`. -/ noncomputable def
    diffOneCochain : g →ₗ[R] h :=
  (RelRBSection.diffOneCochain s₁.toRelRBSection s₂.toRelRBSection).1.1
/-- Defining identity `E.gIncl (diffOneCochain s₁ s₂ x) = s₁.sg x - s₂.sg x`. -/ @[simp, grind =]
theorem gIncl_diffOneCochain (x : g) : E.gIncl (diffOneCochain s₁ s₂ x) = s₁.sg x - s₂.sg x :=
  RelRBSection.gIncl_diffOneCochain_fst s₁.toRelRBSection s₂.toRelRBSection x
/-- Under `rbCochainIncl`, `diffOneCochain s₁ s₂` agrees with `RelRBSection.diffOneCochain`. -/
theorem rbCochainIncl_diffOneCochain : rbCochainIncl T tau 1 (diffOneCochain s₁ s₂) =
    RelRBSection.diffOneCochain s₁.toRelRBSection s₂.toRelRBSection := by
  rw [rbCochainIncl_one_apply]; refine Prod.ext (Prod.ext rfl ?_) (Subsingleton.elim _ _)
  ext x; apply E.gIncl_injective; rw [gIncl_diffOneCochain]
  exact (RelRBSection.vIncl_diffOneCochain_snd s₁.toRelRBSection s₂.toRelRBSection x).symm
end
section
variable [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [LieRingModule g h] [LieModule R g h]
  [IsLieRotaBaxterRep T tau] {E : RBLieAbelianExtension T tau}
/-- For `E` inducing `(h, tau)`, `s.twoCochain` lies in `LinearMap.ker (dRB T tau 2)`. -/
theorem twoCochain_mem_ker_dRB (s : RBLieSection E) (hrep : E.InducesRep) :
    s.twoCochain ∈ LinearMap.ker (dRB T tau 2) := by
  rw [LinearMap.mem_ker]; apply rbCochainIncl_injective T tau 3
  rw [map_zero, ← dRelRB_rbCochainIncl, rbCochainIncl_twoCochain]; exact LinearMap.mem_ker.mp
    (s.toRelRBSection.twoCochain_mem_ker_dRelRB ((E.inducesRep_iff_toRelRBExtension).mp hrep))
/-- Changing section shifts `twoCochain` by `dRB T tau 1 (diffOneCochain s₁ s₂)`. -/
theorem twoCochain_sub_eq_dRB (s₁ s₂ : RBLieSection E) (hrep : E.InducesRep) :
    s₁.twoCochain - s₂.twoCochain = dRB T tau 1 (diffOneCochain s₁ s₂) := by
  apply rbCochainIncl_injective T tau 2; rw [map_sub, rbCochainIncl_twoCochain,
    rbCochainIncl_twoCochain, ← dRelRB_rbCochainIncl, rbCochainIncl_diffOneCochain]
  exact s₁.toRelRBSection.twoCochain_sub_eq_dRelRB s₂.toRelRBSection
    ((E.inducesRep_iff_toRelRBExtension).mp hrep)
end
end RBLieSection
end InducedRepAndCocycle

section EquivAndConverse
variable {R : Type u} {g h : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [IsLieAbelian h] {T : g →ₗ[R] g} {tau : h →ₗ[R] h}

/-- An **isomorphism** between abelian extensions `E₁` and `E₂` of `(g, T)` by `(h, tau)`. -/
@[ext] structure RBLieExtEquiv (E₁ E₂ : RBLieAbelianExtension T tau) where
  /-- Underlying Lie isomorphism `E₁.gHat ≃ₗ⁅R⁆ E₂.gHat`. -/ toLieEquiv : E₁.gHat ≃ₗ⁅R⁆ E₂.gHat
  /-- Intertwining `E₂.THat ∘ₗ κ = κ ∘ₗ E₁.THat`. -/
  comp_THat : E₂.THat ∘ₗ toLieEquiv.toLinearEquiv.toLinearMap =
    toLieEquiv.toLinearEquiv.toLinearMap ∘ₗ E₁.THat
  /-- Commutativity `κ ∘ E₁.gIncl = E₂.gIncl`. -/
  comp_incl : toLieEquiv.toLieHom.comp E₁.gIncl = E₂.gIncl
  /-- Commutativity `E₂.gProj ∘ κ = E₁.gProj`. -/
  proj_comp : E₂.gProj.comp toLieEquiv.toLieHom = E₁.gProj

namespace RBLieExtEquiv
section
variable {E₁ E₂ : RBLieAbelianExtension T tau} (e : RBLieExtEquiv E₁ E₂)
/-- Equivariance `e.toLieEquiv (E₁.gIncl α) = E₂.gIncl α`. -/ @[simp, grind =] theorem equiv_gIncl
    (α : h) : e.toLieEquiv (E₁.gIncl α) = E₂.gIncl α := LieHom.congr_fun e.comp_incl α
/-- Equivariance `E₂.gProj (e.toLieEquiv z) = E₁.gProj z`. -/ @[simp, grind =] theorem gProj_equiv
    (z : E₁.gHat) : E₂.gProj (e.toLieEquiv z) = E₁.gProj z := LieHom.congr_fun e.proj_comp z
/-- Intertwining `E₂.THat (e.toLieEquiv z)`. -/ @[simp, grind =] theorem map_THat (z : E₁.gHat) :
    E₂.THat (e.toLieEquiv z) = e.toLieEquiv (E₁.THat z) := LinearMap.congr_fun e.comp_THat z
/-- Inverse isomorphism of `e : RBLieExtEquiv E₁ E₂`. -/ @[symm] def symm :
    RBLieExtEquiv E₂ E₁ :=
  ⟨e.toLieEquiv.symm, LinearMap.ext fun _ ↦ e.toLieEquiv.injective (by simp [← e.map_THat]),
    LieHom.ext fun _ ↦ e.toLieEquiv.injective (by simp),
    LieHom.ext fun z ↦ by simpa using (e.gProj_equiv (e.toLieEquiv.symm z)).symm⟩
/-- Transport `s : RBLieSection E₁` forward along `e`. -/ def mapSection (s : RBLieSection E₁) :
    RBLieSection E₂ where
  sg := e.toLieEquiv.toLinearEquiv.toLinearMap ∘ₗ s.sg; gProj_comp_sg := by ext x; simp
/-- Transporting a section along `e` preserves `twoCochain`. -/ theorem mapSection_twoCochain
    (s : RBLieSection E₁) : (e.mapSection s).twoCochain = s.twoCochain := by
  refine Prod.ext (by
    ext v; rw [vec2 v]; apply E₂.gIncl_injective; rw [RBLieSection.twoCochain_fst,
      RBLieSection.twoCochain_fst, RBLieSection.gIncl_cocycleOmega, ← e.equiv_gIncl,
      RBLieSection.gIncl_cocycleOmega]; simp [mapSection, LieEquiv.map_lie]) (by
    ext v; rw [vec1 v]; apply E₂.gIncl_injective; rw [RBLieSection.twoCochain_snd,
      RBLieSection.twoCochain_snd, RBLieSection.gIncl_cocycleChi, ← e.equiv_gIncl,
      RBLieSection.gIncl_cocycleChi]; simp [mapSection])
end
/-- Identity isomorphism on `E`. -/ def refl (E : RBLieAbelianExtension T tau) :
    RBLieExtEquiv E E := ⟨LieEquiv.refl, rfl, LieHom.ext fun _ ↦ rfl, LieHom.ext fun _ ↦ rfl⟩
/-- Composition of extension isomorphisms. -/ @[trans] def trans
    {E₁ E₂ E₃ : RBLieAbelianExtension T tau} (e₁ : RBLieExtEquiv E₁ E₂)
    (e₂ : RBLieExtEquiv E₂ E₃) : RBLieExtEquiv E₁ E₃ :=
  ⟨e₁.toLieEquiv.trans e₂.toLieEquiv, by ext z; simp, by ext α; simp, by ext z; simp⟩
end RBLieExtEquiv

section ConverseAndIso
variable [RotaBaxter.IsLieRotaBaxterOp (0 : R) T]
  [LieRingModule g h] [LieModule R g h] [IsLieRotaBaxterRep T tau]
private def inclTwoCocycle (c : LinearMap.ker (dRB T tau 2)) :
    LinearMap.ker (dRelRB T tau (LieModule.toEnd R g h) 2) :=
  ⟨rbCochainIncl T tau 2 c.1, by rw [LinearMap.mem_ker, dRelRB_rbCochainIncl,
    LinearMap.mem_ker.mp c.2, map_zero]⟩
private def rbTwistedOp (c : LinearMap.ker (dRB T tau 2)) :
    TwistedLie (inclTwoCocycle c) →ₗ[R] TwistedLie (inclTwoCocycle c) where
  toFun z := ⟨T z.fst, tau z.snd + c.1.2 ![z.fst]⟩
  map_add' z₁ z₂ := TwistedLie.ext (map_add T z₁.fst z₂.fst) (by
    change tau (z₁.snd + z₂.snd) + c.1.2 (Matrix.vecCons (z₁.fst + z₂.fst) Matrix.vecEmpty) = _
    rw [c.1.2.map_vecCons_add, map_add]; simp only [TwistedLie.add_snd]; abel)
  map_smul' r z := TwistedLie.ext (map_smul T r z.fst) (by
    change tau (r • z.snd) + c.1.2 (Matrix.vecCons (r • z.fst) Matrix.vecEmpty) = _
    rw [c.1.2.map_vecCons_smul, map_smul, RingHom.id_apply]; simp [smul_add])
omit [IsLieAbelian h] in
private theorem isLieRotaBaxterOp_rbTwistedOp (c : LinearMap.ker (dRB T tau 2)) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (rbTwistedOp c) where
  map_lie_rotaBaxter z₁ z₂ := by
    have hc := ((mem_ker_dRB_two_iff T tau c.1).mp c.2).2 z₁.fst z₂.fst
    have hTx : ⁅T z₁.fst, T z₂.fst⁆ = T ⁅T z₁.fst, z₂.fst⁆ + T ⁅z₁.fst, T z₂.fst⁆ := by
      simpa [zero_smul, add_zero, map_add] using
        RotaBaxter.IsLieRotaBaxterOp.map_lie_rotaBaxter (wt := (0 : R)) (P := T) z₁.fst z₂.fst
    apply TwistedLie.ext
    · simpa [rbTwistedOp, zero_smul, add_zero, map_add] using hTx
    · have h1 := IsLieRotaBaxterRep.map_lie_rb_tau (T := T) (tau := tau) z₁.fst z₂.snd
      have h2 := IsLieRotaBaxterRep.map_lie_rb_tau (T := T) (tau := tau) z₂.fst z₁.snd
      change ⁅T z₁.fst, tau z₂.snd + c.1.2 ![z₂.fst]⁆ - ⁅T z₂.fst, tau z₁.snd +
          c.1.2 ![z₁.fst]⁆ + (rbCochainIncl T tau 2 c.1).1.1 ![T z₁.fst, T z₂.fst] =
        tau ((⁅T z₁.fst, z₂.snd⁆ - ⁅z₂.fst, tau z₁.snd + c.1.2 ![z₁.fst]⁆ +
            (rbCochainIncl T tau 2 c.1).1.1 ![T z₁.fst, z₂.fst]) + (⁅z₁.fst, tau z₂.snd +
            c.1.2 ![z₂.fst]⁆ - ⁅T z₂.fst, z₁.snd⁆ + (rbCochainIncl T tau 2 c.1).1.1
            ![z₁.fst, T z₂.fst]) + (0 : R) • ⁅z₁, z₂⁆.snd) +
          c.1.2 ![⁅T z₁.fst, z₂.fst⁆ + ⁅z₁.fst, T z₂.fst⁆ + (0 : R) • ⁅z₁.fst, z₂.fst⁆]
      rw [rbCochainIncl_succ_fst_fst T tau 0]; simp only [zero_smul, add_zero, lie_add, map_add,
        map_sub, h1, h2]; rw [← lie_skew (T z₂.fst) z₁.fst, sub_neg_eq_add] at hc
      rw [← sub_eq_zero]; exact Eq.trans (by abel) hc

variable (T tau)
/-- Twisted abelian extension `rbExtOfTwoCocycle T tau c` from a `2`-cocycle `c`. -/
def rbExtOfTwoCocycle (c : LinearMap.ker (dRB T tau 2)) : RBLieAbelianExtension T tau where
  gHat := TwistedLie (inclTwoCocycle c); THat := rbTwistedOp c
  instRBOp := isLieRotaBaxterOp_rbTwistedOp c
  gIncl := (extOfTwoCocycle (inclTwoCocycle c)).gIncl
  gProj := (extOfTwoCocycle (inclTwoCocycle c)).gProj
  gExt := (extOfTwoCocycle (inclTwoCocycle c)).gExt
  incl_comm := LinearMap.ext fun α ↦ TwistedLie.ext (by change T 0 = 0; simp)
    (by change tau α + c.1.2 ![0] = tau α; rw [c.1.2.map_coord_zero 0 rfl, add_zero])
  proj_comm := by ext z; rfl
/-- Canonical section `x ↦ (x, 0)` of `rbExtOfTwoCocycle T tau c`. -/ noncomputable def
    rbExtOfTwoCocycleSection (c : LinearMap.ker (dRB T tau 2)) :
    RBLieSection (rbExtOfTwoCocycle T tau c) :=
  ⟨{ toFun x := (⟨x, 0⟩ : TwistedLie (inclTwoCocycle c)), map_add' _ _ := TwistedLie.ext rfl
       (add_zero (0 : h)).symm, map_smul' r _ := TwistedLie.ext rfl (smul_zero r).symm },
    by ext _; rfl⟩
/-- `rbExtOfTwoCocycle T tau c` induces the `g`-action on `h`. -/ theorem
    rbExtOfTwoCocycle_inducesRep (c : LinearMap.ker (dRB T tau 2)) :
    (rbExtOfTwoCocycle T tau c).InducesRep :=
  (extOfTwoCocycle_inducesRep (inclTwoCocycle c)).lie_gIncl
/-- Recovering `c` from the canonical section `rbExtOfTwoCocycleSection T tau c`. -/
theorem rbExtOfTwoCocycleSection_twoCochain (c : LinearMap.ker (dRB T tau 2)) :
    (rbExtOfTwoCocycleSection T tau c).twoCochain = c.1 := by
  refine Prod.ext (by
    ext v; rw [vec2 v]; apply (rbExtOfTwoCocycle T tau c).gIncl_injective
    rw [RBLieSection.twoCochain_fst, RBLieSection.gIncl_cocycleOmega]
    exact TwistedLie.ext (by change ⁅v 0, v 1⁆ - ⁅v 0, v 1⁆ = 0; simp) (by
      change (⁅v 0, (0 : h)⁆ - ⁅v 1, (0 : h)⁆ + (rbCochainIncl T tau 2 c.1).1.1 ![v 0, v 1]) -
        0 = c.1.1 ![v 0, v 1]; rw [rbCochainIncl_succ_fst_fst]; simp)) (by
    ext v; rw [vec1 v]; apply (rbExtOfTwoCocycle T tau c).gIncl_injective
    rw [RBLieSection.twoCochain_snd, RBLieSection.gIncl_cocycleChi]
    exact TwistedLie.ext (by change T (v 0) - T (v 0) = 0; simp)
      (by change (tau 0 + c.1.2 ![v 0]) - 0 = c.1.2 ![v 0]; simp))

variable {T tau}
/-- Any abelian extension `E` inducing `(h, tau)` with section `s` is isomorphic to
`rbExtOfTwoCocycle T tau ⟨s.twoCochain, s.twoCochain_mem_ker_dRB hrep⟩`. -/
noncomputable def rbEquivExtOfTwoCocycle (E : RBLieAbelianExtension T tau)
    (s : RBLieSection E) (hrep : E.InducesRep) :
    RBLieExtEquiv (rbExtOfTwoCocycle T tau ⟨s.twoCochain, s.twoCochain_mem_ker_dRB hrep⟩) E where
  toLieEquiv :=
    { toFun z := s.sg z.fst + E.gIncl z.snd
      invFun z := ⟨E.gProj z, E.liftH (z - s.sg (E.gProj z)) (by simp)⟩
      left_inv z := TwistedLie.ext (by change E.gProj (s.sg z.fst + E.gIncl z.snd) = z.fst; simp)
        (E.gIncl_injective <| by simp)
      right_inv z := by change s.sg (E.gProj z) + E.gIncl (E.liftH _ _) = z; simp
      map_add' z₁ z₂ := by
        change s.sg (z₁.fst + z₂.fst) + E.gIncl (z₁.snd + z₂.snd) = _; simp [map_add]; abel
      map_smul' r z := by change s.sg (r • z.fst) + E.gIncl (r • z.snd) = _; simp [smul_add]
      map_lie' {z₁ z₂} := by
        have h1 := hrep (s.sg z₁.fst) z₂.snd; have h2 := hrep (s.sg z₂.fst) z₁.snd
        simp only [s.gProj_sg] at h1 h2
        have hkill : ⁅E.gIncl z₁.snd, E.gIncl z₂.snd⁆ = 0 := by
          rw [← LieHom.map_lie, trivial_lie_zero h h, map_zero]
        have hlie : (⁅z₁, z₂⁆).snd = ⁅z₁.fst, z₂.snd⁆ - ⁅z₂.fst, z₁.snd⁆ +
            s.cocycleOmega ![z₁.fst, z₂.fst] := by
          change ⁅z₁.fst, z₂.snd⁆ - ⁅z₂.fst, z₁.snd⁆ +
            (rbCochainIncl T tau 2 s.twoCochain).1.1 ![z₁.fst, z₂.fst] = _
          rw [rbCochainIncl_succ_fst_fst, s.twoCochain_fst]
        change s.sg ⁅z₁.fst, z₂.fst⁆ + E.gIncl (⁅z₁, z₂⁆).snd =
          ⁅s.sg z₁.fst + E.gIncl z₁.snd, s.sg z₂.fst + E.gIncl z₂.snd⁆
        rw [hlie, add_lie, lie_add, lie_add, hkill, add_zero,
          ← lie_skew (E.gIncl z₁.snd) (s.sg z₂.fst)]
        simp only [map_add, map_sub, s.gIncl_cocycleOmega, ← h1, ← h2]; abel }
  comp_THat := LinearMap.ext fun z ↦ by
    change E.THat (s.sg z.fst + E.gIncl z.snd) = s.sg (T z.fst) + E.gIncl (tau z.snd +
      s.cocycleChi ![z.fst]); simp only [map_add, E.incl_map_apply, s.gIncl_cocycleChi]; abel
  comp_incl := LieHom.ext fun α ↦ by change s.sg 0 + E.gIncl α = E.gIncl α; simp
  proj_comp := LieHom.ext fun z ↦ by change E.gProj (s.sg z.fst + E.gIncl z.snd) = z.fst; simp

/-- Cohomologous `2`-cocycles `c` and `c'` yield isomorphic abelian extensions. -/
theorem rbExtOfTwoCocycle_equiv_of_cohomologous {c c' : LinearMap.ker (dRB T tau 2)}
    (b : rbCochain R g h 1) (hb : dRB T tau 1 b = c.1 - c'.1) :
    Nonempty (RBLieExtEquiv (rbExtOfTwoCocycle T tau c) (rbExtOfTwoCocycle T tau c')) := by
  let e : TwistedLie (inclTwoCocycle c) ≃ₗ⁅R⁆ TwistedLie (inclTwoCocycle c') :=
    { toFun z := ⟨z.fst, b z.fst + z.snd⟩, invFun z := ⟨z.fst, -b z.fst + z.snd⟩
      left_inv z := by apply TwistedLie.ext <;> simp
      right_inv z := by apply TwistedLie.ext <;> simp
      map_add' z₁ z₂ := TwistedLie.ext rfl (by change b (z₁.fst + z₂.fst) + (z₁.snd + z₂.snd) =
        (b z₁.fst + z₁.snd) + (b z₂.fst + z₂.snd); rw [map_add]; abel)
      map_smul' r z := TwistedLie.ext rfl (by
        change b (r • z.fst) + r • z.snd = r • (b z.fst + z.snd); rw [map_smul, smul_add])
      map_lie' {z₁ z₂} := TwistedLie.ext rfl (by
        have hce := congrArg (fun d ↦ d.1 ![z₁.fst, z₂.fst]) hb
        rw [dRB_one_fst_apply] at hce; simp only [Prod.fst_sub, sub_apply] at hce
        change b ⁅z₁.fst, z₂.fst⁆ + (⁅z₁.fst, z₂.snd⁆ - ⁅z₂.fst, z₁.snd⁆ +
              (rbCochainIncl T tau 2 c.1).1.1 ![z₁.fst, z₂.fst]) =
            ⁅z₁.fst, b z₂.fst + z₂.snd⁆ - ⁅z₂.fst, b z₁.fst + z₁.snd⁆ +
              (rbCochainIncl T tau 2 c'.1).1.1 ![z₁.fst, z₂.fst]
        rw [rbCochainIncl_succ_fst_fst, rbCochainIncl_succ_fst_fst]
        simp only [lie_add]; rw [eq_comm, ← sub_eq_zero]
        exact Eq.trans (by abel) (sub_eq_zero.mpr hce)) }
  refine ⟨⟨e, LinearMap.ext fun z ↦ TwistedLie.ext rfl (by
      have hT := congrArg (fun d ↦ d.2 ![z.fst]) hb
      rw [dRB_one_snd_apply] at hT; simp only [Prod.snd_sub, sub_apply] at hT
      change tau (b z.fst + z.snd) + c'.1.2 ![z.fst] = b (T z.fst) + (tau z.snd + c.1.2 ![z.fst])
      simp only [map_add]; rw [← sub_eq_zero]; exact Eq.trans (by abel) (sub_eq_zero.mpr hT)),
    LieHom.ext fun α ↦ TwistedLie.ext rfl (by change b 0 + α = α; simp),
    LieHom.ext fun _ ↦ rfl⟩⟩
end ConverseAndIso
end EquivAndConverse

section Classification
variable {R : Type u} {g h : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [LieRing h] [LieAlgebra R h] [IsLieAbelian h] [LieRingModule g h] [LieModule R g h]
  (T : g →ₗ[R] g) (tau : h →ₗ[R] h)
/-- A **split abelian extension** of `(g, T)` by `(h, tau)` inducing the `g`-action on `h`. -/
structure SplitRBLieAbelianExt : Type (max u (v + 1)) where
  /-- Underlying abelian extension `E`. -/ toExt : RBLieAbelianExtension T tau
  /-- Proof that `toExt` induces the `g`-action on `h`. -/ inducesRep : toExt.InducesRep
  /-- Existence of a linear section of `toExt`. -/ hasSection : Nonempty (RBLieSection toExt)
/-- An **abelian extension** of `(g, T)` by `(h, tau)` inducing the `g`-action on `h`. -/
structure RBLieAbelianExt : Type (max u (v + 1)) where
  /-- Underlying abelian extension `E`. -/ toExt : RBLieAbelianExtension T tau
  /-- Proof that `toExt` induces the `g`-action on `h`. -/ inducesRep : toExt.InducesRep
/-- Equivalence of `SplitRBLieAbelianExt` via `RBLieExtEquiv`. -/ def splitRBLieAbelianExtSetoid :
    Setoid (SplitRBLieAbelianExt T tau) :=
  ⟨fun E₁ E₂ ↦ Nonempty (RBLieExtEquiv E₁.toExt E₂.toExt),
    ⟨fun E ↦ ⟨.refl E.toExt⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨a⟩ ⟨b⟩ ↦ ⟨a.trans b⟩⟩⟩
/-- Equivalence of `RBLieAbelianExt` via `RBLieExtEquiv`. -/ def rbAbelianExtSetoid :
    Setoid (RBLieAbelianExt T tau) :=
  ⟨fun E₁ E₂ ↦ Nonempty (RBLieExtEquiv E₁.toExt E₂.toExt),
    ⟨fun E ↦ ⟨.refl E.toExt⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨a⟩ ⟨b⟩ ↦ ⟨a.trans b⟩⟩⟩
variable [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau]

/-- **Classification theorem for split abelian extensions** over any commutative ring `R`:
isomorphism classes correspond to `ker (dRB T tau 2) ⧸ range (dRB T tau 1)`. -/
noncomputable def splitRBLieAbelianExtEquivQuotient :
    Quotient (splitRBLieAbelianExtSetoid T tau) ≃ (LinearMap.ker (dRB T tau 2) ⧸
      LinearMap.range ((dRB T tau 1).codRestrict (LinearMap.ker (dRB T tau 2))
        (dRB_dRB T tau 1))) where
  toFun := Quotient.lift (fun E ↦ let s := Classical.choice E.hasSection
      Submodule.Quotient.mk ⟨s.twoCochain, s.twoCochain_mem_ker_dRB E.inducesRep⟩)
    fun E₁ E₂ ⟨e⟩ ↦ by
      dsimp only; rw [rbCohomologyQuotientMk_eq_iff]
      refine ⟨RBLieSection.diffOneCochain (e.mapSection (Classical.choice E₁.hasSection))
        (Classical.choice E₂.hasSection), ?_⟩
      rw [← RBLieSection.twoCochain_sub_eq_dRB _ _ E₂.inducesRep, e.mapSection_twoCochain]
  invFun := Quotient.lift (fun c : LinearMap.ker (dRB T tau 2) ↦
      Quotient.mk (splitRBLieAbelianExtSetoid T tau) ⟨rbExtOfTwoCocycle T tau c,
        rbExtOfTwoCocycle_inducesRep T tau c, ⟨rbExtOfTwoCocycleSection T tau c⟩⟩)
    fun c c' hcc' ↦ by
      obtain ⟨b, hb⟩ := (rbCohomologyQuotientMk_eq_iff T tau c c').mp (Quotient.sound hcc')
      exact Quotient.sound (rbExtOfTwoCocycle_equiv_of_cohomologous b hb)
  left_inv := Quotient.ind fun E ↦ Quotient.sound
    ⟨rbEquivExtOfTwoCocycle E.toExt (Classical.choice E.hasSection) E.inducesRep⟩
  right_inv := Quotient.ind fun c ↦ by
    let s₀ := Classical.choice ⟨rbExtOfTwoCocycleSection T tau c⟩
    change Submodule.Quotient.mk ⟨s₀.twoCochain, _⟩ = Submodule.Quotient.mk c
    rw [rbCohomologyQuotientMk_eq_iff]
    refine ⟨RBLieSection.diffOneCochain s₀ (rbExtOfTwoCocycleSection T tau c), ?_⟩
    rw [← RBLieSection.twoCochain_sub_eq_dRB _ _ (rbExtOfTwoCocycle_inducesRep T tau c),
      rbExtOfTwoCocycleSection_twoCochain]
/-- **Classification theorem for split abelian extensions** against `rbCohomology T tau 2`. -/
noncomputable def splitRBLieAbelianExtEquivSecondCohomology :
    Quotient (splitRBLieAbelianExtSetoid T tau) ≃ rbCohomology T tau 2 :=
  (splitRBLieAbelianExtEquivQuotient T tau).trans (rbCohomologyEquivQuotient T tau 1).symm.toEquiv
/-- Equivalence between `RBLieAbelianExt` and `SplitRBLieAbelianExt` for projective `g`. -/
noncomputable def rbAbelianExtEquivSplit [Module.Projective R g] :
    Quotient (rbAbelianExtSetoid T tau) ≃ Quotient (splitRBLieAbelianExtSetoid T tau) where
  toFun := Quotient.lift (fun E ↦ Quotient.mk (splitRBLieAbelianExtSetoid T tau)
    ⟨E.toExt, E.inducesRep, RBLieSection.nonempty E.toExt⟩) fun _ _ h ↦ Quotient.sound h
  invFun := Quotient.lift (fun E ↦ Quotient.mk (rbAbelianExtSetoid T tau)
    ⟨E.toExt, E.inducesRep⟩) fun _ _ h ↦ Quotient.sound h
  left_inv := Quotient.ind fun _ ↦ rfl; right_inv := Quotient.ind fun _ ↦ rfl
/-- **Classification theorem for abelian extensions** over projective `g` against
`ker (dRB T tau 2) ⧸ range (dRB T tau 1)`. -/
noncomputable def rbAbelianExtEquivQuotient [Module.Projective R g] :
    Quotient (rbAbelianExtSetoid T tau) ≃ (LinearMap.ker (dRB T tau 2) ⧸
      LinearMap.range ((dRB T tau 1).codRestrict (LinearMap.ker (dRB T tau 2))
        (dRB_dRB T tau 1))) :=
  (rbAbelianExtEquivSplit T tau).trans (splitRBLieAbelianExtEquivQuotient T tau)
/-- **Classification theorem for abelian extensions**: when `g` is projective (in particular,
over any field), isomorphism classes are in bijection with `rbCohomology T tau 2`. -/
noncomputable def rbAbelianExtEquivSecondCohomology [Module.Projective R g] :
    Quotient (rbAbelianExtSetoid T tau) ≃ rbCohomology T tau 2 :=
  (rbAbelianExtEquivQuotient T tau).trans (rbCohomologyEquivQuotient T tau 1).symm.toEquiv

end Classification
end AbelianExtensions

/-! ### 2. Rota--Baxter Lie 2-Algebras and Skeletal Classification -/

section RotaBaxterLieTwo
open LieTwoAlgebra (SkeletalZero SkeletalOne ofSkeletalZero ofSkeletalOne
  l21Right_apply adjointRep_f1 adjointRep_f2 adjointF2_apply)
section DefAndCharacterization
variable {R g0 g1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]

/-- A **Rota--Baxter operator** `Θ = (T₀, T₁, T₂)` on a Lie 2-algebra `G` is a relative
Rota--Baxter operator on `G` with respect to `G.adjointRep`. -/
abbrev RBLieTwoOp (G : LieTwoAlgebra R g0 g1) := RelRBOpLieTwo G G.adjointRep
/-- Characterization of `RelRBOpLieTwo.op_zero` for `G.adjointRep`. -/
theorem rbLieTwo_op_zero_iff (G : LieTwoAlgebra R g0 g1) (T0 : g0 →ₗ[R] g0)
    (T2 : g0 [⋀^Fin 2]→ₗ[R] g1) :
    (∀ x y : g0, T0 ((G.adjointRep.f0 (T0 x)).1.1 y - (G.adjointRep.f0 (T0 y)).1.1 x) -
        G.l20 (T0 x) (T0 y) = G.d (T2 ![x, y])) ↔
      ∀ x y : g0, T0 (G.l20 (T0 x) y - G.l20 (T0 y) x) - G.l20 (T0 x) (T0 y) =
        G.d (T2 ![x, y]) := Iff.rfl
/-- Characterization of `RelRBOpLieTwo.op_mixed` for `G.adjointRep`. -/
theorem rbLieTwo_op_mixed_iff (G : LieTwoAlgebra R g0 g1) (T0 : g0 →ₗ[R] g0) (T1 : g1 →ₗ[R] g1)
    (T2 : g0 [⋀^Fin 2]→ₗ[R] g1) :
    (∀ (α : g1) (x : g0), T1 (G.adjointRep.f1 (T1 α) x - (G.adjointRep.f0 (T0 x)).1.2 α) -
        G.l21Right (T1 α) (T0 x) = T2 ![G.d α, x]) ↔
      ∀ (α : g1) (x : g0), T1 (G.l21Right (T1 α) x - G.l21 (T0 x) α) -
        G.l21Right (T1 α) (T0 x) = T2 ![G.d α, x] := Iff.rfl
/-- Characterization of `RelRBOpLieTwo.op_three` for `G.adjointRep`. -/
theorem rbLieTwo_op_three_iff (G : LieTwoAlgebra R g0 g1) (T0 : g0 →ₗ[R] g0) (T1 : g1 →ₗ[R] g1)
    (T2 : g0 [⋀^Fin 2]→ₗ[R] g1) :
    (∀ x₁ x₂ x₃ : g0, (G.l21 (T0 x₁) (T2 ![x₂, x₃]) +
          T2 ![x₃, (G.adjointRep.f0 (T0 x₁)).1.1 x₂ - (G.adjointRep.f0 (T0 x₂)).1.1 x₁] +
          T1 (G.adjointRep.f1 (T2 ![x₂, x₃]) x₁ + G.adjointRep.f2 ![T0 x₂, T0 x₃] x₁)) +
        (G.l21 (T0 x₂) (T2 ![x₃, x₁]) +
          T2 ![x₁, (G.adjointRep.f0 (T0 x₂)).1.1 x₃ - (G.adjointRep.f0 (T0 x₃)).1.1 x₂] +
          T1 (G.adjointRep.f1 (T2 ![x₃, x₁]) x₂ + G.adjointRep.f2 ![T0 x₃, T0 x₁] x₂)) +
        (G.l21 (T0 x₃) (T2 ![x₁, x₂]) +
          T2 ![x₂, (G.adjointRep.f0 (T0 x₃)).1.1 x₁ - (G.adjointRep.f0 (T0 x₁)).1.1 x₃] +
          T1 (G.adjointRep.f1 (T2 ![x₁, x₂]) x₃ + G.adjointRep.f2 ![T0 x₁, T0 x₂] x₃)) +
        G.l3 ![T0 x₁, T0 x₂, T0 x₃] = 0) ↔
      ∀ x₁ x₂ x₃ : g0,
        (G.l21 (T0 x₁) (T2 ![x₂, x₃]) + T2 ![x₃, G.l20 (T0 x₁) x₂ - G.l20 (T0 x₂) x₁] +
          T1 (G.l21Right (T2 ![x₂, x₃]) x₁ - G.l3 ![T0 x₂, T0 x₃, x₁])) +
        (G.l21 (T0 x₂) (T2 ![x₃, x₁]) + T2 ![x₁, G.l20 (T0 x₂) x₃ - G.l20 (T0 x₃) x₂] +
          T1 (G.l21Right (T2 ![x₃, x₁]) x₂ - G.l3 ![T0 x₃, T0 x₁, x₂])) +
        (G.l21 (T0 x₃) (T2 ![x₁, x₂]) + T2 ![x₂, G.l20 (T0 x₃) x₁ - G.l20 (T0 x₁) x₃] +
          T1 (G.l21Right (T2 ![x₁, x₂]) x₃ - G.l3 ![T0 x₁, T0 x₂, x₃])) +
        G.l3 ![T0 x₁, T0 x₂, T0 x₃] = 0 := by
  simp only [adjointRep_f1, adjointRep_f2, adjointF2_apply, ← sub_eq_add_neg]; rfl
/-- Degree-zero Rota--Baxter identity satisfied by `Θ : RBLieTwoOp G`. -/
theorem RBLieTwoOp.op_zero_eq {G : LieTwoAlgebra R g0 g1} (Θ : RBLieTwoOp G) (x y : g0) :
    Θ.T0 (G.l20 (Θ.T0 x) y - G.l20 (Θ.T0 y) x) - G.l20 (Θ.T0 x) (Θ.T0 y) =
      G.d (Θ.T2 ![x, y]) := (rbLieTwo_op_zero_iff G Θ.T0 Θ.T2).mp Θ.op_zero x y
/-- Mixed Rota--Baxter identity satisfied by `Θ : RBLieTwoOp G`. -/
theorem RBLieTwoOp.op_mixed_eq {G : LieTwoAlgebra R g0 g1} (Θ : RBLieTwoOp G) (α : g1) (x : g0) :
    Θ.T1 (G.l21Right (Θ.T1 α) x - G.l21 (Θ.T0 x) α) - G.l21Right (Θ.T1 α) (Θ.T0 x) =
      Θ.T2 ![G.d α, x] := (rbLieTwo_op_mixed_iff G Θ.T0 Θ.T1 Θ.T2).mp Θ.op_mixed α x
/-- Ternary homotopy Rota--Baxter identity satisfied by `Θ : RBLieTwoOp G`. -/
theorem RBLieTwoOp.op_three_eq {G : LieTwoAlgebra R g0 g1} (Θ : RBLieTwoOp G) (x₁ x₂ x₃ : g0) :
    (G.l21 (Θ.T0 x₁) (Θ.T2 ![x₂, x₃]) + Θ.T2 ![x₃, G.l20 (Θ.T0 x₁) x₂ - G.l20 (Θ.T0 x₂) x₁] +
        Θ.T1 (G.l21Right (Θ.T2 ![x₂, x₃]) x₁ - G.l3 ![Θ.T0 x₂, Θ.T0 x₃, x₁])) +
      (G.l21 (Θ.T0 x₂) (Θ.T2 ![x₃, x₁]) + Θ.T2 ![x₁, G.l20 (Θ.T0 x₂) x₃ - G.l20 (Θ.T0 x₃) x₂] +
        Θ.T1 (G.l21Right (Θ.T2 ![x₃, x₁]) x₂ - G.l3 ![Θ.T0 x₃, Θ.T0 x₁, x₂])) +
      (G.l21 (Θ.T0 x₃) (Θ.T2 ![x₁, x₂]) + Θ.T2 ![x₂, G.l20 (Θ.T0 x₃) x₁ - G.l20 (Θ.T0 x₁) x₃] +
        Θ.T1 (G.l21Right (Θ.T2 ![x₁, x₂]) x₃ - G.l3 ![Θ.T0 x₁, Θ.T0 x₂, x₃])) +
      G.l3 ![Θ.T0 x₁, Θ.T0 x₂, Θ.T0 x₃] = 0 :=
  (rbLieTwo_op_three_iff G Θ.T0 Θ.T1 Θ.T2).mp Θ.op_three x₁ x₂ x₃
end DefAndCharacterization

section SkeletalExtraction
variable {R g0 g1 : Type*} [CommRing R] [AddCommGroup g0] [Module R g0] [AddCommGroup g1]
  [Module R g1] {G : LieTwoAlgebra R g0 g1} (Θ : RBLieTwoOp G)
/-- Degree-zero operator `rbSkeletalT0 Θ : SkeletalZero G →ₗ[R] SkeletalZero G`. -/
def rbSkeletalT0 : SkeletalZero G →ₗ[R] SkeletalZero G :=
  (ofSkeletalZero G).symm.toLinearMap ∘ₗ Θ.T0 ∘ₗ (ofSkeletalZero G).toLinearMap
/-- Pointwise evaluation of `rbSkeletalT0 Θ`. -/ @[simp, grind =] theorem rbSkeletalT0_apply
    (x : SkeletalZero G) : rbSkeletalT0 Θ x = Θ.T0 x := by
  rw [rbSkeletalT0, LinearMap.comp_apply, LinearMap.comp_apply]; simp; rfl
/-- Degree-one operator `rbSkeletalT1 Θ : SkeletalOne G →ₗ[R] SkeletalOne G`. -/
def rbSkeletalT1 : SkeletalOne G →ₗ[R] SkeletalOne G :=
  (ofSkeletalOne G).symm.toLinearMap ∘ₗ Θ.T1 ∘ₗ (ofSkeletalOne G).toLinearMap
/-- Pointwise evaluation of `rbSkeletalT1 Θ`. -/ @[simp, grind =] theorem rbSkeletalT1_apply
    (α : SkeletalOne G) : rbSkeletalT1 Θ α = Θ.T1 α := by
  rw [rbSkeletalT1, LinearMap.comp_apply, LinearMap.comp_apply]; simp; rfl
/-- `(SkeletalZero G, rbSkeletalT0 Θ)` is a weight-`0` Rota--Baxter Lie algebra. -/
theorem isLieRotaBaxterOp_skeletalT0 [G.IsSkeletal] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (rbSkeletalT0 Θ) where
  map_lie_rotaBaxter x y := by
    have h0 := Θ.op_zero_eq x y
    rw [G.d_apply_of_isSkeletal, G.l20_skew (Θ.T0 y) x, sub_neg_eq_add, map_add] at h0
    simp only [rbSkeletalT0_apply, zero_smul, add_zero]
    change G.l20 (Θ.T0 x) (Θ.T0 y) = Θ.T0 (G.l20 (Θ.T0 x) y + G.l20 x (Θ.T0 y))
    rw [map_add]; exact (sub_eq_zero.mp h0).symm
/-- Instance for `isLieRotaBaxterOp_skeletalT0`. -/ instance instIsLieRotaBaxterOpSkeletalT0
    [G.IsSkeletal] : RotaBaxter.IsLieRotaBaxterOp (0 : R) (rbSkeletalT0 Θ) :=
  isLieRotaBaxterOp_skeletalT0 Θ
/-- `(SkeletalOne G, rbSkeletalT1 Θ)` represents `(SkeletalZero G, rbSkeletalT0 Θ)`. -/
theorem isLieRotaBaxterRep_skeletalT1 [G.IsSkeletal] :
    IsLieRotaBaxterRep (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) where
  map_lie_rb_tau x α := by
    let x0 : g0 := x; let α0 : g1 := α; have hm := Θ.op_mixed_eq α0 x0
    have hzero : Θ.T2 ![G.d α0, x0] = 0 := by
      rw [G.d_apply_of_isSkeletal α0]; exact Θ.T2.map_coord_zero 0 rfl
    rw [hzero] at hm; simp only [l21Right_apply, sub_neg_eq_add] at hm
    have heq := eq_neg_of_add_eq_zero_right hm; rw [← map_neg, neg_sub, sub_neg_eq_add,
      map_add] at heq; simp only [rbSkeletalT0_apply, rbSkeletalT1_apply]; exact heq
/-- Instance for `isLieRotaBaxterRep_skeletalT1`. -/ instance instIsLieRotaBaxterRepSkeletalT1
    [G.IsSkeletal] : IsLieRotaBaxterRep (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) :=
  isLieRotaBaxterRep_skeletalT1 Θ
/-- Degree-`3` cochain `(G.l3, -Θ.T2)` extracted from `(G, Θ)`. -/ def rbSkeletalThreeCochain
    [G.IsSkeletal] : rbCochain R (SkeletalZero G) (SkeletalOne G) 3 := (G.l3, -Θ.T2)
/-- First component `(rbSkeletalThreeCochain Θ).1`. -/ @[simp, grind =] theorem
    rbSkeletalThreeCochain_fst [G.IsSkeletal] : (rbSkeletalThreeCochain Θ).1 = G.l3 := by rfl
/-- Second component `(rbSkeletalThreeCochain Θ).2`. -/ @[simp, grind =] theorem
    rbSkeletalThreeCochain_snd [G.IsSkeletal] : (rbSkeletalThreeCochain Θ).2 = -Θ.T2 := by rfl
/-- `(G.l3, -Θ.T2)` is a `3`-cocycle in `ker (dRB (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) 3)`. -/
theorem rbSkeletalThreeCochain_mem_ker_dRB [G.IsSkeletal] :
    rbSkeletalThreeCochain Θ ∈ LinearMap.ker (dRB (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) 3) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]; refine ⟨?_, ?_⟩
  · rw [dRB_succ_fst, rbSkeletalThreeCochain_fst, G.jacobiator_eq_ce_d]
  · ext v; rw [vec3 v, dRB_three_snd_apply, rbSkeletalThreeCochain_fst,
      rbSkeletalThreeCochain_snd]; simp only [rbSkeletalT0_apply, rbSkeletalT1_apply, zero_apply]
    let x0 : g0 := v 0; let y0 : g0 := v 1; let z0 : g0 := v 2
    have h3 := congrArg Neg.neg (Θ.op_three_eq x0 y0 z0); rw [neg_zero] at h3
    simp only [l21Right_apply] at h3; rw [alt2_swap Θ.T2 x0 z0,
      alt2_swap Θ.T2 (G.l20 (Θ.T0 x0) y0 - G.l20 (Θ.T0 y0) x0) z0,
      alt2_swap Θ.T2 (G.l20 (Θ.T0 y0) z0 - G.l20 (Θ.T0 z0) y0) x0,
      alt2_swap Θ.T2 (G.l20 (Θ.T0 z0) x0 - G.l20 (Θ.T0 x0) z0) y0,
      ← neg_sub (G.l20 (Θ.T0 x0) z0), alt2_neg_left Θ.T2 _ y0,
      alt3_cycle G.l3 x0 (Θ.T0 y0) (Θ.T0 z0), alt3_cycle G.l3 y0 (Θ.T0 z0) (Θ.T0 x0),
      alt3_cycle G.l3 (Θ.T0 x0) y0 (Θ.T0 z0)] at h3
    simp only [(G.l21 _).map_neg, map_neg, map_sub, neg_neg] at h3
    change G.l21 (Θ.T0 x0) ((-Θ.T2) ![y0, z0]) - G.l21 (Θ.T0 y0) ((-Θ.T2) ![x0, z0]) +
        G.l21 (Θ.T0 z0) ((-Θ.T2) ![x0, y0]) - Θ.T1 (G.l21 x0 ((-Θ.T2) ![y0, z0])) +
        Θ.T1 (G.l21 y0 ((-Θ.T2) ![x0, z0])) - Θ.T1 (G.l21 z0 ((-Θ.T2) ![x0, y0])) -
        (-Θ.T2) ![G.l20 (Θ.T0 x0) y0 - G.l20 (Θ.T0 y0) x0, z0] + (-Θ.T2) ![G.l20 (Θ.T0 x0) z0 -
        G.l20 (Θ.T0 z0) x0, y0] - (-Θ.T2) ![G.l20 (Θ.T0 y0) z0 - G.l20 (Θ.T0 z0) y0, x0] -
        G.l3 ![Θ.T0 x0, Θ.T0 y0, Θ.T0 z0] + Θ.T1 (G.l3 ![x0, Θ.T0 y0, Θ.T0 z0]) +
        Θ.T1 (G.l3 ![Θ.T0 x0, y0, Θ.T0 z0]) + Θ.T1 (G.l3 ![Θ.T0 x0, Θ.T0 y0, z0]) = 0
    simp only [neg_apply, map_neg, (G.l21 _).map_neg]; exact Eq.trans (by abel_nf) h3
/-- The `3`-cocycle `(G.l3, -Θ.T2) ∈ ker (dRB (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) 3)`. -/
def rbSkeletalThreeCocycle [G.IsSkeletal] :
    LinearMap.ker (dRB (rbSkeletalT0 Θ) (rbSkeletalT1 Θ) 3) :=
  ⟨rbSkeletalThreeCochain Θ, rbSkeletalThreeCochain_mem_ker_dRB Θ⟩
/-- Underlying cochain of `rbSkeletalThreeCocycle Θ`. -/ @[simp, grind =] theorem
    coe_rbSkeletalThreeCocycle [G.IsSkeletal] :
    (rbSkeletalThreeCocycle Θ : rbCochain R (SkeletalZero G) (SkeletalOne G) 3) =
      rbSkeletalThreeCochain Θ := by rfl
end SkeletalExtraction

section Classification
variable {R g0 g1 : Type*} [CommRing R] [LieRing g0] [LieAlgebra R g0]
  [AddCommGroup g1] [Module R g1] [LieRingModule g0 g1] [LieModule R g0 g1]

section Converse
variable (T0 : g0 →ₗ[R] g0) (T1 : g1 →ₗ[R] g1)
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T0] [IsLieRotaBaxterRep T0 T1]
  (c : LinearMap.ker (dRB T0 T1 3))
private def inclThreeCocycle : LinearMap.ker (dRelRB T0 T1 (LieModule.toEnd R g0 g1) 3) :=
  ⟨rbCochainIncl T0 T1 3 c.1, by rw [LinearMap.mem_ker, dRelRB_rbCochainIncl,
    LinearMap.mem_ker.mp c.2, map_zero]⟩
/-- Skeletal Lie 2-algebra constructed from a Rota--Baxter `3`-cocycle. -/
def ofThreeCocycleRBLieTwo : LieTwoAlgebra R g0 g1 :=
  ofThreeCocycleLieTwo (inclThreeCocycle T0 T1 c)
/-- Every `ofThreeCocycleRBLieTwo T0 T1 c` is skeletal. -/ instance
    instIsSkeletalOfThreeCocycleRBLieTwo : (ofThreeCocycleRBLieTwo T0 T1 c).IsSkeletal :=
  ⟨ofThreeCocycleLieTwo_d (inclThreeCocycle T0 T1 c)⟩
/-- Differential `(ofThreeCocycleRBLieTwo T0 T1 c).d = 0`. -/ @[simp] theorem
    ofThreeCocycleRBLieTwo_d : (ofThreeCocycleRBLieTwo T0 T1 c).d = 0 := ofThreeCocycleLieTwo_d _
/-- Bracket `(ofThreeCocycleRBLieTwo T0 T1 c).l20 x y = ⁅x, y⁆`. -/ @[simp] theorem
    ofThreeCocycleRBLieTwo_l20 (x y : g0) :
    (ofThreeCocycleRBLieTwo T0 T1 c).l20 x y = ⁅x, y⁆ := ofThreeCocycleLieTwo_l20 _ x y
/-- Bracket `(ofThreeCocycleRBLieTwo T0 T1 c).l21 x α = ⁅x, α⁆`. -/ @[simp] theorem
    ofThreeCocycleRBLieTwo_l21 (x : g0) (α : g1) :
    (ofThreeCocycleRBLieTwo T0 T1 c).l21 x α = ⁅x, α⁆ := ofThreeCocycleLieTwo_l21 _ x α
/-- Jacobiator `(ofThreeCocycleRBLieTwo T0 T1 c).l3 = c.1.1`. -/ @[simp] theorem
    ofThreeCocycleRBLieTwo_l3 : (ofThreeCocycleRBLieTwo T0 T1 c).l3 = c.1.1 := by
  change (ofThreeCocycleLieTwo (inclThreeCocycle T0 T1 c)).l3 = c.1.1
  rw [ofThreeCocycleLieTwo_l3]; exact rbCochainIncl_succ_fst_fst T0 T1 1 c.1
/-- Rota--Baxter operator `(T0, T1, -c.1.2)` on `ofThreeCocycleRBLieTwo T0 T1 c`. -/
def ofThreeCocycleRBLieTwoOp : RBLieTwoOp (ofThreeCocycleRBLieTwo T0 T1 c) where
  T0 := T0; T1 := T1; T2 := -c.1.2; chain_comm := by simp
  op_zero u v := by simpa using (ofThreeCocycleRelRBOp (inclThreeCocycle T0 T1 c)).op_zero u v
  op_mixed α x := by
    have hT2 : (inclThreeCocycle T0 T1 c).1.2 = c.1.2 := rbCochainIncl_succ_snd _ _ 1 c.1
    simpa [adjointRep_f1, l21Right_apply, hT2] using
      (ofThreeCocycleRelRBOp (inclThreeCocycle T0 T1 c)).op_mixed α x
  op_three x₁ x₂ x₃ := by
    have h1 : (inclThreeCocycle T0 T1 c).1.1.1 = c.1.1 := rbCochainIncl_succ_fst_fst _ _ 1 c.1
    have h3 : (inclThreeCocycle T0 T1 c).1.2 = c.1.2 := rbCochainIncl_succ_snd _ _ 1 c.1
    have h2 (a b u : g0) : (inclThreeCocycle T0 T1 c).1.1.2 ![a, b] u = c.1.1 ![a, b, u] := by
      change (rbCochainIncl T0 T1 3 c.1).1.2 ![a, b] u = c.1.1 ![a, b, u]
      rw [rbCochainIncl_succ_fst_snd_apply, show Fin.snoc ![a, b] u = ![a, b, u] from vec3 _]
    simpa [adjointRep_f1, adjointRep_f2, adjointF2_apply, l21Right_apply, h1, h2, h3] using
      (ofThreeCocycleRelRBOp (inclThreeCocycle T0 T1 c)).op_three x₁ x₂ x₃
/-- `T₀` of `ofThreeCocycleRBLieTwoOp`. -/ @[simp] theorem ofThreeCocycleRBLieTwoOp_T0 :
    (ofThreeCocycleRBLieTwoOp T0 T1 c).T0 = T0 := by rfl
/-- `T₁` of `ofThreeCocycleRBLieTwoOp`. -/ @[simp] theorem ofThreeCocycleRBLieTwoOp_T1 :
    (ofThreeCocycleRBLieTwoOp T0 T1 c).T1 = T1 := by rfl
/-- `T₂` of `ofThreeCocycleRBLieTwoOp`. -/ @[simp] theorem ofThreeCocycleRBLieTwoOp_T2 :
    (ofThreeCocycleRBLieTwoOp T0 T1 c).T2 = -c.1.2 := by rfl
end Converse

/-- Fiber of skeletal Rota--Baxter Lie 2-algebras `(G, op)` inducing `g0`, `g1`, `T0`, `T1`. -/
structure SkeletalRBLieTwoFiber (T0 : g0 →ₗ[R] g0) (T1 : g1 →ₗ[R] g1) where
  /-- The underlying Lie 2-algebra `G`. -/ G : LieTwoAlgebra R g0 g1
  /-- The underlying Rota--Baxter operator `op` on `G`. -/ op : RBLieTwoOp G
  /-- Skeletal condition `G.d = 0`. -/ d_eq_zero : G.d = 0
  /-- Compatibility of `G.l20` with `⁅·, ·⁆` on `g0`. -/ l20_eq (x y : g0) : G.l20 x y = ⁅x, y⁆
  /-- Compatibility `G.l21` with `⁅·, ·⁆`. -/ l21_eq (x : g0) (α : g1) : G.l21 x α = ⁅x, α⁆
  /-- Compatibility of `op.T0` with `T0`. -/ op_T0_eq : op.T0 = T0
  /-- Compatibility of `op.T1` with `T1`. -/ op_T1_eq : op.T1 = T1
namespace SkeletalRBLieTwoFiber
section ExtAndBridge
variable {T0 : g0 →ₗ[R] g0} {T1 : g1 →ₗ[R] g1}
omit [LieModule R g0 g1] in
/-- The Lie 2-algebra `S.G` of any `S : SkeletalRBLieTwoFiber T0 T1` is skeletal. -/
theorem isSkeletal (S : SkeletalRBLieTwoFiber T0 T1) : S.G.IsSkeletal := ⟨S.d_eq_zero⟩
omit [LieModule R g0 g1] in
/-- Two elements in `SkeletalRBLieTwoFiber T0 T1` are equal iff `G.l3` and `op.T2` coincide. -/
@[ext] theorem ext {S₁ S₂ : SkeletalRBLieTwoFiber T0 T1}
    (hl3 : S₁.G.l3 = S₂.G.l3) (hT2 : S₁.op.T2 = S₂.op.T2) : S₁ = S₂ := by
  have hG : S₁.G = S₂.G := LieTwoAlgebra.ext (S₁.d_eq_zero.trans S₂.d_eq_zero.symm)
    (LinearMap.ext₂ fun x y ↦ (S₁.l20_eq x y).trans (S₂.l20_eq x y).symm)
    (LinearMap.ext₂ fun x α ↦ (S₁.l21_eq x α).trans (S₂.l21_eq x α).symm) hl3
  cases S₁ with | mk G₁ op₁ _ _ _ hT0₁ hT1₁ => cases S₂ with | mk G₂ op₂ _ _ _ hT0₂ hT1₂ =>
    simp only at hG hl3 hT2; subst hG
    have hop : op₁ = op₂ := RelRBOpLieTwo.ext (hT0₁.trans hT0₂.symm) (hT1₁.trans hT1₂.symm) hT2
    subst hop; rfl
private def adjointZeroRep (S : SkeletalRBLieTwoFiber T0 T1) :
    LieTwoRep S.G (0 : g1 →ₗ[R] g0) where
  f0 := { toFun x := ⟨(S.G.l20 x, S.G.l21 x), by simp⟩
          map_add' x y := Subtype.ext <| Prod.ext (S.G.l20.map_add x y) (S.G.l21.map_add x y)
          map_smul' r x := Subtype.ext <| Prod.ext (S.G.l20.map_smul r x) (S.G.l21.map_smul r x) }
  f1 := S.G.l21Right; f2 := S.G.adjointF2
  d_comp _ := by apply Subtype.ext; refine Prod.ext ?_ ?_ <;> ext _ <;> simp [S.d_eq_zero]
  map_l20 x y := by
    have h := Prod.ext_iff.mp (Subtype.ext_iff.mp (S.G.adjointRep.map_l20 x y))
    simp only [adjointRep_f2, TwoTermComplex.endLieTwo_d, TwoTermComplex.coe_endDelta,
      S.d_eq_zero] at h; exact Subtype.ext (Prod.ext h.1 h.2)
  map_l21 x α := by simpa [S.d_eq_zero] using S.G.adjointRep.map_l21 x α
  map_l3 x y z := by simpa using S.G.adjointRep.map_l3 x y z
private def adjointZeroOp (S : SkeletalRBLieTwoFiber T0 T1) :
    RelRBOpLieTwo S.G S.adjointZeroRep where
  T0 := S.op.T0; T1 := S.op.T1; T2 := S.op.T2
  chain_comm := by ext α; change S.G.d (S.op.T1 α) = S.op.T0 0; simp [S.d_eq_zero]
  op_zero := S.op.op_zero; op_three := S.op.op_three
  op_mixed ξ v := by
    have hm := S.op.op_mixed ξ v; rwa [show S.G.d ξ = 0 by simp [S.d_eq_zero]] at hm
/-- Embed `S : SkeletalRBLieTwoFiber T0 T1` into `SkeletalRelRBFiber T0 T1 (toEnd R g0 g1)`. -/
def toSkeletalRelRBFiber (S : SkeletalRBLieTwoFiber T0 T1) :
    SkeletalRelRBFiber T0 T1 (LieModule.toEnd R g0 g1) where
  G := S.G; rep := S.adjointZeroRep; op := S.adjointZeroOp; d_eq_zero := S.d_eq_zero
  l20_eq := S.l20_eq; l21_eq := S.l21_eq; rep_f0_V0 := S.l20_eq; rep_f0_V1 := S.l21_eq
  rep_f1_eq α u := by change S.G.l21Right α u = -⁅u, α⁆; rw [l21Right_apply, S.l21_eq]
  op_T0_eq := S.op_T0_eq; op_T1_eq := S.op_T1_eq
end ExtAndBridge
section Constructor
variable {T0 : g0 →ₗ[R] g0} {T1 : g1 →ₗ[R] g1}
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T0] [IsLieRotaBaxterRep T0 T1]
  (c : LinearMap.ker (dRB T0 T1 3))
/-- Element of `SkeletalRBLieTwoFiber T0 T1` constructed from a `3`-cocycle. -/
def ofThreeCocycle : SkeletalRBLieTwoFiber T0 T1 where
  G := ofThreeCocycleRBLieTwo T0 T1 c; op := ofThreeCocycleRBLieTwoOp T0 T1 c
  d_eq_zero := ofThreeCocycleRBLieTwo_d T0 T1 c; l20_eq := ofThreeCocycleRBLieTwo_l20 T0 T1 c
  l21_eq := ofThreeCocycleRBLieTwo_l21 T0 T1 c; op_T0_eq := ofThreeCocycleRBLieTwoOp_T0 T0 T1 c
  op_T1_eq := ofThreeCocycleRBLieTwoOp_T1 T0 T1 c
/-- Lie 2-algebra of `ofThreeCocycle c`. -/ @[simp] theorem ofThreeCocycle_G :
    (ofThreeCocycle c).G = ofThreeCocycleRBLieTwo T0 T1 c := by rfl
/-- Homotopy of `ofThreeCocycle c`. -/ @[simp] theorem ofThreeCocycle_T2 :
    (ofThreeCocycle c).op.T2 = -c.1.2 := by rfl
end Constructor
end SkeletalRBLieTwoFiber

section Bijection
variable (T0 : g0 →ₗ[R] g0) (T1 : g1 →ₗ[R] g1)
/-- `SkeletalRBLieTwoFiber T0 T1` is in bijection with the subtype of
`SkeletalRelRBFiber T0 T1 (LieModule.toEnd R g0 g1)` satisfying `rep.f2 = G.adjointF2`. -/
def skeletalRBLieTwoFiberEquivSubtype : SkeletalRBLieTwoFiber T0 T1 ≃
    { S : SkeletalRelRBFiber T0 T1 (LieModule.toEnd R g0 g1) // S.rep.f2 = S.G.adjointF2 } where
  toFun S := ⟨S.toSkeletalRelRBFiber, rfl⟩
  invFun := fun ⟨S, hf2⟩ ↦
    { G := S.G, d_eq_zero := S.d_eq_zero, l20_eq := S.l20_eq, l21_eq := S.l21_eq
      op_T0_eq := S.op_T0_eq, op_T1_eq := S.op_T1_eq
      op := { T0 := S.op.T0, T1 := S.op.T1, T2 := S.op.T2
              chain_comm := by
                ext α; change S.G.d (S.op.T1 α) = S.op.T0 (S.G.d α); simp [S.d_eq_zero]
              op_zero u v := by simpa [S.l20_eq, S.rep_f0_V0] using S.op.op_zero u v
              op_mixed α x := by simpa [S.d_eq_zero, S.l21_eq, S.rep_f1_eq, S.rep_f0_V1,
                l21Right_apply] using S.op.op_mixed α x
              op_three x₁ x₂ x₃ := by simpa [S.l20_eq, S.l21_eq, S.rep_f0_V0, S.rep_f1_eq, hf2,
                l21Right_apply] using S.op.op_three x₁ x₂ x₃ } }
  left_inv _ := SkeletalRBLieTwoFiber.ext rfl rfl
  right_inv := fun ⟨_, hf2⟩ ↦ Subtype.ext <| SkeletalRelRBFiber.ext rfl hf2.symm rfl
variable [RotaBaxter.IsLieRotaBaxterOp (0 : R) T0] [IsLieRotaBaxterRep T0 T1]
/-- `rbCochainIncl T0 T1 3` identifies `LinearMap.ker (dRB T0 T1 3)` with the subcomplex slice
inside `LinearMap.ker (dRelRB T0 T1 (LieModule.toEnd R g0 g1) 3)`. -/
noncomputable def kerDRBThreeEquivSubtype : LinearMap.ker (dRB T0 T1 3) ≃ₗ[R]
    Submodule.comap (LinearMap.ker (dRelRB T0 T1 (LieModule.toEnd R g0 g1) 3)).subtype
      (LinearMap.range (rbCochainIncl T0 T1 3)) where
  toFun c := ⟨inclThreeCocycle T0 T1 c, c.1, rfl⟩
  invFun s := ⟨Classical.choose s.2, by
    rw [LinearMap.mem_ker]; apply rbCochainIncl_injective T0 T1 4
    rw [map_zero, ← dRelRB_rbCochainIncl, Classical.choose_spec s.2]
    exact LinearMap.mem_ker.mp s.1.2⟩
  left_inv c := Subtype.ext <| rbCochainIncl_injective T0 T1 3 (Classical.choose_spec
    (⟨c.1, rfl⟩ : (inclThreeCocycle T0 T1 c).1 ∈ LinearMap.range (rbCochainIncl T0 T1 3)))
  right_inv s := Subtype.ext <| Subtype.ext <| Classical.choose_spec s.2
  map_add' _ _ := Subtype.ext <| Subtype.ext <| map_add (rbCochainIncl T0 T1 3) _ _
  map_smul' r _ := Subtype.ext <| Subtype.ext <| map_smul (rbCochainIncl T0 T1 3) r _
/-- **Classification theorem for skeletal Rota--Baxter Lie 2-algebras**:
`SkeletalRBLieTwoFiber T0 T1` is in bijection with `LinearMap.ker (dRB T0 T1 3)`. -/
def skeletalRBLieTwoEquivThreeCocycle :
    SkeletalRBLieTwoFiber T0 T1 ≃ LinearMap.ker (dRB T0 T1 3) where
  toFun S :=
    let cRel := skeletalRelRBLieTwoEquivThreeCocycle T0 T1 _ S.toSkeletalRelRBFiber
    ⟨(S.G.l3, -S.op.T2), by
      rw [LinearMap.mem_ker]; apply rbCochainIncl_injective T0 T1 4
      rw [map_zero, ← dRelRB_rbCochainIncl]
      have hIncl : rbCochainIncl T0 T1 3 (S.G.l3, -S.op.T2) = cRel.1 := by
        have hcRel := coe_skeletalRelRBLieTwoEquivThreeCocycle_apply _ _ _ S.toSkeletalRelRBFiber
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · rw [rbCochainIncl_succ_fst_fst, hcRel]; rfl
        · ext v u; rw [vec2 v, rbCochainIncl_succ_fst_snd_apply,
            show Fin.snoc ![v 0, v 1] u = ![v 0, v 1, u] from vec3 _, hcRel]
          change S.G.l3 ![v 0, v 1, u] = -S.G.adjointF2 ![v 0, v 1] u
          rw [adjointF2_apply, neg_neg]
        · rw [rbCochainIncl_succ_snd, hcRel]; rfl
      rw [hIncl]; exact LinearMap.mem_ker.mp cRel.2⟩
  invFun := SkeletalRBLieTwoFiber.ofThreeCocycle
  left_inv _ := SkeletalRBLieTwoFiber.ext (ofThreeCocycleRBLieTwo_l3 T0 T1 _) (by simp [neg_neg])
  right_inv c := Subtype.ext <| Prod.ext (ofThreeCocycleRBLieTwo_l3 T0 T1 c) (neg_neg c.1.2)
/-- Underlying degree-`3` cochain of `skeletalRBLieTwoEquivThreeCocycle T0 T1 S`. -/
@[grind =]
theorem coe_skeletalRBLieTwoEquivThreeCocycle_apply (S : SkeletalRBLieTwoFiber T0 T1) :
    (skeletalRBLieTwoEquivThreeCocycle T0 T1 S : rbCochain R g0 g1 3) = (S.G.l3, -S.op.T2) :=
  by rfl
/-- Inverse of `skeletalRBLieTwoEquivThreeCocycle T0 T1` is `ofThreeCocycle`. -/ @[grind =]
theorem skeletalRBLieTwoEquivThreeCocycle_symm_apply (c : LinearMap.ker (dRB T0 T1 3)) :
    (skeletalRBLieTwoEquivThreeCocycle T0 T1).symm c = SkeletalRBLieTwoFiber.ofThreeCocycle c :=
  by rfl
end Bijection
end Classification
end RotaBaxterLieTwo
end Papers.arxiv_2108_08294
