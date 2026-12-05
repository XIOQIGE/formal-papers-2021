module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr A. Pypka, "Relationships between the generalized central series of Leibniz algebras",
arXiv:2105.02610 (2021-05-06), https://arxiv.org/abs/2105.02610. Original paper copyright (c)
2021 Aleksandr A. Pypka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.Leibniz.Derivation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Preliminaries on Left Leibniz Algebras and Left-Action Witnesses

Section 1 preliminaries for Aleksandr A. Pypka, *Relationships between the generalized central
series of Leibniz algebras* (`main.tex`, lines 51–70). This module
records the subtraction form of the left Leibniz identity, quotient-codimension comparison between
the `D`-center and the two-sided center, range rank bounds modulo a finite-codimension kernel
submodule, and the semidirect left-action Leibniz algebra
`Papers.arxiv_2105_02610.LeftActionLeibniz R V = R × V`, providing concrete witnesses for
asymmetric left/right center dimensions, non-ideal right centers, and infinite-dimensional
derived ideals at finite left-center codimension.

## Main declarations

- `Papers.arxiv_2105_02610.leibniz_lie_sub`, `Papers.arxiv_2105_02610.leibniz_lie_iff_sub`:
  subtraction form `⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆` of the left Leibniz identity and
  equivalence with the derivation form.
- `Papers.arxiv_2105_02610.finiteDimensional_quotient_center_of_dCenter`,
  `Papers.arxiv_2105_02610.finrank_quotient_center_le_dCenter`: finite-dimensionality and
  dimension bound `finrank F (L ⧸ center F L) ≤ finrank F (L ⧸ dCenter L D hAd)`.
- `Papers.arxiv_2105_02610.finiteDimensional_range_of_le_ker`,
  `Papers.arxiv_2105_02610.finrank_range_le_quotient`: finite-dimensionality and dimension bound
  `finrank F (LinearMap.range f) ≤ finrank F (M ⧸ K)` whenever `K ≤ LinearMap.ker f` has finite
  codimension.
- `Papers.arxiv_2105_02610.LeftActionLeibniz`: left Leibniz algebra structure
  `⁅(a, u), (b, v)⁆ = (0, a • v)` on `R × V` for any `R`-module `V`, with
  `Papers.arxiv_2105_02610.LeftActionLeibniz.leftCenterEquiv`,
  `Papers.arxiv_2105_02610.LeftActionLeibniz.rightCenterEquiv`,
  `Papers.arxiv_2105_02610.LeftActionLeibniz.derivedIdealEquiv`, and
  `Papers.arxiv_2105_02610.LeftActionLeibniz.quotientLeftCenterEquiv`.
- `Papers.arxiv_2105_02610.LeftActionLeibniz.exists_lie_notMem_rightCenter`:
  concrete rational witness on `Papers.arxiv_2105_02610.LeftActionLeibniz ℚ (Fin 2 → ℚ)` showing
  that `rightCenter ℚ L` is not a left ideal of `L`.
- `Papers.arxiv_2105_02610.LeftActionLeibniz.leftCenter_finrank_ne_rightCenter_finrank`:
  concrete rational witness on `Papers.arxiv_2105_02610.LeftActionLeibniz ℚ (Fin 2 → ℚ)` with
  `finrank = 2` for `leftCenter` and `finrank = 1` for `rightCenter`.
- `Papers.arxiv_2105_02610.LeftActionLeibniz.exists_codim_leftCenter_one_infinite_derivedIdeal`:
  concrete rational witness on `Papers.arxiv_2105_02610.LeftActionLeibniz ℚ (ℕ →₀ ℚ)` where
  `L ⧸ leftCenter ℚ L` has dimension `1` while `derivedIdeal ℚ L` is infinite-dimensional.

## Source correspondence

- `main.tex`, Section 1 (line 51):
  `Papers.arxiv_2105_02610.leibniz_lie_sub`, `Papers.arxiv_2105_02610.leibniz_lie_iff_sub`.
- `main.tex`, Section 1 (lines 53–58):
  `Papers.arxiv_2105_02610.LeftActionLeibniz`,
  `Papers.arxiv_2105_02610.LeftActionLeibniz.exists_lie_notMem_rightCenter`,
  `Papers.arxiv_2105_02610.LeftActionLeibniz.leftCenter_finrank_ne_rightCenter_finrank`,
  `Papers.arxiv_2105_02610.LeftActionLeibniz.exists_codim_leftCenter_one_infinite_derivedIdeal`.
- `main.tex`, Section 1 (lines 60–70) and Section 2 (lines 88–89,
  127–129): `Papers.arxiv_2105_02610.finiteDimensional_quotient_center_of_dCenter`,
  `Papers.arxiv_2105_02610.finrank_quotient_center_le_dCenter`,
  `Papers.arxiv_2105_02610.finiteDimensional_range_of_le_ker`,
  `Papers.arxiv_2105_02610.finrank_range_le_quotient`.
-/

public section

universe u v w

namespace Papers.arxiv_2105_02610

open LeftLeibnizAlgebra LeftLeibnizDerivation

/-! ### Subtraction form of the left Leibniz identity -/

/-- Subtraction formulation `⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆` of the left Leibniz
identity in any left Leibniz ring. -/
theorem leibniz_lie_sub {L : Type*} [LeftLeibnizRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  eq_sub_of_add_eq (leibniz_lie x y z).symm

/-- Equivalence between the derivation formulation `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆` and
the subtraction formulation `⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆` on any additive commutative
group equipped with a bracket. -/
theorem leibniz_lie_iff_sub {L : Type*} [AddCommGroup L] [Bracket L L] :
    (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) ↔
      ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
  ⟨fun h x y z ↦ eq_sub_of_add_eq (h x y z).symm,
   fun h x y z ↦ sub_eq_iff_eq_add.mp (h x y z).symm⟩

/-! ### Codimension and linear range bounds -/

section CodimensionBounds

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- If the `D`-center `dCenter L D hAd` has finite codimension in `L`, then the two-sided center
`center F L` also has finite codimension in `L`. -/
theorem finiteDimensional_quotient_center_of_dCenter
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (L ⧸ dCenter L D hAd)] :
    FiniteDimensional F (L ⧸ center F L) :=
  FiniteDimensional.of_surjective
    (Submodule.factor (LeftLeibnizIdeal.toSubmodule_le_toSubmodule.mpr (dCenter_le_center L hAd)))
    (Submodule.factor_surjective _)

/-- Whenever `L ⧸ dCenter L D hAd` is finite-dimensional over `F`, the codimension of `center F L`
is bounded above by the codimension of `dCenter L D hAd`. -/
theorem finrank_quotient_center_le_dCenter
    (D : LieSubalgebra F (LeftLeibnizDerivation F L))
    (hAd : adSubalgebra F L ≤ D)
    [FiniteDimensional F (L ⧸ dCenter L D hAd)] :
    Module.finrank F (L ⧸ center F L) ≤ Module.finrank F (L ⧸ dCenter L D hAd) :=
  LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.factor
      (LeftLeibnizIdeal.toSubmodule_le_toSubmodule.mpr (dCenter_le_center L hAd)))
    (Submodule.factor_surjective _)

end CodimensionBounds

section RangeBounds

variable {F : Type u} {M : Type v} {N : Type w}
variable [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- If a submodule `K ≤ LinearMap.ker f` has finite-dimensional quotient `M ⧸ K`, then
`LinearMap.range f` is finite-dimensional. -/
theorem finiteDimensional_range_of_le_ker (f : M →ₗ[F] N) (K : Submodule F M)
    [FiniteDimensional F (M ⧸ K)] (hK : K ≤ LinearMap.ker f) :
    FiniteDimensional F (LinearMap.range f) := by
  let g : (M ⧸ K) →ₗ[F] LinearMap.range f :=
    (K.liftQ f hK).codRestrict (LinearMap.range f) fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      exact LinearMap.mem_range_self f x
  have hg : Function.Surjective g := fun ⟨_, x, rfl⟩ ↦
    ⟨Submodule.Quotient.mk x, Subtype.ext rfl⟩
  exact FiniteDimensional.of_surjective g hg

/-- If `K ≤ LinearMap.ker f` and `M ⧸ K` is finite-dimensional, then
`Module.finrank F (LinearMap.range f) ≤ Module.finrank F (M ⧸ K)`. -/
theorem finrank_range_le_quotient (f : M →ₗ[F] N) (K : Submodule F M)
    [FiniteDimensional F (M ⧸ K)] (hK : K ≤ LinearMap.ker f) :
    Module.finrank F (LinearMap.range f) ≤ Module.finrank F (M ⧸ K) := by
  let g : (M ⧸ K) →ₗ[F] LinearMap.range f :=
    (K.liftQ f hK).codRestrict (LinearMap.range f) fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      exact LinearMap.mem_range_self f x
  have hg : Function.Surjective g := fun ⟨_, x, rfl⟩ ↦
    ⟨Submodule.Quotient.mk x, Subtype.ext rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hg

end RangeBounds

/-! ### Semidirect left-action Leibniz algebra `LeftActionLeibniz R V` -/

/-- The left Leibniz `R`-algebra on `R × V` attached to an `R`-module `V`, with bracket
`⁅(a, u), (b, v)⁆ = (0, a • v)`. -/
@[expose] def LeftActionLeibniz (R : Type u) (V : Type v) : Type (max u v) := R × V

namespace LeftActionLeibniz

section PairAPI

variable {R : Type u} {V : Type v}

/-- Pair constructor `(a, u)` on `LeftActionLeibniz R V`. -/
@[expose] def mk (a : R) (u : V) : LeftActionLeibniz R V := (a, u)

@[simp] theorem fst_mk (a : R) (u : V) : (mk a u).1 = a := rfl

@[simp] theorem snd_mk (a : R) (u : V) : (mk a u).2 = u := rfl

@[ext] theorem ext {x y : LeftActionLeibniz R V} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y :=
  Prod.ext h₁ h₂

end PairAPI

section ModuleAndAlgebra

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]

/-- Additive commutative group structure on `LeftActionLeibniz R V`. -/
instance instAddCommGroup : AddCommGroup (LeftActionLeibniz R V) :=
  inferInstanceAs (AddCommGroup (R × V))

@[simp] theorem zero_fst : (0 : LeftActionLeibniz R V).1 = 0 := rfl

@[simp] theorem zero_snd : (0 : LeftActionLeibniz R V).2 = 0 := rfl

@[simp] theorem add_fst (x y : LeftActionLeibniz R V) : (x + y).1 = x.1 + y.1 := rfl

@[simp] theorem add_snd (x y : LeftActionLeibniz R V) : (x + y).2 = x.2 + y.2 := rfl

variable [Module R V]

/-- `R`-module structure on `LeftActionLeibniz R V`. -/
instance instModule : Module R (LeftActionLeibniz R V) :=
  inferInstanceAs (Module R (R × V))

/-- Left-action bracket `⁅(a, u), (b, v)⁆ = (0, a • v)` on `LeftActionLeibniz R V`. -/
instance instBracket : Bracket (LeftActionLeibniz R V) (LeftActionLeibniz R V) :=
  ⟨fun x y ↦ (0, x.1 • y.2)⟩

@[simp] theorem smul_fst (r : R) (x : LeftActionLeibniz R V) : (r • x).1 = r * x.1 := rfl

@[simp] theorem smul_snd (r : R) (x : LeftActionLeibniz R V) : (r • x).2 = r • x.2 := rfl

@[simp] theorem fst_lie (x y : LeftActionLeibniz R V) :
    (⁅x, y⁆ : LeftActionLeibniz R V).1 = 0 := rfl

@[simp] theorem snd_lie (x y : LeftActionLeibniz R V) :
    (⁅x, y⁆ : LeftActionLeibniz R V).2 = x.1 • y.2 := rfl

@[simp] theorem mk_lie_mk (a b : R) (u v : V) :
    ⁅mk a u, mk b v⁆ = mk 0 (a • v) := rfl

/-- `LeftLeibnizRing` instance on `LeftActionLeibniz R V`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (LeftActionLeibniz R V) where
  add_lie _ _ _ := Prod.ext (add_zero 0).symm (add_smul _ _ _)
  lie_add _ _ _ := Prod.ext (add_zero 0).symm (smul_add _ _ _)
  leibniz_lie x y z := Prod.ext (add_zero 0).symm <| by
    change x.1 • (y.1 • z.2) = (0 : R) • z.2 + y.1 • (x.1 • z.2)
    rw [zero_smul, zero_add, smul_comm]

/-- `LeftLeibnizAlgebra R` instance on `LeftActionLeibniz R V`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra R (LeftActionLeibniz R V) where
  smul_lie r x y := Prod.ext (smul_zero r).symm (mul_smul r x.1 y.2)
  lie_smul r x y := Prod.ext (smul_zero r).symm (smul_comm x.1 r y.2)

/-- An element of `LeftActionLeibniz R V` lies in `rightCenter` if and only if its `V`-component
is zero (`R × {0}`). -/
theorem mem_rightCenter_iff {x : LeftActionLeibniz R V} :
    x ∈ LeftLeibnizAlgebra.rightCenter R (LeftActionLeibniz R V) ↔ x.2 = 0 := by
  rw [LeftLeibnizAlgebra.mem_rightCenter_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ Prod.ext rfl (by rw [snd_lie, hx, smul_zero]; rfl)⟩
  have h1 := congrArg Prod.snd (hx (mk 1 0))
  simpa using h1

/-- An element of `LeftActionLeibniz R V` lies in `derivedIdeal` if and only if its `R`-component
is zero (`{0} × V`). -/
@[simp] theorem mem_derivedIdeal_iff {x : LeftActionLeibniz R V} :
    x ∈ LeftLeibnizAlgebra.derivedIdeal R (LeftActionLeibniz R V) ↔ x.1 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let kerIdeal : LeftLeibnizIdeal R (LeftActionLeibniz R V) :=
      { toSubmodule := LinearMap.ker (LinearMap.fst R R V)
        lie_mem_left' := fun _ ↦ rfl
        lie_mem_right' := fun _ ↦ rfl }
    have hle : LeftLeibnizAlgebra.derivedIdeal R (LeftActionLeibniz R V) ≤ kerIdeal :=
      LeftLeibnizAlgebra.derivedIdeal_le_iff.mpr fun _ _ ↦ rfl
    exact hle hx
  · have hEq : x = ⁅mk (1 : R) (0 : V), mk (0 : R) x.2⁆ :=
      Prod.ext hx (one_smul R x.2).symm
    rw [hEq]
    exact LeftLeibnizAlgebra.lie_mem_derivedIdeal _ _

variable (R V) in
/-- Linear equivalence `rightCenter R (LeftActionLeibniz R V) ≃ₗ[R] R` projecting onto the first
coordinate. -/
def rightCenterEquiv :
    LeftLeibnizAlgebra.rightCenter R (LeftActionLeibniz R V) ≃ₗ[R] R where
  toFun x := x.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨mk r 0, mem_rightCenter_iff.mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (mem_rightCenter_iff.mp x.2).symm)
  right_inv _ := rfl

@[simp] theorem rightCenterEquiv_apply
    (x : LeftLeibnizAlgebra.rightCenter R (LeftActionLeibniz R V)) :
    rightCenterEquiv R V x = x.1.1 := by rfl

@[simp] theorem rightCenterEquiv_symm_apply (r : R) :
    ((rightCenterEquiv R V).symm r : LeftActionLeibniz R V) = mk r 0 := by rfl

variable (R V) in
/-- Linear equivalence `derivedIdeal R (LeftActionLeibniz R V) ≃ₗ[R] V` projecting onto the second
coordinate. -/
def derivedIdealEquiv :
    LeftLeibnizAlgebra.derivedIdeal R (LeftActionLeibniz R V) ≃ₗ[R] V where
  toFun x := x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨mk 0 v, mem_derivedIdeal_iff.mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext (mem_derivedIdeal_iff.mp x.2).symm rfl)
  right_inv _ := rfl

@[simp] theorem derivedIdealEquiv_apply
    (x : LeftLeibnizAlgebra.derivedIdeal R (LeftActionLeibniz R V)) :
    derivedIdealEquiv R V x = x.1.2 := by rfl

@[simp] theorem derivedIdealEquiv_symm_apply (v : V) :
    ((derivedIdealEquiv R V).symm v : LeftActionLeibniz R V) = mk 0 v := by rfl

end ModuleAndAlgebra

section FieldCenter

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Over a field `F`, the right center of `LeftActionLeibniz F V` has dimension `1`. -/
theorem finrank_rightCenter :
    Module.finrank F (LeftLeibnizAlgebra.rightCenter F (LeftActionLeibniz F V)) = 1 :=
  (rightCenterEquiv F V).finrank_eq.trans (Module.finrank_self F)

variable [Nontrivial V]

/-- Over a field `F` with nontrivial `V`, an element of `LeftActionLeibniz F V` lies in
`leftCenter` if and only if its `F`-component is zero (`{0} × V`). -/
theorem mem_leftCenter_iff {x : LeftActionLeibniz F V} :
    x ∈ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V) ↔ x.1 = 0 := by
  rw [LeftLeibnizAlgebra.mem_leftCenter_iff]
  refine ⟨fun hx ↦ ?_, fun hx y ↦ Prod.ext rfl (by rw [snd_lie, hx, zero_smul]; rfl)⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have h0 : x.1 • v₀ = 0 := congrArg Prod.snd (hx (mk 0 v₀))
  exact (smul_eq_zero.mp h0).resolve_right hv₀

/-- Over a field `F` with nontrivial `V`, the left center and derived ideal of
`LeftActionLeibniz F V` coincide (`{0} × V`). -/
theorem leftCenter_eq_derivedIdeal :
    LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V) =
      LeftLeibnizAlgebra.derivedIdeal F (LeftActionLeibniz F V) := by
  ext x
  rw [mem_leftCenter_iff, mem_derivedIdeal_iff]

variable (F V) in
/-- Linear equivalence `leftCenter F (LeftActionLeibniz F V) ≃ₗ[F] V` when `V` is nontrivial. -/
def leftCenterEquiv :
    LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V) ≃ₗ[F] V where
  toFun x := x.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨mk 0 v, mem_leftCenter_iff.mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext (mem_leftCenter_iff.mp x.2).symm rfl)
  right_inv _ := rfl

@[simp] theorem leftCenterEquiv_apply
    (x : LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) :
    leftCenterEquiv F V x = x.1.2 := by rfl

@[simp] theorem leftCenterEquiv_symm_apply (v : V) :
    ((leftCenterEquiv F V).symm v : LeftActionLeibniz F V) = mk 0 v := by rfl

variable (F V) in
/-- Linear equivalence `(LeftActionLeibniz F V ⧸ leftCenter F (LeftActionLeibniz F V)) ≃ₗ[F] F`
induced by first-coordinate projection when `V` is nontrivial. -/
def quotientLeftCenterEquiv :
    (LeftActionLeibniz F V ⧸ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) ≃ₗ[F] F :=
  let fstMap : LeftActionLeibniz F V →ₗ[F] F := LinearMap.fst F F V
  let fwd :
      (LeftActionLeibniz F V ⧸ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) →ₗ[F] F :=
    (LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)).toSubmodule.liftQ fstMap
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        exact mem_leftCenter_iff.mp hx
  let inv :
      F →ₗ[F] (LeftActionLeibniz F V ⧸ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) :=
    ((LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)).toSubmodule.mkQ).comp
      (LinearMap.inl F F V)
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun _ ↦ rfl)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      change Submodule.Quotient.mk (mk x.1 0) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, LeftLeibnizIdeal.mem_toSubmodule, mem_leftCenter_iff]
      exact sub_self x.1)

@[simp] theorem quotientLeftCenterEquiv_mk (x : LeftActionLeibniz F V) :
    quotientLeftCenterEquiv F V (Submodule.Quotient.mk x) = x.1 := by rfl

@[simp] theorem quotientLeftCenterEquiv_symm_apply (r : F) :
    (quotientLeftCenterEquiv F V).symm r = Submodule.Quotient.mk (mk r 0) := by rfl

/-- Over a field `F` with nontrivial `V`, `LeftActionLeibniz F V ⧸ leftCenter` is
finite-dimensional. -/
instance instFiniteDimensionalQuotientLeftCenter :
    FiniteDimensional F
      (LeftActionLeibniz F V ⧸ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) :=
  (quotientLeftCenterEquiv F V).symm.finiteDimensional

/-- Over a field `F` with nontrivial `V`, `LeftActionLeibniz F V ⧸ leftCenter` has dimension `1`. -/
theorem finrank_quotient_leftCenter :
    Module.finrank F
      (LeftActionLeibniz F V ⧸ LeftLeibnizAlgebra.leftCenter F (LeftActionLeibniz F V)) = 1 :=
  (quotientLeftCenterEquiv F V).finrank_eq.trans (Module.finrank_self F)

end FieldCenter

section ConcreteWitnesses

/-- Concrete witness on `L = LeftActionLeibniz ℚ (Fin 2 → ℚ)` where the left center has dimension
`2` while the right center has dimension `1`, so their dimensions are distinct. -/
theorem leftCenter_finrank_ne_rightCenter_finrank :
    Module.finrank ℚ (LeftLeibnizAlgebra.leftCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) = 2 ∧
      Module.finrank ℚ (LeftLeibnizAlgebra.rightCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) = 1 ∧
      Module.finrank ℚ (LeftLeibnizAlgebra.leftCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) ≠
        Module.finrank ℚ (LeftLeibnizAlgebra.rightCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) := by
  have hL :
      Module.finrank ℚ (LeftLeibnizAlgebra.leftCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) = 2 :=
    (leftCenterEquiv ℚ (Fin 2 → ℚ)).finrank_eq.trans (Module.finrank_fin_fun ℚ)
  have hR :
      Module.finrank ℚ (LeftLeibnizAlgebra.rightCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ))) = 1 :=
    finrank_rightCenter
  exact ⟨hL, hR, by omega⟩

/-- Concrete witness on `L = LeftActionLeibniz ℚ (Fin 2 → ℚ)` showing that `rightCenter ℚ L` is
not a left ideal of `L`: `mk 1 0 ∈ rightCenter ℚ L` while
`⁅mk 1 0, mk 0 (fun _ ↦ 1)⁆ ∉ rightCenter ℚ L`. -/
theorem exists_lie_notMem_rightCenter :
    ∃ x y : LeftActionLeibniz ℚ (Fin 2 → ℚ),
      x ∈ LeftLeibnizAlgebra.rightCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ)) ∧
        ⁅x, y⁆ ∉ LeftLeibnizAlgebra.rightCenter ℚ (LeftActionLeibniz ℚ (Fin 2 → ℚ)) := by
  refine ⟨mk 1 0, mk 0 (fun _ ↦ 1), mem_rightCenter_iff.mpr rfl, fun h ↦ ?_⟩
  rw [mk_lie_mk, mem_rightCenter_iff, snd_mk, one_smul] at h
  exact one_ne_zero (congrFun h 0)

/-- Concrete witness on `L = LeftActionLeibniz ℚ (ℕ →₀ ℚ)` showing that finite codimension `1` of
the left center alone does not imply finite-dimensionality of the derived ideal. -/
theorem exists_codim_leftCenter_one_infinite_derivedIdeal :
    FiniteDimensional ℚ
        (LeftActionLeibniz ℚ (ℕ →₀ ℚ) ⧸
          LeftLeibnizAlgebra.leftCenter ℚ (LeftActionLeibniz ℚ (ℕ →₀ ℚ))) ∧
      Module.finrank ℚ
        (LeftActionLeibniz ℚ (ℕ →₀ ℚ) ⧸
          LeftLeibnizAlgebra.leftCenter ℚ (LeftActionLeibniz ℚ (ℕ →₀ ℚ))) = 1 ∧
      ¬ FiniteDimensional ℚ
        (LeftLeibnizAlgebra.derivedIdeal ℚ (LeftActionLeibniz ℚ (ℕ →₀ ℚ))) := by
  have hNontriv : Nontrivial (ℕ →₀ ℚ) :=
    ⟨⟨Finsupp.single 0 1, 0, Finsupp.single_ne_zero.mpr one_ne_zero⟩⟩
  refine ⟨inferInstance, finrank_quotient_leftCenter, fun hFin ↦ ?_⟩
  have hFinFinsupp : FiniteDimensional ℚ (ℕ →₀ ℚ) :=
    LinearEquiv.finiteDimensional (derivedIdealEquiv ℚ (ℕ →₀ ℚ))
  have hFinNat : Finite ℕ :=
    Module.Basis.finite_index_of_rank_lt_aleph0 (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
      (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

end ConcreteWitnesses

end LeftActionLeibniz

end Papers.arxiv_2105_02610
