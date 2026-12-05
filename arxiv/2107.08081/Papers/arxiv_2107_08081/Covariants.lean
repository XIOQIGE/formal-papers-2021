module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2107_08081.HilbertSchmidt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Infinitesimal Orbital Maps, Domokos Polynomials, and the `SO(3)` Witness

This file formalizes the second half of §2.2 (*Covariants et sommes de carrés*) of Mustapha Raïs,
*Discriminants et Sommes de carrés* (arXiv:2107.08081v1), building on
`Papers.arxiv_2107_08081.HilbertSchmidt`. All proofs use only standard Lean axioms.

Applying the orthogonal-covariant construction to an orthogonal `K`-representation `V` equipped
with a `K`-equivariant derived Lie algebra action `dρ : k →ₗ[ℝ] Module.End ℝ V` on an
`Ad`-invariant inner product Lie algebra `k` (`LieAlgebra.InnerProductLieAlgebra ℝ k`) yields
the infinitesimal orbital map `orbitalMap dρ x : k →ₗ[ℝ] V`, its `m`-th exterior power
`domokosCovariant dρ m x : ⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V`, and Domokos's homogeneous degree-`2m`
sum-of-squares `K`-invariant polynomial `domokosPoly dρ m x`. We prove that
`domokosCovariant dρ m x` and `domokosPoly dρ m x` vanish if and only if the rank of
`orbitalMap dρ x` (the infinitesimal `K`-orbit dimension at `x`) is strictly less than `m`, expand
`domokosPoly dρ m x` as a sum of squared `m × m` minors, and verify the concrete witness of
`SO(3)` acting on `ℝ³` with `domokosPoly so3DerivedRep 2 x = ‖x‖ ^ 4`.

## Main declarations

* `orbitalMap`, `orbitalLinearMap`: the infinitesimal orbital map `X ↦ dρ X x` and its packaging
  as a linear map `V →ₗ[ℝ] HilbertSchmidt k V`.
* `domokosAlternatingCovariant`, `domokosCovariant`: Domokos's `m`-linear alternating covariant
  `k [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^m V` and its canonical factorization `⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V`.
* `exteriorPower_map_eq_zero_iff_finrank_range_lt`, `domokosCovariant_eq_zero_iff`,
  `domokosAlternatingCovariant_eq_zero_iff`: rank-drop vanishing characterizations.
* `domokosAlternatingCovariant_equivariant`, `isHomogeneousCovariant_orbitalMap`,
  `isHomogeneousPolynomialMap_domokosCovariant`, `isHomogeneousCovariant_domokosCovariant`:
  polynomial homogeneity and `K`-equivariance of the orbital and Domokos covariants.
* `domokosPoly`, `domokosPoly_invariant`, `isHomogeneousPolynomial_domokosPoly`,
  `domokosPoly_eq_sum_sq_minors`, `domokosPoly_eq_zero_iff`: Domokos's degree-`2m` sum-of-squares
  `K`-invariant polynomial, its minor sum-of-squares expansion, and its rank-drop vanishing
  criterion.
* `so3Rep`, `SO3LieAlgebra`, `so3AdjointRep`, `so3DerivedRep`, `domokosPoly_so3_two_eq`,
  `domokosPoly_so3_two_eq_norm_pow_four`, `domokosPoly_so3_two_eq_zero_iff`: concrete `SO(3)`
  witness on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Infinitesimal orbital map and Domokos's invariants `F_m` (lines 750–785):
  `orbitalMap`, `isHomogeneousCovariant_orbitalMap`, `domokosAlternatingCovariant`,
  `domokosCovariant`, `isHomogeneousCovariant_domokosCovariant`, `domokosPoly`,
  `domokosPoly_invariant`, `isHomogeneousPolynomial_domokosPoly`,
  `domokosCovariant_eq_zero_iff`, `domokosPoly_eq_zero_iff`.
* Matrix minor expansion of `domokosPoly` (lines 786–795): `domokosPoly_eq_sum_sq_minors`.

## Source note

Line 774 writes `𝔨^m ⊗ ∧^m V` in prose for the target space introduced on line 765 as
`Hom_ℝ(𝔨^m, ∧^m V)` for the alternating map `(X_1, ..., X_m) ↦ φ_x(X_1) ∧ ⋯ ∧ φ_x(X_m)`. Both
the alternating map (`domokosAlternatingCovariant`) and its canonical factorization through
`⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V` (`domokosCovariant`) carry the natural orthogonal `K`-action, and
`domokosCovariant` carries the canonical Hilbert–Schmidt norm matching the sum of squared `m × m`
minors on lines 786–795.
-/

public section

namespace Papers.arxiv_2107_08081

open Matrix Module Set Set.powersetCard
open scoped RealInnerProductSpace

/-! ### Infinitesimal orbital map and Domokos's exterior covariants -/

section DomokosAlgebraic

variable {k V : Type*} [LieRing k] [LieAlgebra ℝ k] [AddCommGroup V] [Module ℝ V]

/-- The infinitesimal orbital map `φ_x : k →ₗ[ℝ] V` associated to a derived Lie algebra action
`dρ : k →ₗ[ℝ] Module.End ℝ V` and a point `x : V`, sending `X` to `dρ X x`. -/
def orbitalMap (dρ : k →ₗ[ℝ] Module.End ℝ V) (x : V) : k →ₗ[ℝ] V where
  toFun X := dρ X x
  map_add' X Y := by simp
  map_smul' c X := by simp

@[simp, grind =]
theorem orbitalMap_apply (dρ : k →ₗ[ℝ] Module.End ℝ V) (x : V) (X : k) :
    orbitalMap dρ x X = dρ X x := by
  rfl

/-- `x ↦ orbitalMap dρ x` packaged as a linear map `V →ₗ[ℝ] HilbertSchmidt k V`. -/
def orbitalLinearMap (dρ : k →ₗ[ℝ] Module.End ℝ V) :
    V →ₗ[ℝ] HilbertSchmidt k V where
  toFun x := HilbertSchmidt.toHS (orbitalMap dρ x)
  map_add' x y := by
    apply HilbertSchmidt.ofHS.injective
    ext X
    simp [orbitalMap_apply]
  map_smul' c x := by
    apply HilbertSchmidt.ofHS.injective
    ext X
    simp [orbitalMap_apply]

@[simp, grind =]
theorem orbitalLinearMap_apply (dρ : k →ₗ[ℝ] Module.End ℝ V) (x : V) :
    orbitalLinearMap dρ x = HilbertSchmidt.toHS (orbitalMap dρ x) := by
  rfl

@[grind =]
theorem ofHS_orbitalLinearMap_apply (dρ : k →ₗ[ℝ] Module.End ℝ V) (x : V) :
    HilbertSchmidt.ofHS (orbitalLinearMap dρ x) = orbitalMap dρ x := by
  simp

/-- Domokos's `m`-linear alternating map `k [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^m V` at `x : V`, sending
`(X_1, ..., X_m)` to `dρ X_1 x ∧ ⋯ ∧ dρ X_m x`. -/
noncomputable def domokosAlternatingCovariant (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    k [⋀^Fin m]→ₗ[ℝ] ⋀[ℝ]^m V :=
  (exteriorPower.ιMulti ℝ m).compLinearMap (orbitalMap dρ x)

@[simp, grind =]
theorem domokosAlternatingCovariant_apply (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V)
    (X : Fin m → k) :
    domokosAlternatingCovariant dρ m x X =
      exteriorPower.ιMulti ℝ m (fun i ↦ dρ (X i) x) := by
  rfl

/-- Domokos's `m`-th exterior covariant `⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V` at `x : V`, defined as
`exteriorPower.map m (orbitalMap dρ x)`. -/
noncomputable def domokosCovariant (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    ⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V :=
  exteriorPower.map m (orbitalMap dρ x)

theorem domokosCovariant_def (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosCovariant dρ m x = exteriorPower.map m (orbitalMap dρ x) := by
  rfl

/-- `domokosCovariant dρ m x` corresponds to `domokosAlternatingCovariant dρ m x` under the
universal property `exteriorPower.alternatingMapLinearEquiv` of `⋀[ℝ]^m k`. -/
theorem domokosCovariant_eq_alternatingMapLinearEquiv (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (m : ℕ) (x : V) :
    domokosCovariant dρ m x =
      exteriorPower.alternatingMapLinearEquiv (domokosAlternatingCovariant dρ m x) := by
  ext X
  simp [domokosCovariant_def, domokosAlternatingCovariant_apply]

@[simp, grind =]
theorem domokosCovariant_apply_ιMulti (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V)
    (X : Fin m → k) :
    domokosCovariant dρ m x (exteriorPower.ιMulti ℝ m X) =
      exteriorPower.ιMulti ℝ m (fun i ↦ dρ (X i) x) := by
  simp [domokosCovariant_def, Function.comp_def]

end DomokosAlgebraic

/-! ### Rank-drop vanishing criteria -/

section DomokosRankDrop

/-- For any linear map `T : E →ₗ[ℝ] F` from a finite-dimensional real vector space, its `m`-th
exterior power `exteriorPower.map m T` vanishes if and only if `finrank ℝ (range T) < m`. -/
theorem exteriorPower_map_eq_zero_iff_finrank_range_lt {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (m : ℕ) :
    exteriorPower.map m T = 0 ↔ Module.finrank ℝ (LinearMap.range T) < m := by
  constructor
  · intro h0
    by_contra! hle
    let R := LinearMap.range T
    let bR : Basis (Fin (Module.finrank ℝ R)) ℝ R := Module.finBasis ℝ R
    let emb : Fin m ↪ Fin (Module.finrank ℝ R) := Fin.castLEEmb hle
    choose u hu using fun i : Fin m ↦ (bR (emb i)).2
    have hli : LinearIndependent ℝ (T ∘ u) := by
      have hliR : LinearIndependent ℝ (fun i : Fin m ↦ bR (emb i)) :=
        bR.linearIndependent.comp emb emb.injective
      have hliF := hliR.map' R.subtype (Submodule.ker_subtype R)
      have hfun : (T ∘ u) = (R.subtype ∘ fun i : Fin m ↦ bR (emb i)) := by
        ext i
        exact hu i
      rwa [hfun]
    have hne : exteriorPower.ιMulti ℝ m (T ∘ u) ≠ 0 :=
      (_root_.exteriorPower.ιMulti_ne_zero_iff (T ∘ u)).mpr hli
    have rapp := LinearMap.congr_fun h0 (exteriorPower.ιMulti ℝ m u)
    rw [exteriorPower.map_apply_ιMulti, LinearMap.zero_apply] at rapp
    exact hne rapp
  · intro hlt
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    rw [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.compAlternatingMap_apply, LinearMap.zero_apply]
    exact Submodule.ιMulti_eq_zero_of_finrank_lt (LinearMap.range T) Finset.univ
      (by simpa using hlt) (fun i _ ↦ LinearMap.mem_range_self T (v i))

variable {k V : Type*} [LieRing k] [LieAlgebra ℝ k] [FiniteDimensional ℝ k]
  [AddCommGroup V] [Module ℝ V]

/-- Domokos's `m`-th exterior covariant `domokosCovariant dρ m x` vanishes if and only if the
infinitesimal orbital map `orbitalMap dρ x` has rank strictly less than `m`. -/
@[simp, grind =]
theorem domokosCovariant_eq_zero_iff (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosCovariant dρ m x = 0 ↔
      Module.finrank ℝ (LinearMap.range (orbitalMap dρ x)) < m :=
  exteriorPower_map_eq_zero_iff_finrank_range_lt (orbitalMap dρ x) m

/-- Domokos's `m`-linear alternating covariant `domokosAlternatingCovariant dρ m x` vanishes if and
only if the infinitesimal orbital map `orbitalMap dρ x` has rank strictly less than `m`. -/
@[simp, grind =]
theorem domokosAlternatingCovariant_eq_zero_iff (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosAlternatingCovariant dρ m x = 0 ↔
      Module.finrank ℝ (LinearMap.range (orbitalMap dρ x)) < m := by
  rw [← exteriorPower.alternatingMapLinearEquiv.map_eq_zero_iff,
    ← domokosCovariant_eq_alternatingMapLinearEquiv, domokosCovariant_eq_zero_iff]

end DomokosRankDrop

/-! ### Equivariance, homogeneity, and Domokos's invariant polynomials -/

section DomokosMetric

variable {K k V : Type*} [Group K]
  [TauCeti.NormedLieRing k] [LieAlgebra.InnerProductLieAlgebra ℝ k]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Equivariance of `domokosAlternatingCovariant`: for every `g : K`, `x : V`, and `X : Fin m → k`,
evaluating at `ρ g x` and `X` applies `exteriorPowerIso m (ρ g)` to the evaluation at `x` and
`i ↦ (Ad g).symm (X i)`. -/
theorem domokosAlternatingCovariant_equivariant
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap)
    (m : ℕ) (g : K) (x : V) (X : Fin m → k) :
    domokosAlternatingCovariant dρ m (ρ g x) X =
      exteriorPowerIso m (ρ g)
        (domokosAlternatingCovariant dρ m x (fun i ↦ (Ad g).symm (X i))) := by
  have horb : ∀ i, dρ (X i) (ρ g x) = ρ g (dρ ((Ad g).symm (X i)) x) := fun i ↦ by
    have h := hdρ g ((Ad g).symm (X i))
    rw [(Ad g).apply_symm_apply] at h
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun h (ρ g x)
  simp [domokosAlternatingCovariant_apply, horb, Function.comp_def]

variable [FiniteDimensional ℝ k]

/-- If `dρ` is `K`-equivariant with respect to `Ad` on `k` and `ρ` on `V`, then the infinitesimal
orbital map `x ↦ orbitalMap dρ x` is a homogeneous degree-`1` polynomial `K`-covariant into
`HilbertSchmidt k V`. -/
theorem isHomogeneousCovariant_orbitalMap
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap) :
    IsHomogeneousCovariant ρ (HilbertSchmidt.homRep Ad ρ) 1
      (fun x ↦ HilbertSchmidt.toHS (orbitalMap dρ x)) := by
  rw [isHomogeneousCovariant_iff]
  refine ⟨isHomogeneousPolynomialMap_linearMap_one (orbitalLinearMap dρ), fun g x ↦ ?_⟩
  apply HilbertSchmidt.ofHS.injective
  ext X
  have h := hdρ g ((Ad g).symm X)
  rw [(Ad g).apply_symm_apply] at h
  simpa [LinearMap.comp_apply, orbitalMap_apply] using LinearMap.congr_fun h (ρ g x)

/-- The infinitesimal orbital map is a polynomial `K`-covariant `V → HilbertSchmidt k V`. -/
theorem isCovariant_orbitalMap
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap) :
    IsCovariant ρ (HilbertSchmidt.homRep Ad ρ)
      (fun x ↦ HilbertSchmidt.toHS (orbitalMap dρ x)) :=
  (isHomogeneousCovariant_orbitalMap ρ Ad dρ hdρ).isCovariant

/-- Domokos's `m`-th exterior map `x ↦ toHS (domokosCovariant dρ m x)` is a homogeneous polynomial
map of degree `m` from `V` to `HilbertSchmidt (⋀[ℝ]^m k) (⋀[ℝ]^m V)`. -/
theorem isHomogeneousPolynomialMap_domokosCovariant (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) :
    IsHomogeneousPolynomialMap V (HilbertSchmidt (⋀[ℝ]^m k) (⋀[ℝ]^m V)) m
      (fun x ↦ HilbertSchmidt.toHS (domokosCovariant dρ m x)) := by
  classical
  let ι := Fin (Module.finrank ℝ k)
  let κ := Fin (Module.finrank ℝ V)
  let ak : OrthonormalBasis ι ℝ k := stdOrthonormalBasis ℝ k
  let bV : OrthonormalBasis κ ℝ V := stdOrthonormalBasis ℝ V
  let bkExt : OrthonormalBasis (powersetCard ι m) ℝ (⋀[ℝ]^m k) := ak.exteriorPower m
  let bVExt : OrthonormalBasis (powersetCard κ m) ℝ (⋀[ℝ]^m V) := bV.exteriorPower m
  let bHS := HilbertSchmidt.orthonormalBasis bkExt bVExt
  refine isHomogeneousPolynomialMap_of_basis bV.toBasis bHS.toBasis fun p ↦ ?_
  rcases p with ⟨J, I⟩
  let M : Matrix (Fin m) (Fin m) (MvPolynomial κ ℝ) :=
    Matrix.of fun r s ↦
      ∑ l : κ, MvPolynomial.C (bV.repr (dρ (ak (ofFinEmbEquiv.symm I r)) (bV l))
        (ofFinEmbEquiv.symm J s)) * MvPolynomial.X l
  refine ⟨M.det, ?_, fun x ↦ ?_⟩
  · rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    have hprod : (∏ i : Fin m, M (σ i) i).IsHomogeneous m := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (M (σ i) i).IsHomogeneous 1 := fun i _ ↦ by
        dsimp only [M, Matrix.of_apply]
        exact MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦
          MvPolynomial.isHomogeneous_C_mul_X _ l
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ M (σ i) i) (fun _ ↦ 1) h1
    simpa [Units.smul_def, zsmul_eq_mul, zero_add] using
      (MvPolynomial.isHomogeneous_C κ ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hprod
  · rw [OrthonormalBasis.coe_toBasis_repr_apply, HilbertSchmidt.repr_orthonormalBasis_apply]
    have hmat :
        ⟪bVExt J, domokosCovariant dρ m x (bkExt I)⟫ =
          LinearMap.toMatrix bkExt.toBasis bVExt.toBasis (domokosCovariant dρ m x) J I := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, bVExt.repr_apply_apply]
    rw [HilbertSchmidt.ofHS_toHS, hmat, domokosCovariant_def,
      OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.toBasis_exteriorPower,
      Basis.toMatrix_exteriorPower_map, RingHom.map_det (MvPolynomial.eval (bV.toBasis.repr x)) M]
    congr 1
    ext r s
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    dsimp only [M]
    rw [Matrix.of_apply, Matrix.of_apply, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis, orbitalMap_apply]
    have hx := congrArg ((bV.toBasis.coord (ofFinEmbEquiv.symm J s)).comp
      (dρ (ak (ofFinEmbEquiv.symm I r)))) (bV.toBasis.sum_repr x).symm
    rw [map_sum] at hx
    simp only [LinearMap.comp_apply, Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, map_smul, smul_eq_mul] at hx
    rw [hx]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Domokos's `m`-th exterior map `domokosCovariant dρ m` is a homogeneous degree-`m` polynomial
`K`-covariant `V → HilbertSchmidt (⋀[ℝ]^m k) (⋀[ℝ]^m V)` for the natural orthogonal `K`-action on
`⋀[ℝ]^m k →ₗ[ℝ] ⋀[ℝ]^m V`. -/
theorem isHomogeneousCovariant_domokosCovariant
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap) (m : ℕ) :
    IsHomogeneousCovariant ρ
      (HilbertSchmidt.homRep (exteriorPowerHom m Ad) (exteriorPowerHom m ρ)) m
      (fun x ↦ HilbertSchmidt.toHS (domokosCovariant dρ m x)) := by
  rw [isHomogeneousCovariant_iff]
  refine ⟨isHomogeneousPolynomialMap_domokosCovariant dρ m, fun g x ↦ ?_⟩
  apply HilbertSchmidt.ofHS.injective
  have horb : orbitalMap dρ (ρ g x) =
      (ρ g).toLinearMap ∘ₗ orbitalMap dρ x ∘ₗ (Ad g).symm.toLinearMap := by
    ext X
    have h := hdρ g ((Ad g).symm X)
    rw [(Ad g).apply_symm_apply] at h
    simpa [LinearMap.comp_apply, orbitalMap_apply] using LinearMap.congr_fun h (ρ g x)
  have hmap : domokosCovariant dρ m (ρ g x) =
      exteriorPower.map m (ρ g).toLinearMap ∘ₗ domokosCovariant dρ m x ∘ₗ
        exteriorPower.map m (Ad g).symm.toLinearMap := by
    rw [domokosCovariant_def, domokosCovariant_def, horb, exteriorPower.map_comp,
      exteriorPower.map_comp]
  refine LinearMap.ext fun ω ↦ ?_
  rw [HilbertSchmidt.ofHS_homRep_apply, HilbertSchmidt.ofHS_toHS, HilbertSchmidt.ofHS_toHS,
    exteriorPowerHom_apply, exteriorPowerHom_symm_apply]
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hmap ω

/-- Domokos's `m`-th exterior map `domokosCovariant dρ m` is a polynomial `K`-covariant. -/
theorem isCovariant_domokosCovariant
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap) (m : ℕ) :
    IsCovariant ρ
      (HilbertSchmidt.homRep (exteriorPowerHom m Ad) (exteriorPowerHom m ρ))
      (fun x ↦ HilbertSchmidt.toHS (domokosCovariant dρ m x)) :=
  (isHomogeneousCovariant_domokosCovariant ρ Ad dρ hdρ m).isCovariant

/-- Domokos's polynomial `F_m(x) = ‖domokosCovariant dρ m x‖_HS ^ 2`. -/
noncomputable def domokosPoly (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) : ℝ :=
  hilbertSchmidtNormSq (domokosCovariant dρ m x)

theorem domokosPoly_def (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosPoly dρ m x = hilbertSchmidtNormSq (domokosCovariant dρ m x) := by
  rfl

@[simp, grind =]
theorem domokosPoly_eq_norm_sq (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosPoly dρ m x = ‖HilbertSchmidt.toHS (domokosCovariant dρ m x)‖ ^ 2 := by
  rw [HilbertSchmidt.norm_sq_eq, HilbertSchmidt.ofHS_toHS, domokosPoly_def]

/-- `domokosPoly dρ m` is `K`-invariant. -/
theorem domokosPoly_invariant
    (ρ : K →* (V ≃ₗᵢ[ℝ] V)) (Ad : K →* (k ≃ₗᵢ[ℝ] k)) (dρ : k →ₗ[ℝ] Module.End ℝ V)
    (hdρ : ∀ (g : K) (X : k),
      dρ (Ad g X) = (ρ g).toLinearMap ∘ₗ dρ X ∘ₗ (ρ g).symm.toLinearMap)
    (m : ℕ) (g : K) (x : V) :
    domokosPoly dρ m (ρ g x) = domokosPoly dρ m x := by
  rw [domokosPoly_eq_norm_sq, domokosPoly_eq_norm_sq]
  exact (isCovariant_domokosCovariant ρ Ad dρ hdρ m).norm_sq_invariant g x

/-- For every finite basis `bV` of `V`, `domokosPoly dρ m` is a homogeneous polynomial of degree
`2 * m` that is a finite sum of squares of homogeneous degree-`m` polynomials. -/
theorem isHomogeneousPolynomial_domokosPoly {κ : Type*} [Finite κ]
    (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (bV : Basis κ ℝ V) :
    ∃ (N : ℕ) (P : Fin N → MvPolynomial κ ℝ),
      (∀ j, (P j).IsHomogeneous m) ∧
      (∑ j, P j ^ 2).IsHomogeneous (2 * m) ∧
      ∀ x : V, domokosPoly dρ m x = MvPolynomial.eval (bV.repr x) (∑ j, P j ^ 2) := by
  let E := HilbertSchmidt (⋀[ℝ]^m k) (⋀[ℝ]^m V)
  let eE : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hhom := isHomogeneousPolynomialMap_domokosCovariant dρ m
  choose P hP_hom hP_eval using fun j ↦ hhom.eval_basis bV eE.toBasis j
  refine ⟨Module.finrank ℝ E, P, hP_hom, MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa [two_mul, pow_two] using (hP_hom j).mul (hP_hom j), fun x ↦ ?_⟩
  have hnsq : ‖HilbertSchmidt.toHS (domokosCovariant dρ m x)‖ ^ 2 =
      ∑ j, ⟪eE j, HilbertSchmidt.toHS (domokosCovariant dρ m x)⟫ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      (eE.sum_sq_inner_right (HilbertSchmidt.toHS (domokosCovariant dρ m x))).symm
  rw [domokosPoly_eq_norm_sq, hnsq, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ⟪eE j, HilbertSchmidt.toHS (domokosCovariant dρ m x)⟫ =
      MvPolynomial.eval (bV.repr x) (P j) := by
    simpa [eE.repr_apply_apply] using hP_eval j x
  rw [hj, map_pow]

/-- Expansion of `domokosPoly dρ m x` as the sum of squares of the `m × m` minors of the matrix of
`orbitalMap dρ x` in any linearly ordered orthonormal bases of `k` and `V`. -/
theorem domokosPoly_eq_sum_sq_minors {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] [LinearOrder κ] (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ)
    (ak : OrthonormalBasis ι ℝ k) (bV : OrthonormalBasis κ ℝ V) (x : V) :
    domokosPoly dρ m x =
      ∑ I : powersetCard ι m, ∑ J : powersetCard κ m,
        ((LinearMap.toMatrix ak.toBasis bV.toBasis (orbitalMap dρ x)).submatrix
          (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det ^ 2 :=
  hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors (orbitalMap dρ x) ak bV m

/-- Domokos's polynomial `domokosPoly dρ m x` vanishes if and only if the infinitesimal orbital map
`orbitalMap dρ x` has rank strictly less than `m` (equivalently, the `K`-orbit at `x` has dimension
strictly less than `m`). -/
@[grind =]
theorem domokosPoly_eq_zero_iff (dρ : k →ₗ[ℝ] Module.End ℝ V) (m : ℕ) (x : V) :
    domokosPoly dρ m x = 0 ↔
      Module.finrank ℝ (LinearMap.range (orbitalMap dρ x)) < m := by
  rw [domokosPoly_def, hilbertSchmidtNormSq_eq_zero_iff, domokosCovariant_eq_zero_iff]

end DomokosMetric

/-! ### Concrete witness: `SO(3)` acting on `ℝ³` with Lie algebra `𝔰𝔬(3)` -/

section SO3Witness

/-- Standard orthogonal representation of `SO(3)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def so3Rep :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →*
      (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.comp (Submonoid.inclusion fun _ hA ↦ hA.1)

@[simp, grind =]
theorem so3Rep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    so3Rep g x = Matrix.toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ) x := by
  simp [so3Rep, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Type wrapper equipping `LieAlgebra.Orthogonal.so (Fin 3) ℝ` with its `Ad`-invariant
inner product `⟪X, Y⟫ = (1 / 2) * trace (Xᵀ * Y)`. -/
@[expose]
def SO3LieAlgebra : Type := LieAlgebra.Orthogonal.so (Fin 3) ℝ

namespace SO3LieAlgebra

instance instAddCommGroup : AddCommGroup SO3LieAlgebra :=
  inferInstanceAs (AddCommGroup (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

instance instModule : Module ℝ SO3LieAlgebra :=
  inferInstanceAs (Module ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

instance instFiniteDimensional : FiniteDimensional ℝ SO3LieAlgebra :=
  inferInstanceAs (FiniteDimensional ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

instance instLieRing : LieRing SO3LieAlgebra :=
  inferInstanceAs (LieRing (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

instance instLieAlgebra : LieAlgebra ℝ SO3LieAlgebra :=
  inferInstanceAs (LieAlgebra ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ))

/-- Underlying `3 × 3` skew-symmetric matrix of an element of `SO3LieAlgebra`. -/
def mat (X : SO3LieAlgebra) : Matrix (Fin 3) (Fin 3) ℝ :=
  (X : LieAlgebra.Orthogonal.so (Fin 3) ℝ).1

@[ext]
theorem ext {X Y : SO3LieAlgebra} (h : X.mat = Y.mat) : X = Y :=
  Subtype.ext h

@[simp] theorem mat_zero : (0 : SO3LieAlgebra).mat = 0 := by rfl
@[simp] theorem mat_add (X Y : SO3LieAlgebra) : (X + Y).mat = X.mat + Y.mat := by rfl
@[simp] theorem mat_smul (c : ℝ) (X : SO3LieAlgebra) : (c • X).mat = c • X.mat := by rfl

theorem transpose_mat (X : SO3LieAlgebra) : X.matᵀ = -X.mat :=
  (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ X.mat).mp (X : LieAlgebra.Orthogonal.so (Fin 3) ℝ).2

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ SO3LieAlgebra where
  inner X Y := (1 / 2 : ℝ) * (X.matᵀ * Y.mat).trace
  conj_inner_symm X Y := by
    change (1 / 2 : ℝ) * (Y.matᵀ * X.mat).trace = (1 / 2 : ℝ) * (X.matᵀ * Y.mat).trace
    rw [← Matrix.trace_transpose (Y.matᵀ * X.mat), Matrix.transpose_mul, Matrix.transpose_transpose]
  re_inner_nonneg X := by
    change 0 ≤ (1 / 2 : ℝ) * (X.matᵀ * X.mat).trace
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ by simpa [Matrix.transpose_apply, sq] using sq_nonneg _
  add_left X Y Z := by
    rw [mat_add, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add, mul_add]
  smul_left X Y c := by
    change (1 / 2 : ℝ) * ((c • X).matᵀ * Y.mat).trace = _
    rw [mat_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      conj_trivial]
    ring
  definite X hX := by
    change (1 / 2 : ℝ) * (X.matᵀ * X.mat).trace = 0 at hX
    have htr : (X.matᵀ * X.mat).trace = 0 := by linarith
    rw [Matrix.trace, Finset.sum_eq_zero_iff_of_nonneg] at htr
    · ext i j
      have hi := htr j (Finset.mem_univ j)
      rw [Matrix.diag_apply, Matrix.mul_apply,
        Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ by
          simpa [Matrix.transpose_apply, sq] using sq_nonneg (X.mat k j))] at hi
      simpa [Matrix.transpose_apply, mul_self_eq_zero] using hi i (Finset.mem_univ i)
    · intro j _
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_nonneg fun i _ ↦ by simpa [Matrix.transpose_apply, sq] using sq_nonneg _

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup SO3LieAlgebra :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ SO3LieAlgebra :=
  InnerProductSpace.ofCore _

noncomputable instance instNormedLieRing : TauCeti.NormedLieRing SO3LieAlgebra where
noncomputable instance instNormedLieAlgebra : TauCeti.NormedLieAlgebra ℝ SO3LieAlgebra where
noncomputable instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ SO3LieAlgebra where

theorem inner_def (X Y : SO3LieAlgebra) :
    ⟪X, Y⟫ = (1 / 2 : ℝ) * (X.matᵀ * Y.mat).trace := by
  rfl

/-- Standard skew-symmetric basis matrix `hat(v)` in `SO3LieAlgebra` for `v : Fin 3 → ℝ`, acting by
the cross product `u ↦ v × u` on `ℝ³`. -/
def hat (v : Fin 3 → ℝ) : SO3LieAlgebra :=
  ⟨Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 1 => -v 2 | 0, 2 => v 1 | 1, 0 => v 2
      | 1, 2 => -v 0 | 2, 0 => -v 1 | 2, 1 => v 0 | _, _ => 0, by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

theorem mat_hat_apply (v : Fin 3 → ℝ) (i j : Fin 3) :
    (hat v).mat i j =
      match i, j with
      | 0, 1 => -v 2 | 0, 2 => v 1 | 1, 0 => v 2
      | 1, 2 => -v 0 | 2, 0 => -v 1 | 2, 1 => v 0 | _, _ => 0 := by
  rfl

/-- Linear equivalence `(Fin 3 → ℝ) ≃ₗ[ℝ] SO3LieAlgebra` sending `v` to `hat v`. -/
def hatLinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] SO3LieAlgebra where
  toFun := hat
  map_add' u v := by
    ext i j
    rw [mat_add, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> simp [mat_hat_apply] <;> ring
  map_smul' c v := by
    ext i j
    rw [mat_smul, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [mat_hat_apply]
  invFun X := ![X.mat 2 1, X.mat 0 2, X.mat 1 0]
  left_inv v := by
    ext i
    fin_cases i <;> simp [mat_hat_apply]
  right_inv X := by
    have hentry : ∀ i j : Fin 3, X.mat j i = -X.mat i j := fun i j ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun X.transpose_mat i) j
    have hdiag : ∀ i : Fin 3, X.mat i i = 0 := fun i ↦ by linarith [hentry i i]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat_hat_apply, hdiag]
    · linarith [hentry 0 1]
    · linarith [hentry 1 2]
    · linarith [hentry 2 0]

/-- Orthonormal basis of `SO3LieAlgebra` given by `hat (Pi.single i 1)` for `i : Fin 3`. -/
noncomputable def stdBasis : OrthonormalBasis (Fin 3) ℝ SO3LieAlgebra :=
  (Pi.basisFun ℝ (Fin 3)).map hatLinearEquiv |>.toOrthonormalBasis <| by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Basis.map_apply, Basis.map_apply, Pi.basisFun_apply, Pi.basisFun_apply, inner_def]
    fin_cases i <;> fin_cases j <;>
      simp [hatLinearEquiv, mat_hat_apply, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply] <;>
      norm_num

/-- Conjugation linear map `X ↦ M X Mᵀ` on `SO3LieAlgebra` for any `3 × 3` real matrix `M`. -/
def conjMatLinearMap (M : Matrix (Fin 3) (Fin 3) ℝ) :
    SO3LieAlgebra →ₗ[ℝ] SO3LieAlgebra where
  toFun X := ⟨M * X.mat * Mᵀ, by
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, X.transpose_mat]
    simp [mul_assoc]⟩
  map_add' X Y := SO3LieAlgebra.ext (by
    change M * (X.mat + Y.mat) * Mᵀ = M * X.mat * Mᵀ + M * Y.mat * Mᵀ
    rw [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := SO3LieAlgebra.ext (by
    change M * (c • X.mat) * Mᵀ = c • (M * X.mat * Mᵀ)
    simp)

@[simp]
theorem mat_conjMatLinearMap_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (X : SO3LieAlgebra) :
    (conjMatLinearMap M X).mat = M * X.mat * Mᵀ := by
  rfl

end SO3LieAlgebra

/-- Adjoint orthogonal representation of `SO(3)` on `SO3LieAlgebra` via `g • X = g X gᵀ`. -/
noncomputable def so3AdjointRep :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* (SO3LieAlgebra ≃ₗᵢ[ℝ] SO3LieAlgebra) where
  toFun g :=
    (LinearEquiv.ofLinearMap (SO3LieAlgebra.conjMatLinearMap g.1)
      (SO3LieAlgebra.conjMatLinearMap g.1ᵀ)
      (LinearMap.ext fun X ↦ SO3LieAlgebra.ext <| by
        change g.1 * (g.1ᵀ * X.mat * g.1ᵀᵀ) * g.1ᵀ = X.mat
        have hg₂ : g.1 * g.1ᵀ = 1 := g.2.1.2
        have h1 : g.1 * (g.1ᵀ * X.mat * g.1) * g.1ᵀ = (g.1 * g.1ᵀ) * X.mat * (g.1 * g.1ᵀ) := by
          simp only [mul_assoc]
        simpa [hg₂] using h1)
      (LinearMap.ext fun X ↦ SO3LieAlgebra.ext <| by
        change g.1ᵀ * (g.1 * X.mat * g.1ᵀ) * g.1ᵀᵀ = X.mat
        have hg₁ : g.1ᵀ * g.1 = 1 := g.2.1.1
        have h1 : g.1ᵀ * (g.1 * X.mat * g.1ᵀ) * g.1 = (g.1ᵀ * g.1) * X.mat * (g.1ᵀ * g.1) := by
          simp only [mul_assoc]
        simpa [hg₁] using h1)).isometryOfInner fun X Y ↦ by
      have hg₁ : g.1ᵀ * g.1 = 1 := g.2.1.1
      rw [SO3LieAlgebra.inner_def, SO3LieAlgebra.inner_def]
      congr 1
      change ((g.1 * X.mat * g.1ᵀ)ᵀ * (g.1 * Y.mat * g.1ᵀ)).trace = (X.matᵀ * Y.mat).trace
      have hmul : (g.1 * X.mat * g.1ᵀ)ᵀ * (g.1 * Y.mat * g.1ᵀ) =
          g.1 * (X.matᵀ * Y.mat) * g.1ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc g.1 * (X.matᵀ * g.1ᵀ) * (g.1 * Y.mat * g.1ᵀ)
          _ = g.1 * (X.matᵀ * (g.1ᵀ * g.1) * Y.mat) * g.1ᵀ := by simp only [mul_assoc]
          _ = g.1 * (X.matᵀ * Y.mat) * g.1ᵀ := by simp [hg₁, mul_assoc]
      rw [hmul, Matrix.trace_mul_comm, ← mul_assoc, hg₁, one_mul]
  map_one' := by
    ext X : 1
    apply SO3LieAlgebra.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) * X.mat * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = X.mat
    simp
  map_mul' g h := by
    ext X : 1
    apply SO3LieAlgebra.ext
    change (g.1 * h.1) * X.mat * (g.1 * h.1)ᵀ = g.1 * (h.1 * X.mat * h.1ᵀ) * g.1ᵀ
    simp [Matrix.transpose_mul, mul_assoc]

@[simp, grind =]
theorem mat_so3AdjointRep_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X : SO3LieAlgebra) :
    (so3AdjointRep g X).mat =
      (g : Matrix (Fin 3) (Fin 3) ℝ) * X.mat * (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rfl

/-- Derived Lie algebra representation `dρ : SO3LieAlgebra →ₗ[ℝ] End ℝ (EuclideanSpace ℝ (Fin 3))`
sending `X` to `Matrix.toEuclideanLin X.mat`. -/
noncomputable def so3DerivedRep :
    SO3LieAlgebra →ₗ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin 3)) where
  toFun X := Matrix.toEuclideanLin X.mat
  map_add' X Y := by simp [map_add]
  map_smul' c X := by simp [map_smul]

@[simp, grind =]
theorem so3DerivedRep_apply (X : SO3LieAlgebra) (x : EuclideanSpace ℝ (Fin 3)) :
    so3DerivedRep X x = Matrix.toEuclideanLin X.mat x := by
  rfl

/-- `SO(3)`-equivariance of `so3DerivedRep` with respect to `so3AdjointRep` and `so3Rep`. -/
theorem so3DerivedRep_equivariant (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (X : SO3LieAlgebra) :
    so3DerivedRep (so3AdjointRep g X) =
      (so3Rep g).toLinearMap ∘ₗ so3DerivedRep X ∘ₗ (so3Rep g).symm.toLinearMap := by
  ext x : 1
  have hinv : ((g⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := rfl
  have hsymm : (so3Rep g).symm x =
      Matrix.toEuclideanLin (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ x := by
    rw [← LinearIsometryEquiv.coe_inv, ← map_inv so3Rep g, so3Rep_apply, hinv]
  change so3DerivedRep (so3AdjointRep g X) x = so3Rep g (so3DerivedRep X ((so3Rep g).symm x))
  rw [hsymm, so3DerivedRep_apply, so3DerivedRep_apply, so3Rep_apply, mat_so3AdjointRep_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private def finTwoThreeFun : Fin 3 → Fin 2 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 0
  | 1, 1 => 2
  | 2, 0 => 1
  | 2, 1 => 2

private def finTwoThreeEmb (k : Fin 3) : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono (finTwoThreeFun k) fun i j hij ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> revert hij <;> decide

private def finTwoThreeEmbEquiv : Fin 3 ≃ (Fin 2 ↪o Fin 3) where
  toFun := finTwoThreeEmb
  invFun f := if f 1 = 1 then 0 else if f 0 = 0 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv f := by
    have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
    have hcases : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
      have ha : ∀ a b : Fin 3, a < b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
        decide
      exact ha (f 0) (f 1) h01
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [h1, ↓reduceIte]
      ext i
      fin_cases i <;> simp [finTwoThreeEmb, h0, h1] <;> rfl
    · have h1' : f 1 ≠ 1 := by rw [h1]; decide
      simp only [h1', ↓reduceIte, h0]
      ext i
      fin_cases i <;> simp [finTwoThreeEmb, h0, h1] <;> rfl
    · have h1' : f 1 ≠ 1 := by rw [h1]; decide
      have h0' : f 0 ≠ 0 := by rw [h0]; decide
      simp only [h1', h0', ↓reduceIte]
      ext i
      fin_cases i <;> simp [finTwoThreeEmb, h0, h1] <;> rfl

/-- Explicit computation of Domokos's invariant `F_2` for `SO(3)` acting on `ℝ³`:
`domokosPoly so3DerivedRep 2 x = (x₀² + x₁² + x₂²)²`. -/
theorem domokosPoly_so3_two_eq (x : EuclideanSpace ℝ (Fin 3)) :
    domokosPoly so3DerivedRep 2 x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
  let ak := SO3LieAlgebra.stdBasis
  let bV := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [domokosPoly_eq_sum_sq_minors so3DerivedRep 2 ak bV x]
  let e : Fin 3 ≃ powersetCard (Fin 3) 2 := finTwoThreeEmbEquiv.trans ofFinEmbEquiv
  let A := LinearMap.toMatrix ak.toBasis bV.toBasis (orbitalMap so3DerivedRep x)
  change (∑ I : powersetCard (Fin 3) 2, ∑ J : powersetCard (Fin 3) 2,
      (A.submatrix (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det ^ 2) = _
  rw [← e.sum_comp]
  have hsum_inner : ∀ I : powersetCard (Fin 3) 2,
      (∑ J : powersetCard (Fin 3) 2,
        (A.submatrix (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det ^ 2) =
      ∑ k : Fin 3, (A.submatrix (ofFinEmbEquiv.symm (e k)) (ofFinEmbEquiv.symm I)).det ^ 2 :=
    fun I ↦ (e.sum_comp _).symm
  have he : ∀ k : Fin 3, ⇑(ofFinEmbEquiv.symm (e k)) = finTwoThreeFun k := fun k ↦ by
    have h1 : ofFinEmbEquiv.symm (e k) = finTwoThreeEmb k :=
      ofFinEmbEquiv.symm_apply_apply (finTwoThreeEmb k)
    rw [h1]
    rfl
  simp_rw [hsum_inner]
  have hdet_eq : ∀ k l : Fin 3,
      (A.submatrix (ofFinEmbEquiv.symm (e k)) (ofFinEmbEquiv.symm (e l))).det =
      A (finTwoThreeFun k 0) (finTwoThreeFun l 0) * A (finTwoThreeFun k 1) (finTwoThreeFun l 1) -
      A (finTwoThreeFun k 0) (finTwoThreeFun l 1) * A (finTwoThreeFun k 1) (finTwoThreeFun l 0) :=
    fun k l ↦ by
      rw [Matrix.det_fin_two]
      simp [Matrix.submatrix_apply, he]
  simp_rw [hdet_eq, Fin.sum_univ_three, finTwoThreeFun]
  have hA : ∀ i j : Fin 3, A i j =
      (SO3LieAlgebra.hat (Pi.single j 1)).mat.mulVec x.ofLp i := fun i j ↦ by
    dsimp [A]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, bV.repr_apply_apply, EuclideanSpace.basisFun_apply,
      orbitalMap_apply, so3DerivedRep_apply]
    have hak : ak j = SO3LieAlgebra.hat (Pi.single j 1) := by
      simp [ak, SO3LieAlgebra.stdBasis, SO3LieAlgebra.hatLinearEquiv]
    rw [hak]
    simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h00 : A 0 0 = 0 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h01 : A 0 1 = x 2 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h02 : A 0 2 = -x 1 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h10 : A 1 0 = -x 2 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h11 : A 1 1 = 0 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h12 : A 1 2 = x 0 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h20 : A 2 0 = x 1 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h21 : A 2 1 = -x 0 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h22 : A 2 2 = 0 := by
    simp [hA, SO3LieAlgebra.mat_hat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

/-- For `SO(3)` acting on `ℝ³`, Domokos's degree-`4` invariant `domokosPoly so3DerivedRep 2 x`
equals `‖x‖ ^ 4`. -/
theorem domokosPoly_so3_two_eq_norm_pow_four (x : EuclideanSpace ℝ (Fin 3)) :
    domokosPoly so3DerivedRep 2 x = ‖x‖ ^ 4 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp
  calc
    domokosPoly so3DerivedRep 2 x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := domokosPoly_so3_two_eq x
    _ = (‖x‖ ^ 2) ^ 2 := by rw [hnorm]
    _ = ‖x‖ ^ 4 := by ring

/-- Concrete verification of the rank-drop criterion for `SO(3)` on `ℝ³`: every nonzero `SO(3)`
orbit is a `2`-sphere of dimension `2`, so `domokosPoly so3DerivedRep 2 x = 0 ↔ x = 0`. -/
@[grind =]
theorem domokosPoly_so3_two_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    domokosPoly so3DerivedRep 2 x = 0 ↔ x = 0 := by
  rw [domokosPoly_so3_two_eq_norm_pow_four, pow_eq_zero_iff (by decide : 4 ≠ 0), norm_eq_zero]

end SO3Witness

end Papers.arxiv_2107_08081
