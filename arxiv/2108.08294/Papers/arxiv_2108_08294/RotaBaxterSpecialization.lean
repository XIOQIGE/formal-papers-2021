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

public import Papers.arxiv_2108_08294.CohomologyMaps

/-!
# Representations and Cohomologies of Rota--Baxter Lie Algebras

This module specializes the general representation and cohomology theory of relative Rota--Baxter
Lie algebras to weight-`0` Rota--Baxter Lie algebras `(g, T)` over an arbitrary commutative ring
`R`. We formalize representations `(W, tau)` of Rota--Baxter Lie algebras, the bridge to
representations of relative Rota--Baxter Lie algebras on `W →^tau W`, the adjoint, dual, and
coadjoint representations, the semidirect product Rota--Baxter Lie algebra `g ⋉ W`, consistency
with associative left Rota--Baxter modules, the Rota--Baxter Lie cochain complex and cohomology
`(rbCochain, dRB, rbCochainComplex, rbCohomology)`, the injective subcomplex embedding
`rbCochainIncl` proving `dRB ∘ dRB = 0`, concrete quotient and low-degree cocycle descriptions in
degrees `1`, `2`, and `3`, and the linear equivalence between Rota--Baxter Lie derivations and
adjoint `1`-cocycles, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_08294.IsLieRotaBaxterRep`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_def`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_iff`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_iff_isRelRotaBaxterRep`: representations of a
  Rota--Baxter Lie algebra `(g, T)` and equivalence with `IsRelRotaBaxterRep`.
* `Papers.arxiv_2108_08294.isLieRotaBaxterRep_adjoint`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_dual`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_coadjoint`,
  `Papers.arxiv_2108_08294.semidirectRBOpDual`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterOp_semidirectRBOpDual`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterOp_of_isRotaBaxterOp`,
  `Papers.arxiv_2108_08294.isLieRotaBaxterRep_of_leftRotaBaxterModule`: adjoint, dual, and
  coadjoint representations, semidirect product characterization, and associative consistency.
* `Papers.arxiv_2108_08294.rbCochain`, `Papers.arxiv_2108_08294.hMapRB`,
  `Papers.arxiv_2108_08294.dRBOp`, `Papers.arxiv_2108_08294.dRB`,
  `Papers.arxiv_2108_08294.rbCochainIncl`, `Papers.arxiv_2108_08294.rbCochainIncl_injective`,
  `Papers.arxiv_2108_08294.dRelRB_rbCochainIncl`, `Papers.arxiv_2108_08294.dRB_dRB`,
  `Papers.arxiv_2108_08294.dRB_comp_dRB`: cochains, coboundary operator `𝒟_RB`, subcomplex
  embedding into `relRBCochain`, and `𝒟_RB ∘ 𝒟_RB = 0`.
* `Papers.arxiv_2108_08294.rbCochainComplex`, `Papers.arxiv_2108_08294.rbCohomology`,
  `Papers.arxiv_2108_08294.rbCohomologyEquivQuotient`,
  `Papers.arxiv_2108_08294.rbCohomologyQuotientMk_eq_iff`,
  `Papers.arxiv_2108_08294.firstRbCohomologyEquivKer`,
  `Papers.arxiv_2108_08294.nontrivial_rbCohomology_of_exists`: cochain complex and cohomology in
  `ModuleCat R` with concrete quotient equivalences.
* `Papers.arxiv_2108_08294.mem_ker_dRB_one_iff`,
  `Papers.arxiv_2108_08294.rbDerivationEquivOneCocycle`,
  `Papers.arxiv_2108_08294.mem_ker_dRB_two_iff`,
  `Papers.arxiv_2108_08294.mem_ker_dRB_three_iff`: explicit `1`-, `2`-, and `3`-cocycle
  equations and equivalence between derivations on `(g, T)` and adjoint `1`-cocycles.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 6, lines 1338--1449,
with degree-`2` and degree-`3` cocycle equations used in lines 1479--1536):
* Definition 6.1 (lines 1343--1349) and Theorem 6.7 proof bridge (line 1427):
  `IsLieRotaBaxterRep`, `isLieRotaBaxterRep_iff_isRelRotaBaxterRep`.
* Example 6.2 (lines 1354--1358): `isLieRotaBaxterRep_adjoint`.
* Proposition 6.3 (lines 1362--1364) and Example 6.4 (lines 1365--1368):
  `isLieRotaBaxterRep_dual`, `isLieRotaBaxterRep_coadjoint`.
* Proposition 6.5 (lines 1372--1381): `semidirectRBOpDual`,
  `isLieRotaBaxterOp_semidirectRBOpDual`, `isLieRotaBaxterOp_semidirectRBOpDual_iff`.
* Remark 6.6 (lines 1382--1391): `isLieRotaBaxterOp_of_isRotaBaxterOp`,
  `isLieRotaBaxterRep_of_leftRotaBaxterModule`.
* Equations (1395--1422), Theorem 6.7 (lines 1423--1430), and Definition 6.8 (lines 1431--1433):
  `rbCochain`, `hMapRB`, `dRBOp`, `dRB`, `rbCochainIncl`, `dRelRB_rbCochainIncl`, `dRB_dRB`,
  `rbCochainComplex`, `rbCohomology`.
* Equations (1435--1442) and Proposition 6.9 (lines 1446--1448): `mem_ker_dRB_one_iff`,
  `firstRbCohomologyEquivKer`, `rbDerivationEquivOneCocycle`.
* Equations (1489--1508, 1518--1535): `dRB_two_snd_apply`, `mem_ker_dRB_two_iff`,
  `dRB_three_snd_apply`, `mem_ker_dRB_three_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open CategoryTheory LieAlgebra

/-! ### 1. Representations of Rota--Baxter Lie Algebras -/

section Representations

/-- A **representation** of a Rota--Baxter Lie algebra `(g, T)` on a `g`-Lie module `W` with
respect to an `R`-linear endomorphism `tau : W →ₗ[R] W` satisfies
`⁅T x, tau w⁆ = tau ⁅T x, w⁆ + tau ⁅x, tau w⁆` for all `x : g` and `w : W`. -/
class IsLieRotaBaxterRep {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) : Prop where
  /-- Compatibility identity `⁅T x, tau w⁆ = tau ⁅T x, w⁆ + tau ⁅x, tau w⁆`. -/
  map_lie_rb_tau (x : g) (w : W) : ⁅T x, tau w⁆ = tau ⁅T x, w⁆ + tau ⁅x, tau w⁆

/-- Definitional characterization of `IsLieRotaBaxterRep`. -/
theorem isLieRotaBaxterRep_def {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    IsLieRotaBaxterRep T tau ↔ ∀ (x : g) (w : W), ⁅T x, tau w⁆ = tau ⁅T x, w⁆ + tau ⁅x, tau w⁆ :=
  ⟨fun h ↦ h.map_lie_rb_tau, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `IsLieRotaBaxterRep T tau`. -/
@[simp, grind =]
theorem isLieRotaBaxterRep_iff {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    {T : g →ₗ[R] g} {tau : W →ₗ[R] W} :
    IsLieRotaBaxterRep T tau ↔ ∀ (x : g) (w : W), ⁅T x, tau w⁆ = tau ⁅T x, w⁆ + tau ⁅x, tau w⁆ :=
  isLieRotaBaxterRep_def T tau

/-- Every weight-`0` Lie Rota--Baxter operator `T : g →ₗ[R] g` is a relative Rota--Baxter operator
with respect to the adjoint representation of `g` on itself. -/
instance instIsRelRotaBaxterOpOfIsLieRotaBaxterOp {R g : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] (T : g →ₗ[R] g) [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] :
    IsRelRotaBaxterOp T :=
  (isRelRotaBaxterOp_self_iff_isLieRotaBaxterOp T).mpr inferInstance

/-- A `g`-Lie module `W` equipped with `tau : W →ₗ[R] W` is a representation of the Rota--Baxter
Lie algebra `(g, T)` if and only if `(tau : W →ₗ[R] W, LieModule.toEnd R g W)` is a representation
of `T` viewed as a relative Rota--Baxter operator `g →ₗ[R] g`. -/
theorem isLieRotaBaxterRep_iff_isRelRotaBaxterRep {R g W : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    IsLieRotaBaxterRep T tau ↔ IsRelRotaBaxterRep T tau (LieModule.toEnd R g W) := by
  rw [isLieRotaBaxterRep_iff, isRelRotaBaxterRep_iff]
  refine ⟨fun h ↦ ⟨fun x u α ↦ ?_, fun u ξ ↦ ?_⟩, fun ⟨_, h⟩ x w ↦ ?_⟩
  · simp only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply, leibniz_lie x u α]
    abel
  · simpa only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply] using h u ξ
  · simpa only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply] using h x w

/-- Typeclass instance viewing a Rota--Baxter Lie representation `(W, tau)` as a relative
Rota--Baxter representation on `W →^tau W` with action map `LieModule.toEnd R g W`. -/
instance instIsRelRotaBaxterRepOfIsLieRotaBaxterRep {R g W : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) [IsLieRotaBaxterRep T tau] :
    IsRelRotaBaxterRep T tau (LieModule.toEnd R g W) :=
  (isLieRotaBaxterRep_iff_isRelRotaBaxterRep T tau).mp inferInstance

/-- Every weight-`0` Rota--Baxter Lie algebra `(g, T)` admits the **adjoint representation** on
itself with endomorphism `T`. -/
theorem isLieRotaBaxterRep_adjoint {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    (T : g →ₗ[R] g) [hT : RotaBaxter.IsLieRotaBaxterOp (0 : R) T] :
    IsLieRotaBaxterRep T T where
  map_lie_rb_tau x y := by
    simpa only [zero_smul, add_zero, map_add] using hT.map_lie_rotaBaxter x y

/-- Typeclass instance for the adjoint representation of a Rota--Baxter Lie algebra. -/
instance instIsLieRotaBaxterRepAdjoint {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    (T : g →ₗ[R] g) [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] :
    IsLieRotaBaxterRep T T :=
  isLieRotaBaxterRep_adjoint T

/-- If `(W, tau)` is a representation of `(g, T)`, then `(Module.Dual R W, -tau.dualMap)` is also
a representation of `(g, T)`, called the **dual representation**. -/
theorem isLieRotaBaxterRep_dual {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) [hrep : IsLieRotaBaxterRep T tau] :
    IsLieRotaBaxterRep T (-tau.dualMap) where
  map_lie_rb_tau x ε := by
    ext w
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, Module.Dual.lie_apply,
      LinearMap.add_apply, hrep.map_lie_rb_tau x w, map_add, neg_neg]
    abel

/-- Typeclass instance for the dual representation of a Rota--Baxter Lie algebra. -/
instance instIsLieRotaBaxterRepDual {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
    (T : g →ₗ[R] g) (tau : W →ₗ[R] W) [IsLieRotaBaxterRep T tau] :
    IsLieRotaBaxterRep T (-tau.dualMap) :=
  isLieRotaBaxterRep_dual T tau

/-- Every weight-`0` Rota--Baxter Lie algebra `(g, T)` admits the **coadjoint representation** on
`Module.Dual R g` with endomorphism `-T.dualMap`. -/
theorem isLieRotaBaxterRep_coadjoint {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    (T : g →ₗ[R] g) [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] :
    IsLieRotaBaxterRep T (-T.dualMap) :=
  isLieRotaBaxterRep_dual T T

/-- Typeclass instance for the coadjoint representation of a Rota--Baxter Lie algebra. -/
instance instIsLieRotaBaxterRepCoadjoint {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    (T : g →ₗ[R] g) [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] :
    IsLieRotaBaxterRep T (-T.dualMap) :=
  isLieRotaBaxterRep_coadjoint T

section Semidirect

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W]

/-- The direct-sum linear operator `⟨x, w⟩ ↦ ⟨T x, tau w⟩` on `SemidirectLie g W`. -/
def semidirectRBOpDual (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    SemidirectLie g W →ₗ[R] SemidirectLie g W where
  toFun z := ⟨T z.fst, tau z.snd⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Definitional formula for `semidirectRBOpDual`. -/
theorem semidirectRBOpDual_def (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    ⇑(semidirectRBOpDual T tau) = fun z ↦ ⟨T z.fst, tau z.snd⟩ := by
  rfl

/-- Pointwise evaluation of `semidirectRBOpDual T tau`. -/
@[simp, grind =]
theorem semidirectRBOpDual_apply (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (z : SemidirectLie g W) :
    semidirectRBOpDual T tau z = ⟨T z.fst, tau z.snd⟩ := by
  rfl

variable [LieRingModule g W] [LieModule R g W]

/-- For any representation `(W, tau)` of a weight-`0` Rota--Baxter Lie algebra `(g, T)`,
`semidirectRBOpDual T tau` is a weight-`0` Rota--Baxter operator on `SemidirectLie g W`. -/
theorem isLieRotaBaxterOp_semidirectRBOpDual (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
    [hT : RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [hrep : IsLieRotaBaxterRep T tau] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOpDual T tau) where
  map_lie_rotaBaxter z₁ z₂ := by
    ext
    · simpa only [semidirectRBOpDual_apply, SemidirectLie.lie_fst, SemidirectLie.add_fst,
        SemidirectLie.smul_fst] using hT.map_lie_rotaBaxter z₁.fst z₂.fst
    · simp only [semidirectRBOpDual_apply, SemidirectLie.lie_snd, zero_smul, add_zero,
        SemidirectLie.add_snd, map_add, map_sub, hrep.map_lie_rb_tau]
      abel

/-- Typeclass instance for `isLieRotaBaxterOp_semidirectRBOpDual`. -/
instance instIsLieRotaBaxterOpSemidirectRBOpDual (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
    [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOpDual T tau) :=
  isLieRotaBaxterOp_semidirectRBOpDual T tau

/-- Semidirect product characterization: `semidirectRBOpDual T tau` is a weight-`0` Rota--Baxter
operator on `SemidirectLie g W` if and only if `T` is a weight-`0` Rota--Baxter operator on `g`
and `(W, tau)` is a representation of `(g, T)`. -/
theorem isLieRotaBaxterOp_semidirectRBOpDual_iff (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (semidirectRBOpDual T tau) ↔
      RotaBaxter.IsLieRotaBaxterOp (0 : R) T ∧ IsLieRotaBaxterRep T tau := by
  refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x w ↦ ?_⟩⟩, fun ⟨hT, hrep⟩ ↦
    @isLieRotaBaxterOp_semidirectRBOpDual R g W _ _ _ _ _ _ _ T tau hT hrep⟩
  · have hxy := congrArg SemidirectLie.fst (h.map_lie_rotaBaxter ⟨x, 0⟩ ⟨y, 0⟩)
    simpa only [semidirectRBOpDual_apply, SemidirectLie.lie_fst, SemidirectLie.add_fst,
      SemidirectLie.smul_fst] using hxy
  · have hxw := congrArg SemidirectLie.snd (h.map_lie_rotaBaxter ⟨x, 0⟩ ⟨0, w⟩)
    simpa only [semidirectRBOpDual_apply, SemidirectLie.lie_snd, zero_smul, add_zero,
      SemidirectLie.add_snd, map_zero, zero_lie, sub_zero, map_add] using hxw

end Semidirect

section AssociativeConsistency

attribute [local instance 200] LieRing.ofAssociativeRing

/-- Every weight-`0` associative Rota--Baxter algebra `(A, T)` induces a weight-`0` Rota--Baxter
Lie algebra structure on `A` equipped with the commutator Lie bracket. -/
theorem isLieRotaBaxterOp_of_isRotaBaxterOp {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : A →ₗ[R] A) [hT : RotaBaxter.IsRotaBaxterOp (0 : R) T] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) T where
  map_lie_rotaBaxter x y := by
    have h1 := hT.map_mul_rotaBaxter x y
    have h2 := hT.map_mul_rotaBaxter y x
    simp only [zero_smul, add_zero, map_add] at h1 h2 ⊢
    simp only [LieRing.of_associative_ring_bracket, h1, h2, map_sub]
    abel

section ModuleConsistency

attribute [local instance 200] LieRingModule.ofAssociativeModule LieModule.ofAssociativeModule

/-- Every left Rota--Baxter module `(M, tau)` over an associative Rota--Baxter algebra `(A, T)`
satisfying `T a • tau m = tau (a • tau m + T a • m)` induces a representation of the commutator
Rota--Baxter Lie algebra `(A, T)` on `M`. -/
theorem isLieRotaBaxterRep_of_leftRotaBaxterModule {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (T : A →ₗ[R] A) (tau : M →ₗ[R] M)
    (htau : ∀ (a : A) (m : M), T a • tau m = tau (a • tau m + T a • m)) :
    IsLieRotaBaxterRep T tau where
  map_lie_rb_tau a m := by
    change T a • tau m = tau (T a • m) + tau (a • tau m)
    rw [htau a m, map_add, add_comm]

end ModuleConsistency

end AssociativeConsistency

end Representations

/-! ### 2. Cochains, Differentials, and Subcomplex Embedding -/

section CochainsAndDifferential

section Cochains

variable (R g W : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W]

/-- Degree-`n` cochains `ℭ^n(g, T; W)` of a Rota--Baxter Lie algebra `(g, T)` with coefficients
in `(W, tau)`: `0` in degree `0`, `g →ₗ[R] W` in degree `1`, and
`(g [⋀^Fin (n + 2)]→ₗ[R] W) × (g [⋀^Fin (n + 1)]→ₗ[R] W)` in degree `n + 2`. -/
abbrev rbCochain : ℕ → Type _
  | 0 => Fin 0 → (g →ₗ[R] W)
  | 1 => g →ₗ[R] W
  | n + 2 => (g [⋀^Fin (n + 2)]→ₗ[R] W) × (g [⋀^Fin (n + 1)]→ₗ[R] W)

/-- Additive commutative group structure on `rbCochain R g W n`. -/
instance (priority := 100) instAddCommGroupRbCochain :
    ∀ n : ℕ, AddCommGroup (rbCochain R g W n)
  | 0 => Pi.addCommGroup
  | 1 => LinearMap.addCommGroup
  | _ + 2 => inferInstanceAs (AddCommGroup (_ × _))

/-- `R`-module structure on `rbCochain R g W n`. -/
instance (priority := 100) instModuleRbCochain :
    ∀ n : ℕ, Module R (rbCochain R g W n)
  | 0 => Pi.module _ _ _
  | 1 => LinearMap.module
  | _ + 2 => inferInstanceAs (Module R (_ × _))

end Cochains

section HMapRB

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W]

private theorem comp_update_id_eq {n : ℕ} (T : g →ₗ[R] g) (i : Fin n) (v : Fin n → g) :
    (fun k ↦ Function.update (fun _ : Fin n ↦ T) i LinearMap.id k (v k)) =
      Function.update (T ∘ v) i (v i) := by
  funext k
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

private def hMapRBSumAlt (T : g →ₗ[R] g) (tau : W →ₗ[R] W) {n : ℕ}
    (f : g [⋀^Fin n]→ₗ[R] W) : g [⋀^Fin n]→ₗ[R] W where
  toMultilinearMap :=
    ∑ i : Fin n, tau.compMultilinearMap
      (f.toMultilinearMap.compLinearMap (Function.update (fun _ : Fin n ↦ T) i LinearMap.id))
  map_eq_zero_of_eq' v j k hv hjk := by
    suffices (∑ i : Fin n, tau (f (Function.update (T ∘ v) i (v i)))) = 0 by
      change ((∑ i : Fin n, tau.compMultilinearMap
        (f.toMultilinearMap.compLinearMap
          (Function.update (fun _ : Fin n ↦ T) i LinearMap.id))) v) = 0
      simpa only [sum_apply, LinearMap.compMultilinearMap_apply,
        MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap, comp_update_id_eq]
    calc
      (∑ i : Fin n, tau (f (Function.update (T ∘ v) i (v i))))
          = tau (f (Function.update (T ∘ v) j (v j))) +
              tau (f (Function.update (T ∘ v) k (v k))) := by
            refine Fintype.sum_eq_add j k hjk fun i ⟨hij, hik⟩ ↦ ?_
            have heq : Function.update (T ∘ v) i (v i) j = Function.update (T ∘ v) i (v i) k := by
              rw [Function.update_of_ne hij.symm, Function.update_of_ne hik.symm]
              exact congrArg T hv
            rw [f.map_eq_zero_of_eq _ heq hjk, map_zero]
      _ = 0 := by
            have hswap : Function.update (T ∘ v) k (v k) =
                Function.update (T ∘ v) j (v j) ∘ Equiv.swap j k := by
              funext idx
              change Function.update (T ∘ v) k (v k) idx =
                Function.update (T ∘ v) j (v j) (Equiv.swap j k idx)
              rcases eq_or_ne idx j with rfl | hmj
              · rw [Function.update_of_ne hjk, Equiv.swap_apply_left,
                  Function.update_of_ne hjk.symm, Function.comp_apply, Function.comp_apply, hv]
              · rcases eq_or_ne idx k with rfl | hmk
                · rw [Function.update_self, Equiv.swap_apply_right, Function.update_self, hv]
                · rw [Function.update_of_ne hmk, Equiv.swap_apply_of_ne_of_ne hmj hmk,
                    Function.update_of_ne hmj]
            rw [hswap, f.map_swap _ hjk, map_neg, add_neg_cancel]

@[simp]
private theorem hMapRBSumAlt_apply (T : g →ₗ[R] g) (tau : W →ₗ[R] W) {n : ℕ}
    (f : g [⋀^Fin n]→ₗ[R] W) (v : Fin n → g) :
    hMapRBSumAlt T tau f v = ∑ i : Fin n, tau (f (Function.update (T ∘ v) i (v i))) := by
  simp [hMapRBSumAlt, comp_update_id_eq]

/-- The Rota--Baxter connecting operator `h_T : (g [⋀^Fin n]→ₗ[R] W) →ₗ[R] (g [⋀^Fin n]→ₗ[R] W)`
defined by `h_T(f)(v) = (-1)^n f(T ∘ v) - (-1)^n ∑ i, tau (f (Function.update (T ∘ v) i (v i)))`.
-/
def hMapRB (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ) :
    (g [⋀^Fin n]→ₗ[R] W) →ₗ[R] (g [⋀^Fin n]→ₗ[R] W) where
  toFun f := (-1 : ℤ) ^ n • f.compLinearMap T - (-1 : ℤ) ^ n • hMapRBSumAlt T tau f
  map_add' f₁ f₂ := by
    ext v
    simp only [sub_apply, smul_apply, AlternatingMap.compLinearMap_apply, add_apply,
      hMapRBSumAlt_apply, map_add, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r f := by
    ext v
    simp only [sub_apply, smul_apply, AlternatingMap.compLinearMap_apply, hMapRBSumAlt_apply,
      map_smul, RingHom.id_apply, Finset.smul_sum, smul_sub, smul_comm ((-1 : ℤ) ^ n) r]

/-- Pointwise evaluation of `hMapRB T tau n f` on `v : Fin n → g`. -/
@[simp, grind =]
theorem hMapRB_apply (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ)
    (f : g [⋀^Fin n]→ₗ[R] W) (v : Fin n → g) :
    hMapRB T tau n f v =
      (-1 : ℤ) ^ n • f (T ∘ v) -
        (-1 : ℤ) ^ n • ∑ i : Fin n, tau (f (Function.update (T ∘ v) i (v i))) := by
  simp [hMapRB]; rfl

end HMapRB

section DRBDef

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau]

/-- The Rota--Baxter operator differential
`∂ : relRBOpCochain R g W n →ₗ[R] relRBOpCochain R g W (n + 1)` specialized to `(g, T)` and
`(W, tau)`. -/
def dRBOp (n : ℕ) : relRBOpCochain R g W n →ₗ[R] relRBOpCochain R g W (n + 1) :=
  dRelRBOp T tau (LieModule.toEnd R g W) n

/-- Definitional unfolding of `dRBOp` as `dRelRBOp T tau (LieModule.toEnd R g W)`. -/
theorem dRBOp_def (n : ℕ) : dRBOp T tau n = dRelRBOp T tau (LieModule.toEnd R g W) n := by
  rfl

/-- In degree `0`, `dRBOp` vanishes identically. -/
@[simp] theorem dRBOp_zero : dRBOp T tau 0 = 0 := dRelRBOp_zero T tau (LieModule.toEnd R g W)

/-- In degree `1`, `dRBOp` vanishes identically. -/
@[simp] theorem dRBOp_one : dRBOp T tau 1 = 0 := dRelRBOp_one T tau (LieModule.toEnd R g W)

/-- Explicit formula for `dRBOp` in degrees `n + 2`. -/
theorem dRBOp_succ_apply {n : ℕ} (θ : g [⋀^Fin (n + 1)]→ₗ[R] W) (v : Fin (n + 2) → g) :
    dRBOp T tau (n + 2) θ v =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (⁅T (v i), θ (i.removeNth v)⁆ - tau ⁅v i, θ (i.removeNth v)⁆)) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          θ (Matrix.vecCons (⁅T (v i.castSucc), v j.succ⁆ - ⁅T (v j.succ), v i.castSucc⁆)
            (j.removeNth (i.castSucc.removeNth v))) :=
  dRelRBOp_succ_apply T tau (LieModule.toEnd R g W) θ v

/-- The coboundary operator `𝒟_RB : rbCochain R g W n →ₗ[R] rbCochain R g W (n + 1)` of a
Rota--Baxter Lie algebra `(g, T)` with coefficients in a representation `(W, tau)`. -/
def dRB : (n : ℕ) → rbCochain R g W n →ₗ[R] rbCochain R g W (n + 1)
  | 0 => 0
  | 1 =>
    ((TauCeti.LieModule.Cohomology.d R g W 1).comp
        (TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm.toLinearMap).prod
      ((hMapRB T tau 1).comp
        (TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm.toLinearMap)
  | n + 2 =>
    ((TauCeti.LieModule.Cohomology.d R g W (n + 2)).comp (LinearMap.fst R _ _)).prod
      ((dRBOp T tau (n + 2)).comp (LinearMap.snd R _ _) +
        (hMapRB T tau (n + 2)).comp (LinearMap.fst R _ _))

/-- In degree `0`, `dRB` vanishes identically. -/
@[simp] theorem dRB_zero : dRB T tau 0 = 0 := by rfl

/-- First component of `dRB T tau 1 f`. -/
@[simp, grind =]
theorem dRB_one_fst (f : rbCochain R g W 1) :
    (dRB T tau 1 f).1 =
      TauCeti.LieModule.Cohomology.d R g W 1
        ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm f) := by
  rfl

/-- Second component of `dRB T tau 1 f` evaluated on `v : Fin 1 → g`. -/
@[simp, grind =]
theorem dRB_one_snd_apply_fin (f : rbCochain R g W 1) (v : Fin 1 → g) :
    (dRB T tau 1 f).2 v = -f (T (v 0)) + tau (f (v 0)) := by
  change hMapRB T tau 1 ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm f) v = _
  rw [hMapRB_apply, Fin.sum_univ_one]
  simp [TauCeti.LieModule.Cohomology.oneCochainEquiv_symm_apply]

/-- First component of `dRB T tau (n + 2) c`. -/
theorem dRB_succ_fst (n : ℕ) (c : rbCochain R g W (n + 2)) :
    (dRB T tau (n + 2) c).1 = TauCeti.LieModule.Cohomology.d R g W (n + 2) c.1 := by
  rfl

/-- Second component of `dRB T tau (n + 2) c`. -/
theorem dRB_succ_snd (n : ℕ) (c : rbCochain R g W (n + 2)) :
    (dRB T tau (n + 2) c).2 = dRBOp T tau (n + 2) c.2 + hMapRB T tau (n + 2) c.1 := by
  rfl

end DRBDef

section Subcomplex

section InclDef

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W]

private theorem snoc_update_castSucc {α : Type*} {m : ℕ} (y : Fin m → α) (i : Fin m)
    (a x : α) :
    Fin.snoc (α := fun _ ↦ α) (Function.update y i a) x =
      Function.update (Fin.snoc (α := fun _ ↦ α) y x) i.castSucc a := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_lt_last i).ne.symm, Fin.snoc_last]
  · rcases eq_or_ne j i with rfl | hji <;> simp [*]

private theorem snoc_eq_update_last {α : Type*} {m : ℕ} (y : Fin m → α) (a b : α) :
    Fin.snoc (α := fun _ ↦ α) y a =
      Function.update (Fin.snoc (α := fun _ ↦ α) y b) (Fin.last m) a := by
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp

private lemma map_snoc_eq_curryLeft {m : ℕ} (f : g [⋀^Fin (m + 1)]→ₗ[R] W)
    (y : Fin m → g) (x : g) :
    f (Fin.snoc y x) = (-1 : ℤ) ^ m • f.curryLeft x y := by
  rw [← Fin.insertNth_last', f.map_insertNth, Fin.val_last, AlternatingMap.curryLeft_apply_apply]

private lemma neg_one_pow_smul_map_snoc_removeNth {m : ℕ} (f : g [⋀^Fin (m + 1)]→ₗ[R] W)
    (u : Fin (m + 1) → g) (i : Fin (m + 1)) (x : g) :
    (-1 : ℤ) ^ (i : ℕ) • f (Fin.snoc (i.removeNth u) x) =
      (-1 : ℤ) ^ m • f (Function.update u i x) := by
  rw [map_snoc_eq_curryLeft, AlternatingMap.curryLeft_apply_apply,
    ← f.neg_one_pow_smul_map_insertNth i, smul_comm ((-1 : ℤ) ^ (i : ℕ)),
    smul_smul ((-1 : ℤ) ^ (i : ℕ)), ← pow_add, Even.neg_one_pow ⟨(i : ℕ), rfl⟩,
    one_smul, Fin.insertNth_removeNth]

private def snocCurried {n : ℕ} :
    (g [⋀^Fin (n + 2)]→ₗ[R] W) →ₗ[R] (g [⋀^Fin (n + 1)]→ₗ[R] (g →ₗ[R] W)) where
  toFun f :=
    { toFun y :=
        { toFun x := f (Fin.snoc y x)
          map_add' x₁ x₂ := by
            rw [snoc_eq_update_last y (x₁ + x₂) 0, f.map_update_add,
              ← snoc_eq_update_last y x₁ 0, ← snoc_eq_update_last y x₂ 0]
          map_smul' r x := by
            rw [snoc_eq_update_last y (r • x) 0, f.map_update_smul,
              ← snoc_eq_update_last y x 0, RingHom.id_apply] }
      map_update_add' := fun {inst} y i a b ↦ by
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
        ext x
        change f (Fin.snoc (Function.update y i (a + b)) x) =
          f (Fin.snoc (Function.update y i a) x) + f (Fin.snoc (Function.update y i b) x)
        rw [snoc_update_castSucc, snoc_update_castSucc, snoc_update_castSucc, f.map_update_add]
      map_update_smul' := fun {inst} y i r a ↦ by
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin (n + 1))
        ext x
        change f (Fin.snoc (Function.update y i (r • a)) x) =
          r • f (Fin.snoc (Function.update y i a) x)
        rw [snoc_update_castSucc, snoc_update_castSucc, f.map_update_smul]
      map_eq_zero_of_eq' y i j hy hij := by
        ext x
        change f (Fin.snoc y x) = 0
        exact f.map_eq_zero_of_eq (Fin.snoc y x) (by simpa using hy)
          (Fin.castSucc_inj.ne.mpr hij) }
  map_add' _ _ := by ext y x; rfl
  map_smul' _ _ := by ext y x; rfl

/-- Canonical `R`-linear inclusion of Rota--Baxter Lie cochains `rbCochain R g W n` into relative
Rota--Baxter cochains `relRBCochain R g g W W n`, sending `f` in degree `1` to `((f, f), 0)` and
`(f, θ)` in degree `n + 2` to `((f, y ↦ x ↦ f (Fin.snoc y x)), θ)`. -/
def rbCochainIncl (_T : g →ₗ[R] g) (_tau : W →ₗ[R] W) :
    (n : ℕ) → rbCochain R g W n →ₗ[R] relRBCochain R g g W W n
  | 0 => 0
  | 1 =>
    { toFun f := ((f, f), 0)
      map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
      map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _) }
  | _ + 2 =>
    { toFun c := ((c.1, snocCurried c.1), c.2)
      map_add' _ _ := Prod.ext (Prod.ext rfl (by ext y x; rfl)) rfl
      map_smul' _ _ := Prod.ext (Prod.ext rfl (by ext y x; rfl)) rfl }

/-- In degree `0`, `rbCochainIncl` vanishes identically. -/
@[simp]
theorem rbCochainIncl_zero (T : g →ₗ[R] g) (tau : W →ₗ[R] W) :
    rbCochainIncl T tau 0 = 0 := by
  rfl

/-- Evaluation of `rbCochainIncl` in degree `1`. -/
theorem rbCochainIncl_one_apply (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (f : rbCochain R g W 1) :
    rbCochainIncl T tau 1 f = ((f, f), 0) := by
  rfl

/-- First-first component of `rbCochainIncl` in degree `n + 2`. -/
theorem rbCochainIncl_succ_fst_fst (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ)
    (c : rbCochain R g W (n + 2)) :
    (rbCochainIncl T tau (n + 2) c).1.1 = c.1 := by
  rfl

/-- First-second component of `rbCochainIncl` in degree `n + 2`. -/
theorem rbCochainIncl_succ_fst_snd_apply (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ)
    (c : rbCochain R g W (n + 2)) (y : Fin (n + 1) → g) (x : g) :
    (rbCochainIncl T tau (n + 2) c).1.2 y x = c.1 (Fin.snoc y x) := by
  rfl

/-- Second component of `rbCochainIncl` in degree `n + 2`. -/
theorem rbCochainIncl_succ_snd (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ)
    (c : rbCochain R g W (n + 2)) :
    (rbCochainIncl T tau (n + 2) c).2 = c.2 := by
  rfl

/-- Degreewise injectivity of `rbCochainIncl`. -/
theorem rbCochainIncl_injective (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (n : ℕ) :
    Function.Injective (rbCochainIncl T tau n) := by
  cases n with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ m =>
    cases m with
    | zero => exact fun _ _ h ↦ congrArg (fun p ↦ p.1.1) h
    | succ k =>
      intro c₁ c₂ h
      exact Prod.ext
        (congrArg (fun p : relRBCochain R g g W W (k + 2) ↦ p.1.1) h)
        (congrArg (fun p : relRBCochain R g g W W (k + 2) ↦ p.2) h)

/-- In degree `n + 2`, `hMap T tau (n + 2)` on `(rbCochainIncl T tau (n + 2) c).1` agrees with
`hMapRB T tau (n + 2) c.1`. -/
private lemma hMap_rbCochainIncl_succ (T : g →ₗ[R] g) (tau : W →ₗ[R] W) (k : ℕ)
    (c : rbCochain R g W (k + 2)) :
    hMap T tau (k + 2) (rbCochainIncl T tau (k + 2) c).1 = hMapRB T tau (k + 2) c.1 := by
  ext v
  rw [hMap_succ_apply, hMapRB_apply, rbCochainIncl_succ_fst_fst]
  have hsum : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      tau ((rbCochainIncl T tau (k + 2) c).1.2 (T ∘ i.removeNth v) (v i))) =
      -((-1 : ℤ) ^ (k + 2) • ∑ i : Fin (k + 2), tau (c.1 (Function.update (T ∘ v) i (v i)))) := by
    rw [pow_succ, mul_neg_one, neg_smul, neg_neg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrem : T ∘ i.removeNth v = i.removeNth (T ∘ v) :=
      funext fun j ↦ by simp [Fin.removeNth_apply]
    rw [rbCochainIncl_succ_fst_snd_apply, hrem, ← map_zsmul,
      neg_one_pow_smul_map_snoc_removeNth, map_zsmul]
  rw [hsum, sub_eq_add_neg]

end InclDef

section Intertwining

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau]

private lemma deltaLieRep_rbCochainIncl_one_snd (f : rbCochain R g W 1) (y : Fin 1 → g) (u : g) :
    (deltaLieRep (LieModule.toEnd R g W) 1 (rbCochainIncl T tau 1 f).1).2 y u =
      TauCeti.LieModule.Cohomology.d R g W 1
        ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm f) (Fin.snoc y u) := by
  have hy : Fin.snoc y u = ![y 0, u] := funext fun i ↦ by fin_cases i <;> rfl
  have hd := dRelRB_one_fst_fst_apply T tau (LieModule.toEnd R g W)
    (rbCochainIncl T tau 1 f) (y 0) u
  rw [dRelRB_apply_fst, deltaLieRep_one_fst, rbCochainIncl_one_apply] at hd
  rw [hy, hd, rbCochainIncl_one_apply, deltaLieRep_one_snd_apply]
  simp only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply]
  abel

omit [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau] in
private lemma deltaLieRep_rbCochainIncl_succ_snd (k : ℕ) (c : rbCochain R g W (k + 2))
    (x : Fin (k + 2) → g) (u : g) :
    (deltaLieRep (LieModule.toEnd R g W) (k + 2) (rbCochainIncl T tau (k + 2) c).1).2 x u =
      TauCeti.LieModule.Cohomology.d R g W (k + 2) c.1 (Fin.snoc x u) := by
  rw [map_snoc_eq_curryLeft, TauCeti.LieModule.Cohomology.curryLeft_d_succ,
    sub_apply, smul_sub]
  have hcur : (-1 : ℤ) ^ (k + 2) •
      (TauCeti.LieModule.Cohomology.d R g W (k + 1) (c.1.curryLeft u) x) =
      -(TauCeti.LieModule.Cohomology.d R g W (k + 1)
        ((-1 : ℤ) ^ (k + 1) • c.1.curryLeft u) x) := by
    rw [pow_succ, mul_neg_one, neg_smul, ← smul_apply, ← map_zsmul]
  have hlie : (-1 : ℤ) ^ (k + 2) • ((⁅u, c.1⁆ : g [⋀^Fin (k + 2)]→ₗ[R] W) x) =
      -((-1 : ℤ) ^ (k + 1) • ⁅u, c.1 x⁆) -
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 (Fin.snoc (i.removeNth x) ⁅x i, u⁆) := by
    rw [AlternatingMap.lie_apply, pow_succ, mul_neg_one, neg_smul, smul_sub, neg_sub]
    suffices (-1 : ℤ) ^ (k + 1) • (∑ i : Fin (k + 2), c.1 (Function.update x i ⁅u, x i⁆)) =
        -(∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • c.1 (Fin.snoc (i.removeNth x) ⁅x i, u⁆)) by
      rw [this]; abel
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← neg_one_pow_smul_map_snoc_removeNth c.1 x i ⁅u, x i⁆, ← lie_skew u (x i),
      snoc_eq_update_last (α := g) (i.removeNth x) (-⁅x i, u⁆) 0, c.1.map_update_neg,
      ← snoc_eq_update_last (α := g) (i.removeNth x) ⁅x i, u⁆ 0, smul_neg]
  have hc1 : (rbCochainIncl T tau (k + 2) c).1.1 = c.1 := rfl
  have hc2 : ∀ (z : Fin (k + 1) → g) (w : g),
      (rbCochainIncl T tau (k + 2) c).1.2 z w = c.1 (Fin.snoc z w) := fun _ _ ↦ rfl
  rw [hcur, sub_neg_eq_add, hlie, TauCeti.LieModule.Cohomology.d_succ_apply,
    deltaLieRep_succ_snd_apply, hc1]
  simp_rw [hc2]
  simp only [smul_apply, ← map_snoc_eq_curryLeft, LieHom.coe_toLinearMap,
    LieModule.toEnd_apply_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- `rbCochainIncl` intertwines the Rota--Baxter Lie differential `dRB T tau n` with the relative
Rota--Baxter differential `dRelRB T tau (LieModule.toEnd R g W) n`. -/
theorem dRelRB_rbCochainIncl (n : ℕ) (c : rbCochain R g W n) :
    dRelRB T tau (LieModule.toEnd R g W) n (rbCochainIncl T tau n c) =
      rbCochainIncl T tau (n + 1) (dRB T tau n c) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [dRelRB_apply_fst, deltaLieRep_one_fst, rbCochainIncl_one_apply,
          rbCochainIncl_succ_fst_fst, dRB_one_fst]
      · ext y u
        rw [dRelRB_apply_fst, rbCochainIncl_succ_fst_snd_apply, dRB_one_fst]
        exact deltaLieRep_rbCochainIncl_one_snd T tau c y u
      · ext v
        rw [dRelRB_apply_snd, dRelRBOp_one, LinearMap.zero_apply, zero_add, hMap_one_apply,
          rbCochainIncl_succ_snd, dRB_one_snd_apply_fin, rbCochainIncl_one_apply]
    | succ k =>
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · rw [dRelRB_apply_fst, deltaLieRep_succ_fst, rbCochainIncl_succ_fst_fst,
          rbCochainIncl_succ_fst_fst, dRB_succ_fst]
      · ext x u
        rw [dRelRB_apply_fst, rbCochainIncl_succ_fst_snd_apply, dRB_succ_fst]
        exact deltaLieRep_rbCochainIncl_succ_snd T tau k c x u
      · rw [dRelRB_apply_snd, rbCochainIncl_succ_snd, rbCochainIncl_succ_snd, dRB_succ_snd,
          dRBOp_def, hMap_rbCochainIncl_succ]

/-- Linear-map composition form of `dRelRB_rbCochainIncl`. -/
theorem dRelRB_comp_rbCochainIncl (n : ℕ) :
    (dRelRB T tau (LieModule.toEnd R g W) n).comp (rbCochainIncl T tau n) =
      (rbCochainIncl T tau (n + 1)).comp (dRB T tau n) :=
  LinearMap.ext (dRelRB_rbCochainIncl T tau n)

/-- The Rota--Baxter Lie coboundary operator squares to zero: `𝒟_RB^{n+1} (𝒟_RB^n c) = 0`. -/
theorem dRB_dRB (n : ℕ) (c : rbCochain R g W n) :
    dRB T tau (n + 1) (dRB T tau n c) = 0 := by
  apply rbCochainIncl_injective T tau (n + 2)
  rw [map_zero, ← dRelRB_rbCochainIncl, ← dRelRB_rbCochainIncl, dRelRB_dRelRB]

/-- Composition form of `dRB_dRB`: `(dRB T tau (n + 1)).comp (dRB T tau n) = 0`. -/
theorem dRB_comp_dRB (n : ℕ) :
    (dRB T tau (n + 1)).comp (dRB T tau n) = 0 :=
  LinearMap.ext (dRB_dRB T tau n)

end Intertwining

end Subcomplex

end CochainsAndDifferential

/-! ### 3. Cochain Complex and Cohomology in `ModuleCat R` -/

section Complexes

universe u v

variable {R : Type u} {g W : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau]

/-- The cochain complex `(ℭ^•(g, T; W), 𝒟_RB)` in `CochainComplex (ModuleCat R) ℕ` of a
Rota--Baxter Lie algebra `(g, T)` with coefficients in `(W, tau)`. -/
noncomputable def rbCochainComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (rbCochain R g W n))
    (fun n ↦ ModuleCat.ofHom (dRB T tau n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, dRB_comp_dRB, ModuleCat.ofHom_zero]

/-- Degree-`n` term of `rbCochainComplex T tau`. -/
@[simp]
theorem rbCochainComplex_X (n : ℕ) :
    (rbCochainComplex T tau).X n = ModuleCat.of R (rbCochain R g W n) := by
  rfl

/-- Differential of `rbCochainComplex T tau` from degree `n` to degree `n + 1`. -/
@[simp]
theorem rbCochainComplex_d_succ (n : ℕ) :
    (rbCochainComplex T tau).d n (n + 1) =
      eqToHom (rbCochainComplex_X T tau n) ≫
        ModuleCat.ofHom (dRB T tau n) ≫
          eqToHom (rbCochainComplex_X T tau (n + 1)).symm := by
  have hd :
      (CochainComplex.of (fun k ↦ ModuleCat.of R (rbCochain R g W k))
        (fun k ↦ ModuleCat.ofHom (dRB T tau k))
        (fun k ↦ by rw [← ModuleCat.ofHom_comp, dRB_comp_dRB, ModuleCat.ofHom_zero])).d
        n (n + 1) = ModuleCat.ofHom (dRB T tau n) := by
    simp
  exact hd.trans (by
    change ModuleCat.ofHom (dRB T tau n) =
      eqToHom rfl ≫ ModuleCat.ofHom (dRB T tau n) ≫ eqToHom rfl
    simp)

/-- The `n`-th cohomology module `ℋ^n(g, T; W)` of a Rota--Baxter Lie algebra `(g, T)` with
coefficients in `(W, tau)`. -/
noncomputable abbrev rbCohomology (n : ℕ) : ModuleCat.{v} R :=
  (rbCochainComplex T tau).homology n

/-- Explicit `R`-linear equivalence identifying `rbCohomology T tau (n + 1)` with the concrete
quotient of `(n + 1)`-cocycles `ker (dRB T tau (n + 1))` by `(n + 1)`-coboundaries
`range (dRB T tau n)`. -/
noncomputable def rbCohomologyEquivQuotient (n : ℕ) :
    rbCohomology T tau (n + 1) ≃ₗ[R]
      LinearMap.ker (dRB T tau (n + 1)) ⧸
        LinearMap.range ((dRB T tau n).codRestrict
          (LinearMap.ker (dRB T tau (n + 1))) (dRB_dRB T tau n)) := by
  let K := rbCochainComplex T tau
  let S₀ := ShortComplex.moduleCatMk (dRB T tau n) (dRB T tau (n + 1)) (dRB_comp_dRB T tau n)
  let eSc : K.sc' n (n + 1) (n + 2) ≅ S₀ :=
    ShortComplex.isoMk
      (eqToIso (rbCochainComplex_X T tau n))
      (eqToIso (rbCochainComplex_X T tau (n + 1)))
      (eqToIso (rbCochainComplex_X T tau (n + 2)))
      (by
        change eqToHom (rbCochainComplex_X T tau n) ≫ ModuleCat.ofHom (dRB T tau n) =
          K.d n (n + 1) ≫ eqToHom (rbCochainComplex_X T tau (n + 1))
        rw [rbCochainComplex_d_succ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id])
      (by
        change eqToHom (rbCochainComplex_X T tau (n + 1)) ≫ ModuleCat.ofHom (dRB T tau (n + 1)) =
          K.d (n + 1) (n + 2) ≫ eqToHom (rbCochainComplex_X T tau (n + 2))
        rw [rbCochainComplex_d_succ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id])
  exact ((K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso eSc) ≪≫ S₀.moduleCatHomologyIso).toLinearEquiv

/-- Two `(n + 1)`-cocycles represent the same class in the concrete Rota--Baxter cohomology
quotient if and only if their difference lies in `LinearMap.range (dRB T tau n)`. -/
theorem rbCohomologyQuotientMk_eq_iff {n : ℕ}
    (x y : LinearMap.ker (dRB T tau (n + 1))) :
    (Submodule.Quotient.mk x :
        LinearMap.ker (dRB T tau (n + 1)) ⧸
          LinearMap.range ((dRB T tau n).codRestrict
            (LinearMap.ker (dRB T tau (n + 1))) (dRB_dRB T tau n))) =
      Submodule.Quotient.mk y ↔
        ∃ b : rbCochain R g W n,
          dRB T tau n b = (x : rbCochain R g W (n + 1)) - y := by
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Since `ℭ^0(g, T; W) = 0`, the first Rota--Baxter cohomology module `rbCohomology T tau 1` is
`R`-linearly equivalent to the module of `1`-cocycles `LinearMap.ker (dRB T tau 1)`. -/
noncomputable def firstRbCohomologyEquivKer :
    rbCohomology T tau 1 ≃ₗ[R] LinearMap.ker (dRB T tau 1) :=
  (rbCohomologyEquivQuotient T tau 0).trans <|
    Submodule.quotEquivOfEqBot _ <| le_bot_iff.mp fun x hx ↦ by
      obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hx
      change ((dRB T tau 0).codRestrict _ _ b) = 0
      ext1; simp

/-- Any `(n + 1)`-cocycle in `ker (dRB T tau (n + 1))` not in `range (dRB T tau n)` witnesses
nontriviality of `rbCohomology T tau (n + 1)`. -/
theorem nontrivial_rbCohomology_of_exists {n : ℕ} (c : rbCochain R g W (n + 1))
    (hc_ker : dRB T tau (n + 1) c = 0)
    (hc_not_range : c ∉ LinearMap.range (dRB T tau n)) :
    Nontrivial (rbCohomology T tau (n + 1)) := by
  let p := LinearMap.range ((dRB T tau n).codRestrict
    (LinearMap.ker (dRB T tau (n + 1))) (dRB_dRB T tau n))
  have hq : (Submodule.Quotient.mk ⟨c, hc_ker⟩ : LinearMap.ker (dRB T tau (n + 1)) ⧸ p) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h0
    obtain ⟨b, hb⟩ := h0
    exact hc_not_range ⟨b, congrArg Subtype.val hb⟩
  have : Nontrivial (LinearMap.ker (dRB T tau (n + 1)) ⧸ p) :=
    ⟨⟨Submodule.Quotient.mk ⟨c, hc_ker⟩, 0, hq⟩⟩
  exact (rbCohomologyEquivQuotient T tau n).symm.injective.nontrivial

end Complexes

/-! ### 4. Low-Degree Differential Formulas, Cocycle Characterizations, and Derivations -/

section LowDegree

private lemma vecOne_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma vecTwo_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecThree_eq {α : Type*} (v : Fin 3 → α) : v = ![v 0, v 1, v 2] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma vecFour_eq {α : Type*} (v : Fin 4 → α) : v = ![v 0, v 1, v 2, v 3] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma map_pair_swap {R g W : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup W] [Module R W] (f : g [⋀^Fin 2]→ₗ[R] W) (a b : g) :
    f ![b, a] = -f ![a, b] := by
  have h : (![b, a] : Fin 2 → g) = ![a, b] ∘ Equiv.swap 0 1 :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h, f.map_swap _ (by decide)]

private lemma map_triple_swap_12 {R g W : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup W] [Module R W] (f : g [⋀^Fin 3]→ₗ[R] W) (a b c : g) :
    f ![a, c, b] = -f ![a, b, c] := by
  have h : (![a, c, b] : Fin 3 → g) = ![a, b, c] ∘ Equiv.swap 1 2 :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [h, f.map_swap _ (by decide)]

private lemma map_triple_cycle {R g W : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    [AddCommGroup W] [Module R W] (f : g [⋀^Fin 3]→ₗ[R] W) (a b c : g) :
    f ![b, c, a] = f ![a, b, c] := by
  have h01 : (![b, a, c] : Fin 3 → g) = ![a, b, c] ∘ Equiv.swap 0 1 :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [map_triple_swap_12 f b a c, h01, f.map_swap _ (by decide), neg_neg]

section GeneralCoeffs

variable {R g W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W]
  (T : g →ₗ[R] g) (tau : W →ₗ[R] W)
  [RotaBaxter.IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep T tau]

/-- Pointwise evaluation of `(dRB T tau 1 f).1` on `![x, y]`. -/
theorem dRB_one_fst_apply (f : rbCochain R g W 1) (x y : g) :
    (dRB T tau 1 f).1 ![x, y] = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ := by
  have h := congrArg (fun p ↦ p.1.1 ![x, y]) (dRelRB_rbCochainIncl T tau 1 f)
  rw [rbCochainIncl_succ_fst_fst T tau 0, dRelRB_one_fst_fst_apply, rbCochainIncl_one_apply] at h
  exact h.symm

/-- Pointwise evaluation of `(dRB T tau 1 f).2` on `![x]`. -/
theorem dRB_one_snd_apply (f : rbCochain R g W 1) (x : g) :
    (dRB T tau 1 f).2 ![x] = -f (T x) + tau (f x) :=
  dRB_one_snd_apply_fin T tau f ![x]

/-- Combined componentwise formula for `dRB T tau 1 f`. -/
theorem dRB_one_apply (f : rbCochain R g W 1) :
    (∀ x y : g, (dRB T tau 1 f).1 ![x, y] = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆) ∧
      (∀ x : g, (dRB T tau 1 f).2 ![x] = -f (T x) + tau (f x)) :=
  ⟨dRB_one_fst_apply T tau f, dRB_one_snd_apply T tau f⟩

/-- Characterization of `1`-cocycles `f : g →ₗ[R] W` in `LinearMap.ker (dRB T tau 1)`:
`d_CE f = 0` and `f (T x) = tau (f x)` for all `x : g`. -/
theorem mem_ker_dRB_one_iff (f : rbCochain R g W 1) :
    f ∈ LinearMap.ker (dRB T tau 1) ↔
      TauCeti.LieModule.Cohomology.d R g W 1
          ((TauCeti.LieModule.Cohomology.oneCochainEquiv R g W).symm f) = 0 ∧
        ∀ x : g, f (T x) = tau (f x) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, dRB_one_fst, Prod.fst_zero, Prod.snd_zero]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx : (dRB T tau 1 f).2 ![x] = 0 := by rw [h]; rfl
    rw [dRB_one_snd_apply] at hx
    exact eq_of_sub_eq_zero (by calc f (T x) - tau (f x) = -(-f (T x) + tau (f x)) := by abel
      _ = 0 := by rw [hx, neg_zero])
  · ext v
    rw [vecOne_eq v, dRB_one_snd_apply, h (v 0), neg_add_cancel, zero_apply]

/-- Fully pointwise characterization of `1`-cocycles in `LinearMap.ker (dRB T tau 1)`. -/
theorem mem_ker_dRB_one_iff_pointwise (f : rbCochain R g W 1) :
    f ∈ LinearMap.ker (dRB T tau 1) ↔
      (∀ x y : g, ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ = 0) ∧
        ∀ x : g, f (T x) = tau (f x) := by
  rw [mem_ker_dRB_one_iff]
  refine and_congr_left fun _ ↦ ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · rw [← dRB_one_fst_apply T tau f x y, dRB_one_fst, h]; rfl
  · ext v
    rw [vecTwo_eq v, ← dRB_one_fst T tau f, dRB_one_fst_apply]
    exact h (v 0) (v 1)

/-- Pointwise evaluation of `(dRB T tau 2 c).1` on `![x, y, z]`. -/
theorem dRB_two_fst_apply (c : rbCochain R g W 2) (x y z : g) :
    (dRB T tau 2 c).1 ![x, y, z] =
      ⁅x, c.1 ![y, z]⁆ - ⁅y, c.1 ![x, z]⁆ + ⁅z, c.1 ![x, y]⁆ -
        c.1 ![⁅x, y⁆, z] + c.1 ![⁅x, z⁆, y] - c.1 ![⁅y, z⁆, x] := by
  have h := congrArg (fun p ↦ p.1.1 ![x, y, z]) (dRelRB_rbCochainIncl T tau 2 c)
  rw [rbCochainIncl_succ_fst_fst T tau 1, dRelRB_two_fst_fst_apply,
    rbCochainIncl_succ_fst_fst T tau 0] at h
  exact h.symm

/-- Pointwise evaluation of `(dRB T tau 2 c).2` on `![x, y]`. -/
theorem dRB_two_snd_apply (c : rbCochain R g W 2) (x y : g) :
    (dRB T tau 2 c).2 ![x, y] =
      ⁅T x, c.2 ![y]⁆ - ⁅T y, c.2 ![x]⁆ - tau ⁅x, c.2 ![y]⁆ + tau ⁅y, c.2 ![x]⁆ -
        c.2 ![⁅T x, y⁆ - ⁅T y, x⁆] + c.1 ![T x, T y] -
        tau (c.1 ![x, T y]) - tau (c.1 ![T x, y]) := by
  have h := congrArg (fun p ↦ p.2 ![x, y]) (dRelRB_rbCochainIncl T tau 2 c)
  have hsnoc1 : Fin.snoc ![T y] x = ![T y, x] := funext fun i ↦ by fin_cases i <;> rfl
  have hsnoc2 : Fin.snoc ![T x] y = ![T x, y] := funext fun i ↦ by fin_cases i <;> rfl
  rw [rbCochainIncl_succ_snd T tau 1, dRelRB_two_snd_apply, rbCochainIncl_succ_fst_fst T tau 0,
    rbCochainIncl_succ_fst_snd_apply T tau 0, rbCochainIncl_succ_fst_snd_apply T tau 0,
    rbCochainIncl_succ_snd T tau 0, hsnoc1, hsnoc2, map_pair_swap c.1 x (T y), map_neg] at h
  simp only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply] at h
  rw [← h]; abel

/-- Combined componentwise formula for `dRB T tau 2 c`. -/
theorem dRB_two_apply (c : rbCochain R g W 2) :
    (∀ x y z : g, (dRB T tau 2 c).1 ![x, y, z] =
        ⁅x, c.1 ![y, z]⁆ - ⁅y, c.1 ![x, z]⁆ + ⁅z, c.1 ![x, y]⁆ -
          c.1 ![⁅x, y⁆, z] + c.1 ![⁅x, z⁆, y] - c.1 ![⁅y, z⁆, x]) ∧
      (∀ x y : g, (dRB T tau 2 c).2 ![x, y] =
        ⁅T x, c.2 ![y]⁆ - ⁅T y, c.2 ![x]⁆ - tau ⁅x, c.2 ![y]⁆ + tau ⁅y, c.2 ![x]⁆ -
          c.2 ![⁅T x, y⁆ - ⁅T y, x⁆] + c.1 ![T x, T y] -
          tau (c.1 ![x, T y]) - tau (c.1 ![T x, y])) :=
  ⟨dRB_two_fst_apply T tau c, dRB_two_snd_apply T tau c⟩

/-- Explicit componentwise characterization of `2`-cocycles `(ω, χ)` in
`LinearMap.ker (dRB T tau 2)`. -/
theorem mem_ker_dRB_two_iff (c : rbCochain R g W 2) :
    c ∈ LinearMap.ker (dRB T tau 2) ↔
      (∀ x y z : g,
        ⁅x, c.1 ![y, z]⁆ - ⁅y, c.1 ![x, z]⁆ + ⁅z, c.1 ![x, y]⁆ -
          c.1 ![⁅x, y⁆, z] + c.1 ![⁅x, z⁆, y] - c.1 ![⁅y, z⁆, x] = 0) ∧
      (∀ x y : g,
        ⁅T x, c.2 ![y]⁆ - ⁅T y, c.2 ![x]⁆ - tau ⁅x, c.2 ![y]⁆ + tau ⁅y, c.2 ![x]⁆ -
          c.2 ![⁅T x, y⁆ - ⁅T y, x⁆] + c.1 ![T x, T y] -
          tau (c.1 ![x, T y]) - tau (c.1 ![T x, y]) = 0) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← dRB_two_fst_apply T tau c x y z, h1]; rfl
  · rw [← dRB_two_snd_apply T tau c x y, h2]; rfl
  · ext v; rw [vecThree_eq v, dRB_two_fst_apply]; exact h1 (v 0) (v 1) (v 2)
  · ext v; rw [vecTwo_eq v, dRB_two_snd_apply]; exact h2 (v 0) (v 1)

/-- Pointwise evaluation of `(dRB T tau 3 c).1` on `![x, y, z, w]`. -/
theorem dRB_three_fst_apply (c : rbCochain R g W 3) (x y z w : g) :
    (dRB T tau 3 c).1 ![x, y, z, w] =
      ⁅x, c.1 ![y, z, w]⁆ - ⁅y, c.1 ![x, z, w]⁆ + ⁅z, c.1 ![x, y, w]⁆ -
        ⁅w, c.1 ![x, y, z]⁆ - c.1 ![⁅x, y⁆, z, w] + c.1 ![⁅x, z⁆, y, w] -
        c.1 ![⁅x, w⁆, y, z] - c.1 ![⁅y, z⁆, x, w] + c.1 ![⁅y, w⁆, x, z] -
        c.1 ![⁅z, w⁆, x, y] := by
  have h := congrArg (fun p ↦ p.1.1 ![x, y, z, w]) (dRelRB_rbCochainIncl T tau 3 c)
  rw [rbCochainIncl_succ_fst_fst T tau 2, dRelRB_three_fst_fst_apply,
    rbCochainIncl_succ_fst_fst T tau 1] at h
  exact h.symm

/-- Pointwise evaluation of `(dRB T tau 3 c).2` on `![x, y, z]`. -/
theorem dRB_three_snd_apply (c : rbCochain R g W 3) (x y z : g) :
    (dRB T tau 3 c).2 ![x, y, z] =
      ⁅T x, c.2 ![y, z]⁆ - ⁅T y, c.2 ![x, z]⁆ + ⁅T z, c.2 ![x, y]⁆ -
        tau ⁅x, c.2 ![y, z]⁆ + tau ⁅y, c.2 ![x, z]⁆ - tau ⁅z, c.2 ![x, y]⁆ -
        c.2 ![⁅T x, y⁆ - ⁅T y, x⁆, z] + c.2 ![⁅T x, z⁆ - ⁅T z, x⁆, y] -
        c.2 ![⁅T y, z⁆ - ⁅T z, y⁆, x] - c.1 ![T x, T y, T z] +
        tau (c.1 ![x, T y, T z]) + tau (c.1 ![T x, y, T z]) + tau (c.1 ![T x, T y, z]) := by
  have h := congrArg (fun p ↦ p.2 ![x, y, z]) (dRelRB_rbCochainIncl T tau 3 c)
  have hs1 : Fin.snoc ![T y, T z] x = ![T y, T z, x] := funext fun i ↦ by fin_cases i <;> rfl
  have hs2 : Fin.snoc ![T x, T z] y = ![T x, T z, y] := funext fun i ↦ by fin_cases i <;> rfl
  have hs3 : Fin.snoc ![T x, T y] z = ![T x, T y, z] := funext fun i ↦ by fin_cases i <;> rfl
  rw [rbCochainIncl_succ_snd T tau 2, dRelRB_three_snd_apply, rbCochainIncl_succ_fst_fst T tau 1,
    rbCochainIncl_succ_fst_snd_apply T tau 1, rbCochainIncl_succ_fst_snd_apply T tau 1,
    rbCochainIncl_succ_fst_snd_apply T tau 1, rbCochainIncl_succ_snd T tau 1, hs1, hs2, hs3,
    map_triple_cycle c.1 x (T y) (T z), map_triple_swap_12 c.1 (T x) y (T z), map_neg] at h
  simp only [LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply] at h
  rw [← h]; abel

/-- Combined componentwise formula for `dRB T tau 3 c`. -/
theorem dRB_three_apply (c : rbCochain R g W 3) :
    (∀ x y z w : g, (dRB T tau 3 c).1 ![x, y, z, w] =
        ⁅x, c.1 ![y, z, w]⁆ - ⁅y, c.1 ![x, z, w]⁆ + ⁅z, c.1 ![x, y, w]⁆ -
          ⁅w, c.1 ![x, y, z]⁆ - c.1 ![⁅x, y⁆, z, w] + c.1 ![⁅x, z⁆, y, w] -
          c.1 ![⁅x, w⁆, y, z] - c.1 ![⁅y, z⁆, x, w] + c.1 ![⁅y, w⁆, x, z] -
          c.1 ![⁅z, w⁆, x, y]) ∧
      (∀ x y z : g, (dRB T tau 3 c).2 ![x, y, z] =
        ⁅T x, c.2 ![y, z]⁆ - ⁅T y, c.2 ![x, z]⁆ + ⁅T z, c.2 ![x, y]⁆ -
          tau ⁅x, c.2 ![y, z]⁆ + tau ⁅y, c.2 ![x, z]⁆ - tau ⁅z, c.2 ![x, y]⁆ -
          c.2 ![⁅T x, y⁆ - ⁅T y, x⁆, z] + c.2 ![⁅T x, z⁆ - ⁅T z, x⁆, y] -
          c.2 ![⁅T y, z⁆ - ⁅T z, y⁆, x] - c.1 ![T x, T y, T z] +
          tau (c.1 ![x, T y, T z]) + tau (c.1 ![T x, y, T z]) + tau (c.1 ![T x, T y, z])) :=
  ⟨dRB_three_fst_apply T tau c, dRB_three_snd_apply T tau c⟩

/-- Explicit componentwise characterization of `3`-cocycles `(f, θ)` in
`LinearMap.ker (dRB T tau 3)`. -/
theorem mem_ker_dRB_three_iff (c : rbCochain R g W 3) :
    c ∈ LinearMap.ker (dRB T tau 3) ↔
      (∀ x y z w : g,
        ⁅x, c.1 ![y, z, w]⁆ - ⁅y, c.1 ![x, z, w]⁆ + ⁅z, c.1 ![x, y, w]⁆ -
          ⁅w, c.1 ![x, y, z]⁆ - c.1 ![⁅x, y⁆, z, w] + c.1 ![⁅x, z⁆, y, w] -
          c.1 ![⁅x, w⁆, y, z] - c.1 ![⁅y, z⁆, x, w] + c.1 ![⁅y, w⁆, x, z] -
          c.1 ![⁅z, w⁆, x, y] = 0) ∧
      (∀ x y z : g,
        ⁅T x, c.2 ![y, z]⁆ - ⁅T y, c.2 ![x, z]⁆ + ⁅T z, c.2 ![x, y]⁆ -
          tau ⁅x, c.2 ![y, z]⁆ + tau ⁅y, c.2 ![x, z]⁆ - tau ⁅z, c.2 ![x, y]⁆ -
          c.2 ![⁅T x, y⁆ - ⁅T y, x⁆, z] + c.2 ![⁅T x, z⁆ - ⁅T z, x⁆, y] -
          c.2 ![⁅T y, z⁆ - ⁅T z, y⁆, x] - c.1 ![T x, T y, T z] +
          tau (c.1 ![x, T y, T z]) + tau (c.1 ![T x, y, T z]) +
          tau (c.1 ![T x, T y, z]) = 0) := by
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y z w ↦ ?_, fun x y z ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← dRB_three_fst_apply T tau c x y z w, h1]; rfl
  · rw [← dRB_three_snd_apply T tau c x y z, h2]; rfl
  · ext v; rw [vecFour_eq v, dRB_three_fst_apply]; exact h1 (v 0) (v 1) (v 2) (v 3)
  · ext v; rw [vecThree_eq v, dRB_three_snd_apply]; exact h2 (v 0) (v 1) (v 2)

end GeneralCoeffs

section Derivations

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  (T : g →ₗ[R] g) [RotaBaxter.IsLieRotaBaxterOp (0 : R) T]

/-- `R`-linear equivalence identifying derivations `RBDerivation T` on a Rota--Baxter Lie algebra
`(g, T)` with `1`-cocycles `LinearMap.ker (dRB T T 1)` in the adjoint representation. -/
def rbDerivationEquivOneCocycle :
    RBDerivation T ≃ₗ[R] LinearMap.ker (dRB T T 1) where
  toFun D :=
    ⟨D.toLinearMap, by
      rw [mem_ker_dRB_one_iff_pointwise]
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · simp only [RBDerivation.toLinearMap_apply]
        rw [← D.coe_toLieDerivation, D.toLieDerivation.apply_lie_eq_sub, sub_self]
      · simp only [RBDerivation.toLinearMap_apply, D.map_apply]⟩
  invFun := fun ⟨f, hf⟩ ↦
    have hf' : (∀ x y : g, ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ = 0) ∧
        ∀ x : g, f (T x) = T (f x) := (mem_ker_dRB_one_iff_pointwise T T f).mp hf
    { toLieDerivation :=
        { toLinearMap := f
          leibniz' x y := (sub_eq_zero.mp (hf'.1 x y)).symm }
      comm := LinearMap.ext fun x ↦ (hf'.2 x).symm }
  left_inv D := by ext x; rfl
  right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
  map_add' D₁ D₂ := Subtype.ext <| LinearMap.ext fun x ↦ by
    simp [RBDerivation.toLinearMap_apply]
  map_smul' r D := Subtype.ext <| LinearMap.ext fun x ↦ by
    simp [RBDerivation.toLinearMap_apply]

/-- Underlying `1`-cochain of `rbDerivationEquivOneCocycle T D`. -/
theorem coe_rbDerivationEquivOneCocycle (D : RBDerivation T) :
    (rbDerivationEquivOneCocycle T D : rbCochain R g g 1) = D.toLinearMap := by
  rfl

/-- Pointwise evaluation of `rbDerivationEquivOneCocycle T D`. -/
theorem rbDerivationEquivOneCocycle_apply (D : RBDerivation T) (x : g) :
    (rbDerivationEquivOneCocycle T D : g →ₗ[R] g) x = D x := by
  rfl

/-- Pointwise evaluation of `(rbDerivationEquivOneCocycle T).symm`. -/
theorem rbDerivationEquivOneCocycle_symm_apply (c : LinearMap.ker (dRB T T 1)) (x : g) :
    (rbDerivationEquivOneCocycle T).symm c x = (c : g →ₗ[R] g) x := by
  rfl

end Derivations

end LowDegree

end Papers.arxiv_2108_08294
