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

/-!
# Relative Rota--Baxter Lie 2-Algebras and Skeletal Classification

This module formalizes relative Rota--Baxter operators on Lie 2-algebras with respect to arbitrary
representations on 2-term complexes, skeletal relative Rota--Baxter Lie 2-algebras, and their
classification by 3-cocycles of relative Rota--Baxter Lie algebras over any commutative ring `R`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_08294.RelRBOpLieTwo`,
  `Papers.arxiv_2108_08294.RelRBOpLieTwo.chain_comm_apply`,
  `Papers.arxiv_2108_08294.RelRBOpLieTwo.op_mixed_l21`,
  `Papers.arxiv_2108_08294.RelRBOpLieTwo.zero`:
  relative Rota--Baxter operators `(T₀, T₁, T₂)` on a Lie 2-algebra `G` with respect to a
  representation `rep : LieTwoRep G tau`.
* `Papers.arxiv_2108_08294.IsSkeletalRelRBLieTwo`,
  `Papers.arxiv_2108_08294.isSkeletalRelRBLieTwo_def`,
  `Papers.arxiv_2108_08294.isSkeletalRelRBLieTwo_iff`,
  `Papers.arxiv_2108_08294.skeletal_l20_jacobi`,
  `Papers.arxiv_2108_08294.skeletal_l21_jacobi`,
  `Papers.arxiv_2108_08294.skeletal_l3_cocycle_eq`:
  skeletal relative Rota--Baxter Lie 2-algebras (`G.d = 0` and `tau = 0`) and their induced
  Jacobi, Lie-module, and Chevalley--Eilenberg 3-cocycle identities.
* `Papers.arxiv_2108_08294.SkeletalRepV0`, `Papers.arxiv_2108_08294.SkeletalRepV1`,
  `Papers.arxiv_2108_08294.ofSkeletalRepV0`, `Papers.arxiv_2108_08294.ofSkeletalRepV1`,
  `Papers.arxiv_2108_08294.skeletalT0`, `Papers.arxiv_2108_08294.skeletalT1`,
  `Papers.arxiv_2108_08294.skeletalMu`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterOp_skeletalT0`,
  `Papers.arxiv_2108_08294.isRelRotaBaxterRep_skeletalT1`,
  `Papers.arxiv_2108_08294.skeletalThreeCochain`,
  `Papers.arxiv_2108_08294.skeletalThreeCocycle`:
  extraction of a relative Rota--Baxter Lie algebra, representation, and 3-cocycle
  `((l₃, -ρ₂), -T₂)` from any skeletal relative Rota--Baxter Lie 2-algebra.
* `Papers.arxiv_2108_08294.ofThreeCocycleLieTwo`,
  `Papers.arxiv_2108_08294.ofThreeCocycleRep`,
  `Papers.arxiv_2108_08294.ofThreeCocycleRelRBOp`,
  `Papers.arxiv_2108_08294.SkeletalRelRBFiber`,
  `Papers.arxiv_2108_08294.skeletalRelRBLieTwoEquivThreeCocycle`:
  converse construction from a 3-cocycle `c ∈ ker (dRelRB T₀ T₁ μ 3)` and explicit fiberwise
  classification bijection between skeletal relative Rota--Baxter Lie 2-algebras and 3-cocycles.

## Source correspondence

In `main.tex` (`arXiv:2108.08294`, Section 5, ``,
lines 1167--1336):
* Preliminaries on Lie 2-algebras, homomorphisms, `End(V₁ → V₀)`, representations, and adjoint
  representation (lines 1171--1245): reused from `PaperLib.Algebra.Lie.LieTwoAlgebra`
  (`LieAlgebra.LieTwoAlgebra`, `LieAlgebra.LieTwoHom`, `LieAlgebra.TwoTermComplex.EndZero`,
  `LieAlgebra.TwoTermComplex.endLieTwo`, `LieAlgebra.LieTwoRep`,
  `LieAlgebra.LieTwoAlgebra.adjointRep`).
* Definition 5.5 (``, lines 1247--1261): `RelRBOpLieTwo`,
  `IsSkeletalRelRBLieTwo`.
* Equations (``, ``, ``, lines 1266--1276):
  `skeletal_l20_jacobi`, `skeletal_l21_jacobi`, `skeletal_l3_cocycle_eq`.
* Theorem 5.6 (``, lines 1280--1335): `SkeletalRepV0`, `SkeletalRepV1`,
  `skeletalT0`, `skeletalT1`, `skeletalMu`, `isRelRotaBaxterOp_skeletalT0`,
  `isRelRotaBaxterRep_skeletalT1`, `skeletalThreeCocycle`, `ofThreeCocycleLieTwo`,
  `ofThreeCocycleRep`, `ofThreeCocycleRelRBOp`, `SkeletalRelRBFiber`,
  `skeletalRelRBLieTwoEquivThreeCocycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open LieAlgebra

/-! ### 1. Private Alternating-Map and Cocycle Bridge Helpers -/

section Helpers

private lemma alt2_swap {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) :
    f ![y, x] = -f ![x, y] := by
  have h : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [← h, f.map_swap ![x, y] (by decide)]

private lemma alt2_neg_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x y : M) :
    f ![-x, y] = -f ![x, y] := by
  have hupd : ![-x, y] = Function.update ![x, y] 0 (-x) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [hupd, f.map_update_neg, h1]

private lemma alt2_zero_left {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (y : M) :
    f ![0, y] = 0 :=
  f.map_coord_zero 0 rfl

private lemma alt2_zero_right {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N) (x : M) :
    f ![x, 0] = 0 :=
  f.map_coord_zero 1 rfl

private lemma isRelRotaBaxterOp_zero {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] :
    IsRelRotaBaxterOp (0 : V →ₗ[R] g) :=
  ⟨fun _ _ ↦ by simp⟩

private lemma isRelRotaBaxterRep_zero {R g h V W : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] [AddCommGroup h] [Module R h] [LieRingModule g h] [LieModule R g h]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]
    [AddCommGroup W] [Module R W] [LieRingModule g W] [LieModule R g W] :
    IsRelRotaBaxterRep (0 : V →ₗ[R] g) (0 : W →ₗ[R] h) (0 : V →ₗ[R] h →ₗ[R] W) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma rep_map_l3_iff_cocycle_snd {R g0 V0 g1 V1 : Type*} [CommRing R]
    [LieRing g0] [LieAlgebra R g0]
    [AddCommGroup V0] [Module R V0] [LieRingModule g0 V0]
    [AddCommGroup g1] [Module R g1]
    [AddCommGroup V1] [Module R V1] [LieRingModule g0 V1]
    (mu : V0 →ₗ[R] g1 →ₗ[R] V1) (l3 : g0 [⋀^Fin 3]→ₗ[R] g1)
    (f2 : g0 [⋀^Fin 2]→ₗ[R] (V0 →ₗ[R] V1)) (x y z : g0) (u : V0) :
    (f2 ![⁅x, y⁆, z] u + f2 ![⁅y, z⁆, x] u + f2 ![⁅z, x⁆, y] u - mu u (l3 ![x, y, z]) =
        (⁅x, f2 ![y, z] u⁆ - f2 ![y, z] ⁅x, u⁆) +
          (⁅y, f2 ![z, x] u⁆ - f2 ![z, x] ⁅y, u⁆) +
          (⁅z, f2 ![x, y] u⁆ - f2 ![x, y] ⁅z, u⁆)) ↔
      -((-f2) ![⁅x, y⁆, z] u) + (-f2) ![⁅x, z⁆, y] u - (-f2) ![⁅y, z⁆, x] u -
          mu u (l3 ![x, y, z]) + ⁅x, (-f2) ![y, z] u⁆ - (-f2) ![y, z] ⁅x, u⁆ -
          ⁅y, (-f2) ![x, z] u⁆ + (-f2) ![x, z] ⁅y, u⁆ + ⁅z, (-f2) ![x, y] u⁆ -
          (-f2) ![x, y] ⁅z, u⁆ = 0 := by
  rw [← sub_eq_zero, ← lie_skew z x]
  simp only [neg_apply, LinearMap.neg_apply, alt2_neg_left, alt2_swap f2 z x, lie_neg, neg_neg]
  constructor <;> intro h <;> (convert h using 1; abel)

private lemma op_three_iff_cocycle_thd {R g0 V0 g1 V1 : Type*} [CommRing R]
    [LieRing g0] [AddCommGroup V0] [Module R V0] [Bracket g0 V0]
    [AddCommGroup g1] [Module R g1] [LieRingModule g0 g1]
    [AddCommGroup V1] [Module R V1] [Module R g0]
    (T0 : V0 →ₗ[R] g0) (T1 : V1 →ₗ[R] g1) (mu : V0 →ₗ[R] g1 →ₗ[R] V1)
    (l3 : g0 [⋀^Fin 3]→ₗ[R] g1) (f2 : g0 [⋀^Fin 2]→ₗ[R] (V0 →ₗ[R] V1))
    (T2 : V0 [⋀^Fin 2]→ₗ[R] g1) (v₁ v₂ v₃ : V0) :
    ((⁅T0 v₁, T2 ![v₂, v₃]⁆ + T2 ![v₃, ⁅T0 v₁, v₂⁆ - ⁅T0 v₂, v₁⁆] +
          T1 (-mu v₁ (T2 ![v₂, v₃]) + f2 ![T0 v₂, T0 v₃] v₁)) +
        (⁅T0 v₂, T2 ![v₃, v₁]⁆ + T2 ![v₁, ⁅T0 v₂, v₃⁆ - ⁅T0 v₃, v₂⁆] +
          T1 (-mu v₂ (T2 ![v₃, v₁]) + f2 ![T0 v₃, T0 v₁] v₂)) +
        (⁅T0 v₃, T2 ![v₁, v₂]⁆ + T2 ![v₂, ⁅T0 v₃, v₁⁆ - ⁅T0 v₁, v₃⁆] +
          T1 (-mu v₃ (T2 ![v₁, v₂]) + f2 ![T0 v₁, T0 v₂] v₃)) +
        l3 ![T0 v₁, T0 v₂, T0 v₃] = 0) ↔
      ⁅T0 v₁, (-T2) ![v₂, v₃]⁆ - ⁅T0 v₂, (-T2) ![v₁, v₃]⁆ + ⁅T0 v₃, (-T2) ![v₁, v₂]⁆ -
          T1 (mu v₁ ((-T2) ![v₂, v₃])) + T1 (mu v₂ ((-T2) ![v₁, v₃])) -
          T1 (mu v₃ ((-T2) ![v₁, v₂])) - (-T2) ![⁅T0 v₁, v₂⁆ - ⁅T0 v₂, v₁⁆, v₃] +
          (-T2) ![⁅T0 v₁, v₃⁆ - ⁅T0 v₃, v₁⁆, v₂] - (-T2) ![⁅T0 v₂, v₃⁆ - ⁅T0 v₃, v₂⁆, v₁] -
          l3 ![T0 v₁, T0 v₂, T0 v₃] + T1 ((-f2) ![T0 v₂, T0 v₃] v₁) -
          T1 ((-f2) ![T0 v₁, T0 v₃] v₂) + T1 ((-f2) ![T0 v₁, T0 v₂] v₃) = 0 := by
  have hsub : ⁅T0 v₃, v₁⁆ - ⁅T0 v₁, v₃⁆ = -(⁅T0 v₁, v₃⁆ - ⁅T0 v₃, v₁⁆) := by abel
  rw [alt2_swap T2 v₁ v₃, alt2_swap f2 (T0 v₁) (T0 v₃),
    alt2_swap T2 (⁅T0 v₁, v₂⁆ - ⁅T0 v₂, v₁⁆) v₃,
    alt2_swap T2 (⁅T0 v₂, v₃⁆ - ⁅T0 v₃, v₂⁆) v₁,
    alt2_swap T2 (⁅T0 v₃, v₁⁆ - ⁅T0 v₁, v₃⁆) v₂, hsub, alt2_neg_left]
  simp only [neg_apply, LinearMap.neg_apply, map_add, map_neg, lie_neg, neg_neg]
  constructor <;> intro h <;> (rw [← neg_eq_zero]; convert h using 1; abel)

end Helpers

/-! ### 2. Relative Rota--Baxter Operators on Lie 2-Algebras -/

section RelRBOpLieTwo

variable {R g0 g1 V0 V1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]
  [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]

/-- A **relative Rota--Baxter operator** on a Lie 2-algebra `G` with respect to a representation
`rep : LieTwoRep G tau` on a 2-term complex `tau : V₁ →ₗ[R] V₀` consists of `R`-linear maps
`T0 : V₀ →ₗ[R] g₀` and `T1 : V₁ →ₗ[R] g₁` and an alternating bilinear homotopy
`T2 : V₀ [⋀^Fin 2]→ₗ[R] g₁` satisfying chain compatibility `d ∘ T₁ = T₀ ∘ τ` together with the
degree-zero, mixed, and ternary homotopy relative Rota--Baxter identities. -/
@[ext]
structure RelRBOpLieTwo (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0}
    (rep : LieTwoRep G tau) where
  /-- Degree-zero linear component `T₀ : V₀ →ₗ[R] g₀`. -/
  T0 : V0 →ₗ[R] g0
  /-- Degree-one linear component `T₁ : V₁ →ₗ[R] g₁`. -/
  T1 : V1 →ₗ[R] g1
  /-- Alternating bilinear homotopy component `T₂ : ∧² V₀ → g₁`. -/
  T2 : V0 [⋀^Fin 2]→ₗ[R] g1
  /-- Chain-map compatibility `G.d ∘ₗ T₁ = T₀ ∘ₗ tau`. -/
  chain_comm : G.d ∘ₗ T1 = T0 ∘ₗ tau
  /-- Degree-zero relative Rota--Baxter identity up to `G.d ∘ T₂`. -/
  op_zero (u v : V0) :
    T0 ((rep.f0 (T0 u)).1.1 v - (rep.f0 (T0 v)).1.1 u) - G.l20 (T0 u) (T0 v) = G.d (T2 ![u, v])
  /-- Mixed relative Rota--Baxter identity up to `T₂(tau ·, ·)`. -/
  op_mixed (ξ : V1) (v : V0) :
    T1 (rep.f1 (T1 ξ) v - (rep.f0 (T0 v)).1.2 ξ) - G.l21Right (T1 ξ) (T0 v) = T2 ![tau ξ, v]
  /-- Ternary homotopy relative Rota--Baxter identity summed over cyclic permutations of
  `(v₁, v₂, v₃)`. -/
  op_three (v₁ v₂ v₃ : V0) :
    (G.l21 (T0 v₁) (T2 ![v₂, v₃]) +
        T2 ![v₃, (rep.f0 (T0 v₁)).1.1 v₂ - (rep.f0 (T0 v₂)).1.1 v₁] +
        T1 (rep.f1 (T2 ![v₂, v₃]) v₁ + rep.f2 ![T0 v₂, T0 v₃] v₁)) +
      (G.l21 (T0 v₂) (T2 ![v₃, v₁]) +
        T2 ![v₁, (rep.f0 (T0 v₂)).1.1 v₃ - (rep.f0 (T0 v₃)).1.1 v₂] +
        T1 (rep.f1 (T2 ![v₃, v₁]) v₂ + rep.f2 ![T0 v₃, T0 v₁] v₂)) +
      (G.l21 (T0 v₃) (T2 ![v₁, v₂]) +
        T2 ![v₂, (rep.f0 (T0 v₃)).1.1 v₁ - (rep.f0 (T0 v₁)).1.1 v₃] +
        T1 (rep.f1 (T2 ![v₁, v₂]) v₃ + rep.f2 ![T0 v₁, T0 v₂] v₃)) +
      G.l3 ![T0 v₁, T0 v₂, T0 v₃] = 0

namespace RelRBOpLieTwo

section Basic

variable {G : LieTwoAlgebra R g0 g1} {tau : V1 →ₗ[R] V0} {rep : LieTwoRep G tau}

/-- Pointwise form of chain compatibility: `G.d (Θ.T1 ξ) = Θ.T0 (tau ξ)`. -/
@[simp, grind =]
theorem chain_comm_apply (Θ : RelRBOpLieTwo G rep) (ξ : V1) :
    G.d (Θ.T1 ξ) = Θ.T0 (tau ξ) :=
  LinearMap.congr_fun Θ.chain_comm ξ

/-- Equivalent formulation of `op_mixed` in terms of the left mixed bracket `G.l21`:
`Θ.T1 (rep.f1 (Θ.T1 ξ) v - (rep.f0 (Θ.T0 v)).1.2 ξ) + G.l21 (Θ.T0 v) (Θ.T1 ξ) = Θ.T2 ![tau ξ, v]`.
-/
theorem op_mixed_l21 (Θ : RelRBOpLieTwo G rep) (ξ : V1) (v : V0) :
    Θ.T1 (rep.f1 (Θ.T1 ξ) v - (rep.f0 (Θ.T0 v)).1.2 ξ) + G.l21 (Θ.T0 v) (Θ.T1 ξ) =
      Θ.T2 ![tau ξ, v] := by
  have h := Θ.op_mixed ξ v
  rw [LieTwoAlgebra.l21Right_apply, sub_neg_eq_add] at h
  exact h

/-- The trivial zero relative Rota--Baxter operator `(0, 0, 0)` on `G` with respect to `rep`. -/
def zero (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0} (rep : LieTwoRep G tau) :
    RelRBOpLieTwo G rep where
  T0 := 0
  T1 := 0
  T2 := 0
  chain_comm := by simp
  op_zero _ _ := by simp
  op_mixed _ _ := by simp
  op_three _ _ _ := by
    simp only [map_zero, zero_apply, LinearMap.zero_apply, add_zero, zero_add]
    exact G.l3Apply_zero_left 0 0

/-- `Zero` instance on `RelRBOpLieTwo G rep` given by `(0, 0, 0)`. -/
instance instZero (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0} (rep : LieTwoRep G tau) :
    Zero (RelRBOpLieTwo G rep) :=
  ⟨zero G rep⟩

@[simp] theorem zero_T0 (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0} (rep : LieTwoRep G tau) :
    (0 : RelRBOpLieTwo G rep).T0 = 0 := by rfl

@[simp] theorem zero_T1 (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0} (rep : LieTwoRep G tau) :
    (0 : RelRBOpLieTwo G rep).T1 = 0 := by rfl

@[simp] theorem zero_T2 (G : LieTwoAlgebra R g0 g1) {tau : V1 →ₗ[R] V0} (rep : LieTwoRep G tau) :
    (0 : RelRBOpLieTwo G rep).T2 = 0 := by rfl

end Basic

end RelRBOpLieTwo

/-- A relative Rota--Baxter Lie 2-algebra over `G` and `tau : V₁ →ₗ[R] V₀` is **skeletal** if
both differentials vanish (`G.d = 0` and `tau = 0`). -/
class IsSkeletalRelRBLieTwo (G : LieTwoAlgebra R g0 g1) (tau : V1 →ₗ[R] V0) : Prop where
  /-- Vanishing of the Lie 2-algebra differential `G.d`. -/
  d_eq_zero : G.d = 0
  /-- Vanishing of the representation complex differential `tau`. -/
  tau_eq_zero : tau = 0

/-- Definitional characterization of `IsSkeletalRelRBLieTwo`. -/
theorem isSkeletalRelRBLieTwo_def (G : LieTwoAlgebra R g0 g1) (tau : V1 →ₗ[R] V0) :
    IsSkeletalRelRBLieTwo G tau ↔ G.d = 0 ∧ tau = 0 :=
  ⟨fun h ↦ ⟨h.d_eq_zero, h.tau_eq_zero⟩,
    fun ⟨hd, htau⟩ ↦ { d_eq_zero := hd, tau_eq_zero := htau }⟩

/-- Simplification characterization of `IsSkeletalRelRBLieTwo G tau`. -/
@[simp, grind =]
theorem isSkeletalRelRBLieTwo_iff {G : LieTwoAlgebra R g0 g1} {tau : V1 →ₗ[R] V0} :
    IsSkeletalRelRBLieTwo G tau ↔ G.d = 0 ∧ tau = 0 :=
  isSkeletalRelRBLieTwo_def G tau

/-- Characterization of `IsSkeletalRelRBLieTwo G tau` in terms of `G.IsSkeletal` and `tau = 0`. -/
theorem isSkeletalRelRBLieTwo_iff_isSkeletal {G : LieTwoAlgebra R g0 g1} {tau : V1 →ₗ[R] V0} :
    IsSkeletalRelRBLieTwo G tau ↔ G.IsSkeletal ∧ tau = 0 :=
  ⟨fun h ↦ ⟨⟨h.d_eq_zero⟩, h.tau_eq_zero⟩,
    fun ⟨hG, htau⟩ ↦ { d_eq_zero := hG.d_eq_zero, tau_eq_zero := htau }⟩

/-- In a skeletal relative Rota--Baxter Lie 2-algebra, the underlying Lie 2-algebra `G` is
skeletal. -/
theorem IsSkeletalRelRBLieTwo.isSkeletal {G : LieTwoAlgebra R g0 g1} {tau : V1 →ₗ[R] V0}
    [h : IsSkeletalRelRBLieTwo G tau] : G.IsSkeletal :=
  ⟨h.d_eq_zero⟩

/-- Any skeletal Lie 2-algebra `G` with the zero complex `0 : V₁ →ₗ[R] V₀` satisfies
`IsSkeletalRelRBLieTwo G 0`. -/
instance instIsSkeletalRelRBLieTwoZero (G : LieTwoAlgebra R g0 g1) [h : G.IsSkeletal] :
    IsSkeletalRelRBLieTwo G (0 : V1 →ₗ[R] V0) where
  d_eq_zero := h.d_eq_zero
  tau_eq_zero := rfl

/-- Any skeletal Lie 2-algebra `G` acting on its own differential `G.d` satisfies
`IsSkeletalRelRBLieTwo G G.d`. -/
instance instIsSkeletalRelRBLieTwoSelf (G : LieTwoAlgebra R g0 g1) [h : G.IsSkeletal] :
    IsSkeletalRelRBLieTwo G G.d where
  d_eq_zero := h.d_eq_zero
  tau_eq_zero := h.d_eq_zero

/-- Pointwise vanishing of `tau` in a skeletal relative Rota--Baxter Lie 2-algebra. -/
theorem tau_apply_of_isSkeletalRelRBLieTwo (G : LieTwoAlgebra R g0 g1) (tau : V1 →ₗ[R] V0)
    [h : IsSkeletalRelRBLieTwo G tau] (ξ : V1) : tau ξ = 0 := by
  rw [h.tau_eq_zero, LinearMap.zero_apply]

/-- Jacobi identity in the cyclic left-bracketed form
`l₂(l₂(x, y), z) + l₂(l₂(y, z), x) + l₂(l₂(z, x), y) = 0` for a skeletal Lie 2-algebra `G`. -/
theorem skeletal_l20_jacobi (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] (x y z : g0) :
    G.l20 (G.l20 x y) z + G.l20 (G.l20 y z) x + G.l20 (G.l20 z x) y = 0 := by
  rw [G.l20_skew (G.l20 x y) z, G.l20_skew (G.l20 y z) x, G.l20_skew (G.l20 z x) y]
  have h := G.jacobi_of_isSkeletal x y z
  rw [← neg_eq_zero]
  convert h using 1
  abel

/-- Mixed Lie-representation cyclic identity
`l₂(l₂(x, y), α) + l₂(l₂(y, α), x) + l₂(l₂(α, x), y) = 0` for a skeletal Lie 2-algebra `G`. -/
theorem skeletal_l21_jacobi (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] (x y : g0) (α : g1) :
    G.l21 (G.l20 x y) α + G.l21Right (G.l21 y α) x + G.l21Right (G.l21Right α x) y = 0 := by
  rw [G.l21Right_apply (G.l21 y α) x, G.l21Right_apply (G.l21Right α x) y,
    G.l21Right_apply α x, map_neg, neg_neg, G.leibniz_l21_of_isSkeletal x y α]
  abel

/-- Pointwise 10-term Chevalley--Eilenberg 3-cocycle identity satisfied by `G.l3` in any skeletal
Lie 2-algebra `G`. -/
theorem skeletal_l3_cocycle_eq (G : LieTwoAlgebra R g0 g1) [G.IsSkeletal] (x y z w : g0) :
    -G.l3 ![G.l20 x y, z, w] - G.l3 ![G.l20 y z, x, w] - G.l3 ![G.l20 z w, x, y] -
        G.l3 ![G.l20 x w, y, z] + G.l3 ![G.l20 y w, x, z] + G.l3 ![G.l20 x z, y, w] +
        G.l21Right (G.l3 ![x, y, z]) w - G.l21Right (G.l3 ![y, z, w]) x +
        G.l21Right (G.l3 ![x, z, w]) y - G.l21Right (G.l3 ![x, y, w]) z = 0 := by
  let _ : IsRelRotaBaxterOp
      (0 : LieTwoAlgebra.SkeletalZero G →ₗ[R] LieTwoAlgebra.SkeletalZero G) :=
    isRelRotaBaxterOp_zero
  let _ : IsRelRotaBaxterRep
      (0 : LieTwoAlgebra.SkeletalZero G →ₗ[R] LieTwoAlgebra.SkeletalZero G)
      (0 : LieTwoAlgebra.SkeletalOne G →ₗ[R] LieTwoAlgebra.SkeletalOne G)
      (0 : LieTwoAlgebra.SkeletalZero G →ₗ[R] LieTwoAlgebra.SkeletalOne G →ₗ[R]
        LieTwoAlgebra.SkeletalOne G) :=
    isRelRotaBaxterRep_zero
  let c : relRBCochain R (LieTwoAlgebra.SkeletalZero G) (LieTwoAlgebra.SkeletalZero G)
      (LieTwoAlgebra.SkeletalOne G) (LieTwoAlgebra.SkeletalOne G) 3 := ((G.l3, 0), 0)
  let x' : LieTwoAlgebra.SkeletalZero G := (LieTwoAlgebra.ofSkeletalZero G).symm x
  let y' : LieTwoAlgebra.SkeletalZero G := (LieTwoAlgebra.ofSkeletalZero G).symm y
  let z' : LieTwoAlgebra.SkeletalZero G := (LieTwoAlgebra.ofSkeletalZero G).symm z
  let w' : LieTwoAlgebra.SkeletalZero G := (LieTwoAlgebra.ofSkeletalZero G).symm w
  have hd : (dRelRB (0 : LieTwoAlgebra.SkeletalZero G →ₗ[R] LieTwoAlgebra.SkeletalZero G)
      (0 : LieTwoAlgebra.SkeletalOne G →ₗ[R] LieTwoAlgebra.SkeletalOne G)
      (0 : LieTwoAlgebra.SkeletalZero G →ₗ[R] LieTwoAlgebra.SkeletalOne G →ₗ[R]
        LieTwoAlgebra.SkeletalOne G) 3 c).1.1 ![x', y', z', w'] = 0 := by
    rw [dRelRB_apply_fst, deltaLieRep_succ_fst, G.jacobiator_eq_ce_d, zero_apply]
  rw [dRelRB_three_fst_fst_apply] at hd
  change G.l21 x (G.l3 ![y, z, w]) - G.l21 y (G.l3 ![x, z, w]) + G.l21 z (G.l3 ![x, y, w]) -
      G.l21 w (G.l3 ![x, y, z]) - G.l3 ![G.l20 x y, z, w] + G.l3 ![G.l20 x z, y, w] -
      G.l3 ![G.l20 x w, y, z] - G.l3 ![G.l20 y z, x, w] + G.l3 ![G.l20 y w, x, z] -
      G.l3 ![G.l20 z w, x, y] = 0 at hd
  simp only [LieTwoAlgebra.l21Right_apply]
  convert hd using 1
  abel

end RelRBOpLieTwo

/-! ### 3. Skeletal Lie-Module Carriers and 3-Cocycle Extraction -/

section SkeletalExtraction

variable {R g0 g1 V0 V1 : Type*} [CommRing R]
  [AddCommGroup g0] [Module R g0] [AddCommGroup g1] [Module R g1]
  [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]
  {G : LieTwoAlgebra R g0 g1} {tau : V1 →ₗ[R] V0}

/-- Type synonym equipping `V0` with the `LieTwoAlgebra.SkeletalZero G`-Lie module structure
induced by `(rep.f0 x).1.1` for a skeletal relative Rota--Baxter Lie 2-algebra representation
`rep : LieTwoRep G tau`. -/
@[expose] def SkeletalRepV0 (_rep : LieTwoRep G tau) : Type _ := V0

/-- Type synonym equipping `V1` with the `LieTwoAlgebra.SkeletalZero G`-Lie module structure
induced by `(rep.f0 x).1.2` for a skeletal relative Rota--Baxter Lie 2-algebra representation
`rep : LieTwoRep G tau`. -/
@[expose] def SkeletalRepV1 (_rep : LieTwoRep G tau) : Type _ := V1

/-- Additive commutative group structure on `SkeletalRepV0 rep`, inherited from `V0`. -/
instance instAddCommGroupSkeletalRepV0 (rep : LieTwoRep G tau) :
    AddCommGroup (SkeletalRepV0 rep) := inferInstanceAs (AddCommGroup V0)

/-- `R`-module structure on `SkeletalRepV0 rep`, inherited from `V0`. -/
instance instModuleSkeletalRepV0 (rep : LieTwoRep G tau) :
    Module R (SkeletalRepV0 rep) := inferInstanceAs (Module R V0)

/-- Additive commutative group structure on `SkeletalRepV1 rep`, inherited from `V1`. -/
instance instAddCommGroupSkeletalRepV1 (rep : LieTwoRep G tau) :
    AddCommGroup (SkeletalRepV1 rep) := inferInstanceAs (AddCommGroup V1)

/-- `R`-module structure on `SkeletalRepV1 rep`, inherited from `V1`. -/
instance instModuleSkeletalRepV1 (rep : LieTwoRep G tau) :
    Module R (SkeletalRepV1 rep) := inferInstanceAs (Module R V1)

/-- Canonical `R`-linear equivalence `SkeletalRepV0 rep ≃ₗ[R] V0`. -/
def ofSkeletalRepV0 (rep : LieTwoRep G tau) : SkeletalRepV0 rep ≃ₗ[R] V0 := LinearEquiv.refl R V0

/-- Canonical `R`-linear equivalence `SkeletalRepV1 rep ≃ₗ[R] V1`. -/
def ofSkeletalRepV1 (rep : LieTwoRep G tau) : SkeletalRepV1 rep ≃ₗ[R] V1 := LinearEquiv.refl R V1

@[simp, grind =] theorem ofSkeletalRepV0_apply (rep : LieTwoRep G tau) (u : SkeletalRepV0 rep) :
    ofSkeletalRepV0 rep u = u := by rfl

@[simp, grind =] theorem ofSkeletalRepV0_symm_apply (rep : LieTwoRep G tau) (u : V0) :
    (ofSkeletalRepV0 rep).symm u = u := by rfl

@[simp, grind =] theorem ofSkeletalRepV1_apply (rep : LieTwoRep G tau) (ξ : SkeletalRepV1 rep) :
    ofSkeletalRepV1 rep ξ = ξ := by rfl

@[simp, grind =] theorem ofSkeletalRepV1_symm_apply (rep : LieTwoRep G tau) (ξ : V1) :
    (ofSkeletalRepV1 rep).symm ξ = ξ := by rfl

/-- Lie action of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV0 rep` via `(rep.f0 x).1.1`. -/
instance instLieRingModuleSkeletalRepV0 (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    LieRingModule (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 rep) where
  bracket x u :=
    (ofSkeletalRepV0 rep).symm ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1
      (ofSkeletalRepV0 rep u))
  add_lie x y u := by
    have h : (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x + LieTwoAlgebra.ofSkeletalZero G y)).1.1 =
        (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1 +
          (rep.f0 (LieTwoAlgebra.ofSkeletalZero G y)).1.1 := by rw [rep.f0.map_add]; rfl
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G (x + y))).1.1 (ofSkeletalRepV0 rep u) = _
    rw [map_add (LieTwoAlgebra.ofSkeletalZero G), h, LinearMap.add_apply]; rfl
  lie_add x u v := by
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1 (ofSkeletalRepV0 rep (u + v)) = _
    rw [map_add (ofSkeletalRepV0 rep),
      ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1).map_add]; rfl
  leibniz_lie x y u := by
    let x0 : g0 := LieTwoAlgebra.ofSkeletalZero G x
    let y0 : g0 := LieTwoAlgebra.ofSkeletalZero G y
    let u0 : V0 := ofSkeletalRepV0 rep u
    have hm := congrArg (fun A : TwoTermComplex.EndZero tau ↦ A.1.1 u0) (rep.map_l20 x0 y0)
    change (rep.f0 (G.l20 x0 y0)).1.1 u0 -
        ((rep.f0 x0).1.1 ((rep.f0 y0).1.1 u0) - (rep.f0 y0).1.1 ((rep.f0 x0).1.1 u0)) =
      tau (rep.f2 ![x0, y0] u0) at hm
    rw [tau_apply_of_isSkeletalRelRBLieTwo G tau] at hm
    change (rep.f0 x0).1.1 ((rep.f0 y0).1.1 u0) =
      (rep.f0 (G.l20 x0 y0)).1.1 u0 + (rep.f0 y0).1.1 ((rep.f0 x0).1.1 u0)
    rw [sub_eq_zero.mp hm]; abel

/-- `R`-Lie module structure of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV0 rep`. -/
instance instLieModuleSkeletalRepV0 (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    LieModule R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 rep) where
  smul_lie r x u := by
    have h : (rep.f0 (r • LieTwoAlgebra.ofSkeletalZero G x)).1.1 =
        r • (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1 := by rw [rep.f0.map_smul]; rfl
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G (r • x))).1.1 (ofSkeletalRepV0 rep u) = _
    rw [map_smul (LieTwoAlgebra.ofSkeletalZero G), h, LinearMap.smul_apply]; rfl
  lie_smul r x u := by
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1 (ofSkeletalRepV0 rep (r • u)) = _
    rw [map_smul (ofSkeletalRepV0 rep),
      ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1).map_smul]; rfl

/-- Lie action of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV1 rep` via `(rep.f0 x).1.2`. -/
instance instLieRingModuleSkeletalRepV1 (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    LieRingModule (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV1 rep) where
  bracket x ξ :=
    (ofSkeletalRepV1 rep).symm ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2
      (ofSkeletalRepV1 rep ξ))
  add_lie x y ξ := by
    have h : (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x + LieTwoAlgebra.ofSkeletalZero G y)).1.2 =
        (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2 +
          (rep.f0 (LieTwoAlgebra.ofSkeletalZero G y)).1.2 := by rw [rep.f0.map_add]; rfl
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G (x + y))).1.2 (ofSkeletalRepV1 rep ξ) = _
    rw [map_add (LieTwoAlgebra.ofSkeletalZero G), h, LinearMap.add_apply]; rfl
  lie_add x ξ η := by
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2 (ofSkeletalRepV1 rep (ξ + η)) = _
    rw [map_add (ofSkeletalRepV1 rep),
      ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2).map_add]; rfl
  leibniz_lie x y ξ := by
    let x0 : g0 := LieTwoAlgebra.ofSkeletalZero G x
    let y0 : g0 := LieTwoAlgebra.ofSkeletalZero G y
    let ξ0 : V1 := ofSkeletalRepV1 rep ξ
    have hm := congrArg (fun A : TwoTermComplex.EndZero tau ↦ A.1.2 ξ0) (rep.map_l20 x0 y0)
    change (rep.f0 (G.l20 x0 y0)).1.2 ξ0 -
        ((rep.f0 x0).1.2 ((rep.f0 y0).1.2 ξ0) - (rep.f0 y0).1.2 ((rep.f0 x0).1.2 ξ0)) =
      rep.f2 ![x0, y0] (tau ξ0) at hm
    rw [tau_apply_of_isSkeletalRelRBLieTwo G tau, map_zero] at hm
    change (rep.f0 x0).1.2 ((rep.f0 y0).1.2 ξ0) =
      (rep.f0 (G.l20 x0 y0)).1.2 ξ0 + (rep.f0 y0).1.2 ((rep.f0 x0).1.2 ξ0)
    rw [sub_eq_zero.mp hm]; abel

/-- `R`-Lie module structure of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV1 rep`. -/
instance instLieModuleSkeletalRepV1 (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    LieModule R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV1 rep) where
  smul_lie r x ξ := by
    have h : (rep.f0 (r • LieTwoAlgebra.ofSkeletalZero G x)).1.2 =
        r • (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2 := by rw [rep.f0.map_smul]; rfl
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G (r • x))).1.2 (ofSkeletalRepV1 rep ξ) = _
    rw [map_smul (LieTwoAlgebra.ofSkeletalZero G), h, LinearMap.smul_apply]; rfl
  lie_smul r x ξ := by
    change (rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2 (ofSkeletalRepV1 rep (r • ξ)) = _
    rw [map_smul (ofSkeletalRepV1 rep),
      ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2).map_smul]; rfl

/-- Formula for the Lie action of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV0 rep`. -/
@[simp, grind =]
theorem skeletalRepV0_bracket (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] (x : LieTwoAlgebra.SkeletalZero G) (u : SkeletalRepV0 rep) :
    ⁅x, u⁆ =
      (ofSkeletalRepV0 rep).symm
        ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.1 (ofSkeletalRepV0 rep u)) := by rfl

/-- Formula for the Lie action of `LieTwoAlgebra.SkeletalZero G` on `SkeletalRepV1 rep`. -/
@[simp, grind =]
theorem skeletalRepV1_bracket (rep : LieTwoRep G tau) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] (x : LieTwoAlgebra.SkeletalZero G) (ξ : SkeletalRepV1 rep) :
    ⁅x, ξ⁆ =
      (ofSkeletalRepV1 rep).symm
        ((rep.f0 (LieTwoAlgebra.ofSkeletalZero G x)).1.2 (ofSkeletalRepV1 rep ξ)) := by rfl

section Operators

variable {rep : LieTwoRep G tau}

/-- Degree-zero operator `skeletalT0 Θ : SkeletalRepV0 rep →ₗ[R] LieTwoAlgebra.SkeletalZero G`
extracted from `Θ : RelRBOpLieTwo G rep`. -/
def skeletalT0 (Θ : RelRBOpLieTwo G rep) :
    SkeletalRepV0 rep →ₗ[R] LieTwoAlgebra.SkeletalZero G :=
  (LieTwoAlgebra.ofSkeletalZero G).symm.toLinearMap ∘ₗ Θ.T0 ∘ₗ (ofSkeletalRepV0 rep).toLinearMap

/-- Definitional formula for `skeletalT0`. -/
theorem skeletalT0_def (Θ : RelRBOpLieTwo G rep) :
    skeletalT0 Θ =
      (LieTwoAlgebra.ofSkeletalZero G).symm.toLinearMap ∘ₗ
        Θ.T0 ∘ₗ (ofSkeletalRepV0 rep).toLinearMap := by rfl

/-- Pointwise evaluation of `skeletalT0 Θ`. -/
@[simp, grind =]
theorem skeletalT0_apply (Θ : RelRBOpLieTwo G rep) (u : SkeletalRepV0 rep) :
    skeletalT0 Θ u =
      (LieTwoAlgebra.ofSkeletalZero G).symm (Θ.T0 (ofSkeletalRepV0 rep u)) := by rfl

/-- Degree-one operator `skeletalT1 Θ : SkeletalRepV1 rep →ₗ[R] LieTwoAlgebra.SkeletalOne G`
extracted from `Θ : RelRBOpLieTwo G rep`. -/
def skeletalT1 (Θ : RelRBOpLieTwo G rep) :
    SkeletalRepV1 rep →ₗ[R] LieTwoAlgebra.SkeletalOne G :=
  (LieTwoAlgebra.ofSkeletalOne G).symm.toLinearMap ∘ₗ Θ.T1 ∘ₗ (ofSkeletalRepV1 rep).toLinearMap

/-- Definitional formula for `skeletalT1`. -/
theorem skeletalT1_def (Θ : RelRBOpLieTwo G rep) :
    skeletalT1 Θ =
      (LieTwoAlgebra.ofSkeletalOne G).symm.toLinearMap ∘ₗ
        Θ.T1 ∘ₗ (ofSkeletalRepV1 rep).toLinearMap := by rfl

/-- Pointwise evaluation of `skeletalT1 Θ`. -/
@[simp, grind =]
theorem skeletalT1_apply (Θ : RelRBOpLieTwo G rep) (ξ : SkeletalRepV1 rep) :
    skeletalT1 Θ ξ =
      (LieTwoAlgebra.ofSkeletalOne G).symm (Θ.T1 (ofSkeletalRepV1 rep ξ)) := by rfl

/-- The bilinear cross-action `skeletalMu rep : SkeletalRepV0 rep →ₗ[R] SkeletalOne G →ₗ[R]
SkeletalRepV1 rep` sending `u ↦ α ↦ -rep.f1 α u`. -/
def skeletalMu (rep : LieTwoRep G tau) :
    SkeletalRepV0 rep →ₗ[R] LieTwoAlgebra.SkeletalOne G →ₗ[R] SkeletalRepV1 rep :=
  LinearMap.mk₂ R
    (fun u α ↦
      (ofSkeletalRepV1 rep).symm
        (-rep.f1 (LieTwoAlgebra.ofSkeletalOne G α) (ofSkeletalRepV0 rep u)))
    (fun _ _ _ ↦ by simp only [map_add, neg_add])
    (fun _ _ _ ↦ by simp only [map_smul, map_neg, smul_neg])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, neg_add])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, map_neg, smul_neg])

/-- Definitional formula for `skeletalMu`. -/
theorem skeletalMu_def (rep : LieTwoRep G tau) (u : SkeletalRepV0 rep)
    (α : LieTwoAlgebra.SkeletalOne G) :
    skeletalMu rep u α =
      (ofSkeletalRepV1 rep).symm
        (-rep.f1 (LieTwoAlgebra.ofSkeletalOne G α) (ofSkeletalRepV0 rep u)) := by rfl

/-- Pointwise evaluation of `skeletalMu rep`. -/
@[simp, grind =]
theorem skeletalMu_apply (rep : LieTwoRep G tau) (u : SkeletalRepV0 rep)
    (α : LieTwoAlgebra.SkeletalOne G) :
    skeletalMu rep u α =
      (ofSkeletalRepV1 rep).symm
        (-rep.f1 (LieTwoAlgebra.ofSkeletalOne G α) (ofSkeletalRepV0 rep u)) := by rfl

/-- For any skeletal relative Rota--Baxter Lie 2-algebra `(G, rep, Θ)`, `skeletalT0 Θ` is a
relative Rota--Baxter operator on `LieTwoAlgebra.SkeletalZero G` with respect to
`SkeletalRepV0 rep`. -/
theorem isRelRotaBaxterOp_skeletalT0 (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    IsRelRotaBaxterOp (skeletalT0 Θ) where
  map_lie_relRB u v := by
    have h0 := Θ.op_zero (ofSkeletalRepV0 rep u) (ofSkeletalRepV0 rep v)
    rw [G.d_apply_of_isSkeletal] at h0
    change G.l20 (Θ.T0 (ofSkeletalRepV0 rep u)) (Θ.T0 (ofSkeletalRepV0 rep v)) =
      Θ.T0 ((rep.f0 (Θ.T0 (ofSkeletalRepV0 rep u))).1.1 (ofSkeletalRepV0 rep v) -
        (rep.f0 (Θ.T0 (ofSkeletalRepV0 rep v))).1.1 (ofSkeletalRepV0 rep u))
    exact (sub_eq_zero.mp h0).symm

/-- Typeclass instance registering `isRelRotaBaxterOp_skeletalT0`. -/
instance instIsRelRotaBaxterOpSkeletalT0 (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    IsRelRotaBaxterOp (skeletalT0 Θ) :=
  isRelRotaBaxterOp_skeletalT0 Θ

/-- For any skeletal relative Rota--Baxter Lie 2-algebra `(G, rep, Θ)`, `(skeletalT1 Θ,
skeletalMu rep)` is a representation of the relative Rota--Baxter Lie algebra
`(LieTwoAlgebra.SkeletalZero G, SkeletalRepV0 rep, skeletalT0 Θ)`. -/
theorem isRelRotaBaxterRep_skeletalT1 (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    IsRelRotaBaxterRep (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep) where
  map_lie_mu x u α := by
    let x0 : g0 := LieTwoAlgebra.ofSkeletalZero G x
    let α0 : g1 := LieTwoAlgebra.ofSkeletalOne G α
    let u0 : V0 := ofSkeletalRepV0 rep u
    have hm := LinearMap.congr_fun (rep.map_l21 x0 α0) u0
    rw [G.d_apply_of_isSkeletal, alt2_zero_right, LinearMap.zero_apply] at hm
    change rep.f1 (G.l21 x0 α0) u0 -
        ((rep.f0 x0).1.2 (rep.f1 α0 u0) - rep.f1 α0 ((rep.f0 x0).1.1 u0)) = 0 at hm
    change -rep.f1 α0 ((rep.f0 x0).1.1 u0) =
      (rep.f0 x0).1.2 (-rep.f1 α0 u0) - -rep.f1 (G.l21 x0 α0) u0
    rw [map_neg, sub_eq_zero.mp hm]; abel
  map_lie_tau u ξ := by
    let u0 : V0 := ofSkeletalRepV0 rep u
    let ξ0 : V1 := ofSkeletalRepV1 rep ξ
    have hm := Θ.op_mixed_l21 ξ0 u0
    rw [tau_apply_of_isSkeletalRelRBLieTwo G tau, alt2_zero_left, map_sub] at hm
    change G.l21 (Θ.T0 u0) (Θ.T1 ξ0) =
      Θ.T1 ((rep.f0 (Θ.T0 u0)).1.2 ξ0) + Θ.T1 (-rep.f1 (Θ.T1 ξ0) u0)
    rw [map_neg]
    exact eq_of_sub_eq_zero (by convert hm using 1; abel)

/-- Typeclass instance registering `isRelRotaBaxterRep_skeletalT1`. -/
instance instIsRelRotaBaxterRepSkeletalT1 (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    IsRelRotaBaxterRep (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep) :=
  isRelRotaBaxterRep_skeletalT1 Θ

private def skeletalL3Aux (G : LieTwoAlgebra R g0 g1) :
    LieTwoAlgebra.SkeletalZero G [⋀^Fin 3]→ₗ[R] LieTwoAlgebra.SkeletalOne G :=
  G.l3

private def skeletalF2Aux (rep : LieTwoRep G tau) :
    LieTwoAlgebra.SkeletalZero G [⋀^Fin 2]→ₗ[R] (SkeletalRepV0 rep →ₗ[R] SkeletalRepV1 rep) :=
  rep.f2

private def skeletalT2Aux (Θ : RelRBOpLieTwo G rep) :
    SkeletalRepV0 rep [⋀^Fin 2]→ₗ[R] LieTwoAlgebra.SkeletalOne G :=
  Θ.T2

/-- The underlying degree-3 cochain `((G.l3, -rep.f2), -Θ.T2)` extracted from `(G, rep, Θ)`. -/
def skeletalThreeCochain (Θ : RelRBOpLieTwo G rep) :
    relRBCochain R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 rep)
      (LieTwoAlgebra.SkeletalOne G) (SkeletalRepV1 rep) 3 :=
  ((skeletalL3Aux G, -skeletalF2Aux rep), -skeletalT2Aux Θ)

/-- Definitional formula for `skeletalThreeCochain Θ`. -/
theorem skeletalThreeCochain_def (Θ : RelRBOpLieTwo G rep) :
    skeletalThreeCochain Θ = ((G.l3, -rep.f2), -Θ.T2) := by rfl

/-- First Lie-module component `(skeletalThreeCochain Θ).1.1` equals `G.l3`. -/
@[simp, grind =]
theorem skeletalThreeCochain_fst_fst (Θ : RelRBOpLieTwo G rep) :
    (skeletalThreeCochain Θ).1.1 = G.l3 := by rfl

/-- Second Lie-module component `(skeletalThreeCochain Θ).1.2` equals `-rep.f2`. -/
@[simp, grind =]
theorem skeletalThreeCochain_fst_snd (Θ : RelRBOpLieTwo G rep) :
    (skeletalThreeCochain Θ).1.2 = -rep.f2 := by rfl

/-- Operator component `(skeletalThreeCochain Θ).2` equals `-Θ.T2`. -/
@[simp, grind =]
theorem skeletalThreeCochain_snd (Θ : RelRBOpLieTwo G rep) :
    (skeletalThreeCochain Θ).2 = -Θ.T2 := by rfl

/-- The degree-3 cochain `skeletalThreeCochain Θ` extracted from any skeletal relative
Rota--Baxter Lie 2-algebra `(G, rep, Θ)` is a 3-cocycle in
`LinearMap.ker (dRelRB (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep) 3)`. -/
theorem skeletalThreeCochain_mem_ker_dRelRB (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    skeletalThreeCochain Θ ∈
      LinearMap.ker (dRelRB (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep) 3) := by
  rw [mem_ker_dRelRB_three_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z w
    rw [← dRelRB_three_fst_fst_apply (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep)
      (skeletalThreeCochain Θ) x y z w, dRelRB_apply_fst, deltaLieRep_succ_fst,
      skeletalThreeCochain_fst_fst, G.jacobiator_eq_ce_d, zero_apply]
  · intro x y z u
    have hc1 : (skeletalThreeCochain Θ).1.1 = skeletalL3Aux G := rfl
    have hc2 : (skeletalThreeCochain Θ).1.2 = -skeletalF2Aux rep := rfl
    rw [hc1, hc2]
    refine (rep_map_l3_iff_cocycle_snd (skeletalMu rep) (skeletalL3Aux G) (skeletalF2Aux rep)
      x y z u).mp ?_
    let x0 : g0 := LieTwoAlgebra.ofSkeletalZero G x
    let y0 : g0 := LieTwoAlgebra.ofSkeletalZero G y
    let z0 : g0 := LieTwoAlgebra.ofSkeletalZero G z
    let u0 : V0 := ofSkeletalRepV0 rep u
    have hm := LinearMap.congr_fun (rep.map_l3 x0 y0 z0) u0
    change (rep.f2 ![G.l20 x0 y0, z0] u0 + rep.f2 ![G.l20 y0 z0, x0] u0 +
        rep.f2 ![G.l20 z0 x0, y0] u0 + rep.f1 (G.l3 ![x0, y0, z0]) u0) =
      ((rep.f0 x0).1.2 (rep.f2 ![y0, z0] u0) - rep.f2 ![y0, z0] ((rep.f0 x0).1.1 u0)) +
      ((rep.f0 y0).1.2 (rep.f2 ![z0, x0] u0) - rep.f2 ![z0, x0] ((rep.f0 y0).1.1 u0)) +
      ((rep.f0 z0).1.2 (rep.f2 ![x0, y0] u0) - rep.f2 ![x0, y0] ((rep.f0 z0).1.1 u0)) + 0 at hm
    rw [add_zero] at hm
    change rep.f2 ![G.l20 x0 y0, z0] u0 + rep.f2 ![G.l20 y0 z0, x0] u0 +
        rep.f2 ![G.l20 z0 x0, y0] u0 - -rep.f1 (G.l3 ![x0, y0, z0]) u0 =
      ((rep.f0 x0).1.2 (rep.f2 ![y0, z0] u0) - rep.f2 ![y0, z0] ((rep.f0 x0).1.1 u0)) +
      ((rep.f0 y0).1.2 (rep.f2 ![z0, x0] u0) - rep.f2 ![z0, x0] ((rep.f0 y0).1.1 u0)) +
      ((rep.f0 z0).1.2 (rep.f2 ![x0, y0] u0) - rep.f2 ![x0, y0] ((rep.f0 z0).1.1 u0))
    rw [sub_neg_eq_add]
    exact hm
  · intro v₁ v₂ v₃
    have hc1 : (skeletalThreeCochain Θ).1.1 = skeletalL3Aux G := rfl
    have hc2 : (skeletalThreeCochain Θ).1.2 = -skeletalF2Aux rep := rfl
    have hc3 : (skeletalThreeCochain Θ).2 = -skeletalT2Aux Θ := rfl
    rw [hc1, hc2, hc3]
    refine (op_three_iff_cocycle_thd (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep)
      (skeletalL3Aux G) (skeletalF2Aux rep) (skeletalT2Aux Θ) v₁ v₂ v₃).mp ?_
    let u₁ : V0 := ofSkeletalRepV0 rep v₁
    let u₂ : V0 := ofSkeletalRepV0 rep v₂
    let u₃ : V0 := ofSkeletalRepV0 rep v₃
    have hop := Θ.op_three u₁ u₂ u₃
    change (G.l21 (Θ.T0 u₁) (Θ.T2 ![u₂, u₃]) +
          Θ.T2 ![u₃, (rep.f0 (Θ.T0 u₁)).1.1 u₂ - (rep.f0 (Θ.T0 u₂)).1.1 u₁] +
          Θ.T1 (- -rep.f1 (Θ.T2 ![u₂, u₃]) u₁ + rep.f2 ![Θ.T0 u₂, Θ.T0 u₃] u₁)) +
        (G.l21 (Θ.T0 u₂) (Θ.T2 ![u₃, u₁]) +
          Θ.T2 ![u₁, (rep.f0 (Θ.T0 u₂)).1.1 u₃ - (rep.f0 (Θ.T0 u₃)).1.1 u₂] +
          Θ.T1 (- -rep.f1 (Θ.T2 ![u₃, u₁]) u₂ + rep.f2 ![Θ.T0 u₃, Θ.T0 u₁] u₂)) +
        (G.l21 (Θ.T0 u₃) (Θ.T2 ![u₁, u₂]) +
          Θ.T2 ![u₂, (rep.f0 (Θ.T0 u₃)).1.1 u₁ - (rep.f0 (Θ.T0 u₁)).1.1 u₃] +
          Θ.T1 (- -rep.f1 (Θ.T2 ![u₁, u₂]) u₃ + rep.f2 ![Θ.T0 u₁, Θ.T0 u₂] u₃)) +
        G.l3 ![Θ.T0 u₁, Θ.T0 u₂, Θ.T0 u₃] = 0
    simp only [neg_neg]
    exact hop

/-- The 3-cocycle `((G.l3, -rep.f2), -Θ.T2) ∈ ker (dRelRB (skeletalT0 Θ) (skeletalT1 Θ)
(skeletalMu rep) 3)` extracted from a skeletal relative Rota--Baxter Lie 2-algebra
`(G, rep, Θ)`. -/
def skeletalThreeCocycle (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    LinearMap.ker (dRelRB (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu rep) 3) :=
  ⟨skeletalThreeCochain Θ, skeletalThreeCochain_mem_ker_dRelRB Θ⟩

/-- Underlying cochain of `skeletalThreeCocycle Θ`. -/
@[simp, grind =]
theorem coe_skeletalThreeCocycle (Θ : RelRBOpLieTwo G rep) [G.IsSkeletal]
    [IsSkeletalRelRBLieTwo G tau] :
    (skeletalThreeCocycle Θ :
      relRBCochain R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 rep)
        (LieTwoAlgebra.SkeletalOne G) (SkeletalRepV1 rep) 3) =
      skeletalThreeCochain Θ := by rfl

end Operators

end SkeletalExtraction

/-! ### 4. Converse Construction and Classification Bijection -/

section Classification

variable {R g0 V0 g1 V1 : Type*} [CommRing R]
  [LieRing g0] [LieAlgebra R g0]
  [AddCommGroup V0] [Module R V0] [LieRingModule g0 V0] [LieModule R g0 V0]
  [AddCommGroup g1] [Module R g1] [LieRingModule g0 g1] [LieModule R g0 g1]
  [AddCommGroup V1] [Module R V1] [LieRingModule g0 V1] [LieModule R g0 V1]

section Converse

variable {T0 : V0 →ₗ[R] g0} {T1 : V1 →ₗ[R] g1} {mu : V0 →ₗ[R] g1 →ₗ[R] V1}
  [IsRelRotaBaxterOp T0] [IsRelRotaBaxterRep T0 T1 mu]

private def threeCocycleCE (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    LinearMap.ker (TauCeti.LieModule.Cohomology.d R g0 g1 3) :=
  ⟨c.1.1.1, by
    rw [LinearMap.mem_ker]
    have h0 : dRelRB T0 T1 mu 3 c.1 = 0 := LinearMap.mem_ker.mp c.2
    have h1 := congrArg (fun p ↦ p.1.1) h0
    rw [dRelRB_apply_fst, deltaLieRep_succ_fst] at h1
    exact h1⟩

/-- Skeletal Lie 2-algebra constructed from a relative Rota--Baxter 3-cocycle
`c ∈ LinearMap.ker (dRelRB T0 T1 mu 3)`, with `d = 0`, binary brackets `⁅·, ·⁆`, and
`l3 = c.1.1.1`. -/
def ofThreeCocycleLieTwo (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    LieTwoAlgebra R g0 g1 :=
  LieTwoAlgebra.ofThreeCocycle (threeCocycleCE c)

/-- Every `ofThreeCocycleLieTwo c` is skeletal (`d = 0`). -/
instance instIsSkeletalOfThreeCocycleLieTwo (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleLieTwo c).IsSkeletal := ⟨rfl⟩

@[simp] theorem ofThreeCocycleLieTwo_d (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleLieTwo c).d = 0 := by rfl

@[simp] theorem ofThreeCocycleLieTwo_l20 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) (x y : g0) :
    (ofThreeCocycleLieTwo c).l20 x y = ⁅x, y⁆ := by rfl

@[simp] theorem ofThreeCocycleLieTwo_l21 (c : LinearMap.ker (dRelRB T0 T1 mu 3))
    (x : g0) (α : g1) : (ofThreeCocycleLieTwo c).l21 x α = ⁅x, α⁆ := by rfl

@[simp] theorem ofThreeCocycleLieTwo_l3 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleLieTwo c).l3 = c.1.1.1 := by rfl

/-- Representation of `ofThreeCocycleLieTwo c` on `0 : V₁ →ₗ[R] V₀` constructed from a relative
Rota--Baxter 3-cocycle `c ∈ LinearMap.ker (dRelRB T0 T1 mu 3)`, with `f₀ x = (⁅x, ·⁆, ⁅x, ·⁆)`,
`f₁ α u = -mu u α`, and `f₂ = -c.1.1.2`. -/
def ofThreeCocycleRep (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    LieTwoRep (ofThreeCocycleLieTwo c) (0 : V1 →ₗ[R] V0) where
  f0 :=
    { toFun x := ⟨(LieModule.toEnd R g0 V0 x, LieModule.toEnd R g0 V1 x), by simp⟩
      map_add' x y := Subtype.ext <| Prod.ext (map_add _ x y) (map_add _ x y)
      map_smul' r x := Subtype.ext <| Prod.ext (map_smul _ r x) (map_smul _ r x) }
  f1 := -mu.flip
  f2 := -c.1.1.2
  d_comp _ := by apply Subtype.ext; ext1 <;> simp
  map_l20 _ _ := by apply Subtype.ext; ext1 <;> simp
  map_l21 x α := by
    ext u
    have hmu := IsRelRotaBaxterRep.map_lie_mu (T := T0) (tau := T1) (mu := mu) x u α
    change -mu u ⁅x, α⁆ - (⁅x, -mu u α⁆ - -mu ⁅x, u⁆ α) = (-c.1.1.2) ![x, 0] u
    rw [neg_apply, alt2_zero_right, LinearMap.neg_apply, LinearMap.zero_apply,
      neg_zero, hmu, lie_neg]; abel
  map_l3 x y z := by
    ext u
    have hc2 := ((mem_ker_dRelRB_three_iff T0 T1 mu c.1).mp c.2).2.1 x y z u
    have hm := (rep_map_l3_iff_cocycle_snd mu c.1.1.1 (-c.1.1.2) x y z u).mpr
      (by simpa only [neg_neg] using hc2)
    change ((-c.1.1.2) ![⁅x, y⁆, z] u + (-c.1.1.2) ![⁅y, z⁆, x] u +
        (-c.1.1.2) ![⁅z, x⁆, y] u + -mu u (c.1.1.1 ![x, y, z])) =
      (⁅x, (-c.1.1.2) ![y, z] u⁆ - (-c.1.1.2) ![y, z] ⁅x, u⁆) +
        (⁅y, (-c.1.1.2) ![z, x] u⁆ - (-c.1.1.2) ![z, x] ⁅y, u⁆) +
        (⁅z, (-c.1.1.2) ![x, y] u⁆ - (-c.1.1.2) ![x, y] ⁅z, u⁆) + 0
    rw [add_zero, ← sub_eq_add_neg]; exact hm

/-- Underlying endomorphism pair of `(ofThreeCocycleRep c).f0 x`. -/
theorem coe_ofThreeCocycleRep_f0 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) (x : g0) :
    (((ofThreeCocycleRep c).f0 x : TwoTermComplex.EndZero (0 : V1 →ₗ[R] V0)) :
      Module.End R V0 × Module.End R V1) =
      (LieModule.toEnd R g0 V0 x, LieModule.toEnd R g0 V1 x) := by rfl

@[simp, grind =]
theorem ofThreeCocycleRep_f0_fst_apply (c : LinearMap.ker (dRelRB T0 T1 mu 3))
    (x : g0) (u : V0) : ((ofThreeCocycleRep c).f0 x).1.1 u = ⁅x, u⁆ := by rfl

@[simp, grind =]
theorem ofThreeCocycleRep_f0_snd_apply (c : LinearMap.ker (dRelRB T0 T1 mu 3))
    (x : g0) (ξ : V1) : ((ofThreeCocycleRep c).f0 x).1.2 ξ = ⁅x, ξ⁆ := by rfl

@[simp, grind =]
theorem ofThreeCocycleRep_f1_apply (c : LinearMap.ker (dRelRB T0 T1 mu 3))
    (α : g1) (u : V0) : (ofThreeCocycleRep c).f1 α u = -mu u α := by rfl

@[simp]
theorem ofThreeCocycleRep_f2 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleRep c).f2 = -c.1.1.2 := by rfl

/-- Relative Rota--Baxter operator `(T0, T1, -c.1.2)` on `ofThreeCocycleLieTwo c` with respect to
`ofThreeCocycleRep c` constructed from a 3-cocycle `c ∈ LinearMap.ker (dRelRB T0 T1 mu 3)`. -/
def ofThreeCocycleRelRBOp (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    RelRBOpLieTwo (ofThreeCocycleLieTwo c) (ofThreeCocycleRep c) where
  T0 := T0
  T1 := T1
  T2 := -c.1.2
  chain_comm := by simp
  op_zero u v := by
    simp only [ofThreeCocycleRep_f0_fst_apply, ofThreeCocycleLieTwo_l20, ofThreeCocycleLieTwo_d,
      LinearMap.zero_apply]
    rw [IsRelRotaBaxterOp.map_lie_relRB (T := T0) u v, sub_self]
  op_mixed ξ v := by
    simp only [ofThreeCocycleRep_f1_apply, ofThreeCocycleRep_f0_snd_apply,
      LieTwoAlgebra.l21Right_apply, ofThreeCocycleLieTwo_l21, sub_neg_eq_add,
      LinearMap.zero_apply, neg_apply, alt2_zero_left, neg_zero]
    rw [IsRelRotaBaxterRep.map_lie_tau (T := T0) (tau := T1) (mu := mu) v ξ, map_sub, map_neg]
    abel
  op_three v₁ v₂ v₃ := by
    have hc3 := ((mem_ker_dRelRB_three_iff T0 T1 mu c.1).mp c.2).2.2 v₁ v₂ v₃
    simp only [ofThreeCocycleLieTwo_l21, ofThreeCocycleRep_f0_fst_apply,
      ofThreeCocycleRep_f1_apply, ofThreeCocycleRep_f2, ofThreeCocycleLieTwo_l3]
    exact (op_three_iff_cocycle_thd T0 T1 mu c.1.1.1 (-c.1.1.2) (-c.1.2) v₁ v₂ v₃).mpr
      (by simpa only [neg_neg] using hc3)

@[simp] theorem ofThreeCocycleRelRBOp_T0 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleRelRBOp c).T0 = T0 := by rfl

@[simp] theorem ofThreeCocycleRelRBOp_T1 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleRelRBOp c).T1 = T1 := by rfl

@[simp] theorem ofThreeCocycleRelRBOp_T2 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycleRelRBOp c).T2 = -c.1.2 := by rfl

end Converse

/-- Fiber of skeletal relative Rota--Baxter Lie 2-algebras `(G, rep, op)` over `0 : V₁ →ₗ[R] V₀`
inducing the fixed binary Lie brackets on `(g₀, V₀, g₁, V₁)`, cross-action `mu`, and linear maps
`(T0, T1)`. -/
structure SkeletalRelRBFiber (T0 : V0 →ₗ[R] g0) (T1 : V1 →ₗ[R] g1)
    (mu : V0 →ₗ[R] g1 →ₗ[R] V1) where
  /-- The underlying Lie 2-algebra `G`. -/
  G : LieTwoAlgebra R g0 g1
  /-- The underlying representation `rep` of `G` on `0 : V₁ →ₗ[R] V₀`. -/
  rep : LieTwoRep G (0 : V1 →ₗ[R] V0)
  /-- The underlying relative Rota--Baxter operator `op` on `G` with respect to `rep`. -/
  op : RelRBOpLieTwo G rep
  /-- Skeletal condition `G.d = 0`. -/
  d_eq_zero : G.d = 0
  /-- Compatibility of `G.l20` with the Lie bracket on `g0`. -/
  l20_eq (x y : g0) : G.l20 x y = ⁅x, y⁆
  /-- Compatibility of `G.l21` with the Lie action of `g0` on `g1`. -/
  l21_eq (x : g0) (α : g1) : G.l21 x α = ⁅x, α⁆
  /-- Compatibility of `(rep.f0 x).1.1` with the Lie action of `g0` on `V0`. -/
  rep_f0_V0 (x : g0) (u : V0) : (rep.f0 x).1.1 u = ⁅x, u⁆
  /-- Compatibility of `(rep.f0 x).1.2` with the Lie action of `g0` on `V1`. -/
  rep_f0_V1 (x : g0) (ξ : V1) : (rep.f0 x).1.2 ξ = ⁅x, ξ⁆
  /-- Compatibility of `rep.f1` with `-mu.flip`. -/
  rep_f1_eq (α : g1) (u : V0) : rep.f1 α u = -mu u α
  /-- Compatibility of `op.T0` with `T0`. -/
  op_T0_eq : op.T0 = T0
  /-- Compatibility of `op.T1` with `T1`. -/
  op_T1_eq : op.T1 = T1

namespace SkeletalRelRBFiber

section Ext

variable {T0 : V0 →ₗ[R] g0} {T1 : V1 →ₗ[R] g1} {mu : V0 →ₗ[R] g1 →ₗ[R] V1}

omit [LieModule R g0 V0] [LieModule R g0 g1] [LieModule R g0 V1] in
/-- The Lie 2-algebra `S.G` of any `S : SkeletalRelRBFiber T0 T1 mu` is skeletal. -/
theorem isSkeletal (S : SkeletalRelRBFiber T0 T1 mu) : S.G.IsSkeletal := ⟨S.d_eq_zero⟩

omit [LieModule R g0 V0] [LieModule R g0 g1] [LieModule R g0 V1] in
/-- Two skeletal relative Rota--Baxter Lie 2-algebras in the same fiber
`SkeletalRelRBFiber T0 T1 mu` are equal if and only if their homotopy components `G.l3`,
`rep.f2`, and `op.T2` coincide. -/
@[ext]
theorem ext {S₁ S₂ : SkeletalRelRBFiber T0 T1 mu}
    (hl3 : S₁.G.l3 = S₂.G.l3) (hf2 : S₁.rep.f2 = S₂.rep.f2) (hT2 : S₁.op.T2 = S₂.op.T2) :
    S₁ = S₂ := by
  have hG : S₁.G = S₂.G :=
    LieTwoAlgebra.ext (S₁.d_eq_zero.trans S₂.d_eq_zero.symm)
      (LinearMap.ext₂ fun x y ↦ (S₁.l20_eq x y).trans (S₂.l20_eq x y).symm)
      (LinearMap.ext₂ fun x α ↦ (S₁.l21_eq x α).trans (S₂.l21_eq x α).symm) hl3
  cases S₁ with
  | mk G₁ rep₁ op₁ hd₁ hl20₁ hl21₁ hf00₁ hf01₁ hf1₁ hT0₁ hT1₁ =>
    cases S₂ with
    | mk G₂ rep₂ op₂ hd₂ hl20₂ hl21₂ hf00₂ hf01₂ hf1₂ hT0₂ hT1₂ =>
      simp only at hG hl3 hf2 hT2
      subst hG
      have hrep : rep₁ = rep₂ :=
        LieTwoHom.ext
          (LinearMap.ext fun x ↦ Subtype.ext <| Prod.ext
            (LinearMap.ext fun u ↦ (hf00₁ x u).trans (hf00₂ x u).symm)
            (LinearMap.ext fun ξ ↦ (hf01₁ x ξ).trans (hf01₂ x ξ).symm))
          (LinearMap.ext₂ fun α u ↦ (hf1₁ α u).trans (hf1₂ α u).symm) hf2
      subst hrep
      have hop : op₁ = op₂ :=
        RelRBOpLieTwo.ext (hT0₁.trans hT0₂.symm) (hT1₁.trans hT1₂.symm) hT2
      subst hop
      rfl

end Ext

section Constructor

variable {T0 : V0 →ₗ[R] g0} {T1 : V1 →ₗ[R] g1} {mu : V0 →ₗ[R] g1 →ₗ[R] V1}
  [IsRelRotaBaxterOp T0] [IsRelRotaBaxterRep T0 T1 mu]

/-- Element of the skeletal fiber `SkeletalRelRBFiber T0 T1 mu` constructed from a 3-cocycle
`c ∈ LinearMap.ker (dRelRB T0 T1 mu 3)`. -/
def ofThreeCocycle (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    SkeletalRelRBFiber T0 T1 mu where
  G := ofThreeCocycleLieTwo c
  rep := ofThreeCocycleRep c
  op := ofThreeCocycleRelRBOp c
  d_eq_zero := ofThreeCocycleLieTwo_d c
  l20_eq := ofThreeCocycleLieTwo_l20 c
  l21_eq := ofThreeCocycleLieTwo_l21 c
  rep_f0_V0 := ofThreeCocycleRep_f0_fst_apply c
  rep_f0_V1 := ofThreeCocycleRep_f0_snd_apply c
  rep_f1_eq := ofThreeCocycleRep_f1_apply c
  op_T0_eq := ofThreeCocycleRelRBOp_T0 c
  op_T1_eq := ofThreeCocycleRelRBOp_T1 c

@[simp] theorem ofThreeCocycle_G (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycle c).G = ofThreeCocycleLieTwo c := by rfl

/-- The ternary bracket `l3` of `ofThreeCocycle c` equals the first 3-cocycle component. -/
theorem ofThreeCocycle_l3 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycle c).G.l3 = c.1.1.1 := by rfl

@[simp] theorem ofThreeCocycle_f2 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycle c).rep.f2 = -c.1.1.2 := by rfl

@[simp] theorem ofThreeCocycle_T2 (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (ofThreeCocycle c).op.T2 = -c.1.2 := by rfl

end Constructor

end SkeletalRelRBFiber

section Bijection

variable (T0 : V0 →ₗ[R] g0) (T1 : V1 →ₗ[R] g1) (mu : V0 →ₗ[R] g1 →ₗ[R] V1)
  [IsRelRotaBaxterOp T0] [IsRelRotaBaxterRep T0 T1 mu]

/-- Fiberwise classification bijection between skeletal relative Rota--Baxter Lie 2-algebras
in `SkeletalRelRBFiber T0 T1 mu` and relative Rota--Baxter 3-cocycles in
`LinearMap.ker (dRelRB T0 T1 mu 3)`, sending `(G, rep, op)` to `((G.l3, -rep.f2), -op.T2)`. -/
def skeletalRelRBLieTwoEquivThreeCocycle :
    SkeletalRelRBFiber T0 T1 mu ≃ LinearMap.ker (dRelRB T0 T1 mu 3) where
  toFun S :=
    ⟨((S.G.l3, -S.rep.f2), -S.op.T2), by
      rw [mem_ker_dRelRB_three_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro x y z w
        have hd3 : TauCeti.LieModule.Cohomology.d R g0 g1 3 S.G.l3 = 0 :=
          LinearMap.mem_ker.mp
            (LieTwoAlgebra.skeletalFiberEquivThreeCocycle
              ⟨S.G, S.d_eq_zero, S.l20_eq, S.l21_eq⟩).2
        rw [← dRelRB_three_fst_fst_apply T0 T1 mu ((S.G.l3, -S.rep.f2), -S.op.T2) x y z w,
          dRelRB_apply_fst, deltaLieRep_succ_fst]
        change (TauCeti.LieModule.Cohomology.d R g0 g1 3 S.G.l3) ![x, y, z, w] = 0
        rw [hd3, zero_apply]
      · intro x y z u
        refine (rep_map_l3_iff_cocycle_snd mu S.G.l3 S.rep.f2 x y z u).mp ?_
        have hm := LinearMap.congr_fun (S.rep.map_l3 x y z) u
        change (S.rep.f2 ![S.G.l20 x y, z] u + S.rep.f2 ![S.G.l20 y z, x] u +
            S.rep.f2 ![S.G.l20 z x, y] u + S.rep.f1 (S.G.l3 ![x, y, z]) u) =
          ((S.rep.f0 x).1.2 (S.rep.f2 ![y, z] u) - S.rep.f2 ![y, z] ((S.rep.f0 x).1.1 u)) +
          ((S.rep.f0 y).1.2 (S.rep.f2 ![z, x] u) - S.rep.f2 ![z, x] ((S.rep.f0 y).1.1 u)) +
          ((S.rep.f0 z).1.2 (S.rep.f2 ![x, y] u) - S.rep.f2 ![x, y] ((S.rep.f0 z).1.1 u)) + 0
          at hm
        simp only [S.l20_eq, S.rep_f1_eq, S.rep_f0_V0, S.rep_f0_V1, add_zero] at hm
        rw [← sub_eq_add_neg] at hm
        exact hm
      · intro v₁ v₂ v₃
        refine (op_three_iff_cocycle_thd T0 T1 mu S.G.l3 S.rep.f2 S.op.T2 v₁ v₂ v₃).mp ?_
        have hop := S.op.op_three v₁ v₂ v₃
        simp only [S.op_T0_eq, S.op_T1_eq, S.l21_eq, S.rep_f0_V0, S.rep_f1_eq] at hop
        exact hop⟩
  invFun := SkeletalRelRBFiber.ofThreeCocycle
  left_inv S :=
    SkeletalRelRBFiber.ext rfl (neg_neg S.rep.f2) (neg_neg S.op.T2)
  right_inv c := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact neg_neg c.1.1.2
    · exact neg_neg c.1.2

/-- Underlying degree-3 cochain of `skeletalRelRBLieTwoEquivThreeCocycle T0 T1 mu S`. -/
@[grind =]
theorem coe_skeletalRelRBLieTwoEquivThreeCocycle_apply (S : SkeletalRelRBFiber T0 T1 mu) :
    (skeletalRelRBLieTwoEquivThreeCocycle T0 T1 mu S : relRBCochain R g0 V0 g1 V1 3) =
      ((S.G.l3, -S.rep.f2), -S.op.T2) := by rfl

/-- Inverse of `skeletalRelRBLieTwoEquivThreeCocycle T0 T1 mu` is
`SkeletalRelRBFiber.ofThreeCocycle`. -/
@[grind =]
theorem skeletalRelRBLieTwoEquivThreeCocycle_symm_apply
    (c : LinearMap.ker (dRelRB T0 T1 mu 3)) :
    (skeletalRelRBLieTwoEquivThreeCocycle T0 T1 mu).symm c =
      SkeletalRelRBFiber.ofThreeCocycle c := by rfl

/-- On any fiber element `S : SkeletalRelRBFiber T0 T1 mu`, `skeletalRelRBLieTwoEquivThreeCocycle`
agrees at the cochain level with `skeletalThreeCochain S.op`. -/
theorem coe_skeletalRelRBLieTwoEquivThreeCocycle_eq_skeletalThreeCochain
    (S : SkeletalRelRBFiber T0 T1 mu) :
    (skeletalRelRBLieTwoEquivThreeCocycle T0 T1 mu S).1 = skeletalThreeCochain S.op := by rfl

end Bijection

end Classification

end Papers.arxiv_2108_08294
