module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.CentralExtensions
public import Papers.arxiv_2106_00336.LowDimModels

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second Cohomology of 2D and 3D Nilpotent Left-Symmetric Algebras

Formalization of Section 1.4.1 of Adashev–Kaygorodov–Khudoyberdiyev–Sattarov
(`arXiv:2106.00336`): coordinate bilinear forms `deltaCocycle` (`Δ_{ij}`), scoped
`LeftNovikovRing`/`LeftNovikovAlgebra ℂ` instances and `H²_L = H²_N` for `0_n` and `L^{2*}_{01}`,
and annihilators, coboundaries, cocycle equations, cohomology bases, direct sums, dimensions, and
coordinate equivalences for `L^{3*}_{01}`–`L^{3*}_{06}` (with `L^{3*}_{04}(0)` Remark 1).

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety

public section

/-! ### 1. Coordinate Bilinear Forms and Basis Criteria on `c.Alg` -/

section BilinearCoords

/-- Elementary bilinear form `Δ_{ij}(x, y) = x.val i * y.val j` on `c.Alg`. -/
def deltaCocycle {n : ℕ} (c : AlgStruct ℂ n) (i j : Fin n) : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y ↦ x.val i * y.val j)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm])

/-- Definitional unfolding of `deltaCocycle`. -/
theorem deltaCocycle_def {n : ℕ} (c : AlgStruct ℂ n) (i j : Fin n) :
    deltaCocycle c i j = LinearMap.mk₂ ℂ (fun x y ↦ x.val i * y.val j)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm]) := by
  rfl

/-- Coordinate evaluation of `deltaCocycle`. -/
@[simp] theorem deltaCocycle_apply {n : ℕ} (c : AlgStruct ℂ n) (i j : Fin n) (x y : c.Alg) :
    deltaCocycle c i j x y = x.val i * y.val j := by rfl

/-- Pairing `deltaCocycle c i j (c.basisElem l) (c.basisElem m) = δ_{il} δ_{jm}`. -/
theorem deltaCocycle_basisElem {n : ℕ} (c : AlgStruct ℂ n) (i j l m : Fin n) :
    deltaCocycle c i j (c.basisElem l) (c.basisElem m) = if i = l ∧ j = m then 1 else 0 := by
  simp only [deltaCocycle_apply, AlgStruct.basisElem_val, Pi.single_apply]
  by_cases hi : i = l <;> by_cases hj : j = m <;> simp [hi, hj]

private lemma alg_eq_sum_basisElem {n : ℕ} {c : AlgStruct ℂ n} (x : c.Alg) :
    x = ∑ i : Fin n, x.val i • c.basisElem i := by
  ext m
  have hs : (∑ i : Fin n, x.val i • c.basisElem i).val =
      ∑ i : Fin n, x.val i • (c.basisElem i).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) _ Finset.univ
  rw [hs]; simp [Finset.sum_apply, Pi.single_apply]

private lemma mul_two_expand {n : ℕ} {c : AlgStruct ℂ n} (x y : c.Alg) :
    x * y = ∑ i, ∑ j, (x.val i * y.val j) • (c.basisElem i * c.basisElem j) := by
  conv_lhs => rw [alg_eq_sum_basisElem x, alg_eq_sum_basisElem y]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, Finset.mul_sum]; simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, smul_smul]

/-- Canonical `ℂ`-linear equivalence between bilinear forms on `c.Alg` and `n × n` matrices. -/
def bilinFormEquiv {n : ℕ} (c : AlgStruct ℂ n) :
    (c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun θ := Matrix.of fun i j ↦ θ (c.basisElem i) (c.basisElem j)
  invFun M := LinearMap.mk₂ ℂ (fun x y ↦ ∑ i, ∑ j, x.val i * y.val j * M i j)
    (fun _ _ _ ↦ by simp [LinearMap.BilinAlg.add_val, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, mul_assoc,
        Finset.mul_sum])
    (fun _ _ _ ↦ by simp [LinearMap.BilinAlg.add_val, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        mul_assoc, Finset.mul_sum])
  left_inv θ := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    conv_rhs => rw [alg_eq_sum_basisElem x, alg_eq_sum_basisElem y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.mk₂_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  right_inv M := by
    ext i j; simp [LinearMap.mk₂_apply, AlgStruct.basisElem_val, Pi.single_apply, ite_mul]
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

@[simp] theorem bilinFormEquiv_apply {n : ℕ} (c : AlgStruct ℂ n)
    (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) (i j : Fin n) :
    bilinFormEquiv c θ i j = θ (c.basisElem i) (c.basisElem j) := by rfl
@[simp] theorem bilinFormEquiv_symm_apply {n : ℕ} (c : AlgStruct ℂ n)
    (M : Matrix (Fin n) (Fin n) ℂ) (x y : c.Alg) :
    (bilinFormEquiv c).symm M x y = ∑ i, ∑ j, x.val i * y.val j * M i j := by rfl
theorem bilinFormEquiv_deltaCocycle {n : ℕ} (c : AlgStruct ℂ n) (i j l m : Fin n) :
    bilinFormEquiv c (deltaCocycle c i j) l m = if i = l ∧ j = m then 1 else 0 :=
  deltaCocycle_basisElem c i j l m

private lemma eq_of_eval_basis {n : ℕ} {c : AlgStruct ℂ n} {θ₁ θ₂ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ}
    (h : ∀ i j : Fin n, θ₁ (c.basisElem i) (c.basisElem j) =
      θ₂ (c.basisElem i) (c.basisElem j)) : θ₁ = θ₂ :=
  (bilinFormEquiv c).injective <| by ext i j; exact h i j

private lemma sum_sum_deltaCocycle_basis {n : ℕ} (c : AlgStruct ℂ n)
    (M : Fin n → Fin n → ℂ) (a b : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, M i j • deltaCocycle c i j) (c.basisElem a) (c.basisElem b) =
      M a b := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, deltaCocycle_basisElem]
  rw [Finset.sum_eq_single a (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
      (by simp), Finset.sum_eq_single b (fun _ _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Every bilinear form `θ` on `c.Alg` expands as `∑ i, ∑ j, θ(e_i, e_j) • Δ_{ij}`. -/
theorem bilin_eq_sum_deltaCocycle {n : ℕ} (c : AlgStruct ℂ n) (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) :
    θ = ∑ i : Fin n, ∑ j : Fin n, bilinFormEquiv c θ i j • deltaCocycle c i j :=
  eq_of_eval_basis fun l m ↦ (sum_sum_deltaCocycle_basis c (bilinFormEquiv c θ) l m).symm

/-- Linear independence of `{Δ_{ij}}` on `c.Alg`. -/
theorem deltaCocycle_linearIndependent {n : ℕ} (c : AlgStruct ℂ n) :
    LinearIndependent ℂ (fun p : Fin n × Fin n ↦ deltaCocycle c p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]; intro a ha ⟨i, j⟩
  have h := congrArg
    (fun θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ ↦ θ (c.basisElem i) (c.basisElem j)) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    deltaCocycle_basisElem] at h
  rw [Finset.sum_eq_single (i, j) (fun ⟨u, v⟩ _ huv ↦ by simp [Prod.ext_iff.not.mp huv])
    (by simp)] at h
  simpa using h

private lemma bilin_mul_left_expand {n : ℕ} {c : AlgStruct ℂ n} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] V) (x y z : c.Alg) :
    θ (x * y) z = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (x.val i * y.val j * z.val k) • θ (c.basisElem i * c.basisElem j) (c.basisElem k) := by
  rw [mul_two_expand x y]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [alg_eq_sum_basisElem z]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]

private lemma bilin_mul_right_expand {n : ℕ} {c : AlgStruct ℂ n} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] V) (x y z : c.Alg) :
    θ x (y * z) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (x.val i * y.val j * z.val k) • θ (c.basisElem i) (c.basisElem j * c.basisElem k) := by
  conv_lhs => rw [alg_eq_sum_basisElem x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_two_expand y z]; simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]

/-- Checking `θ ∈ cocycles ℂ c.Alg V` reduces to `c.basisElem`. -/
theorem mem_cocycles_iff_basis {n : ℕ} {c : AlgStruct ℂ n} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] V} :
    θ ∈ cocycles ℂ c.Alg V ↔ ∀ i j k : Fin n,
      θ (c.basisElem i * c.basisElem j) (c.basisElem k) -
        θ (c.basisElem i) (c.basisElem j * c.basisElem k) =
      θ (c.basisElem j * c.basisElem i) (c.basisElem k) -
        θ (c.basisElem j) (c.basisElem i * c.basisElem k) := by
  rw [mem_cocycles_iff]; refine ⟨fun h i j k ↦ h _ _ _, fun h x y z ↦ ?_⟩
  rw [bilin_mul_left_expand, bilin_mul_right_expand, bilin_mul_left_expand,
    bilin_mul_right_expand]
  simp_rw [← Finset.sum_sub_distrib]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← smul_sub, ← smul_sub, h i j k, mul_comm (x.val i) (y.val j)]

/-- Checking `θ ∈ novikovCocycles ℂ c.Alg V` reduces to `c.basisElem`. -/
theorem mem_novikovCocycles_iff_basis {n : ℕ} {c : AlgStruct ℂ n} {V : Type*}
    [AddCommGroup V] [Module ℂ V] {θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] V} :
    θ ∈ novikovCocycles ℂ c.Alg V ↔ θ ∈ cocycles ℂ c.Alg V ∧ ∀ i j k : Fin n,
      θ (c.basisElem i * c.basisElem j) (c.basisElem k) =
        θ (c.basisElem i * c.basisElem k) (c.basisElem j) := by
  rw [mem_novikovCocycles_iff]
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc, fun i j k ↦ hr _ _ _⟩, fun ⟨hc, hr⟩ ↦ ⟨hc, fun x y z ↦ ?_⟩⟩
  rw [bilin_mul_left_expand, bilin_mul_left_expand]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [hr i j k, mul_right_comm (x.val i) (y.val j) (z.val k)]

private lemma coboundary_gen_eq {c : AlgStruct ℂ 3} (k : Fin 3) (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ)
    (h : ∀ i j : Fin 3, θ (c.basisElem i) (c.basisElem j) = c (i, j, k)) :
    (∑ i : Fin 3, ∑ j : Fin 3, c (i, j, k) • deltaCocycle c i j) = θ :=
  eq_of_eval_basis fun a b ↦ by rw [sum_sum_deltaCocycle_basis, h a b]

private lemma coboundaries_eq_span_range {n : ℕ} (c : AlgStruct ℂ n) :
    coboundaries ℂ c.Alg ℂ = Submodule.span ℂ (Set.range fun k : Fin n ↦
      ∑ i : Fin n, ∑ j : Fin n, c (i, j, k) • deltaCocycle c i j) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro _ h; rw [mem_coboundaries_iff] at h; rcases h with ⟨f, rfl⟩
    rw [show coboundaryHom ℂ c.Alg ℂ f = ∑ k : Fin n, f (c.basisElem k) •
        (∑ i : Fin n, ∑ j : Fin n, c (i, j, k) • deltaCocycle c i j) from
      eq_of_eval_basis fun a b ↦ by
        rw [coboundaryHom_apply, AlgStruct.basisElem_mul_basisElem, map_sum,
          LinearMap.sum_apply, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [sum_sum_deltaCocycle_basis, mul_comm]]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, mem_coboundaries_iff]
    let fk : c.Alg →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ x.val k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨fk, eq_of_eval_basis fun a b ↦ ?_⟩
    rw [coboundaryHom_apply, AlgStruct.basisElem_mul_basisElem, sum_sum_deltaCocycle_basis, map_sum]
    simp [fk, Pi.single_apply]

private lemma coboundaries_three_eq_span_singleton {c : AlgStruct ℂ 3}
    (θ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) (k₀ : Fin 3)
    (hk₀ : ∀ a b : Fin 3, θ (c.basisElem a) (c.basisElem b) = c (a, b, k₀))
    (hother : ∀ k : Fin 3, k ≠ k₀ → ∀ a b : Fin 3, c (a, b, k) = 0) :
    coboundaries ℂ c.Alg ℂ = Submodule.span ℂ {θ} := by
  rw [coboundaries_eq_span_range]; refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; dsimp only; by_cases hk : k = k₀
    · subst hk; rw [coboundary_gen_eq k θ hk₀]; exact Submodule.subset_span rfl
    · rw [coboundary_gen_eq k 0 fun a b ↦ (hother k hk a b).symm]; exact Submodule.zero_mem _
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Submodule.subset_span ⟨k₀, coboundary_gen_eq k₀ θ hk₀⟩

private lemma coboundaries_three_eq_span_pair {c : AlgStruct ℂ 3}
    (θ₁ θ₂ : c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) (h0 : ∀ a b : Fin 3, c (a, b, 0) = 0)
    (h1 : ∀ a b : Fin 3, θ₁ (c.basisElem a) (c.basisElem b) = c (a, b, 1))
    (h2 : ∀ a b : Fin 3, θ₂ (c.basisElem a) (c.basisElem b) = c (a, b, 2)) :
    coboundaries ℂ c.Alg ℂ = Submodule.span ℂ {θ₁, θ₂} := by
  rw [coboundaries_eq_span_range]; refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩; dsimp only
    rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [coboundary_gen_eq 0 0 fun a b ↦ (h0 a b).symm]; exact Submodule.zero_mem _
    · rw [coboundary_gen_eq 1 θ₁ h1]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [coboundary_gen_eq 2 θ₂ h2]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨1, coboundary_gen_eq 1 _ h1⟩
    · exact Submodule.subset_span ⟨2, coboundary_gen_eq 2 _ h2⟩

private lemma annihilator_eq_span_last {c : AlgStruct ℂ 3}
    (hc2 : ∀ i k : Fin 3, c (2, i, k) = 0 ∧ c (i, 2, k) = 0)
    (hxy : ∀ x : c.Alg, (∀ y : c.Alg, x * y = 0 ∧ y * x = 0) → x.val 0 = 0 ∧ x.val 1 = 0) :
    NonAssocAlgebra.annihilator ℂ c.Alg = Submodule.span ℂ {c.basisElem 2} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx; rw [NonAssocAlgebra.mem_annihilator_iff] at hx; obtain ⟨hx0, hx1⟩ := hxy x hx
    rw [show x = x.val 2 • c.basisElem 2 from by ext k; fin_cases k <;> simp [hx0, hx1]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, NonAssocAlgebra.mem_annihilator_iff]; intro y
    exact ⟨by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, (hc2 _ k).1],
      by ext k; simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three, (hc2 _ k).2]⟩

private lemma ann_val_left {c : AlgStruct ℂ 3} {x : c.Alg}
    (hx : ∀ y : c.Alg, x * y = 0 ∧ y * x = 0) (j k : Fin 3) :
    ∑ a : Fin 3, x.val a * c (a, j, k) = 0 := by
  have h := congrArg (fun z : c.Alg ↦ z.val k) (hx (c.basisElem j)).1
  fin_cases j <;> simpa [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using h

private lemma ann_val_right {c : AlgStruct ℂ 3} {x : c.Alg}
    (hx : ∀ y : c.Alg, x * y = 0 ∧ y * x = 0) (j k : Fin 3) :
    ∑ a : Fin 3, x.val a * c (j, a, k) = 0 := by
  have h := congrArg (fun z : c.Alg ↦ z.val k) (hx (c.basisElem j)).2
  fin_cases j <;> simpa [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] using h

end BilinearCoords

/-! ### 2. Scoped Novikov Instances and 2D / Abelian Cocycle Equalities -/

section NovikovInstancesAndLowDim

/-- `LeftNovikovAlgebra` structure on `c.Alg` for any `c ∈ nilpotentNovikovVariety ℂ n`. -/
@[expose, instance_reducible]
noncomputable def leftNovikovAlgebraOfMemNilpotentNovikovVariety {n : ℕ} {c : AlgStruct ℂ n}
    (hc : c ∈ nilpotentNovikovVariety ℂ n) :
    @LeftNovikovAlgebra ℂ c.Alg _ (leftNovikovRingOfMemNilpotentNovikovVariety hc) :=
  let _ := leftNovikovRingOfMemNilpotentNovikovVariety hc
  { smul_assoc := smul_mul_assoc, smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }

/-- Scoped `LeftNovikovRing` instance on `0_n`. -/
@[instance_reducible] noncomputable scoped instance instNR0 (n : ℕ) :
    LeftNovikovRing (0 : AlgStruct ℂ n).Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety zero_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `0_n`. -/
@[instance_reducible] noncomputable scoped instance instNA0 (n : ℕ) :
    LeftNovikovAlgebra ℂ (0 : AlgStruct ℂ n).Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety zero_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{2*}_{01}`. -/
@[instance_reducible] noncomputable scoped instance instNR2s01 : LeftNovikovRing L2s_01.Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety L2s_01_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{2*}_{01}`. -/
@[instance_reducible] noncomputable scoped instance instNA2s01 : LeftNovikovAlgebra ℂ L2s_01.Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety L2s_01_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{01}`. -/
@[instance_reducible] noncomputable scoped instance instNR01 : LeftNovikovRing L3s_01.Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety L3s_01_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{01}`. -/
@[instance_reducible] noncomputable scoped instance instNA01 : LeftNovikovAlgebra ℂ L3s_01.Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety L3s_01_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{02}`. -/
@[instance_reducible] noncomputable scoped instance instNR02 : LeftNovikovRing L3s_02.Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety L3s_02_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{02}`. -/
@[instance_reducible] noncomputable scoped instance instNA02 : LeftNovikovAlgebra ℂ L3s_02.Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety L3s_02_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{03}`. -/
@[instance_reducible] noncomputable scoped instance instNR03 : LeftNovikovRing L3s_03.Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety L3s_03_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{03}`. -/
@[instance_reducible] noncomputable scoped instance instNA03 : LeftNovikovAlgebra ℂ L3s_03.Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety L3s_03_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{04}(λ)`. -/
@[instance_reducible] noncomputable scoped instance instNR04 (lam : ℂ) :
    LeftNovikovRing (L3s_04 lam).Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety (L3s_04_mem_nilpotentNovikovVariety lam)
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{04}(λ)`. -/
@[instance_reducible] noncomputable scoped instance instNA04 (lam : ℂ) :
    LeftNovikovAlgebra ℂ (L3s_04 lam).Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety (L3s_04_mem_nilpotentNovikovVariety lam)
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{05}`. -/
@[instance_reducible] noncomputable scoped instance instNR05 : LeftNovikovRing L3s_05.Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety L3s_05_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{05}`. -/
@[instance_reducible] noncomputable scoped instance instNA05 : LeftNovikovAlgebra ℂ L3s_05.Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety L3s_05_mem_nilpotentNovikovVariety
/-- Scoped `LeftNovikovRing` instance on `L^{3*}_{06}(λ)`. -/
@[instance_reducible] noncomputable scoped instance instNR06 (lam : ℂ) :
    LeftNovikovRing (L3s_06 lam).Alg :=
  leftNovikovRingOfMemNilpotentNovikovVariety (L3s_06_mem_nilpotentNovikovVariety lam)
/-- Scoped `LeftNovikovAlgebra ℂ` instance on `L^{3*}_{06}(λ)`. -/
@[instance_reducible] noncomputable scoped instance instNA06 (lam : ℂ) :
    LeftNovikovAlgebra ℂ (L3s_06 lam).Alg :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety (L3s_06_mem_nilpotentNovikovVariety lam)

private lemma novikovSubspace_eq_top_of_eq {A V : Type*} [LeftNovikovRing A]
    [LeftNovikovAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (h : novikovCocycles ℂ A V = cocycles ℂ A V) : novikovCohomologySubspace ℂ A V = ⊤ :=
  eq_top_iff.mpr fun c _ ↦ by
    induction c using cohom_induction with
    | h θ => rw [cohomMk_mem_novikovCohomologySubspace_iff, h]; exact θ.2

private lemma nonNovikovGoodGrassmannian_eq_empty_of_eq {A : Type*} [LeftNovikovRing A]
    [LeftNovikovAlgebra ℂ A]
    (h : ∀ V : Type, [AddCommGroup V] → [Module ℂ V] → novikovCocycles ℂ A V = cocycles ℂ A V)
    (s : ℕ) : nonNovikovGoodGrassmannian ℂ A s = ∅ := by
  ext W; simp only [Set.mem_empty_iff_false, iff_false]; intro hW
  let b := Module.finBasisOfFinrankEq ℂ W.submodule W.finrank_submodule
  choose η hη using fun i : Fin s ↦ cohomMk_surjective ℂ A ℂ (b i).1
  let θ : A →ₗ[ℂ] A →ₗ[ℂ] (Fin s → ℂ) := LinearMap.mk₂ ℂ (fun x y i ↦ (η i).1 x y)
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)
  let e := Pi.basisFun ℂ (Fin s)
  have hcoord (i : Fin s) : coordCocycle e θ i = (η i).1 := by
    ext x y; simp [coordCocycle_apply, e, θ]
  have hθZ : θ ∈ cocycles ℂ A (Fin s → ℂ) :=
    (mem_cocycles_iff_coordCocycle e _).mpr fun i ↦ (hcoord i).symm ▸ (η i).2
  have hWspan : W.submodule = Submodule.span ℂ (Set.range (fun i : Fin s ↦
      cohomMk ℂ A ℂ ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθZ i⟩)) := by
    rw [show (fun i : Fin s ↦
        cohomMk ℂ A ℂ ⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθZ i⟩) =
        fun i : Fin s ↦ (b i : SecondCohomology ℂ A ℂ) from funext fun i ↦ by
      rw [show (⟨coordCocycle e θ i, coordCocycle_mem_cocycles e hθZ i⟩ :
        cocycles ℂ A ℂ) = η i from Subtype.ext (hcoord i), hη i]]
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (b i).2)
    have hval := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hval; simp only [SetLike.val_smul] at hval; rw [← hval]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hθNS : θ ∈ nonSplitExtensionCocycles ℂ A (Fin s → ℂ) :=
    (mem_nonSplitExtensionCocycles_iff_goodGrassmannian e hθZ).mpr
      ⟨W, (novikovGoodGrassmannian_union_nonNovikov ℂ A s) ▸ Or.inr hW, hWspan⟩
  exact ((cocycleGrassmannian_mem_nonNovikovGoodGrassmannian_iff e hθNS).mp
      (Grassmannian.ext ((cocycleGrassmannian_submodule e hθNS).trans hWspan.symm) ▸ hW))
    ((isNovikovMul_centralExtension_iff hθZ).mpr ((h (Fin s → ℂ)).symm ▸ hθZ))

/-- Multiplication in the `n`-dimensional abelian algebra `(0 : AlgStruct ℂ n).Alg` is zero. -/
theorem zeroAlg_mul (n : ℕ) (x y : (0 : AlgStruct ℂ n).Alg) : x * y = 0 := by
  ext k; simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
/-- `Ann(0_n) = ⊤`. -/
theorem zeroAlg_annihilator (n : ℕ) :
    NonAssocAlgebra.annihilator ℂ (0 : AlgStruct ℂ n).Alg = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦
    ⟨zeroAlg_mul n x y, zeroAlg_mul n y x⟩
/-- `Z²_N(0_n, V) = Z²_L(0_n, V)` for all `n` and `V`. -/
theorem zeroAlg_novikovCocycles_eq (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCocycles ℂ (0 : AlgStruct ℂ n).Alg V = cocycles ℂ (0 : AlgStruct ℂ n).Alg V := by
  ext θ; simp [mem_novikovCocycles_iff, zeroAlg_mul]
/-- `H²_N(0_n, V) = H²_L(0_n, V)` (`novikovCohomologySubspace = ⊤`) for all `n` and `V`. -/
theorem zeroAlg_novikovCohomologySubspace_eq_top (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCohomologySubspace ℂ (0 : AlgStruct ℂ n).Alg V = ⊤ :=
  novikovSubspace_eq_top_of_eq (zeroAlg_novikovCocycles_eq n V)
/-- Every central extension of `0_n` (in particular `0_1, 0_2, 0_3`) is Novikov. -/
theorem zeroAlg_centralExtension_isNovikovMul (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : (0 : AlgStruct ℂ n).Alg →ₗ[ℂ] (0 : AlgStruct ℂ n).Alg →ₗ[ℂ] V}
    (hθ : θ ∈ cocycles ℂ (0 : AlgStruct ℂ n).Alg V) : IsNovikovMul (CentralExtension θ) :=
  (isNovikovMul_centralExtension_iff hθ).mpr ((zeroAlg_novikovCocycles_eq n V).symm ▸ hθ)
/-- `U_s(0_n) = ∅` for all `n, s`. -/
theorem zeroAlg_nonNovikovGoodGrassmannian_eq_empty (n s : ℕ) :
    nonNovikovGoodGrassmannian ℂ (0 : AlgStruct ℂ n).Alg s = ∅ :=
  nonNovikovGoodGrassmannian_eq_empty_of_eq (fun V ↦ zeroAlg_novikovCocycles_eq n V) s

/-- `Ann(L^{2*}_{01}) = span {e₂}`. -/
theorem L2s_01_annihilator :
    NonAssocAlgebra.annihilator ℂ L2s_01.Alg = Submodule.span ℂ {L2s_01.basisElem 1} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ hx ↦ ?_)
  · rw [NonAssocAlgebra.mem_annihilator_iff] at hx
    have h0 : x.val 0 = 0 := by
      simpa [LinearMap.BilinAlg.mul_val, Fin.sum_univ_two] using
        congrArg (fun z : L2s_01.Alg ↦ z.val 1) (hx (L2s_01.basisElem 0)).1
    rw [show x = x.val 1 • L2s_01.basisElem 1 from by ext k; fin_cases k <;> simp [h0]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, NonAssocAlgebra.mem_annihilator_iff]
    intro y; exact ⟨by ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_two],
      by ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_two]⟩
/-- Cocycle characterization on `L^{2*}_{01}`: `θ ∈ Z²_L(L^{2*}_{01}, V) ↔ θ(e₂, e₂) = 0`. -/
theorem L2s_01_mem_cocycles_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : L2s_01.Alg →ₗ[ℂ] L2s_01.Alg →ₗ[ℂ] V} :
    θ ∈ cocycles ℂ L2s_01.Alg V ↔ θ (L2s_01.basisElem 1) (L2s_01.basisElem 1) = 0 := by
  rw [mem_cocycles_iff_basis]
  refine ⟨fun h ↦ by simpa [AlgStruct.basisElem_mul_basisElem] using h 1 0 0, fun h i j k ↦ ?_⟩
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_two, L2s_01_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h]
/-- `Z²_N(L^{2*}_{01}, V) = Z²_L(L^{2*}_{01}, V)` for every `V`. -/
theorem L2s_01_novikovCocycles_eq (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCocycles ℂ L2s_01.Alg V = cocycles ℂ L2s_01.Alg V := by
  refine le_antisymm novikovCocycles_le_cocycles fun θ hθ ↦ ?_
  rw [mem_novikovCocycles_iff_basis]; refine ⟨hθ, fun i j k ↦ ?_⟩
  have h11 := L2s_01_mem_cocycles_iff.mp hθ
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_two, L2s_01_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11]
/-- `H²_N(L^{2*}_{01}, V) = H²_L(L^{2*}_{01}, V)` (`novikovCohomologySubspace = ⊤`). -/
theorem L2s_01_novikovCohomologySubspace_eq_top (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCohomologySubspace ℂ L2s_01.Alg V = ⊤ :=
  novikovSubspace_eq_top_of_eq (L2s_01_novikovCocycles_eq V)
/-- Every central extension of `L^{2*}_{01}` is Novikov. -/
theorem L2s_01_centralExtension_isNovikovMul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : L2s_01.Alg →ₗ[ℂ] L2s_01.Alg →ₗ[ℂ] V} (hθ : θ ∈ cocycles ℂ L2s_01.Alg V) :
    IsNovikovMul (CentralExtension θ) :=
  (isNovikovMul_centralExtension_iff hθ).mpr ((L2s_01_novikovCocycles_eq V).symm ▸ hθ)
/-- `U_s(L^{2*}_{01}) = ∅` for all `s`. -/
theorem L2s_01_nonNovikovGoodGrassmannian_eq_empty (s : ℕ) :
    nonNovikovGoodGrassmannian ℂ L2s_01.Alg s = ∅ :=
  nonNovikovGoodGrassmannian_eq_empty_of_eq L2s_01_novikovCocycles_eq s

end NovikovInstancesAndLowDim

/-! ### 3. Private Cohomology Coordinate Equivalence Builder -/

section CohomBuilder

private def cohomMapOfCoords {c : AlgStruct ℂ 3} {k : ℕ}
    (g : Fin k → cocycles ℂ c.Alg ℂ) : (Fin k → ℂ) →ₗ[ℂ] SecondCohomology ℂ c.Alg ℂ where
  toFun α := ∑ i : Fin k, α i • cohomMk ℂ c.Alg ℂ (g i)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]; rfl

private structure CohomData (c : AlgStruct ℂ 3) (k : ℕ) where
  g : Fin k → cocycles ℂ c.Alg ℂ
  coords : (c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin k → ℂ)
  hvan : ∀ θ ∈ coboundaries ℂ c.Alg ℂ, coords θ = 0
  hdual : ∀ i j : Fin k, coords (g j).1 i = if i = j then 1 else 0
  hspan : ∀ θ ∈ cocycles ℂ c.Alg ℂ, θ - ∑ i : Fin k, coords θ i • (g i).1 ∈ coboundaries ℂ c.Alg ℂ

private lemma CohomData.cohomMk_eq_sum {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k)
    (θ : cocycles ℂ c.Alg ℂ) :
    cohomMk ℂ c.Alg ℂ θ = ∑ i : Fin k, d.coords θ.1 i • cohomMk ℂ c.Alg ℂ (d.g i) := by
  simp_rw [← map_smul]; rw [← map_sum, cohomMk_eq_iff]
  simpa [Submodule.coe_sum, SetLike.val_smul] using d.hspan θ.1 θ.2

private lemma CohomData.bijective {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k) :
    Function.Bijective (cohomMapOfCoords d.g) := by
  refine ⟨fun α β hab ↦ ?_, fun x ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_sub] at hab; rw [← sub_eq_zero]
    have hmem : ((∑ i : Fin k, (α - β) i • d.g i : cocycles ℂ c.Alg ℂ) :
        c.Alg →ₗ[ℂ] c.Alg →ₗ[ℂ] ℂ) ∈ coboundaries ℂ c.Alg ℂ := by
      rw [← cohomMk_eq_zero_iff]; simpa [cohomMapOfCoords] using hab
    ext j; have hj := congrFun (d.hvan _ hmem) j
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, d.hdual, mul_ite, mul_one, mul_zero, Pi.zero_apply] at hj
    rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [hi.symm]) (by simp)] at hj
    simpa using hj
  · induction x using cohom_induction with
    | h θ => exact ⟨d.coords θ.1, (d.cohomMk_eq_sum θ).symm⟩

private noncomputable def CohomData.equiv {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k) :
    SecondCohomology ℂ c.Alg ℂ ≃ₗ[ℂ] (Fin k → ℂ) :=
  (LinearEquiv.ofBijective (cohomMapOfCoords d.g) d.bijective).symm

private lemma CohomData.equiv_symm_apply {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k)
    (α : Fin k → ℂ) : d.equiv.symm α = ∑ i : Fin k, α i • cohomMk ℂ c.Alg ℂ (d.g i) := rfl

private lemma CohomData.equiv_mk {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k)
    (θ : cocycles ℂ c.Alg ℂ) : d.equiv (cohomMk ℂ c.Alg ℂ θ) = d.coords θ.1 := by
  apply d.equiv.symm.injective
  rw [d.equiv.symm_apply_apply, d.equiv_symm_apply, ← d.cohomMk_eq_sum]

private lemma CohomData.linearIndependent {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k) :
    LinearIndependent ℂ (fun i : Fin k ↦ cohomMk ℂ c.Alg ℂ (d.g i)) := by
  rw [Fintype.linearIndependent_iff]; intro α hsum i
  have h := congrArg d.equiv hsum
  rw [map_zero, ← d.equiv_symm_apply α, d.equiv.apply_symm_apply] at h; exact congrFun h i

private lemma CohomData.span_eq_top {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k) :
    Submodule.span ℂ (Set.range (fun i : Fin k ↦ cohomMk ℂ c.Alg ℂ (d.g i))) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by
    rw [← d.equiv.symm_apply_apply x, d.equiv_symm_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma CohomData.finrank_second {c : AlgStruct ℂ 3} {k : ℕ} (d : CohomData c k) :
    Module.finrank ℂ (SecondCohomology ℂ c.Alg ℂ) = k := by
  rw [d.equiv.finrank_eq, Module.finrank_fin_fun]

private noncomputable abbrev lnr {c : AlgStruct ℂ 3}
    (hc : c ∈ nilpotentNovikovVariety ℂ 3) :=
  leftNovikovRingOfMemNilpotentNovikovVariety hc
private noncomputable abbrev lna {c : AlgStruct ℂ 3}
    (hc : c ∈ nilpotentNovikovVariety ℂ 3) :=
  leftNovikovAlgebraOfMemNilpotentNovikovVariety hc

private structure NovikovCohomData (c : AlgStruct ℂ 3) (k r : ℕ) extends CohomData c k where
  hc : c ∈ nilpotentNovikovVariety ℂ 3
  hr : r ≤ k
  hmem : ∀ i : Fin r, (g ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩).1 ∈ novikovCocycles ℂ c.Alg ℂ
  hvanNov : ∀ θ ∈ novikovCocycles ℂ c.Alg ℂ, ∀ i : Fin k, r ≤ i.1 → coords θ i = 0

private lemma cohomMk_congr {c : AlgStruct ℂ 3} {k : ℕ} (g : Fin k → cocycles ℂ c.Alg ℂ)
    {i j : Fin k} (hij : i.1 = j.1) : cohomMk ℂ c.Alg ℂ (g i) = cohomMk ℂ c.Alg ℂ (g j) :=
  congrArg (fun idx ↦ cohomMk ℂ c.Alg ℂ (g idx)) (Fin.ext hij)

private lemma NovikovCohomData.novikovSubspace_eq {c : AlgStruct ℂ 3} {k r : ℕ}
    (d : NovikovCohomData c k r) :
    @novikovCohomologySubspace ℂ c.Alg ℂ _ (lnr d.hc) (lna d.hc) _ _ =
      Submodule.span ℂ (Set.range (fun i : Fin r ↦
        cohomMk ℂ c.Alg ℂ (d.g ⟨i.1, Nat.lt_of_lt_of_le i.2 d.hr⟩))) := by
  let _ := lnr d.hc; let _ := lna d.hc
  refine le_antisymm (fun x hx ↦ ?_)
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (cohomMk_mem_novikovCohomologySubspace_iff _).mpr
      (d.hmem i))
  induction x using cohom_induction with
  | h θ =>
    have hθN := (cohomMk_mem_novikovCohomologySubspace_iff θ).mp hx
    rw [d.cohomMk_eq_sum θ]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.1 < r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · rw [d.hvanNov θ.1 hθN j (Nat.le_of_not_lt hj), zero_smul]; exact Submodule.zero_mem _

private lemma NovikovCohomData.isCompl {c : AlgStruct ℂ 3} {k r : ℕ}
    (d : NovikovCohomData c k r) :
    IsCompl (@novikovCohomologySubspace ℂ c.Alg ℂ _ (lnr d.hc) (lna d.hc) _ _)
      (Submodule.span ℂ (Set.range (fun i : Fin (k - r) ↦
        cohomMk ℂ c.Alg ℂ (d.g ⟨r + i.1, by omega⟩)))) := by
  let _ := lnr d.hc; let _ := lna d.hc
  rw [d.novikovSubspace_eq, isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_, eq_top_iff.mpr ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx1 hx2
    rcases hx1 with ⟨a, rfl⟩; rcases hx2 with ⟨b, hb⟩
    have hcomp (i : Fin r) : a i = 0 := by
      have h1 := congrArg (fun z ↦ d.equiv z ⟨i.1, Nat.lt_of_lt_of_le i.2 d.hr⟩) hb
      have he1 (j : Fin r) : d.equiv (cohomMk ℂ c.Alg ℂ (d.g ⟨j.1, Nat.lt_of_lt_of_le j.2 d.hr⟩))
          ⟨i.1, Nat.lt_of_lt_of_le i.2 d.hr⟩ = if i = j then 1 else 0 := by
        rw [d.equiv_mk, d.hdual]; by_cases hij : i = j <;> simp [hij, Fin.val_ne_of_ne]
      have he2 (j : Fin (k - r)) : d.equiv (cohomMk ℂ c.Alg ℂ (d.g ⟨r + j.1, by omega⟩))
          ⟨i.1, Nat.lt_of_lt_of_le i.2 d.hr⟩ = 0 := by
        rw [d.equiv_mk, d.hdual]; simp [Fin.ext_iff, show i.1 ≠ r + j.1 by omega]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he1, he2,
        mul_zero, Finset.sum_const_zero, mul_ite, mul_one] at h1
      rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm]) (by simp)] at h1
      simpa using h1.symm
    rw [Submodule.mem_bot]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hcomp i]
  · refine le_trans (by rw [d.span_eq_top]) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩; by_cases hj : j.1 < r
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨⟨j.1 - r, by omega⟩, cohomMk_congr d.g (by dsimp only; omega)⟩)

private lemma NovikovCohomData.isCompl_one {c : AlgStruct ℂ 3} {k r : ℕ}
    (d : NovikovCohomData c k r) (hkr : k - r = 1) (hrlt : r < k) :
    IsCompl (@novikovCohomologySubspace ℂ c.Alg ℂ _ (lnr d.hc) (lna d.hc) _ _)
      (Submodule.span ℂ {cohomMk ℂ c.Alg ℂ (d.g ⟨r, hrlt⟩)}) := by
  let _ := lnr d.hc; let _ := lna d.hc
  convert d.isCompl using 2; ext x; simp only [Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨⟨0, by omega⟩, (cohomMk_congr d.g (by dsimp only; simp)).trans hx.symm⟩,
    fun ⟨i, hi⟩ ↦ hi.symm.trans (cohomMk_congr d.g (by dsimp only; omega))⟩

private lemma NovikovCohomData.isCompl_two {c : AlgStruct ℂ 3} {k r : ℕ}
    (d : NovikovCohomData c k r) (hkr : k - r = 2) (hr0 : r < k) (hr1 : r + 1 < k) :
    IsCompl (@novikovCohomologySubspace ℂ c.Alg ℂ _ (lnr d.hc) (lna d.hc) _ _)
      (Submodule.span ℂ
        {cohomMk ℂ c.Alg ℂ (d.g ⟨r, hr0⟩), cohomMk ℂ c.Alg ℂ (d.g ⟨r + 1, hr1⟩)}) := by
  let _ := lnr d.hc; let _ := lna d.hc
  convert d.isCompl using 2; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, cohomMk_congr d.g (by dsimp only; simp)⟩
    · exact ⟨⟨1, by omega⟩, cohomMk_congr d.g rfl⟩
  · rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h0 | h1
    · exact Or.inl (hi.symm.trans (cohomMk_congr d.g (by dsimp only; omega)))
    · exact Or.inr (hi.symm.trans (cohomMk_congr d.g (by dsimp only; omega)))

private lemma NovikovCohomData.finrank_novikov {c : AlgStruct ℂ 3} {k r : ℕ}
    (d : NovikovCohomData c k r) :
    Module.finrank ℂ (@novikovCohomologySubspace ℂ c.Alg ℂ _ (lnr d.hc) (lna d.hc) _ _) =
      r := by
  let _ := lnr d.hc; let _ := lna d.hc
  rw [d.novikovSubspace_eq]
  have hli : LinearIndependent ℂ (fun i : Fin r ↦
      cohomMk ℂ c.Alg ℂ (d.g ⟨i.1, Nat.lt_of_lt_of_le i.2 d.hr⟩)) :=
    d.linearIndependent.comp _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end CohomBuilder

/-! ### 4. Section 1.4.1 Table: Case 1 (`L^{3*}_{01}`) -/

section CaseL3s01

/-- `Ann(L^{3*}_{01}) = span {e₂, e₃}`. -/
theorem L3s_01_annihilator :
    NonAssocAlgebra.annihilator ℂ L3s_01.Alg =
      Submodule.span ℂ {L3s_01.basisElem 1, L3s_01.basisElem 2} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx; rw [NonAssocAlgebra.mem_annihilator_iff] at hx
    have h0 : x.val 0 = 0 := by simpa [Fin.sum_univ_three] using ann_val_left hx 0 1
    rw [show x = x.val 1 • L3s_01.basisElem 1 + x.val 2 • L3s_01.basisElem 2 from by
      ext k; fin_cases k <;> simp [h0]]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, NonAssocAlgebra.mem_annihilator_iff] <;>
      intro y <;> constructor <;>
        (ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three])
/-- `B²(L^{3*}_{01}, ℂ) = span {Δ_{00}}`. -/
theorem L3s_01_coboundaries_eq :
    coboundaries ℂ L3s_01.Alg ℂ = Submodule.span ℂ {deltaCocycle L3s_01 0 0} :=
  coboundaries_three_eq_span_singleton _ 1 (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    fun k hk a b ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all
/-- Cocycle membership on `L^{3*}_{01}`: `θ(e₂, e₂) = 0 ∧ θ(e₃, e₂) = 0`. -/
theorem L3s_01_mem_cocycles_iff {θ : L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ L3s_01.Alg ℂ ↔
      θ (L3s_01.basisElem 1) (L3s_01.basisElem 1) = 0 ∧
        θ (L3s_01.basisElem 2) (L3s_01.basisElem 1) = 0 := by
  rw [mem_cocycles_iff_basis]
  refine ⟨fun h ↦ ⟨by simpa [AlgStruct.basisElem_mul_basisElem] using h 1 0 0,
      by simpa [AlgStruct.basisElem_mul_basisElem] using h 2 0 0⟩, fun ⟨h11, h21⟩ i j k ↦ ?_⟩
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_01_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11, h21]
/-- Novikov cocycle membership on `L^{3*}_{01}`: `Z²_L ∧ θ(e₂, e₃) = 0`. -/
theorem L3s_01_mem_novikovCocycles_iff {θ : L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ L3s_01.Alg ℂ ↔
      θ (L3s_01.basisElem 1) (L3s_01.basisElem 1) = 0 ∧
        θ (L3s_01.basisElem 2) (L3s_01.basisElem 1) = 0 ∧
        θ (L3s_01.basisElem 1) (L3s_01.basisElem 2) = 0 := by
  rw [mem_novikovCocycles_iff_basis, L3s_01_mem_cocycles_iff]
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc.1, hc.2, by simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 0 2⟩,
    fun ⟨h11, h21, h12⟩ ↦ ⟨⟨h11, h21⟩, fun i j k ↦ ?_⟩⟩
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_01_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11, h12]

/-- Six basis cocycles of `H²_L(L^{3*}_{01})`: `Δ_{01}, Δ_{02}, Δ_{10}, Δ_{20}, Δ_{22}, Δ_{12}`. -/
def L3s_01_basisCocycles (i : Fin 6) : cocycles ℂ L3s_01.Alg ℂ :=
  ⟨![deltaCocycle L3s_01 0 1, deltaCocycle L3s_01 0 2, deltaCocycle L3s_01 1 0,
      deltaCocycle L3s_01 2 0, deltaCocycle L3s_01 2 2, deltaCocycle L3s_01 1 2] i,
    by fin_cases i <;> rw [L3s_01_mem_cocycles_iff] <;> simp⟩
@[simp] theorem L3s_01_basisCocycles_coe (i : Fin 6) :
    (L3s_01_basisCocycles i : L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle L3s_01 0 1, deltaCocycle L3s_01 0 2, deltaCocycle L3s_01 1 0,
        deltaCocycle L3s_01 2 0, deltaCocycle L3s_01 2 2, deltaCocycle L3s_01 1 2] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{01}`. -/
def L3s_01_coords : (L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun θ := let e := L3s_01.basisElem
    ![θ (e 0) (e 1), θ (e 0) (e 2), θ (e 1) (e 0), θ (e 2) (e 0), θ (e 2) (e 2), θ (e 1) (e 2)]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
@[simp] theorem L3s_01_coords_apply (θ : L3s_01.Alg →ₗ[ℂ] L3s_01.Alg →ₗ[ℂ] ℂ) :
    L3s_01_coords θ = ![θ (L3s_01.basisElem 0) (L3s_01.basisElem 1),
      θ (L3s_01.basisElem 0) (L3s_01.basisElem 2), θ (L3s_01.basisElem 1) (L3s_01.basisElem 0),
      θ (L3s_01.basisElem 2) (L3s_01.basisElem 0), θ (L3s_01.basisElem 2) (L3s_01.basisElem 2),
      θ (L3s_01.basisElem 1) (L3s_01.basisElem 2)] := by rfl

private def L3s_01_novData : NovikovCohomData L3s_01 6 5 where
  g := L3s_01_basisCocycles; coords := L3s_01_coords
  hc := L3s_01_mem_nilpotentNovikovVariety; hr := by omega
  hvan θ hθ := by
    rcases Submodule.mem_span_singleton.mp (L3s_01_coboundaries_eq ▸ hθ) with ⟨a, rfl⟩
    ext i; fin_cases i <;> simp
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h11, h21⟩ := L3s_01_mem_cocycles_iff.mp hθ
    refine L3s_01_coboundaries_eq ▸ Submodule.mem_span_singleton.mpr
      ⟨θ (L3s_01.basisElem 0) (L3s_01.basisElem 0), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_six, h11, h21]
  hmem i := by fin_cases i <;> rw [L3s_01_mem_novikovCocycles_iff] <;> simp
  hvanNov θ hθ i hi := by
    rw [show i = 5 from Fin.ext (by omega)]; exact (L3s_01_mem_novikovCocycles_iff.mp hθ).2.2

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{01}) ≃ₗ[ℂ] (Fin 6 → ℂ)`. -/
noncomputable def L3s_01_cohomEquiv : SecondCohomology ℂ L3s_01.Alg ℂ ≃ₗ[ℂ] (Fin 6 → ℂ) :=
  L3s_01_novData.equiv
@[simp] theorem L3s_01_cohomEquiv_mk (θ : cocycles ℂ L3s_01.Alg ℂ) :
    L3s_01_cohomEquiv (cohomMk ℂ L3s_01.Alg ℂ θ) = L3s_01_coords θ.1 := L3s_01_novData.equiv_mk θ
@[simp] theorem L3s_01_cohomEquiv_symm_apply (α : Fin 6 → ℂ) : L3s_01_cohomEquiv.symm α =
    ∑ i : Fin 6, α i • cohomMk ℂ L3s_01.Alg ℂ (L3s_01_basisCocycles i) :=
  L3s_01_novData.equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{01})`. -/
theorem L3s_01_cohomMk_eq_sum (θ : cocycles ℂ L3s_01.Alg ℂ) : cohomMk ℂ L3s_01.Alg ℂ θ =
    ∑ i : Fin 6, L3s_01_coords θ.1 i • cohomMk ℂ L3s_01.Alg ℂ (L3s_01_basisCocycles i) :=
  L3s_01_novData.cohomMk_eq_sum θ
/-- Linear independence of the six basis classes of `H²_L(L^{3*}_{01})`. -/
theorem L3s_01_basisClasses_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 6 ↦ cohomMk ℂ L3s_01.Alg ℂ (L3s_01_basisCocycles i)) :=
  L3s_01_novData.linearIndependent
/-- Spanning of `H²_L(L^{3*}_{01})` by the six basis classes. -/
theorem L3s_01_basisClasses_span : Submodule.span ℂ
    (Set.range (fun i : Fin 6 ↦ cohomMk ℂ L3s_01.Alg ℂ (L3s_01_basisCocycles i))) = ⊤ :=
  L3s_01_novData.span_eq_top
/-- Exact description of `H²_N(L^{3*}_{01})` (`dim = 5`). -/
theorem L3s_01_novikovCohomologySubspace_eq : novikovCohomologySubspace ℂ L3s_01.Alg ℂ =
    Submodule.span ℂ (Set.range (fun i : Fin 5 ↦ cohomMk ℂ L3s_01.Alg ℂ
      (L3s_01_basisCocycles ⟨i.1, by omega⟩))) := L3s_01_novData.novikovSubspace_eq
/-- Direct-sum decomposition `H²_L(L^{3*}_{01}) = H²_N(L^{3*}_{01}) ⊕ span {[Δ_{12}]}`. -/
theorem L3s_01_secondCohomology_isCompl : IsCompl (novikovCohomologySubspace ℂ L3s_01.Alg ℂ)
    (Submodule.span ℂ {cohomMk ℂ L3s_01.Alg ℂ (L3s_01_basisCocycles 5)}) :=
  L3s_01_novData.isCompl_one rfl (by omega)
/-- `dim H²_N(L^{3*}_{01}) = 5`. -/
theorem L3s_01_finrank_novikovCohomology :
    Module.finrank ℂ (novikovCohomologySubspace ℂ L3s_01.Alg ℂ) = 5 :=
  L3s_01_novData.finrank_novikov
/-- `dim H²_L(L^{3*}_{01}) = 6`. -/
theorem L3s_01_finrank_secondCohomology :
    Module.finrank ℂ (SecondCohomology ℂ L3s_01.Alg ℂ) = 6 := L3s_01_novData.finrank_second

end CaseL3s01

/-! ### 5. Section 1.4.1 Table: Case 2 (`L^{3*}_{02}`) -/

section CaseL3s02

/-- `Ann(L^{3*}_{02}) = span {e₃}`. -/
theorem L3s_02_annihilator :
    NonAssocAlgebra.annihilator ℂ L3s_02.Alg = Submodule.span ℂ {L3s_02.basisElem 2} :=
  annihilator_eq_span_last (fun i k ↦ by constructor <;> (fin_cases i <;> fin_cases k <;> simp))
    fun x hx ↦ ⟨by simpa [Fin.sum_univ_three] using ann_val_left hx 0 2,
      by simpa [Fin.sum_univ_three] using ann_val_left hx 1 2⟩
/-- `B²(L^{3*}_{02}, ℂ) = span {Δ_{00} + Δ_{11}}`. -/
theorem L3s_02_coboundaries_eq : coboundaries ℂ L3s_02.Alg ℂ =
    Submodule.span ℂ {deltaCocycle L3s_02 0 0 + deltaCocycle L3s_02 1 1} :=
  coboundaries_three_eq_span_singleton _ 2 (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    fun k hk a b ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all
/-- Cocycle membership on `L^{3*}_{02}`: `θ(e₁, e₃) = 0 ∧ θ(e₂, e₃) = 0 ∧ θ(e₃, e₃) = 0`. -/
theorem L3s_02_mem_cocycles_iff {θ : L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ L3s_02.Alg ℂ ↔
      θ (L3s_02.basisElem 0) (L3s_02.basisElem 2) = 0 ∧
        θ (L3s_02.basisElem 1) (L3s_02.basisElem 2) = 0 ∧
        θ (L3s_02.basisElem 2) (L3s_02.basisElem 2) = 0 := by
  rw [mem_cocycles_iff_basis]
  refine ⟨fun h ↦ ⟨by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 1,
      by simpa [AlgStruct.basisElem_mul_basisElem] using h 1 0 0,
      by simpa [AlgStruct.basisElem_mul_basisElem] using h 2 0 0⟩, fun ⟨h02, h12, h22⟩ i j k ↦ ?_⟩
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_02_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h02, h12, h22]
/-- Novikov cocycle membership on `L^{3*}_{02}`: `Z²_L ∧ θ(e₃, e₁) = 0 ∧ θ(e₃, e₂) = 0`. -/
theorem L3s_02_mem_novikovCocycles_iff {θ : L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ L3s_02.Alg ℂ ↔
      θ (L3s_02.basisElem 0) (L3s_02.basisElem 2) = 0 ∧
        θ (L3s_02.basisElem 1) (L3s_02.basisElem 2) = 0 ∧
        θ (L3s_02.basisElem 2) (L3s_02.basisElem 2) = 0 ∧
        θ (L3s_02.basisElem 2) (L3s_02.basisElem 0) = 0 ∧
        θ (L3s_02.basisElem 2) (L3s_02.basisElem 1) = 0 := by
  rw [mem_novikovCocycles_iff_basis, L3s_02_mem_cocycles_iff]
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc.1, hc.2.1, hc.2.2,
      by simpa [AlgStruct.basisElem_mul_basisElem] using hr 1 1 0,
      by simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 0 1⟩,
    fun ⟨h02, h12, h22, h20, h21⟩ ↦ ⟨⟨h02, h12, h22⟩, fun i j k ↦ ?_⟩⟩
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_02_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h20, h21, h22]

/-- Five basis cocycles of `H²_L(L^{3*}_{02})`: `Δ_{01}, Δ_{10}, Δ_{11}, Δ_{20}, Δ_{21}`. -/
def L3s_02_basisCocycles (i : Fin 5) : cocycles ℂ L3s_02.Alg ℂ :=
  ⟨![deltaCocycle L3s_02 0 1, deltaCocycle L3s_02 1 0, deltaCocycle L3s_02 1 1,
      deltaCocycle L3s_02 2 0, deltaCocycle L3s_02 2 1] i,
    by fin_cases i <;> rw [L3s_02_mem_cocycles_iff] <;> simp⟩
@[simp] theorem L3s_02_basisCocycles_coe (i : Fin 5) :
    (L3s_02_basisCocycles i : L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle L3s_02 0 1, deltaCocycle L3s_02 1 0, deltaCocycle L3s_02 1 1,
        deltaCocycle L3s_02 2 0, deltaCocycle L3s_02 2 1] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{02}`. -/
def L3s_02_coords : (L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun θ := let e := L3s_02.basisElem
    ![θ (e 0) (e 1), θ (e 1) (e 0), θ (e 1) (e 1) - θ (e 0) (e 0), θ (e 2) (e 0), θ (e 2) (e 1)]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring
@[simp] theorem L3s_02_coords_apply (θ : L3s_02.Alg →ₗ[ℂ] L3s_02.Alg →ₗ[ℂ] ℂ) :
    L3s_02_coords θ = ![θ (L3s_02.basisElem 0) (L3s_02.basisElem 1),
      θ (L3s_02.basisElem 1) (L3s_02.basisElem 0),
      θ (L3s_02.basisElem 1) (L3s_02.basisElem 1) - θ (L3s_02.basisElem 0) (L3s_02.basisElem 0),
      θ (L3s_02.basisElem 2) (L3s_02.basisElem 0),
      θ (L3s_02.basisElem 2) (L3s_02.basisElem 1)] := by rfl

private def L3s_02_novData : NovikovCohomData L3s_02 5 3 where
  g := L3s_02_basisCocycles; coords := L3s_02_coords
  hc := L3s_02_mem_nilpotentNovikovVariety; hr := by omega
  hvan θ hθ := by
    rcases Submodule.mem_span_singleton.mp (L3s_02_coboundaries_eq ▸ hθ) with ⟨a, rfl⟩
    ext i; fin_cases i <;> simp
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h02, h12, h22⟩ := L3s_02_mem_cocycles_iff.mp hθ
    refine L3s_02_coboundaries_eq ▸ Submodule.mem_span_singleton.mpr
      ⟨θ (L3s_02.basisElem 0) (L3s_02.basisElem 0), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_five, h02, h12, h22]
  hmem i := by fin_cases i <;> rw [L3s_02_mem_novikovCocycles_iff] <;> simp
  hvanNov θ hθ i hi := by have h := L3s_02_mem_novikovCocycles_iff.mp hθ; fin_cases i <;> simp_all

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{02}) ≃ₗ[ℂ] (Fin 5 → ℂ)`. -/
noncomputable def L3s_02_cohomEquiv : SecondCohomology ℂ L3s_02.Alg ℂ ≃ₗ[ℂ] (Fin 5 → ℂ) :=
  L3s_02_novData.equiv
@[simp] theorem L3s_02_cohomEquiv_mk (θ : cocycles ℂ L3s_02.Alg ℂ) :
    L3s_02_cohomEquiv (cohomMk ℂ L3s_02.Alg ℂ θ) = L3s_02_coords θ.1 := L3s_02_novData.equiv_mk θ
@[simp] theorem L3s_02_cohomEquiv_symm_apply (α : Fin 5 → ℂ) : L3s_02_cohomEquiv.symm α =
    ∑ i : Fin 5, α i • cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles i) :=
  L3s_02_novData.equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{02})`. -/
theorem L3s_02_cohomMk_eq_sum (θ : cocycles ℂ L3s_02.Alg ℂ) : cohomMk ℂ L3s_02.Alg ℂ θ =
    ∑ i : Fin 5, L3s_02_coords θ.1 i • cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles i) :=
  L3s_02_novData.cohomMk_eq_sum θ
/-- Linear independence of the five basis classes of `H²_L(L^{3*}_{02})`. -/
theorem L3s_02_basisClasses_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 5 ↦ cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles i)) :=
  L3s_02_novData.linearIndependent
/-- Spanning of `H²_L(L^{3*}_{02})` by the five basis classes. -/
theorem L3s_02_basisClasses_span : Submodule.span ℂ
    (Set.range (fun i : Fin 5 ↦ cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles i))) = ⊤ :=
  L3s_02_novData.span_eq_top
/-- Exact description of `H²_N(L^{3*}_{02})` (`dim = 3`). -/
theorem L3s_02_novikovCohomologySubspace_eq : novikovCohomologySubspace ℂ L3s_02.Alg ℂ =
    Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ cohomMk ℂ L3s_02.Alg ℂ
      (L3s_02_basisCocycles ⟨i.1, by omega⟩))) := L3s_02_novData.novikovSubspace_eq
/-- Direct-sum decomposition `H²_L(L^{3*}_{02}) = H²_N(L^{3*}_{02}) ⊕ span {[Δ_{20}], [Δ_{21}]}`. -/
theorem L3s_02_secondCohomology_isCompl : IsCompl (novikovCohomologySubspace ℂ L3s_02.Alg ℂ)
    (Submodule.span ℂ {cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles 3),
      cohomMk ℂ L3s_02.Alg ℂ (L3s_02_basisCocycles 4)}) :=
  L3s_02_novData.isCompl_two rfl (by omega) (by omega)
/-- `dim H²_N(L^{3*}_{02}) = 3`. -/
theorem L3s_02_finrank_novikovCohomology :
    Module.finrank ℂ (novikovCohomologySubspace ℂ L3s_02.Alg ℂ) = 3 :=
  L3s_02_novData.finrank_novikov
/-- `dim H²_L(L^{3*}_{02}) = 5`. -/
theorem L3s_02_finrank_secondCohomology :
    Module.finrank ℂ (SecondCohomology ℂ L3s_02.Alg ℂ) = 5 := L3s_02_novData.finrank_second

end CaseL3s02

/-! ### 6. Section 1.4.1 Table: Case 3 (`L^{3*}_{03}`) -/

section CaseL3s03

/-- `Ann(L^{3*}_{03}) = span {e₃}`. -/
theorem L3s_03_annihilator :
    NonAssocAlgebra.annihilator ℂ L3s_03.Alg = Submodule.span ℂ {L3s_03.basisElem 2} :=
  annihilator_eq_span_last (fun i k ↦ by constructor <;> (fin_cases i <;> fin_cases k <;> simp))
    fun x hx ↦ ⟨by simpa [Fin.sum_univ_three] using ann_val_left hx 1 2,
      by simpa [Fin.sum_univ_three] using ann_val_left hx 0 2⟩
/-- `B²(L^{3*}_{03}, ℂ) = span {Δ_{01} - Δ_{10}}`. -/
theorem L3s_03_coboundaries_eq : coboundaries ℂ L3s_03.Alg ℂ =
    Submodule.span ℂ {deltaCocycle L3s_03 0 1 - deltaCocycle L3s_03 1 0} :=
  coboundaries_three_eq_span_singleton _ 2 (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    fun k hk a b ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all
/-- Cocycle membership on `L^{3*}_{03}`:
`θ(e₁, e₃) = -2 θ(e₃, e₁) ∧ θ(e₂, e₃) = -2 θ(e₃, e₂) ∧ θ(e₃, e₃) = 0`. -/
theorem L3s_03_mem_cocycles_iff {θ : L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ L3s_03.Alg ℂ ↔
      θ (L3s_03.basisElem 0) (L3s_03.basisElem 2) =
          -2 * θ (L3s_03.basisElem 2) (L3s_03.basisElem 0) ∧
        θ (L3s_03.basisElem 1) (L3s_03.basisElem 2) =
          -2 * θ (L3s_03.basisElem 2) (L3s_03.basisElem 1) ∧
        θ (L3s_03.basisElem 2) (L3s_03.basisElem 2) = 0 := by
  rw [mem_cocycles_iff_basis]; refine ⟨fun h ↦ ?_, fun ⟨h02, h12, h22⟩ i j k ↦ ?_⟩
  · have h0 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 0
    have h1 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 1
    have h2 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 2
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2 / 2⟩
  · simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_03_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h02, h12, h22] <;> ring
/-- Novikov cocycle membership on `L^{3*}_{03}`:
`θ(e₁, e₃) = θ(e₂, e₃) = θ(e₃, e₁) = θ(e₃, e₂) = θ(e₃, e₃) = 0`. -/
theorem L3s_03_mem_novikovCocycles_iff {θ : L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ L3s_03.Alg ℂ ↔
      θ (L3s_03.basisElem 0) (L3s_03.basisElem 2) = 0 ∧
        θ (L3s_03.basisElem 1) (L3s_03.basisElem 2) = 0 ∧
        θ (L3s_03.basisElem 2) (L3s_03.basisElem 0) = 0 ∧
        θ (L3s_03.basisElem 2) (L3s_03.basisElem 1) = 0 ∧
        θ (L3s_03.basisElem 2) (L3s_03.basisElem 2) = 0 := by
  rw [mem_novikovCocycles_iff_basis, L3s_03_mem_cocycles_iff]
  refine ⟨fun ⟨hc, hr⟩ ↦ ?_, fun ⟨h02, h12, h20, h21, h22⟩ ↦ ?_⟩
  · have h20' : θ (L3s_03.basisElem 2) (L3s_03.basisElem 0) = 0 := by
      simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 1 0
    have h21' : θ (L3s_03.basisElem 2) (L3s_03.basisElem 1) = 0 := by
      simpa [AlgStruct.basisElem_mul_basisElem] using hr 1 0 1
    exact ⟨by simp [hc.1, h20'], by simp [hc.2.1, h21'], h20', h21', hc.2.2⟩
  · refine ⟨⟨by simp [h02, h20], by simp [h12, h21], h22⟩, fun i j k ↦ ?_⟩
    simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_03_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h20, h21, h22]

/-- Five basis cocycles of `H²_L(L^{3*}_{03})`:
`Δ_{00}, Δ_{10}, Δ_{11}, Δ_{20} - 2 Δ_{02}, Δ_{21} - 2 Δ_{12}`. -/
def L3s_03_basisCocycles (i : Fin 5) : cocycles ℂ L3s_03.Alg ℂ :=
  ⟨![deltaCocycle L3s_03 0 0, deltaCocycle L3s_03 1 0, deltaCocycle L3s_03 1 1,
      deltaCocycle L3s_03 2 0 - 2 • deltaCocycle L3s_03 0 2,
      deltaCocycle L3s_03 2 1 - 2 • deltaCocycle L3s_03 1 2] i,
    by fin_cases i <;> rw [L3s_03_mem_cocycles_iff] <;> simp⟩
@[simp] theorem L3s_03_basisCocycles_coe (i : Fin 5) :
    (L3s_03_basisCocycles i : L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle L3s_03 0 0, deltaCocycle L3s_03 1 0, deltaCocycle L3s_03 1 1,
        deltaCocycle L3s_03 2 0 - 2 • deltaCocycle L3s_03 0 2,
        deltaCocycle L3s_03 2 1 - 2 • deltaCocycle L3s_03 1 2] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{03}`. -/
def L3s_03_coords : (L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun θ := let e := L3s_03.basisElem
    ![θ (e 0) (e 0), θ (e 0) (e 1) + θ (e 1) (e 0), θ (e 1) (e 1), θ (e 2) (e 0), θ (e 2) (e 1)]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp; ring
@[simp] theorem L3s_03_coords_apply (θ : L3s_03.Alg →ₗ[ℂ] L3s_03.Alg →ₗ[ℂ] ℂ) :
    L3s_03_coords θ = ![θ (L3s_03.basisElem 0) (L3s_03.basisElem 0),
      θ (L3s_03.basisElem 0) (L3s_03.basisElem 1) + θ (L3s_03.basisElem 1) (L3s_03.basisElem 0),
      θ (L3s_03.basisElem 1) (L3s_03.basisElem 1), θ (L3s_03.basisElem 2) (L3s_03.basisElem 0),
      θ (L3s_03.basisElem 2) (L3s_03.basisElem 1)] := by rfl

private def L3s_03_novData : NovikovCohomData L3s_03 5 3 where
  g := L3s_03_basisCocycles; coords := L3s_03_coords
  hc := L3s_03_mem_nilpotentNovikovVariety; hr := by omega
  hvan θ hθ := by
    rcases Submodule.mem_span_singleton.mp (L3s_03_coboundaries_eq ▸ hθ) with ⟨a, rfl⟩
    ext i; fin_cases i <;> simp
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h02, h12, h22⟩ := L3s_03_mem_cocycles_iff.mp hθ
    refine L3s_03_coboundaries_eq ▸ Submodule.mem_span_singleton.mpr
      ⟨θ (L3s_03.basisElem 0) (L3s_03.basisElem 1), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_five, h02, h12, h22] <;> ring
  hmem i := by fin_cases i <;> rw [L3s_03_mem_novikovCocycles_iff] <;> simp
  hvanNov θ hθ i hi := by have h := L3s_03_mem_novikovCocycles_iff.mp hθ; fin_cases i <;> simp_all

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{03}) ≃ₗ[ℂ] (Fin 5 → ℂ)`. -/
noncomputable def L3s_03_cohomEquiv : SecondCohomology ℂ L3s_03.Alg ℂ ≃ₗ[ℂ] (Fin 5 → ℂ) :=
  L3s_03_novData.equiv
@[simp] theorem L3s_03_cohomEquiv_mk (θ : cocycles ℂ L3s_03.Alg ℂ) :
    L3s_03_cohomEquiv (cohomMk ℂ L3s_03.Alg ℂ θ) = L3s_03_coords θ.1 := L3s_03_novData.equiv_mk θ
@[simp] theorem L3s_03_cohomEquiv_symm_apply (α : Fin 5 → ℂ) : L3s_03_cohomEquiv.symm α =
    ∑ i : Fin 5, α i • cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles i) :=
  L3s_03_novData.equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{03})`. -/
theorem L3s_03_cohomMk_eq_sum (θ : cocycles ℂ L3s_03.Alg ℂ) : cohomMk ℂ L3s_03.Alg ℂ θ =
    ∑ i : Fin 5, L3s_03_coords θ.1 i • cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles i) :=
  L3s_03_novData.cohomMk_eq_sum θ
/-- Linear independence of the five basis classes of `H²_L(L^{3*}_{03})`. -/
theorem L3s_03_basisClasses_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 5 ↦ cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles i)) :=
  L3s_03_novData.linearIndependent
/-- Spanning of `H²_L(L^{3*}_{03})` by the five basis classes. -/
theorem L3s_03_basisClasses_span : Submodule.span ℂ
    (Set.range (fun i : Fin 5 ↦ cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles i))) = ⊤ :=
  L3s_03_novData.span_eq_top
/-- Exact description of `H²_N(L^{3*}_{03})` (`dim = 3`). -/
theorem L3s_03_novikovCohomologySubspace_eq : novikovCohomologySubspace ℂ L3s_03.Alg ℂ =
    Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ cohomMk ℂ L3s_03.Alg ℂ
      (L3s_03_basisCocycles ⟨i.1, by omega⟩))) := L3s_03_novData.novikovSubspace_eq
/-- Direct-sum decomposition
`H²_L(L^{3*}_{03}) = H²_N(L^{3*}_{03}) ⊕ span {[Δ_{20} - 2Δ_{02}], [Δ_{21} - 2Δ_{12}]}`. -/
theorem L3s_03_secondCohomology_isCompl : IsCompl (novikovCohomologySubspace ℂ L3s_03.Alg ℂ)
    (Submodule.span ℂ {cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles 3),
      cohomMk ℂ L3s_03.Alg ℂ (L3s_03_basisCocycles 4)}) :=
  L3s_03_novData.isCompl_two rfl (by omega) (by omega)
/-- `dim H²_N(L^{3*}_{03}) = 3`. -/
theorem L3s_03_finrank_novikovCohomology :
    Module.finrank ℂ (novikovCohomologySubspace ℂ L3s_03.Alg ℂ) = 3 :=
  L3s_03_novData.finrank_novikov
/-- `dim H²_L(L^{3*}_{03}) = 5`. -/
theorem L3s_03_finrank_secondCohomology :
    Module.finrank ℂ (SecondCohomology ℂ L3s_03.Alg ℂ) = 5 := L3s_03_novData.finrank_second

end CaseL3s03

/-! ### 7. Section 1.4.1 Table & Remark 1: Cases 4 & 5 (`L^{3*}_{04}(λ)`) -/

section CaseL3s04

/-- `Ann(L^{3*}_{04}(λ)) = span {e₃}` for every `λ : ℂ`. -/
theorem L3s_04_annihilator (lam : ℂ) :
    NonAssocAlgebra.annihilator ℂ (L3s_04 lam).Alg =
      Submodule.span ℂ {(L3s_04 lam).basisElem 2} :=
  annihilator_eq_span_last (fun i k ↦ by constructor <;> (fin_cases i <;> fin_cases k <;> simp))
    fun x hx ↦ by
      have h0 : x.val 1 = 0 := by simpa [Fin.sum_univ_three] using ann_val_left hx 1 2
      have h1 : x.val 0 + x.val 1 = 0 := by
        simpa [Fin.sum_univ_three] using ann_val_right hx 1 2
      exact ⟨by linear_combination h1 - h0, h0⟩
/-- `B²(L^{3*}_{04}(λ), ℂ) = span {Δ_{10} + Δ_{11} + λ Δ_{00}}`. -/
theorem L3s_04_coboundaries_eq (lam : ℂ) : coboundaries ℂ (L3s_04 lam).Alg ℂ =
    Submodule.span ℂ {deltaCocycle (L3s_04 lam) 1 0 + deltaCocycle (L3s_04 lam) 1 1 +
      lam • deltaCocycle (L3s_04 lam) 0 0} :=
  coboundaries_three_eq_span_singleton _ 2 (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    fun k hk a b ↦ by fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all
/-- Cocycle membership on `L^{3*}_{04}(λ)`:
`θ(e₃, e₁) = -θ(e₁, e₃) + λ θ(e₂, e₃) ∧ θ(e₃, e₂) = -θ(e₁, e₃) ∧ θ(e₃, e₃) = 0`. -/
theorem L3s_04_mem_cocycles_iff (lam : ℂ)
    {θ : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ (L3s_04 lam).Alg ℂ ↔
      θ ((L3s_04 lam).basisElem 2) ((L3s_04 lam).basisElem 0) =
          -θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 2) +
            lam * θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 2) ∧
        θ ((L3s_04 lam).basisElem 2) ((L3s_04 lam).basisElem 1) =
          -θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 2) ∧
        θ ((L3s_04 lam).basisElem 2) ((L3s_04 lam).basisElem 2) = 0 := by
  rw [mem_cocycles_iff_basis]; refine ⟨fun h ↦ ?_, fun ⟨h20, h21, h22⟩ i j k ↦ ?_⟩
  · have h0 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 0
    have h1 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 1
    have h2 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 2
    exact ⟨by linear_combination -h0, h1.symm, h2.symm⟩
  · simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_04_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h20, h21, h22]
/-- Novikov cocycle membership on `L^{3*}_{04}(λ)`. -/
theorem L3s_04_mem_novikovCocycles_iff (lam : ℂ)
    {θ : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ (L3s_04 lam).Alg ℂ ↔
      θ ∈ cocycles ℂ (L3s_04 lam).Alg ℂ ∧
        lam * θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 2) = 0 ∧
        lam * θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 2) = 0 := by
  rw [mem_novikovCocycles_iff_basis]
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc, ?_, ?_⟩, fun ⟨hc, hl0, hl1⟩ ↦ ⟨hc, fun i j k ↦ ?_⟩⟩
  · simpa [AlgStruct.basisElem_mul_basisElem, ((L3s_04_mem_cocycles_iff lam).mp hc).2.1] using
      hr 0 0 1
  · have h := by simpa [AlgStruct.basisElem_mul_basisElem] using hr 1 0 1
    have ⟨h20, h21, _⟩ := (L3s_04_mem_cocycles_iff lam).mp hc
    rw [h20, h21] at h; linear_combination -h
  · have ⟨h20, h21, h22⟩ := (L3s_04_mem_cocycles_iff lam).mp hc
    rw [mul_eq_zero] at hl0 hl1
    simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_04_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h20, h21, h22, hl0, hl1]

/-- Five basis cocycles of `H²_L(L^{3*}_{04}(λ))`:
`Δ_{00}, Δ_{01}, Δ_{10}, Δ_{02} - Δ_{20} - Δ_{21}, Δ_{12} + λ Δ_{20}`. -/
def L3s_04_basisCocycles (lam : ℂ) (i : Fin 5) : cocycles ℂ (L3s_04 lam).Alg ℂ :=
  ⟨![deltaCocycle (L3s_04 lam) 0 0, deltaCocycle (L3s_04 lam) 0 1, deltaCocycle (L3s_04 lam) 1 0,
      deltaCocycle (L3s_04 lam) 0 2 - deltaCocycle (L3s_04 lam) 2 0 - deltaCocycle (L3s_04 lam) 2 1,
      deltaCocycle (L3s_04 lam) 1 2 + lam • deltaCocycle (L3s_04 lam) 2 0] i,
    by fin_cases i <;> rw [L3s_04_mem_cocycles_iff] <;> simp⟩
@[simp] theorem L3s_04_basisCocycles_coe (lam : ℂ) (i : Fin 5) :
    (L3s_04_basisCocycles lam i : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle (L3s_04 lam) 0 0, deltaCocycle (L3s_04 lam) 0 1, deltaCocycle (L3s_04 lam) 1 0,
        deltaCocycle (L3s_04 lam) 0 2 - deltaCocycle (L3s_04 lam) 2 0 -
          deltaCocycle (L3s_04 lam) 2 1,
        deltaCocycle (L3s_04 lam) 1 2 + lam • deltaCocycle (L3s_04 lam) 2 0] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{04}(λ)`. -/
def L3s_04_coords (lam : ℂ) :
    ((L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun θ := let e := (L3s_04 lam).basisElem
    ![θ (e 0) (e 0) - lam * θ (e 1) (e 1), θ (e 0) (e 1), θ (e 1) (e 0) - θ (e 1) (e 1),
      θ (e 0) (e 2), θ (e 1) (e 2)]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
@[simp] theorem L3s_04_coords_apply (lam : ℂ)
    (θ : (L3s_04 lam).Alg →ₗ[ℂ] (L3s_04 lam).Alg →ₗ[ℂ] ℂ) :
    L3s_04_coords lam θ = ![θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 0) -
        lam * θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 1),
      θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 1),
      θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 0) -
        θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 1),
      θ ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 2),
      θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 2)] := by rfl

private def L3s_04_cohData (lam : ℂ) : CohomData (L3s_04 lam) 5 where
  g := L3s_04_basisCocycles lam; coords := L3s_04_coords lam
  hvan θ hθ := by
    rcases Submodule.mem_span_singleton.mp (L3s_04_coboundaries_eq lam ▸ hθ) with ⟨a, rfl⟩
    ext i; fin_cases i <;> simp; ring
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h20, h21, h22⟩ := (L3s_04_mem_cocycles_iff lam).mp hθ
    refine L3s_04_coboundaries_eq lam ▸ Submodule.mem_span_singleton.mpr
      ⟨θ ((L3s_04 lam).basisElem 1) ((L3s_04 lam).basisElem 1), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_five, h20, h21, h22] <;> ring

private def L3s_04_novData {lam : ℂ} (hlam : lam ≠ 0) : NovikovCohomData (L3s_04 lam) 5 3 where
  toCohomData := L3s_04_cohData lam
  hc := L3s_04_mem_nilpotentNovikovVariety lam; hr := by omega
  hmem i := by
    rw [L3s_04_mem_novikovCocycles_iff]
    refine ⟨(L3s_04_basisCocycles lam _).2, ?_, ?_⟩ <;>
      · rw [mul_eq_zero]; right; fin_cases i <;> simp [L3s_04_cohData]
  hvanNov θ hθ i hi := by
    have ⟨_, hl0, hl1⟩ := (L3s_04_mem_novikovCocycles_iff lam).mp hθ
    rw [mul_eq_zero] at hl0 hl1
    have h02 := hl0.resolve_left hlam; have h12 := hl1.resolve_left hlam
    change L3s_04_coords lam θ i = 0; fin_cases i <;> simp_all

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{04}(λ)) ≃ₗ[ℂ] (Fin 5 → ℂ)` for all `λ : ℂ`. -/
noncomputable def L3s_04_cohomEquiv (lam : ℂ) :
    SecondCohomology ℂ (L3s_04 lam).Alg ℂ ≃ₗ[ℂ] (Fin 5 → ℂ) := (L3s_04_cohData lam).equiv
@[simp] theorem L3s_04_cohomEquiv_mk (lam : ℂ) (θ : cocycles ℂ (L3s_04 lam).Alg ℂ) :
    L3s_04_cohomEquiv lam (cohomMk ℂ (L3s_04 lam).Alg ℂ θ) = L3s_04_coords lam θ.1 :=
  (L3s_04_cohData lam).equiv_mk θ
@[simp] theorem L3s_04_cohomEquiv_symm_apply (lam : ℂ) (α : Fin 5 → ℂ) :
    (L3s_04_cohomEquiv lam).symm α =
      ∑ i : Fin 5, α i • cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam i) :=
  (L3s_04_cohData lam).equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{04}(λ))`. -/
theorem L3s_04_cohomMk_eq_sum (lam : ℂ) (θ : cocycles ℂ (L3s_04 lam).Alg ℂ) :
    cohomMk ℂ (L3s_04 lam).Alg ℂ θ = ∑ i : Fin 5, L3s_04_coords lam θ.1 i •
      cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam i) :=
  (L3s_04_cohData lam).cohomMk_eq_sum θ
/-- Linear independence of the five basis classes of `H²_L(L^{3*}_{04}(λ))`. -/
theorem L3s_04_basisClasses_linearIndependent (lam : ℂ) : LinearIndependent ℂ
    (fun i : Fin 5 ↦ cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam i)) :=
  (L3s_04_cohData lam).linearIndependent
/-- Spanning of `H²_L(L^{3*}_{04}(λ))` by the five basis classes. -/
theorem L3s_04_basisClasses_span (lam : ℂ) : Submodule.span ℂ (Set.range (fun i : Fin 5 ↦
    cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam i))) = ⊤ :=
  (L3s_04_cohData lam).span_eq_top
/-- `dim H²_L(L^{3*}_{04}(λ)) = 5` for every `λ : ℂ`. -/
theorem L3s_04_finrank_secondCohomology (lam : ℂ) :
    Module.finrank ℂ (SecondCohomology ℂ (L3s_04 lam).Alg ℂ) = 5 :=
  (L3s_04_cohData lam).finrank_second
/-- Exact description of `H²_N(L^{3*}_{04}(λ))` for `λ ≠ 0` (`dim = 3`). -/
theorem L3s_04_novikovCohomologySubspace_eq {lam : ℂ} (hlam : lam ≠ 0) :
    novikovCohomologySubspace ℂ (L3s_04 lam).Alg ℂ = Submodule.span ℂ (Set.range (fun i : Fin 3 ↦
      cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam ⟨i.1, by omega⟩))) :=
  (L3s_04_novData hlam).novikovSubspace_eq
/-- Direct-sum decomposition of `H²_L(L^{3*}_{04}(λ))` for `λ ≠ 0`. -/
theorem L3s_04_secondCohomology_isCompl {lam : ℂ} (hlam : lam ≠ 0) :
    IsCompl (novikovCohomologySubspace ℂ (L3s_04 lam).Alg ℂ)
      (Submodule.span ℂ {cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam 3),
        cohomMk ℂ (L3s_04 lam).Alg ℂ (L3s_04_basisCocycles lam 4)}) :=
  (L3s_04_novData hlam).isCompl_two rfl (by omega) (by omega)
/-- `dim H²_N(L^{3*}_{04}(λ)) = 3` for `λ ≠ 0`. -/
theorem L3s_04_finrank_novikovCohomology {lam : ℂ} (hlam : lam ≠ 0) :
    Module.finrank ℂ (novikovCohomologySubspace ℂ (L3s_04 lam).Alg ℂ) = 3 :=
  (L3s_04_novData hlam).finrank_novikov

/-- **Remark 1 (`Z²_N = Z²_L`)**: every cocycle on `L^{3*}_{04}(0)` is a Novikov cocycle. -/
theorem L3s_04_zero_novikovCocycles_eq (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCocycles ℂ (L3s_04 0).Alg V = cocycles ℂ (L3s_04 0).Alg V := by
  refine le_antisymm novikovCocycles_le_cocycles fun θ hθ ↦ ?_
  rw [mem_novikovCocycles_iff_basis]; refine ⟨hθ, fun i j k ↦ ?_⟩
  rw [mem_cocycles_iff_basis] at hθ; let e := (L3s_04 0).basisElem
  have h1 : θ (e 2) (e 0) = θ (e 2) (e 1) :=
    (by simpa [AlgStruct.basisElem_mul_basisElem] using hθ 0 1 0 :
      -θ (e 0) (e 2) = θ (e 2) (e 0)).symm.trans
      (by simpa [AlgStruct.basisElem_mul_basisElem] using hθ 0 1 1)
  have h2 : θ (e 2) (e 2) = 0 :=
    (by simpa [AlgStruct.basisElem_mul_basisElem] using hθ 0 1 2 : 0 = θ (e 2) (e 2)).symm
  dsimp only [e] at h1 h2
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_04_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h1, h2]
/-- **Remark 1 (`H²_N = H²_L`)**: `novikovCohomologySubspace ℂ (L3s_04 0).Alg V = ⊤`. -/
theorem L3s_04_zero_novikovCohomologySubspace_eq_top (V : Type*) [AddCommGroup V] [Module ℂ V] :
    novikovCohomologySubspace ℂ (L3s_04 0).Alg V = ⊤ :=
  novikovSubspace_eq_top_of_eq (L3s_04_zero_novikovCocycles_eq V)
/-- Exact description of `H²_N(L^{3*}_{04}(0))` (`dim = 5`, matching the table). -/
theorem L3s_04_zero_novikovCohomologySubspace_eq_span :
    novikovCohomologySubspace ℂ (L3s_04 0).Alg ℂ = Submodule.span ℂ (Set.range (fun i : Fin 5 ↦
      cohomMk ℂ (L3s_04 0).Alg ℂ (L3s_04_basisCocycles 0 i))) := by
  rw [L3s_04_zero_novikovCohomologySubspace_eq_top]; exact (L3s_04_basisClasses_span 0).symm
/-- `dim H²_N(L^{3*}_{04}(0)) = 5`. -/
theorem L3s_04_zero_finrank_novikovCohomology :
    Module.finrank ℂ (novikovCohomologySubspace ℂ (L3s_04 0).Alg ℂ) = 5 := by
  rw [L3s_04_zero_novikovCohomologySubspace_eq_top, finrank_top]
  exact L3s_04_finrank_secondCohomology 0
/-- **Remark 1 (`main.tex:491-495`)**: every central extension of `L^{3*}_{04}(0)` is Novikov. -/
theorem L3s_04_zero_centralExtension_isNovikovMul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : (L3s_04 0).Alg →ₗ[ℂ] (L3s_04 0).Alg →ₗ[ℂ] V}
    (hθ : θ ∈ cocycles ℂ (L3s_04 0).Alg V) : IsNovikovMul (CentralExtension θ) :=
  (isNovikovMul_centralExtension_iff hθ).mpr ((L3s_04_zero_novikovCocycles_eq V).symm ▸ hθ)
/-- **Remark 1 (`U_s = ∅`)**: `nonNovikovGoodGrassmannian ℂ (L3s_04 0).Alg s = ∅` for all `s`. -/
theorem L3s_04_zero_nonNovikovGoodGrassmannian_eq_empty (s : ℕ) :
    nonNovikovGoodGrassmannian ℂ (L3s_04 0).Alg s = ∅ :=
  nonNovikovGoodGrassmannian_eq_empty_of_eq L3s_04_zero_novikovCocycles_eq s

end CaseL3s04

/-! ### 8. Section 1.4.1 Table: Case 6 (`L^{3*}_{05}`) -/

section CaseL3s05

/-- `Ann(L^{3*}_{05}) = span {e₃}`. -/
theorem L3s_05_annihilator :
    NonAssocAlgebra.annihilator ℂ L3s_05.Alg = Submodule.span ℂ {L3s_05.basisElem 2} :=
  annihilator_eq_span_last (fun i k ↦ by constructor <;> (fin_cases i <;> fin_cases k <;> simp))
    fun x hx ↦ ⟨by simpa [Fin.sum_univ_three] using ann_val_left hx 0 1,
      by simpa [Fin.sum_univ_three] using ann_val_left hx 0 2⟩
/-- `B²(L^{3*}_{05}, ℂ) = span {Δ_{00}, Δ_{10}}`. -/
theorem L3s_05_coboundaries_eq : coboundaries ℂ L3s_05.Alg ℂ =
    Submodule.span ℂ {deltaCocycle L3s_05 0 0, deltaCocycle L3s_05 1 0} :=
  coboundaries_three_eq_span_pair _ _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
/-- Cocycle membership on `L^{3*}_{05}`:
`θ(e₂, e₂) = θ(e₁, e₃) + θ(e₃, e₁) ∧ θ(e₃, e₂) = 0 ∧ θ(e₃, e₃) = 0`. -/
theorem L3s_05_mem_cocycles_iff {θ : L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ L3s_05.Alg ℂ ↔
      θ (L3s_05.basisElem 1) (L3s_05.basisElem 1) =
          θ (L3s_05.basisElem 0) (L3s_05.basisElem 2) +
            θ (L3s_05.basisElem 2) (L3s_05.basisElem 0) ∧
        θ (L3s_05.basisElem 2) (L3s_05.basisElem 1) = 0 ∧
        θ (L3s_05.basisElem 2) (L3s_05.basisElem 2) = 0 := by
  rw [mem_cocycles_iff_basis]; refine ⟨fun h ↦ ?_, fun ⟨h11, h21, h22⟩ i j k ↦ ?_⟩
  · have h0 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 0
    have h1 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 1
    have h2 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 2
    exact ⟨by linear_combination h0, h1.symm, h2.symm⟩
  · simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_05_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11, h21, h22]
/-- Novikov cocycle membership on `L^{3*}_{05}`:
`θ(e₁, e₃) + θ(e₃, e₁) = 0 ∧ θ(e₂, e₂) = 0 ∧ θ(e₂, e₃) = 0 ∧ θ(e₃, e₂) = 0 ∧ θ(e₃, e₃) = 0`. -/
theorem L3s_05_mem_novikovCocycles_iff {θ : L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ L3s_05.Alg ℂ ↔
      θ (L3s_05.basisElem 0) (L3s_05.basisElem 2) +
          θ (L3s_05.basisElem 2) (L3s_05.basisElem 0) = 0 ∧
        θ (L3s_05.basisElem 1) (L3s_05.basisElem 1) = 0 ∧
        θ (L3s_05.basisElem 1) (L3s_05.basisElem 2) = 0 ∧
        θ (L3s_05.basisElem 2) (L3s_05.basisElem 1) = 0 ∧
        θ (L3s_05.basisElem 2) (L3s_05.basisElem 2) = 0 := by
  rw [mem_novikovCocycles_iff_basis, L3s_05_mem_cocycles_iff]
  refine ⟨fun ⟨⟨h11, h21, h22⟩, hr⟩ ↦ ?_, fun ⟨hsum, h11, h12, h21, h22⟩ ↦ ?_⟩
  · have h11' : θ (L3s_05.basisElem 1) (L3s_05.basisElem 1) = 0 := by
      simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 0 1
    have h12' : θ (L3s_05.basisElem 1) (L3s_05.basisElem 2) = 0 := by
      simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 0 2
    exact ⟨by linear_combination h11.symm + h11', h11', h12', h21, h22⟩
  · refine ⟨⟨by linear_combination h11 - hsum, h21, h22⟩, fun i j k ↦ ?_⟩
    simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_05_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11, h12, h21, h22]

/-- Four basis cocycles of `H²_L(L^{3*}_{05})`:
`Δ_{01}, Δ_{02} - Δ_{20}, Δ_{11} + Δ_{20}, Δ_{12}`. -/
def L3s_05_basisCocycles (i : Fin 4) : cocycles ℂ L3s_05.Alg ℂ :=
  ⟨![deltaCocycle L3s_05 0 1, deltaCocycle L3s_05 0 2 - deltaCocycle L3s_05 2 0,
      deltaCocycle L3s_05 1 1 + deltaCocycle L3s_05 2 0, deltaCocycle L3s_05 1 2] i,
    by fin_cases i <;> rw [L3s_05_mem_cocycles_iff] <;> simp⟩
@[simp] theorem L3s_05_basisCocycles_coe (i : Fin 4) :
    (L3s_05_basisCocycles i : L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle L3s_05 0 1, deltaCocycle L3s_05 0 2 - deltaCocycle L3s_05 2 0,
        deltaCocycle L3s_05 1 1 + deltaCocycle L3s_05 2 0, deltaCocycle L3s_05 1 2] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{05}`. -/
def L3s_05_coords : (L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun θ := let e := L3s_05.basisElem
    ![θ (e 0) (e 1), θ (e 0) (e 2), θ (e 1) (e 1), θ (e 1) (e 2)]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
@[simp] theorem L3s_05_coords_apply (θ : L3s_05.Alg →ₗ[ℂ] L3s_05.Alg →ₗ[ℂ] ℂ) :
    L3s_05_coords θ = ![θ (L3s_05.basisElem 0) (L3s_05.basisElem 1),
      θ (L3s_05.basisElem 0) (L3s_05.basisElem 2), θ (L3s_05.basisElem 1) (L3s_05.basisElem 1),
      θ (L3s_05.basisElem 1) (L3s_05.basisElem 2)] := by rfl

private def L3s_05_novData : NovikovCohomData L3s_05 4 2 where
  g := L3s_05_basisCocycles; coords := L3s_05_coords
  hc := L3s_05_mem_nilpotentNovikovVariety; hr := by omega
  hvan θ hθ := by
    rcases Submodule.mem_span_pair.mp (L3s_05_coboundaries_eq ▸ hθ) with ⟨a, b, rfl⟩
    ext i; fin_cases i <;> simp
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h11, h21, h22⟩ := L3s_05_mem_cocycles_iff.mp hθ
    refine L3s_05_coboundaries_eq ▸ Submodule.mem_span_pair.mpr
      ⟨θ (L3s_05.basisElem 0) (L3s_05.basisElem 0),
        θ (L3s_05.basisElem 1) (L3s_05.basisElem 0), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, h11, h21, h22]
  hmem i := by fin_cases i <;> rw [L3s_05_mem_novikovCocycles_iff] <;> simp
  hvanNov θ hθ i hi := by have h := L3s_05_mem_novikovCocycles_iff.mp hθ; fin_cases i <;> simp_all

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{05}) ≃ₗ[ℂ] (Fin 4 → ℂ)`. -/
noncomputable def L3s_05_cohomEquiv : SecondCohomology ℂ L3s_05.Alg ℂ ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  L3s_05_novData.equiv
@[simp] theorem L3s_05_cohomEquiv_mk (θ : cocycles ℂ L3s_05.Alg ℂ) :
    L3s_05_cohomEquiv (cohomMk ℂ L3s_05.Alg ℂ θ) = L3s_05_coords θ.1 := L3s_05_novData.equiv_mk θ
@[simp] theorem L3s_05_cohomEquiv_symm_apply (α : Fin 4 → ℂ) : L3s_05_cohomEquiv.symm α =
    ∑ i : Fin 4, α i • cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles i) :=
  L3s_05_novData.equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{05})`. -/
theorem L3s_05_cohomMk_eq_sum (θ : cocycles ℂ L3s_05.Alg ℂ) : cohomMk ℂ L3s_05.Alg ℂ θ =
    ∑ i : Fin 4, L3s_05_coords θ.1 i • cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles i) :=
  L3s_05_novData.cohomMk_eq_sum θ
/-- Linear independence of the four basis classes of `H²_L(L^{3*}_{05})`. -/
theorem L3s_05_basisClasses_linearIndependent :
    LinearIndependent ℂ (fun i : Fin 4 ↦ cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles i)) :=
  L3s_05_novData.linearIndependent
/-- Spanning of `H²_L(L^{3*}_{05})` by the four basis classes. -/
theorem L3s_05_basisClasses_span : Submodule.span ℂ
    (Set.range (fun i : Fin 4 ↦ cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles i))) = ⊤ :=
  L3s_05_novData.span_eq_top
/-- Exact description of `H²_N(L^{3*}_{05})` (`dim = 2`). -/
theorem L3s_05_novikovCohomologySubspace_eq : novikovCohomologySubspace ℂ L3s_05.Alg ℂ =
    Submodule.span ℂ (Set.range (fun i : Fin 2 ↦ cohomMk ℂ L3s_05.Alg ℂ
      (L3s_05_basisCocycles ⟨i.1, by omega⟩))) := L3s_05_novData.novikovSubspace_eq
/-- Direct-sum decomposition
`H²_L(L^{3*}_{05}) = H²_N(L^{3*}_{05}) ⊕ span {[Δ_{11} + Δ_{20}], [Δ_{12}]}`. -/
theorem L3s_05_secondCohomology_isCompl : IsCompl (novikovCohomologySubspace ℂ L3s_05.Alg ℂ)
    (Submodule.span ℂ {cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles 2),
      cohomMk ℂ L3s_05.Alg ℂ (L3s_05_basisCocycles 3)}) :=
  L3s_05_novData.isCompl_two rfl (by omega) (by omega)
/-- `dim H²_N(L^{3*}_{05}) = 2`. -/
theorem L3s_05_finrank_novikovCohomology :
    Module.finrank ℂ (novikovCohomologySubspace ℂ L3s_05.Alg ℂ) = 2 :=
  L3s_05_novData.finrank_novikov
/-- `dim H²_L(L^{3*}_{05}) = 4`. -/
theorem L3s_05_finrank_secondCohomology :
    Module.finrank ℂ (SecondCohomology ℂ L3s_05.Alg ℂ) = 4 := L3s_05_novData.finrank_second

end CaseL3s05

/-! ### 9. Section 1.4.1 Table: Case 7 (`L^{3*}_{06}(λ)`) -/

section CaseL3s06

/-- `Ann(L^{3*}_{06}(λ)) = span {e₃}` for every `λ : ℂ`. -/
theorem L3s_06_annihilator (lam : ℂ) :
    NonAssocAlgebra.annihilator ℂ (L3s_06 lam).Alg =
      Submodule.span ℂ {(L3s_06 lam).basisElem 2} :=
  annihilator_eq_span_last (fun i k ↦ by constructor <;> (fin_cases i <;> fin_cases k <;> simp))
    fun x hx ↦ ⟨by simpa [Fin.sum_univ_three] using ann_val_left hx 0 1,
      by simpa [Fin.sum_univ_three] using ann_val_right hx 0 2⟩
/-- `B²(L^{3*}_{06}(λ), ℂ) = span {Δ_{00}, Δ_{01} + λ Δ_{10}}`. -/
theorem L3s_06_coboundaries_eq (lam : ℂ) :
    coboundaries ℂ (L3s_06 lam).Alg ℂ = Submodule.span ℂ
      {deltaCocycle (L3s_06 lam) 0 0,
        deltaCocycle (L3s_06 lam) 0 1 + lam • deltaCocycle (L3s_06 lam) 1 0} :=
  coboundaries_three_eq_span_pair _ _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
/-- Cocycle membership on `L^{3*}_{06}(λ)`:
`θ(e₂, e₂) = (λ - 1) θ(e₃, e₁) + λ θ(e₁, e₃) ∧ θ(e₂, e₃) = θ(e₃, e₂) = θ(e₃, e₃) = 0`. -/
theorem L3s_06_mem_cocycles_iff (lam : ℂ)
    {θ : (L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] ℂ} :
    θ ∈ cocycles ℂ (L3s_06 lam).Alg ℂ ↔
      θ ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 1) =
          (lam - 1) * θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0) +
            lam * θ ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 2) ∧
        θ ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 2) = 0 ∧
        θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 1) = 0 ∧
        θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 2) = 0 := by
  rw [mem_cocycles_iff_basis]; refine ⟨fun h ↦ ?_, fun ⟨h11, h12, h21, h22⟩ i j k ↦ ?_⟩
  · have h0 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 0
    have h2 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 2 0
    have h3 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 2 1
    have h1 := by simpa [AlgStruct.basisElem_mul_basisElem] using h 0 1 1
    rw [h2, mul_zero, zero_sub] at h1
    exact ⟨by linear_combination h0, neg_eq_zero.mp h1.symm, h2, h3⟩
  · simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_06_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h11, h12, h21, h22] <;> ring
/-- Novikov cocycle membership on `L^{3*}_{06}(λ)`: `θ ∈ Z²_L ∧ θ(e₂, e₂) = θ(e₃, e₁)`. -/
theorem L3s_06_mem_novikovCocycles_iff (lam : ℂ)
    {θ : (L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] ℂ} :
    θ ∈ novikovCocycles ℂ (L3s_06 lam).Alg ℂ ↔
      θ ∈ cocycles ℂ (L3s_06 lam).Alg ℂ ∧
        θ ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 1) =
          θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0) := by
  rw [mem_novikovCocycles_iff_basis]
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨hc, by simpa [AlgStruct.basisElem_mul_basisElem] using hr 0 0 1⟩,
    fun ⟨hc, heq⟩ ↦ ⟨hc, fun i j k ↦ ?_⟩⟩
  have ⟨_, h12, h21, h22⟩ := (L3s_06_mem_cocycles_iff lam).mp hc
  simp only [AlgStruct.basisElem_mul_basisElem, Fin.sum_univ_three, L3s_06_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [heq, h12, h21, h22]

/-- Three basis cocycles of `H²_L(L^{3*}_{06}(λ))`:
`Δ_{10}`, `(2 - λ) Δ_{02} + λ (Δ_{11} + Δ_{20})`, and `Δ_{11} + Δ_{02} - Δ_{20}`. -/
def L3s_06_basisCocycles (lam : ℂ) (i : Fin 3) : cocycles ℂ (L3s_06 lam).Alg ℂ :=
  ⟨![deltaCocycle (L3s_06 lam) 1 0,
      (2 - lam) • deltaCocycle (L3s_06 lam) 0 2 +
        lam • (deltaCocycle (L3s_06 lam) 1 1 + deltaCocycle (L3s_06 lam) 2 0),
      deltaCocycle (L3s_06 lam) 1 1 + deltaCocycle (L3s_06 lam) 0 2 -
        deltaCocycle (L3s_06 lam) 2 0] i,
    by fin_cases i <;> rw [L3s_06_mem_cocycles_iff] <;> simp; ring⟩
@[simp] theorem L3s_06_basisCocycles_coe (lam : ℂ) (i : Fin 3) :
    (L3s_06_basisCocycles lam i : (L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] ℂ) =
      ![deltaCocycle (L3s_06 lam) 1 0,
        (2 - lam) • deltaCocycle (L3s_06 lam) 0 2 +
          lam • (deltaCocycle (L3s_06 lam) 1 1 + deltaCocycle (L3s_06 lam) 2 0),
        deltaCocycle (L3s_06 lam) 1 1 + deltaCocycle (L3s_06 lam) 0 2 -
          deltaCocycle (L3s_06 lam) 2 0] i := by rfl
/-- Coordinate projection map on bilinear forms over `L^{3*}_{06}(λ)`. -/
noncomputable def L3s_06_coords (lam : ℂ) :
    ((L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun θ := let e := (L3s_06 lam).basisElem
    ![θ (e 1) (e 0) - lam * θ (e 0) (e 1), (θ (e 0) (e 2) + θ (e 2) (e 0)) / 2,
      (θ (e 1) (e 1) - θ (e 2) (e 0)) / 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
@[simp] theorem L3s_06_coords_apply (lam : ℂ)
    (θ : (L3s_06 lam).Alg →ₗ[ℂ] (L3s_06 lam).Alg →ₗ[ℂ] ℂ) :
    L3s_06_coords lam θ = ![θ ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 0) -
        lam * θ ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 1),
      (θ ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 2) +
        θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0)) / 2,
      (θ ((L3s_06 lam).basisElem 1) ((L3s_06 lam).basisElem 1) -
        θ ((L3s_06 lam).basisElem 2) ((L3s_06 lam).basisElem 0)) / 2] := by rfl

private noncomputable def L3s_06_novData (lam : ℂ) : NovikovCohomData (L3s_06 lam) 3 2 where
  g := L3s_06_basisCocycles lam; coords := L3s_06_coords lam
  hc := L3s_06_mem_nilpotentNovikovVariety lam; hr := by omega
  hvan θ hθ := by
    rcases Submodule.mem_span_pair.mp (L3s_06_coboundaries_eq lam ▸ hθ) with ⟨a, b, rfl⟩
    ext i; fin_cases i <;> simp; ring
  hdual i j := by fin_cases i <;> fin_cases j <;> simp
  hspan θ hθ := by
    obtain ⟨h11, h12, h21, h22⟩ := (L3s_06_mem_cocycles_iff lam).mp hθ
    refine L3s_06_coboundaries_eq lam ▸ Submodule.mem_span_pair.mpr
      ⟨θ ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 0),
        θ ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 1), eq_of_eval_basis fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, h11, h12, h21, h22] <;> ring
  hmem i := by
    fin_cases i <;> rw [L3s_06_mem_novikovCocycles_iff] <;>
      exact ⟨(L3s_06_basisCocycles lam _).2, by simp⟩
  hvanNov θ hθ i hi := by
    rw [show i = 2 from Fin.ext (by omega)]
    have ⟨_, heq⟩ := (L3s_06_mem_novikovCocycles_iff lam).mp hθ; simp [heq]

/-- Canonical `ℂ`-linear equivalence `H²_L(L^{3*}_{06}(λ)) ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
noncomputable def L3s_06_cohomEquiv (lam : ℂ) :
    SecondCohomology ℂ (L3s_06 lam).Alg ℂ ≃ₗ[ℂ] (Fin 3 → ℂ) := (L3s_06_novData lam).equiv
@[simp] theorem L3s_06_cohomEquiv_mk (lam : ℂ) (θ : cocycles ℂ (L3s_06 lam).Alg ℂ) :
    L3s_06_cohomEquiv lam (cohomMk ℂ (L3s_06 lam).Alg ℂ θ) = L3s_06_coords lam θ.1 :=
  (L3s_06_novData lam).equiv_mk θ
@[simp] theorem L3s_06_cohomEquiv_symm_apply (lam : ℂ) (α : Fin 3 → ℂ) :
    (L3s_06_cohomEquiv lam).symm α =
      ∑ i : Fin 3, α i • cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam i) :=
  (L3s_06_novData lam).equiv_symm_apply α
/-- Coordinate decomposition of cocycle classes in `H²_L(L^{3*}_{06}(λ))`. -/
theorem L3s_06_cohomMk_eq_sum (lam : ℂ) (θ : cocycles ℂ (L3s_06 lam).Alg ℂ) :
    cohomMk ℂ (L3s_06 lam).Alg ℂ θ = ∑ i : Fin 3, L3s_06_coords lam θ.1 i •
      cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam i) :=
  (L3s_06_novData lam).cohomMk_eq_sum θ
/-- Linear independence of the three basis classes of `H²_L(L^{3*}_{06}(λ))`. -/
theorem L3s_06_basisClasses_linearIndependent (lam : ℂ) : LinearIndependent ℂ
    (fun i : Fin 3 ↦ cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam i)) :=
  (L3s_06_novData lam).linearIndependent
/-- Spanning of `H²_L(L^{3*}_{06}(λ))` by the three basis classes. -/
theorem L3s_06_basisClasses_span (lam : ℂ) : Submodule.span ℂ (Set.range (fun i : Fin 3 ↦
    cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam i))) = ⊤ :=
  (L3s_06_novData lam).span_eq_top
/-- Exact description of `H²_N(L^{3*}_{06}(λ))` (`dim = 2`). -/
theorem L3s_06_novikovCohomologySubspace_eq (lam : ℂ) :
    novikovCohomologySubspace ℂ (L3s_06 lam).Alg ℂ = Submodule.span ℂ (Set.range (fun i : Fin 2 ↦
      cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam ⟨i.1, by omega⟩))) :=
  (L3s_06_novData lam).novikovSubspace_eq
/-- Direct-sum decomposition
`H²_L(L^{3*}_{06}(λ)) = H²_N(L^{3*}_{06}(λ)) ⊕ span {[Δ_{11} + Δ_{02} - Δ_{20}]}`. -/
theorem L3s_06_secondCohomology_isCompl (lam : ℂ) :
    IsCompl (novikovCohomologySubspace ℂ (L3s_06 lam).Alg ℂ)
      (Submodule.span ℂ {cohomMk ℂ (L3s_06 lam).Alg ℂ (L3s_06_basisCocycles lam 2)}) :=
  (L3s_06_novData lam).isCompl_one rfl (by omega)
/-- `dim H²_N(L^{3*}_{06}(λ)) = 2` for every `λ : ℂ`. -/
theorem L3s_06_finrank_novikovCohomology (lam : ℂ) :
    Module.finrank ℂ (novikovCohomologySubspace ℂ (L3s_06 lam).Alg ℂ) = 2 :=
  (L3s_06_novData lam).finrank_novikov
/-- `dim H²_L(L^{3*}_{06}(λ)) = 3` for every `λ : ℂ`. -/
theorem L3s_06_finrank_secondCohomology (lam : ℂ) :
    Module.finrank ℂ (SecondCohomology ℂ (L3s_06 lam).Alg ℂ) = 3 :=
  (L3s_06_novData lam).finrank_second

end CaseL3s06

end

end Papers.arxiv_2106_00336
