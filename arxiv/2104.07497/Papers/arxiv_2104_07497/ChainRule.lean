module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.Regularity

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Composition Chain Rule for `gH`-Subdifferentials

This module formalizes Theorem 3.7 (``, Section 3, lines 993--1021) of Debnath, Ghosh,
Mesiar, and Chauhan (`arXiv:2104.07497v1`) under standard Lean axioms:

* Matrix linear map `matrixLinearMap` and transpose interval-vector product `matrixTransposeMul`.
* Counterexamples to both inclusions of the naive coordinate-vector chain rule
  (`exists_image_subdiff_not_mem_comp_subdiff`, `exists_comp_subdiff_not_in_image_subdiff`).
* Repaired chain-rule theorems: operator-subgradient inclusion `ghSubdiffLin_comp_inclusion`,
  singleton-subgradient inclusion `matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`, and
  surjective real-valued composition equivalence `mem_ghSubdiffVec_comp_pure_iff_of_surjective`.

## Main declarations

* `Papers.arxiv_2104_07497.matrixLinearMap`, `Papers.arxiv_2104_07497.matrixTransposeMul`.
* `Papers.arxiv_2104_07497.exists_image_subdiff_not_mem_comp_subdiff`,
  `Papers.arxiv_2104_07497.exists_comp_subdiff_not_in_image_subdiff`.
* `Papers.arxiv_2104_07497.ghSubdiffLin_comp_inclusion`,
  `Papers.arxiv_2104_07497.matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`,
  `Papers.arxiv_2104_07497.mem_ghSubdiffVec_comp_pure_iff_of_surjective`.

## Source correspondence

* Theorem 3.7 (``): `matrixLinearMap`, `matrixTransposeMul`,
  `exists_image_subdiff_not_mem_comp_subdiff`, `exists_comp_subdiff_not_in_image_subdiff`,
  `ghSubdiffLin_comp_inclusion`, `matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`,
  `mem_ghSubdiffVec_comp_pure_iff_of_surjective`.

## Formalization Notes

* Theorem 3.7 (``): both inclusions of `∂(H ∘ A)(x₀) = A^T ⊙ ∂H(A x₀)` fail in
  general over `ghSubdiffVec` (`exists_image_subdiff_not_mem_comp_subdiff`,
  `exists_comp_subdiff_not_in_image_subdiff`); repaired over `ghSubdiffLin`
  (`ghSubdiffLin_comp_inclusion`), for singleton vector subgradients
  (`matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`), and under surjectivity on real-valued
  compositions (`mem_ghSubdiffVec_comp_pure_iff_of_surjective`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-- Linear map `ℝ^n → ℝ^m` associated with a real `m × n` matrix `A : Fin m → Fin n → ℝ`. -/
noncomputable def matrixLinearMap {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ ∑ i : Fin n, A j i * x i
      map_add' := fun x y ↦ by
        ext j; simp only [PiLp.add_apply, WithLp.equiv_symm_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ mul_add (A j i) (x i) (y i)
      map_smul' := fun c x ↦ by
        ext j; simp only [PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (A j i) c (x i) }
  L.toContinuousLinearMap

theorem matrixLinearMap_def {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    matrixLinearMap A =
      ({ toFun := fun x : EuclideanSpace ℝ (Fin n) ↦
            (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ ∑ i : Fin n, A j i * x i
         map_add' := fun x y ↦ by
           ext j; simp only [PiLp.add_apply, WithLp.equiv_symm_apply]
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ ↦ mul_add (A j i) (x i) (y i)
         map_smul' := fun c x ↦ by
           ext j; simp only [PiLp.smul_apply, WithLp.equiv_symm_apply, smul_eq_mul, Finset.mul_sum,
             RingHom.id_apply]
           exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm (A j i) c (x i) } :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).toContinuousLinearMap := rfl

@[simp]
theorem matrixLinearMap_apply {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    matrixLinearMap A x j = ∑ i : Fin n, A j i * x i := rfl

/-- Transpose matrix-interval vector product `A^T ⊙ G_m`: `i ↦ ∑ j, (A j i) • G_m j`. -/
def matrixTransposeMul {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (G : Fin m → NonemptyInterval ℝ) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ ∑ j : Fin m, A j i • G j

theorem matrixTransposeMul_def {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (G : Fin m → NonemptyInterval ℝ) :
    matrixTransposeMul A G = fun i ↦ ∑ j : Fin m, A j i • G j := rfl

@[simp]
theorem matrixTransposeMul_apply {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (G : Fin m → NonemptyInterval ℝ) (i : Fin n) :
    matrixTransposeMul A G i = ∑ j : Fin m, A j i • G j := rfl

/-- Counterexample showing the reverse chain-rule inclusion fails for vector `gH`-subgradients:
with `n = 2, m = 1`, `A(x) = (x₀ - x₁)`, and `H(y) = [0, |y₀|]`, `G = [0, 1]` belongs to
`ghSubdiffVec H univ (matrixLinearMap A 0)`, yet `matrixTransposeMul A G = ([0, 1], [-1, 0])` does
not belong to `ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) univ 0`. -/
theorem exists_image_subdiff_not_mem_comp_subdiff :
    ∃ (A : Fin 1 → Fin 2 → ℝ) (H : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (G : Fin 1 → NonemptyInterval ℝ),
      IsConvexIVF univ H ∧
      G ∈ ghSubdiffVec H univ (matrixLinearMap A 0) ∧
      matrixTransposeMul A G ∉ ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) univ 0 := by
  let A : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -1
  let H : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ :=
    fun z ↦ ⟨(0, |z 0|), abs_nonneg _⟩
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), zero_le_one⟩
  have hHconv : IsConvexIVF univ H := isConvexIVF_iff_endpoints.mpr
    ⟨convexOn_const 0 convex_univ, convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simp only [H, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  refine ⟨A, H, G, hHconv, ?_, fun hbad_mem ↦ ?_⟩
  · rw [mem_ghSubdiffVec_iff, isGHSubgradientVec_def, map_zero]
    refine ⟨mem_univ 0, fun z _ ↦ ?_⟩
    rw [sub_zero, intervalDot_def, Fin.sum_univ_one]
    have hH0 : H 0 = 0 := by ext <;> simp [H]
    rw [hH0, markovSub_zero, compLe_def]
    rcases le_total 0 (z 0) with hz | hz
    · rw [smul_of_nonneg hz]
      change z 0 * 0 ≤ 0 ∧ z 0 * 1 ≤ |z 0|
      exact ⟨by simp, by rw [abs_of_nonneg hz]; linarith⟩
    · rw [smul_of_nonpos hz]
      change z 0 * 1 ≤ 0 ∧ z 0 * 0 ≤ |z 0|
      exact ⟨by nlinarith, by simp [abs_nonneg]⟩
  · have hbad := ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hbad_mem)).2
    let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    have hy := hbad y (mem_univ y)
    have hAy : matrixLinearMap A y = 0 := by
      ext j; fin_cases j
      simp [matrixLinearMap_apply, A, y, Fin.sum_univ_two]
    rw [sub_zero, map_zero, hAy, markovSub_self, compLe_def] at hy
    have hdot_snd : (intervalDot y (matrixTransposeMul A G)).snd = 1 := by
      rw [snd_intervalDot, Fin.sum_univ_two]
      have hy0 : y 0 = 1 := rfl
      have hy1 : y 1 = 1 := rfl
      have h0 : matrixTransposeMul A G 0 = ⟨(0, 1), zero_le_one⟩ := by
        simp [matrixTransposeMul_apply, A, G, one_smul]
      have h1 : matrixTransposeMul A G 1 = ⟨(-1, 0), by norm_num⟩ := by
        simp only [matrixTransposeMul_apply, Fin.sum_univ_one, Fin.isValue, A, G]
        rw [ite_eq_right_iff.mpr (by decide), smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
        ext <;> norm_num
      rw [hy0, hy1, h0, h1]
      norm_num
    change (intervalDot y (matrixTransposeMul A G)).fst ≤ 0 ∧
      (intervalDot y (matrixTransposeMul A G)).snd ≤ 0 at hy
    linarith [hy.2]

/-- Counterexample showing the forward chain-rule inclusion fails for vector `gH`-subgradients:
with `n = 1, m = 2`, `A(x) = (x, 0)`, and `H(z₀, z₁) = [0, max (|z₀| + z₁) 0]`, `G = [0, 1]`
belongs to `ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) univ 0`, yet no
`Gm ∈ ghSubdiffVec H univ (matrixLinearMap A 0)` satisfies `matrixTransposeMul A Gm = G`. -/
theorem exists_comp_subdiff_not_in_image_subdiff :
    ∃ (A : Fin 2 → Fin 1 → ℝ) (H : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (G : Fin 1 → NonemptyInterval ℝ),
      IsConvexIVF univ H ∧
      G ∈ ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) univ 0 ∧
      ¬ ∃ Gm ∈ ghSubdiffVec H univ (matrixLinearMap A 0), matrixTransposeMul A Gm = G := by
  let A : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 1 else 0
  let H : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun z ↦ ⟨(0, max (|z 0| + z 1) 0), le_max_right _ _⟩
  let G : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), zero_le_one⟩
  have hHconv : IsConvexIVF univ H := isConvexIVF_iff_endpoints.mpr
    ⟨convexOn_const 0 convex_univ, convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simp only [H, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      have htri : |a * x 0 + b * y 0| + (a * x 1 + b * y 1) ≤
          a * (|x 0| + x 1) + b * (|y 0| + y 1) := by
        have h1 : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        linarith
      exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))⟩
  refine ⟨A, H, G, hHconv, ?_, ?_⟩
  · refine mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr
      ⟨mem_univ 0, fun y _ ↦ ?_⟩)
    have hH0 : H (matrixLinearMap A 0) = 0 := by ext <;> simp [H, map_zero]
    have hHA : H (matrixLinearMap A y) = ⟨(0, |y 0|), abs_nonneg _⟩ := by
      ext
      · simp [H]
      · simp [H, matrixLinearMap_apply, A]
    rw [sub_zero, hH0, markovSub_zero, hHA, intervalDot_def, Fin.sum_univ_one, compLe_def]
    rcases le_total 0 (y 0) with hy | hy
    · rw [smul_of_nonneg hy]
      change y 0 * 0 ≤ 0 ∧ y 0 * 1 ≤ |y 0|
      exact ⟨by simp, by rw [abs_of_nonneg hy]; linarith⟩
    · rw [smul_of_nonpos hy]
      change y 0 * 1 ≤ 0 ∧ y 0 * 0 ≤ |y 0|
      exact ⟨by nlinarith, by simp [abs_nonneg]⟩
  · rintro ⟨Gm, hGm_mem, hEq⟩
    have hGm_raw := ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hGm_mem)).2
    have hGm : ∀ z : EuclideanSpace ℝ (Fin 2), compLe (intervalDot z Gm) (markovSub (H z) (H 0)) :=
      fun z ↦ by simpa [map_zero, sub_zero] using hGm_raw z (mem_univ z)
    have hH0 : H 0 = 0 := by ext <;> simp [H]
    have hGm0 : Gm 0 = ⟨(0, 1), zero_le_one⟩ := by
      have h0 := congrFun hEq 0
      simpa [matrixTransposeMul_apply, Fin.sum_univ_two, A, G] using h0
    let z₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1]
    have hz₁ := hGm z₁
    have hHz₁ : H z₁ = 0 := by
      ext
      · simp [H]
      · change max (|(1 : ℝ)| + (-1)) 0 = 0; norm_num
    rw [hH0, hHz₁, markovSub_zero, intervalDot_def, Fin.sum_univ_two] at hz₁
    have hz₁_0 : z₁ 0 = 1 := rfl
    have hz₁_1 : z₁ 1 = -1 := rfl
    rw [hz₁_0, hz₁_1, one_smul, hGm0, smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
      compLe_def] at hz₁
    have hge1 : 1 ≤ (Gm 1).fst := by
      change 0 + (-1) * (Gm 1).snd ≤ 0 ∧ 1 + (-1) * (Gm 1).fst ≤ 0 at hz₁
      linarith [hz₁.2]
    let z₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    have hz₂ := hGm z₂
    have hHz₂ : H z₂ = ⟨(0, 1), zero_le_one⟩ := by
      ext
      · simp [H]
      · change max (|(0 : ℝ)| + 1) 0 = 1; norm_num
    rw [hH0, hHz₂, markovSub_zero, intervalDot_def, Fin.sum_univ_two] at hz₂
    have hz₂_0 : z₂ 0 = 0 := rfl
    have hz₂_1 : z₂ 1 = 1 := rfl
    rw [hz₂_0, hz₂_1, NonemptyInterval.zero_smul, one_smul, zero_add, compLe_def] at hz₂
    have hle0 : (Gm 1).fst ≤ 0 := by
      change (Gm 1).fst ≤ 0 ∧ (Gm 1).snd ≤ 1 at hz₂
      exact hz₂.1
    linarith

/-- Operator chain-rule inclusion for `ghSubdiffLin`: if `A : E₁ →L[ℝ] E₂` maps `X` into `Y`,
`x₀ ∈ X`, and `L ∈ ghSubdiffLin H Y (A x₀)`, then `(fun v ↦ L (A v))` belongs to
`ghSubdiffLin (fun y ↦ H (A y)) X x₀`. -/
theorem ghSubdiffLin_comp_inclusion {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] E₂) {X : Set E₁} {Y : Set E₂} {H : E₂ → NonemptyInterval ℝ}
    {x₀ : E₁} {L : E₂ → NonemptyInterval ℝ}
    (hXY : MapsTo A X Y) (hx₀ : x₀ ∈ X) (hL : L ∈ ghSubdiffLin H Y (A x₀)) :
    (fun v ↦ L (A v)) ∈ ghSubdiffLin (fun y ↦ H (A y)) X x₀ := by
  rcases (isGHSubgradientLin_def H Y (A x₀) L).mp (mem_ghSubdiffLin_iff.mp hL) with
    ⟨hLc, _, hdom⟩
  rcases (isGHContinuousLinearIVF_def L).mp hLc with ⟨hLlin, hLcont⟩
  rcases (isLinearIVF_def L).mp hLlin with ⟨hLsmul, hLadd⟩
  refine mem_ghSubdiffLin_iff.mpr ((isGHSubgradientLin_def _ _ _ _).mpr ⟨?_, hx₀, fun y hy ↦ ?_⟩)
  · exact (isGHContinuousLinearIVF_def _).mpr
      ⟨(isLinearIVF_def _).mpr ⟨fun v c ↦ by rw [map_smul, hLsmul],
        fun u v ↦ by rw [map_add]; exact hLadd (A u) (A v)⟩,
       hLcont.comp A.continuous⟩
  · simpa only [map_sub] using hdom (A y) (hXY hy)

private lemma sum_pure_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, NonemptyInterval.pure (f i)) = NonemptyInterval.pure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, NonemptyInterval.pure_add_pure]

/-- Vector chain-rule inclusion for singleton (`pure`) subgradients: if `matrixLinearMap A` maps
`X` into `Y`, `x₀ ∈ X`, `Gm : Fin m → NonemptyInterval ℝ` has equal endpoints in every coordinate,
and `Gm ∈ ghSubdiffVec H Y (matrixLinearMap A x₀)`, then `matrixTransposeMul A Gm` belongs to
`ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) X x₀`. -/
theorem matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure {m n : ℕ}
    {A : Fin m → Fin n → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin m))} {H : EuclideanSpace ℝ (Fin m) → NonemptyInterval ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Gm : Fin m → NonemptyInterval ℝ}
    (hXY : MapsTo (matrixLinearMap A) X Y) (hx₀ : x₀ ∈ X)
    (hGm_pure : ∀ j : Fin m, (Gm j).fst = (Gm j).snd)
    (hGm : Gm ∈ ghSubdiffVec H Y (matrixLinearMap A x₀)) :
    matrixTransposeMul A Gm ∈ ghSubdiffVec (fun y ↦ H (matrixLinearMap A y)) X x₀ := by
  have hGm_sub := ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hGm)).2
  refine mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr ⟨hx₀, fun y hy ↦ ?_⟩)
  have hGm_eq : ∀ j : Fin m, Gm j = NonemptyInterval.pure (Gm j).fst := fun j ↦
    NonemptyInterval.ext (Prod.ext rfl (hGm_pure j).symm)
  have hdot_eq : intervalDot (y - x₀) (matrixTransposeMul A Gm) =
      intervalDot (matrixLinearMap A y - matrixLinearMap A x₀) Gm := by
    have hcomp_mul : ∀ i : Fin n,
        matrixTransposeMul A Gm i =
          NonemptyInterval.pure (∑ j : Fin m, A j i * (Gm j).fst) := fun i ↦ by
      rw [matrixTransposeMul_apply]
      have hcongr : (∑ j : Fin m, A j i • Gm j) =
          ∑ j : Fin m, NonemptyInterval.pure (A j i * (Gm j).fst) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← NonemptyInterval.smul_pure, ← hGm_eq j]
      rw [hcongr]
      exact sum_pure_eq Finset.univ (fun j ↦ A j i * (Gm j).fst)
    have h1 : intervalDot (y - x₀) (matrixTransposeMul A Gm) =
        NonemptyInterval.pure
          (∑ i : Fin n, (y - x₀) i * ∑ j : Fin m, A j i * (Gm j).fst) := by
      rw [intervalDot_def]
      have hcongr : (∑ i : Fin n, (y - x₀) i • matrixTransposeMul A Gm i) =
          ∑ i : Fin n, NonemptyInterval.pure ((y - x₀) i * ∑ j : Fin m, A j i * (Gm j).fst) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← NonemptyInterval.smul_pure, ← hcomp_mul i]
      rw [hcongr]
      exact sum_pure_eq Finset.univ _
    have h2 : intervalDot (matrixLinearMap A y - matrixLinearMap A x₀) Gm =
        NonemptyInterval.pure
          (∑ j : Fin m, (matrixLinearMap A y - matrixLinearMap A x₀) j * (Gm j).fst) := by
      rw [intervalDot_def]
      have hcongr : (∑ j : Fin m, (matrixLinearMap A y - matrixLinearMap A x₀) j • Gm j) =
          ∑ j : Fin m, NonemptyInterval.pure
            ((matrixLinearMap A y - matrixLinearMap A x₀) j * (Gm j).fst) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← NonemptyInterval.smul_pure, ← hGm_eq j]
      rw [hcongr]
      exact sum_pure_eq Finset.univ _
    rw [h1, h2]
    congr 1
    simp only [PiLp.sub_apply, matrixLinearMap_apply]
    have hswap : (∑ i : Fin n, (y i - x₀ i) * ∑ j : Fin m, A j i * (Gm j).fst) =
        ∑ i : Fin n, ∑ j : Fin m, (y i - x₀ i) * (A j i * (Gm j).fst) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot_eq]
  exact hGm_sub (matrixLinearMap A y) (hXY hy)

/-- Surjective chain-rule equivalence for real-valued compositions `y ↦ pure (h (A y))`: when
`matrixLinearMap A` is surjective and `G` has singleton coordinates, `G` belongs to
`ghSubdiffVec (fun y ↦ pure (h (matrixLinearMap A y))) univ x₀` if and only if
`G = matrixTransposeMul A Gm` for a singleton-valued
`Gm ∈ ghSubdiffVec (fun z ↦ pure (h z)) univ (matrixLinearMap A x₀)`. -/
theorem mem_ghSubdiffVec_comp_pure_iff_of_surjective {m n : ℕ}
    {A : Fin m → Fin n → ℝ} (hsurj : Function.Surjective (matrixLinearMap A))
    {h : EuclideanSpace ℝ (Fin m) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {G : Fin n → NonemptyInterval ℝ} (hG_pure : ∀ i : Fin n, (G i).fst = (G i).snd) :
    G ∈ ghSubdiffVec (fun y ↦ pure (h (matrixLinearMap A y))) univ x₀ ↔
      ∃ Gm ∈ ghSubdiffVec (fun z ↦ pure (h z)) univ (matrixLinearMap A x₀),
        (∀ j : Fin m, (Gm j).fst = (Gm j).snd) ∧ matrixTransposeMul A Gm = G := by
  constructor
  · intro hG_mem
    have hG : ∀ y : EuclideanSpace ℝ (Fin n),
        compLe (intervalDot (y - x₀) G)
          (markovSub (pure (h (matrixLinearMap A y))) (pure (h (matrixLinearMap A x₀)))) :=
      fun y ↦ ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hG_mem)).2 y
        (mem_univ y)
    let g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i : Fin n, v i * (G i).fst
        map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    have hG_dot : ∀ v : EuclideanSpace ℝ (Fin n),
        intervalDot v G = NonemptyInterval.pure (g v) := fun v ↦ by
      have hGi : ∀ i, G i = NonemptyInterval.pure (G i).fst := fun i ↦
        NonemptyInterval.ext (Prod.ext rfl (hG_pure i).symm)
      rw [intervalDot_def]
      have hcongr : (∑ i : Fin n, v i • G i) =
          ∑ i : Fin n, NonemptyInterval.pure (v i * (G i).fst) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← NonemptyInterval.smul_pure, ← hGi i]
      rw [hcongr]
      exact sum_pure_eq Finset.univ (fun i ↦ v i * (G i).fst)
    have hker : ∀ v : EuclideanSpace ℝ (Fin n), matrixLinearMap A v = 0 → g v = 0 := by
      intro v hv
      have hpos := hG (x₀ + v)
      have hneg := hG (x₀ - v)
      have hv1 : matrixLinearMap A (x₀ + v) = matrixLinearMap A x₀ := by
        rw [map_add, hv, add_zero]
      have hv2 : matrixLinearMap A (x₀ - v) = matrixLinearMap A x₀ := by
        rw [map_sub, hv, sub_zero]
      rw [add_sub_cancel_left, hv1, markovSub_self, hG_dot v, compLe_def] at hpos
      rw [sub_sub_cancel_left, hv2, markovSub_self, hG_dot (-v), map_neg, compLe_def] at hneg
      have h1 : g v ≤ 0 := hpos.1
      have h2 : -g v ≤ 0 := hneg.1
      linarith
    let A0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      (matrixLinearMap A).toLinearMap
    obtain ⟨B, hB⟩ := A0.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
    let gm_lin : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := g.comp B
    let Gm : Fin m → NonemptyInterval ℝ :=
      fun j ↦ NonemptyInterval.pure (gm_lin (EuclideanSpace.single j 1))
    have hAB : ∀ w, matrixLinearMap A (B w) = w := fun w ↦
      congrFun (congrArg DFunLike.coe hB) w
    have hgm_basis : ∀ w : EuclideanSpace ℝ (Fin m),
        gm_lin w = ∑ j : Fin m, w j * gm_lin (EuclideanSpace.single j 1) := fun w ↦ by
      have hdecomp : w = ∑ j : Fin m, w j • EuclideanSpace.single j 1 := by
        ext j
        have hsum_eval : ∀ s : Finset (Fin m),
            (∑ k ∈ s, w k • EuclideanSpace.single k 1) j =
              ∑ k ∈ s, w k * (EuclideanSpace.single k (1 : ℝ)) j := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert k s hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, ih]
        rw [hsum_eval Finset.univ, Finset.sum_eq_single j
          (fun k _ hkj ↦ by simp [hkj.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, smul_eq_mul]
    refine ⟨Gm, mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr
      ⟨mem_univ _, fun z _ ↦ ?_⟩), fun _ ↦ rfl, ?_⟩
    · obtain ⟨y, hy⟩ := hsurj z
      have hker_pt : matrixLinearMap A (y - x₀ - B (matrixLinearMap A (y - x₀))) = 0 := by
        rw [map_sub, hAB, sub_self]
      have hg_eq : g (y - x₀) = gm_lin (z - matrixLinearMap A x₀) := by
        have h0 := hker _ hker_pt
        rw [map_sub] at h0
        have heq : g (y - x₀) = g (B (matrixLinearMap A (y - x₀))) := sub_eq_zero.mp h0
        rw [heq, map_sub (matrixLinearMap A) y x₀, hy]
        rfl
      have hGm_dot : intervalDot (z - matrixLinearMap A x₀) Gm =
          NonemptyInterval.pure (gm_lin (z - matrixLinearMap A x₀)) := by
        rw [hgm_basis (z - matrixLinearMap A x₀), intervalDot_def]
        have hcongr : (∑ j : Fin m, (z - matrixLinearMap A x₀) j • Gm j) =
            ∑ j : Fin m, NonemptyInterval.pure
              ((z - matrixLinearMap A x₀) j * gm_lin (EuclideanSpace.single j 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← NonemptyInterval.smul_pure]
        rw [hcongr]
        exact sum_pure_eq Finset.univ _
      rw [hGm_dot, ← hg_eq, ← hy, ← hG_dot (y - x₀)]
      exact hG y
    · have hcoord_eq : ∀ i : Fin n,
          ∑ j : Fin m, A j i * gm_lin (EuclideanSpace.single j 1) = (G i).fst := fun i ↦ by
        have hker_ei : matrixLinearMap A
            (EuclideanSpace.single i 1 -
              B (matrixLinearMap A (EuclideanSpace.single i 1))) = 0 := by
          rw [map_sub, hAB, sub_self]
        have hgei : g (EuclideanSpace.single i 1) =
            gm_lin (matrixLinearMap A (EuclideanSpace.single i 1)) := by
          have h0 := hker _ hker_ei
          rw [map_sub] at h0
          exact sub_eq_zero.mp h0
        rw [hgm_basis] at hgei
        have hAe : ∀ j : Fin m, (matrixLinearMap A (EuclideanSpace.single i 1)) j = A j i :=
          fun j ↦ by simp [matrixLinearMap_apply, PiLp.single_apply]
        simp_rw [hAe] at hgei
        have hval : g (EuclideanSpace.single i 1) = (G i).fst := by
          simp [g, PiLp.single_apply]
        rw [← hgei, hval]
      have hsum_pure : ∀ i : Fin n, matrixTransposeMul A Gm i =
          NonemptyInterval.pure (∑ j : Fin m, A j i * gm_lin (EuclideanSpace.single j 1)) :=
        fun i ↦ by
          rw [matrixTransposeMul_apply]
          have hcongr : (∑ j : Fin m, A j i • Gm j) =
              ∑ j : Fin m, NonemptyInterval.pure (A j i * gm_lin (EuclideanSpace.single j 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← NonemptyInterval.smul_pure]
          rw [hcongr]
          exact sum_pure_eq Finset.univ _
      ext i
      · rw [hsum_pure, hcoord_eq]; rfl
      · rw [hsum_pure, hcoord_eq, hG_pure i]; rfl
  · rintro ⟨Gm, hGm, hGm_pure, rfl⟩
    exact matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure (mapsTo_univ _ _) (mem_univ x₀)
      hGm_pure hGm


end Papers.arxiv_2104_07497
