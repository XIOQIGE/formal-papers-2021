module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.GradientFlowQR

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smoothness-to-Lipschitz and Block-Matrix Helpers for Appendix A Benchmarks

This module provides bounded-set Lipschitz regularity of gradients for twice continuously
differentiable objectives on finite-dimensional Euclidean spaces, together with reusable
block-matrix, smoothness, lower-boundedness, and coercivity helpers for the Appendix A
benchmark problems of Xin-long Luo, Jia-hui Lv, and Hang Xiao,
*"Explicit continuation methods with L-BFGS updating formulas for linearly constrained optimization
problems"* (`arXiv:2101.07055v1`).

## Main declarations

- **Bounded-set gradient Lipschitzness**:
  `Papers.arxiv_2101_07055.exists_lipschitz_gradient_of_contDiff_two_of_isBounded`.
- **Coordinate, matrix-vector, and coercivity helpers**: `toEuclideanLin_apply_coord`,
  `contDiff_coord`, `isBounded_of_forall_abs_le`, `abs_le_of_even_pow_le`,
  `abs_le_of_pow_even_le`.
- **Pair and triple block-matrix helpers**: `pairBlock_toEuclideanLin_apply`, `pairBlock_rank`,
  `tripleBlock_toEuclideanLin_apply`, `tripleBlock_rank`.
- **Separable even-sum smoothness, lower-boundedness, and sublevel boundedness**:
  `contDiff_pair_even_sum`, `bddBelow_pair_even_sum`, `isBounded_pair_even_sum`,
  `contDiff_triple_even_sum`, `bddBelow_triple_even_sum`, `isBounded_triple_even_sum`.

## Source correspondence

Anchored to `ptctrlbfgs.tex` (`arXiv:2101.07055v1`):

- Section 3 Assumption 3.1 (bounded-sublevel local Lipschitz gradient regularity):
  `exists_lipschitz_gradient_of_contDiff_two_of_isBounded`.
- Appendix A Examples 1--10 (lines 1195--1310): block-diagonal rank and separable even-power
  smoothness/coercivity helpers.
-/

@[expose] public section

open Matrix Set
open scoped NNReal

namespace Papers.arxiv_2101_07055

/-! ### Bounded-Set Gradient Lipschitzness for `C²` Objectives -/

section SmoothGradientLipschitz

/-- Any twice continuously differentiable objective `f : EuclideanSpace ℝ n → ℝ` has a Lipschitz
continuous gradient on every bounded subset `S : Set (EuclideanSpace ℝ n)`. -/
theorem exists_lipschitz_gradient_of_contDiff_two_of_isBounded {n : Type*} [Fintype n]
    {f : EuclideanSpace ℝ n → ℝ} {S : Set (EuclideanSpace ℝ n)}
    (hf : ContDiff ℝ 2 f) (hS : Bornology.IsBounded S) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x ∈ S, ∀ y ∈ S, ‖gradient f x - gradient f y‖ ≤ Lc * ‖x - y‖ := by
  obtain ⟨R, hSR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ n)
  let B : Set (EuclideanSpace ℝ n) := Metric.closedBall 0 R
  have hgrad : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) le_rfl
  have hcont : Continuous (fderiv ℝ (gradient f)) := hgrad.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ n) R).exists_bound_of_continuousOn
    hcont.continuousOn
  let Lc : ℝ := max M 0
  have hLc_nonneg : 0 ≤ Lc := le_max_right M 0
  set Lnn : ℝ≥0 := ⟨Lc, hLc_nonneg⟩
  have hdiff : ∀ x ∈ B, DifferentiableAt ℝ (gradient f) x :=
    fun x _ ↦ hgrad.differentiable one_ne_zero x
  have hbound : ∀ x ∈ B, ‖fderiv ℝ (gradient f) x‖₊ ≤ Lnn := fun x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM x hx).trans (le_max_left M 0)
  have hlip : LipschitzOnWith Lnn (gradient f) B :=
    (convex_closedBall (0 : EuclideanSpace ℝ n) R).lipschitzOnWith_of_nnNorm_fderiv_le hdiff hbound
  refine ⟨Lc, hLc_nonneg, fun x hx y hy ↦ ?_⟩
  have hd := hlip.dist_le_mul x (hSR hx) y (hSR hy)
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact hd

end SmoothGradientLipschitz

/-! ### Block-Matrix, Smoothness, and Coercivity Helpers -/

section BenchmarkHelpers

/-- Coordinate formula for `(M.toEuclideanLin x) i`. -/
lemma toEuclideanLin_apply_coord {p q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (x : EuclideanSpace ℝ q) (i : p) :
    (M.toEuclideanLin x) i = ∑ j : q, M i j * x j := by
  change (M *ᵥ x.ofLp) i = _
  rw [Matrix.mulVec, dotProduct]

/-- Coordinate projection `x ↦ x i` on `EuclideanSpace ℝ (Fin n)` is smooth (`C^∞`). -/
lemma contDiff_coord (n : ℕ) (i : Fin n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff

/-- Uniform coordinatewise absolute-value bound implies boundedness in `EuclideanSpace ℝ (Fin n)`.
-/
lemma isBounded_of_forall_abs_le {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (R : ℝ) (hR : ∀ x ∈ S, ∀ i : Fin n, |x i| ≤ R) :
    Bornology.IsBounded S := by
  let M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := (n : ℝ) * M)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcard : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : n ≤ n * n := Nat.le_mul_self n
    simpa only [sq, ← Nat.cast_mul, Nat.cast_le] using hnat
  have hsq : ‖x‖ ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hR x hx i).trans (le_max_left R 0)) 2
      _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const]
      _ ≤ (n : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
      _ = ((n : ℝ) * M) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Nat.cast_nonneg n) hM0)).mp hsq

/-- Even-power coercivity bound for a shifted coordinate `c * (t - a) ^ (2 * q) ≤ M`. -/
lemma abs_le_of_even_pow_le {c a t M : ℝ} {q : ℕ}
    (hc : 0 < c) (hq : 1 ≤ q) (hM : c * (t - a) ^ (2 * q) ≤ M) :
    |t| ≤ max (M / c) 1 + |a| := by
  let B : ℝ := max (M / c) 1
  have hB1 : 1 ≤ B := le_max_right (M / c) 1
  have hpow_le : (t - a) ^ (2 * q) ≤ B :=
    ((le_div_iff₀' hc).mpr hM).trans (le_max_left (M / c) 1)
  have habs_pow : |t - a| ^ (2 * q) = (t - a) ^ (2 * q) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hsub_le : |t - a| ≤ B := by
    rcases le_or_gt |t - a| 1 with hle1 | hgt1
    · exact hle1.trans hB1
    · calc |t - a| = |t - a| ^ 1 := (pow_one _).symm
        _ ≤ |t - a| ^ (2 * q) := pow_le_pow_right₀ hgt1.le (by omega)
        _ = (t - a) ^ (2 * q) := habs_pow
        _ ≤ B := hpow_le
  have htri : |t| ≤ |t - a| + |a| := by
    calc |t| = |(t - a) + a| := by ring_nf
      _ ≤ |t - a| + |a| := abs_add_le _ _
  linarith

/-- Even-power coercivity bound for `t ^ (2 * q) ≤ M`. -/
lemma abs_le_of_pow_even_le {t M : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hM : t ^ (2 * q) ≤ M) : |t| ≤ max M 1 := by
  have h := abs_le_of_even_pow_le (c := 1) (a := 0) (M := M) zero_lt_one hq (by simpa using hM)
  simpa using h

/-- Row-wise application formula for a `d × (2 * d)` pair-block matrix. -/
lemma pairBlock_toEuclideanLin_apply {d : ℕ} (A : Matrix (Fin d) (Fin (2 * d)) ℝ)
    (α β : ℝ)
    (hA : ∀ i j, A i j = if j.1 = 2 * i.1 then α else if j.1 = 2 * i.1 + 1 then β else 0)
    (x : EuclideanSpace ℝ (Fin (2 * d))) (i : Fin d) :
    (A.toEuclideanLin x) i = α * x ⟨2 * i.1, by omega⟩ + β * x ⟨2 * i.1 + 1, by omega⟩ := by
  rw [toEuclideanLin_apply_coord]
  let j₀ : Fin (2 * d) := ⟨2 * i.1, by omega⟩
  let j₁ : Fin (2 * d) := ⟨2 * i.1 + 1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁} : Finset (Fin (2 * d)))),
    Finset.sum_pair hj01]
  · simp [hA, j₀, j₁]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : j.1 ≠ 2 * i.1 := fun h ↦ hj.1 (Fin.ext h)
    have h1 : j.1 ≠ 2 * i.1 + 1 := fun h ↦ hj.2 (Fin.ext h)
    simp [hA i j, h0, h1]

/-- Full row rank for a `d × (2 * d)` pair-block matrix with nonzero first entry `α`. -/
lemma pairBlock_rank {d : ℕ} {A : Matrix (Fin d) (Fin (2 * d)) ℝ} (α β : ℝ)
    (hA : ∀ i j, A i j = if j.1 = 2 * i.1 then α else if j.1 = 2 * i.1 + 1 then β else 0)
    (hα : α ≠ 0) :
    A.rank = Fintype.card (Fin d) := by
  rw [rank_eq_card_iff_injective_transpose_mulVec]
  intro u v huv
  ext i
  let j₀ : Fin (2 * d) := ⟨2 * i.1, by omega⟩
  have hcol : ∀ w : Fin d → ℝ, (Aᵀ *ᵥ w) j₀ = α * w i := fun w ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i]
    · simp [Matrix.transpose_apply, hA, j₀]
    · intro r hri
      have h0 : j₀.1 ≠ 2 * r.1 := fun h ↦ hri (Fin.ext (by dsimp [j₀] at h; omega))
      have h1 : j₀.1 ≠ 2 * r.1 + 1 := by dsimp [j₀]; omega
      simp [Matrix.transpose_apply, hA, h0, h1]
  have heq := congrFun huv j₀
  rw [hcol u, hcol v] at heq
  exact mul_left_cancel₀ hα heq

/-- Row-wise application formula for an `m × n` triple-block matrix (`3 * m = n`). -/
lemma tripleBlock_toEuclideanLin_apply (m n : ℕ) (hmn : 3 * m = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (α β γ : ℝ)
    (hA : ∀ i j, A i j =
      if j.1 = 3 * i.1 then α else if j.1 = 3 * i.1 + 1 then β
      else if j.1 = 3 * i.1 + 2 then γ else 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (A.toEuclideanLin x) i =
      α * x ⟨3 * i.1, by omega⟩ + β * x ⟨3 * i.1 + 1, by omega⟩ +
        γ * x ⟨3 * i.1 + 2, by omega⟩ := by
  rw [toEuclideanLin_apply_coord]
  let j₀ : Fin n := ⟨3 * i.1, by omega⟩
  let j₁ : Fin n := ⟨3 * i.1 + 1, by omega⟩
  let j₂ : Fin n := ⟨3 * i.1 + 2, by omega⟩
  have hj0 : j₀ ∉ ({j₁, j₂} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega,
      fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₂] at hv; omega⟩
  have hj12 : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({j₀, j₁, j₂} : Finset (Fin n))),
    Finset.sum_insert hj0, Finset.sum_pair hj12]
  · simp only [hA, j₀, j₁, j₂, ↓reduceIte]
    have h01 : ¬ (3 * i.1 + 1 = 3 * i.1) := by omega
    have h02 : ¬ (3 * i.1 + 2 = 3 * i.1) := by omega
    have h12 : ¬ (3 * i.1 + 2 = 3 * i.1 + 1) := by omega
    simp only [h01, h02, h12, ↓reduceIte]; ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : j.1 ≠ 3 * i.1 := fun h ↦ hj.1 (Fin.ext h)
    have h1 : j.1 ≠ 3 * i.1 + 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have h2 : j.1 ≠ 3 * i.1 + 2 := fun h ↦ hj.2.2 (Fin.ext h)
    simp [hA i j, h0, h1, h2]

/-- Full row rank for an `m × n` triple-block matrix (`3 * m = n`) with nonzero first entry `α`.
-/
lemma tripleBlock_rank (m n : ℕ) (hmn : 3 * m = n)
    {A : Matrix (Fin m) (Fin n) ℝ} (α β γ : ℝ)
    (hA : ∀ i j, A i j =
      if j.1 = 3 * i.1 then α else if j.1 = 3 * i.1 + 1 then β
      else if j.1 = 3 * i.1 + 2 then γ else 0)
    (hα : α ≠ 0) :
    A.rank = Fintype.card (Fin m) := by
  rw [rank_eq_card_iff_injective_transpose_mulVec]
  intro u v huv
  ext i
  let j₀ : Fin n := ⟨3 * i.1, by omega⟩
  have hcol : ∀ w : Fin m → ℝ, (Aᵀ *ᵥ w) j₀ = α * w i := fun w ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i]
    · simp [Matrix.transpose_apply, hA, j₀]
    · intro r hri
      have h0 : j₀.1 ≠ 3 * r.1 := fun h ↦ hri (Fin.ext (by dsimp [j₀] at h; omega))
      have h1 : j₀.1 ≠ 3 * r.1 + 1 := by dsimp [j₀]; omega
      have h2 : j₀.1 ≠ 3 * r.1 + 2 := by dsimp [j₀]; omega
      simp [Matrix.transpose_apply, hA, h0, h1, h2]
  have heq := congrFun huv j₀
  rw [hcol u, hcol v] at heq
  exact mul_left_cancel₀ hα heq

/-- Smoothness (`C^∞`) of separable pair-block sums of even powers. -/
lemma contDiff_pair_even_sum (m n : ℕ) (hmn : 2 * m = n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (c₁ c₂ a₁ a₂ c₀ : ℝ) (q₁ q₂ : ℕ)
    (hf : ∀ x, f x =
      (∑ k : Fin m, (c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
        c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂))) - c₀) :
    ContDiff ℝ ⊤ f := by
  rw [funext hf]
  refine (ContDiff.sum fun k _ ↦ ?_).sub contDiff_const
  exact (contDiff_const.mul (((contDiff_coord n ⟨2 * k.1, by omega⟩).sub contDiff_const).pow _)).add
    (contDiff_const.mul (((contDiff_coord n ⟨2 * k.1 + 1, by omega⟩).sub contDiff_const).pow _))

/-- Global lower boundedness of separable pair-block sums of even powers with nonnegative weights.
-/
lemma bddBelow_pair_even_sum (m n : ℕ) (hmn : 2 * m = n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (c₁ c₂ a₁ a₂ c₀ : ℝ) (q₁ q₂ : ℕ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ x, f x =
      (∑ k : Fin m, (c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
        c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂))) - c₀) :
    BddBelow (Set.range f) := by
  refine ⟨-c₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [hf x]
  have hsum : 0 ≤ ∑ k : Fin m, (c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
      c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂)) :=
    Finset.sum_nonneg fun k _ ↦ by
      have hp1 : 0 ≤ (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₁
      have hp2 : 0 ≤ (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₂
      exact add_nonneg (mul_nonneg hc₁ hp1) (mul_nonneg hc₂ hp2)
  linarith

/-- Sublevel boundedness of separable pair-block sums of positive-degree even powers. -/
lemma isBounded_pair_even_sum (m n : ℕ) (hmn : 2 * m = n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (c₁ c₂ a₁ a₂ c₀ : ℝ) (q₁ q₂ : ℕ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hf : ∀ x, f x =
      (∑ k : Fin m, (c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
        c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂))) - c₀)
    (T : Set (EuclideanSpace ℝ (Fin n))) (C : ℝ) :
    Bornology.IsBounded {x | f x ≤ C ∧ x ∈ T} := by
  set M : ℝ := C + c₀
  let R₁ : ℝ := max (M / c₁) 1 + |a₁|
  let R₂ : ℝ := max (M / c₂) 1 + |a₂|
  refine isBounded_of_forall_abs_le (max R₁ R₂) fun x hx j ↦ ?_
  have hfC : ∑ k : Fin m, (c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
      c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂)) ≤ M := by
    have h1 := hx.1; rw [hf x] at h1; dsimp only [M]; linarith
  have hterm_nonneg : ∀ k : Fin m,
      0 ≤ c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) ∧
      0 ≤ c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂) := fun k ↦ by
    refine ⟨mul_nonneg hc₁.le ?_, mul_nonneg hc₂.le ?_⟩
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₁
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₂
  let k : Fin m := ⟨j.1 / 2, by omega⟩
  have hsingle : c₁ * (x ⟨2 * k.1, by omega⟩ - a₁) ^ (2 * q₁) +
      c₂ * (x ⟨2 * k.1 + 1, by omega⟩ - a₂) ^ (2 * q₂) ≤ M :=
    (Finset.single_le_sum
      (fun r _ ↦ add_nonneg (hterm_nonneg r).1 (hterm_nonneg r).2)
      (Finset.mem_univ k)).trans hfC
  by_cases hj : j.1 % 2 = 0
  · have hjk : j = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hjk]
    exact (abs_le_of_even_pow_le hc₁ hq₁
      (by linarith [(hterm_nonneg k).2])).trans (le_max_left R₁ R₂)
  · have hjk : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hjk]
    exact (abs_le_of_even_pow_le hc₂ hq₂
      (by linarith [(hterm_nonneg k).1])).trans (le_max_right R₁ R₂)

/-- Smoothness (`C^∞`) of separable triple-block sums of even powers. -/
lemma contDiff_triple_even_sum (d q₁ q₂ q₃ : ℕ)
    {f : EuclideanSpace ℝ (Fin (3 * d)) → ℝ}
    (hf : ∀ x, f x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) + x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) +
        x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃))) :
    ContDiff ℝ ⊤ f := by
  rw [funext hf]
  refine ContDiff.sum fun k _ ↦ ?_
  exact (((contDiff_coord (3 * d) ⟨3 * k.1, by omega⟩).pow _).add
    ((contDiff_coord (3 * d) ⟨3 * k.1 + 1, by omega⟩).pow _)).add
    ((contDiff_coord (3 * d) ⟨3 * k.1 + 2, by omega⟩).pow _)

/-- Global lower boundedness of separable triple-block sums of even powers. -/
lemma bddBelow_triple_even_sum (d q₁ q₂ q₃ : ℕ)
    {f : EuclideanSpace ℝ (Fin (3 * d)) → ℝ}
    (hf : ∀ x, f x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) + x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) +
        x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃))) :
    BddBelow (Set.range f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [hf x]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hp1 : 0 ≤ x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₁
  have hp2 : 0 ≤ x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₂
  have hp3 : 0 ≤ x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₃
  linarith

/-- Sublevel boundedness of separable triple-block sums of positive-degree even powers. -/
lemma isBounded_triple_even_sum (d q₁ q₂ q₃ : ℕ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃)
    {f : EuclideanSpace ℝ (Fin (3 * d)) → ℝ}
    (hf : ∀ x, f x = ∑ k : Fin d,
      (x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) + x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) +
        x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃)))
    (T : Set (EuclideanSpace ℝ (Fin (3 * d)))) (C : ℝ) :
    Bornology.IsBounded {x | f x ≤ C ∧ x ∈ T} := by
  refine isBounded_of_forall_abs_le (max C 1) fun x hx j ↦ ?_
  have hfC : ∑ k : Fin d, (x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) +
      x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) + x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃)) ≤ C := by
    have h1 := hx.1; rwa [hf x] at h1
  have hterm_nonneg : ∀ k : Fin d,
      0 ≤ x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) ∧
      0 ≤ x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) ∧
      0 ≤ x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃) := fun k ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₁
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₂
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q₃
  let k : Fin d := ⟨j.1 / 3, by omega⟩
  have hsingle : x ⟨3 * k.1, by omega⟩ ^ (2 * q₁) +
      x ⟨3 * k.1 + 1, by omega⟩ ^ (2 * q₂) + x ⟨3 * k.1 + 2, by omega⟩ ^ (2 * q₃) ≤ C :=
    (Finset.single_le_sum
      (fun r _ ↦ by
        obtain ⟨h1, h2, h3⟩ := hterm_nonneg r
        linarith)
      (Finset.mem_univ k)).trans hfC
  obtain ⟨hk1, hk2, hk3⟩ := hterm_nonneg k
  by_cases hj0 : j.1 % 3 = 0
  · have hjk : j = ⟨3 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    rw [hjk]
    exact abs_le_of_pow_even_le hq₁ (by linarith)
  · by_cases hj1 : j.1 % 3 = 1
    · have hjk : j = ⟨3 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hjk]
      exact abs_le_of_pow_even_le hq₂ (by linarith)
    · have hjk : j = ⟨3 * k.1 + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hjk]
      exact abs_le_of_pow_even_le hq₃ (by linarith)

end BenchmarkHelpers

end Papers.arxiv_2101_07055
