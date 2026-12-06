/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, "Bayesian Optimization over Hybrid Spaces",
arXiv:2106.04682 (v1), https://arxiv.org/abs/2106.04682. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Papers.arxiv_2106_04682.ContinuousDiffusion
public import Papers.arxiv_2106_04682.DiscreteDiffusion

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Additive Hybrid Diffusion Kernels and Newton–Girard Recurrence

Formalization of Section 4.3 (the unnumbered $p$-th order interaction formula and
`Eq. (4.9)–(4.11)`) and Appendix A.1 of *Bayesian Optimization over Hybrid Spaces*
(`arXiv:2106.04682v1`), combining `Papers.arxiv_2106_04682.DiscreteDiffusion` and
`Papers.arxiv_2106_04682.ContinuousDiffusion` under standard Lean axioms:

1. **Coordinate base kernels and unified hybrid base family (`Section 4.3`, lines 79–83)**:
   one-dimensional discrete diffusion kernel `Papers.arxiv_2106_04682.discreteCoordKernel`,
   one-dimensional continuous RBF kernel `Papers.arxiv_2106_04682.rbfCoordKernel`, and unified
   coordinate family `Papers.arxiv_2106_04682.baseKernel` on
   `(∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)`, together with joint continuity and positive
   semidefiniteness for arbitrary `β : Fin m → ℝ` and `σ : Fin n → ℝ`.
2. **Additive hybrid diffusion kernel and Newton–Girard identity
   (`files/technical_section.tex:80-92`, lines 81 and 85–90)**:
   `p`-th order elementary symmetric interaction kernels
   `Papers.arxiv_2106_04682.unweightedAdditiveKernel` and
   `Papers.arxiv_2106_04682.additiveOrderKernel`, power-sum kernel
   `Papers.arxiv_2106_04682.powerSumKernel`, the full additive hybrid kernel
   `Papers.arxiv_2106_04682.additiveHybridKernel`, and the polynomial-time Newton–Girard
   identities `Papers.arxiv_2106_04682.unweightedAdditiveKernel_newtonGirard` and
   `Papers.arxiv_2106_04682.additiveOrderKernel_newtonGirard` proved via
   `MvPolynomial.mul_esymm_eq_sum`.
3. **Appendix A.1 3D example and Eq. (4.11) recurrence erratum witness
   (`Appendix A.1`, lines 5–17)**:
   exact closed-form expansions for `m = 2, n = 1` (`p = 1, 2, 3`) in
   `Papers.arxiv_2106_04682.additiveHybridKernel_three_dim_example`, and strictly positive
   hyperparameter counterexamples `Papers.arxiv_2106_04682.weighted_newton_girard_erratum`
   showing that substituting weighted `𝒦_{p-j}` directly inside the Newton–Girard sum
   (`Eq. (4.11)` line 90) breaks both equality with `additiveOrderKernel` and positive
   semidefiniteness.

## Main declarations

* `Papers.arxiv_2106_04682.discreteCoordKernel`,
  `Papers.arxiv_2106_04682.discreteCoordKernel_posDef`
* `Papers.arxiv_2106_04682.rbfCoordKernel`,
  `Papers.arxiv_2106_04682.rbfCoordKernel_posSemidef`,
  `Papers.arxiv_2106_04682.rbfCoordKernel_isStrictlyPosDef`
* `Papers.arxiv_2106_04682.baseKernel`, `Papers.arxiv_2106_04682.baseKernel_def`,
  `Papers.arxiv_2106_04682.prod_baseKernel_eq`,
  `Papers.arxiv_2106_04682.prod_rbfCoordKernel_const_eq`,
  `Papers.arxiv_2106_04682.continuous_baseKernel`,
  `Papers.arxiv_2106_04682.baseKernel_posSemidef`
* `Papers.arxiv_2106_04682.unweightedAdditiveKernel`,
  `Papers.arxiv_2106_04682.powerSumKernel`,
  `Papers.arxiv_2106_04682.additiveOrderKernel`,
  `Papers.arxiv_2106_04682.additiveHybridKernel`
* `Papers.arxiv_2106_04682.unweightedAdditiveKernel_newtonGirard`,
  `Papers.arxiv_2106_04682.additiveOrderKernel_newtonGirard`
* `Papers.arxiv_2106_04682.continuous_additiveOrderKernel`,
  `Papers.arxiv_2106_04682.additiveOrderKernel_posSemidef`,
  `Papers.arxiv_2106_04682.continuous_additiveHybridKernel`,
  `Papers.arxiv_2106_04682.additiveHybridKernel_posSemidef`
* `Papers.arxiv_2106_04682.additiveHybridKernel_three_dim_example`,
  `Papers.arxiv_2106_04682.paperNaiveRecKernel`,
  `Papers.arxiv_2106_04682.weighted_newton_girard_erratum`

## Source correspondence

* `files/technical_section.tex` (`arXiv:2106.04682v1`):
  - Unnumbered $p$-th order interaction equation (lines 80–82):
    `Papers.arxiv_2106_04682.unweightedAdditiveKernel`,
    `Papers.arxiv_2106_04682.additiveOrderKernel`.
  - Eq. (4.9)–(4.10) lines 85–86:
    `Papers.arxiv_2106_04682.additiveHybridKernel`,
    `Papers.arxiv_2106_04682.continuous_additiveHybridKernel`,
    `Papers.arxiv_2106_04682.additiveHybridKernel_posSemidef`.
  - Eq. (4.11) line 90 (Newton–Girard recurrence):
    `Papers.arxiv_2106_04682.powerSumKernel`,
    `Papers.arxiv_2106_04682.unweightedAdditiveKernel_newtonGirard`,
    `Papers.arxiv_2106_04682.additiveOrderKernel_newtonGirard`.
* `files/appendix.tex` (`arXiv:2106.04682v1`):
  - Appendix A.1 lines 5–17 (3D running example):
    `Papers.arxiv_2106_04682.additiveHybridKernel_three_dim_example`.

## Formalization Notes

* Eq. (4.11) (`technical_section.tex` line 90) and Appendix A.1 (`appendix.tex` lines 13–15)
  place the weighted `p - j`-th additive kernel `𝒦_{p-j}` inside the Newton–Girard sum rather
  than the unweighted elementary symmetric polynomial `e_{p-j}`; witnessed for strictly positive
  weights `∀ p, 0 < θ p` by `Papers.arxiv_2106_04682.weighted_newton_girard_erratum`.
-/

public section

namespace Papers.arxiv_2106_04682

open Finset Matrix Real
open scoped BigOperators

/-! ### 1. Coordinate Base Kernels and Additive Hybrid Diffusion Kernel -/

section AdditiveHybridKernel

/-- One-dimensional discrete diffusion kernel on coordinate `i : Fin m` of a categorical product
`∀ i, α i`. -/
noncomputable def discreteCoordKernel {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (i : Fin m) (u v : α i) : ℝ :=
  if u = v then 1
  else
    (1 - Real.exp (-(Fintype.card (α i) : ℝ) * β i)) /
      (1 + ((Fintype.card (α i) : ℝ) - 1) * Real.exp (-(Fintype.card (α i) : ℝ) * β i))

/-- Definitional unfolding of `Papers.arxiv_2106_04682.discreteCoordKernel`. -/
theorem discreteCoordKernel_def {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (i : Fin m) (u v : α i) :
    discreteCoordKernel α β i u v =
      if u = v then 1
      else
        (1 - Real.exp (-(Fintype.card (α i) : ℝ) * β i)) /
          (1 + ((Fintype.card (α i) : ℝ) - 1) *
            Real.exp (-(Fintype.card (α i) : ℝ) * β i)) := by
  unfold discreteCoordKernel
  rfl

/-- `Papers.arxiv_2106_04682.discreteCoordKernel` coincides with the 1-dimensional
`Papers.arxiv_2106_04682.discreteDiffusionKernel`. -/
theorem discreteCoordKernel_eq_discreteDiffusionKernel_finOne {m : ℕ} (α : Fin m → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (i : Fin m) (u v : α i) :
    discreteCoordKernel α β i u v =
      discreteDiffusionKernel (α := fun _ : Fin 1 ↦ α i) (fun _ ↦ β i)
        (fun _ ↦ u) (fun _ ↦ v) := by
  rw [discreteCoordKernel_def, discreteDiffusionKernel_def, Fin.prod_univ_one]

/-- Product of `Papers.arxiv_2106_04682.discreteCoordKernel` over all discrete coordinates equals
`Papers.arxiv_2106_04682.discreteDiffusionKernel`. -/
theorem prod_discreteCoordKernel_eq {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (x y : ∀ i, α i) :
    (∏ i : Fin m, discreteCoordKernel α β i (x i) (y i)) = discreteDiffusionKernel β x y := by
  simp only [discreteCoordKernel_def, discreteDiffusionKernel_def]

/-- Strict positive definiteness of `Papers.arxiv_2106_04682.discreteCoordKernel` on each
coordinate `α i` for every `β : Fin m → ℝ`. -/
theorem discreteCoordKernel_posDef {m : ℕ} (α : Fin m → Type*) [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (β : Fin m → ℝ) (i : Fin m) :
    Matrix.PosDef (discreteCoordKernel α β i) := by
  have h1 : Matrix.PosDef
      (discreteDiffusionKernel (α := fun _ : Fin 1 ↦ α i) (fun _ ↦ β i)) :=
    discreteDiffusionKernel_posDef (fun _ ↦ β i)
  let f : α i → (Fin 1 → α i) := fun u _ ↦ u
  have hf : Function.Injective f := fun u v h ↦ congrFun h 0
  have hsub := h1.submatrix hf
  have heq : Matrix.submatrix (discreteDiffusionKernel (α := fun _ : Fin 1 ↦ α i) (fun _ ↦ β i))
      f f = discreteCoordKernel α β i := by
    ext u v
    exact (discreteCoordKernel_eq_discreteDiffusionKernel_finOne α β i u v).symm
  exact heq ▸ hsub

/-- One-dimensional continuous RBF kernel on coordinate `j : Fin n`. -/
noncomputable def rbfCoordKernel {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) (u v : ℝ) : ℝ :=
  (1 / (2 * Real.pi * (σ j) ^ 2)) * Real.exp (-(u - v) ^ 2 / (2 * (σ j) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2106_04682.rbfCoordKernel`. -/
theorem rbfCoordKernel_def {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) (u v : ℝ) :
    rbfCoordKernel σ j u v =
      (1 / (2 * Real.pi * (σ j) ^ 2)) * Real.exp (-(u - v) ^ 2 / (2 * (σ j) ^ 2)) := by
  unfold rbfCoordKernel
  rfl

/-- `Papers.arxiv_2106_04682.rbfCoordKernel` coincides with
`Papers.arxiv_2106_04682.rbfKernel` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem rbfCoordKernel_eq_rbfKernel_finOne {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) (u v : ℝ) :
    rbfCoordKernel σ j u v =
      rbfKernel (E := EuclideanSpace ℝ (Fin 1)) (σ j)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u) (WithLp.toLp 2 fun _ : Fin 1 ↦ v) := by
  rw [rbfCoordKernel_def, rbfKernel_def]
  have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ u) - (WithLp.toLp 2 fun _ : Fin 1 ↦ v)‖ ^ 2 =
      (u - v) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

/-- Joint continuity of `Papers.arxiv_2106_04682.rbfCoordKernel σ j` on `ℝ × ℝ`. -/
theorem continuous_rbfCoordKernel {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) :
    Continuous (Function.uncurry (rbfCoordKernel σ j)) :=
  continuous_const.mul
    (Real.continuous_exp.comp (((continuous_fst.sub continuous_snd).pow 2).neg.div_const _))

/-- Positive semidefiniteness of `Papers.arxiv_2106_04682.rbfCoordKernel σ j` on `ℝ`. -/
theorem rbfCoordKernel_posSemidef {n : ℕ} (σ : Fin n → ℝ) (j : Fin n) :
    Matrix.PosSemidef (rbfCoordKernel σ j) := by
  have hrbf := (rbfKernel_posSemidef (E := EuclideanSpace ℝ (Fin 1)) (σ j)).submatrix
    (fun u : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u)
  have heq : Matrix.submatrix (rbfKernel (E := EuclideanSpace ℝ (Fin 1)) (σ j))
      (fun u : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u)
      (fun u : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u) =
      rbfCoordKernel σ j := by
    ext u v
    exact (rbfCoordKernel_eq_rbfKernel_finOne σ j u v).symm
  exact heq ▸ hrbf

/-- Strict positive definiteness of `Papers.arxiv_2106_04682.rbfCoordKernel σ j` on `ℝ` whenever
`σ j ≠ 0`. -/
theorem rbfCoordKernel_isStrictlyPosDef {n : ℕ} {σ : Fin n → ℝ} (j : Fin n) (hσj : σ j ≠ 0) :
    Matrix.IsStrictlyPosDef (rbfCoordKernel σ j) := by
  have hinj : Function.Injective (fun u : ℝ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ u :
      EuclideanSpace ℝ (Fin 1))) := fun u v h ↦ by
    simpa using congrFun (congrArg WithLp.ofLp h) 0
  have hstrict := (rbfKernel_isStrictlyPosDef (D := 1) hσj).comp_injective hinj
  have heq : (fun u v : ℝ ↦ rbfKernel (E := EuclideanSpace ℝ (Fin 1)) (σ j)
      (WithLp.toLp 2 fun _ ↦ u) (WithLp.toLp 2 fun _ ↦ v)) = rbfCoordKernel σ j := by
    ext u v
    exact (rbfCoordKernel_eq_rbfKernel_finOne σ j u v).symm
  exact heq ▸ hstrict

/-- Unified base kernel `k_d` (`d : Fin (m + n)`) on the hybrid space
`(∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)`: discrete diffusion on the first `m` coordinates
and continuous RBF on the last `n` coordinates. -/
noncomputable def baseKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (d : Fin (m + n))
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Fin.addCases (fun i ↦ discreteCoordKernel α β i (x.1 i) (x'.1 i))
    (fun j ↦ rbfCoordKernel σ j (x.2 j) (x'.2 j)) d

/-- Definitional unfolding of `Papers.arxiv_2106_04682.baseKernel`. -/
theorem baseKernel_def {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (d : Fin (m + n))
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    baseKernel β σ d x x' =
      Fin.addCases (fun i ↦ discreteCoordKernel α β i (x.1 i) (x'.1 i))
        (fun j ↦ rbfCoordKernel σ j (x.2 j) (x'.2 j)) d := by
  unfold baseKernel
  rfl

/-- Left (discrete) index evaluation of `Papers.arxiv_2106_04682.baseKernel`. -/
@[simp]
theorem baseKernel_castAdd {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (i : Fin m)
    (x x' : (∀ k : Fin m, α k) × EuclideanSpace ℝ (Fin n)) :
    baseKernel β σ (Fin.castAdd n i) x x' = discreteCoordKernel α β i (x.1 i) (x'.1 i) :=
  Fin.addCases_left i

/-- Right (continuous) index evaluation of `Papers.arxiv_2106_04682.baseKernel`. -/
@[simp]
theorem baseKernel_natAdd {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (j : Fin n)
    (x x' : (∀ k : Fin m, α k) × EuclideanSpace ℝ (Fin n)) :
    baseKernel β σ (Fin.natAdd m j) x x' = rbfCoordKernel σ j (x.2 j) (x'.2 j) :=
  Fin.addCases_right j

/-- Full product of all `m + n` base kernels factorizes into the discrete diffusion kernel times
the product of the `n` 1-dimensional continuous RBF kernels. -/
theorem prod_baseKernel_eq {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    (∏ d : Fin (m + n), baseKernel β σ d x x') =
      discreteDiffusionKernel β x.1 x'.1 *
        ∏ j : Fin n, rbfCoordKernel σ j (x.2 j) (x'.2 j) := by
  rw [Fin.prod_univ_add]
  simp only [baseKernel_castAdd, baseKernel_natAdd, prod_discreteCoordKernel_eq]

/-- When all continuous coordinates share the same isotropic length scale `σ₀ ≠ 0`, the product
of the `n` coordinate RBF kernels equals `(2πσ₀²)^(1 - n)` times the isotropic `n`-dimensional
RBF kernel `Papers.arxiv_2106_04682.rbfKernel σ₀`. -/
theorem prod_rbfCoordKernel_const_eq {n : ℕ} {σ₀ : ℝ} (hσ : σ₀ ≠ 0)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    (∏ j : Fin n, rbfCoordKernel (fun _ ↦ σ₀) j (x j) (x' j)) =
      (2 * Real.pi * σ₀ ^ 2) ^ (1 - (n : ℝ)) * rbfKernel σ₀ x x' := by
  simp only [rbfCoordKernel_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hnorm : (∑ j : Fin n, -(x j - x' j) ^ 2 / (2 * σ₀ ^ 2)) =
      -‖x - x'‖ ^ 2 / (2 * σ₀ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ← Finset.sum_div, neg_div,
      Finset.sum_neg_distrib]
  have hbase : 0 < 2 * Real.pi * σ₀ ^ 2 := by positivity
  rw [hnorm, rbfKernel_def, one_div, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi * σ₀ ^ 2)⁻¹,
    Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le,
    ← Real.rpow_neg_one (2 * Real.pi * σ₀ ^ 2), ← Real.rpow_add hbase]
  congr 2
  ring

/-- Joint continuity of each coordinate base kernel `Papers.arxiv_2106_04682.baseKernel β σ d` on
the hybrid space. -/
theorem continuous_baseKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [TopologicalSpace (∀ i, α i)] [DiscreteTopology (∀ i, α i)]
    (β : Fin m → ℝ) (σ : Fin n → ℝ) (d : Fin (m + n)) :
    Continuous (Function.uncurry (baseKernel (α := α) β σ d)) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) d
  · have hfun : Function.uncurry (baseKernel (α := α) β σ (Fin.castAdd n i)) =
        (fun q : (∀ k, α k) × (∀ k, α k) ↦ discreteCoordKernel α β i (q.1 i) (q.2 i)) ∘
          fun p : ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ×
              ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ↦ (p.1.1, p.2.1) := by
      ext ⟨x, x'⟩; simp
    rw [hfun]
    have hcont1 : Continuous fun p : ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ×
        ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ↦ (p.1.1, p.2.1) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    exact continuous_of_discreteTopology.comp hcont1
  · have hfun : Function.uncurry (baseKernel (α := α) β σ (Fin.natAdd m j)) =
        Function.uncurry (rbfCoordKernel σ j) ∘
          fun p : ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ×
              ((∀ k, α k) × EuclideanSpace ℝ (Fin n)) ↦ (p.1.2 j, p.2.2 j) := by
      ext ⟨x, x'⟩; simp
    rw [hfun]
    refine (continuous_rbfCoordKernel σ j).comp ?_
    exact ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_fst)).prodMk
      ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd))

/-- Positive semidefiniteness of each coordinate base kernel
`Papers.arxiv_2106_04682.baseKernel β σ d` for arbitrary `β : Fin m → ℝ` and `σ : Fin n → ℝ`. -/
theorem baseKernel_posSemidef {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (β : Fin m → ℝ)
    (σ : Fin n → ℝ) (d : Fin (m + n)) :
    Matrix.PosSemidef (baseKernel (α := α) β σ d) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) d
  · have hpd := (discreteCoordKernel_posDef α β i).posSemidef.submatrix
      (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.1 i)
    have heq : Matrix.submatrix (discreteCoordKernel α β i)
        (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.1 i)
        (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.1 i) =
        baseKernel (α := α) β σ (Fin.castAdd n i) := by
      ext x x'
      exact (baseKernel_castAdd β σ i x x').symm
    exact heq ▸ hpd
  · have hpsd := (rbfCoordKernel_posSemidef σ j).submatrix
      (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.2 j)
    have heq : Matrix.submatrix (rbfCoordKernel σ j)
        (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.2 j)
        (fun x : (∀ k, α k) × EuclideanSpace ℝ (Fin n) ↦ x.2 j) =
        baseKernel (α := α) β σ (Fin.natAdd m j) := by
      ext x x'
      exact (baseKernel_natAdd β σ j x x').symm
    exact heq ▸ hpsd

/-- Unweighted `p`-th order elementary symmetric interaction kernel
`e_p(k_1, ..., k_{m+n}) = ∑_{|S| = p} ∏_{d ∈ S} k_d(x, x')`. -/
noncomputable def unweightedAdditiveKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (m + n))).powersetCard p, ∏ d ∈ S, baseKernel β σ d x x'

/-- Definitional unfolding of `Papers.arxiv_2106_04682.unweightedAdditiveKernel`. -/
theorem unweightedAdditiveKernel_def {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    unweightedAdditiveKernel β σ p x x' =
      ∑ S ∈ (Finset.univ : Finset (Fin (m + n))).powersetCard p,
        ∏ d ∈ S, baseKernel β σ d x x' := by
  unfold unweightedAdditiveKernel
  rfl

/-- `0`-th order unweighted interaction kernel equals the constant `1` kernel. -/
@[simp]
theorem unweightedAdditiveKernel_zero {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    unweightedAdditiveKernel (α := α) β σ 0 x x' = 1 := by
  simp [unweightedAdditiveKernel_def]

/-- `(m + n)`-th order unweighted interaction kernel equals the full product of all `m + n`
base kernels. -/
theorem unweightedAdditiveKernel_top {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    unweightedAdditiveKernel (α := α) β σ (m + n) x x' =
      ∏ d : Fin (m + n), baseKernel β σ d x x' := by
  have hps : (Finset.univ : Finset (Fin (m + n))).powersetCard (m + n) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by simp [hcard])
    · rintro rfl
      simp
  rw [unweightedAdditiveKernel_def, hps, Finset.sum_singleton]

/-- Power-sum kernel `S_j(x, x') = ∑_{d=1}^{m+n} (k_d(x, x'))^j` of the coordinate base kernels
(`Section 4.3`, line 92). -/
noncomputable def powerSumKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (j : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ d : Fin (m + n), (baseKernel β σ d x x') ^ j

/-- Definitional unfolding of `Papers.arxiv_2106_04682.powerSumKernel`. -/
theorem powerSumKernel_def {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (j : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    powerSumKernel β σ j x x' = ∑ d : Fin (m + n), (baseKernel β σ d x x') ^ j := by
  unfold powerSumKernel
  rfl

/-- Weighted `p`-th order additive hybrid kernel (`files/technical_section.tex:80-82`):
`𝒦_p(x, x') = θ_p^2 * ∑_{|S| = p} ∏_{d ∈ S} k_d(x, x')`. -/
noncomputable def additiveOrderKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (θ p) ^ 2 * unweightedAdditiveKernel β σ p x x'

/-- Factorization of `Papers.arxiv_2106_04682.additiveOrderKernel` into `(θ p)^2` times
`Papers.arxiv_2106_04682.unweightedAdditiveKernel`. -/
theorem additiveOrderKernel_eq_mul_unweighted {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    additiveOrderKernel θ β σ p x x' = (θ p) ^ 2 * unweightedAdditiveKernel β σ p x x' := by
  unfold additiveOrderKernel
  rfl

/-- Definitional unfolding of `Papers.arxiv_2106_04682.additiveOrderKernel`. -/
theorem additiveOrderKernel_def {m : ℕ} {n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    additiveOrderKernel θ β σ p x x' =
      (θ p) ^ 2 *
        ∑ S ∈ (Finset.univ : Finset (Fin (m + n))).powersetCard p,
          ∏ d ∈ S, baseKernel β σ d x x' := by
  rw [additiveOrderKernel_eq_mul_unweighted, unweightedAdditiveKernel_def]

/-- Additive hybrid diffusion kernel `𝒦_HYB` (`Eq. (4.9)–(4.10)`,
`files/technical_section.tex:85-86`): sum of all interaction orders `p = 1, ..., m + n`. -/
noncomputable def additiveHybridKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ p ∈ Finset.Icc 1 (m + n), additiveOrderKernel θ β σ p x x'

/-- Definitional unfolding of `Papers.arxiv_2106_04682.additiveHybridKernel`. -/
theorem additiveHybridKernel_def {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    additiveHybridKernel θ β σ x x' =
      ∑ p ∈ Finset.Icc 1 (m + n), additiveOrderKernel θ β σ p x x' := by
  unfold additiveHybridKernel
  rfl

private lemma aeval_esymm_eq_unweighted {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.aeval (fun d ↦ baseKernel (α := α) β σ d x x')
        (MvPolynomial.esymm (Fin (m + n)) ℝ p) =
      unweightedAdditiveKernel β σ p x x' := by
  rw [MvPolynomial.esymm, map_sum, unweightedAdditiveKernel_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  simp

private lemma aeval_psum_eq_powerSum {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) (j : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.aeval (fun d ↦ baseKernel (α := α) β σ d x x')
        (MvPolynomial.psum (Fin (m + n)) ℝ j) =
      powerSumKernel β σ j x x' := by
  rw [MvPolynomial.psum, map_sum, powerSumKernel_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

/-- **Newton–Girard identity for unweighted elementary symmetric kernels**:
`e_p = (1 / p) ∑_{j=1}^p (-1)^{j - 1} e_{p - j} S_j` for all `1 ≤ p`. -/
theorem unweightedAdditiveKernel_newtonGirard {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (σ : Fin n → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    unweightedAdditiveKernel (α := α) β σ p x x' =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (j - 1) * unweightedAdditiveKernel β σ (p - j) x x' *
          powerSumKernel β σ j x x' := by
  have hid := congrArg (MvPolynomial.aeval (fun d ↦ baseKernel (α := α) β σ d x x'))
    (MvPolynomial.mul_esymm_eq_sum (Fin (m + n)) ℝ p)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    aeval_esymm_eq_unweighted, aeval_psum_eq_powerSum] at hid
  have hsum : (-1 : ℝ) ^ (p + 1) *
      ∑ a ∈ (Finset.antidiagonal p).filter (fun a ↦ a.1 < p),
        (-1 : ℝ) ^ a.1 * unweightedAdditiveKernel β σ a.1 x x' * powerSumKernel β σ a.2 x x' =
      ∑ j ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (j - 1) * unweightedAdditiveKernel β σ (p - j) x x' *
          powerSumKernel β σ j x x' := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a.2) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha_mem, ha_lt⟩ := Finset.mem_filter.mp ha
      have hadd := Finset.mem_antidiagonal.mp ha_mem
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ h2
      have hadd₁ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₁).1
      have hadd₂ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₂).1
      exact Prod.ext (by omega) h2
    · intro j hj
      obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
      refine ⟨(p - j, j), Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩, rfl⟩
    · intro a ha
      obtain ⟨ha_mem, ha_lt⟩ := Finset.mem_filter.mp ha
      have hadd := Finset.mem_antidiagonal.mp ha_mem
      have h1 : a.1 = p - a.2 := by omega
      have hpow : (-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ a.1 = (-1 : ℝ) ^ (a.2 - 1) := by
        have hmod : (p + 1 + a.1) % 2 = (a.2 - 1) % 2 := by omega
        rw [← pow_add, neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]
      rw [h1]
      calc (-1 : ℝ) ^ (p + 1) *
            ((-1 : ℝ) ^ (p - a.2) * unweightedAdditiveKernel β σ (p - a.2) x x' *
              powerSumKernel β σ a.2 x x')
          = ((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ a.1) *
              unweightedAdditiveKernel β σ (p - a.2) x x' * powerSumKernel β σ a.2 x x' := by
            rw [h1]; ring
        _ = (-1 : ℝ) ^ (a.2 - 1) * unweightedAdditiveKernel β σ (p - a.2) x x' *
              powerSumKernel β σ a.2 x x' := by rw [hpow]
  rw [hsum] at hid
  have hp_pos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc unweightedAdditiveKernel β σ p x x'
      = (1 / (p : ℝ)) * ((p : ℝ) * unweightedAdditiveKernel β σ p x x') := by field_simp [hp_pos]
    _ = (1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ (j - 1) * unweightedAdditiveKernel β σ (p - j) x x' *
            powerSumKernel β σ j x x' := by rw [hid]

/-- **Repaired Newton–Girard recurrence for `Papers.arxiv_2106_04682.additiveOrderKernel`**
(`Eq. (4.11)`, line 90): `𝒦_p = θ_p² * (1 / p) ∑_{j=1}^p (-1)^{j-1} e_{p-j} S_j` for all
`1 ≤ p`. -/
theorem additiveOrderKernel_newtonGirard {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    additiveOrderKernel (α := α) θ β σ p x x' =
      (θ p) ^ 2 * ((1 / (p : ℝ)) * ∑ j ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (j - 1) * unweightedAdditiveKernel β σ (p - j) x x' *
          powerSumKernel β σ j x x') := by
  rw [additiveOrderKernel_eq_mul_unweighted, unweightedAdditiveKernel_newtonGirard β σ hp]

private lemma continuous_finset_prod {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x := by
      ext x; rw [Finset.prod_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma posSemidef_finset_sum {ι X : Type*} (s : Finset ι)
    {K : ι → X → X → ℝ} (hK : ∀ i ∈ s, Matrix.PosSemidef (K i)) :
    Matrix.PosSemidef (fun x y ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun x y : X ↦ ∑ i ∈ (∅ : Finset ι), K i x y) = (0 : Matrix X X ℝ) := by
      ext x y; simp
    rw [hzero]
    exact Matrix.PosSemidef.zero
  | @insert i s hi ih =>
    have heq : (fun x y : X ↦ ∑ j ∈ insert i s, K j x y) =
        (K i : Matrix X X ℝ) + (fun x y : X ↦ ∑ j ∈ s, K j x y) := by
      ext x y; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hK i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of every order `Papers.arxiv_2106_04682.additiveOrderKernel θ β σ p`. -/
theorem continuous_additiveOrderKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [TopologicalSpace (∀ i, α i)] [DiscreteTopology (∀ i, α i)]
    (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ) :
    Continuous (Function.uncurry (additiveOrderKernel (α := α) θ β σ p)) := by
  have hfun : Function.uncurry (additiveOrderKernel (α := α) θ β σ p) =
      fun q : ((∀ i, α i) × EuclideanSpace ℝ (Fin n)) ×
          ((∀ i, α i) × EuclideanSpace ℝ (Fin n)) ↦
        (θ p) ^ 2 * ∑ S ∈ (Finset.univ : Finset (Fin (m + n))).powersetCard p,
          ∏ d ∈ S, Function.uncurry (baseKernel (α := α) β σ d) q := by
    ext ⟨x, x'⟩; simp [additiveOrderKernel_def]
  rw [hfun]
  refine continuous_const.mul (continuous_finsetSum _ fun S _ ↦ ?_)
  exact continuous_finset_prod _ fun d _ ↦ continuous_baseKernel β σ d

/-- Positive semidefiniteness of every order `Papers.arxiv_2106_04682.additiveOrderKernel θ β σ p`
for arbitrary `θ : ℕ → ℝ`, `β : Fin m → ℝ`, and `σ : Fin n → ℝ`. -/
theorem additiveOrderKernel_posSemidef {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ)
    (σ : Fin n → ℝ) (p : ℕ) :
    Matrix.PosSemidef (additiveOrderKernel (α := α) θ β σ p) := by
  have hprod : ∀ S : Finset (Fin (m + n)),
      Matrix.PosSemidef fun x x' : (∀ i, α i) × EuclideanSpace ℝ (Fin n) ↦
        ∏ d ∈ S, baseKernel β σ d x x' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hone : (fun x x' : (∀ i, α i) × EuclideanSpace ℝ (Fin n) ↦
          ∏ d ∈ (∅ : Finset (Fin (m + n))), baseKernel β σ d x x') = fun _ _ ↦ (1 : ℝ) := by
        ext; simp
      rw [hone]
      exact TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by simp
    | @insert d S hd ih =>
      have hmul : (fun x x' : (∀ i, α i) × EuclideanSpace ℝ (Fin n) ↦
          ∏ e ∈ insert d S, baseKernel β σ e x x') =
          Matrix.hadamard (baseKernel β σ d)
            (fun x x' ↦ ∏ e ∈ S, baseKernel β σ e x x') := by
        ext x x'
        rw [Finset.prod_insert hd]
        rfl
      rw [hmul]
      exact (baseKernel_posSemidef β σ d).hadamard ih
  have hunw : Matrix.PosSemidef (unweightedAdditiveKernel (α := α) β σ p) :=
    posSemidef_finset_sum _ fun S _ ↦ hprod S
  exact hunw.smul (sq_nonneg (θ p))

/-- Joint continuity of `Papers.arxiv_2106_04682.additiveHybridKernel θ β σ`. -/
theorem continuous_additiveHybridKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [TopologicalSpace (∀ i, α i)] [DiscreteTopology (∀ i, α i)]
    (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) :
    Continuous (Function.uncurry (additiveHybridKernel (α := α) θ β σ)) := by
  have hfun : Function.uncurry (additiveHybridKernel (α := α) θ β σ) =
      fun q ↦ ∑ p ∈ Finset.Icc 1 (m + n),
        Function.uncurry (additiveOrderKernel (α := α) θ β σ p) q := by
    ext ⟨x, x'⟩; simp [additiveHybridKernel_def]
  rw [hfun]
  exact continuous_finsetSum _ fun p _ ↦ continuous_additiveOrderKernel θ β σ p

/-- Positive semidefiniteness of `Papers.arxiv_2106_04682.additiveHybridKernel θ β σ` for
arbitrary `θ : ℕ → ℝ`, `β : Fin m → ℝ`, and `σ : Fin n → ℝ`. -/
theorem additiveHybridKernel_posSemidef {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ)
    (σ : Fin n → ℝ) :
    Matrix.PosSemidef (additiveHybridKernel (α := α) θ β σ) :=
  posSemidef_finset_sum _ fun p _ ↦ additiveOrderKernel_posSemidef θ β σ p

end AdditiveHybridKernel

/-! ### 2. Appendix A.1 Running 3D Example and Eq. (4.11) Discrepancy Witness -/

section AppendixExampleAndErratum

/-- **Three-dimensional hybrid kernel expansion** (`Appendix A.1`, lines 5–17, `m = 2` discrete
coordinates and `n = 1` continuous coordinate): exact symbolic expansion of `𝒦_1`, `𝒦_2`,
`𝒦_3`, and `𝒦_HYB = 𝒦_1 + 𝒦_2 + 𝒦_3` in terms of the three coordinate base kernels
`k₁, k₂, k₃`, together with the corrected weighted Newton–Girard formulas. -/
theorem additiveHybridKernel_three_dim_example {α : Fin 2 → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin 2 → ℝ) (σ : Fin 1 → ℝ)
    (x x' : (∀ i : Fin 2, α i) × EuclideanSpace ℝ (Fin 1)) :
    let k₁ := baseKernel β σ 0 x x'
    let k₂ := baseKernel β σ 1 x x'
    let k₃ := baseKernel β σ 2 x x'
    let e₁ := unweightedAdditiveKernel β σ 1 x x'
    let e₂ := unweightedAdditiveKernel β σ 2 x x'
    let S₁ := powerSumKernel β σ 1 x x'
    let S₂ := powerSumKernel β σ 2 x x'
    let S₃ := powerSumKernel β σ 3 x x'
    additiveOrderKernel θ β σ 1 x x' = (θ 1) ^ 2 * (k₁ + k₂ + k₃) ∧
      additiveOrderKernel θ β σ 2 x x' = (θ 2) ^ 2 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃) ∧
      additiveOrderKernel θ β σ 3 x x' = (θ 3) ^ 2 * (k₁ * k₂ * k₃) ∧
      additiveOrderKernel θ β σ 1 x x' = (θ 1) ^ 2 * S₁ ∧
      additiveOrderKernel θ β σ 2 x x' = (θ 2) ^ 2 * ((1 / 2 : ℝ) * (e₁ * S₁ - S₂)) ∧
      additiveOrderKernel θ β σ 3 x x' = (θ 3) ^ 2 * ((1 / 3 : ℝ) * (e₂ * S₁ - e₁ * S₂ + S₃)) ∧
      additiveHybridKernel θ β σ x x' =
        additiveOrderKernel θ β σ 1 x x' + additiveOrderKernel θ β σ 2 x x' +
          additiveOrderKernel θ β σ 3 x x' := by
  intro k₁ k₂ k₃ e₁ e₂ S₁ S₂ S₃
  have hs1 : S₁ = k₁ + k₂ + k₃ := by
    simp [S₁, powerSumKernel_def, Fin.sum_univ_three, k₁, k₂, k₃]
  have hs2 : S₂ = k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2 := by
    simp [S₂, powerSumKernel_def, Fin.sum_univ_three, k₁, k₂, k₃]
  have hs3 : S₃ = k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3 := by
    simp [S₃, powerSumKernel_def, Fin.sum_univ_three, k₁, k₂, k₃]
  have he0 : unweightedAdditiveKernel β σ 0 x x' = 1 :=
    unweightedAdditiveKernel_zero β σ x x'
  have he1 : e₁ = k₁ + k₂ + k₃ := by
    have hng := unweightedAdditiveKernel_newtonGirard β σ (p := 1) (by decide) x x'
    simpa [e₁, S₁, Finset.Icc_self] using hng.trans (by simp [S₁, hs1])
  have he2 : e₂ = (1 / 2 : ℝ) * (e₁ * S₁ - S₂) := by
    have hng := unweightedAdditiveKernel_newtonGirard β σ (p := 2) (by decide) x x'
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_self, he0] at hng
    simpa [e₂, e₁, S₁, S₂, Nat.cast_ofNat] using hng.trans (by ring)
  have he2_poly : e₂ = k₁ * k₂ + k₁ * k₃ + k₂ * k₃ := by
    rw [he2, he1, hs1, hs2]
    ring
  have he3 : unweightedAdditiveKernel β σ 3 x x' = (1 / 3 : ℝ) * (e₂ * S₁ - e₁ * S₂ + S₃) := by
    have hng := unweightedAdditiveKernel_newtonGirard β σ (p := 3) (by decide) x x'
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Nat.sub_self, he0] at hng
    simpa [e₂, e₁, S₁, S₂, S₃, Nat.cast_ofNat] using hng.trans (by ring)
  have he3_poly : unweightedAdditiveKernel β σ 3 x x' = k₁ * k₂ * k₃ := by
    rw [he3, he2_poly, he1, hs1, hs2, hs3]
    ring
  have hhyb : additiveHybridKernel θ β σ x x' =
      additiveOrderKernel θ β σ 1 x x' + additiveOrderKernel θ β σ 2 x x' +
        additiveOrderKernel θ β σ 3 x x' := by
    rw [additiveHybridKernel_def]
    have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hhyb⟩
  · change (θ 1) ^ 2 * e₁ = _; rw [he1]
  · change (θ 2) ^ 2 * e₂ = _; rw [he2_poly]
  · change (θ 3) ^ 2 * unweightedAdditiveKernel β σ 3 x x' = _; rw [he3_poly]
  · change (θ 1) ^ 2 * e₁ = _; rw [he1, hs1]
  · change (θ 2) ^ 2 * e₂ = _; rw [he2]
  · change (θ 3) ^ 2 * unweightedAdditiveKernel β σ 3 x x' = _; rw [he3]

/-- Literal weighted Newton–Girard recursion (`Eq. (4.11)`, line 90, and `Appendix A.1`,
lines 13–15) placing `𝒦_{p-j}` inside the sum instead of the unweighted elementary symmetric
polynomial `e_{p-j}`. -/
noncomputable def paperNaiveRecKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) :
    ℕ → (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n) →
      (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _, _ => 1
  | p + 1, x, x' =>
    (θ (p + 1)) ^ 2 * ((1 / ((p + 1 : ℕ) : ℝ)) *
      ∑ j ∈ (Finset.Icc 1 (p + 1)).attach,
        (-1 : ℝ) ^ (j.1 - 1) * paperNaiveRecKernel θ β σ (p + 1 - j.1) x x' *
          powerSumKernel β σ j.1 x x')
termination_by p _ _ => p
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

/-- Unfolding lemma for `Papers.arxiv_2106_04682.paperNaiveRecKernel` at order `0`. -/
@[simp]
theorem paperNaiveRecKernel_zero {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    paperNaiveRecKernel θ β σ 0 x x' = 1 := by
  simp [paperNaiveRecKernel]

/-- Unfolding lemma for `Papers.arxiv_2106_04682.paperNaiveRecKernel` at successor order
`p + 1`. -/
theorem paperNaiveRecKernel_succ {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    paperNaiveRecKernel θ β σ (p + 1) x x' =
      (θ (p + 1)) ^ 2 * ((1 / ((p + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (p + 1),
          (-1 : ℝ) ^ (j - 1) * paperNaiveRecKernel θ β σ (p + 1 - j) x x' *
            powerSumKernel β σ j x x') := by
  rw [paperNaiveRecKernel, Finset.sum_attach (Finset.Icc 1 (p + 1)) fun j ↦
    (-1 : ℝ) ^ (j - 1) * paperNaiveRecKernel θ β σ (p + 1 - j) x x' *
      powerSumKernel β σ j x x']

/-- Definitional unfolding of `Papers.arxiv_2106_04682.paperNaiveRecKernel` for all `p : ℕ`. -/
theorem paperNaiveRecKernel_def {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (p : ℕ)
    (x x' : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n)) :
    paperNaiveRecKernel θ β σ p x x' =
      match p with
      | 0 => 1
      | q + 1 =>
        (θ (q + 1)) ^ 2 * ((1 / ((q + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (q + 1),
            (-1 : ℝ) ^ (j - 1) * paperNaiveRecKernel θ β σ (q + 1 - j) x x' *
              powerSumKernel β σ j x x') := by
  cases p with
  | zero => exact paperNaiveRecKernel_zero θ β σ x x'
  | succ q => exact paperNaiveRecKernel_succ θ β σ q x x'

/-- **Source discrepancy witness for weighted Newton–Girard recursion (`Eq. (4.11)`, line 90, and
`Appendix A.1`, lines 13–15)**:
On the 3D hybrid space `(Fin 2 → Bool) × EuclideanSpace ℝ (Fin 1)` with `β = 1`, `σ = (2π)^(-1/2)`
(so every diagonal base kernel `k₁ = k₂ = k₃ = 1`):
1. Taking strictly positive weights `θ₁ 1 = 2` and `θ₁ p = 1` (`p ≠ 1`), the literal weighted
   recurrence gives `33 / 2` for order `p = 2`, whereas `additiveOrderKernel` gives `3`.
2. Taking strictly positive weights `θ₂ 1 = 1 / 4` and `θ₂ p = 1` (`p ≠ 1`), the literal weighted
   recurrence gives negative diagonal value `-39 / 32 < 0`, violating positive semidefiniteness.
-/
theorem weighted_newton_girard_erratum :
    let X := (Fin 2 → Bool) × EuclideanSpace ℝ (Fin 1)
    let x₀ : X := (fun _ ↦ false, 0)
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt (2 * Real.pi)
    let θ₁ : ℕ → ℝ := fun p ↦ if p = 1 then 2 else 1
    let θ₂ : ℕ → ℝ := fun p ↦ if p = 1 then (1 / 4 : ℝ) else 1
    (∀ p, 0 < θ₁ p) ∧ (∀ p, 0 < θ₂ p) ∧
      paperNaiveRecKernel θ₁ β σ 2 x₀ x₀ = 33 / 2 ∧
      additiveOrderKernel θ₁ β σ 2 x₀ x₀ = 3 ∧
      paperNaiveRecKernel θ₁ β σ 2 x₀ x₀ ≠ additiveOrderKernel θ₁ β σ 2 x₀ x₀ ∧
      paperNaiveRecKernel θ₂ β σ 2 x₀ x₀ = -39 / 32 ∧
      ¬ Matrix.PosSemidef (paperNaiveRecKernel (α := fun _ ↦ Bool) θ₂ β σ 2) := by
  intro X x₀ β σ θ₁ θ₂
  have hθ₁_pos : ∀ p, 0 < θ₁ p := fun p ↦ by
    dsimp only [θ₁]; split_ifs <;> norm_num
  have hθ₂_pos : ∀ p, 0 < θ₂ p := fun p ↦ by
    dsimp only [θ₂]; split_ifs <;> norm_num
  have hbase_diag : ∀ d : Fin (2 + 1), baseKernel (α := fun _ ↦ Bool) β σ d x₀ x₀ = 1 := by
    intro d
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) d
    · simp [baseKernel_castAdd, discreteCoordKernel_def]
    · simp only [baseKernel_natAdd, rbfCoordKernel_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, σ]
      rw [_root_.one_div_pow, Real.sq_sqrt (by positivity), mul_one_div_cancel (by positivity)]
      norm_num
  have hs1 : powerSumKernel (α := fun _ ↦ Bool) β σ 1 x₀ x₀ = 3 := by
    simp [powerSumKernel_def, hbase_diag]
  have hs2 : powerSumKernel (α := fun _ ↦ Bool) β σ 2 x₀ x₀ = 3 := by
    simp [powerSumKernel_def, hbase_diag]
  have hnaive1 : ∀ θ : ℕ → ℝ,
      paperNaiveRecKernel (α := fun _ ↦ Bool) θ β σ 1 x₀ x₀ = (θ 1) ^ 2 * 3 := fun θ ↦ by
    rw [paperNaiveRecKernel_succ]
    simp [hs1]
  have hnaive2 : ∀ θ : ℕ → ℝ,
      paperNaiveRecKernel (α := fun _ ↦ Bool) θ β σ 2 x₀ x₀ =
        (θ 2) ^ 2 * ((1 / 2 : ℝ) * (((θ 1) ^ 2 * 3) * 3 - 3)) := fun θ ↦ by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    have h0 : paperNaiveRecKernel (α := fun _ ↦ Bool) θ β σ 0 x₀ x₀ = 1 :=
      paperNaiveRecKernel_zero (α := fun _ ↦ Bool) θ β σ x₀ x₀
    have hsub1 : (2 : ℕ) - 1 = 1 := rfl
    have hsub2 : (2 : ℕ) - 2 = 0 := rfl
    rw [paperNaiveRecKernel_succ, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      hsub1, hsub2, hnaive1 θ, h0, hs1, hs2]
    simp only [Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_ofNat]
    ring
  have hrec_val1 : paperNaiveRecKernel θ₁ β σ 2 x₀ x₀ = 33 / 2 := by
    rw [hnaive2 θ₁]
    norm_num [θ₁]
  have htrue_val1 : additiveOrderKernel θ₁ β σ 2 x₀ x₀ = 3 := by
    have h3 := (additiveHybridKernel_three_dim_example θ₁ β σ x₀ x₀).2.1
    simp only [hbase_diag, mul_one] at h3
    rw [h3]
    norm_num [θ₁]
  have hrec_val2 : paperNaiveRecKernel θ₂ β σ 2 x₀ x₀ = -39 / 32 := by
    rw [hnaive2 θ₂]
    norm_num [θ₂]
  have hnot_psd : ¬ Matrix.PosSemidef (paperNaiveRecKernel (α := fun _ ↦ Bool) θ₂ β σ 2) := by
    intro hpsd
    have hsub := hpsd.submatrix (fun _ : Unit ↦ x₀)
    have hdiag := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 (fun _ ↦ 1)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, star_trivial, one_mul, mul_one] at hdiag
    change 0 ≤ paperNaiveRecKernel (α := fun _ ↦ Bool) θ₂ β σ 2 x₀ x₀ at hdiag
    rw [hrec_val2] at hdiag
    linarith
  exact ⟨hθ₁_pos, hθ₂_pos, hrec_val1, htrue_val1, by linarith, hrec_val2, hnot_psd⟩

end AppendixExampleAndErratum

end Papers.arxiv_2106_04682
