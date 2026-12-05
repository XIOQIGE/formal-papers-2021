module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03206.BivariateLagrange
public import Papers.arxiv_2109_03206.TwoStructurePDE
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bivariate Collocation Discretization and Cubature-Differentiation Matrices

This module formalizes the finite-dimensional bivariate collocation discretization of the
two-structure epidemic partial differential equation model, the equivalence between the polynomial
collocation generalized eigenvalue problem and the discrete grid generalized eigenvalue problem,
row-major matrix representations, the complex generalized spectrum and discrete basic reproduction
number $R_{0,n,m}$, and the cubature / Lagrange differentiation-matrix discretizations
$\tilde{B}_{n,m}$ and $\tilde{M}_{n,m}$ from Dimitri Breda, Simone De Reggi, Francesca Scarabel,
Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for computing $R_0$ in epidemic models
with two structures* (`arXiv:2109.03206v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `KernelDoubleIntegrable`, `kernelDoubleIntegrable_of_continuous`: double-integral integrability
  predicate ensuring linearity of iterated integrals over continuous densities.
* `collocBirthLinearMap`, `collocMortalityLinearMap`: exact collocation linear operators
  $B_{n,m}, M_{n,m} : X_{n,m} \to_{\mathbb{R}} X_{n,m}$ on `DiscreteGrid n m`, accompanied by
  `@[simp, grind =]` evaluation lemmas across all four index quadrants `(0, 0)`, `(0, j.succ)`,
  `(i.succ, 0)`, and `(i.succ, j.succ)`.
* `IsCollocPolyGenEigenpair`, `isCollocPolyGenEigenpair_iff_grid_genEigen`,
  `colloc_grid_genEigen_iff_poly`, `exists_colloc_grid_genEigen_iff_exists_poly`: equivalence
  between the polynomial collocation generalized eigenvalue problem on `bivarPolySpace n m` and
  the discrete grid generalized eigenvalue problem `B_{n,m} Φ = r • M_{n,m} Φ` for injective
  nodes and `r ≠ 0`.
* `gridEndoToMatrix`, `collocBirthMatrix`, `collocMortalityMatrix`,
  `collocBirthMatrix_mulVec`, `collocMortalityMatrix_mulVec`: row-major matrix representations in
  `Matrix (Fin ((n + 1) * (m + 1))) (Fin ((n + 1) * (m + 1))) ℝ` via `discreteGridLinearEquiv`.
* `matrixComplexGenSpectrum`, `collocComplexGenSpectrum`, `discreteBasicReprodNum`,
  `mem_matrixComplexGenSpectrum_iff_hasEigenvalue_mul_inv`,
  `mem_collocComplexGenSpectrum_iff_hasEigenvalue_mul_inv`,
  `exists_mem_collocComplexGenSpectrum_norm_eq`: complex generalized spectrum, discrete basic
  reproduction number $R_{0,n,m}$, equivalence with standard eigenvalues of $B_{n,m} M_{n,m}^{-1}$
  when $M_{n,m}$ is invertible, and attainment of the maximum modulus.
* `cubatureBirthLinearMap`, `cubatureMortalityLinearMap`, `CubatureExactOnBasis`,
  `cubatureExactOnBasis_iff_weight_mul`, `cubatureBirthLinearMap_eq_collocBirthLinearMap`,
  `cubatureMortalityLinearMap_eq_collocMortalityLinearMap`: quadrature and `Lagrange.derivMatrix`
  discretizations $\tilde{B}_{n,m}$ and $\tilde{M}_{n,m}$ and exact-integration / $x$-independent
  $b$ / $y$-independent $d$ coincidence theorems.

## Source correspondence

* Section 3 (`\label{s_numerical}`, lines 217–270), equations `\label{dgeig}`, `\label{dgeigp}`,
  `\label{Bnm}`, `\label{Mnm}`, and Footnote 6: `collocBirthLinearMap`,
  `collocMortalityLinearMap`, `IsCollocPolyGenEigenpair`,
  `isCollocPolyGenEigenpair_iff_grid_genEigen`, `colloc_grid_genEigen_iff_poly`,
  `collocBirthMatrix`, `collocMortalityMatrix`, `collocComplexGenSpectrum`,
  `discreteBasicReprodNum`, `mem_collocComplexGenSpectrum_iff_hasEigenvalue_mul_inv`.
* Section 4.1 (`\label{s_discretization}`, lines 277–309): `cubatureBirthLinearMap`,
  `cubatureMortalityLinearMap`, `CubatureExactOnBasis`,
  `cubatureBirthLinearMap_eq_collocBirthLinearMap`,
  `cubatureMortalityLinearMap_eq_collocMortalityLinearMap`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2109_03206

/-! ### Double-integral linearity helpers for bivariate interpolants -/

/-- Double-integral integrability condition on `[x₀, xBar] × [y₀, yBar]` ensuring that the
iterated integral `φ ↦ ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, κ ξ σ * φ (ξ, σ)` is linear across all
continuous densities `φ : ℝ × ℝ → ℝ`. -/
def KernelDoubleIntegrable (x₀ xBar y₀ yBar : ℝ) (κ : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ : ℝ × ℝ → ℝ, Continuous φ →
    (∀ ξ ∈ Set.uIoc x₀ xBar,
      IntervalIntegrable (fun σ ↦ κ ξ σ * φ (ξ, σ)) MeasureTheory.volume y₀ yBar) ∧
    IntervalIntegrable (fun ξ ↦ ∫ σ in y₀..yBar, κ ξ σ * φ (ξ, σ)) MeasureTheory.volume x₀ xBar

/-- Definitional expansion of `KernelDoubleIntegrable`. -/
theorem kernelDoubleIntegrable_def (x₀ xBar y₀ yBar : ℝ) (κ : ℝ → ℝ → ℝ) :
    KernelDoubleIntegrable x₀ xBar y₀ yBar κ =
      (∀ φ : ℝ × ℝ → ℝ, Continuous φ →
        (∀ ξ ∈ Set.uIoc x₀ xBar,
          IntervalIntegrable (fun σ ↦ κ ξ σ * φ (ξ, σ)) MeasureTheory.volume y₀ yBar) ∧
        IntervalIntegrable (fun ξ ↦ ∫ σ in y₀..yBar, κ ξ σ * φ (ξ, σ))
          MeasureTheory.volume x₀ xBar) := by
  rfl

@[simp, grind =]
theorem kernelDoubleIntegrable_iff {x₀ xBar y₀ yBar : ℝ} {κ : ℝ → ℝ → ℝ} :
    KernelDoubleIntegrable x₀ xBar y₀ yBar κ ↔
      ∀ φ : ℝ × ℝ → ℝ, Continuous φ →
        (∀ ξ ∈ Set.uIoc x₀ xBar,
          IntervalIntegrable (fun σ ↦ κ ξ σ * φ (ξ, σ)) MeasureTheory.volume y₀ yBar) ∧
        IntervalIntegrable (fun ξ ↦ ∫ σ in y₀..yBar, κ ξ σ * φ (ξ, σ))
          MeasureTheory.volume x₀ xBar := by
  rfl

/-- Every jointly continuous kernel `κ` satisfies `KernelDoubleIntegrable` on every rectangle. -/
theorem kernelDoubleIntegrable_of_continuous (x₀ xBar y₀ yBar : ℝ) {κ : ℝ → ℝ → ℝ}
    (hκ : Continuous (Function.uncurry κ)) :
    KernelDoubleIntegrable x₀ xBar y₀ yBar κ := by
  intro φ hφ
  have hprod : Continuous (Function.uncurry fun ξ σ ↦ κ ξ σ * φ (ξ, σ)) :=
    hκ.mul (hφ.comp (continuous_fst.prodMk continuous_snd))
  refine ⟨fun ξ _ ↦ (hprod.comp (continuous_const.prodMk continuous_id)).intervalIntegrable y₀ yBar,
    ?_⟩
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hprod y₀ yBar).intervalIntegrable x₀ xBar

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_bivarInterpolate {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) :
    Continuous (bivarInterpolate xNodes yNodes Φ) := by
  rw [bivarInterpolate_def]
  refine continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦ ?_
  exact (((Lagrange.basis Finset.univ xNodes i).continuous.comp continuous_fst).mul
    ((Lagrange.basis Finset.univ yNodes j).continuous.comp continuous_snd)).mul continuous_const

private lemma bivarInterpolate_add {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ₁ Φ₂ : DiscreteGrid n m) :
    bivarInterpolate xNodes yNodes (Φ₁ + Φ₂) =
      bivarInterpolate xNodes yNodes Φ₁ + bivarInterpolate xNodes yNodes Φ₂ := by
  ext z
  simp only [bivarInterpolate_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma bivarInterpolate_smul {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (r : ℝ) (Φ : DiscreteGrid n m) :
    bivarInterpolate xNodes yNodes (r • Φ) = r • bivarInterpolate xNodes yNodes Φ := by
  ext z
  simp only [bivarInterpolate_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma doubleIntegral_bivarInterpolate {x₀ xBar y₀ yBar : ℝ} {n m : ℕ}
    (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ) {κ : ℝ → ℝ → ℝ}
    (hκ : KernelDoubleIntegrable x₀ xBar y₀ yBar κ) (Φ : DiscreteGrid n m) :
    (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, κ ξ σ * bivarInterpolate xNodes yNodes Φ (ξ, σ)) =
      ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        (∫ ξ in x₀..xBar, ∫ σ in y₀..yBar,
          κ ξ σ * ((Lagrange.basis Finset.univ xNodes k).eval ξ *
            (Lagrange.basis Finset.univ yNodes h).eval σ)) * Φ (k, h) := by
  let b : Fin (n + 1) → Fin (m + 1) → ℝ × ℝ → ℝ := fun k h z ↦
    (Lagrange.basis Finset.univ xNodes k).eval z.1 *
      (Lagrange.basis Finset.univ yNodes h).eval z.2
  have hb_cont : ∀ k h, Continuous (b k h) := fun k h ↦
    ((Lagrange.basis Finset.univ xNodes k).continuous.comp continuous_fst).mul
      ((Lagrange.basis Finset.univ yNodes h).continuous.comp continuous_snd)
  let g : Fin (n + 1) → Fin (m + 1) → ℝ × ℝ → ℝ := fun k h z ↦ b k h z * Φ (k, h)
  have hg_cont : ∀ k h, Continuous (g k h) := fun k h ↦ (hb_cont k h).mul continuous_const
  have hinner : ∀ ξ ∈ Set.uIoc x₀ xBar,
      (∫ σ in y₀..yBar, κ ξ σ * bivarInterpolate xNodes yNodes Φ (ξ, σ)) =
        ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
          (∫ σ in y₀..yBar, κ ξ σ * b k h (ξ, σ)) * Φ (k, h) := by
    intro ξ hξ
    have hrew : (fun σ ↦ κ ξ σ * bivarInterpolate xNodes yNodes Φ (ξ, σ)) =
        fun σ ↦ ∑ k : Fin (n + 1), ∑ h : Fin (m + 1), κ ξ σ * g k h (ξ, σ) := by
      ext σ
      simp only [bivarInterpolate_apply, g, b, Finset.mul_sum]
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hmul : (fun σ ↦ κ ξ σ * g k h (ξ, σ)) =
            fun σ ↦ Φ (k, h) * (κ ξ σ * b k h (ξ, σ)) := by
          ext σ; dsimp only [g]; ring
        rw [hmul, intervalIntegral.integral_const_mul, mul_comm]
      · exact fun h _ ↦ (hκ (g k h) (hg_cont k h)).1 ξ hξ
    · intro k _
      have hsum_int : IntervalIntegrable
          (∑ h : Fin (m + 1), fun σ ↦ κ ξ σ * g k h (ξ, σ)) MeasureTheory.volume y₀ yBar :=
        IntervalIntegrable.sum Finset.univ fun h _ ↦ (hκ (g k h) (hg_cont k h)).1 ξ hξ
      have hsum_eq : (∑ h : Fin (m + 1), fun σ ↦ κ ξ σ * g k h (ξ, σ)) =
          fun σ ↦ ∑ h : Fin (m + 1), κ ξ σ * g k h (ξ, σ) :=
        funext fun σ ↦ Finset.sum_apply σ Finset.univ _
      rwa [hsum_eq] at hsum_int
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hinner),
    intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [intervalIntegral.integral_mul_const]
    · intro h _
      exact (hκ (b k h) (hb_cont k h)).2.mul_const _
  · intro k _
    have hsum_int : IntervalIntegrable
        (∑ h : Fin (m + 1), fun ξ ↦ (∫ σ in y₀..yBar, κ ξ σ * b k h (ξ, σ)) * Φ (k, h))
        MeasureTheory.volume x₀ xBar :=
      IntervalIntegrable.sum Finset.univ fun h _ ↦ (hκ (b k h) (hb_cont k h)).2.mul_const _
    have hsum_eq : (∑ h : Fin (m + 1), fun ξ ↦ (∫ σ in y₀..yBar, κ ξ σ * b k h (ξ, σ)) * Φ (k, h)) =
        fun ξ ↦ ∑ h : Fin (m + 1), (∫ σ in y₀..yBar, κ ξ σ * b k h (ξ, σ)) * Φ (k, h) :=
      funext fun ξ ↦ Finset.sum_apply ξ Finset.univ _
    rwa [hsum_eq] at hsum_int

/-! ### Exact Collocation Operators $B_{n,m}$ and $M_{n,m}$ -/

/-- The exact collocation birth operator $B_{n,m} : X_{n,m} \to_{\mathbb{R}} X_{n,m}$ from
`\eqref{Bnm}`: at interior/upper-right nodes `(i.succ, j.succ)` ($1 \le i \le n, 1 \le j \le m$),
`[B_{n,m} Φ]_{i,j} = (B φ_{n,m})(x_i, y_j)` where `φ_{n,m} = bivarInterpolate xNodes yNodes Φ`,
and `0` on the left and bottom boundary rows/columns `i = 0` or `j = 0`. -/
noncomputable def collocBirthLinearMap {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) :
    DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m where
  toFun Φ ij :=
    Fin.cases 0
      (fun i' ↦ Fin.cases 0
        (fun j' ↦ twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
          (yNodes (Fin.last m)) K (bivarInterpolate xNodes yNodes Φ)
          (xNodes i'.succ, yNodes j'.succ))
        ij.2)
      ij.1
  map_add' Φ₁ Φ₂ := by
    ext ⟨i, j⟩
    refine Fin.cases (by simp) (fun i' ↦ ?_) i
    refine Fin.cases (by simp) (fun j' ↦ ?_) j
    dsimp only [Fin.cases_succ, Pi.add_apply]
    rw [bivarInterpolate_add]
    exact twoStructBirthOp_add
      ((hK i' j' _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).1)
      ((hK i' j' _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).1)
      ((hK i' j' _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).2)
      ((hK i' j' _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).2)
  map_smul' r Φ := by
    ext ⟨i, j⟩
    refine Fin.cases (by simp) (fun i' ↦ ?_) i
    refine Fin.cases (by simp) (fun j' ↦ ?_) j
    dsimp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [bivarInterpolate_smul, twoStructBirthOp_smul]

/-- Definitional expansion of `collocBirthLinearMap`. -/
theorem collocBirthLinearMap_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) :
    collocBirthLinearMap xNodes yNodes K hK Φ = fun ij ↦
      Fin.cases 0
        (fun i' ↦ Fin.cases 0
          (fun j' ↦ twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
            (yNodes (Fin.last m)) K (bivarInterpolate xNodes yNodes Φ)
            (xNodes i'.succ, yNodes j'.succ))
          ij.2)
        ij.1 := by
  rfl

@[simp, grind =]
theorem collocBirthLinearMap_apply_zero_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) :
    collocBirthLinearMap xNodes yNodes K hK Φ (0, 0) = 0 := by
  rfl

@[simp, grind =]
theorem collocBirthLinearMap_apply_zero_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) (j : Fin m) :
    collocBirthLinearMap xNodes yNodes K hK Φ (0, j.succ) = 0 := by
  rfl

@[simp, grind =]
theorem collocBirthLinearMap_apply_succ_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) (i : Fin n) :
    collocBirthLinearMap xNodes yNodes K hK Φ (i.succ, 0) = 0 := by
  rfl

@[simp, grind =]
theorem collocBirthLinearMap_apply_succ_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) (i : Fin n) (j : Fin m) :
    collocBirthLinearMap xNodes yNodes K hK Φ (i.succ, j.succ) =
      twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        K (bivarInterpolate xNodes yNodes Φ) (xNodes i.succ, yNodes j.succ) := by
  rfl

private lemma differentiableAt_bivarInterpolate_fst {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (x y : ℝ) :
    DifferentiableAt ℝ (fun t ↦ bivarInterpolate xNodes yNodes Φ (t, y)) x := by
  have hfun : (fun t ↦ bivarInterpolate xNodes yNodes Φ (t, y)) =
      fun t ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (Lagrange.basis Finset.univ xNodes i).eval t *
          ((Lagrange.basis Finset.univ yNodes j).eval y * Φ (i, j)) := by
    ext t; simp only [bivarInterpolate_apply, mul_assoc]
  rw [hfun]
  refine DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦
    DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
  exact ((Lagrange.basis Finset.univ xNodes i).differentiableAt).mul_const _

private lemma differentiableAt_bivarInterpolate_snd {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (Φ : DiscreteGrid n m) (x y : ℝ) :
    DifferentiableAt ℝ (fun t ↦ bivarInterpolate xNodes yNodes Φ (x, t)) y := by
  have hfun : (fun t ↦ bivarInterpolate xNodes yNodes Φ (x, t)) =
      fun t ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (Lagrange.basis Finset.univ xNodes i).eval x *
          ((Lagrange.basis Finset.univ yNodes j).eval t * Φ (i, j)) := by
    ext t; simp only [bivarInterpolate_apply, mul_assoc]
  rw [hfun]
  refine DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦
    DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
  exact (((Lagrange.basis Finset.univ yNodes j).differentiableAt).mul_const _).const_mul _

/-- The exact collocation mortality/boundary operator
$M_{n,m} : X_{n,m} \to_{\mathbb{R}} X_{n,m}$ from `\eqref{Mnm}`:
* at `(i.succ, j.succ)`: `(M φ_{n,m})(x_{i.succ}, y_{j.succ})`,
* at `(0, j.succ)` and `(0, 0)`: `Φ (0, j) - (B_x φ_{n,m})(y_j)`,
* at `(i.succ, 0)`: `Φ (i.succ, 0) - (B_y φ_{n,m})(x_{i.succ})`. -/
noncomputable def collocMortalityLinearMap {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) :
    DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m where
  toFun Φ ij :=
    Fin.cases
      (Φ (0, ij.2) - twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
        (yNodes (Fin.last m)) β (bivarInterpolate xNodes yNodes Φ) (yNodes ij.2))
      (fun i' ↦ Fin.cases
        (Φ (i'.succ, 0) - twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
          (yNodes (Fin.last m)) α (bivarInterpolate xNodes yNodes Φ) (xNodes i'.succ))
        (fun j' ↦ twoStructMortalityOp a b c d μ (bivarInterpolate xNodes yNodes Φ)
          (xNodes i'.succ, yNodes j'.succ))
        ij.2)
      ij.1
  map_add' Φ₁ Φ₂ := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · dsimp only [Fin.cases_zero, Pi.add_apply]
      rw [bivarInterpolate_add]
      have hadd := twoStructBirthOp_add (x₀ := xNodes 0) (xBar := xNodes (Fin.last n))
        (y₀ := yNodes 0) (yBar := yNodes (Fin.last m))
        (K := fun _ v ξ σ ↦ β v ξ σ) (z := (0, yNodes j))
        ((hβ j _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).1)
        ((hβ j _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).1)
        ((hβ j _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).2)
        ((hβ j _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).2)
      rw [twoStructBirthOp_apply, twoStructBirthOp_apply, twoStructBirthOp_apply] at hadd
      rw [twoStructBoundaryX_apply, twoStructBoundaryX_apply, twoStructBoundaryX_apply, hadd]
      ring
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · dsimp only [Fin.cases_succ, Fin.cases_zero, Pi.add_apply]
        rw [bivarInterpolate_add]
        have hadd := twoStructBirthOp_add (x₀ := xNodes 0) (xBar := xNodes (Fin.last n))
          (y₀ := yNodes 0) (yBar := yNodes (Fin.last m))
          (K := fun u _ ξ σ ↦ α u ξ σ) (z := (xNodes i'.succ, 0))
          ((hα i' _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).1)
          ((hα i' _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).1)
          ((hα i' _ (continuous_bivarInterpolate xNodes yNodes Φ₁)).2)
          ((hα i' _ (continuous_bivarInterpolate xNodes yNodes Φ₂)).2)
        rw [twoStructBirthOp_apply, twoStructBirthOp_apply, twoStructBirthOp_apply] at hadd
        rw [twoStructBoundaryY_apply, twoStructBoundaryY_apply, twoStructBoundaryY_apply, hadd]
        ring
      · dsimp only [Fin.cases_succ, Pi.add_apply]
        rw [bivarInterpolate_add]
        exact twoStructMortalityOp_add
          ((hb i' j').mul (differentiableAt_bivarInterpolate_fst xNodes yNodes Φ₁ _ _))
          ((hb i' j').mul (differentiableAt_bivarInterpolate_fst xNodes yNodes Φ₂ _ _))
          ((hd i' j').mul (differentiableAt_bivarInterpolate_snd xNodes yNodes Φ₁ _ _))
          ((hd i' j').mul (differentiableAt_bivarInterpolate_snd xNodes yNodes Φ₂ _ _))
  map_smul' r Φ := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · dsimp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [bivarInterpolate_smul, twoStructBoundaryX_smul]
      ring
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · dsimp only [Fin.cases_succ, Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [bivarInterpolate_smul, twoStructBoundaryY_smul]
        ring
      · dsimp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [bivarInterpolate_smul, twoStructMortalityOp_smul]

/-- Definitional expansion of `collocMortalityLinearMap`. -/
theorem collocMortalityLinearMap_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) :
    collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ = fun ij ↦
      Fin.cases
        (Φ (0, ij.2) - twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
          (yNodes (Fin.last m)) β (bivarInterpolate xNodes yNodes Φ) (yNodes ij.2))
        (fun i' ↦ Fin.cases
          (Φ (i'.succ, 0) - twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
            (yNodes (Fin.last m)) α (bivarInterpolate xNodes yNodes Φ) (xNodes i'.succ))
          (fun j' ↦ twoStructMortalityOp a b c d μ (bivarInterpolate xNodes yNodes Φ)
            (xNodes i'.succ, yNodes j'.succ))
          ij.2)
        ij.1 := by
  rfl

@[simp, grind =]
theorem collocMortalityLinearMap_apply_zero_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) :
    collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ (0, 0) =
      Φ (0, 0) - twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
        (yNodes (Fin.last m)) β (bivarInterpolate xNodes yNodes Φ) (yNodes 0) := by
  rfl

@[simp, grind =]
theorem collocMortalityLinearMap_apply_zero_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) (j : Fin m) :
    collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ (0, j.succ) =
      Φ (0, j.succ) - twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
        (yNodes (Fin.last m)) β (bivarInterpolate xNodes yNodes Φ) (yNodes j.succ) := by
  rfl

@[simp, grind =]
theorem collocMortalityLinearMap_apply_succ_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) (i : Fin n) :
    collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ (i.succ, 0) =
      Φ (i.succ, 0) - twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0)
        (yNodes (Fin.last m)) α (bivarInterpolate xNodes yNodes Φ) (xNodes i.succ) := by
  rfl

@[simp, grind =]
theorem collocMortalityLinearMap_apply_succ_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) (i : Fin n) (j : Fin m) :
    collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ (i.succ, j.succ) =
      twoStructMortalityOp a b c d μ (bivarInterpolate xNodes yNodes Φ)
        (xNodes i.succ, yNodes j.succ) := by
  rfl

/-! ### Polynomial Collocation Generalized Eigenvalue Problem `\eqref{dgeigp}` vs `\eqref{dgeig}` -/

/-- Polynomial collocation generalized eigenvalue equations `\eqref{dgeigp}` for
`p : bivarPolySpace n m` and scalar `r : ℝ`: the polynomial `φ_{n,m}(x, y) = p(x, y)` satisfies
`(B φ_{n,m})(x_i, y_j) = r * (M φ_{n,m})(x_i, y_j)` for `1 ≤ i ≤ n, 1 ≤ j ≤ m`, the bottom
boundary condition at `(x_i, y_0)` for `1 ≤ i ≤ n`, and the left boundary condition at `(x_0, y_j)`
for `0 ≤ j ≤ m`. -/
noncomputable def IsCollocPolyGenEigenpair {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ) (r : ℝ) (p : bivarPolySpace n m) : Prop :=
  let φ : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p.1
  (∀ (i : Fin n) (j : Fin m),
    twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        K φ (xNodes i.succ, yNodes j.succ) =
      r * twoStructMortalityOp a b c d μ φ (xNodes i.succ, yNodes j.succ)) ∧
  (∀ i : Fin n,
    φ (xNodes i.succ, yNodes 0) =
      twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        α φ (xNodes i.succ)) ∧
  (∀ j : Fin (m + 1),
    φ (xNodes 0, yNodes j) =
      twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        β φ (yNodes j))

/-- Definitional expansion of `IsCollocPolyGenEigenpair`. -/
theorem isCollocPolyGenEigenpair_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ) (r : ℝ) (p : bivarPolySpace n m) :
    IsCollocPolyGenEigenpair xNodes yNodes a b c d μ K α β r p =
      (let φ : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p.1
      (∀ (i : Fin n) (j : Fin m),
        twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            K φ (xNodes i.succ, yNodes j.succ) =
          r * twoStructMortalityOp a b c d μ φ (xNodes i.succ, yNodes j.succ)) ∧
      (∀ i : Fin n,
        φ (xNodes i.succ, yNodes 0) =
          twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            α φ (xNodes i.succ)) ∧
      (∀ j : Fin (m + 1),
        φ (xNodes 0, yNodes j) =
          twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            β φ (yNodes j))) := by
  rfl

@[simp, grind =]
theorem isCollocPolyGenEigenpair_iff {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} {a b c d μ : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ}
    {α β : ℝ → ℝ → ℝ → ℝ} {r : ℝ} {p : bivarPolySpace n m} :
    IsCollocPolyGenEigenpair xNodes yNodes a b c d μ K α β r p ↔
      (let φ : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p.1
      (∀ (i : Fin n) (j : Fin m),
        twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            K φ (xNodes i.succ, yNodes j.succ) =
          r * twoStructMortalityOp a b c d μ φ (xNodes i.succ, yNodes j.succ)) ∧
      (∀ i : Fin n,
        φ (xNodes i.succ, yNodes 0) =
          twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            α φ (xNodes i.succ)) ∧
      (∀ j : Fin (m + 1),
        φ (xNodes 0, yNodes j) =
          twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
            β φ (yNodes j))) := by
  rfl

private lemma bivarInterpolate_bivarPolyEquivGrid {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes)
    (hy : Function.Injective yNodes) (p : bivarPolySpace n m) :
    bivarInterpolate xNodes yNodes (bivarPolyEquivGrid hx hy p) =
      fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] p.1 := by
  ext z
  rw [← eval_bivarInterpolatePoly_eq_bivarInterpolate]
  congr 1
  have hΦ : (bivarPolyEquivGrid hx hy p : DiscreteGrid n m) =
      fun ij ↦ MvPolynomial.eval ![xNodes ij.1, yNodes ij.2] p.1 :=
    funext fun ij ↦ bivarPolyEquivGrid_apply hx hy p ij
  rw [hΦ]
  exact bivarInterpolatePoly_eval_eq_self hx hy p.2

/-- **Equivalence between `\eqref{dgeigp}` and `\eqref{dgeig}` (polynomial-to-grid)**: for
injective node families `xNodes`, `yNodes` and nonzero `r ≠ 0`, a polynomial
`p : bivarPolySpace n m` satisfies `IsCollocPolyGenEigenpair` if and only if its nodal vector
`Φ = bivarPolyEquivGrid hx hy p` satisfies `B_{n,m} Φ = r • M_{n,m} Φ`. -/
theorem isCollocPolyGenEigenpair_iff_grid_genEigen {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    {a b c d μ : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ → ℝ → ℝ}
    {hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ)}
    {hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ)}
    {hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))}
    {hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ))}
    {hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))}
    {r : ℝ} (hr : r ≠ 0) (p : bivarPolySpace n m) :
    IsCollocPolyGenEigenpair xNodes yNodes a b c d μ K α β r p ↔
      collocBirthLinearMap xNodes yNodes K hK (bivarPolyEquivGrid hx hy p) =
        r • collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ
          (bivarPolyEquivGrid hx hy p) := by
  set Φ : DiscreteGrid n m := bivarPolyEquivGrid hx hy p
  set φ : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval ![z.1, z.2] p.1
  have hinterp : bivarInterpolate xNodes yNodes Φ = φ :=
    bivarInterpolate_bivarPolyEquivGrid hx hy p
  rw [isCollocPolyGenEigenpair_iff]
  dsimp only
  change (∀ (i : Fin n) (j : Fin m),
      twoStructBirthOp (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
          K φ (xNodes i.succ, yNodes j.succ) =
        r * twoStructMortalityOp a b c d μ φ (xNodes i.succ, yNodes j.succ)) ∧
    (∀ i : Fin n,
      φ (xNodes i.succ, yNodes 0) =
        twoStructBoundaryY (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
          α φ (xNodes i.succ)) ∧
    (∀ j : Fin (m + 1),
      φ (xNodes 0, yNodes j) =
        twoStructBoundaryX (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
          β φ (yNodes j)) ↔ _
  constructor
  · rintro ⟨hInt, hBot, hLeft⟩
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_zero_zero,
          collocMortalityLinearMap_apply_zero_zero, hinterp]
        have h0 : Φ (0, 0) = φ (xNodes 0, yNodes 0) :=
          bivarPolyEquivGrid_apply hx hy p (0, 0)
        rw [h0, hLeft 0, sub_self, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_zero_succ,
          collocMortalityLinearMap_apply_zero_succ, hinterp]
        have hj : Φ (0, j'.succ) = φ (xNodes 0, yNodes j'.succ) :=
          bivarPolyEquivGrid_apply hx hy p (0, j'.succ)
        rw [hj, hLeft j'.succ, sub_self, mul_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_succ_zero,
          collocMortalityLinearMap_apply_succ_zero, hinterp]
        have hi : Φ (i'.succ, 0) = φ (xNodes i'.succ, yNodes 0) :=
          bivarPolyEquivGrid_apply hx hy p (i'.succ, 0)
        rw [hi, hBot i', sub_self, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_succ_succ,
          collocMortalityLinearMap_apply_succ_succ, hinterp]
        exact hInt i' j'
  · intro hGrid
    refine ⟨fun i' j' ↦ ?_, fun i' ↦ ?_, fun j ↦ ?_⟩
    · have h := congrFun hGrid (i'.succ, j'.succ)
      simpa only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_succ_succ,
        collocMortalityLinearMap_apply_succ_succ, hinterp] using h
    · have h := congrFun hGrid (i'.succ, 0)
      simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_succ_zero,
        collocMortalityLinearMap_apply_succ_zero, hinterp] at h
      have hi : Φ (i'.succ, 0) = φ (xNodes i'.succ, yNodes 0) :=
        bivarPolyEquivGrid_apply hx hy p (i'.succ, 0)
      rw [hi] at h
      exact eq_of_sub_eq_zero ((mul_eq_zero.mp h.symm).resolve_left hr)
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have h := congrFun hGrid (0, 0)
        simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_zero_zero,
          collocMortalityLinearMap_apply_zero_zero, hinterp] at h
        have h0 : Φ (0, 0) = φ (xNodes 0, yNodes 0) :=
          bivarPolyEquivGrid_apply hx hy p (0, 0)
        rw [h0] at h
        exact eq_of_sub_eq_zero ((mul_eq_zero.mp h.symm).resolve_left hr)
      · have h := congrFun hGrid (0, j'.succ)
        simp only [Pi.smul_apply, smul_eq_mul, collocBirthLinearMap_apply_zero_succ,
          collocMortalityLinearMap_apply_zero_succ, hinterp] at h
        have hj : Φ (0, j'.succ) = φ (xNodes 0, yNodes j'.succ) :=
          bivarPolyEquivGrid_apply hx hy p (0, j'.succ)
        rw [hj] at h
        exact eq_of_sub_eq_zero ((mul_eq_zero.mp h.symm).resolve_left hr)

/-- **Equivalence between `\eqref{dgeig}` and `\eqref{dgeigp}` (grid-to-polynomial)**: for
injective node families `xNodes`, `yNodes` and nonzero `r ≠ 0`, a discrete grid vector
`Φ : DiscreteGrid n m` satisfies `B_{n,m} Φ = r • M_{n,m} Φ` if and only if its polynomial
interpolant `(bivarPolyEquivGrid hx hy).symm Φ` satisfies `IsCollocPolyGenEigenpair`. -/
theorem colloc_grid_genEigen_iff_poly {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    {a b c d μ : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ → ℝ → ℝ}
    {hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ)}
    {hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ)}
    {hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))}
    {hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ))}
    {hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))}
    {r : ℝ} (hr : r ≠ 0) (Φ : DiscreteGrid n m) :
    collocBirthLinearMap xNodes yNodes K hK Φ =
        r • collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ ↔
      IsCollocPolyGenEigenpair xNodes yNodes a b c d μ K α β r
        ((bivarPolyEquivGrid hx hy).symm Φ) := by
  have h := isCollocPolyGenEigenpair_iff_grid_genEigen hx hy (a := a) (b := b) (c := c) (d := d)
    (μ := μ) (K := K) (α := α) (β := β) (hb := hb) (hd := hd) (hK := hK) (hα := hα) (hβ := hβ)
    hr ((bivarPolyEquivGrid hx hy).symm Φ)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

/-- Existence equivalence of nontrivial generalized eigenvectors between `\eqref{dgeig}` and
`\eqref{dgeigp}` for injective nodes and `r ≠ 0`. -/
theorem exists_colloc_grid_genEigen_iff_exists_poly {n m : ℕ} {xNodes : Fin (n + 1) → ℝ}
    {yNodes : Fin (m + 1) → ℝ} (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    {a b c d μ : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ → ℝ → ℝ}
    {hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ)}
    {hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ)}
    {hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))}
    {hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ))}
    {hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))}
    {r : ℝ} (hr : r ≠ 0) :
    (∃ Φ : DiscreteGrid n m, Φ ≠ 0 ∧
      collocBirthLinearMap xNodes yNodes K hK Φ =
        r • collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ) ↔
    (∃ p : bivarPolySpace n m, p ≠ 0 ∧
      IsCollocPolyGenEigenpair xNodes yNodes a b c d μ K α β r p) := by
  constructor
  · rintro ⟨Φ, hΦ, hEig⟩
    refine ⟨(bivarPolyEquivGrid hx hy).symm Φ, ?_,
      (colloc_grid_genEigen_iff_poly hx hy hr Φ).mp hEig⟩
    simpa using hΦ
  · rintro ⟨p, hp, hEig⟩
    refine ⟨bivarPolyEquivGrid hx hy p, ?_,
      (isCollocPolyGenEigenpair_iff_grid_genEigen hx hy hr p).mp hEig⟩
    simpa using hp

/-! ### Row-Major Matrix Representations, Complex Spectrum, and $R_{0,n,m}$ -/

/-- Row-major matrix representation in
`Matrix (Fin ((n + 1) * (m + 1))) (Fin ((n + 1) * (m + 1))) ℝ` of any linear endomorphism
`T : DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m` via `discreteGridLinearEquiv n m`. -/
noncomputable def gridEndoToMatrix {n m : ℕ}
    (T : DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m) :
    Matrix (Fin ((n + 1) * (m + 1))) (Fin ((n + 1) * (m + 1))) ℝ :=
  LinearMap.toMatrix' ((discreteGridLinearEquiv n m).conj T)

/-- Definitional expansion of `gridEndoToMatrix`. -/
theorem gridEndoToMatrix_def {n m : ℕ} (T : DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m) :
    gridEndoToMatrix T = LinearMap.toMatrix' ((discreteGridLinearEquiv n m).conj T) := by
  rfl

@[simp, grind =]
theorem gridEndoToMatrix_mulVec {n m : ℕ} (T : DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m)
    (Φ : DiscreteGrid n m) :
    gridEndoToMatrix T *ᵥ discreteGridLinearEquiv n m Φ = discreteGridLinearEquiv n m (T Φ) := by
  rw [gridEndoToMatrix_def, LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- Row-major matrix representation of `collocBirthLinearMap`. -/
noncomputable def collocBirthMatrix {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) :
    Matrix (Fin ((n + 1) * (m + 1))) (Fin ((n + 1) * (m + 1))) ℝ :=
  gridEndoToMatrix (collocBirthLinearMap xNodes yNodes K hK)

/-- Definitional expansion of `collocBirthMatrix`. -/
theorem collocBirthMatrix_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) :
    collocBirthMatrix xNodes yNodes K hK =
      gridEndoToMatrix (collocBirthLinearMap xNodes yNodes K hK) := by
  rfl

@[simp, grind =]
theorem collocBirthMatrix_mulVec {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))) (Φ : DiscreteGrid n m) :
    collocBirthMatrix xNodes yNodes K hK *ᵥ discreteGridLinearEquiv n m Φ =
      discreteGridLinearEquiv n m (collocBirthLinearMap xNodes yNodes K hK Φ) :=
  gridEndoToMatrix_mulVec _ Φ

/-- Row-major matrix representation of `collocMortalityLinearMap`. -/
noncomputable def collocMortalityMatrix {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) :
    Matrix (Fin ((n + 1) * (m + 1))) (Fin ((n + 1) * (m + 1))) ℝ :=
  gridEndoToMatrix (collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ)

/-- Definitional expansion of `collocMortalityMatrix`. -/
theorem collocMortalityMatrix_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) :
    collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ =
      gridEndoToMatrix (collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ) := by
  rfl

@[simp, grind =]
theorem collocMortalityMatrix_mulVec {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) (Φ : DiscreteGrid n m) :
    collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ *ᵥ
        discreteGridLinearEquiv n m Φ =
      discreteGridLinearEquiv n m
        (collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ Φ) :=
  gridEndoToMatrix_mulVec _ Φ

/-- Complex generalized spectrum `{r : ℂ | ∃ v ≠ 0, B_ℂ *ᵥ v = r • (M_ℂ *ᵥ v)}` of a pair of
real square matrices `(B, M)`. -/
def matrixComplexGenSpectrum {N : ℕ} (B M : Matrix (Fin N) (Fin N) ℝ) : Set ℂ :=
  {r : ℂ | ∃ v : Fin N → ℂ, v ≠ 0 ∧
    (B.map Complex.ofReal) *ᵥ v = r • ((M.map Complex.ofReal) *ᵥ v)}

/-- Definitional expansion of `matrixComplexGenSpectrum`. -/
theorem matrixComplexGenSpectrum_def {N : ℕ} (B M : Matrix (Fin N) (Fin N) ℝ) :
    matrixComplexGenSpectrum B M =
      {r : ℂ | ∃ v : Fin N → ℂ, v ≠ 0 ∧
        (B.map Complex.ofReal) *ᵥ v = r • ((M.map Complex.ofReal) *ᵥ v)} := by
  rfl

@[simp, grind =]
theorem mem_matrixComplexGenSpectrum_iff {N : ℕ} {B M : Matrix (Fin N) (Fin N) ℝ} {r : ℂ} :
    r ∈ matrixComplexGenSpectrum B M ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧
        (B.map Complex.ofReal) *ᵥ v = r • ((M.map Complex.ofReal) *ᵥ v) := by
  rfl

/-- Complex generalized spectrum of the collocation matrix pencil
`(collocBirthMatrix, collocMortalityMatrix)`. -/
noncomputable def collocComplexGenSpectrum {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ)))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) : Set ℂ :=
  matrixComplexGenSpectrum (collocBirthMatrix xNodes yNodes K hK)
    (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ)

/-- Definitional expansion of `collocComplexGenSpectrum`. -/
theorem collocComplexGenSpectrum_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ)))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) :
    collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ =
      matrixComplexGenSpectrum (collocBirthMatrix xNodes yNodes K hK)
        (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ) := by
  rfl

/-- Discrete basic reproduction number $R_{0,n,m} = \sup \{ \|r\| : r \in \mathrm{spec}(B_{n,m},
M_{n,m}) \}$ from Section 3 (line 268). -/
noncomputable def discreteBasicReprodNum {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ)))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) : ℝ :=
  sSup ((fun r : ℂ ↦ ‖r‖) ''
    collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ)

/-- Definitional expansion of `discreteBasicReprodNum`. -/
theorem discreteBasicReprodNum_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (a b c d μ : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ)))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))) :
    discreteBasicReprodNum xNodes yNodes a b c d μ K α β hb hd hK hα hβ =
      sSup ((fun r : ℂ ↦ ‖r‖) ''
        collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ) := by
  rfl

/-- **Footnote 6 equivalence (matrix level)**: when `IsUnit M.det`, the complex generalized
spectrum `matrixComplexGenSpectrum B M` coincides with the standard complex eigenvalues of
`((B * M⁻¹).map Complex.ofReal).toLin'`. -/
theorem mem_matrixComplexGenSpectrum_iff_hasEigenvalue_mul_inv {N : ℕ}
    {B M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M.det) (r : ℂ) :
    r ∈ matrixComplexGenSpectrum B M ↔
      Module.End.HasEigenvalue ((B * M⁻¹).map Complex.ofReal).toLin' r := by
  let f : RingHom (Matrix (Fin N) (Fin N) ℝ) (Matrix (Fin N) (Fin N) ℂ) :=
    RingHom.mapMatrix Complex.ofRealHom
  have hMM' : (M.map Complex.ofReal) * (M⁻¹.map Complex.ofReal) = 1 := by
    change f M * f M⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv M hM, map_one]
  have hM'M : (M⁻¹.map Complex.ofReal) * (M.map Complex.ofReal) = 1 := by
    change f M⁻¹ * f M = 1
    rw [← map_mul, Matrix.nonsing_inv_mul M hM, map_one]
  have hBM' : (B * M⁻¹).map Complex.ofReal = (B.map Complex.ofReal) * (M⁻¹.map Complex.ofReal) :=
    map_mul f B M⁻¹
  rw [mem_matrixComplexGenSpectrum_iff]
  constructor
  · rintro ⟨v, hv, hEig⟩
    let w : Fin N → ℂ := (M.map Complex.ofReal) *ᵥ v
    have hw_inv : (M⁻¹.map Complex.ofReal) *ᵥ w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec]
    have hw : w ≠ 0 := fun hw0 ↦ hv (by rw [← hw_inv, hw0, Matrix.mulVec_zero])
    have heigw : ((B * M⁻¹).map Complex.ofReal).toLin' w = r • w := by
      rw [Matrix.toLin'_apply, hBM', ← Matrix.mulVec_mulVec, hw_inv]
      exact hEig
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff]
      exact heigw, hw⟩
  · intro hEig
    obtain ⟨w, hw⟩ := hEig.exists_hasEigenvector
    have hw_ne : w ≠ 0 := hw.2
    have heigw : ((B * M⁻¹).map Complex.ofReal) *ᵥ w = r • w := by
      simpa only [Matrix.toLin'_apply] using hw.apply_eq_smul
    let v : Fin N → ℂ := (M⁻¹.map Complex.ofReal) *ᵥ w
    have hv_mul : (M.map Complex.ofReal) *ᵥ v = w := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec]
    have hv : v ≠ 0 := fun hv0 ↦ hw_ne (by rw [← hv_mul, hv0, Matrix.mulVec_zero])
    refine ⟨v, hv, ?_⟩
    rw [hv_mul]
    calc (B.map Complex.ofReal) *ᵥ v
        = ((B.map Complex.ofReal) * (M⁻¹.map Complex.ofReal)) *ᵥ w :=
          Matrix.mulVec_mulVec w (B.map Complex.ofReal) (M⁻¹.map Complex.ofReal)
      _ = ((B * M⁻¹).map Complex.ofReal) *ᵥ w := by rw [← hBM']
      _ = r • w := heigw

/-- **Footnote 6 equivalence (collocation pencil)**: when `collocMortalityMatrix` is invertible,
`collocComplexGenSpectrum` coincides with the standard complex eigenvalues of
`B_{n,m} M_{n,m}⁻¹`. -/
theorem mem_collocComplexGenSpectrum_iff_hasEigenvalue_mul_inv {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ} {a b c d μ : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ → ℝ → ℝ}
    {hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ)}
    {hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ)}
    {hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))}
    {hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ))}
    {hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))}
    (hM : IsUnit (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ).det) (r : ℂ) :
    r ∈ collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ ↔
      Module.End.HasEigenvalue
        ((collocBirthMatrix xNodes yNodes K hK *
          (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ)⁻¹).map
            Complex.ofReal).toLin' r :=
  mem_matrixComplexGenSpectrum_iff_hasEigenvalue_mul_inv hM r

/-- When `collocMortalityMatrix` is invertible, `collocComplexGenSpectrum` is finite, nonempty,
and `discreteBasicReprodNum` is attained as the maximum modulus of an eigenvalue in
`collocComplexGenSpectrum`. -/
theorem exists_mem_collocComplexGenSpectrum_norm_eq {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ} {a b c d μ : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ → ℝ} {α β : ℝ → ℝ → ℝ → ℝ}
    {hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ)}
    {hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ)}
    {hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ))}
    {hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ))}
    {hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j))}
    (hM : IsUnit (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ).det) :
    ∃ r ∈ collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ,
      ‖r‖ = discreteBasicReprodNum xNodes yNodes a b c d μ K α β hb hd hK hα hβ := by
  let S := collocComplexGenSpectrum xNodes yNodes a b c d μ K α β hb hd hK hα hβ
  let T := ((collocBirthMatrix xNodes yNodes K hK *
    (collocMortalityMatrix xNodes yNodes a b c d μ α β hb hd hα hβ)⁻¹).map
      Complex.ofReal).toLin'
  have hS_eq : S = {r : ℂ | Module.End.HasEigenvalue T r} :=
    Set.ext fun r ↦ mem_collocComplexGenSpectrum_iff_hasEigenvalue_mul_inv hM r
  have hfin : S.Finite := by
    rw [hS_eq]
    exact Module.End.finite_hasEigenvalue T
  have hne_idx : Nonempty (Fin ((n + 1) * (m + 1))) := ⟨⟨0, Nat.mul_pos (Nat.succ_pos n)
    (Nat.succ_pos m)⟩⟩
  have hnt : Nontrivial (Fin ((n + 1) * (m + 1)) → ℂ) := Function.nontrivial
  obtain ⟨r₀, hr₀⟩ := Module.End.exists_eigenvalue T
  have hne : ((fun r : ℂ ↦ ‖r‖) '' S).Nonempty :=
    ⟨‖r₀‖, r₀, (hS_eq ▸ hr₀), rfl⟩
  obtain ⟨r, hr, hy_eq⟩ := hne.csSup_mem (hfin.image (fun r : ℂ ↦ ‖r‖))
  exact ⟨r, hr, hy_eq⟩

/-! ### Cubature and Differentiation Discretizations $\tilde{B}_{n,m}$ and $\tilde{M}_{n,m}$ -/

/-- The cubature-discretized birth operator $\tilde{B}_{n,m} : X_{n,m} \to_{\mathbb{R}} X_{n,m}$
from Section 4.1 (line 292): at `(i.succ, j.succ)` ($1 \le i \le n, 1 \le j \le m$),
`[\tilde{B}_{n,m} Φ]_{i,j} = ∑ k, ∑ h, wx k * wy h * K(x_i, y_j, x_k, y_h) * Φ(k, h)`,
and `0` on `i = 0` or `j = 0`. -/
def cubatureBirthLinearMap {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) : DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m where
  toFun Φ ij :=
    Fin.cases 0
      (fun i' ↦ Fin.cases 0
        (fun j' ↦ ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
          wx k * wy h * K (xNodes i'.succ) (yNodes j'.succ) (xNodes k) (yNodes h) * Φ (k, h))
        ij.2)
      ij.1
  map_add' Φ₁ Φ₂ := by
    ext ⟨i, j⟩
    refine Fin.cases (by simp) (fun i' ↦ ?_) i
    refine Fin.cases (by simp) (fun j' ↦ ?_) j
    simp only [Fin.cases_succ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Φ := by
    ext ⟨i, j⟩
    refine Fin.cases (by simp) (fun i' ↦ ?_) i
    refine Fin.cases (by simp) (fun j' ↦ ?_) j
    simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional expansion of `cubatureBirthLinearMap`. -/
theorem cubatureBirthLinearMap_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) :
    cubatureBirthLinearMap xNodes yNodes wx wy K Φ = fun ij ↦
      Fin.cases 0
        (fun i' ↦ Fin.cases 0
          (fun j' ↦ ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
            wx k * wy h * K (xNodes i'.succ) (yNodes j'.succ) (xNodes k) (yNodes h) * Φ (k, h))
          ij.2)
        ij.1 := by
  rfl

@[simp, grind =]
theorem cubatureBirthLinearMap_apply_zero_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) :
    cubatureBirthLinearMap xNodes yNodes wx wy K Φ (0, 0) = 0 := by
  rfl

@[simp, grind =]
theorem cubatureBirthLinearMap_apply_zero_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (j : Fin m) :
    cubatureBirthLinearMap xNodes yNodes wx wy K Φ (0, j.succ) = 0 := by
  rfl

@[simp, grind =]
theorem cubatureBirthLinearMap_apply_succ_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (i : Fin n) :
    cubatureBirthLinearMap xNodes yNodes wx wy K Φ (i.succ, 0) = 0 := by
  rfl

@[simp, grind =]
theorem cubatureBirthLinearMap_apply_succ_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (i : Fin n) (j : Fin m) :
    cubatureBirthLinearMap xNodes yNodes wx wy K Φ (i.succ, j.succ) =
      ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        wx k * wy h * K (xNodes i.succ) (yNodes j.succ) (xNodes k) (yNodes h) * Φ (k, h) := by
  rfl

/-- The cubature and differentiation-matrix mortality/boundary operator
$\tilde{M}_{n,m} : X_{n,m} \to_{\mathbb{R}} X_{n,m}$ from Section 4.1 (lines 295–307),
approximating boundary integrals by tensor-product cubature `(wx, wy)` and collocated partial
derivatives by `Lagrange.derivMatrix`. -/
noncomputable def cubatureMortalityLinearMap {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) :
    DiscreteGrid n m →ₗ[ℝ] DiscreteGrid n m where
  toFun Φ ij :=
    Fin.cases
      (Φ (0, ij.2) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        wx k * wy h * β (yNodes ij.2) (xNodes k) (yNodes h) * Φ (k, h))
      (fun i' ↦ Fin.cases
        (Φ (i'.succ, 0) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
          wx k * wy h * α (xNodes i'.succ) (xNodes k) (yNodes h) * Φ (k, h))
        (fun j' ↦
          a (xNodes i'.succ) (yNodes j'.succ) *
            (∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i'.succ k *
              b (xNodes k) (yNodes j'.succ) * Φ (k, j'.succ)) +
          c (xNodes i'.succ) (yNodes j'.succ) *
            (∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j'.succ h *
              d (xNodes i'.succ) (yNodes h) * Φ (i'.succ, h)) +
          μ (xNodes i'.succ) (yNodes j'.succ) * Φ (i'.succ, j'.succ))
        ij.2)
      ij.1
  map_add' Φ₁ Φ₂ := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.cases_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.cases_succ, Fin.cases_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      · simp only [Fin.cases_succ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
  map_smul' r Φ := by
    ext ⟨i, j⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : (∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
            wx k * wy h * β (yNodes j) (xNodes k) (yNodes h) * (r * Φ (k, h))) =
          r * ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
            wx k * wy h * β (yNodes j) (xNodes k) (yNodes h) * Φ (k, h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ ↦ by ring
      rw [hsum]
      ring
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.cases_succ, Fin.cases_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
              wx k * wy h * α (xNodes i'.succ) (xNodes k) (yNodes h) * (r * Φ (k, h))) =
            r * ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
              wx k * wy h * α (xNodes i'.succ) (xNodes k) (yNodes h) * Φ (k, h) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ ↦ by ring
        rw [hsum]
        ring
      · simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hx : (∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i'.succ k *
              b (xNodes k) (yNodes j'.succ) * (r * Φ (k, j'.succ))) =
            r * ∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i'.succ k *
              b (xNodes k) (yNodes j'.succ) * Φ (k, j'.succ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hy : (∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j'.succ h *
              d (xNodes i'.succ) (yNodes h) * (r * Φ (i'.succ, h))) =
            r * ∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j'.succ h *
              d (xNodes i'.succ) (yNodes h) * Φ (i'.succ, h) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hx, hy]
        ring

/-- Definitional expansion of `cubatureMortalityLinearMap`. -/
theorem cubatureMortalityLinearMap_def {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β Φ = fun ij ↦
      Fin.cases
        (Φ (0, ij.2) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
          wx k * wy h * β (yNodes ij.2) (xNodes k) (yNodes h) * Φ (k, h))
        (fun i' ↦ Fin.cases
          (Φ (i'.succ, 0) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
            wx k * wy h * α (xNodes i'.succ) (xNodes k) (yNodes h) * Φ (k, h))
          (fun j' ↦
            a (xNodes i'.succ) (yNodes j'.succ) *
              (∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i'.succ k *
                b (xNodes k) (yNodes j'.succ) * Φ (k, j'.succ)) +
            c (xNodes i'.succ) (yNodes j'.succ) *
              (∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j'.succ h *
                d (xNodes i'.succ) (yNodes h) * Φ (i'.succ, h)) +
            μ (xNodes i'.succ) (yNodes j'.succ) * Φ (i'.succ, j'.succ))
          ij.2)
        ij.1 := by
  rfl

@[simp, grind =]
theorem cubatureMortalityLinearMap_apply_zero_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β Φ (0, 0) =
      Φ (0, 0) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        wx k * wy h * β (yNodes 0) (xNodes k) (yNodes h) * Φ (k, h) := by
  rfl

@[simp, grind =]
theorem cubatureMortalityLinearMap_apply_zero_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (j : Fin m) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β Φ (0, j.succ) =
      Φ (0, j.succ) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        wx k * wy h * β (yNodes j.succ) (xNodes k) (yNodes h) * Φ (k, h) := by
  rfl

@[simp, grind =]
theorem cubatureMortalityLinearMap_apply_succ_zero {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (i : Fin n) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β Φ (i.succ, 0) =
      Φ (i.succ, 0) - ∑ k : Fin (n + 1), ∑ h : Fin (m + 1),
        wx k * wy h * α (xNodes i.succ) (xNodes k) (yNodes h) * Φ (k, h) := by
  rfl

@[simp, grind =]
theorem cubatureMortalityLinearMap_apply_succ_succ {n m : ℕ} (xNodes : Fin (n + 1) → ℝ)
    (yNodes : Fin (m + 1) → ℝ) (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ) (Φ : DiscreteGrid n m) (i : Fin n) (j : Fin m) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β Φ (i.succ, j.succ) =
      a (xNodes i.succ) (yNodes j.succ) *
        (∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i.succ k *
          b (xNodes k) (yNodes j.succ) * Φ (k, j.succ)) +
      c (xNodes i.succ) (yNodes j.succ) *
        (∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j.succ h *
          d (xNodes i.succ) (yNodes h) * Φ (i.succ, h)) +
      μ (xNodes i.succ) (yNodes j.succ) * Φ (i.succ, j.succ) := by
  rfl

/-- Exactness of the tensor-product quadrature rule `(wx, wy)` on all Lagrange basis products
`κ(ξ, σ) * ℓ_{x,k}(ξ) * ℓ_{y,h}(σ)` over `[x₀, xBar] × [y₀, yBar]`. -/
def CubatureExactOnBasis (x₀ xBar y₀ yBar : ℝ) {n m : ℕ}
    (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ)
    (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ) (κ : ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : Fin (n + 1)) (h : Fin (m + 1)),
    ∑ p : Fin (n + 1), ∑ q : Fin (m + 1),
      wx p * wy q * κ (xNodes p) (yNodes q) *
        ((Lagrange.basis Finset.univ xNodes k).eval (xNodes p) *
          (Lagrange.basis Finset.univ yNodes h).eval (yNodes q)) =
      ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar,
        κ ξ σ * ((Lagrange.basis Finset.univ xNodes k).eval ξ *
          (Lagrange.basis Finset.univ yNodes h).eval σ)

/-- Definitional expansion of `CubatureExactOnBasis`. -/
theorem cubatureExactOnBasis_def (x₀ xBar y₀ yBar : ℝ) {n m : ℕ}
    (xNodes : Fin (n + 1) → ℝ) (yNodes : Fin (m + 1) → ℝ)
    (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ) (κ : ℝ → ℝ → ℝ) :
    CubatureExactOnBasis x₀ xBar y₀ yBar xNodes yNodes wx wy κ =
      (∀ (k : Fin (n + 1)) (h : Fin (m + 1)),
        ∑ p : Fin (n + 1), ∑ q : Fin (m + 1),
          wx p * wy q * κ (xNodes p) (yNodes q) *
            ((Lagrange.basis Finset.univ xNodes k).eval (xNodes p) *
              (Lagrange.basis Finset.univ yNodes h).eval (yNodes q)) =
          ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar,
            κ ξ σ * ((Lagrange.basis Finset.univ xNodes k).eval ξ *
              (Lagrange.basis Finset.univ yNodes h).eval σ)) := by
  rfl

@[simp, grind =]
theorem cubatureExactOnBasis_iff {x₀ xBar y₀ yBar : ℝ} {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    {wx : Fin (n + 1) → ℝ} {wy : Fin (m + 1) → ℝ} {κ : ℝ → ℝ → ℝ} :
    CubatureExactOnBasis x₀ xBar y₀ yBar xNodes yNodes wx wy κ ↔
      ∀ (k : Fin (n + 1)) (h : Fin (m + 1)),
        ∑ p : Fin (n + 1), ∑ q : Fin (m + 1),
          wx p * wy q * κ (xNodes p) (yNodes q) *
            ((Lagrange.basis Finset.univ xNodes k).eval (xNodes p) *
              (Lagrange.basis Finset.univ yNodes h).eval (yNodes q)) =
          ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar,
            κ ξ σ * ((Lagrange.basis Finset.univ xNodes k).eval ξ *
              (Lagrange.basis Finset.univ yNodes h).eval σ) := by
  rfl

/-- For injective nodes `xNodes` and `yNodes`, `CubatureExactOnBasis` reduces via Kronecker-delta
cardinal interpolation to `wx k * wy h * κ (xNodes k) (yNodes h) = ∫ ...`. -/
theorem cubatureExactOnBasis_iff_weight_mul {x₀ xBar y₀ yBar : ℝ} {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ) (κ : ℝ → ℝ → ℝ) :
    CubatureExactOnBasis x₀ xBar y₀ yBar xNodes yNodes wx wy κ ↔
      ∀ (k : Fin (n + 1)) (h : Fin (m + 1)),
        wx k * wy h * κ (xNodes k) (yNodes h) =
          ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar,
            κ ξ σ * ((Lagrange.basis Finset.univ xNodes k).eval ξ *
              (Lagrange.basis Finset.univ yNodes h).eval σ) := by
  rw [cubatureExactOnBasis_iff]
  refine forall₂_congr fun k h ↦ ?_
  have hsum : (∑ p : Fin (n + 1), ∑ q : Fin (m + 1),
        wx p * wy q * κ (xNodes p) (yNodes q) *
          ((Lagrange.basis Finset.univ xNodes k).eval (xNodes p) *
            (Lagrange.basis Finset.univ yNodes h).eval (yNodes q))) =
      wx k * wy h * κ (xNodes k) (yNodes h) := by
    rw [Finset.sum_eq_single k, Finset.sum_eq_single h]
    · rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k),
        Lagrange.eval_basis_self hy.injOn (Finset.mem_univ h), mul_one, mul_one]
    · intro q _ hqh
      rw [Lagrange.eval_basis_of_ne hqh.symm (Finset.mem_univ q), mul_zero, mul_zero]
    · intro hh; exact False.elim (hh (Finset.mem_univ h))
    · intro p _ hpk
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Lagrange.eval_basis_of_ne hpk.symm (Finset.mem_univ p), zero_mul, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsum]

private lemma cubature_eq_doubleIntegral_bivarInterpolate {x₀ xBar y₀ yBar : ℝ} {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    {wx : Fin (n + 1) → ℝ} {wy : Fin (m + 1) → ℝ} {κ : ℝ → ℝ → ℝ}
    (hκ : KernelDoubleIntegrable x₀ xBar y₀ yBar κ)
    (hexact : CubatureExactOnBasis x₀ xBar y₀ yBar xNodes yNodes wx wy κ)
    (Φ : DiscreteGrid n m) :
    (∑ k : Fin (n + 1), ∑ h : Fin (m + 1), wx k * wy h * κ (xNodes k) (yNodes h) * Φ (k, h)) =
      ∫ ξ in x₀..xBar, ∫ σ in y₀..yBar, κ ξ σ * bivarInterpolate xNodes yNodes Φ (ξ, σ) := by
  rw [doubleIntegral_bivarInterpolate xNodes yNodes hκ Φ]
  have hw := (cubatureExactOnBasis_iff_weight_mul hx hy wx wy κ).mp hexact
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [hw k h]

/-- **Exactness of $\tilde{B}_{n,m} = B_{n,m}$**: when `xNodes`, `yNodes` are injective and the
tensor-product quadrature `(wx, wy)` integrates `K(x_i, y_j, ·, ·) * ℓ_{x,k} * ℓ_{y,h}` exactly for
all `1 ≤ i ≤ n, 1 ≤ j ≤ m`, `cubatureBirthLinearMap` coincides identically with
`collocBirthLinearMap`. -/
theorem cubatureBirthLinearMap_eq_collocBirthLinearMap {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hK : ∀ (i : Fin n) (j : Fin m),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (K (xNodes i.succ) (yNodes j.succ)))
    (hexact : ∀ (i : Fin n) (j : Fin m),
      CubatureExactOnBasis (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        xNodes yNodes wx wy (K (xNodes i.succ) (yNodes j.succ))) :
    cubatureBirthLinearMap xNodes yNodes wx wy K =
      collocBirthLinearMap xNodes yNodes K hK := by
  refine LinearMap.ext fun Φ ↦ funext fun ⟨i, j⟩ ↦ ?_
  refine Fin.cases rfl (fun i' ↦ ?_) i
  refine Fin.cases rfl (fun j' ↦ ?_) j
  rw [cubatureBirthLinearMap_apply_succ_succ, collocBirthLinearMap_apply_succ_succ,
    twoStructBirthOp_apply]
  exact cubature_eq_doubleIntegral_bivarInterpolate hx hy (hK i' j') (hexact i' j') Φ

/-- **Exactness of $\tilde{M}_{n,m} = M_{n,m}$**: when `xNodes`, `yNodes` are injective, the
quadrature `(wx, wy)` integrates the boundary kernel Lagrange basis products exactly, and the
drift weights satisfy `b(x, y) = b(xNodes 0, y)` (independent of `x`) and
`d(x, y) = d(x, yNodes 0)` (independent of `y`), `cubatureMortalityLinearMap` coincides
identically with `collocMortalityLinearMap`. -/
theorem cubatureMortalityLinearMap_eq_collocMortalityLinearMap {n m : ℕ}
    {xNodes : Fin (n + 1) → ℝ} {yNodes : Fin (m + 1) → ℝ}
    (hx : Function.Injective xNodes) (hy : Function.Injective yNodes)
    (wx : Fin (n + 1) → ℝ) (wy : Fin (m + 1) → ℝ)
    (a b c d μ : ℝ → ℝ → ℝ) (α β : ℝ → ℝ → ℝ → ℝ)
    (hb : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun x ↦ b x (yNodes j.succ)) (xNodes i.succ))
    (hd : ∀ (i : Fin n) (j : Fin m),
      DifferentiableAt ℝ (fun y ↦ d (xNodes i.succ) y) (yNodes j.succ))
    (hα : ∀ (i : Fin n),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (α (xNodes i.succ)))
    (hβ : ∀ (j : Fin (m + 1)),
      KernelDoubleIntegrable (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        (β (yNodes j)))
    (hexactα : ∀ (i : Fin n),
      CubatureExactOnBasis (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        xNodes yNodes wx wy (α (xNodes i.succ)))
    (hexactβ : ∀ (j : Fin (m + 1)),
      CubatureExactOnBasis (xNodes 0) (xNodes (Fin.last n)) (yNodes 0) (yNodes (Fin.last m))
        xNodes yNodes wx wy (β (yNodes j)))
    (hb_const : ∀ x y : ℝ, b x y = b (xNodes 0) y)
    (hd_const : ∀ x y : ℝ, d x y = d x (yNodes 0)) :
    cubatureMortalityLinearMap xNodes yNodes wx wy a b c d μ α β =
      collocMortalityLinearMap xNodes yNodes a b c d μ α β hb hd hα hβ := by
  refine LinearMap.ext fun Φ ↦ funext fun ⟨i, j⟩ ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [cubatureMortalityLinearMap_apply_zero_zero, collocMortalityLinearMap_apply_zero_zero,
        twoStructBoundaryX_apply, cubature_eq_doubleIntegral_bivarInterpolate hx hy (hβ 0)
          (hexactβ 0) Φ]
    · rw [cubatureMortalityLinearMap_apply_zero_succ, collocMortalityLinearMap_apply_zero_succ,
        twoStructBoundaryX_apply, cubature_eq_doubleIntegral_bivarInterpolate hx hy (hβ j'.succ)
          (hexactβ j'.succ) Φ]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [cubatureMortalityLinearMap_apply_succ_zero, collocMortalityLinearMap_apply_succ_zero,
        twoStructBoundaryY_apply, cubature_eq_doubleIntegral_bivarInterpolate hx hy (hα i')
          (hexactα i') Φ]
    · rw [cubatureMortalityLinearMap_apply_succ_succ, collocMortalityLinearMap_apply_succ_succ,
        twoStructMortalityOp_apply, bivarInterpolate_nodes hx hy Φ i'.succ j'.succ]
      have hbx : (fun x ↦ b x (yNodes j'.succ) *
            bivarInterpolate xNodes yNodes Φ (x, yNodes j'.succ)) =
          fun x ↦ b (xNodes 0) (yNodes j'.succ) *
            bivarInterpolate xNodes yNodes Φ (x, yNodes j'.succ) :=
        funext fun x ↦ by rw [hb_const x (yNodes j'.succ)]
      have hdy : (fun y ↦ d (xNodes i'.succ) y *
            bivarInterpolate xNodes yNodes Φ (xNodes i'.succ, y)) =
          fun y ↦ d (xNodes i'.succ) (yNodes 0) *
            bivarInterpolate xNodes yNodes Φ (xNodes i'.succ, y) :=
        funext fun y ↦ by rw [hd_const (xNodes i'.succ) y]
      have hderivx : deriv (fun x ↦ b x (yNodes j'.succ) *
            bivarInterpolate xNodes yNodes Φ (x, yNodes j'.succ)) (xNodes i'.succ) =
          ∑ k : Fin (n + 1), Lagrange.derivMatrix xNodes i'.succ k *
            b (xNodes k) (yNodes j'.succ) * Φ (k, j'.succ) := by
        rw [hbx, deriv_const_mul_field,
          deriv_fst_bivarInterpolate_node xNodes hy Φ i'.succ j'.succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hb_const (xNodes k) (yNodes j'.succ)]
        ring
      have hderivy : deriv (fun y ↦ d (xNodes i'.succ) y *
            bivarInterpolate xNodes yNodes Φ (xNodes i'.succ, y)) (yNodes j'.succ) =
          ∑ h : Fin (m + 1), Lagrange.derivMatrix yNodes j'.succ h *
            d (xNodes i'.succ) (yNodes h) * Φ (i'.succ, h) := by
        rw [hdy, deriv_const_mul_field,
          deriv_snd_bivarInterpolate_node hx yNodes Φ i'.succ j'.succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hd_const (xNodes i'.succ) (yNodes h)]
        ring
      rw [hderivx, hderivy]

end Papers.arxiv_2109_03206

end
