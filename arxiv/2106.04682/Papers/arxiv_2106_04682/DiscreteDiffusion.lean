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

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2106_04682.GraphDiffusion
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Discrete Diffusion Kernels, Walsh Spectrum, and Discrete Universality

Formalization of the multi-coordinate discrete diffusion kernel (Section 4.2, Eq. 4.7–4.8) and
discrete kernel universality (Section 4.4, Proposition 2 and Eq. 4.13–4.17) from *Bayesian
Optimization over Hybrid Spaces* (`arXiv:2106.04682v1`), building on
`Papers.arxiv_2106_04682.GraphDiffusion` under standard Lean axioms:

1. **Multi-coordinate discrete diffusion kernel (`Eq. (4.7)–(4.8)`, lines 61–65)**:
   normalized constant-time product kernel `Papers.arxiv_2106_04682.discreteDiffusionKernel`,
   its binary specialization (`Papers.arxiv_2106_04682.discreteDiffusionKernel_bool_apply`), exact
   proportionality to the Kronecker product of 1-dimensional graph diffusion matrices
   `exp (-β_i • L(K_{C_i}))`
   (`Papers.arxiv_2106_04682.discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix`), and
   strict positive definiteness for all `β : Fin m → ℝ`
   (`Papers.arxiv_2106_04682.discreteDiffusionKernel_posDef`).
2. **Walsh–Hadamard spectral expansion and discrete universality (`Proposition 2`, line 129, and
   `Eq. (4.13)–(4.17)`, lines 136–153)**:
   Laplacian eigenvector identity on the hypercube `SimpleGraph.hypercubeGraph m`
   (`Papers.arxiv_2106_04682.lapMatrix_mulVec_walshVec`), exact normalized Walsh–Hadamard
   expansion (`Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`),
   RKHS reproducing inner-product identity
   (`Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_rkhs_inner`), exact finite
   discrete universality characterization
   (`Papers.arxiv_2106_04682.isUniversalKernel_iff_forall_exists_linearCombination`), universality
   of `graphDiffusionMatrix G β` and `discreteDiffusionKernel β` on arbitrary finite discrete spaces
   and `{0, 1}^m`, and the Walsh span equality
   (`Papers.arxiv_2106_04682.span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec`).
3. **Source erratum witness (`Eq. (4.15)–(4.17)`, lines 148–153)**:
   exact counterexample on `Fin m → Bool` (`1 ≤ m`) for every `β : ℝ` recording the missing
   `2⁻ᵐ` normalization factor in the source paper's Walsh spectral expansion
   (`Papers.arxiv_2106_04682.unnormalized_walsh_diffusion_erratum`).

## Main declarations

* `Papers.arxiv_2106_04682.discreteDiffusionKernel`
* `Papers.arxiv_2106_04682.discreteDiffusionKernel_def`
* `Papers.arxiv_2106_04682.discreteDiffusionKernel_self`
* `Papers.arxiv_2106_04682.discreteDiffusionKernel_bool_apply`
* `Papers.arxiv_2106_04682.discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix`
* `Papers.arxiv_2106_04682.discreteDiffusionKernel_posDef`
* `Papers.arxiv_2106_04682.lapMatrix_mulVec_walshVec`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`
* `Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_rkhs_inner`
* `Papers.arxiv_2106_04682.unnormalized_walsh_diffusion_erratum`
* `Papers.arxiv_2106_04682.isUniversalKernel_iff_forall_exists_linearCombination`
* `Papers.arxiv_2106_04682.isUniversalKernel_graphDiffusionMatrix`
* `Papers.arxiv_2106_04682.span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec`
* `Papers.arxiv_2106_04682.isUniversalKernel_discreteDiffusionKernel`
* `Papers.arxiv_2106_04682.isUniversalKernel_discreteDiffusionKernel_bool`
* `Papers.arxiv_2106_04682.exists_coeffs_eq_linearCombination_discreteDiffusionKernel`

## Source correspondence

* `files/technical_section.tex` (`arXiv:2106.04682v1`):
  - Eq. (4.7) line 61: `Papers.arxiv_2106_04682.discreteDiffusionKernel_bool_apply`.
  - Eq. (4.8) line 65:
    `Papers.arxiv_2106_04682.discreteDiffusionKernel`,
    `Papers.arxiv_2106_04682.discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix`,
    `Papers.arxiv_2106_04682.discreteDiffusionKernel_posDef`.
  - Proposition 2 (lines 129–132) and Eq. (4.13)–(4.17) (lines 136–153):
    `Papers.arxiv_2106_04682.lapMatrix_mulVec_walshVec`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum`,
    `Papers.arxiv_2106_04682.graphDiffusionMatrix_hypercubeGraph_rkhs_inner`,
    `Papers.arxiv_2106_04682.unnormalized_walsh_diffusion_erratum`,
    `Papers.arxiv_2106_04682.isUniversalKernel_iff_forall_exists_linearCombination`,
    `Papers.arxiv_2106_04682.isUniversalKernel_graphDiffusionMatrix`,
    `Papers.arxiv_2106_04682.span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec`,
    `Papers.arxiv_2106_04682.isUniversalKernel_discreteDiffusionKernel`,
    `Papers.arxiv_2106_04682.isUniversalKernel_discreteDiffusionKernel_bool`,
    `Papers.arxiv_2106_04682.exists_coeffs_eq_linearCombination_discreteDiffusionKernel`.

## Formalization Notes

* Eq. (4.15)–(4.17) (`files/technical_section.tex:148-154`) omit the `2⁻ᵐ` eigenvector
  normalization factor in the Walsh–Hadamard expansion of `exp (-β • L(Q_m))`; witnessed for all
  `1 ≤ m` and `β : ℝ` by `Papers.arxiv_2106_04682.unnormalized_walsh_diffusion_erratum`.
-/

public section

namespace Papers.arxiv_2106_04682

open Finset Matrix NormedSpace SimpleGraph
open scoped InnerProductSpace Kronecker Matrix.Norms.Operator

/-! ### 1. Multi-Coordinate Normalized Discrete Diffusion Kernel -/

section MultiCoordDiscreteKernel

/-- Closed-form multi-coordinate discrete diffusion kernel (`Eq. (4.8)`):
`k(x_d, x_d') = ∏ i, ((1 - exp (-C_i * β_i)) / (1 + (C_i - 1) * exp (-C_i * β_i))) ^ δ(x_i, x_i')`.
-/
noncomputable def discreteDiffusionKernel {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (x y : ∀ i, α i) : ℝ :=
  ∏ i : Fin m,
    if x i = y i then 1
    else
      (1 - Real.exp (-(Fintype.card (α i) : ℝ) * β i)) /
        (1 + ((Fintype.card (α i) : ℝ) - 1) * Real.exp (-(Fintype.card (α i) : ℝ) * β i))

/-- Definitional unfolding of `Papers.arxiv_2106_04682.discreteDiffusionKernel`. -/
theorem discreteDiffusionKernel_def {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (x y : ∀ i, α i) :
    discreteDiffusionKernel β x y =
      ∏ i : Fin m,
        if x i = y i then 1
        else
          (1 - Real.exp (-(Fintype.card (α i) : ℝ) * β i)) /
            (1 + ((Fintype.card (α i) : ℝ) - 1) * Real.exp (-(Fintype.card (α i) : ℝ) * β i)) := by
  unfold discreteDiffusionKernel
  rfl

/-- Diagonal normalization: `Papers.arxiv_2106_04682.discreteDiffusionKernel β x x = 1`. -/
@[simp]
theorem discreteDiffusionKernel_self {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (β : Fin m → ℝ) (x : ∀ i, α i) :
    discreteDiffusionKernel β x x = 1 := by
  simp [discreteDiffusionKernel_def]

/-- Binary specialization (`Eq. (4.7)`) of `Papers.arxiv_2106_04682.discreteDiffusionKernel`
on `{0, 1}^m` (`Fin m → Bool`). -/
theorem discreteDiffusionKernel_bool_apply {m : ℕ} (β : Fin m → ℝ) (x y : Fin m → Bool) :
    discreteDiffusionKernel β x y =
      ∏ i : Fin m, if x i = y i then 1 else (1 - Real.exp (-2 * β i)) / (1 + Real.exp (-2 * β i))
        := by
  rw [discreteDiffusionKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i
  · simp [h]
  · simp [h]; norm_num

/-- Exact proportionality between `Papers.arxiv_2106_04682.discreteDiffusionKernel β` and the
Kronecker product of the 1-dimensional graph diffusion matrices `exp (-β_i • L(K_{C_i}))` for all
`β : Fin m → ℝ`. -/
theorem discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (β : Fin m → ℝ) (x y : ∀ i, α i) :
    discreteDiffusionKernel β x y =
      (∏ i : Fin m,
        (Fintype.card (α i) : ℝ) /
          (1 + ((Fintype.card (α i) : ℝ) - 1) * Real.exp (-(Fintype.card (α i) : ℝ) * β i))) *
      ∏ i : Fin m, graphDiffusionMatrix (⊤ : SimpleGraph (α i)) (β i) (x i) (y i) := by
  rw [discreteDiffusionKernel_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [graphDiffusionMatrix_top_apply (β i) (x i) (y i)]
  have hc_pos : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hc1 : (0 : ℝ) ≤ (Fintype.card (α i) : ℝ) - 1 := by
    have hge : (1 : ℝ) ≤ (Fintype.card (α i) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    linarith
  have hden_pos : 0 < 1 + ((Fintype.card (α i) : ℝ) - 1) *
      Real.exp (-(Fintype.card (α i) : ℝ) * β i) := by
    positivity
  by_cases hxy : x i = y i
  · simp only [hxy, ↓reduceIte]
    field_simp [hc_pos.ne', hden_pos.ne']
  · simp only [hxy, ↓reduceIte]
    field_simp [hc_pos.ne', hden_pos.ne']

private lemma posDef_finPi_prod {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)]
    {k : ∀ i, Matrix (α i) (α i) ℝ} (hk : ∀ i, (k i).PosDef) :
    (Matrix.of fun x y : ∀ i, α i ↦ ∏ i, k i (x i) (y i)).PosDef := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  induction m with
  | zero =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext x y; rfl, fun v hv ↦ ?_⟩
    have hv0 : v default ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by rw [Unique.eq_default x]; exact h0)
    have hdot : star v ⬝ᵥ (Matrix.of fun x y : ∀ i : Fin 0, α i ↦
        ∏ i : Fin 0, k i (x i) (y i)) *ᵥ v = v default * v default := by
      simp [dotProduct, Matrix.mulVec]
    rw [hdot]
    exact mul_self_pos.mpr hv0
  | succ m ih =>
    let e : (∀ i : Fin (m + 1), α i) ≃ α 0 × ∀ j : Fin m, α j.succ :=
      { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ funext (Fin.cases (Fin.cons_zero _ _) (fun j ↦ Fin.cons_succ _ _ j))
        right_inv := fun ⟨p₁, p₂⟩ ↦
          Prod.ext (Fin.cons_zero p₁ p₂) (funext fun j ↦ Fin.cons_succ p₁ p₂ j) }
    let M₀ : Matrix (α 0) (α 0) ℝ := k 0
    let M₁ : Matrix (∀ j : Fin m, α j.succ) (∀ j : Fin m, α j.succ) ℝ :=
      Matrix.of fun p q ↦ ∏ j : Fin m, k j.succ (p j) (q j)
    have hM₀ : M₀.PosDef := hk 0
    have hM₁ : M₁.PosDef := ih (fun j ↦ hk j.succ)
    have hkron : (M₀ ⊗ₖ M₁).PosDef := hM₀.kronecker hM₁
    have hsub := hkron.submatrix e.injective
    have heq : Matrix.submatrix (M₀ ⊗ₖ M₁) e e =
        Matrix.of fun x y : ∀ i : Fin (m + 1), α i ↦ ∏ i, k i (x i) (y i) := by
      ext x y
      simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, M₀, M₁, Fin.prod_univ_succ, e]
    exact heq ▸ hsub

/-- For every `β : Fin m → ℝ`, the closed-form discrete diffusion kernel
`Papers.arxiv_2106_04682.discreteDiffusionKernel β` is strictly positive definite on
`∀ i, α i`. -/
theorem discreteDiffusionKernel_posDef {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (β : Fin m → ℝ) :
    Matrix.PosDef (discreteDiffusionKernel (α := α) β) := by
  let k : ∀ i : Fin m, Matrix (α i) (α i) ℝ := fun i ↦
    ((Fintype.card (α i) : ℝ) /
      (1 + ((Fintype.card (α i) : ℝ) - 1) * Real.exp (-(Fintype.card (α i) : ℝ) * β i))) •
      graphDiffusionMatrix (⊤ : SimpleGraph (α i)) (β i)
  have hk_pd : ∀ i : Fin m, (k i).PosDef := fun i ↦ by
    have hc_pos : (0 : ℝ) < (Fintype.card (α i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hc1 : (0 : ℝ) ≤ (Fintype.card (α i) : ℝ) - 1 := by
      have hge : (1 : ℝ) ≤ (Fintype.card (α i) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
      linarith
    have hden_pos : 0 < 1 + ((Fintype.card (α i) : ℝ) - 1) *
        Real.exp (-(Fintype.card (α i) : ℝ) * β i) := by
      positivity
    exact (graphDiffusionMatrix_posDef (⊤ : SimpleGraph (α i)) (β i)).smul
      (div_pos hc_pos hden_pos)
  have heq : Matrix.of (discreteDiffusionKernel (α := α) β) =
      Matrix.of fun x y : ∀ i, α i ↦ ∏ i, k i (x i) (y i) := by
    ext x y
    simp only [Matrix.of_apply, k, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    exact discreteDiffusionKernel_eq_mul_prod_graphDiffusionMatrix β x y
  have hpd : (Matrix.of (discreteDiffusionKernel (α := α) β)).PosDef :=
    heq ▸ posDef_finPi_prod hk_pd
  exact hpd

end MultiCoordDiscreteKernel

/-! ### 2. Walsh Spectral Decomposition and Discrete Kernel Universality -/

section WalshAndUniversality

/-- Eigenvector equation for the hypercube graph Laplacian `(hypercubeGraph m).lapMatrix ℝ` on
the Walsh–Hadamard character vectors `SimpleGraph.walshVec w` with eigenvalue `2 * |w|`. -/
theorem lapMatrix_mulVec_walshVec (m : ℕ) (w : Fin m → Bool) :
    (SimpleGraph.hypercubeGraph m).lapMatrix ℝ *ᵥ SimpleGraph.walshVec w =
      (2 * (SimpleGraph.hammingWeightBool w : ℝ)) • SimpleGraph.walshVec w := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec,
    (SimpleGraph.isRegularOfDegree_hypercubeGraph m).degMatrix_eq ℝ,
    SimpleGraph.adjMatrix_mulVec_walshVec w]
  ext x
  simp only [Pi.sub_apply, Matrix.natCast_mulVec, smul_eq_mul, Pi.smul_apply]
  ring

/-- Exact normalized Walsh–Hadamard spectral expansion (`Eq. (4.15)–(4.16)`) of the hypercube
diffusion matrix `exp (-β • L(Q_m))`:
`k(x, y) = 2⁻ᵐ ∑ w, walshVec w x * exp (-β * (2 * |w|)) * walshVec w y`. -/
theorem graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum (m : ℕ) (β : ℝ)
    (x y : Fin m → Bool) :
    graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x y =
      ((2 : ℝ) ^ m)⁻¹ * ∑ w : Fin m → Bool,
        SimpleGraph.walshVec w x *
          Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
          SimpleGraph.walshVec w y := by
  let V := Fin m → Bool
  let U : Matrix V V ℝ := Matrix.of fun v w ↦ ⇑(SimpleGraph.walshBasis m w) v
  have hU_orth : Uᵀ * U = (1 : Matrix V V ℝ) := by
    ext w₁ w₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hin := orthonormal_iff_ite.mp (SimpleGraph.walshBasis m).orthonormal w₁ w₂
    simpa [U, Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      mul_comm] using hin
  have hdet : U.det * U.det = 1 := by
    calc U.det * U.det = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = 1 := by rw [hU_orth, Matrix.det_one]
  have hU_unit : IsUnit U := U.isUnit_iff_isUnit_det.mpr ⟨⟨U.det, U.det, hdet, hdet⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU_orth
  let π : V → ℝ := fun w ↦ 2 * (SimpleGraph.hammingWeightBool w : ℝ)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ m) ≠ 0 := (Real.sqrt_pos.mpr hpow_pos).ne'
  have hlap_eq : (SimpleGraph.hypercubeGraph m).lapMatrix ℝ = U * Matrix.diagonal π * U⁻¹ := by
    rw [hU_inv]
    apply Matrix.toLin'.injective
    refine LinearMap.ext_on (SimpleGraph.span_walshVec_fun_eq_top m) ?_
    rintro _ ⟨w, rfl⟩
    simp only [Matrix.toLin'_apply]
    rw [lapMatrix_mulVec_walshVec m w]
    have hUt_mul : Uᵀ *ᵥ SimpleGraph.walshVec w = Real.sqrt ((2 : ℝ) ^ m) • Pi.single w 1 := by
      ext u
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      have hcol : ∀ z : V, Uᵀ u z * SimpleGraph.walshVec w z =
          (1 / Real.sqrt ((2 : ℝ) ^ m)) *
            (SimpleGraph.walshVec u z * SimpleGraph.walshVec w z) := by
        intro z
        simp only [Matrix.transpose_apply, U, Matrix.of_apply, SimpleGraph.walshBasis_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      simp_rw [hcol, ← Finset.mul_sum]
      have hdot : (∑ z : V, SimpleGraph.walshVec u z * SimpleGraph.walshVec w z) =
          SimpleGraph.walshVec u ⬝ᵥ SimpleGraph.walshVec w := rfl
      rw [hdot, SimpleGraph.dotProduct_walshVec]
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte, mul_one, one_div]
        calc (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (2 : ℝ) ^ m
            = (Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
                (Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ m)) := by
              rw [Real.mul_self_sqrt hpow_pos.le]
          _ = Real.sqrt ((2 : ℝ) ^ m) := inv_mul_cancel_left₀ hsqrt_ne _
      · simp [huw]
    have hsingle : Pi.single w (π w) = π w • Pi.single w (1 : ℝ) := by
      ext j
      by_cases hj : j = w <;> simp [hj]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt_mul,
      Matrix.mulVec_smul, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_smul, hsingle,
      Matrix.mulVec_smul]
    ext v
    have hUcol : (U *ᵥ Pi.single w 1) v = ⇑(SimpleGraph.walshBasis m w) v := by
      rw [Matrix.mulVec_single_one]
      rfl
    simp only [Pi.smul_apply, smul_eq_mul, hUcol, SimpleGraph.walshBasis_apply,
      WithLp.ofLp_smul]
    dsimp only [π]
    calc (2 * (SimpleGraph.hammingWeightBool w : ℝ)) * SimpleGraph.walshVec w v
        = (2 * (SimpleGraph.hammingWeightBool w : ℝ)) *
            ((Real.sqrt ((2 : ℝ) ^ m) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) *
              SimpleGraph.walshVec w v) := by
          rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = Real.sqrt ((2 : ℝ) ^ m) *
            ((2 * (SimpleGraph.hammingWeightBool w : ℝ)) *
              (1 / Real.sqrt ((2 : ℝ) ^ m) * SimpleGraph.walshVec w v)) := by
          rw [one_div]; ring
  have hneg : (-β) • (SimpleGraph.hypercubeGraph m).lapMatrix ℝ =
      U * Matrix.diagonal (fun w ↦ -β * π w) * U⁻¹ := by
    rw [hlap_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [graphDiffusionMatrix_def, hneg, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv,
    Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U, Matrix.of_apply, Pi.exp_def,
    ← Real.exp_eq_exp_ℝ, SimpleGraph.walshBasis_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ w : V,
        ((1 / Real.sqrt ((2 : ℝ) ^ m)) * SimpleGraph.walshVec w x * Real.exp (-β * π w)) *
          ((1 / Real.sqrt ((2 : ℝ) ^ m)) * SimpleGraph.walshVec w y)
      = ∑ w : V, ((2 : ℝ) ^ m)⁻¹ *
          (SimpleGraph.walshVec w x * Real.exp (-β * π w) * SimpleGraph.walshVec w y) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [show (1 / Real.sqrt ((2 : ℝ) ^ m)) * SimpleGraph.walshVec w x * Real.exp (-β * π w) *
              ((1 / Real.sqrt ((2 : ℝ) ^ m)) * SimpleGraph.walshVec w y) =
              ((1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m))) *
              (SimpleGraph.walshVec w x * Real.exp (-β * π w) * SimpleGraph.walshVec w y) by ring,
            one_div_mul_one_div, Real.mul_self_sqrt hpow_pos.le, one_div]
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ w : V,
          SimpleGraph.walshVec w x * Real.exp (-β * π w) * SimpleGraph.walshVec w y := by
          rw [← Finset.mul_sum]

/-- Reproducing inner-product identity (`Eq. (4.17)`) in the scalar RKHS of
`Papers.arxiv_2106_04682.graphDiffusionMatrix (hypercubeGraph m) β` expressed in the
Walsh–Hadamard spectral expansion. -/
theorem graphDiffusionMatrix_hypercubeGraph_rkhs_inner (m : ℕ) (β : ℝ)
    (x y : Fin m → Bool) :
    let K := graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β
    let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
        (graphDiffusionMatrix_posDef (SimpleGraph.hypercubeGraph m) β).posSemidef⟩
    let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ =
      ((2 : ℝ) ^ m)⁻¹ * ∑ w : Fin m → Bool,
        SimpleGraph.walshVec w x *
          Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
          SimpleGraph.walshVec w y := by
  intro K _ H
  dsimp only [K, H]
  have happly : TauCeti.positiveDefiniteKernelOperator
      (graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β) y x (1 : ℝ) =
      graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β y x * (1 : ℝ) :=
    TauCeti.positiveDefiniteKernelOperator_apply _ y x (1 : ℝ)
  rw [← RKHS.kernel_inner _ y x (1 : ℝ) 1, RKHS.OfKernel.kernel_ofKernel, happly,
    mul_one, RCLike.inner_apply, conj_trivial, one_mul,
    ← (graphDiffusionMatrix_isHermitian (SimpleGraph.hypercubeGraph m) β).apply, star_trivial]
  exact graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum m β x y

/-- **Source discrepancy witness for unnormalized Walsh expansion (`Eq. (4.15)–(4.17)`)**:
omitting the `2⁻ᵐ` normalization in the Walsh–Hadamard expansion of `exp (-β • L(Q_m))` scales the
diagonal entry by `2^m > 1` for every `1 ≤ m`, `β : ℝ`, and `x : Fin m → Bool`. -/
theorem unnormalized_walsh_diffusion_erratum {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (x : Fin m → Bool) :
    (∑ w : Fin m → Bool,
      SimpleGraph.walshVec w x *
        Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
        SimpleGraph.walshVec w x) =
      (2 : ℝ) ^ m * graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x ∧
    0 < graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x ∧
    (∑ w : Fin m → Bool,
      SimpleGraph.walshVec w x *
        Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
        SimpleGraph.walshVec w x) ≠
      graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x := by
  set S : ℝ := ∑ w : Fin m → Bool,
    SimpleGraph.walshVec w x *
      Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
      SimpleGraph.walshVec w x
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiag : graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x =
      ((2 : ℝ) ^ m)⁻¹ * S :=
    graphDiffusionMatrix_hypercubeGraph_eq_walsh_sum m β x x
  have hsum : S = (2 : ℝ) ^ m * graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x := by
    rw [hdiag, mul_inv_cancel_left₀ hpow_pos.ne']
  have hterm : ∀ w : Fin m → Bool,
      SimpleGraph.walshVec w x *
        Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
        SimpleGraph.walshVec w x =
      Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) := fun w ↦ by
    calc SimpleGraph.walshVec w x *
            Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
            SimpleGraph.walshVec w x
        = (SimpleGraph.walshVec w x * SimpleGraph.walshVec w x) *
            Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) := by ring
      _ = Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) := by
          simp only [SimpleGraph.walshVec_apply, ← pow_two, ← pow_mul]
          have heven : Even (SimpleGraph.boolDot w x * 2) := ⟨SimpleGraph.boolDot w x, by ring⟩
          rw [heven.neg_one_pow, one_mul]
  have hS_pos : 0 < S := by
    change 0 < ∑ w : Fin m → Bool,
      SimpleGraph.walshVec w x *
        Real.exp (-β * (2 * (SimpleGraph.hammingWeightBool w : ℝ))) *
        SimpleGraph.walshVec w x
    simp_rw [hterm]
    exact Finset.sum_pos (fun w _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hpos : 0 < graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x := by
    rw [hdiag]
    exact mul_pos (inv_pos.mpr hpow_pos) hS_pos
  have hgt : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨hsum, hpos, fun heq ↦ ?_⟩
  have hprod : (2 : ℝ) ^ m * graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x =
      1 * graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x x := by
    rw [← hsum, heq, one_mul]
  exact hgt.ne' (mul_right_cancel₀ hpos.ne' hprod)

/-- **Exact finite discrete universality characterization (`Eq. (4.13)–(4.14)`, lines 136–144)**:
on any finite discrete topological space `X`, a kernel `k : X → X → ℝ` is universal in the sense
of `TauCeti.IsUniversalKernel` if and only if every function `f : X → ℝ` is a finite linear
combination of kernel sections `k x`. -/
theorem isUniversalKernel_iff_forall_exists_linearCombination {X : Type*} [Fintype X]
    [TopologicalSpace X] [DiscreteTopology X] (k : X → X → ℝ) :
    TauCeti.IsUniversalKernel k ↔
      ∀ f : X → ℝ, ∃ a : X → ℝ, ∀ y : X, f y = ∑ x : X, a x * k x y := by
  let e : C(X, ℝ) ≃ₗ[ℝ] (X → ℝ) :=
    { toFun := fun g ↦ g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun g ↦ by ext; rfl
      right_inv := fun _ ↦ rfl }
  have : FiniteDimensional ℝ C(X, ℝ) := e.symm.finiteDimensional
  let φ : X → C(X, ℝ) := fun x ↦ ⟨k x, continuous_of_discreteTopology⟩
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {h : C(X, ℝ) | ∃ x, ⇑h = k x}
  have hset : ({h : C(X, ℝ) | ∃ x, ⇑h = k x} : Set C(X, ℝ)) = Set.range φ := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_range, φ]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, DFunLike.ext _ _ fun y ↦ (congrFun hx y).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, congrArg DFunLike.coe hx.symm⟩⟩
  have hclosed : IsClosed (S : Set C(X, ℝ)) := S.isClosed_of_finiteDimensional
  rw [TauCeti.isUniversalKernel_def]
  change Dense (S : Set C(X, ℝ)) ↔ _
  constructor
  · intro hdense f
    let g : C(X, ℝ) := ⟨f, continuous_of_discreteTopology⟩
    have hg_mem : g ∈ (S : Set C(X, ℝ)) := by
      rw [← hclosed.closure_eq]
      exact hdense g
    have hg_span : g ∈ Submodule.span ℝ (Set.range φ) := by
      simpa [S, hset] using hg_mem
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hg_span
    refine ⟨a, fun y ↦ ?_⟩
    have hay := DFunLike.congr_fun ha y
    simpa [g, φ, ContinuousMap.coe_sum, Finset.sum_apply, mul_comm] using hay.symm
  · intro hall g
    rw [hclosed.closure_eq]
    obtain ⟨a, ha⟩ := hall g
    have hg_span : g ∈ Submodule.span ℝ (Set.range φ) := by
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, ?_⟩
      ext y
      simpa [φ, ContinuousMap.coe_sum, Finset.sum_apply, mul_comm] using (ha y).symm
    simpa [S, hset] using hg_span

/-- **Universality of the graph diffusion kernel on any finite simple graph**: for every finite
simple graph `G` and bandwidth `β : ℝ`, `Papers.arxiv_2106_04682.graphDiffusionMatrix G β` is a
universal kernel on `V` with the discrete topology. -/
theorem isUniversalKernel_graphDiffusionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace V] [DiscreteTopology V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) :
    TauCeti.IsUniversalKernel (graphDiffusionMatrix G β) :=
  (graphDiffusionMatrix_posDef G β).isUniversalKernel

/-- **Walsh basis spanning identity (`Eq. (4.16)–(4.17)`, lines 155–156)**: on the `m`-dimensional
Boolean hypercube `Fin m → Bool`, the kernel sections of
`Papers.arxiv_2106_04682.graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β` span the same
subspace of pseudo-Boolean functions as the Walsh–Hadamard basis `SimpleGraph.walshVec`. -/
theorem span_graphDiffusionMatrix_hypercubeGraph_eq_span_walshVec (m : ℕ) (β : ℝ) :
    Submodule.span ℝ (Set.range (graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β)) =
      Submodule.span ℝ (Set.range (SimpleGraph.walshVec (d := m))) := by
  rw [SimpleGraph.span_walshVec_fun_eq_top m, eq_top_iff]
  intro f _
  let M : Matrix (Fin m → Bool) (Fin m → Bool) ℝ :=
    graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β
  have hunit : IsUnit M := (graphDiffusionMatrix_posDef (SimpleGraph.hypercubeGraph m) β).isUnit
  let a : (Fin m → Bool) → ℝ :=
    f ᵥ* (↑hunit.unit⁻¹ : Matrix (Fin m → Bool) (Fin m → Bool) ℝ)
  have hmul : a ᵥ* M = f := by
    dsimp [a]
    rw [Matrix.vecMul_vecMul, hunit.val_inv_mul, Matrix.vecMul_one]
  have hsum : ∑ x : Fin m → Bool,
      a x • graphDiffusionMatrix (SimpleGraph.hypercubeGraph m) β x = f := by
    ext y
    have hy := congrFun hmul y
    simpa [Matrix.vecMul, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy
  rw [← hsum]
  exact Submodule.sum_smul_mem _ _ fun x _ ↦ Submodule.subset_span ⟨x, rfl⟩

/-- **Universality of the general discrete diffusion kernel (`Proposition 2`)**: whenever each
coordinate has `Nonempty (α i)`, `Papers.arxiv_2106_04682.discreteDiffusionKernel β` is a
universal kernel on `∀ i, α i` with the discrete topology for every `β : Fin m → ℝ`. -/
theorem isUniversalKernel_discreteDiffusionKernel {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] [TopologicalSpace (∀ i, α i)]
    [DiscreteTopology (∀ i, α i)] (β : Fin m → ℝ) :
    TauCeti.IsUniversalKernel (discreteDiffusionKernel (α := α) β) :=
  (discreteDiffusionKernel_posDef (α := α) β).isUniversalKernel

/-- **Universality of the discrete diffusion kernel on `{0, 1}^m` (`Proposition 2`, line 129)**:
for every `β : Fin m → ℝ`, `Papers.arxiv_2106_04682.discreteDiffusionKernel β` is universal on
`Fin m → Bool`. -/
theorem isUniversalKernel_discreteDiffusionKernel_bool {m : ℕ}
    [TopologicalSpace (Fin m → Bool)] [DiscreteTopology (Fin m → Bool)] (β : Fin m → ℝ) :
    TauCeti.IsUniversalKernel (discreteDiffusionKernel (α := fun _ ↦ Bool) β) :=
  isUniversalKernel_discreteDiffusionKernel (α := fun _ ↦ Bool) β

/-- **Finite pseudo-Boolean / real spanning characterization (`Proposition 2`, Eq. 4.14)** of
`Papers.arxiv_2106_04682.discreteDiffusionKernel β`: every function `f : (∀ i, α i) → ℝ` (in
particular every pseudo-Boolean function on `{0, 1}^m`) is an exact finite linear combination of
kernel sections `discreteDiffusionKernel β x`. -/
theorem exists_coeffs_eq_linearCombination_discreteDiffusionKernel {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (β : Fin m → ℝ) (f : (∀ i, α i) → ℝ) :
    ∃ a : (∀ i, α i) → ℝ, ∀ y : ∀ i, α i,
      f y = ∑ x : ∀ i, α i, a x * discreteDiffusionKernel β x y := by
  let _ : TopologicalSpace (∀ i, α i) := ⊥
  have _ : DiscreteTopology (∀ i, α i) := ⟨rfl⟩
  exact (isUniversalKernel_iff_forall_exists_linearCombination
    (discreteDiffusionKernel (α := α) β)).mp
    (isUniversalKernel_discreteDiffusionKernel (α := α) β) f

end WalshAndUniversality

end Papers.arxiv_2106_04682
