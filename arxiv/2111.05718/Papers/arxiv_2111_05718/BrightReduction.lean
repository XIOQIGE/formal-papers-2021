module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.BrightKPBilinear
import Papers.arxiv_2111_05718.DeterminantCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bright Soliton Reductions and Theorem 1 for the Massive Thirring Model

This module formalizes the reduction part of Section 2.2 of Chen and Feng (`arXiv:2111.05718v1`):
dimension reduction (`q = pBar`, `qBar = p`), complex conjugate reduction (Lemma 2), and
Theorem 1 (`\label{multi-bright-sol-theorem-01}`--`\label{multi-bright-sol-theorem-02}`)
establishing the general `N`-bright soliton solution to the massive Thirring model together with
an unconditional `N = 1` non-vacuity witness.

## Main declarations

* `Papers.arxiv_2111_05718.brightTauF_shift_diag`,
  `Papers.arxiv_2111_05718.brightTauG_shift_diag`,
  `Papers.arxiv_2111_05718.brightTauF_deriv_y_eq_x`
* `Papers.arxiv_2111_05718.lemma2_bright_conjugate_reduction`
* `Papers.arxiv_2111_05718.multiBrightFStar_eq_star_multiBrightF`,
  `Papers.arxiv_2111_05718.multiBright_isMTBrightBilinear`
* `Papers.arxiv_2111_05718.theorem1_multi_bright_soliton`,
  `Papers.arxiv_2111_05718.theorem1_nonvacuous_one_bright`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Lines 413--455 -> dimension reduction (`brightTauF_shift_diag`, `brightTauG_shift_diag`,
    `brightTauF_deriv_y_eq_x`)
  - Lemma 2 (lines 458--547) -> `lemma2_bright_conjugate_reduction`
  - Theorem 1 (`\label{multi-bright-sol-theorem-01}`--`02`, lines 549--595) ->
    `theorem1_multi_bright_soliton`

## Formalization notes

* Lemma 2 states `\bar{g}_{01} = g^*_{0,-1}` at line 469 while proving
  `\bar{g}_{0,-1} = g^*_{0,1}` at lines 514--531; both conjugate identities hold and are proved
  here.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix

/-! ### 4. Dimension reduction (`q = pBar`, `qBar = p`) -/

section DimensionReduction

private lemma diagonal_mul_diagonal_apply {N : ℕ} (u v : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (diagonal u * M * diagonal v) i j = u i * M i j * v j := by
  simp [Matrix.mul_apply, diagonal_apply]

/-- Dimension-reduction shift invariance `f_{n+1, m+1} = f_{n, m}` under
`q = pBar`, `qBar = p`. -/
theorem brightTauF_shift_diag {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) :
    brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ (n + 1) (m + 1) x₁ xm₁ y₁ ym₁ =
      brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ := by
  have hdiag := det_fromBlocks_diag_conj (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁)
    (brightMatB N ν pBar p η₀ ηBar₀ m y₁ ym₁) (fun i ↦ -p i) (fun j ↦ (pBar j)⁻¹)
    (fun i ↦ neg_ne_zero.mpr (hp i)) (fun j ↦ inv_ne_zero (hpBar j))
  rw [← brightTauF_def] at hdiag; rw [← hdiag, brightTauF_def]; congr 1; ext (r | r) (c | c)
  · simp only [fromBlocks_apply₁₁, diagonal_mul_diagonal_apply, brightMatA_apply]
    rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr (hp r)) (hpBar c))]; ring
  · rfl
  · rfl
  · simp only [fromBlocks_apply₂₂, diagonal_mul_diagonal_apply, inv_inv, brightMatB_apply]
    rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr (hpBar r)) (hp c))]; ring

/-- Dimension-reduction shift relation `g_{n+1, m+1} = -g_{n, m}` under
`q = pBar`, `qBar = p`. -/
theorem brightTauG_shift_diag {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) :
    brightTauG N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ (n + 1) (m + 1) x₁ xm₁ y₁ ym₁ =
      -brightTauG N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ := by
  have hdiag := det_fromBlocks_border_diag_conj (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁)
    (brightMatB N ν pBar p η₀ ηBar₀ m y₁ ym₁) (fun i ↦ -p i) (fun j ↦ (pBar j)⁻¹)
    (fun i ↦ neg_ne_zero.mpr (hp i)) (fun j ↦ inv_ne_zero (hpBar j))
    (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 0
    (fun j ↦ -brightPhiBar (p j) (ηBar₀ j) m y₁ ym₁)
  rw [show (fromBlocks (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
        (brightMatB N ν pBar p η₀ ηBar₀ m y₁ ym₁))
      (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
      (of fun (_ : Fin 1) s ↦ Sum.elim 0 (fun j ↦ -brightPhiBar (p j) (ηBar₀ j) m y₁ ym₁) s)
      0).det = brightTauG N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ by
    rw [brightTauG_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl] at hdiag
  rw [← hdiag, ← neg_one_mul, ← det_fromBlocks_finOne_smul_col (-1), brightTauG_def]; congr 1
  ext ((r | r) | r) ((c | c) | c)
  · simp only [fromBlocks_apply₁₁, diagonal_mul_diagonal_apply, brightMatA_apply]
    rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr (hp r)) (hpBar c))]; ring
  · rfl
  · simp [brightPhi_apply, zpow_add_one₀ (hp r)]; ring
  · rfl
  · simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₂, diagonal_mul_diagonal_apply, inv_inv,
      brightMatB_apply]
    rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr (hpBar r)) (hp c))]; ring
  · simp
  · simp
  · simp only [fromBlocks_apply₂₁, of_apply, Sum.elim_inr, brightPhiBar_apply]
    rw [show -(m + 1) = -m - 1 by ring, zpow_sub_one₀ (neg_ne_zero.mpr (hp c))]; ring
  · rfl

/-- Derivative equivalence `∂_{y₁} f_{nm} = ∂_{x₁} f_{nm}` and `∂_{y₋₁} f_{nm} = ∂_{x₋₁} f_{nm}`
under the dimension-reduction condition `q = pBar`, `qBar = p`. -/
theorem brightTauF_deriv_y_eq_x {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ) (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ xm₁ s ym₁) y₁ =
      deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m s xm₁ y₁ ym₁) x₁ ∧
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ xm₁ y₁ s) ym₁ =
      deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m x₁ s y₁ ym₁) xm₁ := by
  let Ftilde : ℝ → ℝ → ℂ := fun s r ↦ (fromBlocks
    (Matrix.of fun i j ↦ (μ * pBar j / (p i + pBar j)) * (-p i / pBar j) ^ n) 1 (-1)
    (Matrix.of fun i j ↦ (ν / (pBar i + p j)) * (-pBar i / p j) ^ m *
      exp ((1 / pBar i + 1 / p j) * (r : ℂ) + (pBar i + p j) * (s : ℂ) +
        (η₀ i + ξBar₀ i + ηBar₀ j + ξ₀ j)))).det
  have hrep : ∀ a am b bm : ℝ,
      brightTauF N μ ν p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ n m a am b bm =
        Ftilde (a + b) (am + bm) := fun a am b bm ↦ by
    have hdiag := det_fromBlocks_diag_conj (brightMatA N μ p pBar ξ₀ ξBar₀ n a am)
      (brightMatB N ν pBar p η₀ ηBar₀ m b bm) (fun i ↦ (exp (brightXi (p i) (ξ₀ i) a am))⁻¹)
      (fun j ↦ (exp (brightXi (pBar j) (ξBar₀ j) a am))⁻¹)
      (fun _ ↦ inv_ne_zero (exp_ne_zero _)) (fun _ ↦ inv_ne_zero (exp_ne_zero _))
    rw [← brightTauF_def] at hdiag; rw [← hdiag]; congr 1; ext (r | r) (c | c)
    · simp only [fromBlocks_apply₁₁, diagonal_mul_diagonal_apply, brightMatA_apply,
        of_apply, exp_add]; field_simp [exp_ne_zero]
    · rfl
    · rfl
    · simp only [fromBlocks_apply₂₂, diagonal_mul_diagonal_apply, inv_inv, brightMatB_apply,
        of_apply]
      have hexp : exp (brightXi (pBar r) (ξBar₀ r) a am) *
          exp (brightXi (pBar r) (η₀ r) b bm + brightXi (p c) (ηBar₀ c) b bm) *
          exp (brightXi (p c) (ξ₀ c) a am) =
          exp ((1 / pBar r + 1 / p c) * ↑(am + bm) + (pBar r + p c) * ↑(a + b) +
            (η₀ r + ξBar₀ r + ηBar₀ c + ξ₀ c)) := by
        rw [← exp_add, ← exp_add]; congr 1; simp only [brightXi_apply, ofReal_add]; ring
      linear_combination (ν / (pBar r + p c) * (-pBar r / p c) ^ m) * hexp
  refine ⟨?_, ?_⟩
  · simp only [funext (fun s ↦ hrep x₁ xm₁ s ym₁), funext (fun s ↦ hrep s xm₁ y₁ ym₁)]
    rw [deriv_comp_const_add (fun r ↦ Ftilde r (xm₁ + ym₁)) x₁ y₁,
      deriv_comp_add_const (fun r ↦ Ftilde r (xm₁ + ym₁)) y₁ x₁]
  · simp only [funext (fun s ↦ hrep x₁ xm₁ y₁ s), funext (fun s ↦ hrep x₁ s y₁ ym₁)]
    rw [deriv_comp_const_add (Ftilde (x₁ + y₁)) xm₁ ym₁,
      deriv_comp_add_const (Ftilde (x₁ + y₁)) ym₁ xm₁]

end DimensionReduction

/-! ### 5. Complex conjugate reduction (Lemma 2) and coordinate bridge -/

section ConjugateReduction

private lemma star_exp (z : ℂ) : star (exp z) = exp (star z) := (Complex.exp_conj z).symm
private lemma star_ofReal (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r
private lemma star_I : star I = -I := Complex.conj_I

private lemma brightXi_conj (p ξ₀ : ℂ) (x₁ xm₁ : ℝ) :
    star (brightXi p ξ₀ x₁ xm₁) = brightXi (star p) (star ξ₀) x₁ xm₁ := by
  simp only [brightXi_apply, star_add, star_mul, star_div₀, star_one, star_ofReal]; ring

private lemma brightMatA_zero_conjTranspose {N : ℕ} (p ξ₀ : Fin N → ℂ) (x₁ xm₁ : ℝ) :
    brightMatAPrime N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁ =
      (brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁)ᴴ := by
  ext i j; simp only [brightMatAPrime_apply, conjTranspose_apply, brightMatA_apply, zpow_zero,
    mul_one, star_mul, star_div₀, star_neg, star_I, star_exp, star_add, star_star, brightXi_conj]
  rw [add_comm (brightXi (p i) (ξ₀ i) x₁ xm₁)]; ring

private lemma brightMatB_conjTranspose_neg {N : ℕ} (σ : ℝ) {p : Fin N → ℂ}
    {α η₀ ηBar₀ : Fin N → ℂ} (hp : ∀ i, p i ≠ 0)
    (hη : ∀ i, exp (η₀ i) = α i) (hηBar : ∀ i, exp (ηBar₀ i) = star (α i)) (m : ℤ) :
    (brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ (-m) 0 0)ᴴ =
      brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ m 0 0 := by
  ext i j; simp only [conjTranspose_apply, brightMatB_apply, brightXi_apply, ofReal_zero,
    mul_zero, zero_add, exp_add, hη, hηBar, star_mul, star_div₀, star_zpow₀, star_neg, star_add,
    star_star, star_ofReal]
  have hbase : -p j / star (p i) = (-star (p i) / p j)⁻¹ := by
    have h1 := hp j; have h2 := star_ne_zero.mpr (hp i); field_simp
  rw [hbase, _root_.inv_zpow, _root_.zpow_neg, inv_inv]; ring

private lemma brightTauGB_zero_left_eq_star {N : ℕ} (σ : ℝ) {p : Fin N → ℂ}
    {ξ₀ α η₀ ηBar₀ : Fin N → ℂ} (hp : ∀ i, p i ≠ 0)
    (hη : ∀ i, exp (η₀ i) = α i) (hηBar : ∀ i, exp (ηBar₀ i) = star (α i))
    (m : ℤ) (x₁ xm₁ : ℝ) :
    brightTauGB N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 m x₁ xm₁ 0 0 = -((-1 : ℂ) ^ m) *
      star (brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 (-m) x₁ xm₁ 0 0) := by
  let A'₀ := brightMatAPrime N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁
  let Bm := brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ m 0 0
  let φ : Fin N → ℂ := fun i ↦ exp (brightXi (p i) (ξ₀ i) x₁ xm₁)
  let ψm : Fin N → ℂ := fun i ↦ (star (p i)) ^ m * α i
  have hA' : (brightMatA N (-I) p (fun i ↦ star (p i))
      ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁)ᴴ = A'₀ :=
    (brightMatA_zero_conjTranspose p ξ₀ x₁ xm₁).symm
  have hB := brightMatB_conjTranspose_neg σ hp hη hηBar m
  have hGstar : star (brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 (-m) x₁ xm₁ 0 0) =
      (fromBlocks (fromBlocks A'₀ (-1) (1 : Matrix (Fin N) (Fin N) ℂ) Bm)
        (of fun r (_ : Fin 1) ↦ Sum.elim 0 (fun i ↦ -((-star (p i)) ^ m * α i)) r)
        (of fun (_ : Fin 1) c ↦ Sum.elim (fun j ↦ star (φ j)) 0 c)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
    rw [brightTauG_def, star_det_eq_det_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_one, conjTranspose_zero, hA', hB]
    congr 2
    · ext (r | r) _ <;> simp [conjTranspose_apply, brightPhiBar_apply, brightXi_apply, hηBar,
        star_neg, star_zpow₀]
    · ext _ (c | c) <;> simp [conjTranspose_apply, brightPhi_apply, φ]
  have hflip := det_fromBlocks_border_flip_eye A'₀ Bm (0 : Fin N → ℂ)
    (fun i ↦ -((-star (p i)) ^ m * α i)) (fun j ↦ star (φ j)) 0 0
  rw [of_zero_finOne, show fromBlocks (fromBlocks A'₀ (1 : Matrix (Fin N) (Fin N) ℂ) (-1) Bm)
      (of fun r (_ : Fin 1) ↦ Sum.elim (0 : Fin N → ℂ) (-fun i ↦ -((-star (p i)) ^ m * α i)) r)
      (of fun (_ : Fin 1) c ↦ Sum.elim (fun j ↦ star (φ j)) (-0) c) 0 =
      fromBlocks (fromBlocks A'₀ 1 (-1) Bm)
        (of fun r (_ : Fin 1) ↦ (-1 : ℂ) ^ m * Sum.elim (0 : Fin N → ℂ) ψm r)
        (of fun (_ : Fin 1) c ↦ -(Sum.elim (fun j ↦ -star (φ j)) (0 : Fin N → ℂ) c)) 0 by
    ext ((r | r) | r) ((c | c) | c) <;> first
      | (simp [ψm]; done)
      | (simp only [fromBlocks_apply₁₂, of_apply, Sum.elim_inr, Pi.neg_apply, neg_neg, ψm]
         rw [neg_eq_neg_one_mul, mul_zpow]; ring)] at hflip
  rw [hGstar, hflip, det_fromBlocks_finOne_smul_col ((-1 : ℂ) ^ m), det_fromBlocks_finOne_neg_bot]
  let rhsDet := (fromBlocks (fromBlocks A'₀ (1 : Matrix (Fin N) (Fin N) ℂ) (-1) Bm)
    (of fun r (_ : Fin 1) ↦ Sum.elim (0 : Fin N → ℂ) ψm r)
    (of fun (_ : Fin 1) c ↦ Sum.elim (fun j ↦ -star (φ j)) (0 : Fin N → ℂ) c) 0).det
  have hGB : brightTauGB N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 m x₁ xm₁ 0 0 = rhsDet := by
    rw [brightTauGB_def]; congr 2
    · ext (r | r) _ <;> simp [brightPhi_apply, brightXi_apply, hη, ψm]
    · ext _ (c | c) <;> simp [brightPhiBar_apply, brightXi_conj, star_exp, φ]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_zpow]; norm_num
  rw [hGB]; linear_combination -rhsDet * hsq

/-- **Lemma 2** (`MTDarkBright20211108.tex:458-533`): Complex conjugate reduction at
`n = m = 0` under `μ = -i`, `ν = σ`, `pBar = p^*`, `ξBar₀ = ξ₀^*`, `q = p^*`, `qBar = p`,
`exp η₀ = α`, `exp ηBar₀ = α^*`, `y₁ = y₋₁ = 0`, proving `a'_{ij}(0) = a^*_{ji}(0)`,
`b^*_{ij}(0) = b_{ji}(0)`, `f_{00} = f^*_{10}`, `ḡ_{00} = -g^*_{00}`, and both
`ḡ_{0,1} = g^*_{0,-1}` and `ḡ_{0,-1} = g^*_{0,1}`. -/
theorem lemma2_bright_conjugate_reduction {N : ℕ} (σ : ℝ) {p : Fin N → ℂ}
    (ξ₀ α η₀ ηBar₀ : Fin N → ℂ) (x₁ xm₁ : ℝ) (hp : ∀ i, p i ≠ 0)
    (hη : ∀ i, exp (η₀ i) = α i) (hηBar : ∀ i, exp (ηBar₀ i) = star (α i)) :
    (∀ i j,
      brightMatAPrime N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁ i j =
        star (brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁ j i)) ∧
    (∀ i j,
      star (brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 0 i j) =
        brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 0 j i) ∧
    brightTauF N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 x₁ xm₁ 0 0 =
      star (brightTauF N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 1 0 x₁ xm₁ 0 0) ∧
    brightTauGB N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 x₁ xm₁ 0 0 =
      -star (brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 x₁ xm₁ 0 0) ∧
    brightTauGB N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 1 x₁ xm₁ 0 0 =
      star (brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 (-1) x₁ xm₁ 0 0) ∧
    brightTauGB N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 (-1) x₁ xm₁ 0 0 =
      star (brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 1 x₁ xm₁ 0 0) := by
  have hA := brightMatA_zero_conjTranspose p ξ₀ x₁ xm₁
  have hB : (brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 0)ᴴ =
      brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 0 := by
    simpa using brightMatB_conjTranspose_neg σ hp hη hηBar 0
  refine ⟨fun i j ↦ congr_fun₂ hA i j, fun i j ↦ congr_fun₂ hB j i, ?_, ?_, ?_, ?_⟩
  · have hA1H : (brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀
        (fun i ↦ star (ξ₀ i)) 1 x₁ xm₁)ᴴ =
        brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁ := by
      rw [show brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 1 x₁ xm₁ =
          (brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x₁ xm₁)ᴴ by
        ext i j; rw [show (1 : ℤ) = 0 + 1 from rfl, ← brightMatAPrime_eq_brightMatA_succ (-I)
          (pBar := fun i ↦ star (p i)) ξ₀ _ 0 x₁ xm₁ i j (hp i) (star_ne_zero.mpr (hp j)), hA],
        conjTranspose_conjTranspose]
    rw [brightTauF_def, brightTauF_def, star_det_eq_det_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_neg, conjTranspose_one, hA1H, hB, det_fromBlocks_neg_eye]
  · simpa using brightTauGB_zero_left_eq_star σ hp hη hηBar 0 x₁ xm₁
  · simpa using brightTauGB_zero_left_eq_star σ hp hη hηBar 1 x₁ xm₁
  · simpa using brightTauGB_zero_left_eq_star σ hp hη hηBar (-1) x₁ xm₁

private lemma brightXi_coord_bridge (p ξ₀ : ℂ) (x t : ℝ) :
    brightXi p ξ₀ x (-t) = multiBrightXi p ξ₀ x t := by
  simp only [brightXi_apply, multiBrightXi_apply, ofReal_neg]; ring

private lemma multiBrightXi_conj (p ξ₀ : ℂ) (x t : ℝ) :
    star (multiBrightXi p ξ₀ x t) = multiBrightXi (star p) (star ξ₀) x t := by
  simp only [multiBrightXi_apply, star_add, star_sub, star_mul, star_div₀, star_one,
    star_ofReal]; ring

private lemma brightMatA_zero_eq_multiBrightMatAPrime {N : ℕ} (p ξ₀ : Fin N → ℂ) (x t : ℝ) :
    brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x (-t) =
      multiBrightMatAPrime N p ξ₀ x t := by
  ext i j; simp [brightMatA_apply, multiBrightMatAPrime_apply, brightXi_coord_bridge,
    multiBrightXi_conj, neg_div]

private lemma brightMatA_one_eq_multiBrightMatA {N : ℕ} {p : Fin N → ℂ} (ξ₀ : Fin N → ℂ)
    (hp : ∀ i, p i ≠ 0) (x t : ℝ) :
    brightMatA N (-I) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 1 x (-t) =
      multiBrightMatA N p ξ₀ x t := by
  ext i j
  rw [show (1 : ℤ) = 0 + 1 from rfl, ← brightMatAPrime_eq_brightMatA_succ (-I)
    (pBar := fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i)) 0 x (-t) i j
    (hp i) (star_ne_zero.mpr (hp j))]
  simp [brightMatAPrime_apply, multiBrightMatA_apply, brightXi_coord_bridge, multiBrightXi_conj]
  ring

private lemma brightMatB_zero_eq_multiBrightMatB {N : ℕ} (σ : ℝ) (p α η₀ ηBar₀ : Fin N → ℂ)
    (hη : ∀ i, exp (η₀ i) = α i) (hηBar : ∀ i, exp (ηBar₀ i) = star (α i)) :
    brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 0 0 0 = multiBrightMatB N σ p α := by
  ext i j
  simp [brightMatB_apply, multiBrightMatB_apply, brightXi_apply, exp_add, hη, hηBar]; ring

private lemma brightTauG_zero_one_eq_mul_multiBrightG {N : ℕ} (σ : ℝ) {p : Fin N → ℂ}
    {ξ₀ α η₀ ηBar₀ : Fin N → ℂ} (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0)
    (hη : ∀ i, exp (η₀ i) = α i) (hηBar : ∀ i, exp (ηBar₀ i) = star (α i)) (x t : ℝ) :
    brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 1 x (-t) 0 0 = I * multiBrightG N σ p α ξ₀ x t := by
  have hB : brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 1 0 0 +
      vecMulVec (fun i ↦ (σ : ℂ) * α i) (fun j ↦ star (α j) / p j) =
      multiBrightMatB N σ p α := by
    ext i j
    have hs := brightMatB_shift (σ : ℂ) (q := fun i ↦ star (p i)) (qBar := p)
      η₀ ηBar₀ 0 0 0 i j (star_ne_zero.mpr (hp i)) (hp j) (by rw [add_comm]; exact hpp j i)
    simp only [zero_add, brightPhi_apply, brightPhiBar_apply, zpow_zero, one_mul,
      _root_.zpow_neg_one, inv_neg, brightXi_apply, ofReal_zero, mul_zero, hη, hηBar] at hs
    simp only [Matrix.add_apply, vecMulVec_apply, multiBrightMatB_apply, hs, brightMatB_apply,
      zpow_zero, brightXi_apply, ofReal_zero, mul_zero, zero_add, exp_add, hη, hηBar]; ring
  have hrow := det_fromBlocks_add_rowMul_finOne_zero
    (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1)
      (brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 1 0 0))
    (Sum.elim (fun i ↦ exp (multiBrightXi (p i) (ξ₀ i) x t)) 0)
    (Sum.elim 0 (fun j ↦ star (α j) / p j)) (Sum.elim 0 (fun i ↦ (σ : ℂ) * α i))
  rw [← fromBlocks_add_vecMulVec_right, hB] at hrow
  have hG : brightTauG N (-I) (σ : ℂ) p (fun i ↦ star (p i)) ξ₀ (fun i ↦ star (ξ₀ i))
        (fun i ↦ star (p i)) p η₀ ηBar₀ 0 1 x (-t) 0 0 =
      (fromBlocks (fromBlocks (multiBrightMatAPrime N p ξ₀ x t) 1 (-1)
          (brightMatB N (σ : ℂ) (fun i ↦ star (p i)) p η₀ ηBar₀ 1 0 0))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ exp (multiBrightXi (p i) (ξ₀ i) x t)) 0 r)
        (of fun (_ : Fin 1) s ↦ Sum.elim 0 (fun j ↦ star (α j) / p j) s) 0).det := by
    rw [brightTauG_def, brightMatA_zero_eq_multiBrightMatAPrime]; congr 2
    · ext (r | r) _ <;> simp [brightPhi_apply, brightXi_coord_bridge]
    · ext _ (c | c); · simp
      · simp [brightPhiBar_apply, brightXi_apply, hηBar, div_eq_mul_inv]; ring
  rw [hG, ← hrow, multiBrightG_def]
  have hdet : ∀ z : ℂ, I * (-I * z) = z := fun z ↦ by linear_combination -z * I_sq
  symm; refine (hdet _).trans ?_; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl

end ConjugateReduction

/-! ### 6. Theorem 1: General N-bright soliton solutions and non-vacuity -/

section Theorem1

/-- Unconditional conjugation symmetry `f^* = star f` for the multi-bright determinant. -/
theorem multiBrightFStar_eq_star_multiBrightF {N : ℕ} (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    multiBrightFStar N σ p α ξ₀ x t = star (multiBrightF N σ p α ξ₀ x t) := by
  have hA : (multiBrightMatA N p ξ₀ x t)ᴴ = multiBrightMatAPrime N p ξ₀ x t := by
    ext r c; simp only [conjTranspose_apply, multiBrightMatA_apply, multiBrightMatAPrime_apply,
      star_mul, star_div₀, star_I, star_exp, star_add, star_star, add_comm]; ring
  have hB : (multiBrightMatB N σ p α)ᴴ = multiBrightMatB N σ p α := by
    ext r c; simp only [conjTranspose_apply, multiBrightMatB_apply, star_div₀, star_mul,
      star_ofReal, star_add, star_star]; ring
  rw [multiBrightFStar_def, multiBrightF_def, star_det_eq_det_conjTranspose,
    fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_one, hA, hB,
    det_fromBlocks_neg_eye]

private lemma multiBright_isMTBrightBilinear_of_ne_zero {N : ℕ} (σ : ℝ)
    {p α : Fin N → ℂ} (ξ₀ : Fin N → ℂ) (hp : ∀ i, p i ≠ 0)
    (hpp : ∀ i j, p i + star (p j) ≠ 0) (hα : ∀ i, α i ≠ 0) :
    IsMTBrightBilinear σ (multiBrightF N σ p α ξ₀) (multiBrightG N σ p α ξ₀)
      (multiBrightH N σ p α ξ₀) := by
  let pBar : Fin N → ℂ := fun i ↦ star (p i)
  let ξBar₀ : Fin N → ℂ := fun i ↦ star (ξ₀ i)
  let η₀ : Fin N → ℂ := fun i ↦ Complex.log (α i)
  let ηBar₀ : Fin N → ℂ := fun i ↦ star (Complex.log (α i))
  have hη : ∀ i, exp (η₀ i) = α i := fun i ↦ Complex.exp_log (hα i)
  have hηBar : ∀ i, exp (ηBar₀ i) = star (α i) := fun i ↦ by rw [← star_exp, hη i]
  have hpBar : ∀ i, pBar i ≠ 0 := fun i ↦ star_ne_zero.mpr (hp i)
  have hqq : ∀ i j, pBar i + p j ≠ 0 := fun i j ↦ by rw [add_comm]; exact hpp j i
  let F := brightTauF N (-I) (σ : ℂ) p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀
  let G := brightTauG N (-I) (σ : ℂ) p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀
  have hF10 : multiBrightF N σ p α ξ₀ = fun a b ↦ F 1 0 a (-b) 0 0 := funext fun a ↦
    funext fun b ↦ by dsimp only [F, pBar, ξBar₀]; rw [brightTauF_def, multiBrightF_def,
      brightMatA_one_eq_multiBrightMatA ξ₀ hp a b,
      brightMatB_zero_eq_multiBrightMatB σ p α η₀ ηBar₀ hη hηBar]
  have hF00 : multiBrightFStar N σ p α ξ₀ = fun a b ↦ F 0 0 a (-b) 0 0 := funext fun a ↦
    funext fun b ↦ by dsimp only [F, pBar, ξBar₀]; rw [brightTauF_def, multiBrightFStar_def,
      brightMatA_zero_eq_multiBrightMatAPrime p ξ₀ a b,
      brightMatB_zero_eq_multiBrightMatB σ p α η₀ ηBar₀ hη hηBar]
  have hG00 : multiBrightH N σ p α ξ₀ = fun a b ↦ G 0 0 a (-b) 0 0 := funext fun a ↦
    funext fun b ↦ by
      dsimp only [G, pBar, ξBar₀]; rw [brightTauG_def, multiBrightH_def,
        brightMatA_zero_eq_multiBrightMatAPrime p ξ₀ a b,
        brightMatB_zero_eq_multiBrightMatB σ p α η₀ ηBar₀ hη hηBar]; congr 2
      · ext (r | r) _ <;> simp [brightPhi_apply, brightXi_coord_bridge]
      · ext _ (c | c) <;> simp [brightPhiBar_apply, brightXi_apply, hηBar]
  have hG01 : multiBrightG N σ p α ξ₀ = fun a b ↦ -I * G 0 1 a (-b) 0 0 := funext fun a ↦
    funext fun b ↦ by dsimp only [G, pBar, ξBar₀]; rw [brightTauG_zero_one_eq_mul_multiBrightG σ
      hp hpp hη hηBar a b, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hfstar : (fun s r ↦ star (multiBrightF N σ p α ξ₀ s r)) = multiBrightFStar N σ p α ξ₀ :=
    funext fun s ↦ funext fun r ↦ (multiBrightFStar_eq_star_multiBrightF σ p α ξ₀ s r).symm
  intro x t
  have hL1 := lemma1_bright_kp_bilinear (-I) (σ : ℂ) ξ₀ ξBar₀ η₀ ηBar₀ 0 0 x (-t) 0 0
    hp hpBar hpp hpBar hp hqq
  simp only [zero_add, zero_sub] at hL1
  have hL2 := lemma2_bright_conjugate_reduction σ ξ₀ α η₀ ηBar₀ x (-t) hp hη hηBar
  have hGd0 := brightTauG_shift_diag (-I) (σ : ℂ) ξ₀ ξBar₀ η₀ ηBar₀ 0 0 x (-t) 0 0 hp hpBar
  simp only [zero_add] at hGd0
  have hGdm1 := brightTauG_shift_diag (-I) (σ : ℂ) ξ₀ ξBar₀ η₀ ηBar₀ (-1) 0 x (-t) 0 0 hp hpBar
  rw [show (-1 + 1 : ℤ) = 0 from rfl, zero_add] at hGdm1
  have hDy10 := brightTauF_deriv_y_eq_x (-I) (σ : ℂ) (p := p) (pBar := pBar)
    ξ₀ ξBar₀ η₀ ηBar₀ 1 0 x (-t) 0 0
  have hDy00 := brightTauF_deriv_y_eq_x (-I) (σ : ℂ) (p := p) (pBar := pBar)
    ξ₀ ξBar₀ η₀ ηBar₀ 0 0 x (-t) 0 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← multiBrightFStar_eq_star_multiBrightF σ p α ξ₀ x t, hF00, hG00,
      show bilinearD₁ (multiBrightG N σ p α ξ₀) (multiBrightF N σ p α ξ₀) x t =
          -I * bilinearD₁ (fun s r ↦ G 0 1 s r 0 0) (fun s r ↦ F 1 0 s r 0 0) x (-t) by
        simp only [bilinearD₁_apply, hG01, hF10, deriv_const_mul_field]; ring,
      hL1.2.1, hGd0]
    linear_combination (G 0 0 x (-t) 0 0 * F 0 0 x (-t) 0 0) * I_sq
  · rw [hfstar, hG00, show bilinearD₁ (multiBrightF N σ p α ξ₀)
        (multiBrightFStar N σ p α ξ₀) x t =
        bilinearD₁ (fun s r ↦ F 1 0 x (-t) s r) (fun s r ↦ F 0 0 x (-t) s r) 0 0 by
      simp only [bilinearD₁_apply, hF10, hF00]; rw [← hDy10.1, ← hDy00.1],
      hL1.2.2.1, hL2.2.2.2.1]; dsimp only [F, G, pBar, ξBar₀]; ring_nf; rw [I_sq]; ring
  · rw [hfstar, hF10, hG01, show bilinearD₂ (multiBrightH N σ p α ξ₀)
        (multiBrightFStar N σ p α ξ₀) x t =
        -bilinearD₂ (fun s r ↦ G 0 0 s r 0 0) (fun s r ↦ F 0 0 s r 0 0) x (-t) by
      simp only [bilinearD₂_apply, hG00, hF00]
      rw [deriv_comp_neg (fun r ↦ G 0 0 x r 0 0) t, deriv_comp_neg (fun r ↦ F 0 0 x r 0 0) t]
      ring, hL1.1, show brightTauG N (-I) (↑σ) p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ (-1) 0 x (-t) 0 0 =
        -brightTauG N (-I) (↑σ) p pBar ξ₀ ξBar₀ pBar p η₀ ηBar₀ 0 1 x (-t) 0 0 by
      linear_combination hGdm1]
    dsimp only [F, G]; ring
  · rw [hfstar, hG01, show bilinearD₂ (multiBrightF N σ p α ξ₀)
        (multiBrightFStar N σ p α ξ₀) x t =
        -bilinearD₂ (fun s r ↦ F 1 0 x (-t) s r) (fun s r ↦ F 0 0 x (-t) s r) 0 0 by
      simp only [bilinearD₂_apply, hF10, hF00]
      rw [deriv_comp_neg (fun r ↦ F 1 0 x r 0 0) t, deriv_comp_neg (fun r ↦ F 0 0 x r 0 0) t,
        ← hDy10.2, ← hDy00.2]; ring,
      hL1.2.2.2, hL2.2.2.2.2.2,
      show star (-I * G 0 1 x (-t) 0 0) = I * star (G 0 1 x (-t) 0 0) by simp]
    dsimp only [F, G, pBar, ξBar₀]; ring

private lemma multiBrightXi_diff (p ξ₀ : ℂ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ multiBrightXi p ξ₀ s t) x ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightXi p ξ₀ x s) t :=
  ⟨(((hasDerivAt_id x).ofReal_comp.const_mul p).sub_const _ |>.add_const _).differentiableAt,
   (((hasDerivAt_id t).ofReal_comp.const_mul (1 / p)).const_sub _ |>.add_const _).differentiableAt⟩

private lemma multiBrightMatA_diff {N : ℕ} (p ξ₀ : Fin N → ℂ) (x t : ℝ) (i j : Fin N) :
    DifferentiableAt ℝ (fun s ↦ multiBrightMatA N p ξ₀ s t i j) x ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightMatA N p ξ₀ x s i j) t ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightMatAPrime N p ξ₀ s t i j) x ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightMatAPrime N p ξ₀ x s i j) t :=
  ⟨by simpa [multiBrightMatA_apply] using ((multiBrightXi_diff (p i) (ξ₀ i) x t).1.add
      (multiBrightXi_diff (p j) (ξ₀ j) x t).1.star).cexp.const_mul _,
   by simpa [multiBrightMatA_apply] using ((multiBrightXi_diff (p i) (ξ₀ i) x t).2.add
      (multiBrightXi_diff (p j) (ξ₀ j) x t).2.star).cexp.const_mul _,
   by simpa [multiBrightMatAPrime_apply] using ((multiBrightXi_diff (p i) (ξ₀ i) x t).1.add
      (multiBrightXi_diff (p j) (ξ₀ j) x t).1.star).cexp.const_mul _,
   by simpa [multiBrightMatAPrime_apply] using ((multiBrightXi_diff (p i) (ξ₀ i) x t).2.add
      (multiBrightXi_diff (p j) (ξ₀ j) x t).2.star).cexp.const_mul _⟩

private lemma det_path_props {N : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (M : (Fin N → ℂ) → ℝ → Matrix m m ℂ) (α : Fin N → ℂ) (s₀ : ℝ)
    (hdiff : ∀ β r c, DifferentiableAt ℝ (fun s ↦ M β s r c) s₀)
    (hcont : ∀ r c, Continuous (fun β ↦ M β s₀ r c))
    (hderiv : ∀ β r c, deriv (fun s ↦ M β s r c) s₀ = deriv (fun s ↦ M α s r c) s₀) :
    (∀ β, DifferentiableAt ℝ (fun s ↦ (M β s).det) s₀) ∧
    Continuous (fun β ↦ (M β s₀).det) ∧ Continuous (fun β ↦ deriv (fun s ↦ (M β s).det) s₀) := by
  refine ⟨fun β ↦ differentiableAt_det_path (hdiff β),
    Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ hcont r c), ?_⟩
  rw [show (fun β ↦ deriv (fun s ↦ (M β s).det) s₀) =
      fun β ↦ ((M β s₀).adjugate * Matrix.of fun r c ↦ deriv (fun s ↦ M α s r c) s₀).trace from
    funext fun β ↦ by
      rw [deriv_det_eq_trace_adjugate_mul (hdiff β)]; congr 2; ext r c; exact hderiv β r c]
  exact ((Continuous.matrix_adjugate (continuous_pi fun r ↦ continuous_pi fun c ↦
    hcont r c)).matrix_mul continuous_const).matrix_trace

private lemma mF_path_props {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (B : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (α : Fin N → ℂ) (s₀ : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) s₀)
    (hB : ∀ i j, Continuous (fun β ↦ B β i j)) :
    (∀ β, DifferentiableAt ℝ (fun s ↦ (fromBlocks (A s) 1 (-1) (B β)).det) s₀) ∧
    Continuous (fun β ↦ (fromBlocks (A s₀) 1 (-1) (B β)).det) ∧
    Continuous (fun β ↦ deriv (fun s ↦ (fromBlocks (A s) 1 (-1) (B β)).det) s₀) :=
  det_path_props (fun β s ↦ fromBlocks (A s) 1 (-1) (B β)) α s₀
    (fun β r c ↦ by rcases r with i | i <;> rcases c with j | j <;> first | exact hA i j | simp)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact hB i j | exact continuous_const)
    (fun β r c ↦ by rcases r with i | i <;> rcases c with j | j <;> simp)

private lemma mBorder_path_props {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (B : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (u : ℝ → Fin N → ℂ)
    (v : (Fin N → ℂ) → Fin N → ℂ) (α : Fin N → ℂ) (s₀ : ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) s₀)
    (hB : ∀ i j, Continuous (fun β ↦ B β i j)) (hu : ∀ i, DifferentiableAt ℝ (fun s ↦ u s i) s₀)
    (hv : ∀ j, Continuous (fun β ↦ v β j)) :
    let M := fun β s ↦ fromBlocks (fromBlocks (A s) 1 (-1) (B β))
      (of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦
        match r with | Sum.inl i => u s i | Sum.inr _ => 0)
      (of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦
        match c with | Sum.inl _ => 0 | Sum.inr j => v β j) (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (∀ β, DifferentiableAt ℝ (fun s ↦ (M β s).det) s₀) ∧
    Continuous (fun β ↦ (M β s₀).det) ∧ Continuous (fun β ↦ deriv (fun s ↦ (M β s).det) s₀) :=
  det_path_props _ α s₀
    (fun β r c ↦ by rcases r with (i | i) | r <;> rcases c with (j | j) | c <;>
      first | exact hA i j | exact hu i | simp)
    (fun r c ↦ by rcases r with (i | i) | r <;> rcases c with (j | j) | c <;>
      first | exact hB i j | exact hv j | exact continuous_const)
    (fun β r c ↦ by rcases r with (i | i) | r <;> rcases c with (j | j) | c <;> simp)

private lemma multiBright_diff {N : ℕ} (σ : ℝ) (p α ξ₀ : Fin N → ℂ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ multiBrightF N σ p α ξ₀ s t) x ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightF N σ p α ξ₀ x s) t ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightG N σ p α ξ₀ s t) x ∧
    DifferentiableAt ℝ (fun s ↦ multiBrightH N σ p α ξ₀ x s) t :=
  ⟨differentiableAt_det_path fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (multiBrightMatA_diff p ξ₀ x t i j).1 | simp,
   differentiableAt_det_path fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (multiBrightMatA_diff p ξ₀ x t i j).2.1 | simp,
   (differentiableAt_det_path fun r c ↦ by
      rcases r with (i | i) | r <;> rcases c with (j | j) | c <;> first
        | exact (multiBrightMatA_diff p ξ₀ x t i j).2.2.1
        | exact (multiBrightXi_diff (p i) (ξ₀ i) x t).1.cexp | simp).const_mul (-I),
   differentiableAt_det_path fun r c ↦ by
      rcases r with (i | i) | r <;> rcases c with (j | j) | c <;> first
        | exact (multiBrightMatA_diff p ξ₀ x t i j).2.2.2
        | exact (multiBrightXi_diff (p i) (ξ₀ i) x t).2.cexp | simp⟩

/-- The bilinear system `IsMTBrightBilinear σ` holds for `multiBrightF`, `multiBrightG`,
`multiBrightH` for **arbitrary** complex parameters `p, α, ξ₀` satisfying `p i ≠ 0` and
`p i + star (p j) ≠ 0` (including vanishing `α i = 0`, proved by continuity). -/
theorem multiBright_isMTBrightBilinear {N : ℕ} (σ : ℝ) {p : Fin N → ℂ} (α ξ₀ : Fin N → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0) :
    IsMTBrightBilinear σ (multiBrightF N σ p α ξ₀) (multiBrightG N σ p α ξ₀)
      (multiBrightH N σ p α ξ₀) := by
  let αSeq : ℕ → Fin N → ℂ := fun k i ↦ if α i = 0 then (1 / ((k : ℂ) + 1)) else α i
  have hαSeq_ne : ∀ k i, αSeq k i ≠ 0 := fun k i ↦ by
    dsimp [αSeq]; split_ifs with h
    · exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    · exact h
  have hlim : Filter.Tendsto αSeq Filter.atTop (nhds α) := tendsto_pi_nhds.mpr fun i ↦ by
    by_cases hi : α i = 0
    · simpa [αSeq, hi] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    · simp [αSeq, hi]
  have hBcont : ∀ i j, Continuous (fun β : Fin N → ℂ ↦ multiBrightMatB N σ p β i j) :=
    fun i j ↦
      ((continuous_const.mul (continuous_apply i)).mul (continuous_apply j).star).div_const _
  intro x t
  have hFx := mF_path_props (fun s ↦ multiBrightMatA N p ξ₀ s t)
    (multiBrightMatB N σ p) α x (fun i j ↦ (multiBrightMatA_diff p ξ₀ x t i j).1) hBcont
  have hFt := mF_path_props (fun s ↦ multiBrightMatA N p ξ₀ x s)
    (multiBrightMatB N σ p) α t (fun i j ↦ (multiBrightMatA_diff p ξ₀ x t i j).2.1) hBcont
  have hGx := mBorder_path_props (fun s ↦ multiBrightMatAPrime N p ξ₀ s t)
    (multiBrightMatB N σ p) (fun s i ↦ exp (multiBrightXi (p i) (ξ₀ i) s t))
    (fun β j ↦ star (β j) / p j) α x (fun i j ↦ (multiBrightMatA_diff p ξ₀ x t i j).2.2.1)
    hBcont (fun i ↦ (multiBrightXi_diff (p i) (ξ₀ i) x t).1.cexp)
    (fun j ↦ (continuous_apply j).star.div_const _)
  have hHt := mBorder_path_props (fun s ↦ multiBrightMatAPrime N p ξ₀ x s)
    (multiBrightMatB N σ p) (fun s i ↦ exp (multiBrightXi (p i) (ξ₀ i) x s))
    (fun β j ↦ -star (β j)) α t (fun i j ↦ (multiBrightMatA_diff p ξ₀ x t i j).2.2.2)
    hBcont (fun i ↦ (multiBrightXi_diff (p i) (ξ₀ i) x t).2.cexp)
    (fun j ↦ (continuous_apply j).star.neg)
  have hGx_cont : Continuous (fun β ↦ deriv (fun s ↦ multiBrightG N σ p β ξ₀ s t) x) := by
    rw [show (fun β ↦ deriv (fun s ↦ multiBrightG N σ p β ξ₀ s t) x) =
        fun β ↦ -I * deriv (fun s ↦ (fromBlocks (fromBlocks (multiBrightMatAPrime N p ξ₀ s t) 1
          (-1) (multiBrightMatB N σ p β))
          (of fun (r : Fin N ⊕ Fin N) (_ : Fin 1) ↦
            match r with | Sum.inl i => exp (multiBrightXi (p i) (ξ₀ i) s t) | Sum.inr _ => 0)
          (of fun (_ : Fin 1) (c : Fin N ⊕ Fin N) ↦
            match c with | Sum.inl _ => 0 | Sum.inr j => star (β j) / p j) 0).det) x from
      funext fun β ↦ by rw [← deriv_const_mul_field (-I)]; rfl]
    exact continuous_const.mul hGx.2.2
  have hFsx_cont : Continuous (fun β ↦ deriv (fun s ↦ star (multiBrightF N σ p β ξ₀ s t)) x) :=
    (show (fun β ↦ deriv (fun s ↦ star (multiBrightF N σ p β ξ₀ s t)) x) =
      fun β ↦ star (deriv (fun s ↦ multiBrightF N σ p β ξ₀ s t) x) from
      funext fun β ↦ (hFx.1 β).hasDerivAt.star.deriv) ▸ hFx.2.2.star
  have hFst_cont : Continuous (fun β ↦ deriv (fun s ↦ star (multiBrightF N σ p β ξ₀ x s)) t) :=
    (show (fun β ↦ deriv (fun s ↦ star (multiBrightF N σ p β ξ₀ x s)) t) =
      fun β ↦ star (deriv (fun s ↦ multiBrightF N σ p β ξ₀ x s) t) from
      funext fun β ↦ (hFt.1 β).hasDerivAt.star.deriv) ▸ hFt.2.2.star
  have hseq := fun k ↦ multiBright_isMTBrightBilinear_of_ne_zero σ ξ₀ hp hpp (hαSeq_ne k) x t
  simp_rw [bilinearD₁_apply, bilinearD₂_apply] at hseq
  have hlim_eq : ∀ {L R : (Fin N → ℂ) → ℂ},
      Continuous L → Continuous R → (∀ k, L (αSeq k) = R (αSeq k)) → L α = R α :=
    fun hL hR h ↦ tendsto_nhds_unique (hL.continuousAt.tendsto.comp hlim)
      ((hR.continuousAt.tendsto.comp hlim).congr' (Filter.Eventually.of_forall fun k ↦ (h k).symm))
  have hGcont : Continuous (fun β ↦ multiBrightG N σ p β ξ₀ x t) := continuous_const.mul hGx.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bilinearD₁_apply]
    exact hlim_eq ((continuous_const.mul (hGx_cont.mul hFx.2.1 |>.sub
      (hGcont.mul hFx.2.2))).add (hHt.2.1.mul hFx.2.1.star)) continuous_const
      fun k ↦ (hseq k).1
  · simp only [bilinearD₁_apply]
    exact hlim_eq (continuous_const.mul (hFx.2.2.mul hFx.2.1.star |>.sub
      (hFx.2.1.mul hFsx_cont)))
      ((continuous_const.mul hHt.2.1).mul hHt.2.1.star) fun k ↦ (hseq k).2.1
  · simp only [bilinearD₂_apply]
    exact hlim_eq ((continuous_const.mul (hHt.2.2.mul hFx.2.1.star |>.sub
      (hHt.2.1.mul hFst_cont))).add (hGcont.mul hFx.2.1)) continuous_const
      fun k ↦ (hseq k).2.2.1
  · simp only [bilinearD₂_apply]
    exact hlim_eq (continuous_const.mul (hFt.2.2.mul hFx.2.1.star |>.sub
      (hFx.2.1.mul hFst_cont)))
      ((continuous_const.mul hGcont).mul hGcont.star) fun k ↦ (hseq k).2.2.2

/-- **Theorem 1** (`\label{multi-bright-sol-theorem-01}`--`\label{multi-bright-sol-theorem-02}`):
For any `N : ℕ`, `σ : ℝ`, and spectral/amplitude parameters `p, α, ξ₀ : Fin N → ℂ` satisfying
`p i ≠ 0`, `p i + star (p j) ≠ 0`, and nonvanishing `multiBrightF N σ p α ξ₀ x t ≠ 0`:
1. `(multiBrightF, multiBrightG, multiBrightH)` satisfies `IsMTBrightBilinear σ`;
2. `multiBrightFStar = star multiBrightF` everywhere; and
3. `(multiBrightU, multiBrightV)` solves the massive Thirring system `IsMTSolution σ`. -/
theorem theorem1_multi_bright_soliton {N : ℕ} (σ : ℝ) (p α ξ₀ : Fin N → ℂ)
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + star (p j) ≠ 0)
    (hf0 : ∀ x t, multiBrightF N σ p α ξ₀ x t ≠ 0) :
    IsMTBrightBilinear σ (multiBrightF N σ p α ξ₀) (multiBrightG N σ p α ξ₀)
        (multiBrightH N σ p α ξ₀) ∧
      (∀ x t, multiBrightFStar N σ p α ξ₀ x t = star (multiBrightF N σ p α ξ₀ x t)) ∧
      IsMTSolution σ (multiBrightU N σ p α ξ₀) (multiBrightV N σ p α ξ₀) := by
  have hbl := multiBright_isMTBrightBilinear σ α ξ₀ hp hpp
  have hstar := multiBrightFStar_eq_star_multiBrightF σ p α ξ₀
  have hdiff := fun x t ↦ multiBright_diff σ p α ξ₀ x t
  have hsol := proposition1_mt_bright_bilinearization (fun x t ↦ (hdiff x t).1)
    (fun x t ↦ (hdiff x t).2.1) (fun x t ↦ (hdiff x t).2.2.1) (fun x t ↦ (hdiff x t).2.2.2)
    hf0 hbl
  have hu : (fun x t ↦ multiBrightG N σ p α ξ₀ x t / star (multiBrightF N σ p α ξ₀ x t)) =
      multiBrightU N σ p α ξ₀ := funext fun x ↦ funext fun t ↦ by rw [multiBrightU_apply, hstar]
  rw [hu] at hsol; exact ⟨hbl, hstar, hsol⟩

/-- Standing-hypothesis non-vacuity witness for `theorem1_multi_bright_soliton` with
`N = 1`, `σ = 1`, `p = 1`, `α = 1`, and `ξ₀ = 0`, where `multiBrightF = 1 + (i/4) exp(2(x - t))`
has real part `1 ≠ 0` everywhere. -/
theorem theorem1_nonvacuous_one_bright :
    let p : Fin 1 → ℂ := fun _ ↦ 1
    let α : Fin 1 → ℂ := fun _ ↦ 1
    let ξ₀ : Fin 1 → ℂ := fun _ ↦ 0
    (∀ i, p i ≠ 0) ∧ (∀ i j, p i + star (p j) ≠ 0) ∧
      (∀ x t, multiBrightF 1 1 p α ξ₀ x t ≠ 0) ∧
      IsMTSolution 1 (multiBrightU 1 1 p α ξ₀) (multiBrightV 1 1 p α ξ₀) := by
  intro p α ξ₀
  have hp : ∀ i, p i ≠ 0 := fun _ ↦ one_ne_zero
  have hpp : ∀ i j, p i + star (p j) ≠ 0 := fun _ _ ↦ by norm_num [p]
  have hf0 : ∀ x t, multiBrightF 1 1 p α ξ₀ x t ≠ 0 := fun x t ↦ by
    have hfeq : multiBrightF 1 1 p α ξ₀ x t =
        1 + (I / 4) * ((Real.exp (2 * (x - t)) : ℝ) : ℂ) := by
      rw [multiBrightF_def, ← det_submatrix_equiv_self finSumFinEquiv.symm _, det_fin_two]
      have h00 : multiBrightMatA 1 p ξ₀ x t 0 0 =
          (I / 2) * ((Real.exp (2 * (x - t)) : ℝ) : ℂ) := by
        simp only [multiBrightMatA_apply, p, ξ₀, multiBrightXi_apply, star_one, div_one, one_mul,
          add_zero, star_sub, star_ofReal]
        rw [show ((x : ℂ) - (t : ℂ)) + ((x : ℂ) - (t : ℂ)) = ((2 * (x - t) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp]; ring
      have h11 : multiBrightMatB 1 1 p α 0 0 = (1 / 2 : ℂ) := by
        simp only [multiBrightMatB_apply, p, α, star_one, mul_one]; norm_num
      change multiBrightMatA 1 p ξ₀ x t 0 0 * multiBrightMatB 1 1 p α 0 0 - 1 * (-1) = _
      rw [h00, h11]; ring
    intro hz; have hre := congrArg Complex.re hz; rw [hfeq] at hre
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      at hre
    norm_num at hre
  exact ⟨hp, hpp, hf0, (theorem1_multi_bright_soliton 1 p α ξ₀ hp hpp hf0).2.2⟩

end Theorem1

end Papers.arxiv_2111_05718
