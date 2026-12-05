module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric

/-!
# General One-Dimensional RBF Interpolation and Symmetric `2 × 2` Systems (`arXiv:2105.05446`)

This module formalizes the general $(N + 1)$-point 1D radial basis function (RBF) collocation
system from Section 2 (``, ``) of Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`), together with the
inversion, unique-solvability, and two-point derivative helpers used for the IMQ and IQ kernels.

## Main declarations

* `Papers.arxiv_2105_05446.rbfMatrix`, `Papers.arxiv_2105_05446.rbfInterpolant`,
  `Papers.arxiv_2105_05446.rbfInterpolant_eq_dotProduct`,
  `Papers.arxiv_2105_05446.rbfInterpolant_node_eq_mulVec`,
  `Papers.arxiv_2105_05446.isInterpolant_iff_mulVec`,
  `Papers.arxiv_2105_05446.rbfMatrix_const_isSymm`.
* `Papers.arxiv_2105_05446.symmTwoByTwo`, `Papers.arxiv_2105_05446.symmTwoByTwoInv`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_det`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_det_ne_zero`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_mul_inv`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_inv_mul`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_isUnit`,
  `Papers.arxiv_2105_05446.symmTwoByTwo_mulVec_eq_iff`,
  `Papers.arxiv_2105_05446.existsUnique_symmTwoByTwo_mulVec`,
  `Papers.arxiv_2105_05446.existsUnique_symmTwoByTwo_mulVec_of_abs_lt`,
  `Papers.arxiv_2105_05446.eq_symmTwoByTwo_of_entries`,
  `Papers.arxiv_2105_05446.existsUnique_twoByTwo_mulVec_of_entries`.
* `Papers.arxiv_2105_05446.rbfMatrix_two_const`,
  `Papers.arxiv_2105_05446.twoPoint_interpolates_iff_symmTwoByTwo`,
  `Papers.arxiv_2105_05446.hasDerivAt_twoPointInterpolant`.

## Source correspondence

`Adaptive-Euler.tex` (``):
* `` (general $(N + 1)$-point 1D RBF interpolant and matrix system):
  `rbfMatrix`, `rbfInterpolant`, `rbfInterpolant_node_eq_mulVec`, `isInterpolant_iff_mulVec`.
* Two-point symmetric collocation setup (`symmTwoByTwo`, `existsUnique_symmTwoByTwo_mulVec`,
  `twoPoint_interpolates_iff_symmTwoByTwo`, `hasDerivAt_twoPointInterpolant`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Matrix Topology

/-! ### 1. General `(N + 1)`-point 1D RBF interpolation and symmetric `2 × 2` systems -/

/-- The $(N + 1) \times (N + 1)$ radial basis function interpolation matrix
$A_{i, j} = \phi(\lvert x_i - x_j \rvert, \varepsilon_j)$ for nodes $x$ and shape parameters
$\varepsilon$. -/
def rbfMatrix {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ φ |x i - x j| (ε j)

/-- Definitional unfolding of `rbfMatrix`. -/
theorem rbfMatrix_def {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε : Fin (N + 1) → ℝ) :
    rbfMatrix φ x ε = Matrix.of fun i j ↦ φ |x i - x j| (ε j) := by rfl

@[simp, grind =]
theorem rbfMatrix_apply {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) :
    rbfMatrix φ x ε i j = φ |x i - x j| (ε j) := by rfl

/-- When all shape parameters take a common value $\varepsilon_k = \varepsilon$, the 1D RBF
interpolation matrix is symmetric. -/
theorem rbfMatrix_const_isSymm {N : ℕ} (φ : ℝ → ℝ → ℝ) (x : Fin (N + 1) → ℝ) (ε : ℝ) :
    (rbfMatrix φ x (fun _ ↦ ε)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, rbfMatrix_apply, abs_sub_comm]

/-- The $(N + 1)$-point 1D radial basis function interpolant
$r(t) = \sum_{k=0}^{N} \lambda_k\,\phi(\lvert t - x_k \rvert, \varepsilon_k)$. -/
def rbfInterpolant {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), lam k * φ |t - x k| (ε k)

/-- Definitional unfolding of `rbfInterpolant`. -/
theorem rbfInterpolant_def {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam : Fin (N + 1) → ℝ) :
    rbfInterpolant φ x ε lam = fun t ↦ ∑ k : Fin (N + 1), lam k * φ |t - x k| (ε k) := by rfl

@[simp, grind =]
theorem rbfInterpolant_apply {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam : Fin (N + 1) → ℝ) (t : ℝ) :
    rbfInterpolant φ x ε lam t = ∑ k : Fin (N + 1), lam k * φ |t - x k| (ε k) := by rfl

/-- Dot-product form of `rbfInterpolant`. -/
theorem rbfInterpolant_eq_dotProduct {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam : Fin (N + 1) → ℝ)
    (t : ℝ) :
    rbfInterpolant φ x ε lam t = dotProduct lam (fun k ↦ φ |t - x k| (ε k)) := by
  rw [rbfInterpolant_apply]; rfl

/-- Evaluation of `rbfInterpolant` at the $i$-th interpolation node equals the $i$-th entry of
`rbfMatrix φ x ε *ᵥ lam`. -/
theorem rbfInterpolant_node_eq_mulVec {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    rbfInterpolant φ x ε lam (x i) = (rbfMatrix φ x ε *ᵥ lam) i := by
  simp only [rbfInterpolant_apply, Matrix.mulVec, dotProduct, rbfMatrix_apply, mul_comm]

/-- The nodal interpolation constraints $r(x_i) = u_i$ for $i = 0, \dots, N$ hold if and only if
`rbfMatrix φ x ε *ᵥ lam = u`. -/
theorem isInterpolant_iff_mulVec {N : ℕ} (φ : ℝ → ℝ → ℝ) (x ε lam u : Fin (N + 1) → ℝ) :
    (∀ i : Fin (N + 1), rbfInterpolant φ x ε lam (x i) = u i) ↔
      rbfMatrix φ x ε *ᵥ lam = u := by
  simp only [funext_iff, rbfInterpolant_node_eq_mulVec]

/-- The symmetric $2 \times 2$ matrix with unit diagonal and off-diagonal entry $a$. -/
def symmTwoByTwo (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else a

/-- Definitional unfolding of `symmTwoByTwo`. -/
theorem symmTwoByTwo_def (a : ℝ) :
    symmTwoByTwo a = Matrix.of fun i j ↦ if i = j then 1 else a := by rfl

@[simp, grind =]
theorem symmTwoByTwo_apply (a : ℝ) (i j : Fin 2) :
    symmTwoByTwo a i j = if i = j then 1 else a := by rfl

/-- Explicit inverse $(1 - a^2)^{-1} \begin{pmatrix} 1 & -a \\ -a & 1 \end{pmatrix}$ of
`symmTwoByTwo a` when $a^2 \ne 1$. -/
noncomputable def symmTwoByTwoInv (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - a ^ 2)⁻¹ • Matrix.of fun i j ↦ if i = j then 1 else -a

/-- Definitional unfolding of `symmTwoByTwoInv`. -/
theorem symmTwoByTwoInv_def (a : ℝ) :
    symmTwoByTwoInv a = (1 - a ^ 2)⁻¹ • Matrix.of fun i j ↦ if i = j then 1 else -a := by rfl

@[simp, grind =]
theorem symmTwoByTwoInv_apply (a : ℝ) (i j : Fin 2) :
    symmTwoByTwoInv a i j = (1 - a ^ 2)⁻¹ * (if i = j then 1 else -a) := by rfl

/-- Exact determinant of `symmTwoByTwo a`: $\det \begin{pmatrix} 1 & a \\ a & 1 \end{pmatrix}
= 1 - a^2$. -/
theorem symmTwoByTwo_det (a : ℝ) : (symmTwoByTwo a).det = 1 - a ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [symmTwoByTwo_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- Positivity of `(symmTwoByTwo a).det` under $a^2 < 1$. -/
theorem symmTwoByTwo_det_pos {a : ℝ} (ha : a ^ 2 < 1) : 0 < (symmTwoByTwo a).det := by
  rw [symmTwoByTwo_det]
  linarith

/-- Positivity of `(symmTwoByTwo a).det` under $\lvert a \rvert < 1$. -/
theorem symmTwoByTwo_det_pos_of_abs_lt {a : ℝ} (ha : |a| < 1) : 0 < (symmTwoByTwo a).det :=
  symmTwoByTwo_det_pos (by nlinarith [abs_lt.mp ha])

/-- Nonvanishing of `(symmTwoByTwo a).det` under $a^2 < 1$. -/
theorem symmTwoByTwo_det_ne_zero {a : ℝ} (ha : a ^ 2 < 1) : (symmTwoByTwo a).det ≠ 0 :=
  (symmTwoByTwo_det_pos ha).ne'

/-- Nonvanishing of `(symmTwoByTwo a).det` under $\lvert a \rvert < 1$. -/
theorem symmTwoByTwo_det_ne_zero_of_abs_lt {a : ℝ} (ha : |a| < 1) :
    (symmTwoByTwo a).det ≠ 0 :=
  (symmTwoByTwo_det_pos_of_abs_lt ha).ne'

/-- Right inverse identity for `symmTwoByTwo a` when $a^2 \ne 1$. -/
theorem symmTwoByTwo_mul_inv {a : ℝ} (ha : a ^ 2 ≠ 1) :
    symmTwoByTwo a * symmTwoByTwoInv a = 1 := by
  have hden : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmTwoByTwo_apply, symmTwoByTwoInv_apply] <;>
    field_simp [hden] <;> ring

/-- Left inverse identity for `symmTwoByTwo a` when $a^2 \ne 1$. -/
theorem symmTwoByTwo_inv_mul {a : ℝ} (ha : a ^ 2 ≠ 1) :
    symmTwoByTwoInv a * symmTwoByTwo a = 1 := by
  have hden : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmTwoByTwo_apply, symmTwoByTwoInv_apply] <;>
    field_simp [hden] <;> ring

/-- Invertibility (`IsUnit`) of `symmTwoByTwo a` when $a^2 < 1$. -/
theorem symmTwoByTwo_isUnit {a : ℝ} (ha : a ^ 2 < 1) : IsUnit (symmTwoByTwo a) :=
  ⟨⟨symmTwoByTwo a, symmTwoByTwoInv a, symmTwoByTwo_mul_inv ha.ne, symmTwoByTwo_inv_mul ha.ne⟩,
    rfl⟩

/-- Invertibility (`IsUnit`) of `symmTwoByTwo a` when $\lvert a \rvert < 1$. -/
theorem symmTwoByTwo_isUnit_of_abs_lt {a : ℝ} (ha : |a| < 1) : IsUnit (symmTwoByTwo a) :=
  symmTwoByTwo_isUnit (by nlinarith [abs_lt.mp ha])

/-- Explicit solution equivalence for the linear system `symmTwoByTwo a *ᵥ lam = u` whenever
$a^2 \ne 1$. -/
theorem symmTwoByTwo_mulVec_eq_iff {a : ℝ} (ha : a ^ 2 ≠ 1) (lam u : Fin 2 → ℝ) :
    symmTwoByTwo a *ᵥ lam = u ↔
      lam = ![(u 0 - a * u 1) / (1 - a ^ 2), (u 1 - a * u 0) / (1 - a ^ 2)] := by
  have hden : 1 - a ^ 2 ≠ 0 := sub_ne_zero.mpr ha.symm
  constructor
  · intro h
    have hinv : symmTwoByTwoInv a *ᵥ (symmTwoByTwo a *ᵥ lam) = symmTwoByTwoInv a *ᵥ u :=
      congrArg (symmTwoByTwoInv a *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, symmTwoByTwo_inv_mul ha, Matrix.one_mulVec] at hinv
    rw [hinv]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        symmTwoByTwoInv_apply, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        symmTwoByTwoInv_apply, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [ite_eq_right (by decide)]
      field_simp
      ring
  · rintro rfl
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        symmTwoByTwo_apply, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        symmTwoByTwo_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ite_eq_right (by decide)]
      field_simp
      ring

/-- Unique solvability of `symmTwoByTwo a *ᵥ lam = u` under $a^2 < 1$. -/
theorem existsUnique_symmTwoByTwo_mulVec {a : ℝ} (ha : a ^ 2 < 1) (u : Fin 2 → ℝ) :
    ∃! lam : Fin 2 → ℝ, symmTwoByTwo a *ᵥ lam = u :=
  ⟨![(u 0 - a * u 1) / (1 - a ^ 2), (u 1 - a * u 0) / (1 - a ^ 2)],
    (symmTwoByTwo_mulVec_eq_iff ha.ne _ u).mpr rfl,
    fun lam hlam ↦ (symmTwoByTwo_mulVec_eq_iff ha.ne lam u).mp hlam⟩

/-- Unique solvability of `symmTwoByTwo a *ᵥ lam = u` under $\lvert a \rvert < 1$. -/
theorem existsUnique_symmTwoByTwo_mulVec_of_abs_lt {a : ℝ} (ha : |a| < 1) (u : Fin 2 → ℝ) :
    ∃! lam : Fin 2 → ℝ, symmTwoByTwo a *ᵥ lam = u :=
  existsUnique_symmTwoByTwo_mulVec (by nlinarith [abs_lt.mp ha]) u

/-- Characterization of an arbitrary $2 \times 2$ matrix with unit diagonal and common
off-diagonal entry $a$. -/
theorem eq_symmTwoByTwo_of_entries {A : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (h00 : A 0 0 = 1) (h11 : A 1 1 = 1) (h01 : A 0 1 = a) (h10 : A 1 0 = a) :
    A = symmTwoByTwo a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]

/-- Unique solvability for any $2 \times 2$ symmetric matrix with unit diagonal and off-diagonal
entry $a$ satisfying $a^2 < 1$. -/
theorem existsUnique_twoByTwo_mulVec_of_entries {A : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}
    (h00 : A 0 0 = 1) (h11 : A 1 1 = 1) (h01 : A 0 1 = a) (h10 : A 1 0 = a)
    (ha : a ^ 2 < 1) (u : Fin 2 → ℝ) :
    ∃! lam : Fin 2 → ℝ, A *ᵥ lam = u := by
  rw [eq_symmTwoByTwo_of_entries h00 h11 h01 h10]
  exact existsUnique_symmTwoByTwo_mulVec ha u

/-- On two nodes `(x₀, x₁)` with constant shape parameter `ε`, any normalized profile satisfying
`φ 0 ε = 1` produces the symmetric matrix `symmTwoByTwo (φ |x₁ - x₀| ε)`. -/
theorem rbfMatrix_two_const (φ : ℝ → ℝ → ℝ) (h0 : ∀ ε, φ 0 ε = 1)
    (x₀ x₁ ε : ℝ) :
    rbfMatrix φ ![x₀, x₁] (fun _ ↦ ε) = symmTwoByTwo (φ |x₁ - x₀| ε) := by
  refine eq_symmTwoByTwo_of_entries ?_ ?_ ?_ ?_
  · simp [h0]
  · simp [h0]
  · simp [abs_sub_comm]
  · simp

/-- Explicit equivalence for the two-point interpolation constraints under `φ 0 ε = 1` and
`(φ |x₁ - x₀| ε) ^ 2 ≠ 1`. -/
theorem twoPoint_interpolates_iff_symmTwoByTwo (φ : ℝ → ℝ → ℝ) (h0 : ∀ ε, φ 0 ε = 1)
    {x₀ x₁ ε : ℝ} (ha : (φ |x₁ - x₀| ε) ^ 2 ≠ 1) (lam : Fin 2 → ℝ) (u₀ u₁ : ℝ) :
    (rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀ ∧
      rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) ↔
      lam = ![(u₀ - φ |x₁ - x₀| ε * u₁) / (1 - (φ |x₁ - x₀| ε) ^ 2),
        (u₁ - φ |x₁ - x₀| ε * u₀) / (1 - (φ |x₁ - x₀| ε) ^ 2)] := by
  have hiff : (rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀ ∧
      rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) ↔
      (∀ i : Fin 2, rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam (![x₀, x₁] i) = ![u₀, u₁] i) := by
    rw [Fin.forall_fin_two]
    rfl
  rw [hiff, isInterpolant_iff_mulVec, rbfMatrix_two_const φ h0,
    symmTwoByTwo_mulVec_eq_iff ha lam ![u₀, u₁]]
  simp

/-- Derivative formula for any two-point RBF interpolant from nodal basis derivatives. -/
theorem hasDerivAt_twoPointInterpolant (φ : ℝ → ℝ → ℝ) (x₀ x₁ ε : ℝ)
    (lam : Fin 2 → ℝ) {t d₀ d₁ : ℝ}
    (hd₀ : HasDerivAt (fun s ↦ φ |s - x₀| ε) d₀ t)
    (hd₁ : HasDerivAt (fun s ↦ φ |s - x₁| ε) d₁ t) :
    HasDerivAt (rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam) (lam 0 * d₀ + lam 1 * d₁) t := by
  have hfun : rbfInterpolant φ ![x₀, x₁] (fun _ ↦ ε) lam =
      fun s ↦ lam 0 * φ |s - x₀| ε + lam 1 * φ |s - x₁| ε := by
    ext s
    simp [rbfInterpolant_apply, Fin.sum_univ_two]
  rw [hfun]
  exact (hd₀.const_mul (lam 0)).add (hd₁.const_mul (lam 1))

end Papers.arxiv_2105_05446
