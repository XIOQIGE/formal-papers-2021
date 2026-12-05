module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.ReactivityStability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Appendix A: Two-Patch Migration Model and Source-Sink Counterexamples

This module formalizes Appendix A (Eq. (18), lines 992–1086) of
Peter D. Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients
in Marine Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Two-patch birth-migration splitting (Eq. (18), lines 995–1034)**: the diagonal
   birth matrix `migrationBirthMatrix`, the non-diagonal mortality-and-migration transfer matrix
   `migrationTransferMatrix`, the metapopulation generator `migrationMatrix`, determinant formula
   $\det V = d_1 d_2 + d_1 m_{12} + d_2 m_{21} > 0$, and verification that $V$ is a nonsingular
   M-matrix with Metzler generator $A = F - V$.
2. **Next-generation matrix, residence-time series, and patch indices (lines 1035–1053)**: explicit
   formulas for $V^{-1}$ and $K = F V^{-1}$, the convergent geometric-series expansion of $k_{11}$
   over round-trip migration cycles between patches $1$ and $2$ (both `HasSum` and `tsum` guarded
   by `Summable`), exact patch initial growth rates $\lambda_1 = b_1 - d_1$, $\lambda_2 = b_2 -
   d_2$, and exact patch reproduction numbers $R_1, R_2$.
3. **Asymptotic limits and source-sink vs. growth-rate counterexamples (lines 1054–1066)**:
   - As $d_2 \to +\infty$, $R_1 \to b_1 / (d_1 + m_{21})$, yielding both a general parametric
     regime ($0 < d_1 < b_1 < d_1 + m_{21}$) and a concrete numerical metapopulation where patch
     $1$ has positive initial growth rate ($\lambda_1 > 0$, hence $\ell_1$-reactive) yet is a sink
     ($R_1 < 1$).
   - Setting $d_1 = 2 b_1$ and taking $b_1 \to 0^+$ with $d_2, m_{21} > 0$, $R_1 \to b_2 / d_2$,
     yielding both a general parametric regime ($0 < d_2 < b_2$) and a concrete numerical
     metapopulation where patch $1$ is a source ($R_1 > 1$) yet has negative initial growth rate
     ($\lambda_1 < 0$, hence $\ell_1$-attenuating).
4. **Alternative diagonal-$V$ splitting counting immigrants as new births (lines 1067–1085)**:
   `migrationAltBirthMatrix` and `migrationAltTransferMatrix` generate the identical ODE matrix
   $\tilde{F} - \tilde{V} = F - V$, have $\tilde{R}_1 = (b_1 + m_{21}) / (d_1 + m_{21})$, and
   restore the exact equivalence $\lambda_j > 0 \iff \tilde{R}_j > 1$ (and $\lambda_j < 0 \iff
   \tilde{R}_j < 1$), demonstrating sensitivity of source-sink labels to the demographic splitting.

-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix Set
open scoped Matrix Topology

/-! ### 1. Two-patch migration matrices, determinant, and nonsingular M-matrix structure -/

section MatricesAndMMatrix

private lemma fin_two_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sup_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma inf_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun j _ ↦ ?_)
  fin_cases j
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Two-patch local birth matrix $F = \begin{bmatrix} b_1 & 0 \\ 0 & b_2 \end{bmatrix}$ of the
Appendix A migration system (Eq. (18)). -/
def migrationBirthMatrix (b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁, 0], ![0, b₂]]

/-- Definitional expansion of `migrationBirthMatrix`. -/
theorem migrationBirthMatrix_def (b₁ b₂ : ℝ) :
    migrationBirthMatrix b₁ b₂ = Matrix.of ![![b₁, 0], ![0, b₂]] := rfl

/-- `(0, 0)` entry of `migrationBirthMatrix`. -/
@[simp] theorem migrationBirthMatrix_zero_zero (b₁ b₂ : ℝ) :
    migrationBirthMatrix b₁ b₂ 0 0 = b₁ := rfl

/-- `(0, 1)` entry of `migrationBirthMatrix`. -/
@[simp] theorem migrationBirthMatrix_zero_one (b₁ b₂ : ℝ) :
    migrationBirthMatrix b₁ b₂ 0 1 = 0 := rfl

/-- `(1, 0)` entry of `migrationBirthMatrix`. -/
@[simp] theorem migrationBirthMatrix_one_zero (b₁ b₂ : ℝ) :
    migrationBirthMatrix b₁ b₂ 1 0 = 0 := rfl

/-- `(1, 1)` entry of `migrationBirthMatrix`. -/
@[simp] theorem migrationBirthMatrix_one_one (b₁ b₂ : ℝ) :
    migrationBirthMatrix b₁ b₂ 1 1 = b₂ := rfl

/-- `migrationBirthMatrix b₁ b₂` is entrywise nonnegative when `0 ≤ b₁` and `0 ≤ b₂`. -/
theorem isEntrywiseNonneg_migrationBirthMatrix {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [hb₁, hb₂]

/-- Two-patch mortality-and-migration transfer matrix
$V = \begin{bmatrix} d_1 + m_{21} & -m_{12} \\ -m_{21} & d_2 + m_{12} \end{bmatrix}$ of Appendix A
(lines 1030–1034), where $d_i$ is mortality on patch $i$ and $m_{ij}$ is migration from patch $j$
to patch $i$. -/
def migrationTransferMatrix (d₁ d₂ m₁₂ m₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![d₁ + m₂₁, -m₁₂], ![-m₂₁, d₂ + m₁₂]]

/-- Definitional expansion of `migrationTransferMatrix`. -/
theorem migrationTransferMatrix_def (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ = Matrix.of ![![d₁ + m₂₁, -m₁₂], ![-m₂₁, d₂ + m₁₂]] := rfl

/-- `(0, 0)` entry of `migrationTransferMatrix`. -/
@[simp] theorem migrationTransferMatrix_zero_zero (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ 0 0 = d₁ + m₂₁ := rfl

/-- `(0, 1)` entry of `migrationTransferMatrix`. -/
@[simp] theorem migrationTransferMatrix_zero_one (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ 0 1 = -m₁₂ := rfl

/-- `(1, 0)` entry of `migrationTransferMatrix`. -/
@[simp] theorem migrationTransferMatrix_one_zero (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ 1 0 = -m₂₁ := rfl

/-- `(1, 1)` entry of `migrationTransferMatrix`. -/
@[simp] theorem migrationTransferMatrix_one_one (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ 1 1 = d₂ + m₁₂ := rfl

/-- Full two-patch migration generator $A = F - V$ of Eq. (18). -/
def migrationMatrix (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁

/-- Definitional expansion of `migrationMatrix`. -/
theorem migrationMatrix_def (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationMatrix b₁ b₂ d₁ d₂ m₁₂ m₂₁ =
      migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ := rfl

/-- Explicit `2 × 2` matrix entries of `migrationMatrix`. -/
theorem migrationMatrix_eq_of (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationMatrix b₁ b₂ d₁ d₂ m₁₂ m₂₁ =
      Matrix.of ![![b₁ - d₁ - m₂₁, m₁₂], ![m₂₁, b₂ - d₂ - m₁₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [migrationMatrix] <;> ring

/-- `migrationTransferMatrix` is a Z-matrix whenever migration rates `m₁₂, m₂₁` are nonnegative. -/
theorem isZMatrix_migrationTransferMatrix (d₁ d₂ : ℝ) {m₁₂ m₂₁ : ℝ}
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa using by linarith

/-- The two-patch migration generator $F - V$ is Metzler whenever `0 ≤ m₁₂` and `0 ≤ m₂₁`. -/
theorem isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix (b₁ b₂ d₁ d₂ : ℝ)
    {m₁₂ m₂₁ : ℝ} (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [hm₁₂, hm₂₁]

/-- `migrationMatrix` is a Metzler matrix whenever `0 ≤ m₁₂` and `0 ≤ m₂₁`. -/
theorem isMetzler_migrationMatrix (b₁ b₂ d₁ d₂ : ℝ) {m₁₂ m₂₁ : ℝ}
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationMatrix b₁ b₂ d₁ d₂ m₁₂ m₂₁).IsMetzler :=
  isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix b₁ b₂ d₁ d₂ hm₁₂ hm₂₁

/-- Determinant identity $\det V = d_1 d_2 + d_1 m_{12} + d_2 m_{21}$ for
`migrationTransferMatrix`. -/
theorem det_migrationTransferMatrix (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).det = d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁ := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Strict positivity of `(migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).det` when `0 < d₁`, `0 < d₂`,
`0 ≤ m₁₂`, and `0 ≤ m₂₁`. -/
theorem det_migrationTransferMatrix_pos {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    0 < (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).det := by
  rw [det_migrationTransferMatrix]; positivity

/-- For `0 < d₁`, `0 < d₂`, `0 ≤ m₁₂`, and `0 ≤ m₂₁`, `migrationTransferMatrix d₁ d₂ m₁₂ m₂₁` is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_migrationTransferMatrix {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix := by
  refine Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_migrationTransferMatrix d₁ d₂ hm₁₂ hm₂₁, Matrix.isPMatrix_iff.mpr fun s hs ↦ ?_⟩
  by_cases hsu : s = Finset.univ
  · subst hsu; rw [Matrix.principalMinor_univ]
    exact det_migrationTransferMatrix_pos hd₁ hd₂ hm₁₂ hm₂₁
  · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl
    · rw [Matrix.principalMinor_singleton, migrationTransferMatrix_zero_zero]; positivity
    · rw [Matrix.principalMinor_singleton, migrationTransferMatrix_one_one]; positivity

end MatricesAndMMatrix

/-! ### 2. Explicit inverse, next-generation matrix, geometric series, and patch indices -/

section NextGenAndGeometricSeries

private lemma inv_migrationTransferMatrix_of_det_ne_zero {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hdet : d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁ ≠ 0) :
    (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁)⁻¹ =
      Matrix.of ![![(d₂ + m₁₂) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    m₁₂ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)],
                  ![m₂₁ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    (d₁ + m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)]] := by
  set Δ : ℝ := d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁ with hΔ_def
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [migrationTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdet] <;> rw [hΔ_def] <;> ring

/-- Explicit `2 × 2` inverse of `migrationTransferMatrix` for `0 < d₁`, `0 < d₂`, `0 ≤ m₁₂`, and
`0 ≤ m₂₁`. -/
theorem inv_migrationTransferMatrix {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁)⁻¹ =
      Matrix.of ![![(d₂ + m₁₂) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    m₁₂ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)],
                  ![m₂₁ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    (d₁ + m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)]] := by
  have hpos := det_migrationTransferMatrix_pos hd₁ hd₂ hm₁₂ hm₂₁
  rw [det_migrationTransferMatrix] at hpos
  exact inv_migrationTransferMatrix_of_det_ne_zero hpos.ne'

/-- Explicit next-generation matrix $K = F V^{-1}$ for the two-patch migration model (Appendix A,
lines 1035–1038). -/
theorem nextGenMatrix_migration (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    nextGenMatrix (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) =
      Matrix.of ![![b₁ * (d₂ + m₁₂) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    b₁ * m₁₂ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)],
                  ![b₂ * m₂₁ / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁),
                    b₂ * (d₁ + m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁)]] := by
  rw [nextGenMatrix_def, inv_migrationTransferMatrix hd₁ hd₂ hm₁₂ hm₂₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [migrationBirthMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_div_assoc]

/-- Determinant-denominated form of `nextGenMatrix_migration` (lines 1035–1038). -/
theorem nextGenMatrix_migration_eq_div_det (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    nextGenMatrix (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) =
      let det := (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).det
      Matrix.of ![![b₁ * (d₂ + m₁₂) / det, b₁ * m₁₂ / det],
                  ![b₂ * m₂₁ / det, b₂ * (d₁ + m₂₁) / det]] := by
  dsimp only; rw [det_migrationTransferMatrix, nextGenMatrix_migration b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁]

/-- Top-left `(0, 0)` entry $k_{11}$ of the migration next-generation matrix. -/
theorem nextGenMatrix_migration_zero_zero (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    nextGenMatrix (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 0 =
      b₁ * (d₂ + m₁₂) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) := by
  rw [nextGenMatrix_migration b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁]; rfl

/-- **Residence-time geometric series for $k_{11}$ (Appendix A, line 1044, `HasSum` form)**:
summing expected offspring produced on patch $1$ across $i \ge 0$ round-trip migrations
$1 \to 2 \to 1$ converges to $k_{11}$. -/
theorem hasSum_migration_nextGenMatrix_zero_zero (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    HasSum (fun i : ℕ ↦
        (b₁ / (m₂₁ + d₁)) * ((m₂₁ / (m₂₁ + d₁)) * (m₁₂ / (m₁₂ + d₂))) ^ i)
      (nextGenMatrix (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 0) := by
  have hd₁m : 0 < m₂₁ + d₁ := by positivity
  have hd₂m : 0 < m₁₂ + d₂ := by positivity
  have hdet_pos := det_migrationTransferMatrix_pos hd₁ hd₂ hm₁₂ hm₂₁
  rw [det_migrationTransferMatrix] at hdet_pos
  let r : ℝ := (m₂₁ / (m₂₁ + d₁)) * (m₁₂ / (m₁₂ + d₂))
  have hr₀ : 0 ≤ r := mul_nonneg (div_nonneg hm₂₁ hd₁m.le) (div_nonneg hm₁₂ hd₂m.le)
  have hr₁_le : m₂₁ / (m₂₁ + d₁) ≤ 1 := div_le_one_of_le₀ (by linarith) hd₁m.le
  have hr₂_lt : m₁₂ / (m₁₂ + d₂) < 1 := (div_lt_one hd₂m).mpr (by linarith)
  have hr_lt : r < 1 :=
    (mul_le_mul_of_nonneg_right hr₁_le (div_nonneg hm₁₂ hd₂m.le)).trans_lt (by simpa using hr₂_lt)
  have hgeom := (hasSum_geometric_of_lt_one hr₀ hr_lt).mul_left (b₁ / (m₂₁ + d₁))
  have h1mr_eq : 1 - r = (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) / ((m₂₁ + d₁) * (m₁₂ + d₂)) := by
    dsimp only [r]; field_simp [hd₁m.ne', hd₂m.ne']; ring
  have hval : (b₁ / (m₂₁ + d₁)) * (1 - r)⁻¹ =
      b₁ * (d₂ + m₁₂) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) := by
    rw [h1mr_eq, inv_div]; field_simp [hd₁m.ne', hdet_pos.ne']; ring
  rw [nextGenMatrix_migration_zero_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁, ← hval]
  exact hgeom

/-- Summability guard for the geometric-series expansion of $k_{11}$ (line 1044). -/
theorem summable_migration_nextGenMatrix_zero_zero (b₁ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    Summable (fun i : ℕ ↦
      (b₁ / (m₂₁ + d₁)) * ((m₂₁ / (m₂₁ + d₁)) * (m₁₂ / (m₁₂ + d₂))) ^ i) :=
  (hasSum_migration_nextGenMatrix_zero_zero b₁ 0 hd₁ hd₂ hm₁₂ hm₂₁).summable

/-- **Residence-time geometric series for $k_{11}$ (Appendix A, line 1044, `tsum` form)**:
$\sum_{i=0}^\infty \frac{b_1}{m_{21} + d_1}
\left(\frac{m_{21}}{m_{21} + d_1}\frac{m_{12}}{m_{12} + d_2}\right)^i = k_{11}$. -/
theorem tsum_migration_nextGenMatrix_zero_zero (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (∑' i : ℕ, (b₁ / (m₂₁ + d₁)) * ((m₂₁ / (m₂₁ + d₁)) * (m₁₂ / (m₁₂ + d₂))) ^ i) =
      nextGenMatrix (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 0 :=
  (hasSum_migration_nextGenMatrix_zero_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁).tsum_eq

/-- Exact patch 1 initial growth rate $\lambda_1 = b_1 - d_1$ (Appendix A, line 1051): conservative
migration cancels out of column sums. -/
theorem patchInitialGrowthRate_migration_zero (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) :
    patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 = b₁ - d₁ := by
  rw [patchInitialGrowthRate_eq_colSum, Fin.sum_univ_two]; simp; ring

/-- Exact patch 2 initial growth rate $\lambda_2 = b_2 - d_2$. -/
theorem patchInitialGrowthRate_migration_one (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) :
    patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 = b₂ - d₂ := by
  rw [patchInitialGrowthRate_eq_colSum, Fin.sum_univ_two]; simp; ring

/-- Closed-form $\ell_1$ reactivity $\bar{\sigma}_1 = \max(b_1 - d_1, b_2 - d_2)$ of the two-patch
migration system when `0 ≤ m₁₂` and `0 ≤ m₂₁`. -/
theorem l1Reactivity_migration (b₁ b₂ d₁ d₂ : ℝ) {m₁₂ m₂₁ : ℝ}
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    l1Reactivity (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) =
      max (b₁ - d₁) (b₂ - d₂) := by
  rw [l1Reactivity_eq_sup_patchInitialGrowthRate
      (isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix b₁ b₂ d₁ d₂ hm₁₂ hm₂₁),
    sup_univ_fin_two, patchInitialGrowthRate_migration_zero, patchInitialGrowthRate_migration_one]

/-- Closed-form $\ell_1$ attenuation $\underline{\sigma}_1 = \min(b_1 - d_1, b_2 - d_2)$ of the
two-patch migration system when `0 ≤ m₁₂` and `0 ≤ m₂₁`. -/
theorem l1Attenuation_migration (b₁ b₂ d₁ d₂ : ℝ) {m₁₂ m₂₁ : ℝ}
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    l1Attenuation (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) =
      min (b₁ - d₁) (b₂ - d₂) := by
  rw [l1Attenuation_eq_inf_patchInitialGrowthRate
      (isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix b₁ b₂ d₁ d₂ hm₁₂ hm₂₁),
    inf_univ_fin_two, patchInitialGrowthRate_migration_zero, patchInitialGrowthRate_migration_one]

/-- Exact patch 1 reproduction number
$R_1 = \frac{b_1 d_2 + b_1 m_{12} + b_2 m_{21}}{d_1 d_2 + d_1 m_{12} + d_2 m_{21}}$ (Appendix A,
line 1052). -/
theorem patchReprodNumber_migration_zero (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchReprodNumber (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 =
      (b₁ * d₂ + b₁ * m₁₂ + b₂ * m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) := by
  rw [patchReprodNumber_def, nextGenMatrix_migration b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact patch 2 reproduction number
$R_2 = \frac{b_1 m_{12} + b_2 d_1 + b_2 m_{21}}{d_1 d_2 + d_1 m_{12} + d_2 m_{21}}$. -/
theorem patchReprodNumber_migration_one (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchReprodNumber (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 =
      (b₁ * m₁₂ + b₂ * d₁ + b₂ * m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) := by
  rw [patchReprodNumber_def, nextGenMatrix_migration b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end NextGenAndGeometricSeries

/-! ### 3. Asymptotic limits and source-sink vs. initial-growth counterexamples -/

section AsymptoticsAndCounterexamples

/-- **High-mortality limit on patch 2 (Appendix A, line 1057)**: as $d_2 \to +\infty$, the patch 1
reproduction number $R_1$ converges to $b_1 / (d_1 + m_{21})$. -/
theorem tendsto_patchReprodNumber_migration_zero_atTop (b₁ b₂ : ℝ) {d₁ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    Tendsto (fun d₂ : ℝ ↦ patchReprodNumber
        (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0)
      atTop (𝓝 (b₁ / (d₁ + m₂₁))) := by
  have hdenom_ne : d₁ + m₂₁ ≠ 0 := (add_pos_of_pos_of_nonneg hd₁ hm₂₁).ne'
  have hnum : Tendsto (fun d₂ : ℝ ↦ b₁ + (b₁ * m₁₂ + b₂ * m₂₁) * d₂⁻¹)
      atTop (𝓝 (b₁ + (b₁ * m₁₂ + b₂ * m₂₁) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hden : Tendsto (fun d₂ : ℝ ↦ (d₁ + m₂₁) + (d₁ * m₁₂) * d₂⁻¹)
      atTop (𝓝 ((d₁ + m₂₁) + (d₁ * m₁₂) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  simp only [mul_zero, add_zero] at hnum hden
  have hlim : Tendsto (fun d₂ : ℝ ↦
        (b₁ + (b₁ * m₁₂ + b₂ * m₂₁) * d₂⁻¹) / ((d₁ + m₂₁) + (d₁ * m₁₂) * d₂⁻¹))
      atTop (𝓝 (b₁ / (d₁ + m₂₁))) := hnum.div hden hdenom_ne
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d₂ hd₂
  rw [patchReprodNumber_migration_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁]
  calc (b₁ + (b₁ * m₁₂ + b₂ * m₂₁) * d₂⁻¹) / ((d₁ + m₂₁) + (d₁ * m₁₂) * d₂⁻¹)
    _ = ((b₁ + (b₁ * m₁₂ + b₂ * m₂₁) * d₂⁻¹) * d₂) /
          (((d₁ + m₂₁) + (d₁ * m₁₂) * d₂⁻¹) * d₂) :=
        (mul_div_mul_right _ _ hd₂.ne').symm
    _ = (b₁ * d₂ + b₁ * m₁₂ + b₂ * m₂₁) / (d₁ * d₂ + d₁ * m₁₂ + d₂ * m₂₁) := by
        congr 1 <;> · simp only [add_mul, mul_assoc, inv_mul_cancel₀ hd₂.ne', mul_one]; ring

/-- **Parametric sink-yet-growing regime (Appendix A, lines 1057–1059)**: whenever
$0 < d_1 < b_1 < d_1 + m_{21}$, $0 \le b_2$, and $0 \le m_{12}$ (with $0 < m_{21}$), there exists a
threshold $D > 0$ such that for all $d_2 > D$, patch $1$ has strictly positive initial growth rate
($\lambda_1 > 0$, making the metapopulation $\ell_1$-reactive) yet is classified as a sink
($R_1 < 1$). -/
theorem exists_pos_patchInitialGrowthRate_and_isSinkPatch_atTop {b₁ b₂ d₁ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₁b₁ : d₁ < b₁) (hb₂ : 0 ≤ b₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 < m₂₁)
    (hb₁_lt : b₁ < d₁ + m₂₁) :
    ∃ D > 0, ∀ d₂ > D,
      (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg ∧
      (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix ∧
      0 < patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ∧
      IsL1Reactive (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) ∧
      IsSinkPatch (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 := by
  have hgap : 0 < d₁ + m₂₁ - b₁ := sub_pos.mpr hb₁_lt
  have hnum_nn : 0 ≤ (b₁ - d₁) * m₁₂ + b₂ * m₂₁ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hd₁b₁.le) hm₁₂) (mul_nonneg hb₂ hm₂₁.le)
  let D : ℝ := 1 + ((b₁ - d₁) * m₁₂ + b₂ * m₂₁) / (d₁ + m₂₁ - b₁)
  have hD_pos : 0 < D := by dsimp only [D]; linarith [div_nonneg hnum_nn hgap.le]
  refine ⟨D, hD_pos, fun d₂ hd₂D ↦ ?_⟩
  have hd₂ : 0 < d₂ := hD_pos.trans hd₂D
  have hF : (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg :=
    isEntrywiseNonneg_migrationBirthMatrix (hd₁.trans hd₁b₁).le hb₂
  have hV : (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix :=
    isNonsingularMMatrix_migrationTransferMatrix hd₁ hd₂ hm₁₂ hm₂₁.le
  have hgrowth : 0 < patchInitialGrowthRate
      (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 := by
    rw [patchInitialGrowthRate_migration_zero]; exact sub_pos.mpr hd₁b₁
  have hre : IsL1Reactive
      (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) :=
    (isL1Reactive_iff_exists_pos_patchInitialGrowthRate
      (isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix b₁ b₂ d₁ d₂ hm₁₂ hm₂₁.le)).mpr
      ⟨0, hgrowth⟩
  refine ⟨hF, hV, hgrowth, hre, ?_⟩
  rw [isSinkPatch_iff, patchReprodNumber_migration_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁.le]
  have hdet_pos := det_migrationTransferMatrix_pos hd₁ hd₂ hm₁₂ hm₂₁.le
  rw [det_migrationTransferMatrix] at hdet_pos
  rw [div_lt_one hdet_pos]
  have hlt : ((b₁ - d₁) * m₁₂ + b₂ * m₂₁) / (d₁ + m₂₁ - b₁) < d₂ := by
    dsimp only [D] at hd₂D; linarith
  linarith [(div_lt_iff₀ hgap).mp hlt]

/-- **Explicit numerical witness (Appendix A, line 1059)**: at
$(b_1, b_2, d_1, d_2, m_{12}, m_{21}) = (2, 1, 1, 4, 1, 2)$, patch $1$ has strictly positive
initial growth rate $\lambda_1 = 1 > 0$ (so the metapopulation is $\ell_1$-reactive), yet both
patches are sinks ($R_1 = 12/13 < 1$ and $R_2 = 5/13 < 1$). -/
theorem exists_migration_pos_growth_reactive_and_isSinkPatch :
    ∃ b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < m₁₂ ∧ 0 < m₂₁ ∧
      (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg ∧
      (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix ∧
      patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 = 1 ∧
      0 < patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ∧
      IsL1Reactive (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) ∧
      patchReprodNumber (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 =
        12 / 13 ∧
      IsSinkPatch (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ∧
      IsSinkPatch (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 := by
  refine ⟨2, 1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isEntrywiseNonneg_migrationBirthMatrix (by norm_num) (by norm_num),
    isNonsingularMMatrix_migrationTransferMatrix (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [patchInitialGrowthRate_migration_zero]; norm_num
  · rw [patchInitialGrowthRate_migration_zero]; norm_num
  · rw [isL1Reactive_iff, l1Reactivity_migration 2 1 1 4 (by norm_num) (by norm_num)]; norm_num
  · rw [patchReprodNumber_migration_zero 2 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · rw [isSinkPatch_iff, patchReprodNumber_migration_zero 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num
  · rw [isSinkPatch_iff, patchReprodNumber_migration_one 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num

/-- **Vanishing-birth limit on patch 1 with $d_1 = 2 b_1$ (Appendix A, lines 1061–1064)**: for
$d_2 > 0$, $m_{12} \ge 0$, and $m_{21} > 0$, as $b_1 \to 0^+$ along $(0, \infty)$, the patch 1
reproduction number $R_1|_{d_1 = 2 b_1}$ converges to $b_2 / d_2$. -/
theorem tendsto_patchReprodNumber_migration_two_mul_zero_nhdsGT (b₂ : ℝ) {d₂ m₁₂ m₂₁ : ℝ}
    (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 < m₂₁) :
    Tendsto (fun b₁ : ℝ ↦ patchReprodNumber
        (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) 0)
      (𝓝[>] 0) (𝓝 (b₂ / d₂)) := by
  have hdm_ne : d₂ * m₂₁ ≠ 0 := (mul_pos hd₂ hm₂₁).ne'
  have hnum_cont : ContinuousAt (fun b₁ : ℝ ↦ b₁ * d₂ + b₁ * m₁₂ + b₂ * m₂₁) 0 := by fun_prop
  have hden_cont : ContinuousAt (fun b₁ : ℝ ↦ 2 * b₁ * d₂ + 2 * b₁ * m₁₂ + d₂ * m₂₁) 0 := by
    fun_prop
  have hden0 : (2 * (0 : ℝ) * d₂ + 2 * (0 : ℝ) * m₁₂ + d₂ * m₂₁) ≠ 0 := by simpa using hdm_ne
  have hlim : Tendsto (fun b₁ : ℝ ↦
        (b₁ * d₂ + b₁ * m₁₂ + b₂ * m₂₁) / (2 * b₁ * d₂ + 2 * b₁ * m₁₂ + d₂ * m₂₁))
      (𝓝 0) (𝓝 ((0 * d₂ + 0 * m₁₂ + b₂ * m₂₁) / (2 * 0 * d₂ + 2 * 0 * m₁₂ + d₂ * m₂₁))) :=
    hnum_cont.tendsto.div hden_cont.tendsto hden0
  have hval : (0 * d₂ + 0 * m₁₂ + b₂ * m₂₁) / (2 * 0 * d₂ + 2 * 0 * m₁₂ + d₂ * m₂₁) =
      b₂ / d₂ := by
    simp only [zero_mul, mul_zero, zero_add]; exact mul_div_mul_right b₂ d₂ hm₂₁.ne'
  rw [hval] at hlim
  refine (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b₁ (hb₁ : 0 < b₁)
  exact (patchReprodNumber_migration_zero b₁ b₂ (mul_pos zero_lt_two hb₁) hd₂ hm₁₂ hm₂₁.le).symm

/-- **Parametric source-yet-decaying regime (Appendix A, lines 1063–1065)**: for $0 < d_2 < b_2$,
$0 \le m_{12}$, and $0 < m_{21}$, there exists $B > 0$ such that for every $b_1 \in (0, B)$ with
$d_1 = 2 b_1$, patch $1$ is classified as a source ($R_1 > 1$) yet has strictly negative initial
growth rate ($\lambda_1 = -b_1 < 0$, so the metapopulation attenuates in $\ell_1$). -/
theorem exists_isSourcePatch_and_neg_patchInitialGrowthRate_nhdsGT {b₂ d₂ m₁₂ m₂₁ : ℝ}
    (hd₂ : 0 < d₂) (hd₂b₂ : d₂ < b₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 < m₂₁) :
    ∃ B > 0, ∀ b₁ ∈ Set.Ioo 0 B,
      (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg ∧
      (migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁).IsNonsingularMMatrix ∧
      IsSourcePatch (migrationBirthMatrix b₁ b₂)
        (migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) 0 ∧
      patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) 0 < 0 ∧
      AttenuatesL1
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) := by
  have hd₂m : 0 < d₂ + m₁₂ := add_pos_of_pos_of_nonneg hd₂ hm₁₂
  let B : ℝ := (b₂ - d₂) * m₂₁ / (d₂ + m₁₂)
  have hB_pos : 0 < B := div_pos (mul_pos (sub_pos.mpr hd₂b₂) hm₂₁) hd₂m
  refine ⟨B, hB_pos, fun b₁ ⟨hb₁_pos, hb₁_lt⟩ ↦ ?_⟩
  have hd₁ : 0 < 2 * b₁ := mul_pos zero_lt_two hb₁_pos
  have hF : (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg :=
    isEntrywiseNonneg_migrationBirthMatrix hb₁_pos.le (hd₂.trans hd₂b₂).le
  have hV : (migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁).IsNonsingularMMatrix :=
    isNonsingularMMatrix_migrationTransferMatrix hd₁ hd₂ hm₁₂ hm₂₁.le
  have hgrowth : patchInitialGrowthRate
      (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) 0 < 0 := by
    rw [patchInitialGrowthRate_migration_zero]; linarith
  have hatt : AttenuatesL1
      (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix (2 * b₁) d₂ m₁₂ m₂₁) :=
    (attenuatesL1_iff_exists_neg_patchInitialGrowthRate
      (isMetzler_migrationBirthMatrix_sub_migrationTransferMatrix b₁ b₂ (2 * b₁) d₂
        hm₁₂ hm₂₁.le)).mpr ⟨0, hgrowth⟩
  refine ⟨hF, hV, ?_, hgrowth, hatt⟩
  rw [isSourcePatch_iff, patchReprodNumber_migration_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁.le]
  have hdet_pos := det_migrationTransferMatrix_pos hd₁ hd₂ hm₁₂ hm₂₁.le
  rw [det_migrationTransferMatrix] at hdet_pos
  rw [one_lt_div hdet_pos]
  linarith [(lt_div_iff₀ hd₂m).mp hb₁_lt]

/-- **Explicit numerical witness (Appendix A, line 1065)**: at
$(b_1, b_2, d_1, d_2, m_{12}, m_{21}) = (1, 4, 2, 1, 1, 2)$ (satisfying $d_1 = 2 b_1$), patch $1$
is a source ($R_1 = 5/3 > 1$) yet has strictly negative initial growth rate $\lambda_1 = -1 < 0$
(so the metapopulation attenuates in $\ell_1$). -/
theorem exists_migration_isSourcePatch_and_neg_growth_attenuates :
    ∃ b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧ d₁ = 2 * b₁ ∧ 0 < d₂ ∧ 0 < m₁₂ ∧ 0 < m₂₁ ∧
      (migrationBirthMatrix b₁ b₂).IsEntrywiseNonneg ∧
      (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix ∧
      patchReprodNumber (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 =
        5 / 3 ∧
      IsSourcePatch (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ∧
      patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 = -1 ∧
      patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 < 0 ∧
      AttenuatesL1 (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) := by
  refine ⟨1, 4, 2, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isEntrywiseNonneg_migrationBirthMatrix (by norm_num) (by norm_num),
    isNonsingularMMatrix_migrationTransferMatrix (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [patchReprodNumber_migration_zero 1 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  · rw [isSourcePatch_iff, patchReprodNumber_migration_zero 1 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num
  · rw [patchInitialGrowthRate_migration_zero]; norm_num
  · rw [patchInitialGrowthRate_migration_zero]; norm_num
  · rw [attenuatesL1_iff, l1Attenuation_migration 1 4 2 1 (by norm_num) (by norm_num)]; norm_num

end AsymptoticsAndCounterexamples

/-! ### 4. Alternative diagonal-$V$ splitting counting immigrants as new births -/

section AlternativeSplitting

/-- Alternative birth-and-immigration matrix
$\tilde{F} = \begin{bmatrix} b_1 & m_{12} \\ m_{21} & b_2 \end{bmatrix}$ of Appendix A (lines
1067–1085), treating arriving migrants as newly recruited individuals on the destination patch. -/
def migrationAltBirthMatrix (b₁ b₂ m₁₂ m₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b₁, m₁₂], ![m₂₁, b₂]]

/-- Definitional expansion of `migrationAltBirthMatrix`. -/
theorem migrationAltBirthMatrix_def (b₁ b₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ = Matrix.of ![![b₁, m₁₂], ![m₂₁, b₂]] := rfl

/-- `(0, 0)` entry of `migrationAltBirthMatrix`. -/
@[simp] theorem migrationAltBirthMatrix_zero_zero (b₁ b₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ 0 0 = b₁ := rfl

/-- `(0, 1)` entry of `migrationAltBirthMatrix`. -/
@[simp] theorem migrationAltBirthMatrix_zero_one (b₁ b₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ 0 1 = m₁₂ := rfl

/-- `(1, 0)` entry of `migrationAltBirthMatrix`. -/
@[simp] theorem migrationAltBirthMatrix_one_zero (b₁ b₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ 1 0 = m₂₁ := rfl

/-- `(1, 1)` entry of `migrationAltBirthMatrix`. -/
@[simp] theorem migrationAltBirthMatrix_one_one (b₁ b₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ 1 1 = b₂ := rfl

/-- `migrationAltBirthMatrix` is entrywise nonnegative when birth and migration rates are
nonnegative. -/
theorem isEntrywiseNonneg_migrationAltBirthMatrix {b₁ b₂ m₁₂ m₂₁ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁).IsEntrywiseNonneg := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [hb₁, hb₂, hm₁₂, hm₂₁]

/-- Alternative diagonal loss-and-emigration matrix
$\tilde{V} = \mathrm{diag}(d_1 + m_{21}, d_2 + m_{12})$ of Appendix A (lines 1067–1085). -/
def migrationAltTransferMatrix (d₁ d₂ m₁₂ m₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![d₁ + m₂₁, d₂ + m₁₂]

/-- Definitional expansion of `migrationAltTransferMatrix`. -/
theorem migrationAltTransferMatrix_def (d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁ = Matrix.diagonal ![d₁ + m₂₁, d₂ + m₁₂] := rfl

/-- `migrationAltTransferMatrix` is a nonsingular M-matrix iff `0 < d₁ + m₂₁` and
`0 < d₂ + m₁₂`. -/
theorem isNonsingularMMatrix_migrationAltTransferMatrix_iff {d₁ d₂ m₁₂ m₂₁ : ℝ} :
    (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix ↔
      0 < d₁ + m₂₁ ∧ 0 < d₂ + m₁₂ := by
  refine ⟨fun h ↦ ⟨by simpa [migrationAltTransferMatrix] using h.diag_pos 0,
      by simpa [migrationAltTransferMatrix] using h.diag_pos 1⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  rw [migrationAltTransferMatrix_def]
  refine Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨Matrix.isZMatrix_diagonal _, Matrix.isPMatrix_iff.mpr fun s hs ↦ ?_⟩
  by_cases hsu : s = Finset.univ
  · subst hsu; rw [Matrix.principalMinor_univ, Matrix.det_fin_two]; simp [mul_pos h₀ h₁]
  · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl <;>
      simp [Matrix.principalMinor_singleton, h₀, h₁]

/-- For `0 < d₁`, `0 < d₂`, `0 ≤ m₁₂`, and `0 ≤ m₂₁`, `migrationAltTransferMatrix` is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_migrationAltTransferMatrix {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁).IsNonsingularMMatrix :=
  isNonsingularMMatrix_migrationAltTransferMatrix_iff.mpr
    ⟨add_pos_of_pos_of_nonneg hd₁ hm₂₁, add_pos_of_pos_of_nonneg hd₂ hm₁₂⟩

/-- **Splitting invariance of the ODE generator (Appendix A, line 1071)**: the alternative
diagonal-$\tilde{V}$ splitting $\tilde{F} - \tilde{V}$ equals the original migration generator
$F - V$. -/
theorem migrationAltBirthMatrix_sub_migrationAltTransferMatrix (b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ) :
    migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ - migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁ =
      migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [migrationAltBirthMatrix, migrationAltTransferMatrix, migrationBirthMatrix,
      migrationTransferMatrix]

private lemma inv_migrationAltTransferMatrix_of_ne_zero {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (h₁ : d₁ + m₂₁ ≠ 0) (h₂ : d₂ + m₁₂ ≠ 0) :
    (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁)⁻¹ =
      Matrix.diagonal ![(d₁ + m₂₁)⁻¹, (d₂ + m₁₂)⁻¹] :=
  Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [migrationAltTransferMatrix, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]

/-- Explicit next-generation matrix
$\tilde{K} = \tilde{F} \tilde{V}^{-1} = \begin{bmatrix} b_1 / (d_1 + m_{21}) &
m_{12} / (d_2 + m_{12}) \\ m_{21} / (d_1 + m_{21}) & b_2 / (d_2 + m_{12}) \end{bmatrix}$ under the
alternative diagonal-$\tilde{V}$ splitting (lines 1073–1077). -/
theorem nextGenMatrix_migrationAlt (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    nextGenMatrix (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) =
      Matrix.of ![![b₁ / (d₁ + m₂₁), m₁₂ / (d₂ + m₁₂)],
                  ![m₂₁ / (d₁ + m₂₁), b₂ / (d₂ + m₁₂)]] := by
  have h₁ : d₁ + m₂₁ ≠ 0 := (add_pos_of_pos_of_nonneg hd₁ hm₂₁).ne'
  have h₂ : d₂ + m₁₂ ≠ 0 := (add_pos_of_pos_of_nonneg hd₂ hm₁₂).ne'
  rw [nextGenMatrix_def, inv_migrationAltTransferMatrix_of_ne_zero h₁ h₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [migrationAltBirthMatrix, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- Patch 1 reproduction number $\tilde{R}_1 = (b_1 + m_{21}) / (d_1 + m_{21})$ under the
alternative diagonal-$\tilde{V}$ splitting (line 1078). -/
theorem patchReprodNumber_migrationAlt_zero (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchReprodNumber (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 =
      (b₁ + m₂₁) / (d₁ + m₂₁) := by
  rw [patchReprodNumber_def, nextGenMatrix_migrationAlt b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁, Fin.sum_univ_two]
  simp [add_div]

/-- Patch 2 reproduction number $\tilde{R}_2 = (b_2 + m_{12}) / (d_2 + m_{12})$ under the
alternative diagonal-$\tilde{V}$ splitting. -/
theorem patchReprodNumber_migrationAlt_one (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchReprodNumber (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 =
      (b₂ + m₁₂) / (d₂ + m₁₂) := by
  rw [patchReprodNumber_def, nextGenMatrix_migrationAlt b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Under the alternative diagonal-$\tilde{V}$ splitting, patch 1 initial growth rate $\lambda_1$
is strictly positive iff patch 1 is a source ($\tilde{R}_1 > 1$, lines 1079–1083). -/
theorem patchInitialGrowthRate_migration_zero_pos_iff_isSourcePatch_migrationAlt
    (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    0 < patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ↔
      IsSourcePatch (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 := by
  rw [patchInitialGrowthRate_migration_zero, isSourcePatch_iff,
    patchReprodNumber_migrationAlt_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁,
    one_lt_div (add_pos_of_pos_of_nonneg hd₁ hm₂₁)]
  constructor <;> intro h <;> linarith

/-- Under the alternative diagonal-$\tilde{V}$ splitting, patch 1 initial growth rate $\lambda_1$
is strictly negative iff patch 1 is a sink ($\tilde{R}_1 < 1$). -/
theorem patchInitialGrowthRate_migration_zero_lt_zero_iff_isSinkPatch_migrationAlt
    (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 < 0 ↔
      IsSinkPatch (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 := by
  rw [patchInitialGrowthRate_migration_zero, isSinkPatch_iff,
    patchReprodNumber_migrationAlt_zero b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁,
    div_lt_one (add_pos_of_pos_of_nonneg hd₁ hm₂₁)]
  constructor <;> intro h <;> linarith

/-- Under the alternative diagonal-$\tilde{V}$ splitting, patch 2 initial growth rate $\lambda_2$
is strictly positive iff patch 2 is a source ($\tilde{R}_2 > 1$). -/
theorem patchInitialGrowthRate_migration_one_pos_iff_isSourcePatch_migrationAlt
    (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    0 < patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 ↔
      IsSourcePatch (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 := by
  rw [patchInitialGrowthRate_migration_one, isSourcePatch_iff,
    patchReprodNumber_migrationAlt_one b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁,
    one_lt_div (add_pos_of_pos_of_nonneg hd₂ hm₁₂)]
  constructor <;> intro h <;> linarith

/-- Under the alternative diagonal-$\tilde{V}$ splitting, patch 2 initial growth rate $\lambda_2$
is strictly negative iff patch 2 is a sink ($\tilde{R}_2 < 1$). -/
theorem patchInitialGrowthRate_migration_one_lt_zero_iff_isSinkPatch_migrationAlt
    (b₁ b₂ : ℝ) {d₁ d₂ m₁₂ m₂₁ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hm₁₂ : 0 ≤ m₁₂) (hm₂₁ : 0 ≤ m₂₁) :
    patchInitialGrowthRate
        (migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 < 0 ↔
      IsSinkPatch (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 1 := by
  rw [patchInitialGrowthRate_migration_one, isSinkPatch_iff,
    patchReprodNumber_migrationAlt_one b₁ b₂ hd₁ hd₂ hm₁₂ hm₂₁,
    div_lt_one (add_pos_of_pos_of_nonneg hd₂ hm₁₂)]
  constructor <;> intro h <;> linarith

/-- **Splitting sensitivity of source-sink classification (Appendix A, lines 1079–1085)**: there
exist strictly positive birth, mortality, and migration parameters for which the two valid
next-generation splittings $A = F - V = \tilde{F} - \tilde{V}$ of the identical ODE system classify
patch $1$ oppositely (a sink $R_1 < 1$ under $(F, V)$, yet a source $\tilde{R}_1 > 1$ under
$(\tilde{F}, \tilde{V})$). -/
theorem exists_migration_splitting_source_sink_reversal :
    ∃ b₁ b₂ d₁ d₂ m₁₂ m₂₁ : ℝ,
      0 < b₁ ∧ 0 < b₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < m₁₂ ∧ 0 < m₂₁ ∧
      migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁ - migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁ =
        migrationBirthMatrix b₁ b₂ - migrationTransferMatrix d₁ d₂ m₁₂ m₂₁ ∧
      IsSinkPatch (migrationBirthMatrix b₁ b₂) (migrationTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 ∧
      IsSourcePatch (migrationAltBirthMatrix b₁ b₂ m₁₂ m₂₁)
        (migrationAltTransferMatrix d₁ d₂ m₁₂ m₂₁) 0 := by
  refine ⟨2, 1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, migrationAltBirthMatrix_sub_migrationAltTransferMatrix 2 1 1 4 1 2, ?_, ?_⟩
  · rw [isSinkPatch_iff, patchReprodNumber_migration_zero 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num
  · rw [← patchInitialGrowthRate_migration_zero_pos_iff_isSourcePatch_migrationAlt 2 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      patchInitialGrowthRate_migration_zero]; norm_num

end AlternativeSplitting

end Papers.arxiv_2103_09747
