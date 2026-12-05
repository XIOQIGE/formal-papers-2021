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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2103_09747.ReactivityStability

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Arbitrarily Large Transient Growth in Two-Patch Metapopulations

This module formalizes Section 3.1 of Peter D. Harrington, Mark A. Lewis, and P. van den Driessche,
*A Framework for Studying Transients in Marine Metapopulations* (`arXiv:2103.09747v1`), verified
under standard Lean axioms:

1. **General two-patch birth-jump system (Eq. (7), lines 290–302)**: the generator
   `twoPatchBirthJumpMatrix`, unique equilibrium criterion `(b - d) ^ 2 ≠ b₁₂ * b₂₁`, exact
   characteristic-polynomial factorization and roots `(b - d) ± √(b₁₂ b₂₁)`, Hurwitz stability
   characterization, and $\ell_1$ reactivity criterion.
2. **Single-parameter asymptotic growth family (Eq. (8), lines 303–352)**: the
   reduced matrix `asympGrowthMatrix ε` (coinciding at `ε = 3` with the Section 2.2 Example 2
   entries), Metzler, block-irreducibility, Hurwitz-stability, $\ell_1$-reactivity (`0 < ε < 1`),
   and $\ell_2$-reactivity (`0 < ε < 2 - √2`) properties, closed-form trajectory
   `(asympGrowthX t, asympGrowthY ε t)` from initial distribution `![1, 0]`, and $\ell_1$
   amplification-envelope identity `ρ₁(t) = x(t) + y(t)` for `0 < ε ≤ √2` and `t ≥ 0`.
3. **Exact patch-2 peak and unbounded transient amplification (lines 335–349)**: the exact
   maximizer `asympGrowthTMax` of `asympGrowthY ε` on `[0, ∞)`, its closed-form peak value, strict
   domination by `sup_{t ≥ 0} (x(t) + y(t))`, and divergence to `+∞` of `y(t_max)`,
   `sup_{t ≥ 0} (x(t) + y(t))`, and `l1MaxAmplification (asympGrowthMatrix ε)` as `ε → 0⁺`.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Polynomial Set
open scoped Matrix Topology

private lemma sup_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

private lemma isBlockIrreducible_fin_two_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) :
    M.IsBlockIrreducible := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨s, ⟨x, hx⟩, hs_ne, hzero⟩
  have hex : ∃ y : Fin 2, y ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨y, hy⟩ := hex
  fin_cases y <;> fin_cases x
  · exact hy hx
  · exact h01 (hzero 0 hy 1 hx)
  · exact h10 (hzero 1 hy 0 hx)
  · exact hy hx

private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma mul_self_sqrt_two : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-! ### 1. General two-patch birth-jump system (Eq. (7)) -/

section TwoPatchBirthJump

/-- Two-patch birth-jump metapopulation matrix (Eq. (7), Section 3.1, line 290)
$A = \begin{bmatrix} b - d & b_{12} \\ b_{21} & b - d \end{bmatrix}$ with within-patch net growth
rate `b - d` and inter-patch larval settlement rates `b₁₂` and `b₂₁`. -/
def twoPatchBirthJumpMatrix (b d b₁₂ b₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b - d, b₁₂], ![b₂₁, b - d]]

/-- Definitional expansion of `twoPatchBirthJumpMatrix`. -/
theorem twoPatchBirthJumpMatrix_def (b d b₁₂ b₂₁ : ℝ) :
    twoPatchBirthJumpMatrix b d b₁₂ b₂₁ = Matrix.of ![![b - d, b₁₂], ![b₂₁, b - d]] := rfl

/-- `(0, 0)` entry of `twoPatchBirthJumpMatrix`. -/
@[simp, grind =] theorem twoPatchBirthJumpMatrix_zero_zero (b d b₁₂ b₂₁ : ℝ) :
    twoPatchBirthJumpMatrix b d b₁₂ b₂₁ 0 0 = b - d := rfl

/-- `(0, 1)` entry of `twoPatchBirthJumpMatrix`. -/
@[simp, grind =] theorem twoPatchBirthJumpMatrix_zero_one (b d b₁₂ b₂₁ : ℝ) :
    twoPatchBirthJumpMatrix b d b₁₂ b₂₁ 0 1 = b₁₂ := rfl

/-- `(1, 0)` entry of `twoPatchBirthJumpMatrix`. -/
@[simp, grind =] theorem twoPatchBirthJumpMatrix_one_zero (b d b₁₂ b₂₁ : ℝ) :
    twoPatchBirthJumpMatrix b d b₁₂ b₂₁ 1 0 = b₂₁ := rfl

/-- `(1, 1)` entry of `twoPatchBirthJumpMatrix`. -/
@[simp, grind =] theorem twoPatchBirthJumpMatrix_one_one (b d b₁₂ b₂₁ : ℝ) :
    twoPatchBirthJumpMatrix b d b₁₂ b₂₁ 1 1 = b - d := rfl

/-- For nonnegative cross-patch rates `b₁₂, b₂₁ ≥ 0`, `twoPatchBirthJumpMatrix` is Metzler. -/
theorem isMetzler_twoPatchBirthJumpMatrix {b d b₁₂ b₂₁ : ℝ} (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).IsMetzler := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

/-- Trace of `twoPatchBirthJumpMatrix`. -/
theorem trace_twoPatchBirthJumpMatrix (b d b₁₂ b₂₁ : ℝ) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).trace = 2 * (b - d) := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Fin.isValue,
    twoPatchBirthJumpMatrix_zero_zero, twoPatchBirthJumpMatrix_one_one]; ring

/-- Determinant of `twoPatchBirthJumpMatrix`. -/
theorem det_twoPatchBirthJumpMatrix (b d b₁₂ b₂₁ : ℝ) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).det = (b - d) ^ 2 - b₁₂ * b₂₁ := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, twoPatchBirthJumpMatrix_zero_zero, twoPatchBirthJumpMatrix_zero_one,
    twoPatchBirthJumpMatrix_one_zero, twoPatchBirthJumpMatrix_one_one]; ring

/-- **Unique equilibrium criterion (Section 3.1, line 296)**: `(0, 0)` is the unique steady state
of `x' = A x` for `A = twoPatchBirthJumpMatrix b d b₁₂ b₂₁` iff `(b - d) ^ 2 ≠ b₁₂ * b₂₁`. -/
theorem twoPatchBirthJumpMatrix_mulVec_eq_zero_iff (b d b₁₂ b₂₁ : ℝ) :
    (b - d) ^ 2 ≠ b₁₂ * b₂₁ ↔
      ∀ v : Fin 2 → ℝ, twoPatchBirthJumpMatrix b d b₁₂ b₂₁ *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hne v ↦ ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩, fun hall hsq ↦ ?_⟩
  · have h0 : (b - d) * v 0 + b₁₂ * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h1 : b₂₁ * v 0 + (b - d) * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    have hdet : (b - d) ^ 2 - b₁₂ * b₂₁ ≠ 0 := sub_ne_zero.mpr hne
    have hv0 : ((b - d) ^ 2 - b₁₂ * b₂₁) * v 0 = 0 := by linear_combination (b - d) * h0 - b₁₂ * h1
    have hv1 : ((b - d) ^ 2 - b₁₂ * b₂₁) * v 1 = 0 := by linear_combination (b - d) * h1 - b₂₁ * h0
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hv0).resolve_left hdet
    · exact (mul_eq_zero.mp hv1).resolve_left hdet
  · by_cases hbd : b - d = 0
    · rcases mul_eq_zero.mp (by nlinarith : b₁₂ * b₂₁ = 0) with hb12 | hb21
      · have hv0 : twoPatchBirthJumpMatrix b d b₁₂ b₂₁ *ᵥ ![0, 1] = 0 := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hbd, hb12]
        simpa using congrFun ((hall ![0, 1]).mp hv0) 1
      · have hv0 : twoPatchBirthJumpMatrix b d b₁₂ b₂₁ *ᵥ ![1, 0] = 0 := by
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hbd, hb21]
        simpa using congrFun ((hall ![1, 0]).mp hv0) 0
    · have hv0 : twoPatchBirthJumpMatrix b d b₁₂ b₂₁ *ᵥ ![-b₁₂, b - d] = 0 := by
        ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith
      exact hbd (by simpa using congrFun ((hall ![-b₁₂, b - d]).mp hv0) 1)

/-- **Characteristic polynomial factorization (Section 3.1, line 298)**: for `0 ≤ b₁₂` and
`0 ≤ b₂₁`, `(twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly` factors with roots
`(b - d) ± √(b₁₂ b₂₁)`. -/
theorem charpoly_twoPatchBirthJumpMatrix {b d b₁₂ b₂₁ : ℝ} (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly =
      (X - C ((b - d) + Real.sqrt (b₁₂ * b₂₁))) * (X - C ((b - d) - Real.sqrt (b₁₂ * b₂₁))) := by
  let r₁ : ℝ := (b - d) + Real.sqrt (b₁₂ * b₂₁)
  let r₂ : ℝ := (b - d) - Real.sqrt (b₁₂ * b₂₁)
  have hsq := Real.mul_self_sqrt (mul_nonneg hb₁₂ hb₂₁)
  have hsum : r₁ + r₂ = 2 * (b - d) := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = (b - d) ^ 2 - b₁₂ * b₂₁ := by dsimp [r₁, r₂]; nlinarith [hsq]
  rw [Matrix.charpoly_fin_two, trace_twoPatchBirthJumpMatrix, det_twoPatchBirthJumpMatrix,
    ← hsum, ← hprod, map_add, map_mul]; ring

/-- **Exact eigenvalue multiset (Section 3.1, line 298)**: for `0 ≤ b₁₂` and `0 ≤ b₂₁`, the roots
of `(twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly` are `(b - d) ± √(b₁₂ b₂₁)`. -/
theorem roots_charpoly_twoPatchBirthJumpMatrix {b d b₁₂ b₂₁ : ℝ} (hb₁₂ : 0 ≤ b₁₂)
    (hb₂₁ : 0 ≤ b₂₁) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly.roots =
      {(b - d) + Real.sqrt (b₁₂ * b₂₁), (b - d) - Real.sqrt (b₁₂ * b₂₁)} := by
  rw [charpoly_twoPatchBirthJumpMatrix hb₁₂ hb₂₁]
  have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero ((b - d) + Real.sqrt (b₁₂ * b₂₁)))
    (Polynomial.X_sub_C_ne_zero ((b - d) - Real.sqrt (b₁₂ * b₂₁)))
  rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- Pointwise root characterization of `(twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly`. -/
theorem isRoot_charpoly_twoPatchBirthJumpMatrix_iff {b d b₁₂ b₂₁ μ : ℝ} (hb₁₂ : 0 ≤ b₁₂)
    (hb₂₁ : 0 ≤ b₂₁) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).charpoly.IsRoot μ ↔
      μ = (b - d) + Real.sqrt (b₁₂ * b₂₁) ∨ μ = (b - d) - Real.sqrt (b₁₂ * b₂₁) := by
  rw [Polynomial.IsRoot.def, charpoly_twoPatchBirthJumpMatrix hb₁₂ hb₂₁, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Hurwitz stability criterion (Section 3.1, line 299)**: `twoPatchBirthJumpMatrix b d b₁₂ b₂₁`
is Hurwitz-stable if and only if `b - d < 0` and `b₁₂ * b₂₁ < (b - d) ^ 2`. -/
theorem isHurwitzStable_twoPatchBirthJumpMatrix_iff (b d b₁₂ b₂₁ : ℝ) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).IsHurwitzStable ↔
      b - d < 0 ∧ b₁₂ * b₂₁ < (b - d) ^ 2 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_twoPatchBirthJumpMatrix,
    det_twoPatchBirthJumpMatrix]
  exact ⟨fun ⟨htr, hdet⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hbd, hdet⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Dominant-eigenvalue form of Hurwitz stability for nonnegative rates `b₁₂, b₂₁ ≥ 0`. -/
theorem isHurwitzStable_twoPatchBirthJumpMatrix_iff_add_sqrt_lt_zero {b d b₁₂ b₂₁ : ℝ}
    (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) :
    (twoPatchBirthJumpMatrix b d b₁₂ b₂₁).IsHurwitzStable ↔
      (b - d) + Real.sqrt (b₁₂ * b₂₁) < 0 := by
  rw [isHurwitzStable_twoPatchBirthJumpMatrix_iff]
  have hsqrt_nn : 0 ≤ Real.sqrt (b₁₂ * b₂₁) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (b₁₂ * b₂₁) ^ 2 = b₁₂ * b₂₁ := Real.sq_sqrt (mul_nonneg hb₁₂ hb₂₁)
  refine ⟨fun ⟨hbd, hlt⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hsqrt_lt : Real.sqrt (b₁₂ * b₂₁) < -(b - d) :=
      (Real.sqrt_lt' (neg_pos.mpr hbd)).mpr (by nlinarith)
    linarith
  · have hpow : Real.sqrt (b₁₂ * b₂₁) ^ 2 < (-(b - d)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hsqrt_nn (by decide)
    exact ⟨by linarith, by nlinarith [hsq, hpow]⟩

/-- **$\ell_1$ reactivity criterion (Section 3.1, line 301)**: for `0 ≤ b₁₂` and `0 ≤ b₂₁`,
`twoPatchBirthJumpMatrix b d b₁₂ b₂₁` is $\ell_1$-reactive iff `-(b - d) < b₁₂ ∨ -(b - d) < b₂₁`. -/
theorem isL1Reactive_twoPatchBirthJumpMatrix_iff {b d b₁₂ b₂₁ : ℝ} (hb₁₂ : 0 ≤ b₁₂)
    (hb₂₁ : 0 ≤ b₂₁) :
    IsL1Reactive (twoPatchBirthJumpMatrix b d b₁₂ b₂₁) ↔
      -(b - d) < b₁₂ ∨ -(b - d) < b₂₁ := by
  rw [isL1Reactive_iff_exists_pos_colSum (isMetzler_twoPatchBirthJumpMatrix hb₁₂ hb₂₁),
    Fin.exists_fin_two]
  simp only [Fin.sum_univ_two, Fin.isValue, twoPatchBirthJumpMatrix_zero_zero,
    twoPatchBirthJumpMatrix_one_zero, twoPatchBirthJumpMatrix_zero_one,
    twoPatchBirthJumpMatrix_one_one]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h0 ↦ Or.inl (by linarith))⟩

end TwoPatchBirthJump

/-! ### 2. Single-parameter asymptotic growth family (Eq. (8)) -/

section AsympGrowthFamily

/-- Reduced single-parameter two-patch generator (Eq. (8), Section 3.1, line 303)
$A_\varepsilon = \begin{bmatrix} -1 & \varepsilon / 2 \\ 1 / \varepsilon & -1 \end{bmatrix}$. -/
noncomputable def asympGrowthMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), ε / 2], ![1 / ε, -1]]

/-- Definitional expansion of `asympGrowthMatrix`. -/
theorem asympGrowthMatrix_def (ε : ℝ) :
    asympGrowthMatrix ε = Matrix.of ![![(-1 : ℝ), ε / 2], ![1 / ε, -1]] := rfl

/-- `(0, 0)` entry of `asympGrowthMatrix`. -/
@[simp, grind =] theorem asympGrowthMatrix_zero_zero (ε : ℝ) : asympGrowthMatrix ε 0 0 = -1 := rfl

/-- `(0, 1)` entry of `asympGrowthMatrix`. -/
@[simp, grind =] theorem asympGrowthMatrix_zero_one (ε : ℝ) : asympGrowthMatrix ε 0 1 = ε / 2 := rfl

/-- `(1, 0)` entry of `asympGrowthMatrix`. -/
@[simp, grind =] theorem asympGrowthMatrix_one_zero (ε : ℝ) : asympGrowthMatrix ε 1 0 = 1 / ε := rfl

/-- `(1, 1)` entry of `asympGrowthMatrix`. -/
@[simp, grind =] theorem asympGrowthMatrix_one_one (ε : ℝ) : asympGrowthMatrix ε 1 1 = -1 := rfl

/-- `asympGrowthMatrix ε` is the specialization `b = 0`, `d = 1`, `b₁₂ = ε / 2`, `b₂₁ = 1 / ε` of
`twoPatchBirthJumpMatrix`. -/
theorem asympGrowthMatrix_eq_twoPatchBirthJumpMatrix (ε : ℝ) :
    asympGrowthMatrix ε = twoPatchBirthJumpMatrix 0 1 (ε / 2) (1 / ε) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [asympGrowthMatrix, twoPatchBirthJumpMatrix]

/-- At `ε = 3`, `asympGrowthMatrix 3` equals `![![-1, 3 / 2], ![1 / 3, -1]]` (Section 2.2 Example 2,
line 214). -/
theorem asympGrowthMatrix_three :
    asympGrowthMatrix 3 = Matrix.of ![![(-1 : ℝ), 3 / 2], ![1 / 3, -1]] := rfl

/-- For `0 < ε`, `asympGrowthMatrix ε` is a Metzler matrix. -/
theorem isMetzler_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) :
    (asympGrowthMatrix ε).IsMetzler := by
  rw [asympGrowthMatrix_eq_twoPatchBirthJumpMatrix]
  exact isMetzler_twoPatchBirthJumpMatrix (by linarith) (by positivity)

/-- For `0 < ε`, `asympGrowthMatrix ε` is block-irreducible. -/
theorem isBlockIrreducible_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) :
    (asympGrowthMatrix ε).IsBlockIrreducible :=
  isBlockIrreducible_fin_two_of_offDiag_ne_zero
    (by simp [asympGrowthMatrix, hε.ne']) (by simp [asympGrowthMatrix, hε.ne'])

/-- For `0 < ε`, `asympGrowthMatrix ε` is Hurwitz-stable (with eigenvalues `-1 ± 1 / √2 < 0`). -/
theorem isHurwitzStable_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) :
    (asympGrowthMatrix ε).IsHurwitzStable := by
  rw [asympGrowthMatrix_eq_twoPatchBirthJumpMatrix, isHurwitzStable_twoPatchBirthJumpMatrix_iff]
  have hprod : (ε / 2) * (1 / ε) = 1 / 2 := by field_simp [hε.ne']
  rw [hprod]; norm_num

/-- Closed-form $\ell_1$ reactivity of `asympGrowthMatrix ε` for `0 < ε`. -/
theorem l1Reactivity_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) :
    l1Reactivity (asympGrowthMatrix ε) = max (-1 + 1 / ε) (-1 + ε / 2) := by
  rw [l1Reactivity_eq_sup_colSum (isMetzler_asympGrowthMatrix hε), sup_univ_fin_two]
  simp only [Fin.sum_univ_two, Fin.isValue, asympGrowthMatrix_zero_zero,
    asympGrowthMatrix_one_zero, asympGrowthMatrix_zero_one, asympGrowthMatrix_one_one]
  congr 1; ring

/-- Exact $\ell_1$ reactivity characterization of `asympGrowthMatrix ε` for `0 < ε`. -/
theorem isL1Reactive_asympGrowthMatrix_iff {ε : ℝ} (hε : 0 < ε) :
    IsL1Reactive (asympGrowthMatrix ε) ↔ ε < 1 ∨ 2 < ε := by
  rw [asympGrowthMatrix_eq_twoPatchBirthJumpMatrix,
    isL1Reactive_twoPatchBirthJumpMatrix_iff (by linarith) (by positivity)]
  have h1 : (-(0 - 1 : ℝ) < ε / 2) ↔ 2 < ε := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : (-(0 - 1 : ℝ) < 1 / ε) ↔ ε < 1 := by
    rw [show -(0 - 1 : ℝ) = 1 by norm_num, lt_div_iff₀ hε, one_mul]
  rw [h1, h2, or_comm]

/-- For `0 < ε < 1`, `asympGrowthMatrix ε` is reactive in the $\ell_1$ norm (line 306). -/
theorem isL1Reactive_asympGrowthMatrix {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsL1Reactive (asympGrowthMatrix ε) :=
  (isL1Reactive_asympGrowthMatrix_iff hε₀).mpr (Or.inl hε₁)

/-- Closed-form $\ell_2$ reactivity of `asympGrowthMatrix ε` for `0 < ε`. -/
theorem l2Reactivity_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) :
    l2Reactivity (asympGrowthMatrix ε) = -1 + ε / 4 + 1 / (2 * ε) := by
  let s : ℝ := ε / 4 + 1 / (2 * ε)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  rw [l2Reactivity_eq_maxEigenvalue_symmPart,
    (isHermitian_symmPart (asympGrowthMatrix ε)).maxEigenvalue_fin_two]
  have htr : (symmPart (asympGrowthMatrix ε)).trace = -2 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, symmPart_apply, Fin.isValue,
      asympGrowthMatrix_zero_zero, asympGrowthMatrix_one_one]; norm_num
  have hdet : (symmPart (asympGrowthMatrix ε)).det = 1 - s ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [symmPart_apply, Fin.isValue, asympGrowthMatrix_zero_zero, asympGrowthMatrix_zero_one,
      asympGrowthMatrix_one_zero, asympGrowthMatrix_one_one]; dsimp [s]; ring
  simp only [RCLike.re_to_real, htr, hdet]
  have hdisc : (-2 : ℝ) ^ 2 - 4 * (1 - s ^ 2) = (2 * s) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (by linarith : 0 ≤ 2 * s)]; dsimp [s]; ring

/-- For `0 < ε < 2 - √2`, `asympGrowthMatrix ε` is reactive in the $\ell_2$ norm (line 306). -/
theorem isL2Reactive_asympGrowthMatrix {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 2 - Real.sqrt 2) :
    IsL2Reactive (asympGrowthMatrix ε) := by
  rw [isL2Reactive_iff, l2Reactivity_asympGrowthMatrix hε₀]
  have hsq : (Real.sqrt 2) ^ 2 < (2 - ε) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg 2) (by decide)
  have hfac : -1 + ε / 4 + 1 / (2 * ε) = (ε ^ 2 - 4 * ε + 2) / (4 * ε) := by
    field_simp [hε₀.ne']; ring
  rw [hfac]
  exact div_pos (by nlinarith [sq_sqrt_two]) (by positivity)

/-! ### 3. Closed-form trajectory and amplification envelope (lines 303 & 312–313) -/

/-- Closed-form patch-1 population `x(t)` of Eq. (8) starting from `(1, 0)` (Section
3.1, line 312):
$x(t) = \frac{1}{2}\left(e^{-(1 - 1/\sqrt{2})t} + e^{-(1 + 1/\sqrt{2})t}\right)$. -/
noncomputable def asympGrowthX (t : ℝ) : ℝ :=
  (1 / 2) * (Real.exp (-(1 - 1 / Real.sqrt 2) * t) + Real.exp (-(1 + 1 / Real.sqrt 2) * t))

/-- Definitional expansion of `asympGrowthX`. -/
theorem asympGrowthX_def (t : ℝ) :
    asympGrowthX t =
      (1 / 2) * (Real.exp (-(1 - 1 / Real.sqrt 2) * t) + Real.exp (-(1 + 1 / Real.sqrt 2) * t)) :=
  rfl

/-- Closed-form patch-2 population `y(t)` of Eq. (8) starting from `(1, 0)` (Section
3.1, line 313):
$y(t) = \frac{1}{\sqrt{2}\varepsilon}\left(e^{-(1 - 1/\sqrt{2})t} -
e^{-(1 + 1/\sqrt{2})t}\right)$. -/
noncomputable def asympGrowthY (ε t : ℝ) : ℝ :=
  (1 / (Real.sqrt 2 * ε)) *
    (Real.exp (-(1 - 1 / Real.sqrt 2) * t) - Real.exp (-(1 + 1 / Real.sqrt 2) * t))

/-- Definitional expansion of `asympGrowthY`. -/
theorem asympGrowthY_def (ε t : ℝ) :
    asympGrowthY ε t =
      (1 / (Real.sqrt 2 * ε)) *
        (Real.exp (-(1 - 1 / Real.sqrt 2) * t) - Real.exp (-(1 + 1 / Real.sqrt 2) * t)) := rfl

/-- Initial value `x(0) = 1`. -/
@[simp, grind =] theorem asympGrowthX_zero : asympGrowthX 0 = 1 := by simp [asympGrowthX]; norm_num

/-- Initial value `y(0) = 0`. -/
@[simp, grind =] theorem asympGrowthY_zero (ε : ℝ) : asympGrowthY ε 0 = 0 := by simp [asympGrowthY]

/-- Strict positivity of `asympGrowthX t` for all `t : ℝ`. -/
theorem asympGrowthX_pos (t : ℝ) : 0 < asympGrowthX t := by rw [asympGrowthX_def]; positivity

/-- Nonnegativity of `asympGrowthY ε t` for `0 < ε` and `0 ≤ t`. -/
theorem asympGrowthY_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ asympGrowthY ε t := by
  rw [asympGrowthY_def]
  have hdiff : -(1 - 1 / Real.sqrt 2) * t - (-(1 + 1 / Real.sqrt 2) * t) =
      (2 / Real.sqrt 2) * t := by ring
  have hpos : 0 ≤ (2 / Real.sqrt 2) * t := mul_nonneg (by positivity) ht
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_monotone (by linarith)))

private noncomputable def asympGrowthInvolution (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), ε / Real.sqrt 2], ![Real.sqrt 2 / ε, 0]]

private lemma asympGrowthInvolution_sq {ε : ℝ} (hε : ε ≠ 0) :
    asympGrowthInvolution ε * asympGrowthInvolution ε = 1 := by
  have hsne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, asympGrowthInvolution, Fin.zero_eta,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]; field_simp [hε, hsne]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, asympGrowthInvolution]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, asympGrowthInvolution]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, asympGrowthInvolution, Fin.mk_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]; field_simp [hε, hsne]; ring

private lemma asympGrowthMatrix_decomp (ε : ℝ) :
    asympGrowthMatrix ε =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / Real.sqrt 2) • asympGrowthInvolution ε := by
  have hsne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp [asympGrowthMatrix, asympGrowthInvolution]
  · simp only [asympGrowthMatrix, asympGrowthInvolution, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_eq_mul, mul_zero, zero_add]
    rw [div_mul_div_comm, one_mul, mul_self_sqrt_two]
  · simp only [asympGrowthMatrix, asympGrowthInvolution, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_zero, zero_add]; field_simp [hsne]
  · simp [asympGrowthMatrix, asympGrowthInvolution]

private noncomputable def asympGrowthExpClosedForm (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ePos := Real.exp (-(1 - 1 / Real.sqrt 2) * t)
  let eNeg := Real.exp (-(1 + 1 / Real.sqrt 2) * t)
  ((ePos + eNeg) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ((ePos - eNeg) / 2) • asympGrowthInvolution ε

private lemma hasDerivAt_asympGrowthExpClosedForm_apply {ε : ℝ} (hε : ε ≠ 0) (t : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ asympGrowthExpClosedForm ε s i j)
      ((asympGrowthExpClosedForm ε t * asympGrowthMatrix ε) i j) t := by
  let rPos : ℝ := -(1 - 1 / Real.sqrt 2)
  let rNeg : ℝ := -(1 + 1 / Real.sqrt 2)
  have hdPos : HasDerivAt (fun s : ℝ ↦ Real.exp (rPos * s)) (Real.exp (rPos * t) * rPos) t := by
    simpa [mul_comm rPos] using ((hasDerivAt_id t).const_mul rPos).exp
  have hdNeg : HasDerivAt (fun s : ℝ ↦ Real.exp (rNeg * s)) (Real.exp (rNeg * t) * rNeg) t := by
    simpa [mul_comm rNeg] using ((hasDerivAt_id t).const_mul rNeg).exp
  refine ((((hdPos.add hdNeg).div_const 2).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add
    (((hdPos.sub hdNeg).div_const 2).mul_const (asympGrowthInvolution ε i j))).congr_deriv ?_
  have hprod : asympGrowthExpClosedForm ε t * asympGrowthMatrix ε =
      ((Real.exp (rPos * t) * rPos + Real.exp (rNeg * t) * rNeg) / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((Real.exp (rPos * t) * rPos - Real.exp (rNeg * t) * rNeg) / 2) •
        asympGrowthInvolution ε := by
    change (((Real.exp (rPos * t) + Real.exp (rNeg * t)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((Real.exp (rPos * t) - Real.exp (rNeg * t)) / 2) • asympGrowthInvolution ε) *
      asympGrowthMatrix ε = _
    rw [asympGrowthMatrix_decomp ε, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, asympGrowthInvolution_sq hε,
      smul_smul, smul_smul, smul_smul, smul_smul]
    ext a b; simp only [rPos, rNeg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hprod]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma exp_smul_asympGrowthMatrix {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • asympGrowthMatrix ε) = asympGrowthExpClosedForm ε t := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    asympGrowthExpClosedForm ε s * NormedSpace.exp (s • (-asympGrowthMatrix ε))
  have hd_neg : ∀ s : ℝ, ∀ k j : Fin 2,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-asympGrowthMatrix ε)) k j)
        (-(asympGrowthMatrix ε * NormedSpace.exp (s • (-asympGrowthMatrix ε))) k j) s :=
    fun s k j ↦ by
      refine (Matrix.hasDerivAt_exp_smul_const_apply (-asympGrowthMatrix ε) s k j).congr_deriv ?_
      have hcomm : NormedSpace.exp (s • (-asympGrowthMatrix ε)) * (-asympGrowthMatrix ε) =
          (-asympGrowthMatrix ε) * NormedSpace.exp (s • (-asympGrowthMatrix ε)) := by
        open scoped Matrix.Norms.Operator in
        exact (((Commute.refl (-asympGrowthMatrix ε)).smul_right s).exp_right).eq.symm
      rw [hcomm, Matrix.neg_mul, Matrix.neg_apply]
  have hdG : ∀ s : ℝ, ∀ i j : Fin 2, HasDerivAt (fun u : ℝ ↦ G u i j) 0 s := fun s i j ↦ by
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_asympGrowthExpClosedForm_apply hε s i k).mul (hd_neg s k j)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hG_one : G t = 1 := by
    ext i j
    have heq := is_const_of_deriv_eq_zero
      (fun s ↦ (hdG s i j).differentiableAt) (fun s ↦ (hdG s i j).deriv) t 0
    have h0 : G 0 = 1 := by simp [G, asympGrowthExpClosedForm]
    rw [heq, h0]
  have hcomm_t : Commute (t • (-asympGrowthMatrix ε)) (t • asympGrowthMatrix ε) := by
    simp [smul_neg]
  have hexp_inv : NormedSpace.exp (t • (-asympGrowthMatrix ε)) *
      NormedSpace.exp (t • asympGrowthMatrix ε) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm_t]; simp [smul_neg]
  calc NormedSpace.exp (t • asympGrowthMatrix ε)
    _ = 1 * NormedSpace.exp (t • asympGrowthMatrix ε) := (Matrix.one_mul _).symm
    _ = G t * NormedSpace.exp (t • asympGrowthMatrix ε) := by rw [hG_one]
    _ = asympGrowthExpClosedForm ε t * (NormedSpace.exp (t • (-asympGrowthMatrix ε)) *
          NormedSpace.exp (t • asympGrowthMatrix ε)) := Matrix.mul_assoc _ _ _
    _ = asympGrowthExpClosedForm ε t := by rw [hexp_inv, Matrix.mul_one]

private lemma asympGrowthExpClosedForm_entries (ε t : ℝ) :
    asympGrowthExpClosedForm ε t 0 0 = asympGrowthX t ∧
      asympGrowthExpClosedForm ε t 1 0 = asympGrowthY ε t ∧
      asympGrowthExpClosedForm ε t 0 1 = (ε ^ 2 / 2) * asympGrowthY ε t ∧
      asympGrowthExpClosedForm ε t 1 1 = asympGrowthX t := by
  have hsne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  refine ⟨by simp [asympGrowthExpClosedForm, asympGrowthInvolution, asympGrowthX]; ring, ?_, ?_,
    by simp [asympGrowthExpClosedForm, asympGrowthInvolution, asympGrowthX]; ring⟩
  · simp only [asympGrowthExpClosedForm, asympGrowthInvolution, asympGrowthY, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, zero_add]
    by_cases hε : ε = 0
    · simp [hε]
    · have hcoeff : Real.sqrt 2 / ε / 2 = 1 / (Real.sqrt 2 * ε) := by
        field_simp [hε, hsne]; exact sq_sqrt_two
      linarith [congrArg (· * (Real.exp (-(1 - 1 / Real.sqrt 2) * t) -
        Real.exp (-(1 + 1 / Real.sqrt 2) * t))) hcoeff]
  · simp only [asympGrowthExpClosedForm, asympGrowthInvolution, asympGrowthY, Fin.isValue,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, zero_add]
    by_cases hε : ε = 0
    · simp [hε]
    · have hcoeff : ε / Real.sqrt 2 / 2 = ε ^ 2 / 2 * (1 / (Real.sqrt 2 * ε)) := by
        field_simp [hε, hsne]
      linarith [congrArg (· * (Real.exp (-(1 - 1 / Real.sqrt 2) * t) -
        Real.exp (-(1 + 1 / Real.sqrt 2) * t))) hcoeff]

/-- **Closed-form solution of Eq. (8) (Section 3.1, lines 312–313)**: for `0 < ε`
and all `t : ℝ`, the metapopulation trajectory starting from `![1, 0]` equals
`![asympGrowthX t, asympGrowthY ε t]`. -/
theorem metapopSolution_asympGrowthMatrix {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    metapopSolution (asympGrowthMatrix ε) ![1, 0] t = ![asympGrowthX t, asympGrowthY ε t] := by
  obtain ⟨h00, h10, _, _⟩ := asympGrowthExpClosedForm_entries ε t
  rw [metapopSolution_def, exp_smul_asympGrowthMatrix hε.ne' t]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]

/-- **Amplification envelope identity (Section 3.1, line 303)**: for `0 < ε ≤ √2` and `0 ≤ t`,
`l1AmplificationEnvelope (asympGrowthMatrix ε) t = asympGrowthX t + asympGrowthY ε t`. -/
theorem l1AmplificationEnvelope_asympGrowthMatrix {ε t : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ Real.sqrt 2) (ht : 0 ≤ t) :
    l1AmplificationEnvelope (asympGrowthMatrix ε) t = asympGrowthX t + asympGrowthY ε t := by
  obtain ⟨h00, h10, h01, h11⟩ := asympGrowthExpClosedForm_entries ε t
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_asympGrowthMatrix hε₀) ht,
    exp_smul_asympGrowthMatrix hε₀.ne' t, sup_univ_fin_two]
  simp only [Fin.sum_univ_two, Fin.isValue, h00, h10, h01, h11]
  have hsq : ε ^ 2 ≤ 2 := (pow_le_pow_left₀ hε₀.le hε₁ 2).trans_eq sq_sqrt_two
  exact max_eq_left (by nlinarith [asympGrowthY_nonneg hε₀ ht])

/-! ### 4. Exact peak of $y(t)$ and unbounded transient amplification (lines 335–349) -/

/-- Exact time `t_max` at which the patch-2 population `asympGrowthY ε` achieves its global maximum
on `[0, ∞)` (Section 3.1, line 345):
$t_{\max} = \frac{1}{\sqrt{2}}\bigl(\log(1 + \sqrt{2}) - \log(-1 + \sqrt{2})\bigr)$. -/
noncomputable def asympGrowthTMax : ℝ :=
  (1 / Real.sqrt 2) * (Real.log (1 + Real.sqrt 2) - Real.log (-1 + Real.sqrt 2))

/-- Definitional expansion of `asympGrowthTMax`. -/
theorem asympGrowthTMax_def :
    asympGrowthTMax =
      (1 / Real.sqrt 2) * (Real.log (1 + Real.sqrt 2) - Real.log (-1 + Real.sqrt 2)) := rfl

/-- Strict positivity `0 < asympGrowthTMax`. -/
theorem asympGrowthTMax_pos : 0 < asympGrowthTMax := by
  rw [asympGrowthTMax_def]
  have hpos : 0 < -1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
  exact mul_pos (div_pos one_pos sqrt_two_pos)
    (sub_pos.mpr (Real.log_lt_log hpos (by linarith)))

private lemma exp_sqrt_two_mul_asympGrowthTMax :
    Real.exp (Real.sqrt 2 * asympGrowthTMax) = (1 + Real.sqrt 2) / (-1 + Real.sqrt 2) := by
  have hsne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have hu : 0 < 1 + Real.sqrt 2 := by linarith [sqrt_two_pos]
  have hv : 0 < -1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
  have hmul : Real.sqrt 2 * asympGrowthTMax =
      Real.log (1 + Real.sqrt 2) - Real.log (-1 + Real.sqrt 2) := by
    rw [asympGrowthTMax_def, ← mul_assoc, mul_one_div_cancel hsne, one_mul]
  rw [hmul, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]

private lemma hasDerivAt_asympGrowthY (ε t : ℝ) :
    HasDerivAt (asympGrowthY ε)
      ((1 / (Real.sqrt 2 * ε)) * Real.exp (-(1 + 1 / Real.sqrt 2) * t) *
        ((1 + 1 / Real.sqrt 2) - (1 - 1 / Real.sqrt 2) * Real.exp (Real.sqrt 2 * t))) t := by
  let r₁ : ℝ := 1 - 1 / Real.sqrt 2
  let r₂ : ℝ := 1 + 1 / Real.sqrt 2
  have hdr₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (-r₁ * s)) (Real.exp (-r₁ * t) * (-r₁)) t := by
    simpa [mul_comm (-r₁)] using ((hasDerivAt_id t).const_mul (-r₁)).exp
  have hdr₂ : HasDerivAt (fun s : ℝ ↦ Real.exp (-r₂ * s)) (Real.exp (-r₂ * t) * (-r₂)) t := by
    simpa [mul_comm (-r₂)] using ((hasDerivAt_id t).const_mul (-r₂)).exp
  refine ((hdr₁.sub hdr₂).const_mul (1 / (Real.sqrt 2 * ε))).congr_deriv ?_
  have hexp : Real.exp (-r₁ * t) = Real.exp (-r₂ * t) * Real.exp (Real.sqrt 2 * t) := by
    rw [← Real.exp_add]; congr 1
    dsimp [r₁, r₂]; field_simp [sqrt_two_pos.ne']; rw [sq_sqrt_two]; ring
  rw [hexp]; dsimp [r₁, r₂]; ring

/-- Critical-point condition `y'(t_max) = 0` at `asympGrowthTMax` (line 344). -/
theorem deriv_asympGrowthY_asympGrowthTMax (ε : ℝ) :
    deriv (asympGrowthY ε) asympGrowthTMax = 0 := by
  rw [(hasDerivAt_asympGrowthY ε asympGrowthTMax).deriv, exp_sqrt_two_mul_asympGrowthTMax]
  have hvne : -1 + Real.sqrt 2 ≠ 0 := (by linarith [one_lt_sqrt_two] : 0 < -1 + Real.sqrt 2).ne'
  have hzero : (1 + 1 / Real.sqrt 2) -
      (1 - 1 / Real.sqrt 2) * ((1 + Real.sqrt 2) / (-1 + Real.sqrt 2)) = 0 := by
    field_simp [sqrt_two_pos.ne', hvne]; ring
  rw [hzero, mul_zero]

/-- For `0 < ε`, `asympGrowthTMax` maximizes `asympGrowthY ε` over `[0, ∞)` (lines 344–346). -/
theorem isMaxOn_asympGrowthY_Ici {ε : ℝ} (hε : 0 < ε) :
    IsMaxOn (asympGrowthY ε) (Set.Ici 0) asympGrowthTMax := by
  have hvpos : 0 < -1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
  have hr₁_pos : 0 < 1 - 1 / Real.sqrt 2 :=
    sub_pos.mpr ((div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two)
  have hbal : (1 - 1 / Real.sqrt 2) * ((1 + Real.sqrt 2) / (-1 + Real.sqrt 2)) =
      1 + 1 / Real.sqrt 2 := by field_simp [sqrt_two_pos.ne', hvpos.ne']; ring
  have hmono : MonotoneOn (asympGrowthY ε) (Set.Iic asympGrowthTMax) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic asympGrowthTMax)
      (fun s _ ↦ (hasDerivAt_asympGrowthY ε s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_asympGrowthY ε s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [(hasDerivAt_asympGrowthY ε s).deriv]
    have hexp_le : Real.exp (Real.sqrt 2 * s) ≤ (1 + Real.sqrt 2) / (-1 + Real.sqrt 2) := by
      rw [← exp_sqrt_two_mul_asympGrowthTMax]
      exact Real.exp_monotone (mul_le_mul_of_nonneg_left (interior_subset hs) sqrt_two_pos.le)
    have hm := mul_le_mul_of_nonneg_left hexp_le hr₁_pos.le
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith)
  have hanti : AntitoneOn (asympGrowthY ε) (Set.Ici asympGrowthTMax) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici asympGrowthTMax)
      (fun s _ ↦ (hasDerivAt_asympGrowthY ε s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_asympGrowthY ε s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [(hasDerivAt_asympGrowthY ε s).deriv]
    have hexp_ge : (1 + Real.sqrt 2) / (-1 + Real.sqrt 2) ≤ Real.exp (Real.sqrt 2 * s) := by
      rw [← exp_sqrt_two_mul_asympGrowthTMax]
      exact Real.exp_monotone (mul_le_mul_of_nonneg_left (interior_subset hs) sqrt_two_pos.le)
    have hm := mul_le_mul_of_nonneg_left hexp_ge hr₁_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (by linarith)
  intro t _
  exact (le_total t asympGrowthTMax).elim (fun hle ↦ hmono hle le_rfl hle)
    (fun hge ↦ hanti le_rfl hge hge)

/-- **Exact closed-form peak value `y(t_max)` (Section 3.1, line 346)**:
$y(t_{\max}) = \frac{\sqrt{2}}{\varepsilon}
(1 + \sqrt{2})^{-1/2 - 1/\sqrt{2}} (-1 + \sqrt{2})^{1/\sqrt{2} - 1/2}$. -/
theorem asympGrowthY_asympGrowthTMax (ε : ℝ) :
    asympGrowthY ε asympGrowthTMax =
      (Real.sqrt 2 / ε) *
        (1 + Real.sqrt 2) ^ (-(1 / 2 : ℝ) - 1 / Real.sqrt 2) *
        (-1 + Real.sqrt 2) ^ (1 / Real.sqrt 2 - 1 / 2) := by
  let u : ℝ := 1 + Real.sqrt 2
  let v : ℝ := -1 + Real.sqrt 2
  have hsne : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have hu : 0 < u := by dsimp [u]; linarith [sqrt_two_pos]
  have hv : 0 < v := by dsimp [v]; linarith [one_lt_sqrt_two]
  have hexp_split : Real.exp (-(1 - 1 / Real.sqrt 2) * asympGrowthTMax) =
      Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) * (u / v) := by
    rw [← exp_sqrt_two_mul_asympGrowthTMax, ← Real.exp_add]; congr 1
    field_simp [hsne]; rw [sq_sqrt_two]; ring
  have huv_sub : u / v - 1 = 2 / v := by
    rw [div_sub_one hv.ne', show u - v = 2 by dsimp [u, v]; ring]
  have hexp_rpow : Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) / v =
      u ^ (-(1 / 2 : ℝ) - 1 / Real.sqrt 2) * v ^ (1 / Real.sqrt 2 - 1 / 2) := by
    conv_lhs => rw [← Real.exp_log hv, ← Real.exp_sub]
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, ← Real.exp_add]; congr 1
    rw [asympGrowthTMax_def]
    change -(1 + 1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (Real.log u - Real.log v)) - Real.log v =
      Real.log u * (-(1 / 2 : ℝ) - 1 / Real.sqrt 2) + Real.log v * (1 / Real.sqrt 2 - 1 / 2)
    have hprod : (1 + 1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 + 1 / Real.sqrt 2 := by
      field_simp [hsne]; nlinarith [mul_self_sqrt_two]
    linear_combination -((Real.log u - Real.log v) * hprod)
  have hfront : (1 / (Real.sqrt 2 * ε)) * 2 = Real.sqrt 2 / ε := by
    have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by field_simp [hsne]; exact sq_sqrt_two.symm
    rw [one_div_mul_eq_div, ← div_div, h2]
  rw [asympGrowthY_def, hexp_split, show (1 / (Real.sqrt 2 * ε)) *
      (Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) * (u / v) -
        Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax)) =
      (1 / (Real.sqrt 2 * ε)) *
        (Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) * (u / v - 1)) by ring,
    huv_sub, show (1 / (Real.sqrt 2 * ε)) *
      (Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) * (2 / v)) =
      ((1 / (Real.sqrt 2 * ε)) * 2) *
        (Real.exp (-(1 + 1 / Real.sqrt 2) * asympGrowthTMax) / v) by ring,
    hfront, hexp_rpow, mul_assoc]

private lemma asympGrowthX_le_one {t : ℝ} (ht : 0 ≤ t) : asympGrowthX t ≤ 1 := by
  have hr₁_pos : 0 < 1 - 1 / Real.sqrt 2 :=
    sub_pos.mpr ((div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two)
  have hr₂_pos : 0 < 1 + 1 / Real.sqrt 2 := by positivity
  have he₁ : Real.exp (-(1 - 1 / Real.sqrt 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he₂ : Real.exp (-(1 + 1 / Real.sqrt 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [asympGrowthX_def]; linarith

/-- Forward-time boundedness of the total population `asympGrowthX t + asympGrowthY ε t` on
`[0, ∞)` for `0 < ε`. -/
theorem bddAbove_asympGrowthTotal_image_Ici {ε : ℝ} (hε : 0 < ε) :
    BddAbove ((fun t ↦ asympGrowthX t + asympGrowthY ε t) '' Set.Ici 0) := by
  refine ⟨1 + asympGrowthY ε asympGrowthTMax, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact add_le_add (asympGrowthX_le_one ht) (isMaxOn_asympGrowthY_Ici hε ht)

/-- Forward-time boundedness of `l1AmplificationEnvelope (asympGrowthMatrix ε)` on `[0, ∞)` for
`0 < ε`. -/
theorem bddAbove_l1AmplificationEnvelope_asympGrowthMatrix_image_Ici {ε : ℝ} (hε : 0 < ε) :
    BddAbove (l1AmplificationEnvelope (asympGrowthMatrix ε) '' Set.Ici 0) := by
  refine ⟨max (1 + asympGrowthY ε asympGrowthTMax)
    (1 + (ε ^ 2 / 2) * asympGrowthY ε asympGrowthTMax), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨h00, h10, h01, h11⟩ := asympGrowthExpClosedForm_entries ε t
  rw [l1AmplificationEnvelope_eq_sup_colSum (isMetzler_asympGrowthMatrix hε) ht,
    exp_smul_asympGrowthMatrix hε.ne' t, sup_univ_fin_two]
  simp only [Fin.sum_univ_two, Fin.isValue, h00, h10, h01, h11]
  have hx := asympGrowthX_le_one ht
  have hy := isMaxOn_asympGrowthY_Ici hε ht
  refine max_le ((add_le_add hx hy).trans (le_max_left _ _)) ?_
  have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ε ^ 2 / 2)
  exact (by linarith : (ε ^ 2 / 2) * asympGrowthY ε t + asympGrowthX t ≤
    1 + (ε ^ 2 / 2) * asympGrowthY ε asympGrowthTMax).trans (le_max_right _ _)

/-- For `0 < ε ≤ √2`, `l1MaxAmplification (asympGrowthMatrix ε)` equals
`sup_{t ≥ 0} (asympGrowthX t + asympGrowthY ε t)`. -/
theorem l1MaxAmplification_asympGrowthMatrix {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ Real.sqrt 2) :
    l1MaxAmplification (asympGrowthMatrix ε) =
      sSup ((fun t ↦ asympGrowthX t + asympGrowthY ε t) '' Set.Ici 0) := by
  rw [l1MaxAmplification_def]
  exact congrArg sSup (Set.image_congr fun _ ht ↦
    l1AmplificationEnvelope_asympGrowthMatrix hε₀ hε₁ ht)

/-- **Strict lower bound for total peak population (Section 3.1, line 339)**: for `0 < ε`, the
patch-2 peak `asympGrowthY ε asympGrowthTMax` is strictly dominated by
`sSup ((fun t ↦ asympGrowthX t + asympGrowthY ε t) '' Set.Ici 0)`. -/
theorem asympGrowthY_asympGrowthTMax_lt_sSup_total {ε : ℝ} (hε : 0 < ε) :
    asympGrowthY ε asympGrowthTMax <
      sSup ((fun t ↦ asympGrowthX t + asympGrowthY ε t) '' Set.Ici 0) := by
  have hle := le_csSup (bddAbove_asympGrowthTotal_image_Ici hε)
    ⟨asympGrowthTMax, asympGrowthTMax_pos.le, rfl⟩
  linarith [asympGrowthX_pos asympGrowthTMax]

/-- **Unbounded patch-2 peak growth as `ε → 0⁺` (Section 3.1, lines 335 & 349)**:
`lim_{ε → 0⁺} y_ε(t_max) = +∞`. -/
theorem tendsto_asympGrowthY_asympGrowthTMax_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ asympGrowthY ε asympGrowthTMax) (𝓝[>] 0) atTop := by
  let K : ℝ := Real.sqrt 2 *
    (1 + Real.sqrt 2) ^ (-(1 / 2 : ℝ) - 1 / Real.sqrt 2) *
    (-1 + Real.sqrt 2) ^ (1 / Real.sqrt 2 - 1 / 2)
  have hK_pos : 0 < K := mul_pos
    (mul_pos sqrt_two_pos (Real.rpow_pos_of_pos (by linarith [sqrt_two_pos]) _))
    (Real.rpow_pos_of_pos (by linarith [one_lt_sqrt_two]) _)
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hmem : Set.Iio (K / M) ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hK_pos hM_pos))) self_mem_nhdsWithin
  filter_upwards [hmem] with ε ⟨hε_lt, hε_pos⟩
  have hform : asympGrowthY ε asympGrowthTMax = K / ε := by
    rw [asympGrowthY_asympGrowthTMax]; dsimp [K]; ring
  rw [hform, le_div_iff₀ hε_pos]
  exact (mul_le_mul_of_nonneg_right (le_max_left B 1) hε_pos.le).trans
    (by linarith [(lt_div_iff₀ hM_pos).mp hε_lt])

/-- **Unbounded total-population peak as `ε → 0⁺` (Section 3.1, line 349)**:
`lim_{ε → 0⁺} sup_{t ≥ 0} (x(t) + y_ε(t)) = +∞`. -/
theorem tendsto_sSup_asympGrowthTotal_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ sSup ((fun t ↦ asympGrowthX t + asympGrowthY ε t) '' Set.Ici 0))
      (𝓝[>] 0) atTop := by
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_asympGrowthY_asympGrowthTMax_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (asympGrowthY_asympGrowthTMax_lt_sSup_total hε).le

/-- **Unbounded maximum $\ell_1$ amplification as `ε → 0⁺` (Section 3.1, line 349)**:
`lim_{ε → 0⁺} ρ_max(A_ε) = +∞`. -/
theorem tendsto_l1MaxAmplification_asympGrowthMatrix_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ l1MaxAmplification (asympGrowthMatrix ε)) (𝓝[>] 0) atTop := by
  refine tendsto_sSup_asympGrowthTotal_nhdsGT_zero.congr' ?_
  have hmem : Set.Iio (Real.sqrt 2) ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds sqrt_two_pos)) self_mem_nhdsWithin
  filter_upwards [hmem] with ε ⟨hε_lt, hε_pos⟩
  exact (l1MaxAmplification_asympGrowthMatrix hε_pos hε_lt.le).symm

end AsympGrowthFamily

end Papers.arxiv_2103_09747
