module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.AlgorithmMatrices

import all Papers.arxiv_2102_09128.AlgorithmMatrices
import all Papers.arxiv_2102_09128.ExistenceUniqueness

/-!
# Section 4 Reduced Quartic Spline Algorithm and Reconstruction Equivalence

This module formalizes under standard Lean axioms the elimination matrices, reduced `M × M`
linear system, unique solvability, and identification with `tikhonovMinimizer` in Section 4
(`\eqref{c}`–`\eqref{e1}`, lines 628–753) of Cheng, Zhang, and Zhong (`arXiv:2102.09128v1`):

1. **Elimination matrices and reduced `M × M` system**: `algMatC`, `algMatD`, `algMatA`,
   `algMatB`, `algVecV1Bar`, `algVecV2Bar`, `algReducedMatrix`, and `algReducedRHS`.
2. **Exact algebraic equivalence (`splineSystemMap_quartic_iff`, `splineSystemMap_k2_iff`)**:
   equivalence between the `(5 M)` quartic spline collocation system `splineSystemMap M 2` and
   the reduced `M × M` system `algReducedMatrix M α *ᵥ e = algReducedRHS M y₀ y₁ yTilde` together
   with the back-substitution formulas for `c, d, a, b`.
3. **Invertibility and Tikhonov minimizer equivalence**: `isUnit_algReducedMatrix` (`2 < M`,
   `0 < α`), `reconstructQuarticWkp`, and `reconstructQuarticWkp_eq_tikhonovMinimizer`.
4. **Erratum counterexample for literal `\eqref{a}`**: `counterexample_literal_eq_a` disproving
   the misprinted `-(1 / h_M) v₁` boundary shift and `h_M^3 R e` exponent in literal `\eqref{a}`.

## Main declarations

* `Papers.«arxiv-2102.09128».algMatC`, `Papers.«arxiv-2102.09128».algMatD`,
  `Papers.«arxiv-2102.09128».algMatA`, `Papers.«arxiv-2102.09128».algMatB`,
  `Papers.«arxiv-2102.09128».algVecV1Bar`, `Papers.«arxiv-2102.09128».algVecV2Bar`,
  `Papers.«arxiv-2102.09128».algReducedMatrix`, `Papers.«arxiv-2102.09128».algReducedRHS`
* `Papers.«arxiv-2102.09128».algMatA1_mulVec_eq_repaired_of_knot`,
  `Papers.«arxiv-2102.09128».algMatA1_mulVec_eq_repaired`,
  `Papers.«arxiv-2102.09128».splineSystemMap_quartic_iff`,
  `Papers.«arxiv-2102.09128».splineSystemMap_k2_iff`
* `Papers.«arxiv-2102.09128».isUnit_det_algReducedMatrix`,
  `Papers.«arxiv-2102.09128».isUnit_algReducedMatrix`,
  `Papers.«arxiv-2102.09128».algSolveE`, `Papers.«arxiv-2102.09128».reconstructQuarticCoeffs`,
  `Papers.«arxiv-2102.09128».reconstructQuarticWkp`,
  `Papers.«arxiv-2102.09128».reconstructQuarticWkp_eq_tikhonovMinimizer`,
  `Papers.«arxiv-2102.09128».counterexample_literal_eq_a`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 4, `\eqref{c}`–`\eqref{e1}` (lines 628–753): `algMatC`, `algMatD`, `algMatA`,
    `algMatB`, `algReducedMatrix`, `algReducedRHS`, `splineSystemMap_quartic_iff`,
    `isUnit_algReducedMatrix`, `reconstructQuarticWkp`,
    `reconstructQuarticWkp_eq_tikhonovMinimizer`.

## Formalization notes

* In `arXiv:2102.09128v1`, Section 4, equation `\eqref{a}` (line 671) prints
  `A₁ a = h_M^2 P c + h_M^3 Q d + h_M^3 R e - (1 / h_M) v₁`, whereas the `C^0`/`C^1` knot
  relation (line 667) yields `A₁ a = h_M^2 P c + h_M^3 Q d + h_M^4 R e - v₁` (exponent `4` on
  `h_M` multiplying `R e`, and unit coefficient `-1` on `v₁`). Counterexamples for both misprints
  and the repaired identity are proved in `counterexample_literal_eq_a` and
  `algMatA1_mulVec_eq_repaired`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Matrix Polynomial Topology

namespace Papers.arxiv_2102_09128

/-- Elimination matrix `C = 6 h_M^2 A₁⁻¹ B₁ : ℝ^M → ℝ^{M-1}` expressing `c = C e`. -/
@[expose] def algMatC (M : ℕ) : Matrix (Fin (M - 1)) (Fin M) ℝ :=
  (6 * coarseMesh M ^ 2) • ((algMatA1 M)⁻¹ * algMatB1 M)

/-- Elimination matrix `D = (1 / (3 h_M)) T C - 2 h_M I : ℝ^M → ℝ^M` expressing `d = D e`. -/
@[expose] def algMatD (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 / (3 * coarseMesh M)) • (algMatT M * algMatC M) -
    (2 * coarseMesh M) • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- Elimination matrix `A = A₁⁻¹ (h_M^2 P C + h_M^3 Q D + h_M^4 R) : ℝ^M → ℝ^{M-1}`
in the repaired identity `a = A e - v̄₁`. -/
@[expose] def algMatA (M : ℕ) : Matrix (Fin (M - 1)) (Fin M) ℝ :=
  (algMatA1 M)⁻¹ *
    (coarseMesh M ^ 2 • (algMatP M * algMatC M) +
      coarseMesh M ^ 3 • (algMatQ M * algMatD M) +
      coarseMesh M ^ 4 • algMatR M)

/-- Repaired boundary shift vector `v̄₁ = A₁⁻¹ v₁ ∈ ℝ^{M - 1}` (without the spurious `1 / h_M`
factor printed in literal `\eqref{a}`). -/
@[expose] def algVecV1Bar (M : ℕ) (y₀ y₁ : ℝ) : Fin (M - 1) → ℝ :=
  (algMatA1 M)⁻¹ *ᵥ algVecV1 M y₀ y₁

/-- Elimination matrix `B = (1 / h_M) T A - h_M (0, C) - h_M^2 D - h_M^3 I : ℝ^M → ℝ^M`
expressing `b = B e - v̄₂`. -/
@[expose] def algMatB (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  (1 / coarseMesh M) • (algMatT M * algMatA M) -
    coarseMesh M • (embedZeroTop M * algMatC M) -
    coarseMesh M ^ 2 • algMatD M -
    coarseMesh M ^ 3 • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- Boundary shift vector `v̄₂ = (1 / h_M) (T v̄₁ + v₂) ∈ ℝ^M`. -/
@[expose] def algVecV2Bar (M : ℕ) (y₀ y₁ : ℝ) : Fin M → ℝ :=
  (1 / coarseMesh M) • (algMatT M *ᵥ algVecV1Bar M y₀ y₁ + algVecV2 M y₀ y₁)

/-- Reduced `M × M` system matrix on `e = (e_0, …, e_{M-1})^T` in Section 4. -/
@[expose] def algReducedMatrix (M : ℕ) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (24 * α + coarseMesh M ^ 4 / 5) • (1 : Matrix (Fin M) (Fin M) ℝ) +
    (coarseMesh M / 2) • algMatB M +
    (coarseMesh M ^ 3 / 4) • algMatD M +
    embedZeroTop M * (algMatA M + (coarseMesh M ^ 2 / 3) • algMatC M)

/-- Reduced right-hand side vector `Ỹ + (-y₀, v̄₁)^T + (h_M / 2) v̄₂ ∈ ℝ^M`. -/
@[expose] def algReducedRHS (M : ℕ) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) : Fin M → ℝ :=
  yTilde + consVec M (-y₀) (algVecV1Bar M y₀ y₁) + (coarseMesh M / 2) • algVecV2Bar M y₀ y₁

theorem algMatA1_mul_algMatC (M : ℕ) :
    algMatA1 M * algMatC M = (6 * coarseMesh M ^ 2) • algMatB1 M := by
  rw [algMatC, Matrix.mul_smul, ← Matrix.mul_assoc, algMatA1_mul_nonsing_inv, Matrix.one_mul]

theorem algMatC_mulVec_iff (M : ℕ) (c : Fin (M - 1) → ℝ) (e : Fin M → ℝ) :
    c = algMatC M *ᵥ e ↔ algMatA1 M *ᵥ c = (6 * coarseMesh M ^ 2) • (algMatB1 M *ᵥ e) := by
  rw [← (algMatA1_mulVec_injective M).eq_iff, Matrix.mulVec_mulVec, algMatA1_mul_algMatC,
    Matrix.smul_mulVec]

theorem algMatA1_mul_algMatA (M : ℕ) :
    algMatA1 M * algMatA M =
      coarseMesh M ^ 2 • (algMatP M * algMatC M) +
        coarseMesh M ^ 3 • (algMatQ M * algMatD M) +
        coarseMesh M ^ 4 • algMatR M := by
  rw [algMatA, ← Matrix.mul_assoc, algMatA1_mul_nonsing_inv, Matrix.one_mul]

theorem algMatA1_mulVec_algVecV1Bar (M : ℕ) (y₀ y₁ : ℝ) :
    algMatA1 M *ᵥ algVecV1Bar M y₀ y₁ = algVecV1 M y₀ y₁ := by
  rw [algVecV1Bar, Matrix.mulVec_mulVec, algMatA1_mul_nonsing_inv, Matrix.one_mulVec]

theorem algMatA_sub_v1Bar_iff (M : ℕ) (y₀ y₁ : ℝ) (a : Fin (M - 1) → ℝ) (e : Fin M → ℝ) :
    a = algMatA M *ᵥ e - algVecV1Bar M y₀ y₁ ↔
      algMatA1 M *ᵥ a =
        coarseMesh M ^ 2 • (algMatP M *ᵥ (algMatC M *ᵥ e)) +
          coarseMesh M ^ 3 • (algMatQ M *ᵥ (algMatD M *ᵥ e)) +
          coarseMesh M ^ 4 • (algMatR M *ᵥ e) - algVecV1 M y₀ y₁ := by
  rw [← (algMatA1_mulVec_injective M).eq_iff, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    algMatA1_mul_algMatA, algMatA1_mulVec_algVecV1Bar, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

private lemma algVecV1_zero (M : ℕ) : algVecV1 M 0 0 = 0 := by
  ext r; rw [algVecV1_def]; simp
private lemma algVecV2_zero (M : ℕ) : algVecV2 M 0 0 = 0 := by
  ext r; rw [algVecV2_def]; simp
private lemma algVecV1Bar_zero (M : ℕ) : algVecV1Bar M 0 0 = 0 := by
  rw [algVecV1Bar, algVecV1_zero, Matrix.mulVec_zero]
private lemma algVecV2Bar_zero (M : ℕ) : algVecV2Bar M 0 0 = 0 := by
  rw [algVecV2Bar, algVecV1Bar_zero, algVecV2_zero, Matrix.mulVec_zero, add_zero, smul_zero]
private lemma algReducedRHS_zero (M : ℕ) (yTilde : Fin M → ℝ) :
    algReducedRHS M 0 0 yTilde = yTilde := by
  ext i
  rw [algReducedRHS, algVecV1Bar_zero, algVecV2Bar_zero, smul_zero, add_zero, Pi.add_apply,
    consVec_def]
  by_cases hi : i.val = 0 <;> simp [hi]

private lemma extSeq_diff_iff {M : ℕ} (hM : 1 ≤ M) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ)
    (rhs : Fin M → ℝ) :
    ((∀ r : Fin (M - 1), v r - (consVec M v₀ v ⟨r.val, by omega⟩ + rhs ⟨r.val, by omega⟩) = 0) ∧
        consVec M v₀ v ⟨M - 1, by omega⟩ + rhs ⟨M - 1, by omega⟩ = vM) ↔
      (∀ i : Fin M, extSeq M v₀ vM v (i.val + 1) - extSeq M v₀ vM v i.val = rhs i) := by
  constructor
  · rintro ⟨hr, hlast⟩ i
    rw [extSeq_eq_consVec]
    by_cases hi : i.val < M - 1
    · rw [extSeq_pos_lt v₀ vM v (Nat.succ_ne_zero _) (by omega)]
      have hv : v ⟨i.val + 1 - 1, by omega⟩ = v ⟨i.val, hi⟩ := congrArg v (Fin.ext (by simp))
      rw [hv]; linarith [hr ⟨i.val, hi⟩]
    · have hilt : i.val < M := i.isLt
      have hiM : i = ⟨M - 1, by omega⟩ := by ext; change i.val = M - 1; omega
      rw [hiM, extSeq_ge v₀ vM v (by omega) (by dsimp only; omega)]
      linarith [hlast]
  · intro hi
    refine ⟨fun r ↦ ?_, ?_⟩
    · have hri := hi ⟨r.val, by omega⟩
      rw [extSeq_eq_consVec, extSeq_succ_lt] at hri; linarith
    · have hM1 := hi ⟨M - 1, by omega⟩
      rw [extSeq_eq_consVec, extSeq_ge v₀ vM v (by omega) (by dsimp only; omega)] at hM1
      linarith

private lemma splineSystemMap_quartic_unpack {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α ≠ 0)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) (a : Fin (M - 1) → ℝ) (b : Fin M → ℝ)
    (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) :
    splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α
        (quarticToSplineCoeffs M y₀ a b c d e) = tikhonovRHS M 2 α y₀ y₁ yTilde ↔
      (∀ i : Fin M, extSeq M y₀ y₁ a (i.val + 1) - extSeq M y₀ y₁ a i.val =
        b i * coarseMesh M + consVec M 0 c i * coarseMesh M ^ 2 +
          d i * coarseMesh M ^ 3 + e i * coarseMesh M ^ 4) ∧
      (∀ r : Fin (M - 1), b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ =
        2 * consVec M 0 c ⟨r.val, by omega⟩ * coarseMesh M +
          3 * d ⟨r.val, by omega⟩ * coarseMesh M ^ 2 +
          4 * e ⟨r.val, by omega⟩ * coarseMesh M ^ 3) ∧
      (∀ i : Fin M, extSeq M 0 0 c (i.val + 1) - extSeq M 0 0 c i.val =
        3 * d i * coarseMesh M + 6 * e i * coarseMesh M ^ 2) ∧
      (∀ r : Fin (M - 1), d ⟨r.val + 1, by omega⟩ - d ⟨r.val, by omega⟩ =
        4 * e ⟨r.val, by omega⟩ * coarseMesh M) ∧
      (∀ i : Fin M, 24 * α * e i +
        (consVec M y₀ a i + (coarseMesh M / 2) * b i +
          (coarseMesh M ^ 2 / 3) * consVec M 0 c i +
          (coarseMesh M ^ 3 / 4) * d i + (coarseMesh M ^ 4 / 5) * e i) = yTilde i) := by
  have h1grid : (1 : ℝ) = coarseGrid M ((M - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), coarseGrid_self (by omega)]
  have hsys_eq : splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α
        (quarticToSplineCoeffs M y₀ a b c d e) = tikhonovRHS M 2 α y₀ y₁ yTilde ↔
      (∀ (r : Fin (M - 1)) (j : Fin 4),
        splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨r.val + 1, by omega⟩ j.val
            (coarseGrid M (r.val + 1)) -
          splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨r.val, by omega⟩ j.val
            (coarseGrid M (r.val + 1)) = 0) ∧
      (∀ i : Fin M, 24 * e i + (1 / α) *
          splineCellAvg M 2 (quarticToSplineCoeffs M y₀ a b c d e) i = (1 / α) * yTilde i) ∧
      (splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨M - 1, by omega⟩ 2 1 = 0) ∧
      (splineCellPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨M - 1, by omega⟩ 1 = y₁) := by
    constructor
    · intro hs
      refine ⟨fun r j ↦ congrFun (congrFun (congrArg Prod.fst hs) r) j, fun i ↦ ?_, ?_,
        congrArg (fun x ↦ x.2.2.2.2.2) hs⟩
      · have hi := congrFun (congrArg (fun x ↦ x.2.1) hs) i
        rw [splineSystemMap_apply, tikhonovRHS_def] at hi
        change quarticToSplineCoeffs M y₀ a b c d e i ⟨4, by decide⟩ +
            ((-1 : ℝ) ^ 2 / α) * splineCellAvg M 2 (quarticToSplineCoeffs M y₀ a b c d e) i =
          ((-1 : ℝ) ^ 2 / α) * yTilde i at hi
        rw [quarticToSplineCoeffs_def] at hi
        dsimp only at hi
        simpa only [even_two.neg_one_pow] using hi
      · have hj := congrFun (congrArg (fun x ↦ x.2.2.2.1) hs) ⟨0, by decide⟩
        rw [splineSystemMap_apply, tikhonovRHS_def] at hj
        exact hj
    · rintro ⟨h1, h2, h4, h52⟩
      rw [splineSystemMap_apply, tikhonovRHS_def]
      refine Prod.ext (funext fun r ↦ funext fun j ↦ h1 r j) (Prod.ext (funext fun i ↦ ?_)
        (Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (Prod.ext ?_ h52))))
      · change quarticToSplineCoeffs M y₀ a b c d e i ⟨4, by decide⟩ +
            ((-1 : ℝ) ^ 2 / α) * splineCellAvg M 2 (quarticToSplineCoeffs M y₀ a b c d e) i =
          ((-1 : ℝ) ^ 2 / α) * yTilde i
        rw [quarticToSplineCoeffs_def]
        dsimp only
        simpa only [even_two.neg_one_pow] using h2 i
      · fin_cases j
        change quarticToSplineCoeffs M y₀ a b c d e ⟨0, by omega⟩ ⟨2, by decide⟩ = 0
        rw [quarticToSplineCoeffs_def]
        dsimp only
        rw [consVec_zero (by omega : 1 ≤ M) 0 c, mul_zero]
      · fin_cases j
        exact h4
      · rw [quarticToSplineCoeffs_def]
        dsimp only
        exact consVec_zero (by omega : 1 ≤ M) y₀ a
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ j : Fin 4, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption⟩
  have hj_split :
      (∀ (r : Fin (M - 1)) (j : Fin 4),
        splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨r.val + 1, by omega⟩ j.val
            (coarseGrid M (r.val + 1)) -
          splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨r.val, by omega⟩ j.val
            (coarseGrid M (r.val + 1)) = 0) ↔
      (∀ r : Fin (M - 1), a r - (consVec M y₀ a ⟨r.val, by omega⟩ + b ⟨r.val, by omega⟩ *
          coarseMesh M + consVec M 0 c ⟨r.val, by omega⟩ * coarseMesh M ^ 2 +
          d ⟨r.val, by omega⟩ * coarseMesh M ^ 3 + e ⟨r.val, by omega⟩ * coarseMesh M ^ 4) = 0) ∧
      (∀ r : Fin (M - 1), b ⟨r.val + 1, by omega⟩ - (b ⟨r.val, by omega⟩ +
          2 * consVec M 0 c ⟨r.val, by omega⟩ * coarseMesh M + 3 * d ⟨r.val, by omega⟩ *
          coarseMesh M ^ 2 + 4 * e ⟨r.val, by omega⟩ * coarseMesh M ^ 3) = 0) ∧
      (∀ r : Fin (M - 1), 2 * c r - (2 * consVec M 0 c ⟨r.val, by omega⟩ +
          6 * d ⟨r.val, by omega⟩ * coarseMesh M + 12 * e ⟨r.val, by omega⟩ *
          coarseMesh M ^ 2) = 0) ∧
      (∀ r : Fin (M - 1), 6 * d ⟨r.val + 1, by omega⟩ -
          (6 * d ⟨r.val, by omega⟩ + 24 * e ⟨r.val, by omega⟩ * coarseMesh M) = 0) := by
    rw [forall_comm, hfin4]
    refine and_congr (forall_congr' fun r ↦ ?_)
      (and_congr (forall_congr' fun r ↦ ?_)
        (and_congr (forall_congr' fun r ↦ ?_) (forall_congr' fun r ↦ ?_)))
    · rw [splineCellDerivPoly_quartic_left, splineCellDerivPoly_quartic_right]
      simp only [consVec_succ]
    · rw [splineCellDerivPoly_quartic_left, splineCellDerivPoly_quartic_right]
    · rw [splineCellDerivPoly_quartic_left, splineCellDerivPoly_quartic_right]
      simp only [consVec_succ]
    · rw [splineCellDerivPoly_quartic_left, splineCellDerivPoly_quartic_right]
  have hbc4 : splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨M - 1, by omega⟩
        2 1 = 0 ↔
      2 * consVec M 0 c ⟨M - 1, by omega⟩ + 6 * d ⟨M - 1, by omega⟩ * coarseMesh M +
        12 * e ⟨M - 1, by omega⟩ * coarseMesh M ^ 2 = 0 := by
    rw [h1grid]; exact Iff.of_eq (congrArg (· = 0)
      (splineCellDerivPoly_quartic_right M y₀ a b c d e ⟨M - 1, by omega⟩ ⟨2, by decide⟩))
  have hbc52 : splineCellPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) ⟨M - 1, by omega⟩
        1 = y₁ ↔
      consVec M y₀ a ⟨M - 1, by omega⟩ + b ⟨M - 1, by omega⟩ * coarseMesh M +
        consVec M 0 c ⟨M - 1, by omega⟩ * coarseMesh M ^ 2 +
        d ⟨M - 1, by omega⟩ * coarseMesh M ^ 3 +
        e ⟨M - 1, by omega⟩ * coarseMesh M ^ 4 = y₁ := by
    rw [h1grid, ← splineCellDerivPoly_zero]; exact Iff.of_eq (congrArg (· = y₁)
      (splineCellDerivPoly_quartic_right M y₀ a b c d e ⟨M - 1, by omega⟩ ⟨0, by decide⟩))
  have hcell : (∀ i : Fin M, 24 * e i + (1 / α) *
        splineCellAvg M 2 (quarticToSplineCoeffs M y₀ a b c d e) i = (1 / α) * yTilde i) ↔
      (∀ i : Fin M, 24 * α * e i + (consVec M y₀ a i + (coarseMesh M / 2) * b i +
        (coarseMesh M ^ 2 / 3) * consVec M 0 c i + (coarseMesh M ^ 3 / 4) * d i +
        (coarseMesh M ^ 4 / 5) * e i) = yTilde i) := by
    refine forall_congr' fun i ↦ ?_; rw [splineCellAvg_quarticToSplineCoeffs]
    constructor <;> intro hi
    · have hmul := congrArg (α * ·) hi; field_simp [hα] at hmul ⊢; linarith
    · field_simp [hα]; linarith
  have ha_rhs := extSeq_diff_iff (by omega : 1 ≤ M) y₀ y₁ a fun i ↦
    b i * coarseMesh M + consVec M 0 c i * coarseMesh M ^ 2 + d i * coarseMesh M ^ 3 +
      e i * coarseMesh M ^ 4
  have hc_rhs := extSeq_diff_iff (by omega : 1 ≤ M) 0 0 c fun i ↦
    3 * d i * coarseMesh M + 6 * e i * coarseMesh M ^ 2
  rw [hsys_eq, hj_split, hbc4, hbc52, hcell]
  constructor
  · rintro ⟨⟨hj0, hj1, hj2, hj3⟩, hce, h4, h52⟩
    exact ⟨ha_rhs.mp ⟨fun r ↦ by linarith [hj0 r], by linarith [h52]⟩,
      fun r ↦ by linarith [hj1 r],
      hc_rhs.mp ⟨fun r ↦ by linarith [hj2 r], by linarith [h4]⟩,
      fun r ↦ by linarith [hj3 r], hce⟩
  · rintro ⟨ha, hb, hc, hd, hce⟩
    obtain ⟨ha_k, h52'⟩ := ha_rhs.mpr ha
    obtain ⟨hc_k, h4'⟩ := hc_rhs.mpr hc
    exact ⟨⟨fun r ↦ by linarith [ha_k r], fun r ↦ by linarith [hb r],
      fun r ↦ by linarith [hc_k r], fun r ↦ by linarith [hd r]⟩,
      hce, by linarith, by linarith⟩

/-- Repaired equation `\eqref{a}` (`A₁ a = h_M^2 P c + h_M^3 Q d + h_M^4 R e - v₁`) holds
for every `2 ≤ M` and every quartic spline satisfying `C^0`/`C^1` knot matching and endpoint
Dirichlet conditions (in particular, every solution of `splineSystemMap`). -/
theorem algMatA1_mulVec_eq_repaired_of_knot {M : ℕ} (hM : 2 ≤ M) (y₀ y₁ : ℝ)
    (a : Fin (M - 1) → ℝ) (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ)
    (hc0 : ∀ i : Fin M, extSeq M y₀ y₁ a (i.val + 1) - extSeq M y₀ y₁ a i.val =
      b i * coarseMesh M + consVec M 0 c i * coarseMesh M ^ 2 +
        d i * coarseMesh M ^ 3 + e i * coarseMesh M ^ 4)
    (hc1 : ∀ r : Fin (M - 1), b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ =
      2 * consVec M 0 c ⟨r.val, by omega⟩ * coarseMesh M +
        3 * d ⟨r.val, by omega⟩ * coarseMesh M ^ 2 +
        4 * e ⟨r.val, by omega⟩ * coarseMesh M ^ 3) :
    algMatA1 M *ᵥ a =
      coarseMesh M ^ 2 • (algMatP M *ᵥ c) + coarseMesh M ^ 3 • (algMatQ M *ᵥ d) +
        coarseMesh M ^ 4 • (algMatR M *ᵥ e) - algVecV1 M y₀ y₁ := by
  ext r
  have ha1 := algMatA1_mulVec_add_algVecV1_apply M y₀ y₁ a r
  have h0 := hc0 ⟨r.val, by omega⟩; have h1 := hc0 ⟨r.val + 1, by omega⟩
  have hbm := congrArg (· * coarseMesh M) (hc1 r)
  have hp := algMatP_mulVec_apply M c r; have hq := algMatQ_mulVec_apply M d r
  have hr := algMatR_mulVec_apply M e r
  dsimp only at h0 h1; rw [show r.val + 1 + 1 = r.val + 2 from rfl] at h1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ⊢
  linear_combination ha1 + h1 - h0 + hbm -
    coarseMesh M ^ 2 * hp - coarseMesh M ^ 3 * hq - coarseMesh M ^ 4 * hr

theorem algMatA1_mulVec_eq_repaired {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α ≠ 0) (y₀ y₁ : ℝ)
    (yTilde : Fin M → ℝ) (a : Fin (M - 1) → ℝ) (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ)
    (d e : Fin M → ℝ)
    (hsys : splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α
      (quarticToSplineCoeffs M y₀ a b c d e) = tikhonovRHS M 2 α y₀ y₁ yTilde) :
    algMatA1 M *ᵥ a =
      coarseMesh M ^ 2 • (algMatP M *ᵥ c) + coarseMesh M ^ 3 • (algMatQ M *ᵥ d) +
        coarseMesh M ^ 4 • (algMatR M *ᵥ e) - algVecV1 M y₀ y₁ := by
  obtain ⟨hc0, hc1, _⟩ := (splineSystemMap_quartic_unpack hM hα y₀ y₁ yTilde a b c d e).mp hsys
  exact algMatA1_mulVec_eq_repaired_of_knot hM y₀ y₁ a b c d e hc0 hc1

/-- Exact algebraic equivalence between the `(5 M)` quartic spline collocation system
`splineSystemMap M 2` and the Section 4 elimination/reduced matrix equations `\eqref{c}`,
`\eqref{d}`, repaired `\eqref{a}`, `\eqref{b}`, and `\eqref{e1}` for all `2 ≤ M` and `α ≠ 0`. -/
theorem splineSystemMap_quartic_iff {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α ≠ 0)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) (a : Fin (M - 1) → ℝ) (b : Fin M → ℝ)
    (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) :
    splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α
        (quarticToSplineCoeffs M y₀ a b c d e) = tikhonovRHS M 2 α y₀ y₁ yTilde ↔
      c = algMatC M *ᵥ e ∧ d = algMatD M *ᵥ e ∧ a = algMatA M *ᵥ e - algVecV1Bar M y₀ y₁ ∧
        b = algMatB M *ᵥ e - algVecV2Bar M y₀ y₁ ∧
        algReducedMatrix M α *ᵥ e = algReducedRHS M y₀ y₁ yTilde := by
  have hhne : coarseMesh M ≠ 0 := (coarseMesh_pos (by omega)).ne'
  rw [splineSystemMap_quartic_unpack hM hα y₀ y₁ yTilde a b c d e]
  have hd_eq :
      (∀ i : Fin M, extSeq M 0 0 c (i.val + 1) - extSeq M 0 0 c i.val =
        3 * d i * coarseMesh M + 6 * e i * coarseMesh M ^ 2) ↔
      d = (1 / (3 * coarseMesh M)) • (algMatT M *ᵥ c) - (2 * coarseMesh M) • e := by
    rw [funext_iff]; refine forall_congr' fun i ↦ ?_
    rw [← algMatT_mulVec_apply (by omega : 1 ≤ M) c i]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro hi <;> [field_simp [hhne]; field_simp [hhne] at hi] <;> linarith
  have hc_of_d : d = (1 / (3 * coarseMesh M)) • (algMatT M *ᵥ c) - (2 * coarseMesh M) • e →
      ((∀ r : Fin (M - 1), d ⟨r.val + 1, by omega⟩ - d ⟨r.val, by omega⟩ =
          4 * e ⟨r.val, by omega⟩ * coarseMesh M) ↔ c = algMatC M *ᵥ e) := by
    intro hd; rw [algMatC_mulVec_iff, funext_iff]; refine forall_congr' fun r ↦ ?_
    have hd0 := congrFun hd ⟨r.val, by omega⟩; have hd1 := congrFun hd ⟨r.val + 1, by omega⟩
    have htr0 := algMatT_mulVec_apply (by omega : 1 ≤ M) c ⟨r.val, by omega⟩
    have htr1 := algMatT_mulVec_apply (by omega : 1 ≤ M) c ⟨r.val + 1, by omega⟩
    have ha1r := algMatA1_mulVec_apply M c r; have hb1r := algMatB1_mulVec_apply M e r
    dsimp only at htr0 htr1; rw [show r.val + 1 + 1 = r.val + 2 from rfl] at htr1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd0 hd1
    rw [hd0, hd1, htr0, htr1]
    constructor
    · intro h
      have hm : (algMatA1 M *ᵥ c) r - 6 * coarseMesh M ^ 2 * (algMatB1 M *ᵥ e) r = 0 := by
        have h' := congrArg (3 * coarseMesh M * ·) h
        field_simp [hhne] at h'
        linear_combination h' + ha1r - 6 * coarseMesh M ^ 2 * hb1r
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    · intro h; simp only [Pi.smul_apply, smul_eq_mul] at h
      field_simp [hhne]
      linear_combination h - ha1r + 6 * coarseMesh M ^ 2 * hb1r
  have hb_eq :
      (∀ i : Fin M, extSeq M y₀ y₁ a (i.val + 1) - extSeq M y₀ y₁ a i.val =
        b i * coarseMesh M + consVec M 0 c i * coarseMesh M ^ 2 +
          d i * coarseMesh M ^ 3 + e i * coarseMesh M ^ 4) ↔
      b = (1 / coarseMesh M) • (algMatT M *ᵥ a - algVecV2 M y₀ y₁) -
        coarseMesh M • (embedZeroTop M *ᵥ c) - coarseMesh M ^ 2 • d - coarseMesh M ^ 3 • e := by
    rw [funext_iff]; refine forall_congr' fun i ↦ ?_
    rw [← algMatT_mulVec_sub_algVecV2_apply (by omega : 1 ≤ M) y₀ y₁ a i,
      embedZeroTop_mulVec_eq_consVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> intro hi <;> [field_simp [hhne]; field_simp [hhne] at hi] <;> linarith
  have ha_of_b :
      b = (1 / coarseMesh M) • (algMatT M *ᵥ a - algVecV2 M y₀ y₁) -
        coarseMesh M • (embedZeroTop M *ᵥ c) - coarseMesh M ^ 2 • d - coarseMesh M ^ 3 • e →
      ((∀ r : Fin (M - 1), b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ =
          2 * consVec M 0 c ⟨r.val, by omega⟩ * coarseMesh M +
            3 * d ⟨r.val, by omega⟩ * coarseMesh M ^ 2 +
            4 * e ⟨r.val, by omega⟩ * coarseMesh M ^ 3) ↔
        algMatA1 M *ᵥ a = coarseMesh M ^ 2 • (algMatP M *ᵥ c) +
          coarseMesh M ^ 3 • (algMatQ M *ᵥ d) + coarseMesh M ^ 4 • (algMatR M *ᵥ e) -
          algVecV1 M y₀ y₁) := by
    intro hb; rw [funext_iff]; refine forall_congr' fun r ↦ ?_
    have hb0 := congrFun hb ⟨r.val, by omega⟩; have hb1 := congrFun hb ⟨r.val + 1, by omega⟩
    have htr0 := algMatT_mulVec_sub_algVecV2_apply (by omega : 1 ≤ M) y₀ y₁ a ⟨r.val, by omega⟩
    have htr1 :=
      algMatT_mulVec_sub_algVecV2_apply (by omega : 1 ≤ M) y₀ y₁ a ⟨r.val + 1, by omega⟩
    have ha1r := algMatA1_mulVec_add_algVecV1_apply M y₀ y₁ a r
    have hpr := algMatP_mulVec_apply M c r; have hqr := algMatQ_mulVec_apply M d r
    have hrr := algMatR_mulVec_apply M e r
    dsimp only at htr0 htr1; rw [show r.val + 1 + 1 = r.val + 2 from rfl] at htr1
    rw [Pi.sub_apply] at htr0 htr1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb0 hb1
    simp only [Pi.add_apply] at ha1r
    rw [hb0, hb1, htr0, htr1, embedZeroTop_mulVec_eq_consVec]
    constructor
    · intro h
      have hm : (algMatA1 M *ᵥ a) r -
          (coarseMesh M ^ 2 * (algMatP M *ᵥ c) r + coarseMesh M ^ 3 * (algMatQ M *ᵥ d) r +
            coarseMesh M ^ 4 * (algMatR M *ᵥ e) r - algVecV1 M y₀ y₁ r) = 0 := by
        have h' := congrArg (coarseMesh M * ·) h
        field_simp [hhne] at h'
        linear_combination h' + ha1r -
          coarseMesh M ^ 2 * hpr - coarseMesh M ^ 3 * hqr - coarseMesh M ^ 4 * hrr
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · intro h; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      field_simp [hhne]
      linear_combination h - ha1r +
        coarseMesh M ^ 2 * hpr + coarseMesh M ^ 3 * hqr + coarseMesh M ^ 4 * hrr
  have hcell_of : c = algMatC M *ᵥ e → d = algMatD M *ᵥ e →
      a = algMatA M *ᵥ e - algVecV1Bar M y₀ y₁ → b = algMatB M *ᵥ e - algVecV2Bar M y₀ y₁ →
      ((∀ i : Fin M, 24 * α * e i + (consVec M y₀ a i + (coarseMesh M / 2) * b i +
          (coarseMesh M ^ 2 / 3) * consVec M 0 c i + (coarseMesh M ^ 3 / 4) * d i +
          (coarseMesh M ^ 4 / 5) * e i) = yTilde i) ↔
        algReducedMatrix M α *ᵥ e = algReducedRHS M y₀ y₁ yTilde) := by
    intro hc hd ha hb
    have ha_cons : consVec M y₀ a =
        embedZeroTop M *ᵥ (algMatA M *ᵥ e) - consVec M (-y₀) (algVecV1Bar M y₀ y₁) := by
      rw [embedZeroTop_mulVec_eq_consVec]; ext i; rw [ha]
      by_cases hi : i.val = 0
      · simp [consVec_def, hi]
      · simp [consVec_def, hi]
    have hc_cons : embedZeroTop M *ᵥ (algMatC M *ᵥ e) = consVec M 0 c := by
      rw [← hc, embedZeroTop_mulVec_eq_consVec]
    rw [funext_iff]; refine forall_congr' fun i ↦ ?_
    have heval : (algReducedMatrix M α *ᵥ e) i =
        (24 * α + coarseMesh M ^ 4 / 5) * e i + (coarseMesh M / 2) * (algMatB M *ᵥ e) i +
          (coarseMesh M ^ 3 / 4) * (algMatD M *ᵥ e) i +
          (embedZeroTop M *ᵥ (algMatA M *ᵥ e)) i +
          (coarseMesh M ^ 2 / 3) * (embedZeroTop M *ᵥ (algMatC M *ᵥ e)) i := by
      simp only [algReducedMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mul_add, Matrix.mul_smul, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have hci := congrFun hc_cons i; have hdi := congrFun hd i
    have hai := congrFun ha_cons i; have hbi := congrFun hb i
    simp only [Pi.sub_apply] at hai hbi
    change _ ↔ (algReducedMatrix M α *ᵥ e) i =
      yTilde i + consVec M (-y₀) (algVecV1Bar M y₀ y₁) i +
        (coarseMesh M / 2) * algVecV2Bar M y₀ y₁ i
    rw [heval, hai, hbi, hci, hdi]; constructor <;> intro h <;> linarith
  have hD_step : ∀ {c' : Fin (M - 1) → ℝ}, c' = algMatC M *ᵥ e →
      (algMatD M *ᵥ e = (1 / (3 * coarseMesh M)) • (algMatT M *ᵥ c') - (2 * coarseMesh M) • e) := by
    intro c' hc'; rw [hc', algMatD, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hB_step : ∀ {a' c' : Fin (M - 1) → ℝ} {d' : Fin M → ℝ},
      a' = algMatA M *ᵥ e - algVecV1Bar M y₀ y₁ → c' = algMatC M *ᵥ e → d' = algMatD M *ᵥ e →
      (algMatB M *ᵥ e - algVecV2Bar M y₀ y₁ =
        (1 / coarseMesh M) • (algMatT M *ᵥ a' - algVecV2 M y₀ y₁) -
          coarseMesh M • (embedZeroTop M *ᵥ c') - coarseMesh M ^ 2 • d' -
          coarseMesh M ^ 3 • e) := by
    intro a' c' d' ha' hc' hd'; rw [ha', hc', hd', algMatB, algVecV2Bar]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_sub]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · rintro ⟨ha0, hb1, hc2, hd3, hcell⟩
    have hd_tmp := hd_eq.mp hc2
    have hc : c = algMatC M *ᵥ e := (hc_of_d hd_tmp).mp hd3
    have hd : d = algMatD M *ᵥ e := (hD_step hc).symm ▸ hd_tmp
    have hb_tmp := hb_eq.mp ha0
    have ha1 := (ha_of_b hb_tmp).mp hb1
    rw [hc, hd] at ha1
    have ha : a = algMatA M *ᵥ e - algVecV1Bar M y₀ y₁ :=
      (algMatA_sub_v1Bar_iff M y₀ y₁ a e).mpr ha1
    have hb : b = algMatB M *ᵥ e - algVecV2Bar M y₀ y₁ := (hB_step ha hc hd).symm ▸ hb_tmp
    exact ⟨hc, hd, ha, hb, (hcell_of hc hd ha hb).mp hcell⟩
  · rintro ⟨hc, hd, ha, hb, hred⟩
    have hd_tmp := hd.trans (hD_step hc)
    have hb_tmp := hb.trans (hB_step ha hc hd)
    have ha1 := (algMatA_sub_v1Bar_iff M y₀ y₁ a e).mp ha
    rw [← hc, ← hd] at ha1
    exact ⟨hb_eq.mpr hb_tmp, (ha_of_b hb_tmp).mpr ha1, hd_eq.mpr hd_tmp,
      (hc_of_d hd_tmp).mpr hc, (hcell_of hc hd ha hb).mpr hred⟩

theorem splineSystemMap_k2_iff {M : ℕ} (hM : 2 ≤ M) {α : ℝ} (hα : α ≠ 0)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) (coeff : SplineCoeffs M 2) :
    splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α coeff =
        tikhonovRHS M 2 α y₀ y₁ yTilde ↔
      ∃ e : Fin M → ℝ,
        algReducedMatrix M α *ᵥ e = algReducedRHS M y₀ y₁ yTilde ∧
        coeff = quarticToSplineCoeffs M y₀ (algMatA M *ᵥ e - algVecV1Bar M y₀ y₁)
          (algMatB M *ᵥ e - algVecV2Bar M y₀ y₁) (algMatC M *ᵥ e) (algMatD M *ᵥ e) e := by
  constructor
  · intro hsys
    have h0 : coeff ⟨0, by omega⟩ ⟨0, by decide⟩ = y₀ := congrArg (fun r ↦ r.2.2.2.2.1) hsys
    have h2 : coeff ⟨0, by omega⟩ ⟨2, by decide⟩ = 0 :=
      congrFun (congrArg (fun r ↦ r.2.2.1) hsys) ⟨0, by decide⟩
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_quarticToSplineCoeffs_of_bc (by omega) y₀ coeff h0 h2
    obtain ⟨hc, hd, ha, hb, hred⟩ :=
      (splineSystemMap_quartic_iff hM hα y₀ y₁ yTilde a b c d e).mp hsys
    exact ⟨e, hred, by rw [ha, hb, hc, hd]⟩
  · rintro ⟨e, hred, rfl⟩
    exact (splineSystemMap_quartic_iff hM hα y₀ y₁ yTilde _ _ _ _ e).mpr ⟨rfl, rfl, rfl, rfl, hred⟩

theorem algReducedMatrix_mulVec_injective {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α) :
    Function.Injective (algReducedMatrix M α).mulVec := by
  intro e₁ e₂ he
  have hzero : algReducedMatrix M α *ᵥ (e₁ - e₂) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have hsys : splineSystemMap M 2 (by omega) (by decide : 1 ≤ 2) α
      (quarticToSplineCoeffs M 0 (algMatA M *ᵥ (e₁ - e₂) - algVecV1Bar M 0 0)
        (algMatB M *ᵥ (e₁ - e₂) - algVecV2Bar M 0 0) (algMatC M *ᵥ (e₁ - e₂))
        (algMatD M *ᵥ (e₁ - e₂)) (e₁ - e₂)) = tikhonovRHS M 2 α 0 0 0 :=
    (splineSystemMap_quartic_iff (by omega) hα.ne' 0 0 0 _ _ _ _ (e₁ - e₂)).mpr
      ⟨rfl, rfl, rfl, rfl, by rw [hzero, algReducedRHS_zero]⟩
  have htrhs : tikhonovRHS M 2 α 0 0 0 = 0 := by ext <;> simp [tikhonovRHS_def]
  rw [htrhs] at hsys
  have hcoeff := (splineSystemMap_bijective (by omega : 1 ≤ M) (by decide : 1 ≤ 2) hM2 hα).injective
    (hsys.trans (map_zero _).symm)
  ext i; have hi := congrFun (congrFun hcoeff i) ⟨4, by decide⟩
  rw [quarticToSplineCoeffs_def] at hi; change 24 * (e₁ i - e₂ i) = 0 at hi; linarith

theorem det_algReducedMatrix_ne_zero {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α) :
    (algReducedMatrix M α).det ≠ 0 := by
  intro hdet; obtain ⟨e, he, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact he (algReducedMatrix_mulVec_injective hM2 hα (by simpa [Matrix.mulVec_zero] using hmul))

theorem isUnit_det_algReducedMatrix {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α) :
    IsUnit (algReducedMatrix M α).det :=
  (det_algReducedMatrix_ne_zero hM2 hα).isUnit

theorem isUnit_algReducedMatrix {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α) :
    IsUnit (algReducedMatrix M α) :=
  (Matrix.isUnit_iff_isUnit_det (algReducedMatrix M α)).mpr (isUnit_det_algReducedMatrix hM2 hα)

/-- Solution vector `e = (algReducedMatrix M α)⁻¹ *ᵥ algReducedRHS M y₀ y₁ yTilde` of the
reduced `M × M` linear system `\eqref{e1}`. -/
@[expose] def algSolveE (M : ℕ) (α y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) : Fin M → ℝ :=
  (algReducedMatrix M α)⁻¹ *ᵥ algReducedRHS M y₀ y₁ yTilde

/-- Reconstructed quartic spline coefficients `(a, b, c, d, e)` embedded into `SplineCoeffs M 2`. -/
@[expose] def reconstructQuarticCoeffs (M : ℕ) (α y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    SplineCoeffs M 2 :=
  let e := algSolveE M α y₀ y₁ yTilde
  quarticToSplineCoeffs M y₀ (algMatA M *ᵥ e - algVecV1Bar M y₀ y₁)
    (algMatB M *ᵥ e - algVecV2Bar M y₀ y₁) (algMatC M *ᵥ e) (algMatD M *ᵥ e) e

private lemma algReducedMatrix_mulVec_algSolveE {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    algReducedMatrix M α *ᵥ algSolveE M α y₀ y₁ yTilde = algReducedRHS M y₀ y₁ yTilde := by
  rw [algSolveE, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_algReducedMatrix hM2 hα), Matrix.one_mulVec]

theorem reconstructQuarticCoeffs_eq_solveSplineSystem {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    reconstructQuarticCoeffs M α y₀ y₁ yTilde =
      solveSplineSystem M 2 (by omega) (by decide : 1 ≤ 2) hM2 α hα y₀ y₁ yTilde := by
  apply (splineSystemMap_bijective (by omega : 1 ≤ M) (by decide : 1 ≤ 2) hM2 hα).injective
  rw [splineSystemMap_solveSplineSystem]
  exact (splineSystemMap_quartic_iff (by omega) hα.ne' y₀ y₁ yTilde _ _ _ _ _).mpr
    ⟨rfl, rfl, rfl, rfl, algReducedMatrix_mulVec_algSolveE hM2 hα y₀ y₁ yTilde⟩

private lemma reconstructQuarticCoeffs_knot {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    ∀ (i : Fin (M - 1)) (j : Fin 4),
      splineCellDerivPoly M 2 (reconstructQuarticCoeffs M α y₀ y₁ yTilde) ⟨i.val + 1, by omega⟩
          j.val (coarseGrid M (i.val + 1)) =
        splineCellDerivPoly M 2 (reconstructQuarticCoeffs M α y₀ y₁ yTilde) ⟨i.val, by omega⟩
          j.val (coarseGrid M (i.val + 1)) := by
  have hsys := (splineSystemMap_quartic_iff (by omega) hα.ne' y₀ y₁ yTilde _ _ _ _ _).mpr
    ⟨rfl, rfl, rfl, rfl, algReducedMatrix_mulVec_algSolveE hM2 hα y₀ y₁ yTilde⟩
  intro i j
  have hij := congrFun (congrFun (congrArg Prod.fst hsys) i) j
  change splineCellDerivPoly M 2 (reconstructQuarticCoeffs M α y₀ y₁ yTilde) ⟨i.val + 1, by omega⟩
      j.val (coarseGrid M (i.val + 1)) -
    splineCellDerivPoly M 2 (reconstructQuarticCoeffs M α y₀ y₁ yTilde) ⟨i.val, by omega⟩
      j.val (coarseGrid M (i.val + 1)) = 0 at hij
  exact sub_eq_zero.mp hij

/-- Sobolev `H^2(0, 1)` quartic spline reconstructed via the Section 4 reduced matrix algorithm. -/
def reconstructQuarticWkp {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
  splineToWkp M 2 (by omega) (reconstructQuarticCoeffs M α y₀ y₁ yTilde)
    (reconstructQuarticCoeffs_knot hM2 hα y₀ y₁ yTilde)

/-- The Section 4 algorithm output `reconstructQuarticWkp` equals `tikhonovMinimizer` in
`H^2(0, 1)`. -/
theorem reconstructQuarticWkp_eq_tikhonovMinimizer {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    reconstructQuarticWkp hM2 hα y₀ y₁ yTilde =
      tikhonovMinimizer (by omega) (by decide : 1 ≤ 2) hM2 hα y₀ y₁ yTilde := by
  have hae1 := value_splineToWkp_ae (by omega : 1 ≤ M) (reconstructQuarticCoeffs M α y₀ y₁ yTilde)
    (reconstructQuarticCoeffs_knot hM2 hα y₀ y₁ yTilde)
  have hae2 := (tikhonovMinimizer_eq_spline (by omega) (by decide : 1 ≤ 2) hM2 hα y₀ y₁ yTilde).1
  rw [← reconstructQuarticCoeffs_eq_solveSplineSystem hM2 hα y₀ y₁ yTilde] at hae2
  exact TauCeti.Wkp.ext 2 (MeasureTheory.Lp.ext (hae1.trans hae2.symm))

theorem value_reconstructQuarticWkp_ae {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    (TauCeti.Wkp.value 2 (reconstructQuarticWkp hM2 hα y₀ y₁ yTilde) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      splineEval M 2 (by omega) (reconstructQuarticCoeffs M α y₀ y₁ yTilde) :=
  value_splineToWkp_ae (by omega) _ _

theorem contRep1DL_reconstructQuarticWkp {M : ℕ} (hM2 : 2 < M) {α : ℝ} (hα : 0 < α)
    (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) {j : ℕ} (hj : j < 2) (t : Set.Icc (0 : ℝ) 1) :
    contRep1DL j 2 hj (reconstructQuarticWkp hM2 hα y₀ y₁ yTilde) t =
      splineEvalDeriv M 2 (by omega) (reconstructQuarticCoeffs M α y₀ y₁ yTilde) j t.val :=
  contRep1DL_splineToWkp (by omega) _ _ j hj t

/-- Counterexamples to both misprints in literal `\eqref{a}` (`arXiv:2102.09128v1`, line 671,
`A₁ a = h_M^2 P c + h_M^3 Q d + h_M^3 R e - (1 / h_M) v₁`):
1. On the constant target `y ≡ 1` (`M = 3`, `y₀ = y₁ = 1`, `α = 1`, `yTilde = fun _ ↦ 1`), the
   unique minimizer `f_*` is identically `1` with `c = 0`, `d = 0`, `e = 0`, `b = 0`, and
   `a = fun _ ↦ 1`, satisfying `algMatA1 3 *ᵥ a = - algVecV1 3 1 1`, whereas literal
   `\eqref{a}` replaces `- v₁` with `-(1 / coarseMesh 3) • v₁` and yields `aLit = fun _ ↦ 3 ≠ a`.
2. On the genuine `C^3` quartic minimizer with `M = 3`, `y₀ = y₁ = 0`, `α = 1`, and
   `e = fun _ ↦ 1`, the true knot relation has `coarseMesh 3 ^ 4 • (algMatR 3 *ᵥ e)`, strictly
   disagreeing with literal `\eqref{a}`'s `coarseMesh 3 ^ 3 • (algMatR 3 *ᵥ e)`. -/
theorem counterexample_literal_eq_a :
    (let fStar := tikhonovMinimizer (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 2 < 3)
      zero_lt_one 1 1 (fun _ ↦ 1)
    let aTrue : Fin 2 → ℝ := fun _ ↦ 1
    let aLit : Fin 2 → ℝ := fun _ ↦ 3
    (∀ t : Set.Icc (0 : ℝ) 1, contRep1DL 0 2 (by decide) fStar t = 1) ∧
    algMatA1 3 *ᵥ aTrue =
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ 0) + coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ 0) +
        coarseMesh 3 ^ 4 • (algMatR 3 *ᵥ 0) - algVecV1 3 1 1 ∧
    algMatA1 3 *ᵥ aTrue ≠
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ 0) + coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ 0) +
        coarseMesh 3 ^ 3 • (algMatR 3 *ᵥ 0) - (1 / coarseMesh 3) • algVecV1 3 1 1 ∧
    algMatA1 3 *ᵥ aLit =
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ 0) + coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ 0) +
        coarseMesh 3 ^ 3 • (algMatR 3 *ᵥ 0) - (1 / coarseMesh 3) • algVecV1 3 1 1 ∧
    aLit ≠ aTrue) ∧
    (let e₁ : Fin 3 → ℝ := fun _ ↦ 1
    let c₁ := algMatC 3 *ᵥ e₁
    let d₁ := algMatD 3 *ᵥ e₁
    let a₁ := algMatA 3 *ᵥ e₁
    let b₁ := algMatB 3 *ᵥ e₁
    let yTilde₁ := algReducedMatrix 3 1 *ᵥ e₁
    quarticToSplineCoeffs 3 0 a₁ b₁ c₁ d₁ e₁ =
      solveSplineSystem 3 2 (by decide) (by decide) (by decide) 1 zero_lt_one 0 0 yTilde₁ ∧
    algMatA1 3 *ᵥ a₁ =
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ c₁) + coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ d₁) +
        coarseMesh 3 ^ 4 • (algMatR 3 *ᵥ e₁) - algVecV1 3 0 0 ∧
    algMatA1 3 *ᵥ a₁ ≠
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ c₁) + coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ d₁) +
        coarseMesh 3 ^ 3 • (algMatR 3 *ᵥ e₁) - (1 / coarseMesh 3) • algVecV1 3 0 0) := by
  have ha1_1 : algMatA1 3 *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = -algVecV1 3 1 1 := by
    ext r
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Pi.neg_apply, algVecV1_def]
    simp_rw [algMatA1_apply]
    fin_cases r <;> norm_num
  have ha1_3 : algMatA1 3 *ᵥ (fun _ : Fin 2 ↦ (3 : ℝ)) =
      -(1 / coarseMesh 3) • algVecV1 3 1 1 := by
    ext r
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, coarseMesh_def, Pi.smul_apply,
      smul_eq_mul, algVecV1_def]
    simp_rw [algMatA1_apply]
    fin_cases r <;> norm_num
  have hv1bar : algVecV1Bar 3 1 1 = fun _ ↦ -1 := by
    apply algMatA1_mulVec_injective 3
    have hneg : (fun _ : Fin 2 ↦ (-1 : ℝ)) = -(fun _ ↦ (1 : ℝ)) := by ext i; simp
    rw [algMatA1_mulVec_algVecV1Bar, hneg, Matrix.mulVec_neg, ha1_1, neg_neg]
  have hv2bar : algVecV2Bar 3 1 1 = 0 := by
    ext i
    rw [algVecV2Bar, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply, hv1bar,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, coarseMesh_def, algVecV2_def]
    simp_rw [algMatT_apply]
    fin_cases i <;> norm_num
  have hrhs1 : algReducedRHS 3 1 1 (fun _ ↦ 1) = 0 := by
    ext i; rw [algReducedRHS, Pi.add_apply, Pi.add_apply, hv1bar, hv2bar, consVec_def]
    fin_cases i <;> norm_num
  have hsolve1 : solveSplineSystem 3 2 (by decide) (by decide) (by decide) 1 zero_lt_one
      1 1 (fun _ ↦ 1) = quarticToSplineCoeffs 3 1 (fun _ ↦ 1) 0 0 0 0 := by
    apply (splineSystemMap_bijective (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
      (by decide : 2 < 3) zero_lt_one).injective
    rw [splineSystemMap_solveSplineSystem]
    refine ((splineSystemMap_quartic_iff (by decide : 2 ≤ 3) one_ne_zero 1 1 (fun _ ↦ 1)
      (fun _ ↦ 1) 0 0 0 0).mpr ?_).symm
    refine ⟨by simp, by simp, ?_, by simp [hv2bar], by rw [Matrix.mulVec_zero, hrhs1]⟩
    ext r; simp [hv1bar]
  have hrep1 : algMatA1 3 *ᵥ (algMatA 3 *ᵥ fun _ ↦ 1) =
      coarseMesh 3 ^ 2 • (algMatP 3 *ᵥ (algMatC 3 *ᵥ fun _ ↦ 1)) +
        coarseMesh 3 ^ 3 • (algMatQ 3 *ᵥ (algMatD 3 *ᵥ fun _ ↦ 1)) +
        coarseMesh 3 ^ 4 • (algMatR 3 *ᵥ fun _ ↦ 1) - algVecV1 3 0 0 :=
    (algMatA_sub_v1Bar_iff 3 0 0 (algMatA 3 *ᵥ fun _ ↦ 1) (fun _ ↦ 1)).mp (by
      simp [algVecV1Bar_zero])
  refine ⟨⟨fun t ↦ ?_, by simp [ha1_1], fun heq ↦ ?_, by simp [ha1_3], fun h ↦ ?_⟩,
    ?_, hrep1, fun heq ↦ ?_⟩
  · rw [(tikhonovMinimizer_eq_spline (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
      (by decide : 2 < 3) zero_lt_one 1 1 (fun _ ↦ 1)).2 0 (by decide) t, hsolve1]
    have hcell : ∀ (i : Fin 3) (x : ℝ),
        splineCellDerivPoly 3 2 (quarticToSplineCoeffs 3 1 (fun _ ↦ 1) 0 0 0 0) i 0 x = 1 := by
      intro i x; rw [splineCellDerivPoly_zero, splineCellPoly_quarticToSplineCoeffs]
      have h0 : consVec 3 0 0 i = 0 := by rw [consVec_def]; by_cases hi : i.val = 0 <;> simp [hi]
      have h1 : consVec 3 1 (fun _ ↦ 1) i = 1 := by
        rw [consVec_def]; by_cases hi : i.val = 0 <;> simp [hi]
      simp [h0, h1]
    rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
    · rw [ht1, splineEvalDeriv_one]; exact hcell _ _
    · have ht1' : (t : ℝ) < 1 := ht1
      have hIco : ∃ i : Fin 3,
          t.val ∈ Set.Ico (coarseGrid 3 i.val) (coarseGrid 3 (i.val + 1)) := by
        by_cases h1 : (t : ℝ) < 1 / 3
        · exact ⟨⟨0, by decide⟩, by simp only [coarseGrid_def]; norm_num; exact t.property.1,
            by simp only [coarseGrid_def]; norm_num; linarith⟩
        · have h1' : 1 / 3 ≤ (t : ℝ) := not_lt.mp h1
          by_cases h2 : (t : ℝ) < 2 / 3
          · exact ⟨⟨1, by decide⟩, by simp only [coarseGrid_def]; norm_num; linarith,
              by simp only [coarseGrid_def]; norm_num; linarith⟩
          · have h2' : 2 / 3 ≤ (t : ℝ) := not_lt.mp h2
            exact ⟨⟨2, by decide⟩, by simp only [coarseGrid_def]; norm_num; linarith,
              by simp only [coarseGrid_def]; norm_num; exact ht1'⟩
      rcases hIco with ⟨i, hi⟩
      rw [splineEvalDeriv_eq_on_Ico (by decide) _ 0 i hi]; exact hcell i t.val
  · have h0 := congrFun heq ⟨0, by decide⟩
    rw [ha1_1] at h0
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero, zero_sub, coarseMesh_def,
      algVecV1_def] at h0
    norm_num at h0
  · have h0 := congrFun h ⟨0, by decide⟩; norm_num at h0
  · apply (splineSystemMap_bijective (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
      (by decide : 2 < 3) zero_lt_one).injective
    rw [splineSystemMap_solveSplineSystem]
    refine (splineSystemMap_quartic_iff (by decide : 2 ≤ 3) one_ne_zero 0 0
      (algReducedMatrix 3 1 *ᵥ fun _ ↦ 1) _ _ _ _ (fun _ ↦ 1)).mpr ?_
    exact ⟨rfl, rfl, by simp [algVecV1Bar_zero], by simp [algVecV2Bar_zero],
      (algReducedRHS_zero 3 _).symm⟩
  · have hdiff := hrep1.symm.trans heq
    rw [algVecV1_zero] at hdiff
    have h0 := congrFun hdiff ⟨0, by decide⟩
    have hr0 : (algMatR 3 *ᵥ fun _ : Fin 3 ↦ (1 : ℝ)) ⟨0, by decide⟩ = 4 := by
      rw [algMatR_mulVec_apply]; norm_num
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
      hr0, coarseMesh_def] at h0
    norm_num at h0

end Papers.arxiv_2102_09128

end
